module

public import DepthReduction.EntranceAmplitude

/-! # Physical matrix entries of the entrance Bell connections

The Choi input-half and Pauli probe for an axis contribute a Walsh phase
depending on the input and output differences on both ports. All other
fresh qubits retain their input basis values. -/

@[expose] public section
namespace DepthReduction.Circuit.EntranceBell
open NativeBank Slots
noncomputable section
variable {W : Type} [DecidableEq W]

structure Pair (W : Type) where
  probe : W
  source : W
  diff : probe ≠ source

def Pair.ports (u : Pair W) : Finset W := {u.probe,u.source}
def Pair.triple (u : Pair W) : List (Gate W) := [.H u.probe,.cnot u.probe u.source u.diff,.H u.probe]

def Stable (u : Pair W) (φ : Ket W) := ∀ y z, (∀ w ∉ u.ports, y w = z w) → φ y = φ z

def Pair.delta (u : Pair W) (t z : W → Bool) : ℂ :=
  if z u.probe = t u.probe ∧ z u.source = t u.source then 1 else 0

def Pair.coeff (u : Pair W) (t z : W → Bool) : ℂ :=
  scale^2 * phase (xor (t u.probe) (z u.probe) && xor (t u.source) (z u.source))

private theorem one (u : Pair W) (t : W → Bool) (φ : Ket W) (frozen : Stable u φ) :
    sweep u.triple (fun z => u.delta t z * φ z) = fun z => u.coeff t z * φ z := by
  funext y
  let p := u.probe
  let s := u.source
  let moved (a b : Bool) := Function.update (Function.update (Function.update y p a) s (xor (y s) a)) p b
  have keep (a b : Bool) : φ (moved a b) = φ y := by
    apply frozen
    intro w off
    have ns : w ≠ s := by rintro rfl; exact off (by simp [Pair.ports,s])
    have np : w ≠ p := by rintro rfl; exact off (by simp [Pair.ports,p])
    simp [moved,Function.update_of_ne,ns,np]
  have pick (a b : Bool) : (fun z => u.delta t z * φ z) (moved a b) =
      (if b = t p ∧ xor (y s) a = t s then 1 else 0) * φ y := by
    change u.delta t (moved a b) * φ (moved a b) = _
    rw [keep]
    simp [moved,Pair.delta,p,s,Function.update_of_ne u.diff.symm]
  change sweep [.cnot p s u.diff,.H p] ((Gate.H p).act _) y = _
  rw [Seed.Native.bell_read]
  have h (a : Bool) : (Gate.H p).act (fun z => u.delta t z * φ z)
      (Function.update (Function.update y p a) s (xor (y s) a)) =
      scale * (((if false = t p ∧ xor (y s) a = t s then 1 else 0) * φ y) +
        phase a * ((if true = t p ∧ xor (y s) a = t s then 1 else 0) * φ y)) := by
    change scale * (_ + phase _ * _) = _
    rw [pick a false,pick a true]
    have eq : Function.update (Function.update y p a) s (xor (y s) a) p = a := by simp [p,s,Function.update_of_ne u.diff]
    rw [eq]
  simp only [Fintype.sum_bool,h]
  change _ = (scale ^ 2 * phase (xor (t p) (y p) && xor (t s) (y s))) * φ y
  cases tp : t p <;> cases ts : t s <;> cases yp : y p <;> cases ys : y s <;>
    simp [phase] <;> ring

private theorem stable_delta (u v : Pair W) (t) (dis : Disjoint u.ports v.ports) :
    Stable u (v.delta t) ∧ Stable u (v.coeff t) := by
  have unchanged (y z : W → Bool) (out : ∀ w ∉ u.ports, y w = z w) :
      y v.probe = z v.probe ∧ y v.source = z v.source := by
    exact ⟨out _ (Finset.disjoint_right.mp dis (by simp [Pair.ports])),
      out _ (Finset.disjoint_right.mp dis (by simp [Pair.ports]))⟩
  constructor <;> intro y z out <;> obtain ⟨hp,hs⟩ := unchanged y z out <;> simp [Pair.delta,Pair.coeff,hp,hs]

private theorem stable_mul {u : Pair W} {φ η : Ket W} (hφ : Stable u φ) (hη : Stable u η) :
    Stable u (fun z => φ z * η z) :=
  fun y z h => congrArg₂ (· * ·) (hφ y z h) (hη y z h)

private theorem stable_product {u : Pair W} (vs : List (Pair W)) (t)
    (dis : ∀ v ∈ vs, Disjoint u.ports v.ports) : Stable u (fun z => (vs.map (fun v => v.delta t z)).prod) := by
  induction vs with
  | nil => intro y z h; rfl
  | cons v vs ih =>
    exact stable_mul (stable_delta u v t (dis _ (by simp))).1 (ih fun v hv => dis v (List.mem_cons_of_mem _ hv))

private theorem product (us : List (Pair W)) (dis : us.Pairwise (fun u v => Disjoint u.ports v.ports))
    (t : W → Bool) (φ : Ket W) (off : ∀ u ∈ us, Stable u φ) :
    sweep (us.flatMap Pair.triple) (fun z => (us.map (fun u => u.delta t z)).prod * φ z) =
      fun z => (us.map (fun u => u.coeff t z)).prod * φ z := by
  induction us generalizing φ with
  | nil => rfl
  | cons u us ih =>
    have sep := (List.pairwise_cons.mp dis).1
    let rest (z : W → Bool) := (us.map (fun v => v.delta t z)).prod * φ z
    have eq : (fun z => ((u :: us).map (fun v => v.delta t z)).prod * φ z) = fun z => u.delta t z * rest z := by
      funext z; simp [rest,mul_assoc]
    rw [eq,List.flatMap_cons,sweep_append,one u t rest (stable_mul (stable_product us t sep) (off _ (by simp)))]
    let φ' (z : W → Bool) := u.coeff t z * φ z
    have eq' : (fun z => u.coeff t z * rest z) = fun z => (us.map (fun v => v.delta t z)).prod * φ' z := by
      funext z; unfold rest φ'; ring
    rw [eq',ih (List.pairwise_cons.mp dis).2 φ' (fun v hv => stable_mul
      (stable_delta v u t (sep v hv).symm).2 (off v (List.mem_cons_of_mem _ hv)))]
    funext z; simp [φ']; ring

def idleFactor (us : List (Pair W)) (t z : W → Bool) : ℂ := by
  classical exact if ∀ w, (∀ u ∈ us, w ∉ u.ports) → z w = t w then 1 else 0

theorem matrix (us : List (Pair W)) (dis : us.Pairwise (fun u v => Disjoint u.ports v.ports))
    (t z : W → Bool) :
    sweep (us.flatMap Pair.triple) (basis t) z =
    (us.map (fun u => u.coeff t z)).prod * idleFactor us t z := by
  classical
  have all (z : W → Bool) : (us.map (fun u => u.delta t z)).prod =
      if ∀ u ∈ us, z u.probe = t u.probe ∧ z u.source = t u.source then 1 else 0 := by
    induction us with
    | nil => simp
    | cons u vs ih =>
      rw [List.map_cons,List.prod_cons,ih (List.pairwise_cons.mp dis).2]
      by_cases h : z u.probe = t u.probe ∧ z u.source = t u.source <;> simp [Pair.delta,h]
  have init : basis t = fun z => (us.map (fun u => u.delta t z)).prod * idleFactor us t z := by
    funext z; rw [all]
    by_cases eq : z = t
    · simp [eq,idleFactor,basis]
    · rw [basis,ite_eq_right eq]
      unfold idleFactor
      split_ifs with a b
      · apply False.elim; apply eq; funext w
        by_cases seen : ∃ u ∈ us, w ∈ u.ports
        · obtain ⟨u,hu,hw⟩ := seen
          rcases (show w=u.probe ∨ w=u.source from by simpa [Pair.ports] using hw) with rfl|rfl
          · exact (a u hu).1
          · exact (a u hu).2
        · exact b w fun u hu hw => seen ⟨u,hu,hw⟩
      all_goals simp
  have off (u) (hu : u ∈ us) : Stable u (idleFactor us t) := by
    intro y z same
    have eq (w) (out : ∀ v ∈ us, w ∉ v.ports) : y w = z w := same w (out u hu)
    have iff : (∀ w, (∀ v ∈ us, w ∉ v.ports) → y w = t w) ↔ (∀ w, (∀ v ∈ us, w ∉ v.ports) → z w = t w) :=
      ⟨fun h w k => (eq w k).symm.trans (h w k),fun h w k => (eq w k).trans (h w k)⟩
    simp only [idleFactor,iff]
  rw [init,product us dis t _ off]

end
end DepthReduction.Circuit.EntranceBell

namespace DepthReduction.Pairing.RoundEntrance.Placed
open Circuit EntranceBell Bank RoundLayout
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

noncomputable local instance : DecidableEq (Fresh ps cut) := Classical.typeDecidableEq _

def allAxes : List (RoundLayout.Axis ps) :=
  (sites ps).sigma (fun v => List.finRange (OccurrenceGraph.term ps v).length)

omit [DecidableEq A] in
theorem axes_unique : (allAxes ps).Nodup := (sites_nodup ps).sigma (fun _ => List.nodup_finRange _)

def pair (a : RoundLayout.Axis ps) : Pair (Fresh ps cut) :=
  ⟨probePort ps cut a,sourcePort ps cut a,fun eq => probe_ne_input (O := A) ps cut a a (congrArg Sum.inr eq)⟩

theorem pairs_apart {a b : RoundLayout.Axis ps} (ne : a ≠ b) :
    Disjoint (pair ps cut a).ports (pair ps cut b).ports := by
  have probes (eq : probePort ps cut a = probePort ps cut b) : False :=
    ne (probe_injective (O := A) ps cut (congrArg Sum.inr eq))
  have sides (u v : RoundLayout.Axis ps) (eq : probePort ps cut u = sourcePort ps cut v) : False :=
    probe_ne_input (O := A) ps cut u v (congrArg Sum.inr eq)
  have sources (eq : sourcePort ps cut a = sourcePort ps cut b) : False := by
    rcases a with ⟨c,i⟩; rcases b with ⟨d,j⟩
    have names := congrArg Subtype.val (Sum.inl.inj eq)
    change Wire.source (siteId ps c) i.val = Wire.source (siteId ps d) j.val at names
    have e := siteId_injective ps (Wire.source.inj names).1
    subst d
    exact ne (congrArg (Sigma.mk c) (Fin.ext (Wire.source.inj names).2))
  apply Finset.disjoint_left.mpr
  intro w hu hv
  rcases (show w = probePort ps cut a ∨ w = sourcePort ps cut a from by simpa [Pair.ports,pair] using hu) with rfl|rfl
  · rcases (show probePort ps cut a = probePort ps cut b ∨ probePort ps cut a = sourcePort ps cut b from
      by simpa [Pair.ports,pair] using hv) with eq|eq
    · exact probes eq
    · exact sides a b eq
  · rcases (show sourcePort ps cut a = probePort ps cut b ∨ sourcePort ps cut a = sourcePort ps cut b from
      by simpa [Pair.ports,pair] using hv) with eq|eq
    · exact sides b a eq.symm
    · exact sources eq

def bellPairs := (allAxes ps).map (pair ps cut)

theorem bell_columns (t z : Fresh ps cut → Bool) :
    run (backProbe ps cut) (NativeBank.basis t) z =
      ((bellPairs ps cut).map (fun u => u.coeff t z)).prod * idleFactor (bellPairs ps cut) t z := by
  let hs (a : RoundLayout.Axis ps) := [Gate.H (probePort ps cut a)]
  let bs := freshBell ps cut
  have singleton_map {I J : Type} (f : I → J) (xs : List I) : xs.flatMap (fun i => [f i]) = xs.map f := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih]
  have e₁ : (allAxes ps).flatMap hs = freshHs ps cut := by
    simp only [hs,singleton_map,allAxes,List.sigma,List.map_flatMap,List.map_map,Function.comp_def,freshHs]
  have e₂ : (allAxes ps).flatMap bs = freshBells ps cut := by
    simp only [allAxes,List.sigma,List.flatMap_assoc,List.flatMap_map,bs,freshBells]
  have sep (a b : RoundLayout.Axis ps) (ne : a ≠ b) (g) (hg : g ∈ bs a) (h) (hh : h ∈ hs b) :
      Disjoint g.support h.support := by
    apply (pairs_apart ps cut ne).mono
    · simp only [bs,freshBell,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl <;> simp [Gate.support,Pair.ports,pair]
    · obtain rfl := List.mem_singleton.mp hh
      simp [Gate.support,Pair.ports,pair]
  rw [backProbe,run_serial,sweep_append,← e₁,← e₂]
  apply (congrFun (gather_lists (allAxes ps) (axes_unique ps) hs bs sep (NativeBank.basis t)).symm z).trans
  have native : (allAxes ps).flatMap (fun i => hs i ++ bs i) = (bellPairs ps cut).flatMap Pair.triple := by
    simp only [bellPairs,List.flatMap_map]; rfl
  rw [native]
  exact matrix _ (List.pairwise_map.mpr ((axes_unique ps).imp fun h => pairs_apart ps cut h)) t z

end
end DepthReduction.Pairing.RoundEntrance.Placed
