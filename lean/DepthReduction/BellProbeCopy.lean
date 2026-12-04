module

public import DepthReduction.ProbePlacement
public import DepthReduction.Efficient.FrameSize

/-! # Coherent copying from Bell endpoints entangled with route registers

Resolving only the two endpoints into Bell sectors leaves an arbitrary
amplitude function on all other wires in each sector. The native copy then
acts by a different translation of the entry ports in each such sector.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Load
open Circuit Slots NativeBank

variable {R : Type} [Fintype R] [DecidableEq R]

noncomputable def coefficient (ψ : Ket (Bool ⊕ R)) (xx zz : Bool) : Ket R := fun r =>
  SwapReadout.encode (fun i j => ψ (Sum.elim (bits i j) r)) xx zz

omit [Fintype R] [DecidableEq R] in
theorem decompose (ψ : Ket (Bool ⊕ R)) :
    ψ = ∑ xx : Bool, ∑ zz : Bool, tensor (bell xx zz) (coefficient ψ xx zz) := by
  funext w
  let r := w ∘ Sum.inr
  have recover : Sum.elim (bits (w (.inl false)) (w (.inl true))) r = w := by
    funext i; rcases i with b | q
    · cases b <;> rfl
    · rfl
  have h := congrFun (congrFun (SwapReadout.decode_encode (fun i j => ψ (Sum.elim (bits i j) r)))
    (w (.inl false))) (w (.inl true))
  rw [recover] at h
  simpa only [SwapReadout.decode,Finset.sum_apply,tensor,bell,coefficient,Function.comp_apply] using h.symm

/-- The endpoints may start entangled with the probes, their Choi outputs,
and every spectator. The two-record fanout preserves each Bell component. -/
theorem entangled (src : R → Option Bool) (ψ : Ket (Bool ⊕ R)) :
    run (circuit src) ψ = ∑ xx : Bool, ∑ zz : Bool,
      tensor (bell xx zz) (fun r =>
        coefficient ψ xx zz (fun q => xor (r q) (tapped src (bits xx zz) q))) := by
  conv_lhs => rw [←linearRun_apply,decompose ψ,map_sum]; arg 2; ext xx; rw [map_sum]
  simp only [linearRun_apply,eigen_exact]

end DepthReduction.ProbeProgram.Load

namespace DepthReduction.ProbeProgram.Load
open Circuit Pairing SiteCompiler Links FamilyPreparation
variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
private theorem swap_mem (s : OldSite A) (m : Masks s) (j : Swaps s m) :
    (j.val,position s m j true) ∈ transpositions (2^s.axes.length) (m.val.length%2 == 1) ∧ j.val < position s m j true := by
  obtain ⟨ab,hs,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp j.property)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
  change k = j.val at eq
  subst k
  exact ⟨List.mem_map.mpr ⟨j.val,hk,rfl⟩,of_decide_eq_true (List.mem_filter.mp hk).2⟩

omit [DecidableEq A] in
/-- Distinct emitted transpositions have disjoint supports, including when a
left endpoint of one candidate is compared with a right endpoint. -/
theorem endpoint_injective (s : OldSite A) (m : Masks s) :
    Function.Injective (fun (z : Swaps s m × Bool) => position s m z.1 z.2) := by
  rintro ⟨j,side⟩ ⟨k,other⟩ eq
  let es := transpositions (2^s.axes.length) (m.val.length%2 == 1)
  let u := position s m j side
  let chosen := es.filter (fun (i,v) => u == i || u == v)
  have small : chosen.toFinset.card ≤ 1 :=
    (List.toFinset_card_le _).trans (Efficient.endpoint_swaps _ _ _)
  have hj : (j.val,position s m j true) ∈ chosen.toFinset := by
    apply List.mem_toFinset.mpr; apply List.mem_filter.mpr
    refine ⟨(swap_mem s m j).1,?_⟩
    cases side <;> simp [u,position]
  have hk : (k.val,position s m k true) ∈ chosen.toFinset := by
    apply List.mem_toFinset.mpr; apply List.mem_filter.mpr
    refine ⟨(swap_mem s m k).1,?_⟩
    change (u == k.val || u == position s m k true) = true
    rw [show u = position s m k other from eq]
    cases other <;> simp [position]
  obtain rfl : j = k := Subtype.ext (congrArg Prod.fst (Finset.card_le_one.mp small _ hj _ hk))
  have ne := Nat.ne_of_lt (swap_mem s m j).2
  cases side <;> cases other <;> simp_all [position]


abbrev Group (rs : List (OldSite A)) :=
  (i : Fin rs.length) × (m : Masks (rs.get i)) × Swaps (rs.get i) m

variable (cut : A → Bool) (ls rs : List (OldSite A))
abbrev Area (g : Group rs) := Bool ⊕ Ports cut ls (rs.get g.1) g.2.1 g.2.2

noncomputable abbrev groupMap (g : Group rs) := placement cut ls rs (rs.get g.1) g.2.1 g.2.2 (rs.get_mem g.1)

private def tag : Wire → Option (SiteId × List ℕ)
  | .lateBell s m _ | .station s m .. | .probeExit s m .. => some (s,m)
  | _ => none

private theorem tag_port (g : Group rs) (p : Area cut ls rs g) :
    tag (portName cut ls (rs.get g.1) g.2.1 g.2.2 p) =
      some ((rs.get g.1).id,g.2.1.val.map Fin.val) := by
  rcases p with b|q
  · rfl
  · change tag (Links.inputName _ _ 0 q.2) = _
    unfold Links.inputName; split <;> rfl

omit [DecidableEq A] in
private theorem ids_distinct (unique : (rs.map OldSite.id).Nodup) {i j : Fin rs.length}
    (eq : (rs.get i).id = (rs.get j).id) : i = j := by
  let a : Fin (rs.map OldSite.id).length := ⟨i,by simp⟩
  let b : Fin (rs.map OldSite.id).length := ⟨j,by simp⟩
  have e : (rs.map OldSite.id).get a = (rs.map OldSite.id).get b := by simpa [a,b] using eq
  exact Fin.ext (congrArg (fun q : Fin (rs.map OldSite.id).length => q.val) (unique.get_inj_iff.mp e))

noncomputable def disjointPlacement (unique : (rs.map OldSite.id).Nodup) :
    ((g : Group rs) × Area cut ls rs g) ↪ Preparation.PaperRaw cut ls rs where
  toFun z := groupMap cut ls rs z.1 z.2
  inj' := by
    rintro ⟨⟨i,m,sw⟩,p⟩ ⟨⟨j,t,uv⟩,q⟩ eq
    have named := (placement_name cut ls rs (rs.get i) m sw (rs.get_mem i) p).symm.trans
      ((congrArg (Preparation.paperName cut ls rs) eq).trans (placement_name cut ls rs (rs.get j) t uv (rs.get_mem j) q))
    have tags := (tag_port cut ls rs ⟨i,m,sw⟩ p).symm.trans
      ((congrArg tag named).trans (tag_port cut ls rs ⟨j,t,uv⟩ q))
    have tagEq := Option.some.inj tags
    have ij : i = j := ids_distinct rs unique (congrArg Prod.fst tagEq)
    cases ij
    obtain rfl : m = t := Subtype.ext (List.map_injective_iff.mpr Fin.val_injective (congrArg Prod.snd tagEq))
    have own (s : Swaps (rs.get i) m) (x : Ports cut ls (rs.get i) m s) :
        Links.owner (pathName cut ls (rs.get i) m s x) = some (Links.header cut ls (rs.get i) m.val s.val x.1) :=
      Links.owner_name ..
    have same : sw = uv := by
      rcases p with a|x <;> rcases q with b|y
      · have e := (Wire.lateBell.inj named).2.2
        exact congrArg Prod.fst (endpoint_injective (rs.get i) m (a₁ := (sw,a)) (a₂ := (uv,b)) e)
      · have e := congrArg Links.owner named
        change none = Links.owner (pathName _ _ _ _ _ _) at e
        rw [own] at e; cases e
      · have e := congrArg Links.owner named
        change Links.owner (pathName _ _ _ _ _ _) = none at e
        rw [own] at e; cases e
      · have e := congrArg Links.owner named
        change Links.owner (pathName _ _ _ _ _ _) = Links.owner (pathName _ _ _ _ _ _) at e
        rw [own,own] at e
        exact Subtype.ext (congrArg Links.Id.swap (Option.some.inj e))
    cases same
    exact congrArg (Sigma.mk (⟨i,m,sw⟩ : Group rs)) ((groupMap cut ls rs ⟨i,m,sw⟩).injective eq)

noncomputable def groupList := (Finset.univ : Finset (Group rs)).toList

noncomputable abbrev localProgram (g : Group rs) := circuit (selectors cut ls (rs.get g.1) g.2.1 g.2.2)

noncomputable def allCopies (unique : (rs.map OldSite.id).Nodup) :=
  FamilyPreparation.program (Area cut ls rs) (disjointPlacement cut ls rs unique)
    (groupList rs) (Finset.nodup_toList _) (localProgram cut ls rs)

theorem allCopies_depth (unique : (rs.map OldSite.id).Nodup) : depth (allCopies cut ls rs unique) ≤ 5 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => le_rfl)

/-- The full matrix column on every input assignment keeps all unused wires.
Linearity determines the action on inputs entangled across transpositions. -/
theorem allCopies_basis (unique : (rs.map OldSite.id).Nodup) (x : Preparation.PaperRaw cut ls rs → Bool) :
    let G := Area cut ls rs
    let addr := disjointPlacement cut ls rs unique
    let js := groupList rs
    let e := FamilyPreparation.layout G addr js (Finset.nodup_toList _)
    run (allCopies cut ls rs unique) (NativeBank.basis x) = relabel e
      (tensor (product G (fun g => run (localProgram cut ls rs g)
        (NativeBank.basis fun w => x (addr ⟨g,w⟩))) js)
        (NativeBank.basis fun q => x q.val)) :=
  FamilyPreparation.program_basis _ _ _ _ _ _


/-- Full coherent action, including correlations between different
transpositions, on a complete prepared block. -/
theorem allCopies_exact (unique : (rs.map OldSite.id).Nodup) (ψ : Ket (Preparation.PaperRaw cut ls rs)) :
    let G := Area cut ls rs
    let addr := disjointPlacement cut ls rs unique
    let js := groupList rs
    let e := FamilyPreparation.layout G addr js (Finset.nodup_toList _)
    run (allCopies cut ls rs unique) ψ =
      ∑ x : Preparation.PaperRaw cut ls rs → Bool, ψ x • relabel e
        (tensor (product G (fun g =>
          let src := selectors cut ls (rs.get g.1) g.2.1 g.2.2
          let basisInput := NativeBank.basis fun w => x (addr ⟨g,w⟩)
          ∑ xx : Bool, ∑ zz : Bool, tensor (bell xx zz) (fun r =>
            coefficient basisInput xx zz (fun q => xor (r q) (tapped src (bits xx zz) q)))) js)
          (NativeBank.basis fun q => x q.val)) := by
  classical
  dsimp only
  have expansion : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y; simp [Finset.sum_apply,Pi.smul_apply,NativeBank.basis,mul_ite]
  conv_lhs => rw [←linearRun_apply,expansion,map_sum]
  simp only [map_smul,linearRun_apply,allCopies_basis,localProgram,entangled]

end DepthReduction.ProbeProgram.Load
