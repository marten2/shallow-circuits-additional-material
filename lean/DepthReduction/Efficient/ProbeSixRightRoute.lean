module

public import DepthReduction.Efficient.ProbeSixFourierPorts
public import DepthReduction.Efficient.DirectSixFactorySplit

/-! # The occupied right mask through the Bell loader and native detector reads -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Bank Pairing ProbeProgram.Links SiteCompiler
open Pairing.Preparation.SlotSupport (coefficient)
open Pairing.Preparation.SiteBellReadout (atNat oddPorts)
open RightReadout (Swap Idle delta hot endpoint)
open ProbeProgram
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (m : Masks (rs.get i))

abbrev EigenLabels := Swap m.val → Bool × Bool

local notation "N" => (2^arity rs i)

/-- The two physical endpoints of a transposition in the occupied mask. -/
def occupiedPair (e : Swap m.val) (q : ZMod N) : SwapReadout.PairKet :=
  fun a b => delta (hot q (endpoint e false)) a * delta (hot q (endpoint e true)) b

/-- The detector rows act on private copies of the transposition's two
Bell eigenbits. Each actual generated predicate is retained. -/
def copiedJobWeight (v : Wire → Bool) (e : Swap m.val) (l : Bool × Bool) : ℂ :=
  ∏ p : GroupIndex cut ls rs i m,
    jobWeight cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v l.1 l.2

/-- The physical loader leaves a coherent Bell ket on every endpoint pair.
It fixes the corresponding job input eigenbits and preserves idle positions. -/
def loadedMaskWeight (q : ZMod N) (l : EigenLabels rs i m) (y : Fin N → Bool) : ℂ :=
  (∏ e : Swap m.val, SwapReadout.encode (occupiedPair rs i m e q) (l e).1 (l e).2 *
    Load.bell (l e).1 (l e).2 (fun b => y (endpoint e b))) *
    ∏ p : Idle m.val, delta (hot q p.val) (y p.val)

private theorem copied_group_row (v : Wire → Bool) (e : Swap m.val) (a b : Bool) :
    groupRow cut ls rs i m (groupIndex rs i m e) v
      (Load.tapped (copySource cut ls rs i m) (Load.bits a b)) =
      copiedJobWeight cut ls rs i m v e (a,b) := by
  unfold groupRow copiedJobWeight
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro p _
  rfl

private theorem mask_pair_loader (v : Wire → Bool) (e : Swap m.val) (q : ZMod N) (y : Fin N → Bool) :
    maskPair cut ls rs i m e v (occupiedPair rs i m e q) (y (endpoint e false)) (y (endpoint e true)) =
      ∑ l : Bool × Bool,
        copiedJobWeight cut ls rs i m v e l *
          (SwapReadout.encode (occupiedPair rs i m e q) l.1 l.2 *
            Load.bell l.1 l.2 (fun b => y (endpoint e b))) := by
  rw [maskPair, RightReadout.loaded_row, SwapReadout.decode, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [copied_group_row]
  simp only [Load.bell]
  ring

/-- The simultaneous physical mask matrix is the sum over the shared
Bell sectors with the actual native detector weights. -/
theorem mask_matrix_loader (v : Wire → Bool) (q : ZMod N) (y : Fin N → Bool) :
    maskMatrix cut ls rs i m v q y =
      ∑ l : EigenLabels rs i m, (∏ e : Swap m.val, copiedJobWeight cut ls rs i m v e (l e)) *
        loadedMaskWeight rs i m q l y := by
  rw [maskMatrix]
  let f (e : Swap m.val) (l : Bool × Bool) :=
    copiedJobWeight cut ls rs i m v e l *
      (SwapReadout.encode (occupiedPair rs i m e q) l.1 l.2 *
        Load.bell l.1 l.2 (fun b => y (endpoint e b)))
  let idle : ℂ := ∏ p : Idle m.val, delta (hot q p.val) (y p.val)
  calc
    _ = (∏ e : Swap m.val, ∑ l : Bool × Bool, f e l) * idle :=
      congrArg (· * idle) (Finset.prod_congr rfl (fun e _ => mask_pair_loader cut ls rs i m v e q y))
    _ = (∑ l : EigenLabels rs i m, ∏ e : Swap m.val, f e (l e)) * idle :=
      congrArg (· * idle) (Fintype.prod_sum f)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      simp only [f, Finset.prod_mul_distrib, loadedMaskWeight, idle, mul_assoc]

/-- All physical right factors in their circuit order. The loaded Bell
state is first read by the odd-side H, while the copied detector jobs
supply one product of normalized factors on their common Bell sectors.
The final readout uses the default graph and the complete mask Fourier row. -/
theorem mask_branch_route (v : Wire → Bool) (q : ZMod N) :
    let r := right cut ls (rs.get i)
    maskBranch cut ls rs i m v q =
      ∑ l : EigenLabels rs i m,
        (∏ e : Swap m.val, copiedJobWeight cut ls rs i m v e (l e)) *
        ∑ z : Fin N → Bool, (Slots.phase (PreparationGraph.bit
          (matching N (m.val.length%2 == 1) false) (atNat z)) *
          coefficient z (fun j => v (r.bell m.val j.val))) *
          ∑ y : Fin N → Bool, CutKernel.entries (oddPorts N) y z * loadedMaskWeight rs i m q l y := by
  dsimp only
  rw [mask_branch_matrix]
  simp only [mask_matrix_loader, Finset.mul_sum]
  let read (z : Fin N → Bool) :=
    Slots.phase (PreparationGraph.bit (matching N (m.val.length%2 == 1) false) (atNat z)) *
      coefficient z (fun j => v ((right cut ls (rs.get i)).bell m.val j.val))
  let h (y z : Fin N → Bool) := CutKernel.entries (oddPorts N) y z
  let detector (l : EigenLabels rs i m) :=
    ∏ e : Swap m.val, copiedJobWeight cut ls rs i m v e (l e)
  let f (z y : Fin N → Bool) (l : EigenLabels rs i m) :=
    read z * (h y z * (detector l * loadedMaskWeight rs i m q l y))
  change (∑ z : Fin N → Bool, ∑ y : Fin N → Bool, ∑ l : EigenLabels rs i m, f z y l) = _
  calc
    _ = ∑ z : Fin N → Bool, ∑ l : EigenLabels rs i m, ∑ y : Fin N → Bool, f z y l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ l : EigenLabels rs i m, ∑ z : Fin N → Bool, ∑ y : Fin N → Bool, f z y l :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      unfold f
      ring

/-- Each numbered detector belongs to a unique receiving mask and physical
endpoint transposition. The same reindexing works for arbitrary weights. -/
def jobsByMask :
    ((i : Fin rs.length) × (m : Masks (rs.get i)) × Swap m.val × GroupIndex cut ls rs i m) ≃
      Jobs cut ls rs :=
  Equiv.sigmaCongrRight fun i =>
    Equiv.sigmaCongrRight fun m =>
      Equiv.prodCongr (Pairing.Preparation.SiteReadout.Right.swapEquiv rs i m) (Equiv.refl _)

theorem job_product_by_mask {M : Type} [CommMonoid M] (f : Jobs cut ls rs → M) :
    (∏ j : Jobs cut ls rs, f j) =
      ∏ i : Fin rs.length, ∏ m : Masks (rs.get i), ∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m,
        f (groupJob cut ls rs i m (groupIndex rs i m e) p) := by
  rw [← (jobsByMask cut ls rs).prod_comp f]
  simp only [Fintype.prod_sigma, Fintype.prod_prod_type]
  rfl

abbrev MaskJobWords := Swap m.val → GroupIndex cut ls rs i m → Ports → Bool

/-- Normalized graph and Fourier coefficient of the copied detector word. -/
def jobFourierEntry (j : Jobs cut ls rs) (v : Wire → Bool) (z : Ports → Bool) : ℂ :=
  let t := jobSelectors cut ls rs j
  Slots.phase (eval (signs (List.finRange t.length)) (Sum.elim (v ∘ t.get) z)) *
    coefficient z (jobWord cut ls rs j v)

def jobWarmupWeight (l : Bool × Bool) (z : Ports → Bool) : ℂ :=
  if z 0 = l.1 ∧ z 1 = l.2 then Slots.scale^4 else 0

theorem job_warmup_weight_eq (l : Bool × Bool) (z : Ports → Bool) :
    run Placement.portWarmup (NativeBank.basis (Placement.eigenWord l.1 l.2)) z = jobWarmupWeight l z :=
  Placement.portWarmup_exact l.1 l.2 z

/-- Before the recorded cubic phases, the Bell loader, detector warmup
and odd-side H give the following right mask input column. -/
def maskRouteInput (q : ZMod N) (z : Fin N → Bool) (u : MaskJobWords cut ls rs i m) : ℂ :=
  ∑ l : EigenLabels rs i m,
    (∑ y : Fin N → Bool, CutKernel.entries (oddPorts N) y z * loadedMaskWeight rs i m q l y) *
      ∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m, jobWarmupWeight (l e) (u e p)

private theorem copied_jobs_readout (v : Wire → Bool) (l : EigenLabels rs i m) :
    (∑ u : MaskJobWords cut ls rs i m,
      (∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m,
        jobFourierEntry cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v (u e p)) *
      (∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m, jobWarmupWeight (l e) (u e p))) =
      ∏ e : Swap m.val, copiedJobWeight cut ls rs i m v e (l e) := by
  let f (e : Swap m.val) (p : GroupIndex cut ls rs i m) (z : Ports → Bool) :=
    jobFourierEntry cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v z *
      jobWarmupWeight (l e) z
  simp only [← Finset.prod_mul_distrib]
  change (∑ u : MaskJobWords cut ls rs i m, ∏ e, ∏ p, f e p (u e p)) = _
  have separate := (Fintype.prod_sum (fun (e : Swap m.val)
      (u : GroupIndex cut ls rs i m → Ports → Bool) => ∏ p, f e p (u p))).symm
  rw [separate]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Fintype.prod_sum (f e), copiedJobWeight]
  apply Finset.prod_congr rfl
  intro p _
  rw [job_weight_matrix]
  apply Finset.sum_congr rfl
  intro z _
  simp only [f, jobFourierEntry, jobWarmupWeight]
  ac_rfl

set_option maxHeartbeats 700000 in
/-- The actual normalized computational column, including both the
right-mask and detector graph phases and all their H reads, contracts
to the standard native branch on the occupied numbered mask. -/
theorem mask_route_contraction (v : Wire → Bool) (q : ZMod N) :
    let r := right cut ls (rs.get i)
    (∑ z : Fin N → Bool, ∑ u : MaskJobWords cut ls rs i m,
      (Slots.phase (PreparationGraph.bit (matching N (m.val.length%2 == 1) false) (atNat z)) *
        coefficient z (fun j => v (r.bell m.val j.val))) *
      ((∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m,
        jobFourierEntry cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v (u e p)) *
        maskRouteInput cut ls rs i m q z u)) =
    maskBranch cut ls rs i m v q := by
  intro r
  let read (z : Fin N → Bool) :=
    Slots.phase (PreparationGraph.bit (matching N (m.val.length%2 == 1) false) (atNat z)) *
      coefficient z (fun j => v (r.bell m.val j.val))
  let bell (l : EigenLabels rs i m) (z : Fin N → Bool) :=
    ∑ y : Fin N → Bool, CutKernel.entries (oddPorts N) y z * loadedMaskWeight rs i m q l y
  let warm (l : EigenLabels rs i m) (u : MaskJobWords cut ls rs i m) :=
    ∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m, jobWarmupWeight (l e) (u e p)
  let onJobs (u : MaskJobWords cut ls rs i m) :=
    ∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m,
      jobFourierEntry cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v (u e p)
  let f (z : Fin N → Bool) (u : MaskJobWords cut ls rs i m) (l : EigenLabels rs i m) :=
    read z * (onJobs u * (bell l z * warm l u))
  change (∑ z : Fin N → Bool, ∑ u : MaskJobWords cut ls rs i m,
    read z * (onJobs u * ∑ l : EigenLabels rs i m, bell l z * warm l u)) = _
  simp only [Finset.mul_sum]
  change (∑ z : Fin N → Bool, ∑ u : MaskJobWords cut ls rs i m, ∑ l : EigenLabels rs i m,
    f z u l) = _
  calc
    _ = ∑ z : Fin N → Bool, ∑ l : EigenLabels rs i m, ∑ u : MaskJobWords cut ls rs i m, f z u l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ l : EigenLabels rs i m, ∑ z : Fin N → Bool, ∑ u : MaskJobWords cut ls rs i m, f z u l :=
      Finset.sum_comm
    _ = ∑ l : EigenLabels rs i m, ∑ z : Fin N → Bool, (read z * bell l z) *
        ∑ u : MaskJobWords cut ls rs i m, onJobs u * warm l u := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [f]
      ring
    _ = _ := by
      rw [mask_branch_route]
      have jobs (l : EigenLabels rs i m) := copied_jobs_readout cut ls rs i m v l
      change (∑ l : EigenLabels rs i m, ∑ z : Fin N → Bool,
        (read z * bell l z) * ∑ u : MaskJobWords cut ls rs i m, onJobs u * warm l u) =
        ∑ l : EigenLabels rs i m, (∏ e, copiedJobWeight cut ls rs i m v e (l e)) *
          ∑ z : Fin N → Bool, read z * bell l z
      simp only [onJobs, warm, jobs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      exact mul_comm ..

/-- One raw right-mask field contains the mask word and the six-port words
of every detector using its transpositions. -/
abbrev MaskRouteField := (Fin N → Bool) × MaskJobWords cut ls rs i m

abbrev RightSiteFields := (i : Fin rs.length) →
  (Fin (arity rs i) → Bool) × ((m : Masks (rs.get i)) → MaskRouteField cut ls rs i m)

/-- The raw right word may equivalently be summed by sites, masks and
their detector occurrences, with each computational coordinate independent. -/
def rightWordFields :
    ((RightPorts rs ⊕ (Jobs cut ls rs × Ports)) → Bool) ≃ RightSiteFields cut ls rs where
  toFun z i :=
    (fun d => z (.inl ⟨i,.inl d⟩), fun m =>
      (fun p => z (.inl ⟨i,.inr (Preparation.SiteReadout.Right.bitsMask rs i m,p)⟩),
        fun sw k p => z (.inr (groupJob cut ls rs i m (groupIndex rs i m sw) k,p))))
  invFun u
    | .inl ⟨i,.inl d⟩ => (u i).1 d
    | .inl ⟨i,.inr (m,p)⟩ =>
      ((u i).2 (Preparation.SiteReadout.Right.maskId (rs.get i) m)).1 p
    | .inr (j,p) =>
      let a := (jobsByMask cut ls rs).symm j
      ((u a.1).2 a.2.1).2 a.2.2.1 a.2.2.2 p
  left_inv z := by
    funext p
    rcases p with ⟨i,d|⟨m,p⟩⟩|⟨j,p⟩
    · rfl
    · exact congrArg (fun h => z (.inl ⟨i,.inr (h,p)⟩))
        (Preparation.SiteReadout.Right.bitsMask_id rs i m)
    · have e := (jobsByMask cut ls rs).apply_symm_apply j
      exact congrArg (fun k => z (.inr (k,p))) e
  right_inv u := by
    funext i
    apply Prod.ext
    · rfl
    · funext m
      apply Prod.ext
      · funext p
        exact congrArg (fun h => ((u i).2 h).1 p)
          (Preparation.SiteReadout.Right.maskId_bits rs i m)
      · funext sw k p
        have e := (jobsByMask cut ls rs).symm_apply_apply ⟨i,m,sw,k⟩
        exact congrArg (fun a => ((u a.1).2 a.2.1).2 a.2.2.1 a.2.2.2 p) e

private theorem phase_graph_cat {T : Type} (xs : List T) (g : T → PreparationGraph.Edges Wire)
    (x : Wire → Bool) :
    Slots.phase (PreparationGraph.bit (xs.flatMap g) x) =
      (xs.map fun q => Slots.phase (PreparationGraph.bit (g q) x)).prod := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.flatMap_cons, PreparationGraph.bit_append, List.map_cons, List.prod_cons, ← ih]
    cases PreparationGraph.bit (g q) x <;> cases PreparationGraph.bit (xs.flatMap g) x <;>
      norm_num [Slots.phase]

/-- The right graph on real named wires is the product of the default
Bell phases used in the individual occupied mask contractions. -/
theorem right_site_graph_masks (x : Wire → Bool) :
    let R := right cut ls (rs.get i)
    Slots.phase (PreparationGraph.bit (Pairing.bellEdges (arity rs i) R.bell) x) =
      ∏ m : Masks (rs.get i),
        Slots.phase (PreparationGraph.bit (matching N (m.val.length%2 == 1) false)
          (atNat (fun j : Fin N => x (R.bell m.val j.val)))) := by
  intro R
  let f (sub : List (Fin (arity rs i))) :=
    Slots.phase (PreparationGraph.bit ((matching N (sub.length%2 == 1) false).map
      (fun e => (R.bell sub e.1,R.bell sub e.2))) x)
  have nd : (subsets (arity rs i)).Nodup := (List.nodup_finRange _).sublists.filter _
  rw [Pairing.bellEdges,phase_graph_cat]
  change ((subsets (arity rs i)).map f).prod = _
  rw [← List.prod_toFinset f nd, Finset.prod_subtype (p := fun sub => sub ∈ (subsets (arity rs i)).toFinset)
    _ (by simp) f]
  apply Finset.prod_congr rfl
  intro m _
  apply congrArg Slots.phase
  unfold PreparationGraph.bit
  rw [List.map_map]
  apply congrArg Junction.parity
  apply List.map_congr_left
  intro e hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  have lo : 2*d < N := by
    have := List.mem_range.mp hd
    omega
  have hi : SiteCompiler.B N (2*d) < N := Nat.mod_lt _ (by positivity)
  simp only [Function.comp_apply, Bool.false_eq_true, ite_false, atNat, dite_eq_left lo, dite_eq_left hi]

def maskRouteCoefficient (v : Wire → Bool) (q : ZMod N) (z : MaskRouteField cut ls rs i m) : ℂ :=
  let R := right cut ls (rs.get i)
  (Slots.phase (PreparationGraph.bit (matching N (m.val.length%2 == 1) false) (atNat z.1)) *
      coefficient z.1 (fun j => v (R.bell m.val j.val))) *
    ((∏ e : Swap m.val, ∏ p : GroupIndex cut ls rs i m,
      jobFourierEntry cut ls rs (groupJob cut ls rs i m (groupIndex rs i m e) p) v (z.2 e p)) *
      maskRouteInput cut ls rs i m q z.1 z.2)

/-- Retain the original data exit and sum every mask and job word of
the receiving site. This is the actual right factor in the occupied
round coefficient. -/
theorem receiving_route_matrix (v : Wire → Bool) (a : Fin (arity rs i) → Bool)
    (q : Pairing.Preparation.SiteReadout.Left.Locations (arity rs i)) :
    let out := v ∘ (right cut ls (rs.get i)).exit
    (∑ x : Fin (arity rs i) → Bool,
      ∑ u : (m : Masks (rs.get i)) → MaskRouteField cut ls rs i m,
      (coefficient x out * NativeBank.basis a x) *
      ∏ m, maskRouteCoefficient cut ls rs i m v (q (Pairing.Preparation.SiteReadout.Right.bitsMask rs i m)) (u m)) =
    (receivingSite cut ls rs i v).matrix a q := by
  intro out
  let kernel (m : Masks (rs.get i)) := maskRouteCoefficient cut ls rs i m v
    (q (Pairing.Preparation.SiteReadout.Right.bitsMask rs i m))
  let exit (x : Fin (arity rs i) → Bool) := coefficient x out * NativeBank.basis a x
  have exit_sum : ∑ x, exit x = coefficient a out := by
    simp only [exit,NativeBank.basis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have each (m : Masks (rs.get i)) :
      ∑ z : MaskRouteField cut ls rs i m, kernel m z =
      maskBranch cut ls rs i m v (q (Pairing.Preparation.SiteReadout.Right.bitsMask rs i m)) := by
    rw [Fintype.sum_prod_type]
    exact mask_route_contraction cut ls rs i m v _
  change (∑ x, ∑ u : (m : Masks (rs.get i)) → MaskRouteField cut ls rs i m,
    exit x * ∏ m, kernel m (u m)) = _
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have prodTerm := (Fintype.prod_sum kernel).symm
  rw [exit_sum, prodTerm]
  simp only [each]
  exact (receiving_matrix_numbered cut ls rs i v a q).symm

/-- The full raw right and detector word of a numbered block sums to the
product of its exact occupied receiving-site matrices. -/
theorem right_raw_route_matrix (v : Wire → Bool)
    (a : (i : Fin rs.length) → Fin (arity rs i) → Bool)
    (q : (i : Fin rs.length) → Preparation.SiteReadout.Left.Locations (arity rs i)) :
    (∑ z : (RightPorts rs ⊕ (Jobs cut ls rs × Ports)) → Bool,
      ∏ i : Fin rs.length,
        let f := rightWordFields cut ls rs z i
        let out := v ∘ (right cut ls (rs.get i)).exit
        (coefficient f.1 out * NativeBank.basis (a i) f.1) *
          ∏ m : Masks (rs.get i), maskRouteCoefficient cut ls rs i m v
            (q i (Preparation.SiteReadout.Right.bitsMask rs i m)) (f.2 m)) =
    ∏ i : Fin rs.length, (receivingSite cut ls rs i v).matrix (a i) (q i) := by
  let term (i : Fin rs.length) (f : (Fin (arity rs i) → Bool) ×
      ((m : Masks (rs.get i)) → MaskRouteField cut ls rs i m)) : ℂ :=
    let out := v ∘ (right cut ls (rs.get i)).exit
    (coefficient f.1 out * NativeBank.basis (a i) f.1) *
      ∏ m : Masks (rs.get i), maskRouteCoefficient cut ls rs i m v
        (q i (Preparation.SiteReadout.Right.bitsMask rs i m)) (f.2 m)
  let f (z : RightSiteFields cut ls rs) : ℂ := ∏ i, term i (z i)
  change (∑ z, f (rightWordFields cut ls rs z)) = _
  rw [(rightWordFields cut ls rs).sum_comp f]
  change (∑ z : RightSiteFields cut ls rs, ∏ i, term i (z i)) = _
  rw [← Fintype.prod_sum term]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  exact receiving_route_matrix cut ls rs i v (a i) (q i)

end

namespace Placement

open RoundLayout CubicPreparation
open Preparation.SiteReadout

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def rightMaskRaw (m : NumberedMask ps) (j : MaskData ps m) : SixRoundRaw ps cut m.1 :=
  rightFourierPorts (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
    (number_unique (2*m.1.val+1) (bankAt ps (2*m.1.val+1)))
    (.inl ⟨m.2.1,.inr (Right.bitsMask (rightSites ps m.1) m.2.1 m.2.2,j)⟩)

theorem right_mask_raw_name (m : NumberedMask ps) (j : MaskData ps m) :
    sixRoundName ps cut m.1 (.inl (rightMaskRaw ps cut m j)) = maskName ps ⟨m,j⟩ := by
  change sixName (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
    (rightMaskRaw ps cut m j) = _
  rw [rightMaskRaw, right_fourier_port_name]
  change Wire.lateBell (maskSite ps m).id
    ((maskPositions _ (Right.bitsMask (rightSites ps m.1) m.2.1 m.2.2).val).map Fin.val) j.val = _
  rw [Right.bitsMask_sub]
  rfl

/-- The corresponding address of the very same mask wire in the actual
cubic block layout, including idle mask positions. -/
theorem right_mask_raw_address (m : NumberedMask ps) (j : MaskData ps m) :
    sixRoundAddresses ps cut ⟨m.1,.inl (.inl (rightMaskRaw ps cut m j))⟩ =
      .inl (fromPhysical ps cut (maskPort ps cut ⟨m,j⟩)) := by
  obtain ⟨w,atPort,named⟩ := maskPort_named ps cut ⟨m,j⟩
  rw [atPort,six_round_addresses_named]
  have same : sixRoundNamed ps cut ⟨m.1,.inl (rightMaskRaw ps cut m j)⟩ = w :=
    Subtype.ext ((right_mask_raw_name ps cut m j).trans named.symm)
  rw [same]

/-- The actual preparation's incoming H clock reads exactly the odd
endpoints of each physical right Bell mask. -/
theorem right_mask_initial_h (m : NumberedMask ps) (j : MaskData ps m) :
    oneHotBellMask ps cut (maskPort ps cut ⟨m,j⟩) = (j.val%2 == 1) := by
  obtain ⟨w,atPort,named⟩ := maskPort_named ps cut ⟨m,j⟩
  rw [atPort]
  change BlockBasis.select false w.val = _
  rw [named]
  rfl

theorem detector_initial_h (j : RoundJob ps cut) (p : Local ps cut j) :
    oneHotBellMask ps cut (embed ps cut ⟨j,p⟩) = false := by
  rcases p with (p|p)|p
  · rw [embed_selector]
    rfl
  · rw [embed_port]
    rfl
  · rw [embed_work]
    rfl

/-- The actual loader assigned to the given physical transposition. -/
def rightMaskGroup (m : NumberedMask ps) (e : Swap m.2.2.val) : RoundGroup ps :=
  ⟨m.1,m.2.1,m.2.2,groupIndex (rightSites ps m.1) m.2.1 m.2.2 e⟩

private theorem right_loader_input (t : SignTuples ps) (m : NumberedMask ps) (e : Swap m.2.2.val) :
    placedSampleWord ps cut t ∘ loadPort ps cut (rightMaskGroup ps m e) =
      Sum.elim (fun b => hot (tupleMaskInput ps t m) (endpoint e b)) (fun _ => false) := by
  funext p
  cases p with
  | inl b =>
    change placedSampleWord ps cut t (dataPort ps cut (rightMaskGroup ps m e) b) = _
    exact (congrArg (placedSampleWord ps cut t) (maskPort_endpoint ps cut m e b).symm).trans
      (sample_mask_hot ps cut t m (endpoint e b))
  | inr q =>
    obtain ⟨p,b⟩ := q
    exact sampled_detector_blank ps cut t _ _

private theorem pair_basis_delta (w : Bool → Bool) (a b : Bool) :
    NativeBank.basis w (Load.bits a b) = delta (w false) a * delta (w true) b := by
  have eq : Load.bits a b = w ↔ a = w false ∧ b = w true := by
    constructor
    · intro h
      exact ⟨congrFun h false, congrFun h true⟩
    · rintro ⟨x,y⟩
      funext p
      cases p <;> assumption
  simp only [NativeBank.basis, delta, eq]
  by_cases ha : a = w false <;> by_cases hb : b = w true <;> simp [ha,hb]

/-- The very same physical group loader, on the actual occupied tuple
and blank copy coordinates, creates the Bell eigenstate and eigenbit
deltas that enter the local mask route. -/
theorem placed_mask_loader_column (t : SignTuples ps) (m : NumberedMask ps) (e : Swap m.2.2.val)
    (w : LoadArea ps cut (rightMaskGroup ps m e) → Bool) :
    let g := rightMaskGroup ps m e
    let q := tupleMaskInput ps t m
    run (localLoader ps cut g) (NativeBank.basis (placedSampleWord ps cut t ∘ loadPort ps cut g)) w =
      ∑ l : Bool × Bool,
        (SwapReadout.encode (occupiedPair (rightSites ps m.1) m.2.1 m.2.2 e q) l.1 l.2 *
          Load.bell l.1 l.2 (w ∘ Sum.inl)) *
        NativeBank.basis (Load.tapped (inputSource ps cut g) (Load.bits l.1 l.2)) (w ∘ Sum.inr) := by
  intro g q
  let data : Bool → Bool := fun b => hot q (endpoint e b)
  let src := inputSource ps cut g
  have input : placedSampleWord ps cut t ∘ loadPort ps cut g =
      Sum.elim data (fun _ => false) := right_loader_input ps cut t m e
  rw [input, NativeBank.tensor_basis]
  change run (Load.circuit src) (tensor (NativeBank.basis data) (NativeBank.basis fun _ => false)) w = _
  rw [Load.coherent, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor]
  have pair :
      (fun a b => NativeBank.basis data (Load.bits a b)) =
        occupiedPair (rightSites ps m.1) m.2.1 m.2.2 e q := by
    funext a b
    exact pair_basis_delta data a b
  rw [pair]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc]
  congr 2
  have eq : (fun p => xor ((w ∘ Sum.inr) p) (Load.tapped src (Load.bits a b) p)) = (fun _ => false) ↔
      w ∘ Sum.inr = Load.tapped src (Load.bits a b) := by
    simp [funext_iff]
  simp only [NativeBank.basis]
  split
  next h =>
    split
    next _ => rfl
    next notCopied => exact (notCopied (eq.mp h)).elim
  next h =>
    split
    next copied => exact (h (eq.mpr copied)).elim
    next _ => rfl

end
end Placement
end DepthReduction.Efficient.ProbeSix
