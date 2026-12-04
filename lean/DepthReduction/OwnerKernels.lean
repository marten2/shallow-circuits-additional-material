module

public import DepthReduction.ResourceProduct

/-! # Factoring native preparation matrices across owners

A disjoint family of native programs may allocate several regions to the
same owner. Matrix entries factor over the owners even after composing
such families, with all unused wires accounted for by basis deltas. -/

@[expose] public section
namespace DepthReduction.Circuit.OwnerKernels
open NativeBank FamilyPreparation
noncomputable section
variable {I B J : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
variable (F : I → Type) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] (e : ((i : I) × F i) ≃ B)

abbrev Bit (W : Type) := W → Bool
abbrev Kernel (W : Type) := Bit W → Bit W → ℂ
def restrict (i : I) (x : Bit B) : Bit (F i) := fun q => x (e ⟨i,q⟩)

def extend (i : I) (x : Bit (F i)) (q : B) : Bool :=
  let z := e.symm q
  if h : z.1 = i then x (h ▸ z.2) else false

omit [Fintype I] [DecidableEq B] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem extend_restrict (i) (x : Bit B) (q) (same : (e.symm q).1 = i) :
    extend F e i (restrict F e i x) q = x q := by
  unfold extend
  generalize h : e.symm q = v at same ⊢
  rcases v with ⟨j,u⟩; change j = i at same; subst j
  simp only [dite_true,restrict]
  exact congrArg x ((congrArg e h).symm.trans (e.apply_symm_apply q))

def factors (k : Kernel B) (f : (i : I) → Kernel (F i)) :=
  ∀ x y, k x y = ∏ i, f i (restrict F e i x) (restrict F e i y)

def wordEquiv : Bit B ≃ ((i : I) → Bit (F i)) := (e.symm.arrowCongr (Equiv.refl Bool)).trans
  (Equiv.piCurry (fun (i : I) (_ : F i) => Bool))

def convolve {U : Type} [Fintype U] [DecidableEq U] (a b : Kernel U) : Kernel U := fun x y => ∑ z, a x z * b z y

theorem compose [Fintype B] {k l : Kernel B} {f g : (i : I) → Kernel (F i)}
    (fk : factors F e k f) (fl : factors F e l g) :
    factors F e (convolve k l) (fun i => convolve (f i) (g i)) := by
  intro x y
  unfold convolve
  rw [Fintype.prod_sum,← (wordEquiv F e).sum_comp]
  apply Finset.sum_congr rfl; intro z _
  rw [fk,fl,← Finset.prod_mul_distrib]; rfl

open scoped Classical in
theorem program_comp [Fintype B] (p q : Program B) (x y : Bit B) :
    run (p ++ q) (basis x) y = convolve (fun a b => run p (basis a) b) (fun a b => run q (basis a) b) x y := by
  classical
  rw [run_append]
  let η := run p (basis x)
  have span : η = ∑ b, η b • basis b := by funext v; simp [basis,mul_ite,Finset.sum_apply]
  change run q η y = _
  conv_lhs => rw [← linearRun_apply,span,map_sum]
  simp only [convolve,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply,η]

variable (W : J → Type) [∀ j, DecidableEq (W j)] (addr : ((j : J) × W j) ↪ B)
variable (ids : List J) (nd : ids.Nodup) (p : (j : J) → Program (W j)) (home : J → I)

def member (j : J) (x y : Bit B) :=
  run (p j) (basis (fun w => x (addr ⟨j,w⟩))) (fun w => y (addr ⟨j,w⟩))

open scoped Classical in
def piece (i : I) (x y : Bit (F i)) : ℂ :=
  (ids.map fun j => if home j = i then member W addr p j (extend F e i x) (extend F e i y) else 1).prod *
  (∏ q : F i, if e ⟨i,q⟩ ∈ Set.range (embedding W addr ids nd) then 1 else if y q = x q then 1 else 0)

private theorem partition_list (xs : List J) (k : J → ℂ) :
    (∏ i : I, (xs.map fun j => if home j = i then k j else 1).prod) = (xs.map k).prod := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    simp only [List.map_cons,List.prod_cons,Finset.prod_mul_distrib,ih]
    simp

omit [∀ i, DecidableEq (F i)] in
theorem family (scope : ∀ j w, (e.symm (addr ⟨j,w⟩)).1 = home j) :
    factors F e (fun x y => run (program W addr ids nd p) (basis x) y) (piece F e W addr ids nd p home) := by
  classical
  intro x y
  let k := fun j => member W addr p j x y
  let keep (q : B) : ℂ := if q ∈ Set.range (embedding W addr ids nd) then 1 else if y q = x q then 1 else 0
  have inner (i : I) (j : J) (eq : home j = i) :
      member W addr p j (extend F e i (restrict F e i x)) (extend F e i (restrict F e i y)) = k j := by
    have v (a : Bit B) : (fun w => extend F e i (restrict F e i a) (addr ⟨j,w⟩)) = fun w => a (addr ⟨j,w⟩) :=
      funext fun w => extend_restrict F e i a _ ((scope j w).trans eq)
    unfold k member; rw [v,v]
  have group (i : I) : piece F e W addr ids nd p home i (restrict F e i x) (restrict F e i y) =
      (ids.map (fun j => if home j = i then k j else 1)).prod * ∏ q : F i, keep (e ⟨i,q⟩) := by
    unfold piece
    congr 2
    apply List.map_congr_left; intro j _
    by_cases h : home j = i <;> simp [h,inner]
  have idle : idleEntry W addr ids nd x y = ∏ b : (i : I) × F i, keep (e b) := by
    unfold idleEntry
    by_cases yes : ∀ q : Unused W addr ids nd, y q.val = x q.val
    · have eq : (fun q : Unused W addr ids nd => y q.val) = fun q => x q.val := funext yes
      rw [basis,ite_eq_left eq]
      symm; apply Finset.prod_eq_one
      intro b _; by_cases h : e b ∈ Set.range (embedding W addr ids nd)
      · simp only [keep,ite_eq_left h]
      · simp only [keep,ite_eq_right h,yes ⟨e b,h⟩,ite_true]
    · obtain ⟨q,bad⟩ := not_forall.mp yes
      have ne : (fun q : Unused W addr ids nd => y q.val) ≠ fun q => x q.val := fun eq => bad (congrFun eq q)
      rw [basis,ite_eq_right ne,eq_comm]
      apply Finset.prod_eq_zero (Finset.mem_univ (e.symm q.val))
      simp only [Equiv.apply_symm_apply,keep,ite_eq_right q.property,ite_eq_right bad]
  simp only [group,Finset.prod_mul_distrib,partition_list]
  rw [← Fintype.prod_sigma (fun b : (i : I) × F i => keep (e b)),← idle]
  exact program_entry W addr ids nd p x y

omit [Fintype I] [DecidableEq B] [∀ i, DecidableEq (F i)] in
open scoped Classical in
theorem empty_piece (scope : ∀ j w, (e.symm (addr ⟨j,w⟩)).1 = home j) (i : I) (away : ∀ j, home j ≠ i)
    (x y : Bit (F i)) : piece F e W addr ids nd p home i x y = basis x y := by
  classical
  have miss (q : F i) : e ⟨i,q⟩ ∉ Set.range (embedding W addr ids nd) := by
    rintro ⟨b,eq⟩
    let v := index W ids b
    have h := scope v.1 v.2
    change addr v = e ⟨i,q⟩ at eq
    rw [show (⟨v.1,v.2⟩ : (j : J) × W j) = v from rfl,eq,Equiv.symm_apply_apply] at h
    exact away _ h.symm
  have each (j : J) : (if home j = i then member W addr p j (extend F e i x) (extend F e i y) else 1) = 1 := ite_eq_right (away j)
  have off (q : F i) : (if e ⟨i,q⟩ ∈ Set.range (embedding W addr ids nd) then (1 : ℂ) else if y q = x q then 1 else 0) =
      (if y q = x q then 1 else 0) := ite_eq_right (miss q)
  simp only [piece,each,off]
  have ones (ls : List J) : (ls.map (fun _ => (1:ℂ))).prod = 1 := by induction ls <;> simp_all
  rw [ones,one_mul]
  by_cases eq : y = x
  · simp [eq,basis]
  · rw [basis,ite_eq_right eq]
    obtain ⟨w,bad⟩ : ∃ w, y w ≠ x w := by by_contra! all; exact eq (funext all)
    exact Finset.prod_eq_zero (f := fun q : F i => if y q = x q then (1 : ℂ) else 0) (Finset.mem_univ w) (ite_eq_right bad)

theorem convolve_id {U : Type} [Fintype U] [DecidableEq U] (k : Kernel U) :
    convolve (fun x y => basis x y) k = k := by
  classical
  funext x y; unfold convolve; rw [Finset.sum_eq_single x]
  · simp [basis]
  · intro t _ ne; simp [basis,ne]
  · simp

end
end DepthReduction.Circuit.OwnerKernels
