module

public import DepthReduction.FamilyPreparation
public import DepthReduction.LinearAction

/-! # Reversible basis actions of a disjoint placed family -/

@[expose] public section

namespace DepthReduction.Exact.PlacedReversibleRows

open Circuit NativeBank BigOperators

section Placement

variable {I B : Type} {W : I → Type} [DecidableEq B] [∀ i, DecidableEq (W i)]

omit [∀ i, DecidableEq (W i)] in
private theorem product_scale (is : List I) (z : I → ℂ) (ψ : (i : I) → Ket (W i)) :
    FamilyPreparation.product W (fun i => z i • ψ i) is =
      (is.map z).prod • FamilyPreparation.product W ψ is := by
  induction is with
  | nil => simp only [List.map_nil, List.prod_nil, one_smul, FamilyPreparation.product]
  | cons i is ih =>
    simp only [FamilyPreparation.product, ih, List.map_cons, List.prod_cons]
    funext v
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    change _ = (z i * (is.map z).prod) * (ψ i (v ∘ Sum.inl) * FamilyPreparation.product W ψ is (v ∘ Sum.inr))
    ring

/-- A disjoint placed family implements its member basis actions at
once, multiplying their phases and preserving the other wires. -/
theorem run_basis_scaled (place : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (W i)) (z : I → ℂ) (x y : B → Bool)
    (member : ∀ i, run (p i) (basis (fun w => x (place ⟨i, w⟩))) =
      z i • basis (fun w => y (place ⟨i, w⟩)))
    (outside : ∀ b : FamilyPreparation.Unused W place is nd, x b.val = y b.val) :
    run (FamilyPreparation.program W place is nd p) (basis x) = (is.map z).prod • basis y := by
  rw [FamilyPreparation.program_basis, funext member, product_scale,
    show (fun q : FamilyPreparation.Unused W place is nd => x q.val) =
      (fun q => y q.val) from funext outside,
    FamilyPreparation.product_basis W (fun z => y (place z))]
  simp only [show ∀ (t : ℂ) (f : Ket (FamilyPreparation.Bundle W is))
      (g : Ket (FamilyPreparation.Unused W place is nd)), tensor (t • f) g = t • tensor f g from
      fun t f g => funext fun v => by simp [tensor, mul_assoc],
    show ∀ (t : ℂ) (f : Ket (FamilyPreparation.Bundle W is ⊕ FamilyPreparation.Unused W place is nd)),
      relabel (FamilyPreparation.layout W place is nd) (t • f) =
        t • relabel (FamilyPreparation.layout W place is nd) f from fun _ _ => rfl,
    ← tensor_basis]
  apply congrArg ((is.map z).prod • ·)
  let e := FamilyPreparation.layout W place is nd
  have bits : Sum.elim ((fun z => y (place z)) ∘ FamilyPreparation.index W is)
      (fun q : FamilyPreparation.Unused W place is nd => y q.val) = y ∘ e := by
    funext j
    cases j <;> rfl
  rw [bits]
  funext z
  have same : z ∘ e = y ∘ e ↔ z = y := by
    constructor
    · intro h
      funext b
      simpa using congrFun h (e.symm b)
    · rintro rfl
      rfl
  classical
  change (if z ∘ e = y ∘ e then (1 : ℂ) else 0) = if z = y then 1 else 0
  by_cases h : z = y <;> simp only [same, h, ite_true, ite_false]

/-- A disjoint placed family with exact phases acts on the full basis. -/
theorem run_basis (place : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (W i)) (x y : B → Bool)
    (member : ∀ i, run (p i) (basis (fun w => x (place ⟨i, w⟩))) =
      basis (fun w => y (place ⟨i, w⟩)))
    (outside : ∀ b : FamilyPreparation.Unused W place is nd, x b.val = y b.val) :
    run (FamilyPreparation.program W place is nd p) (basis x) = basis y := by
  have one : (is.map (fun _ => (1 : ℂ))).prod = 1 := by induction is <;> simp_all
  simpa only [one, one_smul] using
    run_basis_scaled place is nd p (fun _ => 1) x y (fun i => by rw [member, one_smul]) outside

end Placement

section Clean

variable {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]

def zeroExtend (x : L → Bool) : L ⊕ A → Bool := Sum.elim x (fun _ => false)

omit [DecidableEq L] [DecidableEq A] in
theorem clean_basis (x : L → Bool) : cleanInput (A := A) (basis x) = basis (zeroExtend x) := by
  classical
  funext v
  have e : v = zeroExtend x ↔ (∀ a, v (.inr a) = false) ∧ v ∘ Sum.inl = x := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
    · rintro ⟨ha, hl⟩
      funext j
      rcases j with j | j
      · exact congrFun hl j
      · exact ha j
  by_cases h : ∀ a, v (.inr a) = false <;>
    by_cases hv : v ∘ Sum.inl = x <;> simp [cleanInput, basis, e, h, hv]

/-- Extend a basis-permutation proof with a common phase to arbitrary superpositions. -/
theorem of_basis_scaled (p : Program (L ⊕ A)) (e : Equiv.Perm (L → Bool)) (z : ℂ)
    (h : ∀ x, run p (cleanInput (A := A) (basis x)) = z • cleanInput (basis (e x)))
    (ψ : Ket L) :
    run p (cleanInput ψ) = z • cleanInput (ψ ∘ e.symm) := by
  classical
  have expand (φ : Ket L) :
      cleanInput (A := A) φ = ∑ x : L → Bool, φ x • cleanInput (A := A) (basis x) := by
    funext v
    by_cases hz : ∀ a : A, v (.inr a) = false
    · simp [cleanInput, hz, basis, Finset.sum_ite_eq, mul_ite]
    · simp [cleanInput, hz]
  rw [expand ψ, ← linearRun_apply, map_sum, expand (ψ ∘ e.symm), Finset.smul_sum]
  simp only [map_smul, linearRun_apply, h]
  exact Fintype.sum_equiv e _ _ (fun x => by simp [smul_smul, mul_comm])

/-- Extend an exact basis-permutation proof to arbitrary superpositions. -/
theorem of_basis (p : Program (L ⊕ A)) (e : Equiv.Perm (L → Bool))
    (h : ∀ x, run p (cleanInput (A := A) (basis x)) = cleanInput (basis (e x)))
    (ψ : Ket L) :
    run p (cleanInput ψ) = cleanInput (ψ ∘ e.symm) := by
  simpa only [one_smul] using of_basis_scaled p e 1 (fun x => by rw [h, one_smul]) ψ

end Clean

end DepthReduction.Exact.PlacedReversibleRows
