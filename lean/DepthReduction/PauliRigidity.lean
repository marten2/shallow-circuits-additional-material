module

public import DepthReduction.SeedSemantics
public import DepthReduction.CircuitInverse
public import DepthReduction.NativeBank

/-! # Recovering a unitary from its signed Pauli action

Once signs agree on the single-wire generators, the remaining operator
commutes with Z, hence preserves the zero basis vector up to a scalar.
Commutation with X determines its action on every other basis vector.
-/

@[expose] public section

namespace DepthReduction.Circuit.PauliRigidity
open NativeBank Seed
abbrev Bits (n : ℕ) := Fin n → Bool

def flip (i : Fin n) (x : Bits n) := Function.update x i (!x i)
def X (i : Fin n) (ψ : Ket (Fin n)) (x : Bits n) := ψ (flip i x)
def Z (i : Fin n) (ψ : Ket (Fin n)) (x : Bits n) := Slots.phase (x i) * ψ x

private theorem flip_twice (i : Fin n) (x : Bits n) : flip i (flip i x) = x := by
  simp [flip,Function.update_idem]

private theorem x_basis (i : Fin n) (x : Bits n) : X i (basis x) = basis (flip i x) := by
  funext y
  have h : flip i y = x ↔ y = flip i x :=
    ⟨fun h => by rw [← h,flip_twice],fun h => by rw [h,flip_twice]⟩
  simp [X,basis,h]

private theorem x_smul (i : Fin n) (a : ℂ) (ψ : Ket (Fin n)) : X i (a • ψ) = a • X i ψ := rfl

private theorem z_zero (i : Fin n) : Z i (basis (fun _ => false)) = basis (fun _ => false) := by
  funext y; by_cases h : y = fun _ => false
  · simp [Z,h,Slots.phase]
  · simp [Z,basis,h]

/-- A complex-linear map commuting with every single-wire X and Z is scalar,
also on the zero-wire register. -/
theorem scalar (D : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hx : ∀ i ψ, D (X i ψ) = X i (D ψ)) (hz : ∀ i ψ, D (Z i ψ) = Z i (D ψ)) :
    ∃ c : ℂ, ∀ ψ, D ψ = c • ψ := by
  classical
  let zero : Bits n := fun _ => false
  let c := (D (basis zero)) zero
  have vacuum : D (basis zero) = c • basis zero := by
    funext y
    by_cases h : y = zero
    · simp [h,c,basis]
    · obtain ⟨i,hi⟩ : ∃ i, y i = true := by
        by_contra! nh
        exact h (funext fun i => by simpa [zero] using nh i)
      have e := congrFun (hz i (basis zero)) y
      rw [z_zero] at e
      simp [Z,Slots.phase,hi] at e
      simp [basis,h]
      linear_combination (1/2:ℂ)*e
  have point (s : Finset (Fin n)) :
      D (basis (fun q => decide (q ∈ s))) = c • basis (fun q => decide (q ∈ s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [zero] using vacuum
    | @insert i s hi ih =>
      have h : (fun q => decide (q ∈ insert i s)) = flip i (fun q => decide (q ∈ s)) := by
        funext q; by_cases e : q = i <;> simp [flip,e,hi,Function.update_of_ne]
      rw [h,← x_basis,hx,ih,x_smul]
  have each (x : Bits n) : D (basis x) = c • basis x := by
    simpa using point (Finset.univ.filter (fun i => x i = true))
  refine ⟨c,fun ψ => ?_⟩
  have expansion : ψ = ∑ x, ψ x • basis x := by
    funext y; simp [basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [expansion,map_sum]
  conv_rhs => rw [expansion,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [map_smul,each,smul_comm]

private theorem X_twice (i : Fin n) (ψ : Ket (Fin n)) : X i (X i ψ) = ψ := by
  funext y; simp [X,flip_twice]

private theorem Z_twice (i : Fin n) (ψ : Ket (Fin n)) : Z i (Z i ψ) = ψ := by
  funext y; cases h : y i <;> simp [Z,h,Slots.phase]

private theorem char_sign (D : Ket (Fin n) →ₗ[ℂ] Ket (Fin n)) (alive : ∃ ψ, D ψ ≠ 0)
    (G : Ket (Fin n) → Ket (Fin n)) (inv : ∀ ψ, G (G ψ) = ψ)
    (linear : ∀ (z : ℂ) ψ, G (z • ψ) = z • G ψ)
    (h : ∃ c : ℂ, ∀ ψ, D (G ψ) = c • G (D ψ)) :
    ∃ b : Bool, ∀ ψ, D (G ψ) = Slots.phase b • G (D ψ) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨ψ,nonzero⟩ := alive
  have e := hc (G ψ)
  rw [inv,hc,linear,inv,smul_smul] at e
  obtain ⟨y,hy⟩ : ∃ y, D ψ y ≠ 0 := by simpa [funext_iff] using nonzero
  have eq := congrFun e y
  change D ψ y = (c*c)*D ψ y at eq
  have h2 : c*c = 1 := mul_right_cancel₀ hy (by rw [one_mul,← eq])
  have factor : (c-1)*(c+1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp factor with plus|minus
  · exact ⟨false, by simpa [Slots.phase,sub_eq_zero.mp plus] using hc⟩
  · have ne : c = -1 := by linear_combination minus
    exact ⟨true, by simpa [Slots.phase,ne] using hc⟩

def shift (a : Bits n) (y : Bits n) : Bits n := fun i => xor (y i) (a i)
def weight (b y : Bits n) := ∏ i, Slots.phase (b i && y i)
def pauli (a b : Bits n) (ψ : Ket (Fin n)) (y : Bits n) := weight b y * ψ (shift a y)

private theorem weight_flip (b y : Bits n) (i : Fin n) :
    weight b (flip i y) = Slots.phase (b i) * weight b y := by
  rw [weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have rest : ∏ j ∈ Finset.univ.erase i, Slots.phase (b j && flip i y j) =
      ∏ j ∈ Finset.univ.erase i, Slots.phase (b j && y j) := by
    apply Finset.prod_congr rfl; intro j hj
    rw [flip,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [rest,flip,Function.update_self,← mul_assoc]
  cases b i <;> cases y i <;> simp [Slots.phase]

private theorem shift_flip (a y : Bits n) (i : Fin n) : shift a (flip i y) = flip i (shift a y) := by
  funext j; by_cases h : j = i <;> simp [shift,flip,h,Function.update_of_ne]

def pauliLinear (a b : Bits n) : Ket (Fin n) →ₗ[ℂ] Ket (Fin n) where
  toFun := pauli a b
  map_add' _ _ := by funext y; simp [pauli,mul_add]
  map_smul' _ _ := by funext y; simp [pauli,mul_left_comm]

theorem unsigned (D : Ket (Fin n) →ₗ[ℂ] Ket (Fin n)) (alive : ∃ ψ, D ψ ≠ 0)
    (hx : ∀ i, ∃ c : ℂ, ∀ ψ, D (X i ψ) = c • X i (D ψ))
    (hz : ∀ i, ∃ c : ℂ, ∀ ψ, D (Z i ψ) = c • Z i (D ψ)) :
    ∃ a b : Bits n, ∃ c : ℂ, ∀ ψ, pauli a b (D ψ) = c • ψ := by
  choose b hb using fun i => char_sign D alive (X i) (X_twice i) (x_smul i) (hx i)
  have zs i (z : ℂ) (ψ : Ket (Fin n)) : Z i (z • ψ) = z • Z i ψ := by
    funext y; simp [Z,mul_left_comm]
  choose a ha using fun i => char_sign D alive (Z i) (Z_twice i) (zs i) (hz i)
  refine ⟨a,b,scalar ((pauliLinear a b).comp D) ?_ ?_⟩
  · intro i ψ; funext y
    change pauli a b (D (X i ψ)) y = X i (pauli a b (D ψ)) y
    rw [hb]
    simp only [pauli,Pi.smul_apply,smul_eq_mul,X,weight_flip,shift_flip]
    ring
  · intro i ψ; funext y
    change pauli a b (D (Z i ψ)) y = Z i (pauli a b (D ψ)) y
    rw [ha]
    simp only [pauli,Pi.smul_apply,smul_eq_mul,Z,shift]
    cases a i <;> cases y i <;> simp [Slots.phase]

end DepthReduction.Circuit.PauliRigidity
