module

public import DepthReduction.Exact.SuppliedFamilies
public import DepthReduction.SignedCube

/-! # Native preparation of the signed sum-coset seed -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit
open Catalyst.Encoding (binary half half_ne_zero)

noncomputable section

abbrev Active (s k : ℕ) := (Fin s × Fin (k+1)) ⊕ Unit

def seedLayout (s k : ℕ) : Active s k ⊕ Fin k ≃ Fin (s+1) × Fin (k+1) where
  toFun
    | .inl (.inl (i,j)) => (i.succ,j)
    | .inl (.inr _) => (0,Fin.last k)
    | .inr j => (0,j.castSucc)
  invFun p := Fin.cases (Fin.lastCases (.inl (.inr ())) (fun j => .inr j) p.2)
    (fun i => .inl (.inl (i,p.2))) p.1
  left_inv := by
    rintro ((⟨i,j⟩|⟨⟩)|j) <;> simp [Fin.lastCases]
  right_inv := by
    rintro ⟨i,j⟩
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun a => ?_) j <;> simp
    · simp

private theorem scale_inv : Slots.scale = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    simp [pow_two, h]
  unfold Slots.scale
  exact_mod_cast hs

private theorem coefficient_scale (s m : ℕ) :
    (SumCoset.coefficient (s+1) m : ℂ) = Slots.scale ^ (m*s) := by
  have square (n : ℕ) : Real.sqrt ((2 : ℝ)^n) = Real.sqrt 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [scale_inv]
  simp only [SumCoset.coefficient, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul, square]
  norm_cast
  exact (inv_pow (Real.sqrt 2) (m*s)).symm

private theorem binary_bits (m : ℕ) (z : ZMod (2^m)) (j : Fin m) :
    binary m z j = z.val.testBit j.val := by
  rw [← WeightProbe.toWord_bits, ← BitVec.testBit_toNat, WeightProbe.toWord_val]

private theorem binary_zero (k : ℕ) (j : Fin k) : binary k 0 j = false := by
  simp [binary_bits]

private theorem binary_half (k : ℕ) (j : Fin (k+1)) :
    binary (k+1) (half k) j = decide (k = j.val) := by
  have lt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  rw [binary_bits, show half k = ((2^k : ℕ) : ZMod (2^(k+1))) by simp [half],
    ZMod.val_natCast, Nat.mod_eq_of_lt lt, Nat.testBit_two_pow]

private theorem pivot_bits (k : ℕ) (x : Fin (k+1) → Bool) :
    (∀ j : Fin k, x j.castSucc = false) ↔
      x = binary (k+1) (if x (Fin.last k) then half k else 0) := by
  constructor
  · intro h
    funext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · cases x (Fin.last k) <;> simp [binary_zero, binary_half]
    · rw [h l]
      cases x (Fin.last k) <;> simp [binary_zero, binary_half, Ne.symm l.isLt.ne]
  · intro e j
    have hj := congrFun e j.castSucc
    cases b : x (Fin.last k) <;>
      simpa [b, binary_zero, binary_half, Ne.symm j.isLt.ne] using hj

theorem signedSeed_coord (s k : ℕ) (x : Fin (s+1) × Fin (k+1) → Bool) :
    signedSeed s k x = if ∀ j : Fin k, x (0,j.castSucc) = false then
      Slots.scale ^ ((k+1)*s+1) * Slots.phase (x (0,Fin.last k)) else 0 := by
  let p (j : Fin (k+1)) := x (0,j)
  let d := (binary (k+1)).symm p
  have coord (z : ZMod (2^(k+1))) : seed (s := s) z x =
      if d = z then (SumCoset.coefficient (s+1) (k+1) : ℂ) else 0 := rfl
  have good : (∀ j : Fin k, x (0,j.castSucc) = false) ↔
      d = (if p (Fin.last k) then half k else 0) := by
    rw [pivot_bits k p, Equiv.symm_apply_eq]
  simp only [signedSeed, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coord, coefficient_scale]
  rw [← Complex.ofReal_inv, ← scale_inv]
  by_cases h : ∀ j : Fin k, x (0,j.castSucc) = false
  · have dh := good.mp h
    change d = (if x (0,Fin.last k) then half k else 0) at dh
    rw [ite_eq_left h, dh]
    cases x (0,Fin.last k) <;> simp [Slots.phase, half_ne_zero, Ne.symm (half_ne_zero k), pow_succ] <;> ring
  · rw [ite_eq_right h]
    have nz : d ≠ 0 := by
      intro dz
      apply h
      intro j
      have pz : p = binary (k+1) 0 := (Equiv.symm_apply_eq _).mp dz
      exact (congrFun pz j.castSucc).trans (binary_zero _ _)
    have nh : d ≠ half k := by
      intro dz
      apply h
      intro j
      have pz : p = binary (k+1) (half k) := (Equiv.symm_apply_eq _).mp dz
      rw [show x (0,j.castSucc) = p j.castSucc from rfl, pz, binary_half]
      simp [Ne.symm j.isLt.ne]
    simp [nz, nh]

/-- One parallel Hadamard layer followed by a phase flip on the pivot's
high bit prepares the signed seed, with no workspace. -/
theorem native_signedSeed (s k : ℕ) :
    ∃ p : Program (Fin (s+1) × Fin (k+1)), depth p = 3 ∧
      run p (NativeBank.basis (fun _ => false)) = signedSeed s k := by
  let e := seedLayout s k
  let l : Program (Active s k) := SignedCube.program (.inr ())
  let p := (parallel l ([] : Program (Fin k))).map (Layer.rename e.toEmbedding)
  refine ⟨p,(List.length_map _).trans ((parallel_depth l ([] : Program (Fin k))).trans (max_zero _)),?_⟩
  have initial : relabel e (tensor (NativeBank.basis (fun _ => false))
      (NativeBank.basis (fun _ => false))) = NativeBank.basis (fun _ => false) := by
    rw [← NativeBank.tensor_basis]
    have bz : Sum.elim (fun _ : Active s k => false) (fun _ : Fin k => false) = (fun _ => false) := by
      funext i
      cases i <;> rfl
    rw [bz, ParallelKetFamilies.relabel_zero_basis]
  dsimp only [p]
  rw [← initial, rename_run, parallel_run, run_nil]
  funext v
  unfold relabel tensor
  rw [SignedCube.exact_action, signedSeed_coord]
  have d : Fintype.card (Active s k) = (k+1)*s+1 := by
    simp [Active, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]
  rw [d]
  have phase : ((v ∘ e) ∘ Sum.inl) (.inr ()) = v (0,Fin.last k) := rfl
  rw [phase]
  classical
  by_cases clear : ∀ j : Fin k, v (0,j.castSucc) = false
  · have h : ((v ∘ e) ∘ Sum.inr) = (fun _ => false) := funext clear
    simp [NativeBank.basis, h, clear]
  · have h : ((v ∘ e) ∘ Sum.inr) ≠ (fun _ => false) := fun c => clear (congrFun c)
    simp [NativeBank.basis, h, clear]

/-- The one-word signed coset needs no arithmetic or scratch. -/
theorem native_signed_single (k : ℕ) :
    ∃ p : Program (Fin 1 × Fin (k+1)), depth p = 3 ∧
      run p (NativeBank.basis (fun _ => false)) = SumCoset.signed 1 k := by
  obtain ⟨p,d,e⟩ := native_signedSeed 0 k
  have z : subtractTail 0 (k+1) = Equiv.refl _ := by
    ext v i
    refine Fin.cases ?_ (fun j => j.elim0) i
    simp [subtractTail]
  have same := prepare_signed 0 k
  rw [show perm 0 (k+1) = Equiv.refl _ by simp [perm,z]] at same
  exact ⟨p,d,e.trans same⟩

/-- Add the seed layer to a clean parent permutation to prepare the
signed coset from all zero wires with three additional native clocks. -/
theorem prepare_with_parent {s k : ℕ} (A : Paper.Composition.Register)
    (p : Program ((Fin (s+1) × Fin (k+1)) ⊕ A.Wire))
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ (perm s (k+1)).symm)) :
    ∃ q : Program ((Fin (s+1) × Fin (k+1)) ⊕ A.Wire), depth q = depth p + 3 ∧
      run q (NativeBank.basis (fun _ => false)) = cleanInput (SumCoset.signed (s+1) k) := by
  obtain ⟨seed,ds,es⟩ := native_signedSeed s k
  let q := parallel seed ([] : Program A.Wire) ++ p
  refine ⟨q,?_,?_⟩
  · have d : depth (parallel seed ([] : Program A.Wire)) = 3 :=
      (parallel_depth seed ([] : Program A.Wire)).trans ((max_zero _).trans ds)
    rw [show depth q = depth (parallel seed ([] : Program A.Wire)) + depth p by simp [q, depth]]
    rw [d, Nat.add_comm]
  · have zeros : tensor (NativeBank.basis (fun _ : Fin (s+1) × Fin (k+1) => false))
        (NativeBank.basis (fun _ : A.Wire => false)) = NativeBank.basis (fun _ => false) := by
      rw [← NativeBank.tensor_basis]
      congr 1
      funext i
      cases i <;> rfl
    dsimp only [q]
    rw [← zeros, run_append, parallel_run, run_nil, es, ← clean_tensor, hp, prepare_signed]

end
end DepthReduction.Exact.SumCosetPrep
