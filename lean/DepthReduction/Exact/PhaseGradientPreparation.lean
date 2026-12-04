module

public import DepthReduction.Exact.DyadicCatalysis
public import DepthReduction.Exact.ContinuousCircuit
public import DepthReduction.Exact.PhaseGradientBlock
public import DepthReduction.SignedCube

/-! # The two-layer continuous phase-gradient preparation -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open Circuit NativeBank BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Binary expansion over the actual register coordinates. -/
theorem bitvec_toNat_sum (a : BitVec k) :
    a.toNat = ∑ i : Fin k, if a.getLsbD i.val then 2^i.val else 0 := by
  induction k with
  | zero =>
    have h := a.isLt
    simp at h ⊢
    omega
  | succ k ih =>
    let b := a.getLsbD k
    let x := a.setWidth k
    have split : BitVec.cons b x = a := by
      change BitVec.cons (a.getLsbD k) (a.setWidth k) = a
      rw [← BitVec.setWidth_succ]
      simp
    rw [← split,BitVec.toNat_cons',Fin.sum_univ_castSucc]
    have low : (∑ i : Fin k, if (BitVec.cons b x).getLsbD i.castSucc.val
        then 2^i.castSucc.val else 0) = x.toNat := by
      rw [ih x]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_castSucc,BitVec.getLsbD_cons,ite_eq_right (show i.val ≠ k by omega)]
    rw [low]
    simp only [Fin.val_last,BitVec.getLsbD_cons,Nat.shiftLeft_eq]
    cases b <;> simp [Nat.add_comm]

/-- Independently apply the weighted phase to every bit. -/
def gradientLayer (k : ℕ) (θ : ℝ) : CLayer (Fin k) where
  gates := (List.finRange k).map (fun i => CGate.phase i (-(2^i.val : ℝ)*θ))
  disjoint := List.Pairwise.map _ (fun i j h => by simp [CGate.support,h]) (List.nodup_finRange k)

/-- Apply the uniform Hadamard clock followed by the weighted phases. -/
def prepare (k : ℕ) (θ : ℝ) : CProgram (Fin k) :=
  [CLayer.ofNative SignedCube.uniformLayer,gradientLayer k θ]

theorem prepare_depth (k : ℕ) (θ : ℝ) : cdepth (prepare k θ) = 2 := rfl

private theorem gradient_sweep (θ : ℝ) (ls : List (Fin k)) (nd : ls.Nodup)
    (ψ : Ket (Fin k)) (x : Fin k → Bool) :
    csweep (ls.map (fun i => CGate.phase i (-(2^i.val : ℝ)*θ))) ψ x =
      Complex.exp ((∑ i ∈ ls.toFinset, if x i then -(2^i.val : ℝ)*θ else 0 : ℝ) * Complex.I) * ψ x := by
  induction ls generalizing ψ with
  | nil => simp [csweep]
  | cons i ls ih =>
    have nd' := List.nodup_cons.mp nd
    change csweep _ ((CGate.phase i (-(2^i.val : ℝ)*θ)).act ψ) x = _
    rw [ih nd'.2,List.toFinset_cons,Finset.sum_insert (by simpa using nd'.1)]
    cases hi : x i <;>
      simp [CGate.act,hi,add_mul,Complex.exp_add,mul_assoc,mul_left_comm]
    left
    congr 1
    ring

/-- The state prepared by the two actual continuous layers, expressed
using the unsigned bitvector value. -/
theorem prepare_action (k : ℕ) (θ : ℝ) (x : Fin k → Bool) :
    crun (prepare k θ) (basis (fun _ => false)) x =
      Slots.scale^k * Complex.exp (-(θ * ((DyadicCatalysis.wordValue x).toNat : ℝ)) * Complex.I) := by
  let ψ := run [SignedCube.uniformLayer] (basis (fun _ : Fin k => false))
  have hψ : ψ x = Slots.scale^k := by
    simpa [ψ] using SignedCube.uniform_action (A := Fin k) x
  have h := gradient_sweep θ (List.finRange k) (List.nodup_finRange k) ψ x
  change csweep (gradientLayer k θ).gates
    (csweep (CLayer.ofNative SignedCube.uniformLayer).gates (basis (fun _ => false))) x = _
  rw [show csweep (CLayer.ofNative SignedCube.uniformLayer).gates (basis (fun _ : Fin k => false)) = ψ
    from crun_ofNative [SignedCube.uniformLayer] _]
  change csweep ((List.finRange k).map _) ψ x = _
  rw [h,hψ,mul_comm]
  congr 2
  have bit (i : Fin k) : (DyadicCatalysis.wordValue x).getLsbD i.val = x i :=
    congrFun ((DyadicCatalysis.wordEquiv k).apply_symm_apply x) i
  rw [bitvec_toNat_sum (DyadicCatalysis.wordValue x)]
  simp only [bit,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
  have univ : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  rw [univ]
  have sums : (∑ i : Fin k, if x i then -(2^i.val : ℝ)*θ else 0) =
      -(θ * ∑ i : Fin k, if x i then (2:ℝ)^i.val else 0) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [mul_comm]
  rw [sums]
  push_cast
  rfl

theorem scale_pow_sqrt (k : ℕ) :
    Slots.scale^k = ((Real.sqrt ((2 : ℝ)^k) : ℝ) : ℂ)⁻¹ := by
  have e : Slots.scale = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    unfold Slots.scale
    have hs : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp
    have h : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simpa [pow_two] using h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ Slots.scale,ih,e,pow_succ (2 : ℝ),Real.sqrt_mul (by positivity)]
    push_cast
    exact (mul_inv _ _).symm

/-- The state prepared by the two clocks agrees with the amplitude
used in the endpoint overlap calculation. -/
theorem prepare_gradient (k : ℕ) (θ : ℝ) (x : Fin k → Bool) :
    crun (prepare k θ) (basis (fun _ => false)) x =
      gradient (2^k-1) θ
        ⟨(DyadicCatalysis.wordValue x).toNat,by
          rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
          exact (DyadicCatalysis.wordValue x).isLt⟩ := by
  rw [prepare_action,scale_pow_sqrt]
  unfold gradient
  have e : (↑(2^k-1 : ℕ) : ℝ)+1 = (2 : ℝ)^k := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [e]
  push_cast
  rfl

/-- Reverse the preparation clocks and negate the continuous phases. -/
def unprepare (k : ℕ) (θ : ℝ) : CProgram (Fin k) :=
  [gradientLayer k (-θ),CLayer.ofNative SignedCube.uniformLayer]

private theorem uniform_at_zero (χ : Ket (Fin k)) :
    run [SignedCube.uniformLayer] χ (fun _ => false) =
      Slots.scale^k * ∑ x : Fin k → Bool, χ x := by
  have onBasis (x : Fin k → Bool) :
      run [SignedCube.uniformLayer] (basis x) (fun _ => false) = Slots.scale^k := by
    rw [run_singleton,NativePauli.basis_product]
    have h := NativePauli.sweep_product .H
      (Finset.univ : Finset (Fin k)).toList (Finset.nodup_toList _)
      (fun i => NativePauli.localBasis (x i))
    rw [show (SignedCube.uniformLayer : Layer (Fin k)).gates =
      ((Finset.univ : Finset (Fin k)).toList.map (NativePauli.Kind.gate .H)) from rfl, h]
    simp only [Finset.mem_toList,Finset.mem_univ,ite_true,NativePauli.product,NativePauli.Kind.single]
    have h (b : Bool) : Slots.H (NativePauli.localBasis b) false = Slots.scale := by
      cases b <;> simp [Slots.H,NativePauli.localBasis,Slots.phase]
    simp [h]
  let L := linearRun [SignedCube.uniformLayer (A := Fin k)]
  have sum : χ = ∑ x : Fin k → Bool, χ x • basis x := by
    funext y
    simp [basis,Finset.sum_apply,mul_ite]
  calc
    _ = L χ (fun _ => false) := (congrFun (linearRun_apply _ _) _).symm
    _ = L (∑ x : Fin k → Bool, χ x • basis x) (fun _ => false) := by
      exact congrArg (fun ζ => L ζ (fun _ => false)) sum
    _ = _ := by
      simp only [L,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,onBasis]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The all-zero output amplitude of the inverse preparation is the
overlap with the gradient on the input side. -/
theorem unprepare_at_zero (k : ℕ) (θ : ℝ) (ψ : Ket (Fin k)) :
    crun (unprepare k θ) ψ (fun _ => false) =
      ∑ x : Fin k → Bool, conj (crun (prepare k θ) (basis (fun _ => false)) x) * ψ x := by
  let χ := csweep (gradientLayer k (-θ)).gates ψ
  change crun (ofNative [SignedCube.uniformLayer]) χ (fun _ => false) = _
  rw [crun_ofNative,uniform_at_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [prepare_action]
  have h := gradient_sweep (-θ) (List.finRange k) (List.nodup_finRange k) ψ x
  change χ x = _ at h
  rw [h,scale_pow_sqrt]
  simp only [map_mul,map_inv₀,Complex.conj_ofReal,← Complex.exp_conj,map_neg,Complex.conj_I]
  rw [mul_assoc]
  congr 2
  have bit (i : Fin k) : (DyadicCatalysis.wordValue x).getLsbD i.val = x i :=
    congrFun ((DyadicCatalysis.wordEquiv k).apply_symm_apply x) i
  rw [bitvec_toNat_sum (DyadicCatalysis.wordValue x)]
  simp only [bit,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
  have univ : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  rw [univ]
  have he : (∑ i : Fin k, if x i then -(2^i.val : ℝ)*(-θ) else 0) =
      ∑ i : Fin k, θ*(if x i then (2:ℝ)^i.val else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [mul_comm]
  rw [he,← Finset.mul_sum]
  push_cast
  ring_nf


end
end DepthReduction.Exact.PhaseGradientBlock
