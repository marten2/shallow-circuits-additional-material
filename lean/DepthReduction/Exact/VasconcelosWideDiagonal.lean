module

public import DepthReduction.Exact.VasconcelosWideThreshold
public import DepthReduction.Exact.VasconcelosWideAddressAmplification
public import DepthReduction.Exact.LocalSynthesis

/-! # Precision budgets for catalyst-free wide diagonal synthesis -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideDiagonal

open Circuit Manuscript LocalParallel
open VasconcelosWideCircuit VasconcelosWidePlan VasconcelosWideTree
open VasconcelosWideThreshold VasconcelosWideResources
open VasconcelosWideDispatcher VasconcelosWideAddressAmplification
open ObliviousAA (RegisterKet cleanEmbedding)

noncomputable section

def paddingConstant (k : ℕ) : ℕ := 2^exponent k

def synthesisFanout (γ : ℝ) (k : ℕ) : ℝ :=
  (paddingConstant k : ℝ)*(7 : ℝ)^(1/2+γ)

def synthesisControl (k : ℕ) : ℝ := 7*(paddingConstant k+1 : ℕ)

def synthesisAncillary (γ : ℝ) (k : ℕ) : ℝ :=
  (1+5*(k+1)*(paddingConstant k : ℝ))*(7 : ℝ)^(1+γ)

def synthesisDepth (k : ℕ) : ℕ := 3*(6*(2*(3+8*k)+1)+11)+10

def synthesisGates (k : ℕ) : ℕ := 7*(36*(3+15*k)*paddingConstant k+61)

/-- The additional leading zero makes every cumulative interval
endpoint fit, including the full address range. -/
theorem synthesis_threshold (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k)
    (fit : (exponent k : ℝ)⁻¹ ≤ γ) (ε : ℝ) :
    let P := synthesisPrecision ε+1
    let m := synthesisPrecision ε+6
    let r := radix (m+1) k
    let fan := synthesisFanout γ k*(P : ℝ)^(1/2+γ)
    let cap := synthesisControl k*P
    let G := 2*((3+15*k)*width r k)+1
    Nonempty (ThresholdCertificate m fan cap (2*(3+8*k)+1) G (Fintype.card (Arena r k))) ∧
      (1 : ℝ) ≤ cap ∧ (m : ℝ) ≤ cap ∧
      (m : ℝ)+1+(Fintype.card (Arena r k) : ℝ) ≤ synthesisAncillary γ k*(P : ℝ)^(1+γ) ∧
      3*(6*G+9+2*m)+4*m+6 ≤ synthesisGates k*P := by
  let P := synthesisPrecision ε+1
  let m := synthesisPrecision ε+6
  let C := paddingConstant k
  let r := radix (m+1) k
  let fan := synthesisFanout γ k*(P : ℝ)^(1/2+γ)
  let cap := synthesisControl k*P
  let G := 2*((3+15*k)*width r k)+1
  have mp : m+1 ≤ 7*P := by dsimp [m,P]; omega
  have mpR : (m : ℝ)+1 ≤ 7*(P : ℝ) := by exact_mod_cast mp
  have ml : (1 : ℝ) ≤ (m : ℝ)+1 := by
    have nn : (0 : ℝ) ≤ m := by positivity
    linarith
  have full := layout_bounds (m+1) k (by omega) hk hγ fit
  change m+1 ≤ width r k ∧ width r k ≤ C*(m+1) ∧
    (∀ i < k, (branch r i : ℝ) ≤ C*((m+1 : ℕ) : ℝ)^(1/2+γ) ∧
      (branch r i : ℝ)+1 ≤ (C+1)*((m+1 : ℕ) : ℝ)) ∧
    (Fintype.card (Arena r k) : ℝ) ≤ 5*(k+1)*C*((m+1 : ℕ) : ℝ)^(1+γ) at full
  obtain ⟨large,small,branches,arena⟩ := full
  have Cnn : (0 : ℝ) ≤ C := by positivity
  have cap_bound : ((C : ℝ)+1)*((m : ℝ)+1) ≤ cap := by
    change _ ≤ (7*((C+1 : ℕ) : ℝ))*(P : ℝ)
    push_cast
    calc
      _ ≤ ((C : ℝ)+1)*(7*(P : ℝ)) := mul_le_mul_of_nonneg_left mpR (by positivity)
      _ = _ := by ring
  have c1 : (1 : ℝ) ≤ cap :=
    (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ C+1) ml).trans cap_bound
  have cm : (m : ℝ) ≤ cap := by nlinarith
  have fbound : (C : ℝ)*((m+1 : ℕ) : ℝ)^(1/2+γ) ≤ fan := by
    change _ ≤ ((C : ℝ)*(7 : ℝ)^(1/2+γ))*(P : ℝ)^(1/2+γ)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : 0 ≤ (7 : ℝ)) (by positivity : (0 : ℝ) ≤ P)]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) mpR (by positivity)) Cnn
  have fits : ∀ i < k, (branch r i : ℝ) ≤ fan ∧ (branch r i : ℝ)+1 ≤ cap := by
    intro i hi
    obtain ⟨f,c⟩ := branches i hi
    exact ⟨f.trans fbound,c.trans (by exact_mod_cast cap_bound)⟩
  change Nonempty (ThresholdCertificate m fan cap (2*(3+8*k)+1) G (Fintype.card (Arena r k))) ∧ _
  refine ⟨threshold_exists m r k (radix_pos _ _) (by omega) c1 fits,c1,cm,?_,?_⟩
  · have flex : (m : ℝ)+1 ≤ ((m+1 : ℕ) : ℝ)^(1+γ) := by
      rw [← Real.rpow_one ((m : ℝ)+1)]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le ml (by linarith)
    push_cast at arena
    calc
      _ ≤ (1+5*(k+1)*(C : ℝ))*((m : ℝ)+1)^(1+γ) := by
        push_cast at flex
        linarith
      _ ≤ (1+5*(k+1)*(C : ℝ))*(7*(P : ℝ))^(1+γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) mpR (by positivity))
          (by positivity)
      _ = _ := by
        change _ = ((1+5*(k+1)*(C : ℝ))*(7 : ℝ)^(1+γ))*(P : ℝ)^(1+γ)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) (by positivity)]
        ring
  · let a := 36*(3+15*k)
    have calcG : 3*(6*G+9+2*m)+4*m+6 = a*width r k+10*m+51 := by
      dsimp [a,G]
      ring
    rw [calcG]
    change _ ≤ 7*(a*C+61)*P
    have remainder : 10*m+51 ≤ 61*(m+1) := by omega
    calc
      _ ≤ a*(C*(m+1))+61*(m+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left a small) remainder
      _ = (a*C+61)*(m+1) := by ring
      _ ≤ (a*C+61)*(7*P) := Nat.mul_le_mul_left _ mp
      _ = _ := by ring

open Vasconcelos
open SmallRegister.IntervalSelect

/-- Approximate the diagonal `diag (conj u, u)` with zero-initialized
ancillas only. The final estimate includes all output leakage. -/
theorem diagonal_synthesis (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k)
    (fit : (exponent k : ℝ)⁻¹ ≤ γ) (u : ℂ) (hu : ‖u‖ = 1) (ε : ℝ)
    (ε0 : 0 < ε) (ε1 : ε < 1) :
    let P := synthesisPrecision ε+1
    ∃ (R : Paper.Composition.Register) (p : CProgram (Fin 1 ⊕ R.Wire)),
      Allowed (synthesisFanout γ k*(P : ℝ)^(1/2+γ)) (synthesisControl k*P) p ∧
      cdepth p ≤ synthesisDepth k ∧ cgateCount p ≤ synthesisGates k*P ∧
      (Fintype.card R.Wire : ℝ) ≤ synthesisAncillary γ k*(P : ℝ)^(1+γ) ∧
      ∀ ψ : RegisterKet (Fin 1),
        ‖WithLp.toLp 2 (crun p (cleanEmbedding (Fin 1) R.Wire ψ).ofLp) -
          (-1 : ℂ) • cleanEmbedding (Fin 1) R.Wire (diagonalRotation u hu ψ)‖ ≤ ε*‖ψ‖ := by
  let P := synthesisPrecision ε+1
  let m := synthesisPrecision ε+6
  obtain ⟨⟨cert⟩,hc,hm,hw,hg⟩ := synthesis_threshold γ hγ k hk fit ε
  obtain ⟨a,b,c,d,tot,near⟩ := dyadic_weights_precision_of_le ε ε0 u hu m le_rfl
  obtain ⟨p,hp,dp,gp,wp,action⟩ := interval_dispatch hc cert a b c d tot
  let R := Unit ⊕ cert.work.Wire
  let Q := signal m a b c
  let z := dyadicCoefficient a b c d (2^m)
  obtain ⟨hq,dq,gq⟩ := projectedRaw_resources p hp
  have control : (Fintype.card (Fin m) : ℝ) ≤ synthesisControl k*P := by
    simpa only [Fintype.card_fin] using hm
  have hδ : ε/16 ≤ 1/8 := by linarith
  obtain ⟨q,allowed,depth,count,err⟩ :=
    amplify_address_diagonal_approx (projectedRaw p) (0 : Fin m) hq control Q
      (projectedRaw_signal_sector p a b c d tot action) z u hu (ε/16) hδ near
      (signal_diagonal_block m a b c d tot)
  refine ⟨⟨Fin m ⊕ R,inferInstance,inferInstance⟩,q,allowed,?_,?_,?_,?_⟩
  · rw [depth,dq]
    unfold synthesisDepth
    omega
  · rw [count,gq,Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right gp (2*m))) _).trans (by simpa [Nat.add_assoc] using hg)
  · rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    have hR : (Fintype.card R : ℝ) ≤ (Fintype.card (Arena (radix (m+1) k) k) : ℝ)+1 := by
      exact_mod_cast wp
    linarith
  · intro ψ
    exact (err ψ).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Convert a symmetric diagonal rotation into the corresponding phase
gate with an explicit common phase that is independent of the input. -/
theorem relative_phase (θ : ℝ) (ψ : RegisterKet (Fin 1)) :
    let t := θ/2
    let u := Complex.exp ((t : ℂ)*Complex.I)
    let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
    diagonalRotation u (Complex.norm_exp_ofReal_mul_I t) ψ = (starRingEnd ℂ u) • V ψ := by
  let t := θ/2
  let u := Complex.exp ((t : ℂ)*Complex.I)
  let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
  have eul : starRingEnd ℂ u * Complex.exp ((θ : ℂ)*Complex.I) = u := by
    rw [show starRingEnd ℂ u = Complex.exp (-((t : ℂ)*Complex.I)) from by
      dsimp only [u]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]]
    rw [← Complex.exp_add]
    congr 1
    dsimp [t]
    push_cast
    ring
  change diagonalRotation u (Complex.norm_exp_ofReal_mul_I t) ψ = starRingEnd ℂ u • V ψ
  apply WithLp.ofLp_injective 2
  funext x
  rw [diagonalRotation_apply]
  change diagonalCoefficient u x * ψ.ofLp x = starRingEnd ℂ u * (V ψ).ofLp x
  rw [show x = LocalSynthesis.label (x 0) from (LocalSynthesis.labelEquiv.symm_apply_apply x).symm]
  have hv : (V ψ).ofLp = crun (LocalSynthesis.pclock θ) ψ.ofLp := continuousUnitary_apply ..
  rw [hv, LocalSynthesis.pclock_action]
  cases x 0 <;> simp [diagonalCoefficient, LocalSynthesis.label, ← mul_assoc, eul]

end
end DepthReduction.Exact.VasconcelosWideDiagonal
