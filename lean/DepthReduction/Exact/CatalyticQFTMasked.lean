module

public import DepthReduction.Exact.CatalyticQFTDyadic
public import DepthReduction.Exact.CatalyticQFTReadout

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open MeasureTheory

noncomputable section

/-- Each basis has `s` trials on each data wire. -/
abbrev ReadoutSlot (m s : ℕ) := (Fin m × Bool) × Fin s

/-- Use the same fixed count and prefix decoder in the polynomial and
Born presentations of the estimator. -/
def decodeResidue (k s : ℕ) (w : ReadoutSlot (k+2) s → Bool) : ZMod (4*2^k) :=
  decodeReadoutNat (fun j a => w ((j,false),a)) (fun j a => w ((j,true),a))

def readoutScale (k s : ℕ) (i : ReadoutSlot (k+2) s) : ZMod (4*2^k) :=
  (2^(k+1-i.1.1.val) : ℕ)

/-- Decoded Born probabilities on the actual Fourier-wire phases. -/
def fourierEstimatorWeight (k s : ℕ) : ZMod (4*2^k) → ZMod (4*2^k) → ℝ :=
  estimatorWeight (2^k) (labelRoot (k+2)) (readoutScale k s) (fun i => i.1.2) (decodeResidue k s)

set_option maxHeartbeats 400000 in
set_option linter.style.haveILetI false in
/-- The integer-polynomial decoder's weight equals the probability of
its accepted event under the concrete product readout. -/
theorem fourierEstimatorWeight_measure (k s : ℕ) (u b : ZMod (4*2^k)) :
    fourierEstimatorWeight k s u b =
      (fourierReadout (k+2) s u.val).real
        {w | (decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true)) : ZMod (4*2^k)) = b} := by
  classical
  let μ := fourierReadout (k+2) s u.val
  have prob : IsProbabilityMeasure μ := by
    unfold μ fourierReadout
    infer_instance
  let decoder (w : Fin (k+2) × Bool → Fin s → Bool) : ZMod (4*2^k) :=
    decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true))
  let accept := Finset.univ.filter (fun w => decoder w = b)
  have event : (accept : Set (Fin (k+2) × Bool → Fin s → Bool)) = {w | decoder w = b} := by
    ext w
    simp [accept]
  have mass (w : Fin (k+2) × Bool → Fin s → Bool) :
      μ.real {w} = ∏ i : ReadoutSlot (k+2) s, readoutProbability i.1.2 (w i.1 i.2)
        (wirePhase u.val i.1.1) := by
    change (fourierReadout (k+2) s u.val {w}).toReal = _
    rw [fourierReadout_born,ENNReal.toReal_prod]
    conv_rhs => rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.toReal_ofReal (sq_nonneg _),norm_prod,← Finset.prod_pow]
    rfl
  change _ = μ.real {w | decoder w = b}
  rw [← event,← sum_measureReal_singleton,Finset.sum_filter]
  unfold fourierEstimatorWeight estimatorWeight
  letI : DecidableEq (ReadoutSlot (k+2) s) := Classical.decEq _
  let e : (ReadoutSlot (k+2) s → Bool) ≃ (Fin (k+2) × Bool → Fin s → Bool) :=
    Equiv.curry _ _ _
  let f (w : ReadoutSlot (k+2) s → Bool) : ℝ :=
    if decodeResidue k s w = b then ∏ i : ReadoutSlot (k+2) s,
      readoutProbability i.1.2 (w i) (labelRoot (k+2)^(readoutScale k s i*u).val) else 0
  let g (w : Fin (k+2) × Bool → Fin s → Bool) : ℝ :=
    if decoder w = b then μ.real {w} else 0
  have pointwise (w : ReadoutSlot (k+2) s → Bool) : f w = g (e w) := by
    have d : decoder (e w) = decodeResidue k s w := rfl
    simp only [f,g,d]
    split_ifs
    · rw [mass]
      apply Finset.prod_congr rfl
      intro i _
      rw [show labelRoot (k+2)^(readoutScale k s i*u).val = wirePhase u.val i.1.1 from
        labelRoot_wirePhase k u i.1.1]
      rfl
    · rfl
  change (∑ w, f w) = ∑ w, g w
  exact Fintype.sum_equiv e f g pointwise


/-- The mask coefficient of the concrete decoder is dyadic with
`B = 4*((k+2)*(2*s)) + 2*(k+2)-1`. -/
theorem concrete_masked_weight_dyadic (k s : ℕ) :
    let R := ZMod (4*2^k)
    let p := (∑ z : R, maskedWeight (fourierEstimatorWeight k s) z) /
      ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))
    ∃ a : ℤ, p = (a : ℝ)/(2 : ℝ)^(4*((k+2)*(2*s))+2*(k+2)-1) := by
  dsimp only
  have size : 2^(k+2) = 4*2^k := by rw [pow_add]; norm_num; ring
  have h := fourierRoot_spec (2^k) (by positivity)
  have spec : IsPrimitiveRoot (labelRoot (k+2)) (4*2^k) ∧
      labelRoot (k+2)^(2^k) = Complex.I := by simpa only [labelRoot,size] using h
  have normRoot : ‖labelRoot (k+2)‖ = 1 := by
    unfold labelRoot
    have e : (2*Real.pi*Complex.I/(2^(k+2) : ℕ) : ℂ) =
        (((2*Real.pi/(2 : ℝ)^(k+2) : ℝ) : ℂ)*Complex.I) := by push_cast; ring
    have norm_angle (a : ℝ) : ‖Complex.exp ((a : ℂ)*Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [e]
    exact norm_angle _
  obtain ⟨a,ha⟩ := maskedEstimatorWeight_dyadic k (labelRoot (k+2)) spec.1 spec.2 normRoot
    (readoutScale k s) (fun i => i.1.2) (decodeResidue k s)
  refine ⟨a,?_⟩
  simpa [fourierEstimatorWeight,ReadoutSlot,Fintype.card_prod,Fintype.card_bool,mul_assoc] using ha

/-- The concrete estimator has nonnegative, normalized rows and the
per-label success probability needed by the two masking sums. -/
theorem fourierEstimatorWeight_bounds (k s : ℕ) (budget : 32*(2*(k+2)+5) ≤ s) :
    let R := ZMod (4*2^k)
    let W := fourierEstimatorWeight k s
    (∀ a b : R, 0 ≤ W a b) ∧ (∀ a : R, ∑ b : R, W a b = 1) ∧
    ∀ a : R, 1-1/(8*(2 : ℝ)^(k+2)) ≤ W a a := by
  dsimp only
  classical
  let R := ZMod (4*2^k)
  let W := fourierEstimatorWeight k s
  let : NeZero (4*2^k) := ⟨by positivity⟩
  let D (w : Fin (k+2) × Bool → Fin s → Bool) : R :=
    decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true))
  refine ⟨?_,?_,?_⟩
  · intro a b
    rw [fourierEstimatorWeight_measure]
    exact measureReal_nonneg
  · intro a
    let μ := fourierReadout (k+2) s a.val
    have prob : IsProbabilityMeasure μ := by unfold μ fourierReadout; infer_instance
    have eq (b : R) : W a b = μ.real (D ⁻¹' {b}) := fourierEstimatorWeight_measure k s a b
    change (∑ b : R, W a b) = 1
    simp_rw [eq]
    rw [sum_measureReal_preimage_singleton (hf := fun _ _ => MeasurableSet.of_discrete)]
    simp
  · intro a
    let μ := fourierReadout (k+2) s a.val
    have prob : IsProbabilityMeasure μ := by unfold μ fourierReadout; infer_instance
    have size : 2^(k+2) = 4*2^k := by rw [pow_add]; norm_num; ring
    let E := D ⁻¹' ({a} : Set R)
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have good : μ.real E + μ.real Eᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hE,probReal_univ]
    have failure : μ.real Eᶜ ≤ 1/(8*(2 : ℝ)^(k+2)) := by
      refine (measureReal_mono ?_).trans (fourierReadout_nat_failure (k+2) s a.val budget)
      intro w hw agree
      apply hw
      change ((decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true)) : ℕ) : R) = a
      change decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true)) =
        a.val % 2^(k+2) at agree
      rw [agree,size,Nat.mod_eq_of_lt a.val_lt,ZMod.natCast_zmod_val]
    have eq : W a a = μ.real E := fourierEstimatorWeight_measure k s a a
    change 1-1/(8*(2 : ℝ)^(k+2)) ≤ W a a
    rw [eq]
    linarith

/-- The dyadic completion address for the concrete masked decoder.
Its normalized masked coefficient already meets the success budget. -/
theorem concrete_masked_completion (k s : ℕ) (budget : 32*(2*(k+2)+5) ≤ s) :
    let R := ZMod (4*2^k)
    let B := 4*((k+2)*(2*s))+2*(k+2)-1
    let p := (∑ z : R, maskedWeight (fourierEstimatorWeight k s) z) /
      ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))
    ∃ a : ℕ, a ≤ 2^B ∧ p = (a : ℝ)/(2 : ℝ)^B ∧
      4*((2^(k+2))*(2^B-a)) ≤ 2^B ∧
      (((2^(k+2) : ℕ)*(2^B-a) : ℕ) : ℝ)/(2 : ℝ)^B/(2 : ℝ)^(k+2) = 1-p := by
  dsimp only
  let R := ZMod (4*2^k)
  let B := 4*((k+2)*(2*s))+2*(k+2)-1
  let W := fourierEstimatorWeight k s
  let p := (∑ z : R, maskedWeight W z) / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))
  obtain ⟨nonneg,row,success⟩ := fourierEstimatorWeight_bounds k s budget
  have leOne (a b : R) : W a b ≤ 1 := by
    rw [← row a]
    exact Finset.single_le_sum (f := W a) (fun x _ => nonneg a x) (Finset.mem_univ b)
  have rowUnits (a : R) : (∑ b : Rˣ, W a b) ≤ 1 := by
    let e : Rˣ ↪ R := ⟨Units.val,Units.val_injective⟩
    change (∑ b : Rˣ, W a (e b)) ≤ 1
    rw [← Finset.sum_map,← row a]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => nonneg a b)
  have size : 0 < (2 : ℕ)^(k+2) := by positivity
  obtain ⟨lower,upper⟩ := normalized_masked_success W (2^(k+2)) size nonneg leOne rowUnits
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using success)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at lower
  obtain ⟨z,hz⟩ := concrete_masked_weight_dyadic k s
  change p = (z : ℝ)/(2 : ℝ)^B at hz
  have np : 0 ≤ p := by
    dsimp [p]
    apply div_nonneg
    · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (nonneg _ _) (nonneg _ _)
    · positivity
  have pos : 0 < (2 : ℝ)^B := by positivity
  have znonneg : 0 ≤ z := by
    rw [hz] at np
    rw [div_nonneg_iff] at np
    exact_mod_cast (np.resolve_right (fun h => (not_le_of_gt pos) h.2)).1
  let a := z.toNat
  have az : (a : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg znonneg
  have hp : p = (a : ℝ)/(2 : ℝ)^B := by rwa [az]
  have fits : a ≤ 2^B := by
    change p ≤ 1 at upper
    rw [hp,div_le_iff₀ pos,one_mul] at upper
    exact_mod_cast upper
  have low : 1-1/(4*(((2 : ℕ)^(k+2) : ℕ) : ℝ)) ≤ (a : ℝ)/(2 : ℝ)^B := by
    change 1-1/(4*(2 : ℝ)^(k+2)) ≤ p at lower
    rw [← hp]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using lower
  obtain ⟨addr,eq⟩ := dyadic_completion_address (2^(k+2)) B a size fits low
  exact ⟨a,fits,hp,addr,by simpa only [Nat.cast_pow,Nat.cast_ofNat,← hp] using eq⟩


end

end DepthReduction.Exact.CatalyticQFT
