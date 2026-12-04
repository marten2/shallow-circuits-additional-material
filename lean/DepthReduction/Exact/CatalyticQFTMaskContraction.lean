module

public import DepthReduction.Exact.CatalyticQFTMaskBlock
public import DepthReduction.CircuitInverseCompact
public import DepthReduction.Manuscript.ApproxConsequences

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

noncomputable section

open scoped Matrix InnerProductSpace

/-- The probability of a decoded value is a sum over its entire
transcript fibre. -/
def maskFiberWeight {I R : Type} [Fintype I] [DecidableEq R]
    (decode : I → R) (amp : I → ℂ) (label : R) : ℝ :=
  ∑ i : I, if decode i = label then ‖amp i‖^2 else 0

/-- Measuring neither batch keeps their coherent product amplitude. -/
def maskPairColumn {I J : Type} (a : I → ℂ) (b : J → ℂ) : Matrix (I × J) Unit ℂ :=
  fun i _ => a i.1*b i.2

/-- In a fixed masked-label slice, returning the quotient work to zero
selects a unit first estimate and the unique matching second estimate. -/
def maskAcceptance {I J R : Type} [CommRing R] (first : I → R) (second : J → R)
    (z : R) (i : I × J) : Prop :=
  ∃ b : Rˣ, first i.1 = (b : R) ∧ second i.2 = (b : R)*z

local instance {I J R : Type} [CommRing R] (first : I → R) (second : J → R)
    (z : R) (i : I × J) : Decidable (maskAcceptance first second z i) :=
  Classical.propDecidable _

/-- The forward overlap of compute, accept, and uncompute has positive
real weights. The uncompute contributes the complex conjugate of
each accepted transcript's amplitude. -/
theorem mask_pair_sandwich {I J R : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [CommRing R]
    (first : I → R) (second : J → R) (z : R)
    (a : I → ℂ) (b : J → ℂ) :
    let V := maskPairColumn a b
    let P := Matrix.diagonal (fun i : I × J => if maskAcceptance first second z i then (1 : ℂ) else 0)
    (Vᴴ * P * V) () () = ∑ i : I × J,
      if maskAcceptance first second z i then (↑(‖a i.1‖^2*‖b i.2‖^2 : ℝ) : ℂ) else 0 := by
  classical
  dsimp only
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_mul]
  simp only [Matrix.conjTranspose_apply,maskPairColumn]
  split_ifs
  · rw [one_mul,star_mul,show star (b i.2)*star (a i.1)*(a i.1*b i.2) =
        (star (a i.1)*a i.1)*(star (b i.2)*b i.2) by ring]
    have h (v : ℂ) : star v * v = (↑(‖v‖^2 : ℝ) : ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [h,h,Complex.ofReal_mul]
  · simp

/-- Summing accepted transcript weights by the first decoded unit
gives exactly the product of the two decoder fibres. -/
theorem mask_pair_fibres {I J R : Type} [Fintype I] [Fintype J] [CommRing R]
    [Fintype Rˣ] [DecidableEq R] (first : I → R) (second : J → R) (z : R)
    (a : I → ℂ) (b : J → ℂ) :
    (∑ i : I × J, if maskAcceptance first second z i then ‖a i.1‖^2*‖b i.2‖^2 else 0) =
      ∑ u : Rˣ, maskFiberWeight first a (u : R) * maskFiberWeight second b ((u : R)*z) := by
  classical
  have point (i : I × J) :
      (if maskAcceptance first second z i then ‖a i.1‖^2*‖b i.2‖^2 else 0) =
        ∑ u : Rˣ, (if first i.1 = (u : R) then ‖a i.1‖^2 else 0) *
          (if second i.2 = (u : R)*z then ‖b i.2‖^2 else 0) := by
    by_cases h : maskAcceptance first second z i
    · obtain ⟨u,hu,hv⟩ := h
      rw [ite_eq_left ⟨u,hu,hv⟩,Finset.sum_eq_single u]
      · simp [hu,hv]
      · intro v _ ne
        have hn : first i.1 ≠ (v : R) := fun hv => ne (Units.val_injective (hv.symm.trans hu))
        simp [hn]
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro u _
      by_cases h1 : first i.1 = (u : R)
      · have h2 : second i.2 ≠ (u : R)*z := fun h2 => h ⟨u,h1,h2⟩
        simp [h2]
      · simp [h1]
  simp_rw [point]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.sum_prod_type,maskFiberWeight,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm


open Circuit
open ObliviousAA (RegisterKet)

/-- The native compact inverse has the adjoint overlap on arbitrary
finite kets. This is the identity needed when undoing sample preparation
after the quotient flag has selected a subspace. -/
theorem mask_native_inverse_overlap {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (u v : RegisterKet W) :
    ⟪u, Manuscript.nativeIsometry (Inverse.compact p) v⟫_ℂ =
      ⟪Manuscript.nativeIsometry p u, v⟫_ℂ := by
  let P := Manuscript.nativeIsometry p
  let Q := Manuscript.nativeIsometry (Inverse.compact p)
  have left (x : RegisterKet W) : Q (P x) = x := by
    ext i
    have hp : (P x).ofLp = run p x.ofLp := funext (Manuscript.nativeIsometry_apply p x)
    change Manuscript.nativeIsometry (Inverse.compact p) (P x) i = x i
    rw [Manuscript.nativeIsometry_apply,hp,Inverse.compact_cancel]
  have right : P (Q v) = v := Q.injective (by rw [left])
  change ⟪u,Q v⟫_ℂ = ⟪P u,v⟫_ℂ
  exact (P.inner_map_map u (Q v)).symm.trans (congrArg (fun y => ⟪P u,y⟫_ℂ) right)

/-- An accepted-diagonal projection between a native circuit and its
physical inverse contracts each accepted amplitude with its conjugate. -/
theorem mask_native_projected_overlap {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (u : RegisterKet W) (accept : (W → Bool) → Prop) [DecidablePred accept] :
    let a := Manuscript.nativeIsometry p u
    let projected : RegisterKet W := WithLp.toLp 2 (fun i => if accept i then a i else 0)
    ⟪u,Manuscript.nativeIsometry (Inverse.compact p) projected⟫_ℂ =
      ↑(∑ i : W → Bool, if accept i then ‖a i‖^2 else 0) := by
  dsimp only
  rw [mask_native_inverse_overlap]
  rw [PiLp.inner_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪Manuscript.nativeIsometry p u i,
    if accept i then Manuscript.nativeIsometry p u i else 0⟫_ℂ = _
  by_cases h : accept i
  · simp only [h,ite_true,RCLike.inner_apply]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · simp [h]


/-- Compression through an arbitrary fixed sector embedding, including
a supplied normalized catalyst together with zero work registers. -/
def maskNativeSector {W L : Type} [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L]
    (p : Program W) (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) :
    RegisterKet L →L[ℂ] RegisterKet L :=
  let embed := J.toContinuousLinearMap
  embed.adjoint.comp ((Manuscript.nativeIsometry p).toContinuousLinearMap.comp embed)

/-- The compact inverse compresses to the adjoint of the forward block,
even if the unprojected circuit leaks outside the embedded sector. -/
theorem maskNativeSector_adjoint {W L : Type} [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L]
    (p : Program W) (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) :
    maskNativeSector (Inverse.compact p) J = (maskNativeSector p J).adjoint := by
  ext u : 1
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪v,J.toContinuousLinearMap.adjoint (Manuscript.nativeIsometry (Inverse.compact p) (J u))⟫_ℂ =
    ⟪J.toContinuousLinearMap.adjoint (Manuscript.nativeIsometry p (J v)),u⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact mask_native_inverse_overlap p (J v) (J u)


def maskedReadoutAmp (k s u : ℕ) (x : ReadoutSlot (k+2) s → Bool) : ℂ :=
  ∏ i : ReadoutSlot (k+2) s, readoutAmplitude i.1.2 (x i) (wirePhase u i.1.1)

private theorem mask_univ_irrel {T : Type} (F G : Fintype T) :
    @Finset.univ T F = @Finset.univ T G :=
  congrArg (fun f : Fintype T => @Finset.univ T f) (Subsingleton.elim F G)

set_option maxHeartbeats 600000 in
theorem maskedReadout_fibre (k s : ℕ) (u b : ZMod (4*2^k)) :
    maskFiberWeight (decodeResidue k s) (maskedReadoutAmp k s u.val) b =
      fourierEstimatorWeight k s u b := by
  classical
  unfold maskFiberWeight fourierEstimatorWeight estimatorWeight
  refine Finset.sum_congr (mask_univ_irrel _ _) ?_
  · intro x _
    split_ifs
    · simp only [maskedReadoutAmp,norm_prod,readoutProbability,← Finset.prod_pow]
      congr 1
      funext i
      rw [show labelRoot (k+2)^(readoutScale k s i*u).val = wirePhase u.val i.1.1 from
        labelRoot_wirePhase k u i.1.1]
    · rfl

/-- At each masked label the paired readout overlap is the exact scalar
used in the dyadic matrix calculation. -/
theorem maskedReadout_overlap (k s : ℕ) (a : (ZMod (4*2^k))ˣ) (z : ZMod (4*2^k)) :
    let read := decodeResidue k s
    let amp := maskedReadoutAmp k s (a : ZMod (4*2^k)).val
    let shifted := maskedReadoutAmp k s ((a : ZMod (4*2^k))*z).val
    (∑ i, if maskAcceptance read read z i then ‖amp i.1‖^2 * ‖shifted i.2‖^2 else 0) =
      ∑ b : (ZMod (4*2^k))ˣ,
        fourierEstimatorWeight k s (a : ZMod (4*2^k)) (b : ZMod (4*2^k)) *
        fourierEstimatorWeight k s ((a : ZMod (4*2^k))*z) ((b : ZMod (4*2^k))*z) := by
  dsimp only
  rw [mask_pair_fibres]
  simp only [maskedReadout_fibre]

end

end DepthReduction.Exact.CatalyticQFT
