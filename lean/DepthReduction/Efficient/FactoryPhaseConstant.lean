module

public import DepthReduction.Efficient.FactoryRowsCoded

/-! # Exact normalization of the coded row phase -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit CodeSeed Catalyst SiteCompiler

private theorem and_zero {X : Type} (t : AndTree X) : t.all (fun _ => false) = false := by
  induction t with
  | leaf x => rfl
  | node t u ht hu => simp [AndTree.all, ht, hu]

private theorem value_zero {X : Type} (ts : Trees X) : value (fun _ => false) ts = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [value, Junction.parity, and_zero] using ih

private theorem power_zero {X : Type} (ts : Polys X) : power (fun _ => false) ts = 0 := by
  simp [power, value_zero]

private theorem zero_codeword (k : ℕ) : codeword k (fun _ => false) = fun _ => 0 := by
  have he (d : ℕ) (s : Finset (Fin k)) :
      CodeSeed.extend (d := d) (fun _ : Coeff (Fin k) d => false) s = 0 := by
    unfold CodeSeed.extend
    split <;> rfl
  have ht : encodeTable (lowPlanes k) k (fun _ : Wire (Fin k) (lowPlanes k) k => false) =
      fun _ => false := by
    funext i
    simp [encodeTable, encode, evaluate, zeta, he, readBit]
  have hw : (wordBits k).symm (fun _ => false) = 0 := by
    apply (wordBits k).injective
    rw [Equiv.apply_symm_apply]
    funext j
    rw [wordBits_apply]
    change false = (BitVec.ofNat k 0).getLsbD j.val
    rw [BitVec.getLsbD_zero]
  have htw : tableToWords (fun _ : Column (Fin k) k => false) = fun _ => 0 := by
    funext x
    unfold tableToWords
    split
    · exact hw
    · rfl
  change (physicalSeedEquiv k (fun _ => false)).val = _
  rw [physicalSeedEquiv_apply, ht, htw]
  funext i
  change orient k (maskBits k i.val) ((bitsEquiv k).symm (0 : BitVec k)) = 0
  rw [(bitsEquiv k).symm.map_zero]
  simp [orient]

private theorem no_reflection (k : ℕ) (q : LiveMask k → ZMod (2^k)) :
    reflectTuple k (fun _ => false) q = q := by
  funext i
  have controls : SignResource.controlWord k (fun _ => false) false false i.val =
      (oddMask k (maskBits k i.val), false) := by
    rw [← toMask_maskBits k i.val, controls_oriented]
    simp [fires, toMask_empty, positions_empty, Junction.parity, maskBits_toMask]
  simp [reflectTuple, controls]

private theorem zero_phase (k : ℕ) : totalPhase k 0 = 1 := by
  have hp : 0 < lookupOrder k := by unfold lookupOrder; positivity
  simp [totalPhase, exponent, Nat.choose_eq_zero_of_lt hp]

/-- The constant ANF phase cancels exactly at the all-zero seed. -/
theorem coded_phase_constant_one (k : ℕ) (lo : 3 ≤ k) :
    eighthRoot ^ phaseConstant (codedPhasePolys k) = 1 := by
  have h := coded_phase_exact k lo (fun _ => false)
  change eighthRoot ^ phaseConstant (codedPhasePolys k) *
    eighthRoot ^ power (fun _ => false) (codedPhases k) =
    totalPhase k (∑ i, reflectTuple k (fun _ => false) (codeword k (fun _ => false)) i) at h
  simpa [power_zero, zero_codeword, no_reflection, zero_phase] using h

end DepthReduction.Efficient.Factory.Schedule.Rows
