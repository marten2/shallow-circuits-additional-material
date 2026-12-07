module

public import DepthReduction.Uniform.ShorIntervalFlags
public import DepthReduction.Uniform.ShorIntervalGather
public import DepthReduction.Uniform.ShorCorrectionSchedule

/-! # Exact placement of the interval output flags -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CoherentWrite ShorUniform
open DepthReduction.Exact.ShorModExp

/-- On the valid rows, each lower and upper pivot enters the interval
flag parity exactly once. The target register may be arbitrary. -/
theorem flagMove_onIntervals (src : Source) (s : Fin src.paddedWidth → Bool)
    (x : Bits (Fin (clauseRows src.paddedWidth) ⊕ Fin (src.paddedWidth+1)))
    (loaded : ∀ k : Fin (src.paddedWidth+1), ∀ p : Fin src.paddedWidth,
      x (.inl (finProdFinEquiv (k,p))) = loadedClauseFlag src s k p)
    (j : Fin src.paddedWidth) :
    flagMove src.paddedWidth x (.inr (Fin.castSucc j)) =
      xor (x (.inr (Fin.castSucc j))) (intervalFlag src s j) := by
  let w := src.paddedWidth
  let c := Fin.castSucc j
  let g : Fin (gatherWires w) → Bool := copyBad w (x ∘ Sum.inl)
  change xor (x (.inr c)) (LinearWriteFast.parityAt (ShorParityEmit.target (gatherRows w) (w+1)) g c) = _
  rw [ShorParityEmit.parityAt_column]
  have sum : (∑ lane : Fin (gatherRows w), (g (finProdFinEquiv (lane,c))).toNat) =
      ∑ p : Fin w, ((loadedClauseFlag src s c p).toNat+
        (loadedClauseFlag src s (Fin.succ j) p).toNat) := by
    let e : Fin w × Fin 2 ≃ Fin (gatherRows w) := finProdFinEquiv
    rw [← e.sum_comp (fun lane => (g (finProdFinEquiv (lane,c))).toNat),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.sum_univ_two]
    have val (side : Fin 2) :
        g (finProdFinEquiv (e (p,side),c)) =
          loadedClauseFlag src s ⟨j.val+side.val,by have := j.isLt; have := side.isLt; omega⟩ p := by
      unfold g copyBad
      rw [show e (p,side) = finProdFinEquiv (p,side) from rfl,gatherOrigin_pair]
      rw [dite_eq_left (show c.val < w from j.isLt)]
      exact loaded _ _
    rw [val 0,val 1]
    rfl
  rw [sum]
  rfl

theorem flagMove_remainderXor (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (x : Bits (Fin (clauseRows src.paddedWidth) ⊕ Fin (src.paddedWidth+1)))
    (loaded : ∀ k : Fin (src.paddedWidth+1), ∀ p : Fin src.paddedWidth,
      x (.inl (finProdFinEquiv (k,p))) = loadedClauseFlag src (padIntervalData s) k p)
    (j : Fin (oddBankSize src.crtBound+1)) :
    let fit := sourceRemainderPivot_parameters src a valid
    let k := Fin.castLE fit.2.2 j
    flagMove src.paddedWidth x (.inr (Fin.castSucc k)) =
      xor (x (.inr (Fin.castSucc k))) (remainderFlags (oddBankSize src.crtBound) _ src.modulus.toNat s j) := by
  dsimp only
  rw [flagMove_onIntervals src (padIntervalData s) x loaded,intervalFlag_remainder src a valid]

theorem flagMove_last (w : ℕ) (x : Bits (Fin (clauseRows w) ⊕ Fin (w+1))) :
    flagMove w x (.inr (Fin.last w)) = x (.inr (Fin.last w)) := by
  change xor (x (.inr (Fin.last w))) (LinearWriteFast.parityAt
    (ShorParityEmit.target (gatherRows w) (w+1)) (copyBad w (x ∘ Sum.inl)) (Fin.last w)) = _
  rw [ShorParityEmit.parityAt_column]
  have off (i : Fin (gatherRows w)) :
      copyBad w (x ∘ Sum.inl) (finProdFinEquiv (i,Fin.last w)) = false := by
    obtain ⟨⟨p,d⟩,rfl⟩ := (finProdFinEquiv : Fin w × Fin 2 ≃ Fin (w*2)).surjective i
    simp [copyBad,gatherOrigin_pair]
  simp [off]

open DepthReduction.Exact.DyadicCatalysis

/-- Once the clean clause outputs have been installed, reading the
emitted gather's zero targets gives exactly the padded flags of the
physical final-correction stage. -/
theorem gatheredFlags_eq_padded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    let inputs := Sum.elim (fun i : Fin (clauseRows src.paddedWidth) =>
      let kp := (finProdFinEquiv : Fin (src.paddedWidth+1) × Fin src.paddedWidth ≃
        Fin (clauseRows src.paddedWidth)).symm i
      loadedClauseFlag src (padIntervalData s) kp.1 kp.2) (fun _ : Fin (src.paddedWidth+1) => false)
    (fun j => flagMove src.paddedWidth inputs (.inr j)) =
      ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s := by
  let w := src.paddedWidth
  let b := oddBankSize src.crtBound+1
  let inputs : Bits (Fin (clauseRows w) ⊕ Fin (w+1)) :=
    Sum.elim (fun i =>
      let kp := (finProdFinEquiv : Fin (w+1) × Fin w ≃ Fin (clauseRows w)).symm i
      loadedClauseFlag src (padIntervalData s) kp.1 kp.2) (fun _ => false)
  let fit := sourceRemainderPivot_parameters src a valid
  have shape (k : Fin (w+1)) (p : Fin w) :
      inputs (.inl (finProdFinEquiv (k,p))) = loadedClauseFlag src (padIntervalData s) k p := by
    let e : Fin (w+1) × Fin w ≃ Fin (clauseRows w) := finProdFinEquiv
    change loadedClauseFlag src (padIntervalData s) (e.symm (e (k,p))).1 (e.symm (e (k,p))).2 = _
    rw [Equiv.symm_apply_apply]
  change (fun j => flagMove w inputs (.inr j)) = _
  funext j
  by_cases low : j.val < w
  · let k : Fin w := ⟨j.val,low⟩
    have pair : Fin.castSucc k = j := Fin.ext rfl
    rw [← pair,flagMove_onIntervals src (padIntervalData s) inputs shape k]
    change xor false (intervalFlag src (padIntervalData s) k) =
      ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s j
    rw [Bool.false_xor]
    unfold ShorCorrectionSchedule.paddedFlags
    by_cases useful : j.val < b
    · rw [dite_eq_left useful]
      let r : Fin b := ⟨j.val,useful⟩
      have transported : Fin.castLE fit.2.2 r = k := Fin.ext rfl
      rw [← transported]
      exact intervalFlag_remainder src a valid s r
    · rw [dite_eq_right useful,intervalFlag_eval src a valid,padIntervalData_value s fit.2.1.le]
      apply decide_eq_false
      intro h
      have big : b*src.modulus.toNat ≤ k.val*src.modulus.toNat :=
        Nat.mul_le_mul_right _ (by change b ≤ j.val; omega)
      exact (Nat.not_lt_of_ge (big.trans h.1)) (show (wordValue s).toNat < b*src.modulus.toNat from subtotal)
  · have last : j = Fin.last w := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
    subst j
    rw [flagMove_last]
    change false = ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s (Fin.last w)
    unfold ShorCorrectionSchedule.paddedFlags
    change false = if h : w < b then remainderFlags (oddBankSize src.crtBound) _ src.modulus.toNat s
      ⟨w,h⟩ else false
    rw [dite_eq_right (show ¬ w < b by have : b ≤ w := fit.2.2; omega)]

end DepthReduction.Uniform.ShorIntervalSource
