module

public import DepthReduction.Uniform.ShorIntervalSourceClean
public import DepthReduction.Uniform.ShorIntervalFlagBridge

/-! # Exact binary Shor correction with clean interval and row work -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode ShorUniform Exact.ShorModExp Exact.DyadicCatalysis
open ShorCorrectionSchedule
open ShorParityEmit (bankSide)
open Manuscript.Pair (parallel_nil_eq nil_parallel_eq map_rename_rename)

abbrev CorrectionFrame (w : ℕ) := Fin (ShorFlagBroadcast.width (w+1))
abbrev FullCorrection (w : ℕ) := Fin (frameWidth w + ShorFlagBroadcast.width (w+1))

def correctionLeft (w : ℕ) (p : Program (Fin (frameWidth w))) : Program (FullCorrection w) :=
  (parallel p ([] : Program (CorrectionFrame w))).map (Layer.rename finSumFinEquiv.toEmbedding)

def correctionRight (w : ℕ) (q : Program (CorrectionFrame w)) : Program (FullCorrection w) :=
  (parallel ([] : Program (Fin (frameWidth w))) q).map (Layer.rename finSumFinEquiv.toEmbedding)

noncomputable def coldCorrectionProgram (src : Source) : Program (FullCorrection src.paddedWidth) :=
  let w := src.paddedWidth
  let interval := correctionLeft w (coldIntervalProgram src)
  let copy := ShorIntervalFlagBridge.program w
  interval ++ copy ++ correctionRight w (correctionProgram src) ++ copy ++ interval

private theorem correctionLeft_run (w : ℕ) (p : Program (Fin (frameWidth w))) (x : Ket (Fin (frameWidth w)))
    (y : Ket (CorrectionFrame w)) :
    run (correctionLeft w p) (relabel finSumFinEquiv (tensor x y)) =
      relabel finSumFinEquiv (tensor (run p x) y) := by
  rw [correctionLeft,rename_run,parallel_run,run_nil]

private theorem correctionRight_run (w : ℕ) (q : Program (CorrectionFrame w)) (x : Ket (Fin (frameWidth w)))
    (y : Ket (CorrectionFrame w)) :
    run (correctionRight w q) (relabel finSumFinEquiv (tensor x y)) =
      relabel finSumFinEquiv (tensor x (run q y)) := by
  rw [correctionRight,rename_run,parallel_run,run_nil]

/-- The subtotal is preserved; arbitrary correction target bits are
XORed and every interval, rail, and broadcast wire returns to zero. -/
theorem coldCorrectionProgram_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat)
    (out : Fin (bankSide src) → Bool) :
    let w := src.paddedWidth
    let x := padIntervalData s
    let flags := paddedFlags src (oddBankSize src.crtBound) _ s
    let out' (j : Fin (bankSide src)) := ShorCorrectionSchedule.flagMove src (Sum.elim flags out) (.inr j)
    run (coldCorrectionProgram src) (relabel finSumFinEquiv (tensor
      (coldIntervalKet src x (fun _ => false)) (basis (flagFrameWord (w+1) (fun _ => false) out)))) =
      relabel finSumFinEquiv (tensor
        (coldIntervalKet src x (fun _ => false)) (basis (flagFrameWord (w+1) (fun _ => false) out'))) := by
  let w := src.paddedWidth
  let x : Fin w → Bool := padIntervalData s
  let f := paddedFlags src (oddBankSize src.crtBound) _ s
  let y (j : Fin (bankSide src)) := ShorCorrectionSchedule.flagMove src (Sum.elim f out) (.inr j)
  let word := coldIntervalWord src x f
  have flags : word ∘ ShorIntervalFlagBridge.flagSource w = f := by
    funext j
    rw [Function.comp_apply,ShorIntervalFlagBridge.flagSource_eq_frameIntervalFlag]
    exact coldIntervalWord_flag src x f j
  have first := coldIntervalProgram_basis src a valid s subtotal (fun _ => false)
  simp only [Bool.false_xor] at first
  have last := coldIntervalProgram_basis src a valid s subtotal f
  have zero : (fun i => xor (f i) (f i)) = fun _ => false := by
    funext i; cases f i <;> rfl
  change run (coldIntervalProgram src) (coldIntervalKet src x f) =
    coldIntervalKet src x (fun i => xor (f i) (f i)) at last
  rw [zero] at last
  change run (coldCorrectionProgram src) (relabel finSumFinEquiv (tensor
    (coldIntervalKet src x (fun _ => false)) (basis (flagFrameWord (w+1) (fun _ => false) out)))) =
    relabel finSumFinEquiv (tensor
      (coldIntervalKet src x (fun _ => false)) (basis (flagFrameWord (w+1) (fun _ => false) y)))
  rw [coldCorrectionProgram]
  simp only [List.append_assoc]
  rw [run_append,correctionLeft_run,first,coldIntervalKet_basis,← tensor_basis,
    run_append,ShorIntervalFlagBridge.copy_basis]
  change run _ (relabel finSumFinEquiv (basis (Sum.elim word (flagFrameWord (w+1)
    (word ∘ ShorIntervalFlagBridge.flagSource w) out)))) = _
  rw [flags,tensor_basis,run_append,correctionRight_run,correctionProgram_basis,
    ← tensor_basis,run_append]
  have erase := ShorIntervalFlagBridge.erase_basis w word y
  rw [flags] at erase
  rw [erase,tensor_basis,← coldIntervalKet_basis,correctionLeft_run,last]

theorem coldCorrectionProgram_depth (src : Source) :
    depth (coldCorrectionProgram src) = 80*ShorCountingReadout.height src.paddedWidth+159 := by
  have il : (correctionLeft src.paddedWidth (coldIntervalProgram src)).length =
      40*ShorCountingReadout.height src.paddedWidth+75 := by
    simp only [correctionLeft,List.length_map]
    change depth (parallel (coldIntervalProgram src) ([] : Program (CorrectionFrame src.paddedWidth))) = _
    rw [parallel_depth,show depth ([] : Program (CorrectionFrame src.paddedWidth)) = 0 from rfl,max_zero]
    exact coldIntervalProgram_depth src
  have qr : (correctionRight src.paddedWidth (correctionProgram src)).length = 7 := by
    simp only [correctionRight,List.length_map]
    change depth (parallel ([] : Program (Fin (frameWidth src.paddedWidth))) (correctionProgram src)) = _
    rw [parallel_depth,show depth ([] : Program (Fin (frameWidth src.paddedWidth))) = 0 from rfl,zero_max]
    exact correctionProgram_depth src
  have cp : (ShorIntervalFlagBridge.program src.paddedWidth).length = 1 := ShorIntervalFlagBridge.program_depth _
  simp only [coldCorrectionProgram,depth,List.length_append,il,qr,cp]
  omega

noncomputable def correctionResult (src : Source)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool) :
    Fin src.paddedWidth → Bool := fun i =>
  ShorCorrectionSchedule.flagMove src (Sum.elim (paddedFlags src (oddBankSize src.crtBound) _ s) (fun _ => false))
    (.inr (Fin.castLE (Nat.le_succ _) i))

/-- The two words available on the physical chart add to the genuine
remainder in the low output bits. -/
theorem correctionResult_add (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat)
    (j : Fin src.residueWidth) :
    let w := src.paddedWidth
    let x := padIntervalData (W := w) s
    let b := correctionResult src s
    Exact.Subtraction.addition (Sum.elim x b) (.inr (Fin.castLE (by
      change src.residueWidth ≤ src.paddedWidth
      unfold Source.paddedWidth
      omega) j)) =
      ((wordValue s).toNat % src.modulus.toNat).testBit j.val := by
  let w := src.paddedWidth
  let x := padIntervalData (W := w) s
  have fit := sourceRemainderPivot_parameters src a valid
  have value : (wordValue x).toNat = (wordValue s).toNat := padIntervalData_value s fit.2.1.le
  have flags : paddedFlags src (oddBankSize src.crtBound) w x =
      paddedFlags src (oddBankSize src.crtBound) _ s := by
    funext j
    simp [paddedFlags,remainderFlags,value]
  have low : src.residueWidth ≤ w := by unfold w Source.paddedWidth; omega
  have bound : (wordValue x).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat := by
    rw [value]; exact subtotal
  have e := emittedCorrection_remainderRead src (oddBankSize src.crtBound) w src.residueWidth
    low le_rfl ((Nat.le_succ _).trans fit.2.2) x valid.1 bound
  dsimp only at e
  rw [flags,value] at e
  exact congrFun e j

end DepthReduction.Uniform.ShorIntervalSource
