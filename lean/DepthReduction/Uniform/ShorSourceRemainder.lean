module

public import DepthReduction.Uniform.ShorColdCorrection
public import DepthReduction.Uniform.ShorRemainderAdd

/-! # Phase-one padded bounded remainder on the source frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank ShorUniform Exact.ShorModExp Exact.DyadicCatalysis
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorCorrectionSchedule
open ShorParityEmit (bankSide)

abbrev SubtotalWidth (src : Source) := src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)

theorem residueWidth_le_padded (src : Source) : src.residueWidth ≤ src.paddedWidth := by
  unfold Source.paddedWidth
  omega

noncomputable def sourceRemainderBase (src : Source) (s : Fin (SubtotalWidth src) → Bool)
    (c : Fin (bankSide src) → Bool) : ShorRemainderAdd.Base src.paddedWidth → Bool :=
  Sum.elim (coldIntervalWord src (padIntervalData s) (fun _ => false))
    (flagFrameWord (bankSide src) (fun _ => false) c) ∘ finSumFinEquiv.symm

noncomputable def sourceCorrectionBits (src : Source) (s : Fin (SubtotalWidth src) → Bool) :
    Fin (bankSide src) → Bool :=
  fun i => ShorCorrectionSchedule.flagMove src
    (Sum.elim (paddedFlags src (oddBankSize src.crtBound) _ s) (fun _ => false)) (.inr i)

noncomputable def sourceRemainderLift (src : Source) :
    Program (Fin (ShorRemainderAdd.width src.paddedWidth src.residueWidth)) :=
  let w := src.paddedWidth
  let n := src.residueWidth
  (parallel (parallel (coldCorrectionProgram src) ([] : Program (ShorRemainderAdd.Adder w)))
    ([] : Program (Fin n))).map (Layer.rename (ShorRemainderAdd.chart w n).toEmbedding)

noncomputable def sourceRemainderProgram (src : Source) :
    Program (Fin (ShorRemainderAdd.width src.paddedWidth src.residueWidth)) :=
  sourceRemainderLift src ++
    ShorRemainderAdd.program src.paddedWidth src.residueWidth (residueWidth_le_padded src) ++
    sourceRemainderLift src

private theorem coldIntervalWord_pos (src : Source) (x : Fin src.paddedWidth → Bool)
    (f : Fin (src.paddedWidth+1) → Bool) (i : Fin src.paddedWidth)
    (j : Fin (frameWidth src.paddedWidth)) (hj : j.val = i.val) :
    coldIntervalWord src x f j = x i := by
  have chart : j = frameChart src.paddedWidth (.inl (railCellsChart src.paddedWidth (.inl i))) := by
    apply Fin.ext
    rw [hj,frameChart_rail]
    rfl
  rw [chart]
  simp [coldIntervalWord,coldRails]

/-- The arithmetic bridge's first input sees the unchanged subtotal. -/
theorem sourceRemainderBase_subtotal (src : Source) (s : Fin (SubtotalWidth src) → Bool)
    (c : Fin (bankSide src) → Bool) :
    sourceRemainderBase src s c ∘ ShorRemainderAdd.subtotalPort src.paddedWidth = padIntervalData s := by
  funext i
  let j : Fin (frameWidth src.paddedWidth) :=
    ⟨i.val,by
      have h := (frameIntervalFlag src.paddedWidth (0 : Fin (src.paddedWidth+1))).isLt
      rw [frameIntervalFlag_value] at h
      have hi := i.isLt
      change src.paddedWidth+src.paddedWidth+1+literalWires src.paddedWidth+
        clauseRows src.paddedWidth+gatherWires src.paddedWidth+0 < _ at h
      omega⟩
  have e : ShorRemainderAdd.subtotalPort src.paddedWidth i = finSumFinEquiv (.inl j) := by
    apply Fin.ext
    rw [ShorRemainderAdd.subtotalPort_val]
    rfl
  rw [Function.comp_apply,e,sourceRemainderBase,Function.comp_apply,Equiv.symm_apply_apply]
  exact coldIntervalWord_pos src _ _ i j rfl

theorem sourceRemainderBase_correction (src : Source) (s : Fin (SubtotalWidth src) → Bool) :
    sourceRemainderBase src s (sourceCorrectionBits src s) ∘
      ShorRemainderAdd.correctionPort src.paddedWidth = correctionResult src s := by
  funext i
  rw [Function.comp_apply,ShorRemainderAdd.correctionPort_correctionTarget,
    sourceRemainderBase,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,flagFrameWord_target]
  rfl

theorem sourceRemainderResult (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (SubtotalWidth src) → Bool)
    (bound : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    ShorRemainderAdd.result (n := src.residueWidth) (sourceRemainderBase src s (sourceCorrectionBits src s)) =
      (fun j => ((wordValue s).toNat % src.modulus.toNat).testBit j.val) := by
  let w := src.paddedWidth
  let x : Fin w → Bool := padIntervalData s
  let b := correctionResult src s
  rw [ShorRemainderAdd.result_fromWords _ x b (sourceRemainderBase_subtotal src s _)
    (sourceRemainderBase_correction src s)]
  have encode : Sum.elim x b = Exact.SubtractionPreparation.encode (wordValue x) (wordValue b) := by
    funext j
    rcases j with i|i
    · exact (congrFun ((wordEquiv w).apply_symm_apply x) i).symm
    · exact (congrFun ((wordEquiv w).apply_symm_apply b) i).symm
  funext j
  have arithmetic := correctionResult_add src a valid s bound j
  change Exact.Subtraction.addition (Sum.elim x b) (.inr (Fin.castLE (residueWidth_le_padded src) j)) = _
    at arithmetic
  rw [encode,Exact.Subtraction.addition_correct] at arithmetic
  rw [add_comm (wordValue b) (wordValue x)] at arithmetic
  exact arithmetic

private theorem liftBasis (src : Source) (before after : ShorRemainderAdd.Base src.paddedWidth → Bool)
    (step : run (coldCorrectionProgram src) (basis before) = basis after)
    (target : Fin src.residueWidth → Bool) :
    run (sourceRemainderLift src) (relabel (ShorRemainderAdd.chart _ _)
      (basis (ShorRemainderAdd.stageWord before (fun _ => false) target))) =
    relabel (ShorRemainderAdd.chart _ _)
      (basis (ShorRemainderAdd.stageWord after (fun _ => false) target)) := by
  rw [sourceRemainderLift,rename_run]
  simp only [ShorRemainderAdd.stageWord,tensor_basis,parallel_run,run_nil,step]

private theorem writeCorrection (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (SubtotalWidth src) → Bool)
    (bound : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    run (coldCorrectionProgram src) (basis (sourceRemainderBase src s (fun _ => false))) =
      basis (sourceRemainderBase src s (sourceCorrectionBits src s)) := by
  have q := coldCorrectionProgram_basis src a valid s bound (fun _ => false)
  dsimp only at q
  rw [coldIntervalKet_basis,← tensor_basis,← tensor_basis,relabel_basis,relabel_basis] at q
  exact q

private theorem eraseCorrection (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (SubtotalWidth src) → Bool)
    (bound : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    run (coldCorrectionProgram src) (basis (sourceRemainderBase src s (sourceCorrectionBits src s))) =
      basis (sourceRemainderBase src s (fun _ => false)) := by
  have zero : (fun j => ShorCorrectionSchedule.flagMove src
      (Sum.elim (paddedFlags src (oddBankSize src.crtBound) _ s) (sourceCorrectionBits src s)) (.inr j)) =
      fun _ => false := by
    funext i
    simp [sourceCorrectionBits,ShorCorrectionSchedule.flagMove]
  have q := coldCorrectionProgram_basis src a valid s bound (sourceCorrectionBits src s)
  dsimp only at q
  rw [zero,coldIntervalKet_basis,← tensor_basis,← tensor_basis,relabel_basis,relabel_basis] at q
  exact q

/-- Clean bounded remainder on the prescribed source. The data word and
all scratch are restored, and arbitrary dirty result bits are XORed. -/
theorem sourceRemainderProgram_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (SubtotalWidth src) → Bool)
    (bound : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat)
    (out : Fin src.residueWidth → Bool) :
    let b := sourceRemainderBase src s (fun _ => false)
    run (sourceRemainderProgram src) (relabel (ShorRemainderAdd.chart _ _)
      (basis (ShorRemainderAdd.stageWord b (fun _ => false) out))) =
      relabel (ShorRemainderAdd.chart _ _)
        (basis (ShorRemainderAdd.stageWord b (fun _ => false)
          (fun i => xor (out i) (((wordValue s).toNat % src.modulus.toNat).testBit i.val)))) := by
  dsimp only
  rw [sourceRemainderProgram,run_append,run_append,liftBasis src _ _ (writeCorrection src a valid s bound)]
  rw [ShorRemainderAdd.program,rename_run,ShorRemainderAdd.body_basis,
    liftBasis src _ _ (eraseCorrection src a valid s bound),sourceRemainderResult src a valid s bound]

abbrev BoundedSubtotal (src : Source) :=
  {s : Fin (SubtotalWidth src) → Bool //
    (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat}

/-- Put arbitrary amplitudes on permitted subtotal words and dirty
output words with zero rail, interval, correction, and adder work. -/
noncomputable def sourceRemainderState (src : Source)
    (ψ : BoundedSubtotal src × (Fin src.residueWidth → Bool) → ℂ)
    (output : BoundedSubtotal src → (Fin src.residueWidth → Bool) → Fin src.residueWidth → Bool) :
    Ket (Fin (ShorRemainderAdd.width src.paddedWidth src.residueWidth)) := by
  classical
  exact ∑ x, ψ x • relabel (ShorRemainderAdd.chart _ _)
    (basis (ShorRemainderAdd.stageWord (sourceRemainderBase src x.1.val (fun _ => false))
      (fun _ => false) (output x.1 x.2)))

theorem sourceRemainderProgram_exact (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (ψ : BoundedSubtotal src × (Fin src.residueWidth → Bool) → ℂ) :
    run (sourceRemainderProgram src) (sourceRemainderState src ψ (fun _ out => out)) =
      sourceRemainderState src ψ (fun s out i =>
        xor (out i) (((wordValue s.val).toNat % src.modulus.toNat).testBit i.val)) := by
  classical
  simp only [sourceRemainderState,← linearRun_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [linearRun_apply,sourceRemainderProgram_basis src a valid x.1.val x.1.property]

end DepthReduction.Uniform.ShorIntervalSource
