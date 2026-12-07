module

public import DepthReduction.Uniform.ShorSourceRemainder
public import DepthReduction.Uniform.ShorColdCorrectionEmit
public import DepthReduction.Uniform.ShorRemainderAddEmit
public import DepthReduction.Uniform.ShorIntervalFrameResources

/-! # Source-only emission of the complete clean bounded remainder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode ShorUniform
open ShorRemainderAdd (adderWidthQuery adderWidthQuery_eval resultWidthQuery resultWidthQuery_eval)
open ShorParityEmit (serialGen serialGen_output)
open Manuscript.Pair (parallel_nil_eq map_rename_rename rename_congr)

private def emitFirstPadding : Transducer :=
  parallelFrame emitColdCorrection (idleFrame adderWidthQuery)

private def emitRemainderLift : Transducer :=
  parallelFrame emitFirstPadding (idleFrame resultWidthQuery)

noncomputable def sourceRemainderLiftCode (src : Source) : CircuitCode :=
  parallelCode (parallelCode (coldCorrectionCode src) ⟨ShorCleanAdder.flatWidth src.paddedWidth,[]⟩)
    ⟨src.residueWidth,[]⟩

private theorem emitRemainderLift_output (src : Source) :
    emitRemainderLift.output src.tape = Input.ofList (sourceRemainderLiftCode src).bits := by
  unfold emitRemainderLift sourceRemainderLiftCode
  apply parallelFrame_output
  · unfold emitFirstPadding
    apply parallelFrame_output _ _ _ _ _ (emitColdCorrection_output src)
    rw [idleFrame_output,adderWidthQuery_eval]
  · rw [idleFrame_output,resultWidthQuery_eval]

private theorem pad_twice (base mid last : ℕ) (p : Program (Fin base)) :
    let e : (Fin base ⊕ Fin mid) ⊕ Fin last ≃ Fin (base+mid+last) :=
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
    let p' : Program (Fin (base+mid)) :=
      (parallel p ([] : Program (Fin mid))).map (Layer.rename finSumFinEquiv.toEmbedding)
    (parallel p' ([] : Program (Fin last))).map (Layer.rename finSumFinEquiv.toEmbedding) =
      (parallel (parallel p ([] : Program (Fin mid))) ([] : Program (Fin last))).map (Layer.rename e.toEmbedding) := by
  dsimp only
  simp only [parallel_nil_eq,map_rename_rename]
  rfl

theorem sourceRemainderLiftCode_decode (src : Source) :
    (sourceRemainderLiftCode src).decode = some (sourceRemainderLift src) := by
  let w := src.paddedWidth
  let n := src.residueWidth
  let p := coldCorrectionProgram src
  let q := ([] : Program (ShorRemainderAdd.Adder w))
  let r := ([] : Program (Fin n))
  let p' := (parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)
  let c := parallelCode (coldCorrectionCode src) ⟨ShorCleanAdder.flatWidth w,[]⟩
  have h : c.decode = some p' :=
    parallelCode_idle_right _ _ _ (coldCorrectionCode_decode src)
  have both := parallelCode_idle_right c p' n h
  exact both.trans (congrArg some (pad_twice (ShorRemainderAdd.baseWidth w) (ShorCleanAdder.flatWidth w) n p))

noncomputable def sourceRemainderCode (src : Source) : CircuitCode :=
  ⟨ShorRemainderAdd.width src.paddedWidth src.residueWidth,
    (sourceRemainderLiftCode src).clocks ++ (ShorRemainderAdd.sourceCode src).clocks ++
      (sourceRemainderLiftCode src).clocks⟩

/-- Computes the full bounded remainder on the original source tape,
including rail initialization, arithmetic, and inverse cleanup. -/
@[no_expose] def emitSourceRemainder : Transducer :=
  serialGen (serialGen emitRemainderLift ShorRemainderAdd.emit) emitRemainderLift

set_option maxHeartbeats 600000 in
theorem emitSourceRemainder_output (src : Source) :
    emitSourceRemainder.output src.tape = Input.ofList (sourceRemainderCode src).bits := by
  let p := sourceRemainderLiftCode src
  let q := ShorRemainderAdd.sourceCode src
  have first := serialGen_output emitRemainderLift ShorRemainderAdd.emit src.tape
    p q rfl (emitRemainderLift_output src) (ShorRemainderAdd.emit_output src)
  exact serialGen_output (serialGen emitRemainderLift ShorRemainderAdd.emit) emitRemainderLift src.tape
    ⟨p.width,p.clocks++q.clocks⟩ p rfl first (emitRemainderLift_output src)

theorem sourceRemainderCode_decode (src : Source) :
    (sourceRemainderCode src).decode = some (sourceRemainderProgram src) := by
  let W := ShorRemainderAdd.width src.paddedWidth src.residueWidth
  have p := sourceRemainderLiftCode_decode src
  have q := ShorRemainderAdd.sourceCode_decode src
  change (sourceRemainderLiftCode src).clocks.mapM (decodeClock W) = _ at p
  change (ShorRemainderAdd.sourceCode src).clocks.mapM (decodeClock W) = _ at q
  change (((sourceRemainderLiftCode src).clocks ++ (ShorRemainderAdd.sourceCode src).clocks ++
    (sourceRemainderLiftCode src).clocks).mapM (decodeClock W)) = _
  rw [List.mapM_append,List.mapM_append,p,q]
  rfl

theorem emitSourceRemainder_read (src : Source) :
    read (emitSourceRemainder.output src.tape).toList =
      some ⟨ShorRemainderAdd.width src.paddedWidth src.residueWidth,sourceRemainderProgram src⟩ := by
  rw [emitSourceRemainder_output,Input.toList_ofList,read_bits,sourceRemainderCode_decode]
  rfl

theorem emitSourceRemainder_workspace : ∃ C, ∀ n,
    emitSourceRemainder.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceRemainder.workspaceBits_le⟩

set_option maxHeartbeats 600000 in
theorem sourceRemainderProgram_depth (src : Source) :
    depth (sourceRemainderProgram src) =
      160*ShorCountingReadout.height src.paddedWidth+126*src.paddedWidth+321 := by
  let w := src.paddedWidth
  let n := src.residueWidth
  have lift : depth (sourceRemainderLift src) = 80*ShorCountingReadout.height w+159 := by
    simp only [sourceRemainderLift,depth,List.length_map]
    change depth (parallel (parallel (coldCorrectionProgram src) ([] : Program (ShorRemainderAdd.Adder w)))
      ([] : Program (Fin n))) = _
    rw [parallel_depth,parallel_depth]
    simp only [show depth ([] : Program (Fin n)) = 0 from rfl,
      show depth ([] : Program (ShorRemainderAdd.Adder w)) = 0 from rfl,max_zero]
    exact coldCorrectionProgram_depth src
  have aDepth := ShorRemainderAdd.program_depth w n (residueWidth_le_padded src)
  simp only [sourceRemainderProgram,depth,List.length_append]
  change depth (sourceRemainderLift src)+depth (ShorRemainderAdd.program w n (residueWidth_le_padded src))+
    depth (sourceRemainderLift src) = _
  rw [lift,aDepth]
  unfold w
  omega

theorem sourceRemainderProgram_width (src : Source) :
    ShorRemainderAdd.width src.paddedWidth src.residueWidth ≤ 19*(src.paddedWidth+1)^3 := by
  let w := src.paddedWidth
  have frame := intervalFrame_width w
  have small := residueWidth_le_padded src
  have square : (w+1)^2 ≤ (w+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : w+1 ≤ (w+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < w+1 by omega) (by decide : (1 : ℕ) ≤ 3)
  change frameWidth w + ((w+1)*(w+1)+(w+1)*(w+1)+(w+1)) +
    (w+w+w+(w+1)) + src.residueWidth ≤ 19*(w+1)^3
  rw [← pow_two]
  change src.residueWidth ≤ w at small
  omega

end DepthReduction.Uniform.ShorIntervalSource
