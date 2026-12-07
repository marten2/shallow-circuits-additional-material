module

public import DepthReduction.Uniform.ShorRailStage
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Emit the source-only rail initialization and uncomputation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode TerminalSource TerminalSeedSerialize
open ShorUniform ShorProductCandidateTape ShorFrameSerial
open ShorParityEmit (serialGen serialGen_output)
open TerminalMiddleBank (encode_parallel_offset)
open Manuscript.Pair (parallel_nil_eq map_rename_rename)

abbrev RailTail (w : ℕ) := frameWidth w - (w+(w+1))

theorem railTail_fit (w : ℕ) : w+(w+1)+RailTail w = frameWidth w := by
  change w+(w+1)+(w+w+1+literalWires w+flagWidth w+rowBankWidth w-(w+(w+1))) = _
  unfold frameWidth
  change _ = w+w+1+literalWires w+flagWidth w+rowBankWidth w
  omega

def railFrameChart (w : ℕ) : RailCells w ⊕ Fin (RailTail w) ≃ Fin (frameWidth w) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (railTail_fit w)))

def railPhase (prepare : Bool) (w : ℕ) : Program (RailCells w) :=
  if prepare then railPrep w else railClear w

def railFrameProgram (prepare : Bool) (w : ℕ) : Program (Fin (frameWidth w)) :=
  (parallel (railPhase prepare w) ([] : Program (Fin (RailTail w)))).map
    (Layer.rename (railFrameChart w).toEmbedding)

theorem railFrameProgram_depth (prepare : Bool) (w : ℕ) : depth (railFrameProgram prepare w) = 7 := by
  simp only [railFrameProgram,depth,List.length_map]
  change depth (parallel (railPhase prepare w) ([] : Program (Fin (RailTail w)))) = 7
  rw [parallel_depth]
  change max (depth (railPhase prepare w)) 0 = 7
  cases prepare <;> simp [railPhase,railPrep,railClear,depth,railCopy,railFlip,parallel,NativePauli.program]

theorem railFramePrep (w : ℕ) (x : Fin w → Bool) (ψ : Ket (Fin (RailTail w))) :
    run (railFrameProgram true w) (relabel (railFrameChart w)
      (tensor (basis (Sum.elim x (fun _ => false))) ψ)) =
    relabel (railFrameChart w) (tensor (basis (railLoaded w x)) ψ) := by
  rw [railFrameProgram,rename_run,parallel_run,run_nil]
  change relabel _ (tensor (run (railPrep w) _) ψ) = _
  rw [railPrep_basis]

theorem railFrameClear (w : ℕ) (x : Fin w → Bool) (ψ : Ket (Fin (RailTail w))) :
    run (railFrameProgram false w) (relabel (railFrameChart w)
      (tensor (basis (railLoaded w x)) ψ)) =
    relabel (railFrameChart w) (tensor (basis (Sum.elim x (fun _ => false))) ψ) := by
  rw [railFrameProgram,rename_run,parallel_run,run_nil]
  change relabel _ (tensor (run (railClear w) _) ψ) = _
  rw [railClear_basis]

def railWordWidthQuery : Query := .arithAt .div railWidthQuery (smallConstant 2)
def railHighQuery : Query := .arithAt .add railWordWidthQuery (smallConstant 1)
def railTailQuery : Query := .arithAt .sub frameWidthQuery railWidthQuery

theorem railWordWidthQuery_eval (src : Source) (i : ℕ) :
    railWordWidthQuery.eval src.tape i = src.paddedWidth := by
  change railWidthQuery.eval src.tape i / (smallConstant 2).eval src.tape i = _
  rw [railWidthQuery_eval,smallConstant_eval _ _ _ (by decide)]
  change (src.paddedWidth+src.paddedWidth+1)/2 = _
  omega

theorem railHighQuery_eval (src : Source) (i : ℕ) :
    railHighQuery.eval src.tape i = src.paddedWidth+1 := by
  change railWordWidthQuery.eval src.tape i + (smallConstant 1).eval src.tape i = _
  rw [railWordWidthQuery_eval,smallConstant_eval _ _ _ (by decide)]

theorem railTailQuery_eval (src : Source) : railTailQuery.eval src.tape 0 = RailTail src.paddedWidth := by
  change frameWidthQuery.eval src.tape 0 - railWidthQuery.eval src.tape 0 = _
  rw [frameWidthQuery_eval,railWidthQuery_eval]
  change frameWidth src.paddedWidth - (src.paddedWidth+src.paddedWidth+1) =
    frameWidth src.paddedWidth - (src.paddedWidth+(src.paddedWidth+1))
  omega

private def copyField : Query :=
  let pos := positionQuery 4
  let live := Query.arithAt .less pos railWordWidthQuery
  .arithAt .mul live (.arithAt .add pos (smallConstant 1))

private theorem sourceWidthFit (src : Source) :
    (src.paddedWidth+1)*2 ≤ (src.tape.length+2)^4 := by
  have n := src.tape_length
  have a : src.paddedWidth+1 ≤ 2*(src.tape.length+2) := by unfold Source.paddedWidth; omega
  have sq : 2*2 ≤ (src.tape.length+2)^2 :=
    Nat.pow_le_pow_left (by omega : (2 : ℕ) ≤ src.tape.length+2) 2
  have f : 2*(src.tape.length+2) ≤ (src.tape.length+2)^2 := by rw [pow_two]; gcongr; omega
  rw [pow_succ]
  calc
    _ ≤ (2*(src.tape.length+2))*2 := Nat.mul_le_mul_right _ a
    _ = 4*(src.tape.length+2) := by ring
    _ ≤ (src.tape.length+2)^3*(src.tape.length+2) := by
      gcongr
      exact sq.trans (Nat.pow_le_pow_right (by omega) (by decide))

private theorem copyField_eval (src : Source) (i : Fin (src.paddedWidth+1)) :
    copyField.eval src.tape i.val = (railOrigin src.paddedWidth i).elim 0 (fun j => j.val+1) := by
  have fit : i.val < (src.tape.length+2)^4 := by have := sourceWidthFit src; have := i.isLt; omega
  change (if (positionQuery 4).eval src.tape i.val < railWordWidthQuery.eval src.tape i.val then 1 else 0) *
    ((positionQuery 4).eval src.tape i.val + (smallConstant 1).eval src.tape i.val) = _
  rw [positionQuery_eval _ _ _ fit,railWordWidthQuery_eval,smallConstant_eval _ _ _ (by decide)]
  by_cases live : i.val < src.paddedWidth <;> simp [railOrigin,live]

private def emitRailCopy : Transducer := emitScatter railWordWidthQuery railHighQuery copyField
private def emitRailFlip : Transducer := parallelFrame (idleFrame railWordWidthQuery) (emitAllX railHighQuery)

private theorem emitRailCopy_output (src : Source) :
    emitRailCopy.output src.tape = Input.ofList
      (encode ((railCopy src.paddedWidth).map (Layer.rename finSumFinEquiv.toEmbedding))).bits :=
  emitScatter_output _ _ _ _ _ (railWordWidthQuery_eval src 0) (railHighQuery_eval src 0) (copyField_eval src)

private theorem emitRailFlip_output (src : Source) :
    emitRailFlip.output src.tape = Input.ofList
      (encode ((railFlip src.paddedWidth).map (Layer.rename finSumFinEquiv.toEmbedding))).bits := by
  let w := src.paddedWidth
  let a := encode ([] : Program (Fin w))
  let b := encode (NativePauli.program (fun _ : Fin (w+1) => true) (fun _ => false))
  have aOut : (idleFrame railWordWidthQuery).output src.tape = Input.ofList a.bits := by
    rw [idleFrame_output,railWordWidthQuery_eval]
    rfl
  have bOut : (emitAllX railHighQuery).output src.tape = Input.ofList b.bits :=
    emitAllX_output _ _ _ (railHighQuery_eval src 0) (sourceWidthFit src)
  rw [emitRailFlip,parallelFrame_output _ _ _ a b aOut bOut,railFlip,
    encode_parallel_offset _ rfl (fun _ => rfl) (fun _ => rfl)]

private def emitRailPhase (prepare : Bool) : Transducer :=
  if prepare then serialGen emitRailCopy emitRailFlip else serialGen emitRailFlip emitRailCopy

private theorem emitRailPhase_output (prepare : Bool) (src : Source) :
    (emitRailPhase prepare).output src.tape = Input.ofList
      (encode ((railPhase prepare src.paddedWidth).map (Layer.rename finSumFinEquiv.toEmbedding))).bits := by
  let w := src.paddedWidth
  let a := encode ((railCopy w).map (Layer.rename finSumFinEquiv.toEmbedding))
  let b := encode ((railFlip w).map (Layer.rename finSumFinEquiv.toEmbedding))
  have ha : emitRailCopy.output src.tape = Input.ofList a.bits := emitRailCopy_output src
  have hb : emitRailFlip.output src.tape = Input.ofList b.bits := emitRailFlip_output src
  cases prepare
  · rw [emitRailPhase,ite_eq_right (by decide),serialGen_output _ _ _ b a rfl hb ha]
    simp only [railPhase,ite_eq_right (by decide : ¬ false = true),railClear,a,b,encode,List.map_append,w]
  · rw [emitRailPhase,ite_eq_left rfl,serialGen_output _ _ _ a b rfl ha hb]
    simp only [railPhase,if_true,railPrep,a,b,encode,List.map_append,w]

/-- Initialization or uncomputation, on the full frame with all later
interval work wires idle. The input tape determines both widths. -/
@[no_expose] def emitRailFrame (prepare : Bool) : Transducer :=
  parallelFrame (emitRailPhase prepare) (idleFrame railTailQuery)

theorem emitRailFrame_output (prepare : Bool) (src : Source) :
    (emitRailFrame prepare).output src.tape =
      Input.ofList (encode (railFrameProgram prepare src.paddedWidth)).bits := by
  let w := src.paddedWidth
  let q := ([] : Program (Fin (RailTail w)))
  let p := (railPhase prepare w).map (Layer.rename finSumFinEquiv.toEmbedding)
  have b : (idleFrame railTailQuery).output src.tape = Input.ofList (encode q).bits := by
    rw [idleFrame_output,railTailQuery_eval]
    rfl
  let e : Fin (w+(w+1)) ⊕ Fin (RailTail w) ↪ Fin (frameWidth w) :=
    (finSumFinEquiv.trans (finCongr (railTail_fit w))).toEmbedding
  have enc := encode_parallel_offset e (railTail_fit w).symm (fun _ => rfl) (fun _ => rfl) p q
  rw [emitRailFrame,parallelFrame_output _ _ _ _ _ (emitRailPhase_output prepare src) b,← enc]
  unfold railFrameProgram
  rw [parallel_nil_eq,parallel_nil_eq,map_rename_rename,map_rename_rename,map_rename_rename]
  rfl

theorem emitRailFrame_read (prepare : Bool) (src : Source) :
    read ((emitRailFrame prepare).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,railFrameProgram prepare src.paddedWidth⟩ := by
  rw [emitRailFrame_output,Input.toList_ofList,read_encode_bits]

theorem emitRailFrame_workspace (prepare : Bool) : ∃ C, ∀ n,
    (emitRailFrame prepare).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitRailFrame prepare).workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
