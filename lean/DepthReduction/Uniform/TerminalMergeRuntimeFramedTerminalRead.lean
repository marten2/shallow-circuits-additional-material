module

public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalRead
public import DepthReduction.Uniform.TerminalMergeCollectedTerminalContract
public import DepthReduction.Uniform.TerminalMergeCollectedGeometry
public import DepthReduction.Uniform.TerminalMergeExitSourceBytes

/-! # Emit the framed terminal, including the last elimination clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

open Circuit Circuit.TerminalChain CircuitCode Manuscript Paper.Composition MergeViewDriver
open ExitCompile TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def emitter := rawFramedSuccessorTerminal 12 exteriorOldCount

def localWriter (C E j : ℕ) (root : Input) : ExitBytes.Writer :=
  let clock := paddedLocalOutputTick emitter C E j root (RuntimeTerminalRead.selected j)
  ⟨_,some (Padded.initial (compilerGraphTarget j)),RuntimeTerminalRead.byteTick clock⟩

theorem localWriter_exact {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E parent : ℕ)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let i : Fin j := ⟨parent,by omega⟩
    let ops := ordinaryPreparationSet p ord j
    let N := CanonicalMergeOldWidth (ops i).state
    let whereTo := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord j i)
    ∃ (M : ℕ) (fit : N ≤ M) (P : Program (Fin M)) (bs : List Bool),
      let place := (writePrefixLayout N M fit).symm.toEmbedding.trans
        (whereTo.sumMap (Function.Embedding.refl (Fin (M-N))))
      ExitBytes.complete (localWriter C E j root) bs ∧
      read bs = some ⟨M,P⟩ ∧ depth P ≤ 4*bankDepthBound+3 ∧
      bs.length < paddedLocalByteCapacity emitter C E root.length ∧
      ∀ ξ : Ket (OrdinaryEntryAmbient p ord j),
        run (P.map (Layer.rename place)) (cleanInput ξ) =
          cleanInput (ordinaryParentNamedAction p ord j i ξ) := by
  intro root j i ops N whereTo
  have terminal := ordinaryTerminalCutoff_bounded p ord
  rw [← cutoff] at terminal
  have same : ordinaryOriginChildChain p ord i.val =
      (ordinaryRoundOriginOperand p ord (parent+1)).state.chain :=
    (ordinaryRoundOriginStep p ord parent).sameChain.symm
  have b : (ordinaryOriginChildChain p ord i.val).banks.length ≤ 4 := by
    rw [same]
    exact terminal
  obtain ⟨M,fit,P,accepted,depth,act⟩ := ordinaryFramedTerminal_ambient p ord j i b
  let bs := (emitter.output (operandTapeAt root parent)).toList
  have selection : (RuntimeTerminalRead.selected j).val = parent := by
    change parent+1-1 = parent
    omega
  have tape : operandTapeAt root parent = (ops i).tape := ordinaryCompactRoundEmitter_output p ord parent
  have tr := paddedLocalOutput_stream emitter C E j root (RuntimeTerminalRead.selected j) fits
  have sz := paddedLocalOutput_length_lt emitter C E j root (RuntimeTerminalRead.selected j) fits
  rw [selection] at tr sz
  have room : bs.length < paddedLocalByteCapacity emitter C E root.length := by
    simpa only [bs,Input.toList,List.length_ofFn] using sz
  refine ⟨M,fit,P,bs,RuntimeTerminalRead.byteTick_complete tr,?_,depth,room,act⟩
  change read (emitter.output (operandTapeAt root parent)).toList = some ⟨M,P⟩
  rw [tape]
  exact accepted

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal
