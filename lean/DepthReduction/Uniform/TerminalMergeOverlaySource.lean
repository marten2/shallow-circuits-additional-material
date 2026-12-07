module

public import DepthReduction.Uniform.TerminalMergeRuntimeOverlay
public import DepthReduction.Uniform.TerminalMergeOverlayHandler
public import DepthReduction.Uniform.TerminalMergePaddedCompactEntry

/-! # The queried overlay input is the original ordinary circuit -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Circuit.TerminalChain Manuscript Merge
open MergeViewDriver TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- The selected source reader, transfer reader, and address reader are
mutually exclusive states of the same write-only six-clock stream. -/
def ordinaryOverlayHandler (C E j k : ℕ) (root : Input) :=
  RuntimeEntryOverlay.sourceHandler (RuntimeAddress.handler C E j root)
    (RuntimeTransfer.handler (widthHandler C E j root) (TerminalSerializedChain.logicalWidthQuery.eval root 0) k)
    (RuntimeCompactEntry.handler C E j root) RuntimeCompactEntry.Request.count RuntimeCompactEntry.Request.field k

def ordinaryOverlayTick (C E k : ℕ) (root : Input) :=
  let j := ordinaryMergeRoundCount.eval root 0
  tick (RuntimeEntryOverlay.step k) RuntimeEntryOverlay.resume (ordinaryOverlayHandler C E j k root)

theorem ordinaryOverlayLiveWidth {n : ℕ} (p : Program (Fin n)) :
    TerminalSerializedChain.logicalWidthQuery.eval (Input.ofList (encode p).bits) 0 = n := by
  change TerminalSerializedChain.logicalWidthQuery.eval (Input.ofList
    (putNat n ++ putList (putList putGate) (encode p).clocks)) 0 = n
  exact TerminalNamedCut.readFirstUnary _ _

/-- The actual selected operand supplies the compact program and byte
reader, with the same preparation chart as the numeric address call. -/
theorem ordinaryOverlayRound_of_fits {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ) (valid : k ≤ j+1)
    (i : Fin k)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) :
    let root := Input.ofList (encode p).bits
    let a := ordinaryPreparationSet p ord k i
    let round : Fin (j+1) := ⟨i.val,i.isLt.trans_le valid⟩
    ∃ src : Program (Fin (CanonicalMergeOldWidth a.state)),
      Padded.Writes (RuntimeCompactEntry.writerTick C E j root round)
          (RuntimeCompactEntry.initial C E root.length j) (encode src).bits ∧
        (encode src).bits.length < compactEntryByteCapacity C E root.length ∧
        depth src = 3 ∧
        read ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output a.tape).toList =
          some ⟨CanonicalMergeOldWidth a.state,src⟩ ∧
        ∀ l ∈ src, ∀ g ∈ l.gates, CompactEntryGate g := by
  intro root a round
  obtain ⟨q,bytes,rows,_⟩ := a.compactEntry_encoded
  have tape : operandTapeAt root round.val = a.tape :=
    ordinaryCompactRoundEmitter_output p ord i.val
  have trace := paddedLocalOutput_stream (rawCompactPhysicalEnterCode 12 exteriorOldCount) C E j root round fits
  have room := compactEntry_output_lt C E j root round fits
  rw [tape,bytes,Input.toList_ofList] at trace
  rw [tape,bytes] at room
  have parsed : read ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output a.tape).toList =
      some ⟨CanonicalMergeOldWidth a.state,q⟩ := by
    rw [bytes,Input.toList_ofList,read_encode_bits]
  exact ⟨q,trace,room,rows,parsed,a.compactEntry_alphabet q parsed⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
