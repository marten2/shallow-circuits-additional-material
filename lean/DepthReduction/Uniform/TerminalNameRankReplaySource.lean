module

public import DepthReduction.Uniform.TerminalNameRankReplay
public import DepthReduction.Uniform.TerminalMergeCompactRun
public import DepthReduction.Uniform.TerminalMergeVirtualBudget

/-! # Name-rank replay on the actual compact successor tapes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNameRank.Replay

open VirtualOperand.Local Routine

/-- The state slot count is a constant of the checked rank code. -/
def rankSlots : ℕ := (rankRoutine 0).layout.slots

theorem rankRoutine_slots (length : ℕ) : (rankRoutine length).layout.slots = rankSlots := by
  let emit : Transducer := ⟨.counter rankMachine,.counter rankMachine⟩
  have slots := transducerSlots (wordCapacity_enough length) (wordCapacity_enough 0) emit
  simp only [transducerRoutine,emit,select,mapInput,mapOutput,queryRoutine,Layout.sum] at slots
  change (rankRoutine length).layout.slots + (rankRoutine length).layout.slots+1 =
    rankSlots + rankSlots+1 at slots
  omega

theorem checkpointBits_logarithmic (length : ℕ) :
    checkpointBits length ≤ 4*rankSlots*Nat.clog 2 (length+2) := by
  simpa only [rankRoutine_slots,Nat.mul_left_comm rankSlots 4,Nat.mul_assoc] using checkpointBits_le length

end DepthReduction.Uniform.TerminalNameRank.Replay

namespace DepthReduction.Uniform.TerminalMergeReceiver

open TerminalNameRank TerminalNameRank.Replay TerminalNameFlatten TerminalNamedBankEmit
  TerminalMergeRecords TerminalInput TerminalMergeSchedule VirtualOperand.Local
open Bank Circuit CircuitCode Manuscript Manuscript.Merge Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The flat, unranked input to the rank-tape branch of the compact
successor. It is generated from the source operand itself. -/
def successorRankInput (bound : ℕ) : Transducer :=
  flattenNameTape.comp (rawFirstMergeSuccessor bound)

theorem rawCompactMergeSuccessor_rankInput (bound : ℕ) (operand : Input) :
    (rawCompactMergeSuccessor bound).output operand =
      replayBankTape.output ((rankTapeSerializer.output ((successorRankInput bound).output operand)).append
        ((rawFirstMergeSuccessor bound).output operand)) := by
  simp only [rawCompactMergeSuccessor,rankedBankSerializer,successorRankInput,
    Transducer.comp_output,Transducer.append_output,preserveTape_run]

/-- The selected occurrences are those of this exact pre-rank tape,
including the leading cut row. This is the intermediate stream, before
compact IDs replace the old names. -/
def ordinarySuccessorRankInput (round : ℕ) : Transducer :=
  (successorRankInput 12).comp (compactRoundEmitter ordinaryBodyOperand round)

/-- The scoped flat tape comes from the real successor applied to a
source-derived operand. The decoded names certify that tape's contents. -/
theorem ordinarySuccessorRankInput_tape {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (j : ℕ) :
    let root := Input.ofList (encode p).bits
    ∃ names : List ℕ, (ordinarySuccessorRankInput j).output root = nameTape names := by
  let a := compactMergeRun (ordinaryCompactSeed p ord) j
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output 12 a.state.chain a.name a.injective
    a.cuts a.cutTable a.hadamard a.noReadOnly a.degree
  obtain ⟨bytes,_,_,_,_⟩ := rawFirstMergeSuccessor_output 12 a.state a.name a.injective a.cuts h symbolic
  intro root
  rw [ordinarySuccessorRankInput,Transducer.comp_output,ordinaryCompactRoundEmitter_output p ord j]
  change ∃ names : List ℕ, (successorRankInput 12).output (mergeTape a.cuts (encodedBanks a.state.chain a.name)) = nameTape names
  rw [successorRankInput,Transducer.comp_output,bytes]
  exact ⟨_,flattenNameTape_run _⟩

/-- Finite trace and read/resume certificate for one selected occurrence.
The state list and known result are proof data. The runtime entry points
consume only the read-only local input, occurrence index and checkpoint. -/
def OccurrenceReplay (input : Input) (occ result : ℕ) : Prop :=
  let p := rankRoutine input.length
  ∃ (xs : List p.State) (value : Fin (WordCapacity input.length)),
    Complete (advance p input) (rankStartOn input occ) xs ∧
    (∃ last : p.State, xs.getLast? = some last ∧ p.step last = .done value) ∧
    value.val = result ∧
    ∀ (i : Fin xs.length) (request : Fin (WordCapacity input.length)) (continuation : p.State),
      p.step (xs.get i) = .read request continuation →
      ∃ (cp : Checkpoint input.length), cp.val = i.val ∧
        replayReadOn input occ cp = some (request,continuation) ∧
        replayNextOn input occ cp = some (input.read request.val,
          p.step (p.answer continuation (input.read request.val)))

theorem occurrenceReplay_nameTape (names : List ℕ) (occ : Fin names.length) :
    OccurrenceReplay (nameTape names) occ.val (names.dedup.idxOf (names.get occ)) := by
  obtain ⟨xs,value,trace,done,eq⟩ := rank_complete names occ
  refine ⟨xs,value,trace,done,eq,?_⟩
  intro i request continuation read
  obtain ⟨cp,ordinal,first,reply⟩ := suspendedRank_replay names occ trace i request continuation read
  refine ⟨cp,ordinal,first,?_⟩
  change replayNext names occ cp = _
  unfold replayNext replayNextOn
  rw [← show replayReply names occ cp = replayReplyOn (nameTape names) occ.val cp from rfl,reply]
  rfl

/-- At every actual ordinary compact merge boundary, the fixed
`rankCode` trace and all its resumed reads use the flat tape emitted
from the original program. -/
theorem ordinarySuccessorRankInput_replay {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (j : ℕ) :
    let input := (ordinarySuccessorRankInput j).output (Input.ofList (encode p).bits)
    ∃ names : List ℕ, input = nameTape names ∧ ∀ occ : Fin names.length,
      OccurrenceReplay input occ.val (names.dedup.idxOf (names.get occ)) := by
  obtain ⟨names,tape⟩ := ordinarySuccessorRankInput_tape p ord j
  refine ⟨names,tape,fun occ => ?_⟩
  rw [tape]
  exact occurrenceReplay_nameTape names occ

end
end DepthReduction.Uniform.TerminalMergeReceiver
