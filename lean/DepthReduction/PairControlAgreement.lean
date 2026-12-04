module

public import DepthReduction.PairTranscript
public import DepthReduction.PairOffsets

/-! # The native Fourier rows read the emitted control and terminal values -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Junction OccurrenceGraph Circuit Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
variable (s : RoundState) (out : s.fresh.Wire → Bool)
local notation "P" => s.chain.banks
local notation "K" => s.chain.cut
local notation "R" => record s out

private theorem member (z : Site P) : oldSite P z ∈ sitesAt P z.1.val := by
  have here : bankAt P z.1.val = s.chain.banks.get z.1 := by simp [bankAt,List.get_eq_getElem]
  unfold sitesAt; rw [here]; unfold number
  exact List.mem_map.mpr ⟨⟨(s.chain.banks.get z.1).get z.2,z.2.val⟩,List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.get_eq_getElem]),rfl⟩

theorem recorded_offset (locality : CutLocal P K) (z : Site P) (i : Fin (term P z).length) :
    s.rowOffset out z i = incomingRecord P K R z.1.val (axisData P ⟨z,i⟩) := by
  rw [s.rowOffset_predecessors locality]
  have eq (j : ℕ) : precedingSites P j = (if j=0 then [] else sitesAt P (j-1)) := by cases j <;> simp [precedingSites]
  simp only [incomingRecord,eq]; rfl

theorem left_row (b : Pair s) (z : Site P) (atLeft : z.1.val = 2*b.val)
    (i : Fin (term P z).length) (good : FixedTranscript.supported s out) (locality : CutLocal P K) :
    s.rowControl out z i = eval ((left (oldSite P z) none).corrected i) R ∧
    ∀ dst ∈ destinations (crossing s b) (oldSite P z) (rights s b),
      R (.write (siteId P z) i dst) = xor (R (.source (siteId P z) i)) (s.rowOffset out z i) := by
  have hz : oldSite P z ∈ lefts s b := by
    change oldSite P z ∈ sitesAt P (2*b.val)
    rw [←atLeft]
    exact member s z
  constructor
  · exact (record_terminal s out ⟨z,i⟩).symm.trans ((terminal_values s out b good).1 _ hz i)
  · intro dst hd
    rw [recorded_offset s out locality,atLeft]
    exact left_incoming_record s out b good _ hz i dst hd

theorem right_row (b : Pair s) (z : Site P) (atRight : z.1.val = 2*b.val+1)
    (i : Fin (term P z).length) (good : FixedTranscript.supported s out) (locality : CutLocal P K)
    (agree : agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b)) :
    s.rowControl out z i = eval ((right (crossing s b) (lefts s b) (oldSite P z)).corrected i) R ∧
      R (.write (siteId P z) i none) = R (.source (siteId P z) i) ∧
      eval (inherited (crossing s b) (lefts s b) (oldSite P z) i) R =
        xor (R (.source (siteId P z) i)) (s.rowOffset out z i) := by
  have hz : oldSite P z ∈ rights s b := by
    change oldSite P z ∈ sitesAt P (2*b.val+1)
    rw [←atRight]
    exact member s z
  refine ⟨(record_terminal s out ⟨z,i⟩).symm.trans ((terminal_values s out b good).2 _ hz i),write_right s out b good _ hz i,?_⟩
  rw [recorded_offset s out locality,atRight]
  exact right_incoming_record s out b good agree _ hz i

end
end DepthReduction.Pairing.BlockResidual
