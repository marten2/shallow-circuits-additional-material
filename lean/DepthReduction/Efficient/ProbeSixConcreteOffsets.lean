module

public import DepthReduction.Efficient.ProbeSixPhysicalMatrix
public import DepthReduction.Efficient.ProbeSixRoundProduct
public import DepthReduction.Efficient.ProbeSixTranscriptRows
public import DepthReduction.PairControlAgreement
public import DepthReduction.PairBellCharacters

/-! # Chronological row controls on the physical six-qubit transcript -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.ConcreteOffsets

open Bank Circuit Pairing Pairing.RoundLayout Pairing.RoundWriteKernel
open OccurrenceGraph Paper.Composition Preparation.SiteReadout
open Placement (BlockData occurrenceData occurrence_data_at transportData
  blockReadoutFrame blockReadoutFlip blockReadoutZ)
open Pairing.BlockResidual (precedingSites incomingRecord)
open Pairing.RoundEntrance.Placed (sourceBits probeBits)
open scoped Classical

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState) (r : (ResourceRegister s (physicalExtra s)).Wire → Bool)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- Restrict the physical output word to the old round's public and working wires. -/
def paperWord : s.fresh.Wire → Bool := r ∘ oldResourceOnPhysical s

/-- The public bits in the output of the actual six-qubit schedule. -/
def recordBits : Pairing.Wire → Bool :=
  PhysicalMatrix.raw s (Sum.elim (fun _ => false) r)

/-- The physical transcript and the restriction to the numbered detector agree on every numbered name. -/
theorem record_on_numbered_names (w : Pairing.Wire) (hw : w ∈ Placement.names P D) :
    recordBits s r w = Placement.value P D
      (r ∘ Sum.inl ∘ Placement.fromPhysical P D) w := by
  let q : Placement.RoundNamed P D := ⟨w,Finset.mem_union_left _ hw⟩
  rw [recordBits, PhysicalMatrix.raw_named s _ q]
  simp only [Placement.value, dite_eq_left hw]
  rfl

theorem record_on_paper_names (w : Pairing.Wire) (hw : w ∈ names P D) :
    recordBits s r w = BlockResidual.record s (paperWord s r) w := by
  let q : Placement.RoundNamed P D := ⟨w,Finset.mem_union_left _ (Finset.mem_union_left _ hw)⟩
  rw [recordBits, PhysicalMatrix.raw_named s _ q]
  simp only [BlockResidual.record, NamedWriteMatrix.raw, dite_eq_left hw]
  rfl

/-- The public output provides a supported Fourier transcript at every clock. -/
def SupportedRecord : Prop :=
  ∀ i : Clock (WriteKernel.stages D P),
    Supported ((WriteKernel.stages D P).get i) (recordBits s r) (recordBits s r)

/-- Each physical port has the same bit as its six-qubit source. -/
def CopyAgreement : Prop :=
  ∀ (b : PairIndex P)
      (p : CubicPreparation.SixPort (innerCut P D b) (leftSites P b) (rightSites P b)),
    recordBits s r (CubicPreparation.sixPortName (innerCut P D b) (leftSites P b) (rightSites P b) p) =
      recordBits s r (CubicPreparation.sixName (innerCut P D b) (leftSites P b) (rightSites P b) p.1)

def blockSource : BlockData P := fun q i => recordBits s r (.source (atSite P q).id i)

def blockOffset : BlockData P := fun q i =>
  incomingRecord P D (recordBits s r) (atSite P q).id.bank (atSite P q).axes[i]

theorem block_frame (good : SupportedRecord s r) (q : BlockSite P)
    (i : Fin (atSite P q).axes.length) :
    blockReadoutFrame P D (recordBits s r) (recordBits s r) q i =
      recordBits s r (.terminal (atSite P q).id i) := by
  obtain ⟨b,j|j⟩ := q
  · exact ((WriteKernel.terminal_values P D (recordBits s r) b good).1
      _ ((leftSites P b).get_mem j) i).symm
  · exact (Placement.block_readout_frame_right P D (recordBits s r) (recordBits s r) ⟨b,j⟩ i).trans
      ((WriteKernel.terminal_values P D (recordBits s r) b good).2
        _ ((rightSites P b).get_mem j) i).symm

theorem block_flip (good : SupportedRecord s r) (copies : CopyAgreement s r)
    (q : BlockSite P) (i : Fin (atSite P q).axes.length) :
    blockReadoutFlip P D (recordBits s r) (recordBits s r) q i =
      xor (blockSource s r q i) (blockOffset s r q i) := by
  obtain ⟨b,j|j⟩ := q
  · let z := (leftSites P b).get j
    have hz : z ∈ leftSites P b := (leftSites P b).get_mem j
    change recordBits s r (.write z.id i none) =
      xor (recordBits s r (.source z.id i)) (incomingRecord P D (recordBits s r) z.id.bank z.axes[i])
    rw [site_bank P hz]
    exact WriteKernel.left_incoming_record P D (recordBits s r) b good z hz i none
      (by simp [destinations])
  · let z := (rightSites P b).get j
    have hz : z ∈ rightSites P b := (rightSites P b).get_mem j
    change eval (inherited (innerCut P D b) (leftSites P b) z i) (recordBits s r) =
      xor (recordBits s r (.source z.id i)) (incomingRecord P D (recordBits s r) z.id.bank z.axes[i])
    rw [site_bank P hz]
    exact WriteKernel.right_incoming_numbered P D (recordBits s r) b good (copies b) z hz i

private theorem transport_apply {u v : OldSite A} (e : u = v) (f : Left.Data v.axes.length)
    (i : Fin u.axes.length) :
    transportData e f i = f (Fin.cast (congrArg (fun t : OldSite A => t.axes.length) e) i) := by
  subst v
  rfl

private theorem axis_cast {u v : OldSite A} (e : u = v) (i : Fin u.axes.length) :
    v.axes.get (Fin.cast (congrArg (fun t : OldSite A => t.axes.length) e) i) = u.axes.get i := by
  subst v
  rfl

private theorem terminal_mem {k : ℕ} (z : OldSite s.chain.Name) (hz : z ∈ sitesAt P k)
    (i : Fin z.axes.length) : .terminal z.id i ∈ names P D := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  let a : Site P := bankOccurrence P (⟨j,hj⟩ : Fin (sitesAt P k).length)
  have same : oldSite P a = (sitesAt P k)[j] := bankOccurrence_old P _
  let l := Fin.cast (congrArg (fun t : OldSite s.chain.Name => t.axes.length) same.symm) i
  have id : siteId P a = ((sitesAt P k)[j]).id := congrArg OldSite.id same
  rw [← id]
  exact (axis P D (⟨a,l⟩ : Axis P) (w := .terminal (siteId P a) l)
    (by simp [axisNames])).property

private theorem incoming_agreement (k : ℕ) (w : s.chain.Name) :
    incomingRecord P D (recordBits s r) k w =
      incomingRecord P D (BlockResidual.record s (paperWord s r)) k w := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold incomingRecord
    apply congrArg Junction.parity
    apply List.map_congr_left
    rintro ⟨z,i⟩ hi
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    have same : t = z := congrArg Sigma.fst eq
    subst t
    exact record_on_paper_names s r _ (terminal_mem s z ht i)

/-- The frame used by the per-site product is the actual output row control. -/
theorem occurrence_frame_eq (good : SupportedRecord s r) :
    occurrenceData P (blockReadoutFrame P D (recordBits s r) (recordBits s r)) =
      s.rowControl (paperWord s r) := by
  funext v i
  obtain ⟨q,rfl⟩ := occurrence_surjective P v
  let a : Site P := occurrenceOf P q
  have e : oldSite P a = atSite P q := occurrence_old P q
  rw [occurrence_data_at, transport_apply e, block_frame s r good]
  have id : siteId P a = (atSite P q).id := congrArg OldSite.id e
  change recordBits s r (.terminal (atSite P q).id i.val) = s.rowControl (paperWord s r) a i
  have member : Wire.terminal (siteId P a) i ∈ names P D :=
    (axis P D (⟨a,i⟩ : Axis P) (w := .terminal (siteId P a) i) (by simp [axisNames])).property
  rw [← id, record_on_paper_names s r _ member]
  exact s.raw_terminal ⟨a,i⟩ (paperWord s r)

/-- The offset in the per-site product is the chronological data-row offset. -/
theorem occurrence_offset_eq (locality : CutLocal P D) :
    occurrenceData P (blockOffset s r) = s.rowOffset (paperWord s r) := by
  funext v i
  obtain ⟨q,rfl⟩ := occurrence_surjective P v
  let a : Site P := occurrenceOf P q
  have e : oldSite P a = atSite P q := occurrence_old P q
  rw [occurrence_data_at, transport_apply e]
  change incomingRecord P D (recordBits s r) (atSite P q).id.bank
    ((atSite P q).axes.get (Fin.cast (congrArg (fun t : OldSite s.chain.Name => t.axes.length) e) i)) = s.rowOffset (paperWord s r) a i
  have bank : a.1.val = (atSite P q).id.bank := congrArg (fun t : OldSite s.chain.Name => t.id.bank) e
  rw [axis_cast e, ← bank, incoming_agreement s r, BlockResidual.recorded_offset s _ locality]
  rfl

theorem occurrence_source_eq :
    occurrenceData P (blockSource s r) = (fun v => sourceBits P D v (paperWord s r)) := by
  funext v i
  obtain ⟨q,rfl⟩ := occurrence_surjective P v
  let a : Site P := occurrenceOf P q
  have e : oldSite P a = atSite P q := occurrence_old P q
  rw [occurrence_data_at, transport_apply e]
  have id : siteId P a = (atSite P q).id := congrArg OldSite.id e
  change recordBits s r (.source (atSite P q).id i.val) = sourceBits P D a (paperWord s r) i
  have member : Wire.source (siteId P a) i ∈ names P D :=
    (axis P D (⟨a,i⟩ : Axis P) (w := .source (siteId P a) i) (by simp [axisNames])).property
  rw [← id, record_on_paper_names s r _ member]
  simp only [BlockResidual.record, NamedWriteMatrix.raw, dite_eq_left member]
  rfl

theorem occurrence_probe_eq :
    occurrenceData P (blockReadoutZ P D (recordBits s r) (recordBits s r)) =
      (fun v => probeBits P D v (paperWord s r)) := by
  funext v i
  obtain ⟨q,rfl⟩ := occurrence_surjective P v
  let a : Site P := occurrenceOf P q
  have e : oldSite P a = atSite P q := occurrence_old P q
  have localBit (q : BlockSite P) (j : Fin (atSite P q).axes.length) :
      blockReadoutZ P D (recordBits s r) (recordBits s r) q j =
        recordBits s r (.pauliZ (atSite P q).id j) := by
    obtain ⟨b,k|k⟩ := q <;> rfl
  rw [occurrence_data_at, transport_apply e, localBit]
  have id : siteId P a = (atSite P q).id := congrArg OldSite.id e
  change recordBits s r (.pauliZ (atSite P q).id i.val) = probeBits P D a (paperWord s r) i
  have member : Wire.pauliZ (siteId P a) i ∈ names P D :=
    (axis P D (⟨a,i⟩ : Axis P) (w := .pauliZ (siteId P a) i) (by simp [axisNames])).property
  rw [← id, record_on_paper_names s r _ member]
  simp only [BlockResidual.record, NamedWriteMatrix.raw, dite_eq_left member]
  rfl

/-- The product of local Fourier factors is the coefficient of the chronological data word. -/
theorem product_data_eq (good : SupportedRecord s r) (locality : CutLocal P D) (c : s.ProbeControls) :
    (∏ v : Site P, OrderedData.coefficient
      (occurrenceData P (blockReadoutFrame P D (recordBits s r) (recordBits s r)) v)
      (occurrenceData P (blockOffset s r) v) (c v) RoundState.coordAll) =
      ∏ v : Site P, s.rowCoefficient (paperWord s r) v (c v) := by
  rw [occurrence_frame_eq s r good, occurrence_offset_eq s r locality]
  rfl

end
end DepthReduction.Efficient.ProbeSix.ConcreteOffsets
