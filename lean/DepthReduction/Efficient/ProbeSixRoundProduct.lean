module

public import DepthReduction.Efficient.ProbeSixReceivingProduct
public import DepthReduction.SignSitePorts

/-! # Product of the native left and six-qubit right readouts -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing RoundLayout OccurrenceGraph SiteCompiler
open Preparation.SiteReadout
open Paper.Composition.RoundState (coordAll xorShift position_sum)
open OrderedData (walsh readNormalization from_eigenvalue)
open Preparation.SlotSupport (coefficient)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- Read an original occurrence in the numbered left/right layout. -/
def blockMatrix (v out rightOut : Wire → Bool) :
    (q : BlockSite ps) → Left.Matrix (atSite ps q).axes.length
  | ⟨b,.inl i⟩ => Left.measuredColumn (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (bothUnique ps cut b) i v out
  | ⟨b,.inr i⟩ => (receiverReadout ps cut ⟨b,i⟩ rightOut).matrix

def occurrenceMatrix (v out rightOut : Wire → Bool) (o : Site ps) :
    Left.Matrix (term ps o).length :=
  Equiv.piCongrLeft (fun s : Site ps => Left.Matrix (term ps s).length) (blockOccurrence ps)
    (fun q => BlockResidual.transportedColumn (occurrence_old ps q) (blockMatrix ps cut v out rightOut q)) o

omit [DecidableEq A] in
private theorem transported_apply {s t : OldSite A} (e : s = t) (M : Left.Matrix t.axes.length)
    (u : SignTuple s.axes.length) :
    BlockResidual.transportedColumn e M u.1 u.2 =
      M (dataTuple e u).1 (dataTuple e u).2 := by
  subst t
  rfl

theorem occurrence_matrix_at (v out rightOut : Wire → Bool) (q : BlockSite ps) :
    occurrenceMatrix ps cut v out rightOut (occurrenceOf ps q) =
      BlockResidual.transportedColumn (occurrence_old ps q) (blockMatrix ps cut v out rightOut q) :=
  Equiv.piCongrLeft_apply_apply (fun s : Site ps => Left.Matrix (term ps s).length) (blockOccurrence ps)
    (fun p => BlockResidual.transportedColumn (occurrence_old ps p) (blockMatrix ps cut v out rightOut p)) q

theorem occurrenceMatrix_block (v out rightOut : Wire → Bool) (t : SignTuples ps) (q : BlockSite ps) :
    occurrenceMatrix ps cut v out rightOut (occurrenceOf ps q)
        (t (occurrenceOf ps q)).1 (t (occurrenceOf ps q)).2 =
      blockMatrix ps cut v out rightOut q (localTuple ps t q).1 (localTuple ps t q).2 := by
  rw [occurrence_matrix_at]
  exact transported_apply (occurrence_old ps q) _ _

set_option maxHeartbeats 600000 in
/-- The right mask factors can now be multiplied with the already specified
physical left columns before the coherent sum over all original occurrences. -/
theorem round_tuple_columns (v out rightOut : Wire → Bool) (t : SignTuples ps) :
    (∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length,
        let q : BlockSite ps := ⟨b,.inl i⟩
        let u := localTuple ps t q
        Left.measuredColumn (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
          (bothUnique ps cut b) i v out u.1 u.2) *
      ((∏ r : NumberedReceiver ps,
        coefficient (receiverTuple ps t r).1 (receiverReadout ps cut r rightOut).exit) *
        numberedMaskBranch ps cut rightOut (tupleMaskInput ps t)) =
    ∏ o : Site ps, occurrenceMatrix ps cut v out rightOut o (t o).1 (t o).2 := by
  let entry (q : BlockSite ps) :=
    blockMatrix ps cut v out rightOut q (localTuple ps t q).1 (localTuple ps t q).2
  let read (o : Site ps) := occurrenceMatrix ps cut v out rightOut o (t o).1 (t o).2
  calc
    _ = (∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length, entry ⟨b,.inl i⟩) *
        ∏ r : NumberedReceiver ps, entry ⟨r.1,.inr r.2⟩ :=
      congrArg ((∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length, entry ⟨b,.inl i⟩) * ·)
        (tuple_receiving_product ps cut rightOut t)
    _ = (∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length, entry ⟨b,.inl i⟩) *
        ∏ b : PairIndex ps, ∏ i : Fin (rightSites ps b).length, entry ⟨b,.inr i⟩ :=
      congrArg ((∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length, entry ⟨b,.inl i⟩) * ·)
        (Fintype.prod_sigma fun r : NumberedReceiver ps => entry ⟨r.1,.inr r.2⟩)
    _ = ∏ b : PairIndex ps,
        ((∏ i : Fin (leftSites ps b).length, entry ⟨b,.inl i⟩) *
          ∏ i : Fin (rightSites ps b).length, entry ⟨b,.inr i⟩) := Finset.prod_mul_distrib.symm
    _ = ∏ b : PairIndex ps, ∏ i : Index (leftSites ps b) (rightSites ps b), entry ⟨b,i⟩ :=
      Finset.prod_congr rfl fun b _ => (Fintype.prod_sum_type (fun i => entry ⟨b,i⟩)).symm
    _ = ∏ b : PairIndex ps, ∏ i : Index (leftSites ps b) (rightSites ps b), read (occurrenceOf ps ⟨b,i⟩) :=
      Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun i _ =>
        (occurrenceMatrix_block ps cut v out rightOut t ⟨b,i⟩).symm
    _ = _ := prod_occurrences ps read

def blockReadoutZ (out rightOut : Wire → Bool) :
    (q : BlockSite ps) → Left.Data (atSite ps q).axes.length
  | ⟨b,.inl i⟩ => out ∘ (Pairing.left ((leftSites ps b).get i) none).z
  | ⟨b,.inr i⟩ => (receiverReadout ps cut ⟨b,i⟩ rightOut).z

def blockReadoutFrame (out rightOut : Wire → Bool) :
    (q : BlockSite ps) → Left.Data (atSite ps q).axes.length
  | ⟨b,.inl i⟩ => fun j => eval ((Pairing.left ((leftSites ps b).get i) none).corrected j) out
  | ⟨b,.inr i⟩ => (receiverReadout ps cut ⟨b,i⟩ rightOut).corrected

theorem block_readout_frame_right (out rightOut : Wire → Bool) (r : NumberedReceiver ps)
    (i : Fin (receiverSite ps r).axes.length) :
    blockReadoutFrame ps cut out rightOut ⟨r.1,.inr r.2⟩ i =
      eval (Efficient.corrected (receiverSite ps r)
        (Pairing.right (innerCut ps cut r.1) (leftSites ps r.1) (receiverSite ps r)) i) rightOut :=
  receiving_site_corrected (innerCut ps cut r.1) (leftSites ps r.1) (rightSites ps r.1) r.2 rightOut i

def blockReadoutFlip (out rightOut : Wire → Bool) :
    (q : BlockSite ps) → Left.Data (atSite ps q).axes.length
  | ⟨b,.inl i⟩ => out ∘ (Pairing.left ((leftSites ps b).get i) none).flip
  | ⟨b,.inr i⟩ => (receiverReadout ps cut ⟨b,i⟩ rightOut).off

private theorem leftResourceRow (κ : Amplitudes) {n : ℕ} (positive : 0 < n)
    (l : SiteCompiler.Left Wire n) (out : Wire → Bool) (M : Left.Matrix n)
    (branch : Left.ResourceBranch κ l out M) (μ d : Left.Data n)
    (off : ∀ i, out (l.flip i) = xor (μ i) (d i)) :
    ResourceRow κ μ (out ∘ l.z) d (fun i => eval (l.corrected i) out) M := by
  cases n with
  | zero => omega
  | succ k => exact Left.resource_row κ k l out M branch μ d _ off (fun _ => rfl)

/-- Every numbered site has an input-independent readout scalar with its
actual emitted correction, including the receiving-side six-qubit frame. -/
theorem block_resource_row (v out rightOut : Wire → Bool) (q : BlockSite ps)
    (κ : Amplitudes) (hκ : ∀ k, Factory.ShiftEigen (κ k))
    (positive : 0 < (atSite ps q).axes.length)
    (μ d : Left.Data (atSite ps q).axes.length)
    (off : ∀ i, blockReadoutFlip ps cut out rightOut q i = xor (μ i) (d i)) :
    ResourceRow κ μ (blockReadoutZ ps cut out rightOut q) d (blockReadoutFrame ps cut out rightOut q)
      (blockMatrix ps cut v out rightOut q) := by
  obtain ⟨b,i|i⟩ := q
  · let ls := leftSites ps b
    let rs := rightSites ps b
    let inner := innerCut ps cut b
    exact leftResourceRow κ positive (Pairing.left (ls.get i) none) out _
      (Left.resource_site κ hκ inner ls rs (bothUnique ps cut b) i v out) μ d off
  · exact (receiverReadout ps cut ⟨b,i⟩ rightOut).resource_row_of_positive κ hκ positive μ d off

abbrev BlockData := (q : BlockSite ps) → Left.Data (atSite ps q).axes.length

abbrev OccurrenceData := (o : Site ps) → Left.Data (term ps o).length

def transportData {s t : OldSite A} (eq : s = t) (x : Left.Data t.axes.length) :
    Left.Data s.axes.length :=
  cast (congrArg (fun h : OldSite A => Left.Data h.axes.length) eq.symm) x

def occurrenceData (f : BlockData ps) : OccurrenceData ps :=
  Equiv.piCongrLeft (fun o : Site ps => Left.Data (term ps o).length) (blockOccurrence ps)
    (fun q => transportData (occurrence_old ps q) (f q))

omit [DecidableEq A] in
theorem occurrence_data_at (f : BlockData ps) (q : BlockSite ps) :
    occurrenceData ps f (occurrenceOf ps q) = transportData (occurrence_old ps q) (f q) :=
  Equiv.piCongrLeft_apply_apply (fun o : Site ps => Left.Data (term ps o).length)
    (blockOccurrence ps) (fun p => transportData (occurrence_old ps p) (f p)) q

omit [DecidableEq A] in
private theorem transported_row {s t : OldSite A} (eq : s = t) (κ : Amplitudes)
    (μ z d m : Left.Data t.axes.length) (M : Left.Matrix t.axes.length)
    (row : ResourceRow κ μ z d m M) :
    ResourceRow κ (transportData eq μ) (transportData eq z) (transportData eq d) (transportData eq m)
      (BlockResidual.transportedColumn eq M) := by
  subst t
  exact row

set_option maxHeartbeats 700000 in
/-- The normalized physical left and right columns give one scalar
independent of all entrance controls in the round. The output factors
are the chronological Fourier rows, indexed by the original occurrences. -/
theorem round_product_coefficient (κ : Amplitudes) (hκ : ∀ k, Factory.ShiftEigen (κ k))
    (positive : ∀ q : BlockSite ps, 0 < (atSite ps q).axes.length)
    (v out rightOut : Wire → Bool) (μ d : BlockData ps)
    (off : ∀ (q : BlockSite ps) i, blockReadoutFlip ps cut out rightOut q i = xor (μ q i) (d q i)) :
    let μ₀ := occurrenceData ps μ
    let d₀ := occurrenceData ps d
    let z := occurrenceData ps (blockReadoutZ ps cut out rightOut)
    let m := occurrenceData ps (blockReadoutFrame ps cut out rightOut)
    ∃ weight : ℂ, ∀ c : OccurrenceData ps,
      (∑ t : SignTuples ps,
        (∏ o : Site ps, let a := (t o).1
          walsh (c o) (xorShift (μ₀ o) a) * walsh (xorShift (μ₀ o) a) (z o) *
            resourceEntry κ _ a (t o).2) *
        ((∏ b : PairIndex ps, ∏ i : Fin (leftSites ps b).length,
            let q : BlockSite ps := ⟨b,.inl i⟩
            let u := localTuple ps t q
            Left.measuredColumn (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
              (bothUnique ps cut b) i v out u.1 u.2) *
          ((∏ r : NumberedReceiver ps,
            coefficient (receiverTuple ps t r).1 (receiverReadout ps cut r rightOut).exit) *
            numberedMaskBranch ps cut rightOut (tupleMaskInput ps t)))) =
      weight * ∏ o : Site ps, OrderedData.coefficient (m o) (d₀ o) (c o) coordAll := by
  intro μ₀ d₀ z m
  let M := occurrenceMatrix ps cut v out rightOut
  have site (o : Site ps) : ResourceRow κ (μ₀ o) (z o) (d₀ o) (m o) (M o) := by
    obtain ⟨q,rfl⟩ := occurrence_surjective ps o
    have row := block_resource_row ps cut v out rightOut q κ hκ (positive q) (μ q) (d q) (off q)
    dsimp only [μ₀,d₀,z,m,M]
    simp only [occurrence_data_at, occurrence_matrix_at]
    exact transported_row (occurrence_old ps q) κ (μ q) (blockReadoutZ ps cut out rightOut q)
      (d q) (blockReadoutFrame ps cut out rightOut q) (blockMatrix ps cut v out rightOut q) row
  choose w row using site
  refine ⟨∏ o : Site ps, w o * readNormalization (d₀ o) (m o), fun c => ?_⟩
  simp_rw [round_tuple_columns, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (o : Site ps) (t : SignTuple (term ps o).length) =>
    walsh (c o) (xorShift (μ₀ o) t.1) * walsh (xorShift (μ₀ o) t.1) (z o) *
      resourceEntry κ _ t.1 t.2 * M o t.1 t.2)]
  apply Finset.prod_congr rfl
  intro o _
  rw [position_sum]
  exact from_eigenvalue _ _ _ _ _ _ (row o)

end
end DepthReduction.Efficient.ProbeSix.Placement
