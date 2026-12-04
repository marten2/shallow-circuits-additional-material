module

public import DepthReduction.Efficient.ProbeSixConcreteOffsets
public import DepthReduction.Efficient.ProbeSixCubicReadout
public import DepthReduction.Efficient.ProbeSixRecordedGraph
public import DepthReduction.Efficient.ProbeSixFourierPartition

/-! # Receiving-copy support and occurrence products on the physical record -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.BlockAgreement

open Bank Circuit Paper.Composition Pairing Pairing.RoundLayout OccurrenceGraph SiteCompiler
open Pairing.Preparation Pairing.Preparation.SlotSupport PreparationGraph
open Preparation.SiteReadout
open ConcreteOffsets CubicPreparation CubicReadout PhysicalPartition ProbeProgram.Links
open PhysicalGraphProduct (contractBlock raw_observe writeSupported)
open Placement (blockMatrix occurrenceMatrix occurrenceMatrix_block)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState) (r : (ResourceRegister s (physicalExtra s)).Wire → Bool)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The physical resource transcript, with arbitrary old data bits omitted. -/
def output : PhysicalGraphProduct.Word s := Sum.elim (fun _ => false) r

/-- The actual raw and copied port observations agree within this numbered pair. -/
def slotAgreement (b : PairIndex P) : Prop :=
  agrees (fun p : SixRoundPort P D b => p.1) (observe s (output s r) b)

theorem slot_agreement_iff (b : PairIndex P) :
    slotAgreement s r b ↔ ∀ p : SixRoundPort P D b,
      recordBits s r (sixPortName (innerCut P D b) (leftSites P b) (rightSites P b) p) =
        recordBits s r (sixName (innerCut P D b) (leftSites P b) (rightSites P b) p.1) := by
  constructor <;> intro h p
  · exact (raw_observe s (output s r) b (.inr p)).trans
      ((h p).trans (raw_observe s (output s r) b (.inl p.1)).symm)
  · exact (raw_observe s (output s r) b (.inr p)).symm.trans
      ((h p).trans (raw_observe s (output s r) b (.inl p.1)))

/-- The symbolic copy condition is precisely the collection of physical slot
tests in the direct block contractions. -/
theorem copy_agreement_iff :
    CopyAgreement s r ↔ ∀ b : PairIndex P, slotAgreement s r b := by
  constructor
  · intro h b
    exact (slot_agreement_iff s r b).mpr (h b)
  · intro h b
    exact (slot_agreement_iff s r b).mp (h b)

theorem write_supported (good : SupportedRecord s r) : writeSupported s (output s r) := good

/-- The occupied readout sum over unslotted words after moving the shear
into the graph phase at a given physical pair. -/
def recordedBlock (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) : ℂ :=
  let c := innerCut P D b
  let ls := leftSites P b
  let rs := rightSites P b
  let prev := (WriteKernel.previous P D b).outgoing
  let record := PhysicalMatrix.raw s (output s r)
  let full := selected (sixSwitches c ls rs) (Adaptive.record record record)
  ∑ x : SixRoundRaw P D b → Bool,
    let z := sixPhysicalWord c ls rs x
    Slots.phase (bit (Efficient.defaultEdges c ls rs ++ full) z) *
      Slots.phase (sixLeftBit (D (2*b.val)) ls prev record z) *
      ψ x * coefficient x (record ∘ sixName c ls rs)

private theorem right_bell_product {A : Type} [DecidableEq A] (c : A → Bool)
    (ls rs : List (OldSite A)) (x : Wire → Bool) :
    Slots.phase (bit (rs.flatMap fun z => bellEdges z.axes.length (right c ls z).bell) x) =
      ∏ i : Fin rs.length, Slots.phase (bit (bellEdges (rs.get i).axes.length
        (right c ls (rs.get i)).bell) x) := by
  induction rs with
  | nil => simp [bit, Slots.phase, Junction.parity]
  | cons h rs ih =>
    rw [List.flatMap_cons, bit_append]
    have distribute (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
      cases a <;> cases b <;> norm_num [Slots.phase]
    rw [distribute, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (rs.length+1) =>
      Slots.phase (bit (bellEdges ((h::rs).get i).axes.length
        (right c ls ((h::rs).get i)).bell) x))).symm

/-- The physical Bell phase of a receiving site uses the matching of
each original nonempty mask with its own parity orientation. -/
theorem right_bell_phase_masks {A : Type} (w : OldSite A)
    (bell : List (Fin w.axes.length) → ℕ → Wire) (z : Wire → Bool) :
    Slots.phase (bit (bellEdges w.axes.length bell) z) =
      ∏ m : Masks w, Slots.phase
        (bit (matching (2^w.axes.length) (m.val.length%2 == 1) false) (z ∘ bell m.val)) := by
  let edges (m : List (Fin w.axes.length)) := matching (2^w.axes.length) (m.length%2 == 1) false
  let f (m : List (Fin w.axes.length)) := Slots.phase (bit (edges m) (z ∘ bell m))
  have split (masks : List (List (Fin w.axes.length))) :
      Slots.phase (bit (masks.flatMap fun m => (edges m).map fun e => (bell m e.1,bell m e.2)) z) =
        (masks.map f).prod := by
    induction masks with
    | nil => rfl
    | cons m ms ih =>
      rw [List.flatMap_cons, bit_append, List.map_cons, List.prod_cons, ← ih]
      have here : bit ((edges m).map fun e => (bell m e.1,bell m e.2)) z = bit (edges m) (z ∘ bell m) := by
        simp only [bit, List.map_map, Function.comp_def]
      rw [here]
      unfold f
      cases bit (edges m) (z ∘ bell m) <;>
        cases bit (ms.flatMap fun m => (edges m).map fun e => (bell m e.1,bell m e.2)) z <;>
        norm_num [Slots.phase]
  change Slots.phase (bit ((subsets w.axes.length).flatMap fun m =>
    (edges m).map fun e => (bell m e.1,bell m e.2)) z) = ∏ m : Masks w, f m.val
  have nodup : (subsets w.axes.length).Nodup := ((List.nodup_finRange _).sublists).filter _
  rw [split, ← List.prod_toFinset f nodup, Finset.prod_subtype]
  intro x
  simp

/-- The pre-shear sum has one normalized exit contribution per right site,
one Bell factor per mask, and one graph and Fourier factor per detector.
The complementary Fourier word includes all left readout coordinates. -/
theorem recorded_block_fourier (good : SupportedRecord s r)
    (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) :
    let c := innerCut P D b
    let ls := leftSites P b
    let rs := rightSites P b
    let ru : (rs.map OldSite.id).Nodup := number_unique (2*b.val+1) (bankAt P (2*b.val+1))
    let record := PhysicalMatrix.raw s (output s r)
    recordedBlock s r b ψ =
      ∑ x : SixRoundRaw P D b → Bool,
        let z := sixPhysicalWord c ls rs x
        let left := Slots.phase (bit (ls.flatMap fun w => Adaptive.bells w
          (fun m => (Pairing.left w none).subsetFlip m record)) z)
        let sites := ∏ i : Fin rs.length, let w := rs.get i
          Slots.phase (bit (bellEdges w.axes.length (right c ls w).bell) z) *
            (coefficient (z ∘ (right c ls w).exit) (record ∘ (right c ls w).exit) *
              ∏ m : Masks w, coefficient
                (fun j : Fin (2^w.axes.length) => z ((right c ls w).bell m.val j))
                (fun j : Fin (2^w.axes.length) => record ((right c ls w).bell m.val j)))
        let jobs := ∏ j : Jobs c ls rs,
          Slots.phase (eval (signs (List.finRange (jobSelectors c ls rs j).length))
            (Sum.elim (Adaptive.record record record ∘ (jobSelectors c ls rs j).get)
              (jobWord c ls rs j z))) *
          coefficient (jobWord c ls rs j z) (jobWord c ls rs j record)
        let rest := ∏ p : OtherFourierPorts c ls rs ru, Slots.scale *
          Slots.phase (z (sixName c ls rs p.val) && record (sixName c ls rs p.val))
        (left * rest) * (sites * jobs) * ψ x := by
  intro c ls rs ru record
  let prev := (WriteKernel.previous P D b).outgoing
  have unique : ((ls ++ rs).map OldSite.id).Nodup :=
    TerminalWrites.numbered_ids (bankAt P (2*b.val)) (bankAt P (2*b.val+1)) (2*b.val)
  have writes := WriteKernel.writes_checked P D record b good
  unfold recordedBlock
  apply Finset.sum_congr rfl
  intro x _
  let z := sixPhysicalWord c ls rs x
  have named : z ∘ sixName c ls rs = x := six_physical_named c ls rs x
  have graph := six_recorded_graph c ls rs (D (2*b.val)) prev unique record record z writes
  dsimp only at graph
  have fourier := raw_fourier_factors c ls rs ru z record
  rw [named] at fourier
  have siteFactors (i : Fin rs.length) := right_site_fourier_factors c ls rs i z record
  dsimp only at siteFactors
  simp_rw [siteFactors] at fourier
  change Slots.phase (bit (Efficient.defaultEdges c ls rs ++ selected (sixSwitches c ls rs)
      (Adaptive.record record record)) z) * Slots.phase (sixLeftBit (D (2*b.val)) ls prev record z) *
      ψ x * coefficient x (record ∘ sixName c ls rs) = _
  rw [graph, right_bell_product, fourier]
  dsimp only
  simp only [Finset.prod_mul_distrib]
  ring

private theorem slot_coefficient_nonzero {A : Type} [Fintype A] (x y : A → Bool) :
    coefficient x y ≠ 0 := by
  have scale_ne : Slots.scale ≠ 0 := by
    intro h
    have eq := Slots.scale_sq
    norm_num [h] at eq
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  apply mul_ne_zero scale_ne
  cases x q && y q <;> norm_num [Slots.phase]

private theorem left_normalized_rows {A : Type} [DecidableEq A] (c : A → Bool)
    (ls rs : List (OldSite A)) (unique : ((ls ++ rs).map OldSite.id).Nodup)
    (record : Wire → Bool) (x : SixRaw c ls rs → Bool) :
    Slots.phase (bit (ls.flatMap fun w => Adaptive.bells w
      (fun m => (Pairing.left w none).subsetFlip m record)) (sixPhysicalWord c ls rs x)) *
      (∏ i : Fin ls.length, coefficient (x ∘ sixLeftRaw c ls rs unique i)
        (fun p => record (paperName c ls rs p.val))) =
      ∏ i : Fin ls.length, row c ls rs record record (.inl i) (x ∘ sixLeftRaw c ls rs unique i) := by
  have factor := six_left_row_factor c ls rs unique record record x
  rw [six_left_coefficient c ls rs unique x record, ← mul_assoc] at factor
  exact mul_right_cancel₀ (slot_coefficient_nonzero _ _) factor

/-- The full physical partition assigns the Fourier normalizations and
Bell phases to left rows, right masks, detector jobs, and spare ports. -/
theorem recorded_block_components (good : SupportedRecord s r)
    (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) :
    let c := innerCut P D b
    let ls := leftSites P b
    let rs := rightSites P b
    let unique : ((ls ++ rs).map OldSite.id).Nodup :=
      TerminalWrites.numbered_ids (bankAt P (2*b.val)) (bankAt P (2*b.val+1)) (2*b.val)
    let record := PhysicalMatrix.raw s (output s r)
    recordedBlock s r b ψ =
      ∑ x : SixRoundRaw P D b → Bool,
        let z := sixPhysicalWord c ls rs x
        let left := ∏ i : Fin ls.length, row c ls rs record record (.inl i)
          (x ∘ sixLeftRaw c ls rs unique i)
        let sites := ∏ i : Fin rs.length, let w := rs.get i
          coefficient (z ∘ (right c ls w).exit) (record ∘ (right c ls w).exit) *
            ∏ m : Masks w,
              Slots.phase (bit (matching (2^w.axes.length) (m.val.length%2 == 1) false)
                (z ∘ (right c ls w).bell m.val)) *
              coefficient
                (fun j : Fin (2^w.axes.length) => z ((right c ls w).bell m.val j))
                (fun j : Fin (2^w.axes.length) => record ((right c ls w).bell m.val j))
        let jobs := ∏ j : Jobs c ls rs,
          Slots.phase (eval (signs (List.finRange (jobSelectors c ls rs j).length))
            (Sum.elim (Adaptive.record record record ∘ (jobSelectors c ls rs j).get)
              (jobWord c ls rs j z))) *
          coefficient (jobWord c ls rs j z) (jobWord c ls rs j record)
        let spare := ∏ p : SixFourierOther c ls rs unique, Slots.scale *
          Slots.phase (x p.val && record (sixName c ls rs p.val))
        left * (sites * jobs) * spare * ψ x := by
  intro c ls rs unique record
  let prev := (WriteKernel.previous P D b).outgoing
  have writes := WriteKernel.writes_checked P D record b good
  unfold recordedBlock
  apply Finset.sum_congr rfl
  intro x _
  let z := sixPhysicalWord c ls rs x
  let f (p : SixRaw c ls rs) := Slots.scale * Slots.phase (x p && record (sixName c ls rs p))
  have named : z ∘ sixName c ls rs = x := six_physical_named c ls rs x
  have graph := six_recorded_graph c ls rs (D (2*b.val)) prev unique record record z writes
  dsimp only at graph
  have fl (i : Fin ls.length) (p : Left.Ports c ls rs i) :
      f (sixLeftRaw c ls rs unique i p) =
        Slots.scale * Slots.phase (x (sixLeftRaw c ls rs unique i p) && record (paperName c ls rs p.val)) := by
    unfold f
    rw [six_left_raw_name]
  have fr (p : RightFourier c ls rs) :
      f (rightFourierPorts c ls rs (right_unique ls rs unique) p) =
        Slots.scale * Slots.phase (z (p.elim (rightPortName rs)
          (fun q => jobAddress c ls rs q.1 q.2)) &&
          record (p.elim (rightPortName rs) (fun q => jobAddress c ls rs q.1 q.2))) := by
    unfold f
    rw [← named]
    simp only [Function.comp_apply, right_fourier_port_name]
  have fourier := six_fourier_product c ls rs unique f
  simp only [fl, fr, Sum.elim_inl, Sum.elim_inr] at fourier
  have eq :
      coefficient x (record ∘ sixName c ls rs) =
        ((∏ i : Fin ls.length, coefficient (x ∘ sixLeftRaw c ls rs unique i)
          (fun p => record (paperName c ls rs p.val))) *
         ((∏ i : Fin rs.length, coefficient (z ∘ signWire (rs.get i) false)
           (record ∘ signWire (rs.get i) false)) *
          ∏ j : Jobs c ls rs, coefficient (jobWord c ls rs j z) (jobWord c ls rs j record))) *
          ∏ p : SixFourierOther c ls rs unique, f p.val := fourier
  have siteFactors (i : Fin rs.length) := right_site_fourier_factors c ls rs i z record
  dsimp only at siteFactors
  simp_rw [siteFactors] at eq
  change Slots.phase (bit (Efficient.defaultEdges c ls rs ++ selected (sixSwitches c ls rs)
      (Adaptive.record record record)) z) * Slots.phase (sixLeftBit (D (2*b.val)) ls prev record z) *
      ψ x * coefficient x (record ∘ sixName c ls rs) = _
  rw [graph, right_bell_product, eq]
  dsimp only
  simp_rw [right_bell_phase_masks]
  simp only [Finset.prod_mul_distrib]
  let L := Slots.phase (bit (ls.flatMap fun w => Adaptive.bells w
    (fun m => (Pairing.left w none).subsetFlip m record)) z)
  let H := ∏ i : Fin ls.length, coefficient (x ∘ sixLeftRaw c ls rs unique i)
    (fun p => record (paperName c ls rs p.val))
  let R := ∏ i : Fin ls.length, row c ls rs record record (.inl i) (x ∘ sixLeftRaw c ls rs unique i)
  have left : L * H = R := left_normalized_rows c ls rs unique record x
  dsimp only [R] at left
  rw [← left]
  dsimp only [L, H, z, f]
  simp only [Finset.prod_mul_distrib]
  ring

/-- Each block kernel is the normalized recorded sum on its physical slot support. -/
theorem contract_recorded (good : SupportedRecord s r)
    (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) :
    contractBlock s (output s r) b
      (fun z => localColumn s b ψ (Sum.elim z (fun _ => false))) =
      if slotAgreement s r b then recordedBlock s r b ψ else 0 := by
  simpa only [contractBlock, slotAgreement, recordedBlock] using
    block_contraction s (output s r) (write_supported s r good) b ψ

/-- A failure at even one receiving copy annihilates the product of all
physical block kernels. The remaining product uses only the recorded sums. -/
theorem product_contract_recorded (good : SupportedRecord s r)
    (ψ : (b : PairIndex P) → Ket (SixRoundRaw P D b)) :
    (∏ b : PairIndex P, contractBlock s (output s r) b
        (fun z => localColumn s b (ψ b) (Sum.elim z (fun _ => false)))) =
      if CopyAgreement s r then ∏ b : PairIndex P, recordedBlock s r b (ψ b) else 0 := by
  simp_rw [contract_recorded s r good]
  by_cases h : CopyAgreement s r
  · have agree := (copy_agreement_iff s r).mp h
    simp only [h, agree, ite_true]
  · rw [ite_eq_right h]
    obtain ⟨b, bad⟩ := not_forall.mp (mt (copy_agreement_iff s r).mpr h)
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right bad)

/-- Group per-site readout matrices into the numbered two-bank pieces. -/
def blockSiteProduct (v out rightOut : Wire → Bool) (t : SignTuples P) (b : PairIndex P) : ℂ :=
  ∏ i : Index (leftSites P b) (rightSites P b),
    let q : BlockSite P := ⟨b,i⟩
    let u := localTuple P t q
    blockMatrix P D v out rightOut q u.1 u.2

/-- The numbered site's matrix consists of the left Bell columns and
the right exit entries times one detector entry per receiving mask. -/
theorem block_site_product_eq (v out rightOut : Wire → Bool) (t : SignTuples P) (b : PairIndex P) :
    let c := innerCut P D b
    let ls := leftSites P b
    let rs := rightSites P b
    blockSiteProduct s v out rightOut t b =
      (∏ i : Fin ls.length,
        let u := localTuple P t ⟨b,.inl i⟩
        Left.measuredColumn c ls rs (bothUnique P D b) i v out u.1 u.2) *
      (∏ i : Fin rs.length,
        let u := localTuple P t ⟨b,.inr i⟩
        coefficient u.1 (rightOut ∘ (right c ls (rs.get i)).exit) *
          ∏ m : ProbeProgram.Links.Masks (rs.get i),
            maskBranch c ls rs i m rightOut (u.2 (Right.bitsMask rs i m))) := by
  intro c ls rs
  unfold blockSiteProduct
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · rfl
  · apply Finset.prod_congr rfl
    intro i _
    let u := localTuple P t ⟨b,.inr i⟩
    exact receiving_matrix_numbered c ls rs i rightOut u.1 u.2

theorem product_block_sites (v out rightOut : Wire → Bool) (t : SignTuples P) :
    (∏ b : PairIndex P, blockSiteProduct s v out rightOut t b) =
      ∏ o : Site P, occurrenceMatrix P D v out rightOut o (t o).1 (t o).2 := by
  unfold blockSiteProduct
  rw [← prod_occurrences P (fun o => occurrenceMatrix P D v out rightOut o (t o).1 (t o).2)]
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  exact (occurrenceMatrix_block P D v out rightOut t ⟨b,i⟩).symm

/-- Independent normalized block factors reindex to the chronological
occurrence product, with any local scalar multiplying separately. -/
theorem product_contract_occurrences (good : SupportedRecord s r)
    (t : SignTuples P) (ψ : (b : PairIndex P) → Ket (SixRoundRaw P D b))
    (scale : PairIndex P → ℂ)
    (factors : CopyAgreement s r → ∀ b : PairIndex P,
      recordedBlock s r b (ψ b) =
        scale b * blockSiteProduct s (recordBits s r) (recordBits s r) (recordBits s r) t b) :
    (∏ b : PairIndex P, contractBlock s (output s r) b
        (fun z => localColumn s b (ψ b) (Sum.elim z (fun _ => false)))) =
      if CopyAgreement s r then
        (∏ b : PairIndex P, scale b) *
          ∏ o : Site P, occurrenceMatrix P D (recordBits s r) (recordBits s r) (recordBits s r) o
            (t o).1 (t o).2
      else 0 := by
  rw [product_contract_recorded s r good]
  by_cases h : CopyAgreement s r
  · simp only [h, ite_true, factors h, Finset.prod_mul_distrib, product_block_sites]
  · simp only [h, ite_false]

end
end DepthReduction.Efficient.ProbeSix.BlockAgreement
