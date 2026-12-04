module

public import DepthReduction.Efficient.ProbeSixPhysicalPartition
public import DepthReduction.Efficient.ProbeSixMergedGraph

/-! # Factor the optimized graph kernel over the numbered bank pairs -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct

open Circuit Paper.Composition Pairing Pairing.RoundLayout
open Pairing.RoundWriteKernel (Clock Supported)
open Pairing.Preparation.External (weightedGraph)
open PhysicalMatrix (banks raw raw_named)
open PhysicalWrites (graphWeight)
open CubicPreparation PhysicalPartition

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem final_layout_rows {A : Type} [DecidableEq A] (cut : ℕ → A → Bool)
    (ps : List (Bank.Poly A)) (k : ℕ) (prev : Block A) :
    ((WriteKernel.layout cut k prev ps).getLast?).map JointWrites.JunctionBank.rows = some [] := by
  induction ps using List.twoStepInduction generalizing k prev with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b ps ih =>
    let cur := Efficient.block (cut k) (cut (k+1)) (number k a) (number (k+1) b) prev.outgoing
    let tail := WriteKernel.layout cut (k+2) cur ps
    have walked : tail.getLast?.map JointWrites.JunctionBank.rows = some [] := ih (k+2) cur
    have ne : tail ≠ [] := by
      intro e
      simp [e] at walked
    change ((⟨cur.rows,prev.outputs⟩ :: tail).getLast?).map JointWrites.JunctionBank.rows = _
    rw [List.getLast?_cons_of_ne_nil ne]
    exact walked

private def finalClock {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool) :
    Clock (WriteKernel.stages cut ps) :=
  Fin.cast (WriteKernel.clock_length ps cut).symm (Fin.last ((ps.length+1)/2))

private theorem final_rows {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool) :
    ((WriteKernel.stages cut ps).get (finalClock ps cut)).rows = [] := by
  have h := final_layout_rows cut ps 0 ⟨[],[],[]⟩
  change ((WriteKernel.stages cut ps).getLast?).map JointWrites.JunctionBank.rows = _ at h
  have index : (finalClock ps cut).val = (WriteKernel.stages cut ps).length-1 := by
    change (ps.length+1)/2 = (WriteKernel.stages cut ps).length-1
    simp [WriteKernel.clock_length]
  rw [List.getLast?_eq_getElem?, ← index, List.getElem?_eq_getElem (finalClock ps cut).isLt] at h
  exact Option.some.inj h

/-- All graph phases are indexed by actual source pairs. The last
chronological stage writes terminal frames and has no graph rows. -/
theorem phase_product {A : Type} [DecidableEq A] (ps : List (Bank.Poly A))
    (cut : ℕ → A → Bool) (record endpoints : Wire → Bool) :
    (∏ i : Clock (WriteKernel.stages cut ps), Slots.phase
      (weightedGraph ((WriteKernel.stages cut ps).get i).rows record endpoints)) =
      ∏ b : PairIndex ps, Slots.phase
        (weightedGraph ((WriteKernel.stages cut ps).get (WriteKernel.blockClock ps cut b)).rows record endpoints) := by
  let f (i : Clock (WriteKernel.stages cut ps)) :=
    Slots.phase (weightedGraph ((WriteKernel.stages cut ps).get i).rows record endpoints)
  have last : f (finalClock ps cut) = 1 := by
    unfold f
    rw [final_rows]
    rfl
  change (∏ i, f i) = _
  rw [← (finCongr (WriteKernel.clock_length ps cut).symm).prod_comp f, Fin.prod_univ_castSucc]
  change _ * f (finalClock ps cut) = _
  rw [last,mul_one]
  rfl

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

abbrev Word := PhysicalWire s → Bool

def writeSupported (out : Word s) : Prop :=
  ∀ i : Clock (banks s), Supported ((banks s).get i) (raw s out) (raw s out)

theorem graphWeight_zero (base out : Word s) (bad : ¬ writeSupported s out) :
    graphWeight s base out = 0 := by
  classical
  unfold writeSupported at bad
  rw [graphWeight, ite_eq_right bad, zero_mul]

theorem supported_of_graphWeight_ne_zero {base out : Word s} (nz : graphWeight s base out ≠ 0) :
    writeSupported s out := by
  by_contra bad
  exact nz (graphWeight_zero s base out bad)

def rows (b : PairIndex P) :=
  (Efficient.block (D (2*b.val)) (innerCut P D b) (leftSites P b) (rightSites P b)
    (WriteKernel.previous P D b).outgoing).rows


def terminalRecords (b : PairIndex P) :=
  (Efficient.block (D (2*b.val)) (innerCut P D b) (leftSites P b) (rightSites P b) []).outputs

/-- Each original pair owns its own write labels and terminal values.
The latter are emitted one clock after its private labels. -/
def blockSupported (out : Word s) (b : PairIndex P) : Prop :=
  (∀ r ∈ rows s b, ∀ w ∈ r.targets, raw s out w = Bank.eval r.label (raw s out)) ∧
  (∀ z ∈ terminalRecords s b, raw s out z.2 = Bank.eval z.1.expand (raw s out))

private theorem first_outputs (i : Clock (banks s)) (first : i.val = 0) :
    ((banks s).get i).outputs = [] := by
  have h : ((banks s)[0]?).map JointWrites.JunctionBank.outputs = some [] := by
    change ((WriteKernel.layout D 0 ⟨[],[],[]⟩ P)[0]?).map JointWrites.JunctionBank.outputs = _
    cases P with
    | nil => rfl
    | cons p ps => cases ps <;> rfl
  rw [← first, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem supported_iff_blocks (out : Word s) :
    writeSupported s out ↔ ∀ b : PairIndex P, blockSupported s out b := by
  have stage (b : PairIndex P) : ((banks s).get (WriteKernel.blockClock P D b)).rows = rows s b :=
    congrArg JointWrites.JunctionBank.rows (WriteKernel.stage_at P D b)
  have next (b : PairIndex P) : ((banks s).get (WriteKernel.nextClock P D b)).outputs = terminalRecords s b :=
    WriteKernel.following_outputs P D b
  constructor
  · intro good b
    have labels := (good (WriteKernel.blockClock P D b)).1
    have finals := (good (WriteKernel.nextClock P D b)).2
    rw [stage b] at labels
    rw [next b] at finals
    exact ⟨labels,finals⟩
  · intro good i
    constructor
    · by_cases inside : i.val < ((P).length+1)/2
      · let b : PairIndex P := ⟨i.val,inside⟩
        have eq : i = WriteKernel.blockClock P D b := Fin.ext rfl
        rw [eq, stage b]
        exact (good b).1
      · have bound := i.isLt.trans_eq (WriteKernel.clock_length P D)
        have eq : i = finalClock P D := Fin.ext (by exact Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt inside))
        rw [eq, final_rows]
        simp
    · by_cases first : i.val = 0
      · rw [first_outputs s i first]
        simp
      · have bound := i.isLt.trans_eq (WriteKernel.clock_length P D)
        let b : PairIndex P := ⟨i.val-1,by omega⟩
        have eq : i = WriteKernel.nextClock P D b := Fin.ext (by change i.val = i.val-1+1; omega)
        rw [eq,next b]
        exact (good b).2

/-- Evaluate the current pair's graph on the fixed physical record and
on the pair's own pre-readout slot word. -/
def blockPhase (out : Word s) (b : PairIndex P) (z : BlockBits s b → Bool) : ℂ :=
  Slots.phase (weightedGraph (rows s b) (raw s out)
    (sixSlotWord (innerCut P D b) (leftSites P b) (rightSites P b) z))

def blockWeight (out : Word s) (b : PairIndex P) (z : BlockBits s b → Bool) : ℂ :=
  blockPhase s out b z * Preparation.SlotSupport.coefficient z (observe s out b)

theorem raw_observe (x : Word s) (b : PairIndex P) (q : BlockBits s b) :
    raw s x (sixRoundName P D b q) = observe s x b q :=
  raw_named s x ⟨sixRoundName P D b q,Finset.mem_union_left _ (six_round_name_mem P D b q)⟩

theorem block_phase_eq (base out : Word s) (b : PairIndex P) :
    Slots.phase (weightedGraph ((banks s).get (WriteKernel.blockClock P D b)).rows (raw s out) (raw s base)) =
      blockPhase s out b (observe s base b) := by
  let c := innerCut P D b
  let ls := leftSites P b
  let rs := rightSites P b
  let prev := (WriteKernel.previous P D b).outgoing
  have lu : (ls.map OldSite.id).Nodup := number_unique (2*b.val) (bankAt P (2*b.val))
  have ru : (rs.map OldSite.id).Nodup := number_unique (2*b.val+1) (bankAt P (2*b.val+1))
  have same : raw s base ∘ sixSlotName c ls rs =
      sixSlotWord c ls rs (observe s base b) ∘ sixSlotName c ls rs := by
    rw [six_slot_word_named c ls rs lu ru]
    exact funext (raw_observe s base b)
  have actual : ((banks s).get (WriteKernel.blockClock P D b)).rows = rows s b :=
    congrArg JointWrites.JunctionBank.rows (WriteKernel.stage_at P D b)
  rw [actual]
  exact congrArg Slots.phase (six_weighted_congr c ls rs (D (2*b.val)) prev lu (raw s out)
    (raw s base) (sixSlotWord c ls rs (observe s base b)) same)

theorem block_phases (base out : Word s) :
    (∏ i : Clock (banks s), Slots.phase (weightedGraph ((banks s).get i).rows (raw s out) (raw s base))) =
      ∏ b : PairIndex P, blockPhase s out b (observe s base b) := by
  rw [phase_product P D]
  exact Finset.prod_congr rfl (fun b _ => block_phase_eq s base out b)

/-- On a supported physical record, each old bank pair contributes one
local graph phase and one normalized readout coefficient. -/
theorem graphWeight_blocks (base out : Word s) (good : writeSupported s out) :
    graphWeight s base out =
      (∏ b : PairIndex P, blockWeight s out b (observe s base b)) * exteriorWeight s base out := by
  classical
  unfold writeSupported at good
  rw [graphWeight, ite_eq_left good, block_phases, remainder_blocks, ← mul_assoc]
  simp only [blockWeight, Finset.prod_mul_distrib]

theorem graphWeight_put_blocks (base out : Word s) (xs : BlockWords s) (good : writeSupported s out) :
    graphWeight s (putBlocks s base xs) out =
      (∏ b : PairIndex P, blockWeight s out b (xs b)) * exteriorWeight s base out := by
  classical
  unfold writeSupported at good
  rw [graphWeight, ite_eq_left good, block_phases, remainder_put_blocks, ← mul_assoc]
  simp only [observe_put_blocks, blockWeight, Finset.prod_mul_distrib]


/-- Every actual physical wire outside the numbered block addresses. The
write targets are retained here, and a clean input fixes their values. -/
abbrev Outside := {q : PhysicalWire s // q ∉ Set.range (blockPlace s)}

def blockLayout : AllBlockBits s ⊕ Outside s ≃ PhysicalWire s :=
  (Equiv.sumCongr (Equiv.ofInjective _ (blockPlace s).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (blockPlace s)))

def outsideWord (v : Outside s → Bool) : Word s :=
  Sum.elim (fun _ => false) v ∘ (blockLayout s).symm

theorem outside_word_at (v : Outside s → Bool) (q : Outside s) :
    outsideWord s v q.val = v q := by
  change Sum.elim (fun _ => false) v ((blockLayout s).symm ((blockLayout s) (.inr q))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem put_blocks_outside (base : Word s) (xs : BlockWords s) (q : Outside s) :
    putBlocks s base xs q.val = base q.val :=
  Function.extend_apply' _ _ _ q.property

/-- Partition an input word into the numbered blocks and all other
physical coordinates without identifying any independent qubits. -/
def inputPartition : ((Outside s → Bool) × BlockWords s) ≃ Word s where
  toFun u := putBlocks s (outsideWord s u.1) u.2
  invFun x := (x ∘ Subtype.val, observe s x)
  left_inv := by
    intro u
    apply Prod.ext
    · funext q
      exact (put_blocks_outside s _ _ q).trans (outside_word_at s _ q)
    · funext b
      exact observe_put_blocks s _ _ b
  right_inv := by
    intro x
    funext q
    by_cases inside : q ∈ Set.range (blockPlace s)
    · obtain ⟨p,rfl⟩ := inside
      exact congrFun (observe_put_blocks s _ _ p.1) p.2
    · exact (put_blocks_outside s _ _ ⟨q,inside⟩).trans (outside_word_at s _ ⟨q,inside⟩)

open scoped Classical in
/-- Separate the full input sum into a sum over exterior bits and a
product of normalized pair kernels. An unsupported final write record
has zero amplitude for every input ket. -/
theorem kernel_blocks (φ : Ket (PhysicalWire s)) (out : Word s) :
    (∑ x, φ x * graphWeight s x out) =
      if writeSupported s out then
        ∑ v : Outside s → Bool, exteriorWeight s (outsideWord s v) out *
          ∑ xs : BlockWords s, φ (putBlocks s (outsideWord s v) xs) *
            ∏ b : PairIndex P, blockWeight s out b (xs b)
      else 0 := by
  classical
  by_cases good : writeSupported s out
  · rw [ite_eq_left good, ← (inputPartition s).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xs _
    change φ (putBlocks s (outsideWord s v) xs) * graphWeight s (putBlocks s (outsideWord s v) xs) out = _
    rw [graphWeight_put_blocks s _ out xs good]
    ac_rfl
  · simp [good, graphWeight_zero s _ _ good]


/-- Contract an occupied local column with the graph and Fourier rows of
its numbered pair. -/
def contractBlock (out : Word s) (b : PairIndex P) (ψ : Ket (BlockBits s b)) : ℂ :=
  ∑ z : BlockBits s b → Bool, ψ z * blockWeight s out b z

theorem local_product_sum (out : Word s) (ψ : (b : PairIndex P) → Ket (BlockBits s b)) :
    (∑ xs : BlockWords s, (∏ b : PairIndex P, ψ b (xs b)) *
        ∏ b : PairIndex P, blockWeight s out b (xs b)) =
      ∏ b : PairIndex P, contractBlock s out b (ψ b) := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun b (z : BlockBits s b → Bool) =>
    ψ b z * blockWeight s out b z)).symm

open scoped Classical in
/-- For an input separable on each exterior slice, contract the numbered
pairs independently on that slice before summing the exterior. -/
theorem kernel_separable_slices (φ : Ket (PhysicalWire s)) (out : Word s)
    (external : (Outside s → Bool) → ℂ)
    (prepared : (Outside s → Bool) → (b : PairIndex P) → Ket (BlockBits s b))
    (factor : ∀ x, φ x = external (x ∘ Subtype.val) *
      ∏ b : PairIndex P, prepared (x ∘ Subtype.val) b (observe s x b)) :
    (∑ x, φ x * graphWeight s x out) =
      if writeSupported s out then
        ∑ v : Outside s → Bool, (exteriorWeight s (outsideWord s v) out * external v) *
          ∏ b : PairIndex P, contractBlock s out b (prepared v b)
      else 0 := by
  classical
  rw [kernel_blocks]
  by_cases good : writeSupported s out
  · simp only [ite_eq_left good]
    apply Finset.sum_congr rfl
    intro v _
    have outside (xs : BlockWords s) : putBlocks s (outsideWord s v) xs ∘ Subtype.val = v :=
      funext (fun q => (put_blocks_outside s _ _ q).trans (outside_word_at s v q))
    simp_rw [factor, outside, observe_put_blocks, mul_assoc, ← Finset.mul_sum, local_product_sum]
  · rw [ite_eq_right good, ite_eq_right good]

open scoped Classical in
/-- When the prepared blocks are independent of the exterior, their
local contractions multiply the entire exterior sum. -/
theorem kernel_separable (φ : Ket (PhysicalWire s)) (out : Word s)
    (external : (Outside s → Bool) → ℂ) (prepared : (b : PairIndex P) → Ket (BlockBits s b))
    (factor : ∀ x, φ x = external (x ∘ Subtype.val) *
      ∏ b : PairIndex P, prepared b (observe s x b)) :
    (∑ x, φ x * graphWeight s x out) =
      if writeSupported s out then
        (∑ v : Outside s → Bool, exteriorWeight s (outsideWord s v) out * external v) *
          ∏ b : PairIndex P, contractBlock s out b (prepared b)
      else 0 := by
  classical
  rw [kernel_separable_slices s φ out external (fun _ => prepared) factor]
  simp only [Finset.sum_mul]

end
end DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct
