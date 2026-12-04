module

public import DepthReduction.Efficient.ProbeSixPhysicalCoefficients
public import DepthReduction.Efficient.ProbeSixPhysicalWrites
public import DepthReduction.Efficient.ProbeSixTranscriptRows
public import DepthReduction.AdaptiveBlock

/-! # Numbered names, emitted names, and private work in a physical round -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.PhysicalPartition

open Circuit Circuit.CutKernel Circuit.TerminalChain Paper.Composition Pairing.RoundLayout CubicPreparation
open PhysicalMatrix (cuts terminalTargets diagonal)

noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

abbrev Numbered := Placement.Physical P D

/-- Public addresses introduced by the new banks beyond the numbered factory. -/
abbrev Emitted := {w : Placement.RoundNamed P D // w.val ∉ Placement.names P D}

abbrev Scratch := SixRoundExtra P D ⊕ FactoryExtra P ConjugateExtra

abbrev Readout := Numbered s ⊕ Emitted s

/-- Keep each original wire at its actual physical address. -/
def numbered : Numbered s ↪ (ResourceRegister s (physicalExtra s)).Wire :=
  (Placement.fromPhysical P D).trans Function.Embedding.inl

def emitted : Emitted s ↪ (ResourceRegister s (physicalExtra s)).Wire :=
  ⟨fun w => .inl (.inl (.inl w.val)), fun _ _ h =>
    Subtype.ext (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))⟩

def scratch : Scratch s ↪ (ResourceRegister s (physicalExtra s)).Wire := Function.Embedding.inr

noncomputable instance scratchFinite : Fintype (Scratch s) :=
  Fintype.ofInjective (scratch s) (scratch s).injective

private theorem numbered_emitted_ne (p : Numbered s) (n : Emitted s) :
    numbered s p ≠ emitted s n := by
  rintro h
  rcases p with (p|p)|p
  · exact n.property (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))) ▸ p.property)
  · cases h
  · cases h

def readoutMap : Readout s ↪ (ResourceRegister s (physicalExtra s)).Wire where
  toFun := Sum.elim (numbered s) (emitted s)
  inj' := by
    rintro (p|n) (q|m) h
    · exact congrArg Sum.inl ((numbered s).injective h)
    · exact False.elim (numbered_emitted_ne s p m h)
    · exact False.elim (numbered_emitted_ne s q n h.symm)
    · exact congrArg Sum.inr ((emitted s).injective h)

noncomputable instance readoutFinite : Fintype (Readout s) :=
  Fintype.ofInjective (readoutMap s) (readoutMap s).injective

/-- Exhaustively split the resource by number, newly emitted name, and work. -/
def layout : Readout s ⊕ Scratch s ≃ (ResourceRegister s (physicalExtra s)).Wire :=
  Equiv.ofBijective (Sum.elim (readoutMap s) (scratch s)) (by
    constructor
    · rintro (p|w) (q|v) h
      · exact congrArg Sum.inl ((readoutMap s).injective h)
      · rcases p with p|n
        · cases p <;> cases h
        · cases h
      · rcases q with q|n
        · cases q <;> cases h
        · cases h
      · exact congrArg Sum.inr ((scratch s).injective h)
    · rintro ((((n|p)|d)|w) : (ResourceRegister s (physicalExtra s)).Wire)
      · by_cases old : n.val ∈ Placement.names P D
        · exact ⟨.inl (.inl (.inl (.inl ⟨n.val, old⟩))), rfl⟩
        · exact ⟨.inl (.inr ⟨n, old⟩), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr p))), rfl⟩
      · exact ⟨.inl (.inl (.inr d)), rfl⟩
      · exact ⟨.inr w, rfl⟩)

@[simp] theorem layout_numbered (p : Numbered s) : layout s (.inl (.inl p)) = numbered s p := rfl

@[simp] theorem layout_emitted (n : Emitted s) : layout s (.inl (.inr n)) = emitted s n := rfl

@[simp] theorem layout_scratch (w : Scratch s) : layout s (.inr w) = scratch s w := rfl

theorem old_resource_numbered : oldResourceOnPhysical s = (Placement.oldWire P D).trans (numbered s) := by
  ext w
  rfl

abbrev ReadoutWord := Readout s → Bool

abbrev ScratchWord := Scratch s → Bool

noncomputable instance readoutWordFinite : Fintype (ReadoutWord s) := by
  letI : Fintype (Readout s) := readoutFinite s
  letI : DecidableEq (Readout s) := Classical.decEq _
  exact inferInstanceAs (Fintype (Readout s → Bool))

noncomputable instance scratchWordFinite : Fintype (ScratchWord s) := by
  letI : Fintype (Scratch s) := scratchFinite s
  letI : DecidableEq (Scratch s) := Classical.decEq _
  exact inferInstanceAs (Fintype (Scratch s → Bool))

def readoutWord (a : ResourceWord s) : ReadoutWord s := a ∘ layout s ∘ Sum.inl

def scratchWord (a : ResourceWord s) : ScratchWord s := a ∘ scratch s

theorem scratch_word_factory (a : ResourceWord s) :
    scratchWord s a = Sum.elim
      (fun w : SixRoundExtra P D => a (physicalFactoryLayout s (.inl (.inr w))))
      (fun w : FactoryExtra P ConjugateExtra => a (physicalFactoryLayout s (.inr w))) := by
  funext q
  cases q <;> rfl

def join (a : ReadoutWord s) (w : ScratchWord s) : ResourceWord s := Sum.elim a w ∘ (layout s).symm

@[simp] theorem join_readout (a : ReadoutWord s) (w : ScratchWord s) (p : Readout s) :
    join s a w (layout s (.inl p)) = a p := by
  simp [join]

@[simp] theorem join_scratch (a : ReadoutWord s) (w : ScratchWord s) (q : Scratch s) :
    join s a w (scratch s q) = w q := by
  change Sum.elim a w ((layout s).symm (layout s (.inr q))) = w q
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem join_words (a : ResourceWord s) : join s (readoutWord s a) (scratchWord s a) = a := by
  funext q
  obtain ⟨p,rfl⟩ := (layout s).surjective q
  cases p with
  | inl p => exact join_readout s _ _ p
  | inr w => exact join_scratch s (readoutWord s a) (scratchWord s a) w

def splitWords : ResourceWord s ≃ ReadoutWord s × ScratchWord s where
  toFun a := (readoutWord s a, scratchWord s a)
  invFun a := join s a.1 a.2
  left_inv := join_words s
  right_inv := by
    rintro ⟨a,w⟩
    exact Prod.ext (funext (join_readout s a w)) (funext (join_scratch s a w))

theorem join_round (a : ReadoutWord s) (u v : ScratchWord s) (q : Placement.RoundResource P D) :
    join s a u (.inl q) = join s a v (.inl q) := by
  have during : ∃ w : Readout s, layout s (.inl w) = Sum.inl q := by
    rcases q with (n|p)|d
    · by_cases known : n.val ∈ Placement.names P D
      · exact ⟨.inl (.inl (.inl ⟨n.val, known⟩)), rfl⟩
      · exact ⟨.inr ⟨n, known⟩, rfl⟩
    · exact ⟨.inl (.inl (.inr p)), rfl⟩
    · exact ⟨.inl (.inr d), rfl⟩
  obtain ⟨w, hw⟩ := during
  rw [← hw, join_readout, join_readout]

private theorem scratch_off_readout (q : Scratch s) :
    (Sum.inr (scratch s q) : PhysicalWire s) ∉ cuts s ∪ terminalTargets s := by
  classical
  apply Finset.notMem_union.mpr
  constructor
  · intro hit
    obtain ⟨j, _, _, hn⟩ := (Finset.mem_filter.mp hit).2
    cases hn
  · intro hit
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hit
    change Sum.inr (Sum.inl (Placement.fromPhysical P D (Placement.oldWire P D z))) =
      Sum.inr (Sum.inr q) at hz
    cases hz

private theorem product_delta {W : Type} [Fintype W] (u v : W → Bool) :
    (∏ w : W, if v w = u w then (1 : ℂ) else 0) = if v = u then 1 else 0 := by
  classical
  by_cases eq : v = u
  · subst v
    simp
  · rw [ite_eq_right eq]
    obtain ⟨w, hw⟩ : ∃ w, v w ≠ u w := by
      by_contra! h
      exact eq (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw)

private theorem product_resource_split (f : PhysicalWire s → ℂ) :
    (∏ w, f w) = (∏ p : s.old.Wire, f (.inl p)) *
      ((∏ p : Readout s, f (.inr (layout s (.inl p)))) * ∏ w : Scratch s, f (.inr (scratch s w))) := by
  rw [Fintype.prod_sum_type]
  congr 1
  rw [← (layout s).prod_comp (fun p => f (.inr p)), Fintype.prod_sum_type]
  rfl

/-- The scheduled middle and terminal readout are the identity on private
scratch. The coherent record therefore fixes that entire assignment. -/
theorem readout_kernel_join (a r : ReadoutWord s) (u v : ScratchWord s) :
    readoutKernel s (join s a u) (join s r v) =
      readoutKernel s (join s a (fun _ => false)) (join s r (fun _ => false)) *
        if v = u then 1 else 0 := by
  classical
  let x (a : ReadoutWord s) (u : ScratchWord s) : PhysicalWire s → Bool := Sum.elim (fun _ => false) (join s a u)
  let h := cuts s ∪ terminalTargets s
  let f (u v : ScratchWord s) (q : PhysicalWire s) : ℂ :=
    if q ∈ h then Slots.scale * Slots.phase (x a u q && x r v q)
    else if x r v q = x a u q then 1 else 0
  let z : ScratchWord s := fun _ => false
  have raw_same (a : ReadoutWord s) (u : ScratchWord s) :
      PhysicalMatrix.raw s (x a u) = PhysicalMatrix.raw s (x a z) := by
    funext n
    unfold PhysicalMatrix.raw
    split
    · exact join_round s a u z (.inl (.inl ⟨n, ‹_›⟩))
    · rfl
  have diag : diagonal s (x a u) (x r v) = diagonal s (x a z) (x r z) := by
    unfold diagonal
    rw [raw_same a u, raw_same r v]
  have live (p : Readout s) : f u v (.inr (layout s (.inl p))) = f z z (.inr (layout s (.inl p))) := by
    let g (i j : Bool) : ℂ := if Sum.inr (layout s (.inl p)) ∈ h then Slots.scale * Slots.phase (i && j)
      else if j = i then 1 else 0
    exact (congrArg₂ g (join_readout s a u p) (join_readout s r v p)).trans
      (congrArg₂ g (join_readout s a z p) (join_readout s r z p)).symm
  have idle (u v : ScratchWord s) :
      (∏ q : Scratch s, f u v (.inr (scratch s q))) = (if v = u then 1 else 0) := by
    refine Eq.trans (Finset.prod_congr rfl ?_) (product_delta u v)
    intro q _
    simp only [f, h, x, Sum.elim_inr]
    rw [ite_eq_right (scratch_off_readout s q)]
    exact congrArg₂ (fun i j : Bool => if j = i then (1 : ℂ) else 0) (join_scratch s a u q) (join_scratch s r v q)
  change diagonal s (x a u) (x r v) * (∏ q, f u v q) =
    diagonal s (x a z) (x r z) * (∏ q, f z z q) * _
  rw [diag, product_resource_split s, product_resource_split s, idle, idle, ite_eq_left rfl, mul_one]
  have same : (∏ p : Readout s, f u v (.inr (layout s (.inl p)))) =
      ∏ p : Readout s, f z z (.inr (layout s (.inl p))) := Finset.prod_congr rfl (fun p _ => live p)
  have old : (∏ p : s.old.Wire, f u v (.inl p)) = ∏ p : s.old.Wire, f z z (.inl p) :=
    Finset.prod_congr rfl (fun _ _ => rfl)
  rw [same, old]
  simp only [mul_assoc]

/-- The auxiliary assignment no longer needs summing. In a fixed branch
it is the projection of the output record, even for an entangled resource. -/
theorem coefficient_readout_sum (r : ResourceWord s) (c : s.ProbeControls) :
    physicalCoefficient s r c =
      ∑ t : {t : SourceWord s // s.controlsOf t = c}, ∑ a : ReadoutWord s,
        entryWeight s t.val (join s a (scratchWord s r)) *
          readoutKernel s (join s a (fun _ => false)) (join s (readoutWord s r) (fun _ => false)) := by
  classical
  unfold physicalCoefficient
  apply Finset.sum_congr rfl
  intro t _
  rw [← (splitWords s).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ u : ScratchWord s, entryWeight s t.val (join s a u) * readoutKernel s (join s a u) r) = _
  have factor (u : ScratchWord s) : readoutKernel s (join s a u) r =
      readoutKernel s (join s a (fun _ => false)) (join s (readoutWord s r) (fun _ => false)) *
      if scratchWord s r = u then 1 else 0 :=
    (congrArg (readoutKernel s (join s a u)) (join_words s r).symm).trans (readout_kernel_join s _ _ _ _)
  simp_rw [factor]
  rw [Finset.sum_eq_single (scratchWord s r)]
  · simp
  · intro u _ ne
    simp [Ne.symm ne]
  · simp

/-- When the entrant amplitude separates off scratch, the corresponding
amplitude in the coherent record is an independent scalar factor. -/
theorem coefficient_scratch_factor (r : ResourceWord s) (c : s.ProbeControls)
    (front : SourceWord s → ReadoutWord s → ℂ) (amp : Ket (Scratch s))
    (separable : ∀ t a u, entryWeight s t (join s a u) = front t a * amp u) :
    physicalCoefficient s r c = amp (scratchWord s r) *
      ∑ t : {t : SourceWord s // s.controlsOf t = c}, ∑ a : ReadoutWord s,
        front t.val a * readoutKernel s (join s a (fun _ => false))
          (join s (readoutWord s r) (fun _ => false)) := by
  rw [coefficient_readout_sum]
  simp_rw [separable, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Replacing the data-extraction word cannot alter a private work bit. -/
theorem scratch_replace_extraction (a : ResourceWord s) (t : SourceWord s) :
    scratchWord s (Sum.elim t (a ∘ Subtype.val) ∘ (extractionResourceLayout s).symm) = scratchWord s a := by
  funext q
  have free : scratch s q ∉ Set.range (oldResourceOnPhysical s) := by
    rintro ⟨p, hp⟩
    change Sum.inl (Placement.fromPhysical P D (Placement.oldWire P D p)) = Sum.inr q at hp
    cases hp
  let w : OutsideExtraction s := ⟨scratch s q, free⟩
  have inverse : (extractionResourceLayout s).symm (scratch s q) = Sum.inr w :=
    (Equiv.symm_apply_eq (extractionResourceLayout s)).mpr rfl
  change Sum.elim t (a ∘ Subtype.val) ((extractionResourceLayout s).symm (scratch s q)) = a (scratch s q)
  rw [inverse]
  rfl

theorem entry_weight_zero_off_scratch (t : SourceWord s) (a : ResourceWord s)
    (blank : ∀ x, physicalResource s x ≠ 0 → scratchWord s x = fun _ => false)
    (bad : scratchWord s a ≠ fun _ => false) : entryWeight s t a = 0 := by
  have clear : resourceSlice s (physicalResource s) (a ∘ Subtype.val) = 0 := by
    funext y
    change physicalResource s (Sum.elim y (a ∘ Subtype.val) ∘ (extractionResourceLayout s).symm) = 0
    by_contra h
    exact bad ((scratch_replace_extraction s a y).symm.trans (blank _ h))
  have zero {W : Type} [DecidableEq W] (p : Program W) : run p (0 : Ket W) = 0 :=
    (linearRun_apply p 0).symm.trans (map_zero (linearRun p))
  unfold entryWeight frontWeight
  rw [clear, zero, zero]
  exact zero_mul _

/-- Clean auxiliary workspace gives a single vacuum test on the coherent
output record. The rest of the coefficient sums only over readout words. -/
theorem coefficient_record_delta (r : ResourceWord s) (c : s.ProbeControls)
    (blank : ∀ x, physicalResource s x ≠ 0 → scratchWord s x = fun _ => false) :
    physicalCoefficient s r c = (if scratchWord s r = (fun _ => false) then 1 else 0) *
      ∑ t : {t : SourceWord s // s.controlsOf t = c}, ∑ a : ReadoutWord s,
        entryWeight s t.val (join s a (fun _ => false)) *
          readoutKernel s (join s a (fun _ => false)) (join s (readoutWord s r) (fun _ => false)) := by
  classical
  rw [coefficient_readout_sum]
  by_cases good : scratchWord s r = fun _ => false
  · rw [ite_eq_left good, one_mul, good]
  · rw [ite_eq_right good, zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro a _
    have still : scratchWord s (join s a (scratchWord s r)) ≠ fun _ => false :=
      fun eq => good ((funext (join_scratch s a (scratchWord s r))).symm.trans eq)
    rw [entry_weight_zero_off_scratch s _ _ blank still, zero_mul]

section Blocks

open Pairing Pairing.Preparation
open PhysicalWrites (offWrite weight remainder)
open PhysicalMatrix (banks)

abbrev BlockBits (b : PairIndex P) := SixRoundBits P D b

abbrev AllBlockBits := (b : PairIndex P) × BlockBits s b

def blockPlace : AllBlockBits s ↪ PhysicalWire s :=
  ((((sixRoundNamed P D).trans Function.Embedding.inl).trans Function.Embedding.inl).trans
    (numbered s)).trans Function.Embedding.inr

theorem block_place_six_round (b : PairIndex P) (q : BlockBits s b) :
    blockPlace s ⟨b, q⟩ = Sum.inr (physicalFactoryLayout s (.inl (sixRoundAddresses P D ⟨b,.inl q⟩))) := by
  rw [six_round_addresses_named]
  rfl

private theorem block_name_read (b : PairIndex P) (q : BlockBits s b) :
    Adaptive.readWire (sixRoundName P D b q) := by
  let c := innerCut P D b
  let l := leftSites P b
  let r := rightSites P b
  obtain q|q := q
  · change Adaptive.readWire (sixName c l r q)
    rcases six_raw_cover c l r q with ⟨a, eq⟩|h
    · rw [← eq]
      exact Adaptive.named_read c l r (.inl a)
    · obtain ⟨site, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨m, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h|h|h|h|h|h <;> rw [h] <;> trivial
  · change Adaptive.readWire (sixPortName c l r q)
    obtain ⟨a, eq⟩ := six_port_cover c l r q
    rw [← eq]
    exact Adaptive.named_read c l r (.inr a)

theorem block_place_cut (b : PairIndex P) (q : BlockBits s b) :
    blockPlace s ⟨b,q⟩ ∈ cuts s := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, b.val+1, by omega, ?_, ?_⟩
  · change b.val+1 ≤ (WriteKernel.stages D P).length
    rw [WriteKernel.clock_length]
    have lt := b.isLt
    change b.val < ((P).length+1)/2 at lt
    omega
  · change nextCut (b.val+1) (sixRoundName P D b q) = true
    obtain ⟨t, ht, ownerEq⟩ := six_names_owner (innerCut P D b) (leftSites P b) (rightSites P b) q
    change owner (sixRoundName P D b q) = t.id at ownerEq
    have value := (congrArg (fun v : SiteId => v.bank/2) ownerEq).trans (BlockResidual.local_owners P b t ht)
    have read := block_name_read s b q
    generalize sixRoundName P D b q = w at value read ⊢
    cases w <;> simp_all [Adaptive.readWire, nextCut, owner]

open RoundWriteClocks in
theorem block_place_unwritten (q : AllBlockBits s) : blockPlace s q ∉ Set.range (PhysicalWrites.address s) := by
  rintro ⟨v, hv⟩
  have hit : blockPlace s q ∈ PhysicalWrites.initialTargets s := Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩
  rw [PhysicalWrites.initial_targets] at hit
  obtain ⟨z, hz, eq⟩ := Finset.mem_map.mp hit
  have starts := (mem_targets _ _ _ _).mp hz
  obtain z|z := z
  · change startBit z.val = true at starts
    have name : z.val = sixRoundName P D q.1 q.2 := congrArg Subtype.val
      (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))))
    rw [name] at starts
    have read := block_name_read s q.1 q.2
    generalize sixRoundName P D q.1 q.2 = w at starts read
    cases w <;> simp_all [Adaptive.readWire, startBit]
  · cases starts

def passivePlace : AllBlockBits s ↪ offWrite s :=
  ⟨fun q => ⟨blockPlace s q, block_place_unwritten s q⟩,
    fun _ _ eq => (blockPlace s).injective (congrArg Subtype.val eq)⟩

abbrev Exterior := {q : offWrite s // q ∉ Set.range (passivePlace s)}

def passiveLayout : AllBlockBits s ⊕ Exterior s ≃ offWrite s :=
  (Equiv.sumCongr (Equiv.ofInjective _ (passivePlace s).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (passivePlace s)))

def observe (x : PhysicalWire s → Bool) (b : PairIndex P) (q : BlockBits s b) : Bool :=
  x (blockPlace s ⟨b,q⟩)

theorem observe_raw (x : PhysicalWire s → Bool) (b : PairIndex P) :
    observe s x b = PhysicalMatrix.raw s x ∘ sixRoundName P D b := by
  funext q
  exact (PhysicalMatrix.raw_named s x ⟨_, Finset.mem_union_left _ (six_round_name_mem P D b q)⟩).symm

theorem observe_put_write (base : PhysicalWire s → Bool) (a : PhysicalWrites.AllChoices s) (b : PairIndex P) :
    observe s (PhysicalWrites.put s base a) b = observe s base b := by
  funext q
  exact Function.extend_apply' (PhysicalWrites.bits s a) base (blockPlace s ⟨b,q⟩) (block_place_unwritten s ⟨b,q⟩)

def exteriorWeight (base out : PhysicalWire s → Bool) : ℂ :=
  ∏ q : Exterior s, weight s (cuts s ∪ terminalTargets s) base out q.val.val

theorem exterior_weight_congr {a b out : PhysicalWire s → Bool}
    (same : ∀ q : Exterior s, a q.val.val = b q.val.val) :
    exteriorWeight s a out = exteriorWeight s b out := by
  apply Finset.prod_congr rfl
  intro q _
  simp only [weight, same q]

private theorem split_character_product {I E U : Type} {X : I → Type}
    [Fintype I] [∀ i, Fintype (X i)] [Fintype E] [Fintype U]
    (e : (Σ i, X i) ⊕ E ≃ U) (f : U → ℂ) (g : (i : I) → X i → ℂ) (h : E → ℂ)
    (on : ∀ i x, f (e (.inl ⟨i,x⟩)) = g i x) (off : ∀ x, f (e (.inr x)) = h x) :
    (∏ u, f u) = (∏ i, ∏ x, g i x) * ∏ x, h x := by
  rw [← e.prod_comp f, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [on, off]

/-- Each old bank pair contributes its normalized Hadamard character on
the actual optimized raw and copy addresses. The other entries stay in
an exterior factor that only sees their respective coordinates. -/
theorem remainder_blocks (base out : PhysicalWire s → Bool) :
    remainder s base out =
      (∏ b : PairIndex P, SlotSupport.coefficient (observe s base b) (observe s out b)) * exteriorWeight s base out := by
  classical
  let T := cuts s ∪ terminalTargets s
  let f (q : offWrite s) := weight s T base out q.val
  let g (b : PairIndex P) (q : BlockBits s b) := Slots.scale * Slots.phase (observe s base b q && observe s out b q)
  let h (q : Exterior s) := weight s T base out q.val.val
  have on (b : PairIndex P) (q : BlockBits s b) : f (passiveLayout s (.inl ⟨b,q⟩)) = g b q :=
    ite_eq_left (Finset.mem_union_left _ (block_place_cut s b q))
  have off (q : Exterior s) : f (passiveLayout s (.inr q)) = h q := rfl
  exact split_character_product (passiveLayout s) f g h on off

abbrev BlockWords := (b : PairIndex P) → BlockBits s b → Bool

def putBlocks (base : PhysicalWire s → Bool) (xs : BlockWords s) : PhysicalWire s → Bool :=
  Function.extend (blockPlace s) (fun q => xs q.1 q.2) base

theorem observe_put_blocks (base : PhysicalWire s → Bool) (xs : BlockWords s) (b : PairIndex P) :
    observe s (putBlocks s base xs) b = xs b := by
  funext q
  exact (blockPlace s).injective.extend_apply (fun w => xs w.1 w.2) base ⟨b,q⟩

theorem remainder_put_blocks (base out : PhysicalWire s → Bool) (xs : BlockWords s) :
    remainder s (putBlocks s base xs) out =
      (∏ b : PairIndex P, SlotSupport.coefficient (xs b) (observe s out b)) * exteriorWeight s base out := by
  rw [remainder_blocks]
  simp only [observe_put_blocks]
  congr 1
  apply exterior_weight_congr
  intro q
  apply Function.extend_apply'
  rintro ⟨w, eq⟩
  exact q.property ⟨w, Subtype.ext eq⟩

end Blocks

end
end DepthReduction.Efficient.ProbeSix.PhysicalPartition
