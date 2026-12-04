module

public import DepthReduction.Efficient.ProbeSixGraphSeparable
public import DepthReduction.Efficient.ProbeSixCubicReadout
public import DepthReduction.Efficient.ProbeSixOccupiedRound

/-! # Place and contract the occupied cubic columns on the actual resource -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct

open Circuit Circuit.NativeBank Paper.Composition Pairing Pairing.RoundLayout
open Pairing.BlockResidual (BellAxis BellBit bellWire)
open CubicPreparation PhysicalPartition
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (s : RoundState)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

abbrev ExtraWord := FactoryExtra P ConjugateExtra → Bool
abbrev UnusedWord := SixRoundUnused P D → Bool

/-- Each pre-cubic exterior word can select its own normalized raw block
columns. The only constrained input coordinates are local slot and work bits. -/
structure CubicInput (η : Ket (DirectFactoryReg P D)) where
  prepared : ExtraWord s → UnusedWord s → (b : PairIndex P) → Ket (SixRoundRaw P D b)
  amplitude : ExtraWord s → UnusedWord s → ℂ
  expansion : ∀ w : ExtraWord s,
    Spectator.slice η w =
      ∑ u : UnusedWord s, amplitude w u •
        sixPlacedInput P D (fun b => cleanInput (cleanInput (prepared w u b))) (basis u)


/-- A pointwise pre-cubic product gives the slice expansion directly. -/
def CubicInput.ofValues (η : Ket (DirectFactoryReg P D))
    (prepared : ExtraWord s → UnusedWord s → (b : PairIndex P) → Ket (SixRoundRaw P D b))
    (amplitude : ExtraWord s → UnusedWord s → ℂ)
    (factor : ∀ x : DirectFactoryReg P D → Bool,
      let w := x ∘ Sum.inr
      let u := (x ∘ Sum.inl) ∘ Subtype.val
      η x = amplitude w u * ∏ b : PairIndex P,
        (cleanInput (cleanInput (prepared w u b)) : Ket (SixRoundLocal P D b))
          (fun q => x (.inl (sixRoundAddresses P D ⟨b,q⟩)))) : CubicInput s η where
  prepared := prepared
  amplitude := amplitude
  expansion := by
    intro w
    funext x
    let u : UnusedWord s := x ∘ Subtype.val
    have input := factor (Sum.elim x w)
    change Spectator.slice η w x = _ at input ⊢
    rw [input]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,CubicReadout.placed_at]
    rw [Finset.sum_eq_single u]
    · simp only [basis,show x ∘ Subtype.val = u from rfl,ite_true,mul_one]
      rfl
    · intro v _ ne
      simp only [basis,show x ∘ Subtype.val ≠ v from Ne.symm ne,ite_false,mul_zero]
    · simp

theorem padded_cubic_expansion_at (η : Ket (DirectFactoryReg P D)) (input : CubicInput s η)
    (x : DirectFactoryReg P D → Bool) :
    let w := x ∘ Sum.inr
    let u := (x ∘ Sum.inl) ∘ Subtype.val
    run (paddedCubicClocks P D false).program η x =
      input.amplitude w u *
        ∏ b : PairIndex P, CubicReadout.localColumn s b (input.prepared w u b)
          (fun q => x (.inl (sixRoundAddresses P D ⟨b,q⟩))) := by
  intro w u
  let left := x ∘ Sum.inl
  have split : Sum.elim left w = x := by
    funext q
    cases q <;> rfl
  calc
    _ = run (directSixRoundClocks P D false).program (Spectator.slice η w) left := by
      simpa only [Spectator.slice,split] using
        congrFun (CubicReadout.padded_cubic_slice s η w) left
    _ = _ := by
      rw [input.expansion w, ← linearRun_apply, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, linearRun_apply,
        CubicReadout.placed_cubic_columns, CubicReadout.placed_at]
      rw [Finset.sum_eq_single u]
      · have same : left ∘ Subtype.val = u := rfl
        simp only [basis,same,ite_true,mul_one]
        rfl
      · intro q _ ne
        have diff : left ∘ Subtype.val ≠ q := Ne.symm ne
        simp only [basis,ite_eq_right diff,mul_zero]
      · simp

private theorem index_hit {I : Type} (T : I → Type) (ids : List I) (b : I)
    (member : b ∈ ids) (q : T b) : ∃ v, FamilyPreparation.index T ids v = ⟨b,q⟩ := by
  induction ids with
  | nil => cases member
  | cons a ids ih =>
    rcases List.mem_cons.mp member with rfl|rest
    · exact ⟨.inl q,rfl⟩
    · obtain ⟨v,h⟩ := ih rest
      exact ⟨.inr v,h⟩

theorem resource_place_factory (b : PairIndex P) (q : BlockBits s b) :
    resourcePlace s ⟨b,q⟩ = physicalFactoryLayout s (.inl (sixRoundAddresses P D ⟨b,.inl q⟩)) :=
  Sum.inr.inj ((block_place_resource s _).symm.trans (block_place_six_round s b q))

private theorem extra_outside (q : FactoryExtra P ConjugateExtra) :
    physicalFactoryLayout s (.inr q) ∉ Set.range (resourcePlace s) := by
  rintro ⟨⟨b,u⟩,eq⟩
  rw [resource_place_factory] at eq
  cases (physicalFactoryLayout s).injective eq

private theorem work_outside (b : PairIndex P) (q : SixRoundWork P D b) :
    physicalFactoryLayout s (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) ∉
      Set.range (resourcePlace s) := by
  rintro ⟨⟨c,u⟩,eq⟩
  rw [resource_place_factory] at eq
  have same := (sixRoundAddresses P D).injective (Sum.inl.inj ((physicalFactoryLayout s).injective eq))
  cases same

private theorem unused_outside (q : SixRoundUnused P D) :
    physicalFactoryLayout s (.inl q.val) ∉ Set.range (resourcePlace s) := by
  rintro ⟨⟨b,u⟩,eq⟩
  rw [resource_place_factory] at eq
  have same := Sum.inl.inj ((physicalFactoryLayout s).injective eq)
  let W := SixRoundLocal P D
  obtain ⟨j,hj⟩ := index_hit W (roundIndices P) b (by simp [roundIndices]) (.inl u)
  exact q.property ⟨j, ((congrArg (sixRoundAddresses P D) hj).trans same)⟩

theorem before_bell_resource_blocks (a : BellAxis s → Bool) (z : ResourceWord s) :
    resourceObserve s (beforeBellWord s a z) = resourceObserve s z := by
  funext b q
  change beforeBellWord s a z (resourcePlace s ⟨b,q⟩) = z (resourcePlace s ⟨b,q⟩)
  apply before_bell_outside
  rintro ⟨v,eq⟩
  have selected := block_place_cut s b q
  classical
  obtain ⟨j,_,_,hit⟩ := (Finset.mem_filter.mp selected).2
  change PhysicalMatrix.cutAt s j (Sum.inr (resourcePlace s ⟨b,q⟩)) = true at hit
  rw [← eq] at hit
  rcases v with ⟨v,b⟩
  cases b <;> cases hit

def beforeExterior (a : BellAxis s → Bool) (v : ResourceOutside s → Bool) : DirectFactoryReg P D → Bool :=
  beforeBellWord s a (resourcePack s v (fun _ _ => false)) ∘ physicalFactoryLayout s

theorem before_bell_exterior (a : BellAxis s → Bool) (z : ResourceWord s) (q : ResourceOutside s) :
    beforeBellWord s a z q.val =
      beforeBellWord s a (resourcePack s (z ∘ Subtype.val) (fun _ _ => false)) q.val := by
  by_cases hit : q.val ∈ Set.range ((inputBell s).trans (oldResourceOnPhysical s))
  · obtain ⟨v,eq⟩ := hit
    have placed : q.val = oldResourceOnPhysical s (bellWire s v) := eq.symm
    rw [placed, before_bell_label, before_bell_label]
  · rw [before_bell_outside s a z _ hit, before_bell_outside s a _ _ hit]
    exact (resource_pack_outside s (z ∘ Subtype.val) (fun _ _ => false) q).symm

def cubicPrepared (b : PairIndex P) (ψ : Ket (SixRoundRaw P D b)) : Ket (BlockBits s b) :=
  fun z => CubicReadout.localColumn s b ψ (Sum.elim z (fun _ => false))

def cubicOutside {η : Ket (DirectFactoryReg P D)} (input : CubicInput s η)
    (a : BellAxis s → Bool) (v : ResourceOutside s → Bool) : ℂ :=
  let x := beforeExterior s a v
  if ∀ (b : PairIndex P) (q : SixRoundWork P D b),
      x (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false then
    input.amplitude (x ∘ Sum.inr) ((x ∘ Sum.inl) ∘ Subtype.val)
  else 0

def preparedOnExterior {η : Ket (DirectFactoryReg P D)} (input : CubicInput s η)
    (a : BellAxis s → Bool) (v : ResourceOutside s → Bool) (b : PairIndex P) : Ket (BlockBits s b) :=
  let x := beforeExterior s a v
  cubicPrepared s b (input.prepared (x ∘ Sum.inr) ((x ∘ Sum.inl) ∘ Subtype.val) b)

abbrev cubicResource (η : Ket (DirectFactoryReg P D)) :=
  relabel (physicalFactoryLayout s) (run (paddedCubicClocks P D false).program η)

/-- The placed route on one occupied tuple, immediately before the padded
cubic and slot-copy clock. -/
def occupiedBeforeCubic (t : SignTuples P) : Ket (DirectFactoryReg P D) :=
  run (placedSixRoute P D) (liftFactoryState P D (Placement.reflectedState P D
    (tensor (basis (sampleWord P D (tupleSamples P t))) (basis fun _ => false))))

theorem resource_tuple_cubic (t : SignTuples P) :
    resourceTuple s t = cubicResource s (occupiedBeforeCubic s t) := rfl

/-- A pre-cubic product on each exterior slice gives the actual routed
column as a product of normalized numbered columns and one exterior amplitude. -/
theorem routed_cubic_column (η : Ket (DirectFactoryReg P D)) (input : CubicInput s η)
    (a : BellAxis s → Bool) (z : ResourceWord s) :
    routedColumn s (cubicResource s η) a z =
      cubicOutside s input a (z ∘ Subtype.val) *
        ∏ b : PairIndex P, preparedOnExterior s input a (z ∘ Subtype.val) b (resourceObserve s z b) := by
  classical
  let x := beforeBellWord s a z ∘ physicalFactoryLayout s
  let x₀ := beforeExterior s a (z ∘ Subtype.val)
  have same (q : DirectFactoryReg P D)
      (h : physicalFactoryLayout s q ∉ Set.range (resourcePlace s)) : x q = x₀ q :=
    before_bell_exterior s a z ⟨physicalFactoryLayout s q,h⟩
  have extra : x ∘ Sum.inr = x₀ ∘ Sum.inr :=
    funext (fun q => same (.inr q) (extra_outside s q))
  have unused : (x ∘ Sum.inl) ∘ Subtype.val = (x₀ ∘ Sum.inl) ∘ Subtype.val :=
    funext (fun q => same (.inl q.val) (unused_outside s q))
  have seen (b : PairIndex P) (q : BlockBits s b) :
      x (.inl (sixRoundAddresses P D ⟨b,.inl q⟩)) = resourceObserve s z b q := by
    have eq := congrFun (congrFun (before_bell_resource_blocks s a z) b) q
    change beforeBellWord s a z (resourcePlace s ⟨b,q⟩) = _ at eq
    exact (congrArg (beforeBellWord s a z) (resource_place_factory s b q).symm).trans eq
  have sampled (b : PairIndex P) :
      (fun q => x (.inl (sixRoundAddresses P D ⟨b,q⟩))) =
        Sum.elim (resourceObserve s z b)
          (fun q => x₀ (.inl (sixRoundAddresses P D ⟨b,.inr q⟩))) := by
    funext q
    cases q with
    | inl q => exact seen b q
    | inr q => exact same _ (work_outside s b q)
  rw [routed_column_at]
  change run (paddedCubicClocks P D false).program η x = _
  rw [padded_cubic_expansion_at s η input x, extra, unused]
  simp only [cubicOutside, preparedOnExterior]
  change _ = (if ∀ b q, x₀ (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false then _ else 0) * _
  by_cases clean : ∀ b q, x₀ (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false
  · simp only [ite_eq_left clean, sampled, cubicPrepared]
    have work (b : PairIndex P) :
        (fun q : SixRoundWork P D b => x₀ (.inl (sixRoundAddresses P D ⟨b,.inr q⟩))) =
          fun _ => false := funext (clean b)
    simp only [work]
    rfl
  · rw [ite_eq_right clean, zero_mul]
    obtain ⟨b,bad⟩ : ∃ b : PairIndex P,
        ¬ ∀ q, x₀ (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false := by simpa only [not_forall] using clean
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    rw [sampled b]
    exact CubicReadout.localColumn_zero s b _ _ _ bad

/-- Apply the actual local block contractions after the resource relabel,
with exactly one separate sum over exterior words. -/
theorem routed_cubic_weight (η : Ket (DirectFactoryReg P D)) (input : CubicInput s η)
    (a : BellAxis s → Bool) (r : ResourceWord s) :
    routedWeight s (cubicResource s η) a r =
      if writeSupported s (padDataWord s r) then
        ∑ v : ResourceOutside s → Bool,
          (exteriorWeight s (resourceExterior s v) (padDataWord s r) * cubicOutside s input a v) *
          ∏ b : PairIndex P, contractBlock s (padDataWord s r) b (preparedOnExterior s input a v b)
      else 0 := by
  exact resource_kernel_separable_slices s (routedColumn s (cubicResource s η) a) r
    (cubicOutside s input a) (preparedOnExterior s input a) (routed_cubic_column s η input a)

end
end DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct
