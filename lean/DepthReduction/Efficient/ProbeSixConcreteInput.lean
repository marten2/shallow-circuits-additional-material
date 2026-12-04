module

public import DepthReduction.Efficient.ProbeSixCubicGlue
public import DepthReduction.Efficient.ProbeSixRouteBlocks
public import DepthReduction.Efficient.ProbeSixTupleSupport

/-! # The occupied native route supplies the actual clean cubic input -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct

open Circuit Circuit.NativeBank Paper.Composition Pairing Pairing.RoundLayout
open CubicPreparation Placement
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (s : RoundState)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

def directRawAddress : ((b : PairIndex P) × SixRoundRaw P D b) ↪ DirectFactoryReg P D :=
  (routeRawAddress P D).trans (routeInto P D)

theorem direct_raw_address (b : PairIndex P) (q : SixRoundRaw P D b) :
    directRawAddress s ⟨b,q⟩ = .inl (sixRoundAddresses P D ⟨b,.inl (.inl q)⟩) := rfl

private theorem sampled_slot_zero (t : SignTuples P) (b : PairIndex P) (p : SixRoundPort P D b) :
    liftedSampleWord P D t (.inl (sixRoundAddresses P D ⟨b,.inl (.inr p)⟩)) = false := by
  let n := sixRoundNamed P D ⟨b,.inr p⟩
  let w : Placement.Physical P D := .inl (.inl n)
  change liftedSampleWord P D t (factoryInto P D (.inl w)) = false
  rw [lifted_sample_at_physical]
  have dest : Preparation.destination n.val ≠ none := by
    change Preparation.destination (sixPortName (innerCut P D b) (leftSites P b) (rightSites P b) p) ≠ none
    unfold sixPortName
    rw [(Preparation.port_specs _ _ _ _ p.2).2]
    exact Option.some_ne_none _
  apply placed_sample_support
  · intro a h
    have e := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj h))
    change Pairing.Wire.source (siteId P a.1) a.2 = n.val at e
    exact dest (e ▸ rfl)
  · intro c q h
    have e := (sixRoundNamed P D).injective (Sum.inl.inj (Sum.inl.inj h))
    have idx : c = b := congrArg Sigma.fst e
    subst c
    cases eq_of_heq (Sigma.mk.inj_iff.mp e).2

private theorem sampled_work_zero (t : SignTuples P) (b : PairIndex P) (q : SixRoundWork P D b) :
    liftedSampleWord P D t (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false := by
  let a : DirectFactoryReg P D := .inl (.inr ⟨b,q⟩)
  have off : a ∉ Set.range (factoryInto P D) := by
    rintro ⟨w|w,e⟩
    · change (Sum.inl (.inl (fromPhysical P D w)) : DirectFactoryReg P D) = .inl (.inr ⟨b,q⟩) at e
      cases Sum.inl.inj e
    · change (Sum.inr w : DirectFactoryReg P D) = .inl (.inr ⟨b,q⟩) at e
      cases e
  exact lifted_sample_outside_factory P D t ⟨a,off⟩

theorem lifted_tuple_blank (t : SignTuples P) : SixRoundBlank P D (liftedSampleWord P D t ∘ Sum.inl) :=
  ⟨sampled_slot_zero s t, sampled_work_zero s t⟩

/-- The numbered raw output word determines its local detector amplitude.
The other coordinates contribute only to the exterior amplitude. -/
def concretePrepared (t : SignTuples P) (b : PairIndex P) : Ket (SixRoundRaw P D b) :=
  exactRawKernel P D (some b) (fun q => liftedSampleWord P D t (directRawAddress s ⟨b,q⟩))

/-- The same exterior word, with every local cube coordinate initialized
to zero. Its raw entries are unused in the exterior amplitude. -/
def reconstructExterior (w : ExtraWord s) (u : UnusedWord s) : DirectFactoryReg P D → Bool :=
  Sum.elim (Sum.elim (fun _ => false) u ∘ (sixRoundLayout P D).symm) w

theorem reconstruct_extra (w : ExtraWord s) (u : UnusedWord s) (q : FactoryExtra P ConjugateExtra) :
    reconstructExterior s w u (.inr q) = w q := rfl

private theorem reconstruct_outside_raw (y : DirectFactoryReg P D → Bool)
    (blank : SixRoundBlank P D (y ∘ Sum.inl)) (q : DirectFactoryReg P D)
    (off : q ∉ Set.range (directRawAddress s)) :
    reconstructExterior s (y ∘ Sum.inr) ((y ∘ Sum.inl) ∘ Subtype.val) q = y q := by
  rcases q with q|q
  · obtain ⟨p|p,rfl⟩ := (sixRoundLayout P D).surjective q
    · let e := sixRoundLayout P D
      change Sum.elim (fun _ => false) ((y ∘ Sum.inl) ∘ Subtype.val) (e.symm (e (.inl p))) = y (.inl (e (.inl p)))
      rw [Equiv.symm_apply_apply]
      change false = y (.inl (sixRoundAddresses P D
        (FamilyPreparation.index (SixRoundLocal P D) (roundIndices P) p)))
      generalize eq : FamilyPreparation.index (SixRoundLocal P D) (roundIndices P) p = k
      rcases k with ⟨b,(q|q)|q⟩
      · exact (off ⟨⟨b,q⟩,(direct_raw_address s b q).trans (congrArg (fun a => Sum.inl (sixRoundAddresses P D a)) eq.symm)⟩).elim
      · exact (blank.1 b q).symm
      · exact (blank.2 b q).symm
    · let e := sixRoundLayout P D
      change Sum.elim (fun _ => false) ((y ∘ Sum.inl) ∘ Subtype.val) (e.symm (e (.inr p))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  · rfl

def concreteAmplitude (t : SignTuples P) (w : ExtraWord s) (u : UnusedWord s) : ℂ :=
  let x := liftedSampleWord P D t
  let y := reconstructExterior s w u
  rawEntries P D (oddBellCut P D) none (x ∘ routeInto P D ∘ Subtype.val) (y ∘ routeInto P D ∘ Subtype.val) *
    basis (x ∘ factoryInto P D ∘ Sum.inr) (y ∘ factoryInto P D ∘ Sum.inr) *
    basis (x ∘ Subtype.val (p := fun q => q ∉ Set.range (factoryInto P D))) (y ∘ Subtype.val)

theorem occupied_raw_product (t : SignTuples P) (y : DirectFactoryReg P D → Bool) :
    let x := liftedSampleWord P D t
    occupiedBeforeCubic s t y =
      (∏ b : PairIndex P, concretePrepared s t b
        (fun q => y (directRawAddress s ⟨b,q⟩))) *
      rawEntries P D (oddBellCut P D) none (x ∘ routeInto P D ∘ Subtype.val) (y ∘ routeInto P D ∘ Subtype.val) *
      basis (x ∘ factoryInto P D ∘ Sum.inr) (y ∘ factoryInto P D ∘ Sum.inr) *
      basis (x ∘ Subtype.val (p := fun q => q ∉ Set.range (factoryInto P D))) (y ∘ Subtype.val) := by
  let x := liftedSampleWord P D t
  rw [occupiedBeforeCubic, lifted_sample_basis]
  exact placed_exact_route_column P D x y

theorem exterior_amplitude_on_blank (t : SignTuples P) (y : DirectFactoryReg P D → Bool)
    (blank : SixRoundBlank P D (y ∘ Sum.inl)) :
    let x := liftedSampleWord P D t
    concreteAmplitude s t (y ∘ Sum.inr) ((y ∘ Sum.inl) ∘ Subtype.val) =
      rawEntries P D (oddBellCut P D) none (x ∘ routeInto P D ∘ Subtype.val) (y ∘ routeInto P D ∘ Subtype.val) *
      basis (x ∘ factoryInto P D ∘ Sum.inr) (y ∘ factoryInto P D ∘ Sum.inr) *
      basis (x ∘ Subtype.val (p := fun q => q ∉ Set.range (factoryInto P D))) (y ∘ Subtype.val) := by
  intro x
  let e := reconstructExterior s (y ∘ Sum.inr) ((y ∘ Sum.inl) ∘ Subtype.val)
  have physical : e ∘ routeInto P D ∘ (Subtype.val : RawOutside P D → _) =
      y ∘ routeInto P D ∘ (Subtype.val : RawOutside P D → _) := by
    funext q
    apply reconstruct_outside_raw s y blank
    rintro ⟨a,eq⟩
    exact q.property ⟨a,(routeInto P D).injective eq⟩
  have padding : e ∘ Subtype.val (p := fun q => q ∉ Set.range (factoryInto P D)) = y ∘ Subtype.val := by
    funext q
    apply reconstruct_outside_raw s y blank
    rintro ⟨a,eq⟩
    exact q.property ⟨.inl (routeRawAddress P D a),eq⟩
  have extra : e ∘ factoryInto P D ∘ Sum.inr = y ∘ factoryInto P D ∘ Sum.inr := rfl
  unfold concreteAmplitude
  change rawEntries P D (oddBellCut P D) none (x ∘ routeInto P D ∘ Subtype.val) (e ∘ routeInto P D ∘ Subtype.val) *
    basis (x ∘ factoryInto P D ∘ Sum.inr) (e ∘ factoryInto P D ∘ Sum.inr) * basis (x ∘ Subtype.val) (e ∘ Subtype.val) = _
  rw [physical, padding, extra]


theorem occupied_route_blank (t : SignTuples P) (y : DirectFactoryReg P D → Bool)
    (nz : occupiedBeforeCubic s t y ≠ 0) : SixRoundBlank P D (y ∘ Sum.inl) := by
  rw [occupiedBeforeCubic, lifted_sample_basis] at nz
  apply placed_six_route_preserves_blank P D _ _ y nz
  intro x hx
  have eq : x = liftedSampleWord P D t := by
    by_contra ne
    exact hx (ite_eq_right ne)
  rw [eq]
  exact lifted_tuple_blank s t

private theorem empty_local_column (t : SignTuples P) (y : DirectFactoryReg P D → Bool)
    (b : PairIndex P) (bad : ¬ (∀ p : SixRoundPort P D b,
      y (.inl (sixRoundAddresses P D ⟨b,.inl (.inr p)⟩)) = false) ∨
      ¬ (∀ q : SixRoundWork P D b, y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false)) :
    (cleanInput (cleanInput (concretePrepared s t b)) : Ket (SixRoundLocal P D b))
      (fun q => y (.inl (sixRoundAddresses P D ⟨b,q⟩))) = 0 := by
  rcases bad with bad|bad
  · simp only [cleanInput,Function.comp_apply,ite_eq_right bad,ite_self]
  · simp only [cleanInput,ite_eq_right bad]

/-- The actual routed tuple is a product of clean local columns with an
independent exterior amplitude on its retained coordinates. -/
def concreteInput (t : SignTuples P) : CubicInput s (occupiedBeforeCubic s t) :=
  CubicInput.ofValues s (occupiedBeforeCubic s t) (fun _ _ b => concretePrepared s t b) (concreteAmplitude s t)
    (fun y => by
      dsimp only
      by_cases blank : SixRoundBlank P D (y ∘ Sum.inl)
      · rw [occupied_raw_product s t y, exterior_amplitude_on_blank s t y blank]
        have clean (b : PairIndex P) :
            (cleanInput (cleanInput (concretePrepared s t b)) : Ket (SixRoundLocal P D b))
              (fun q => y (.inl (sixRoundAddresses P D ⟨b,q⟩))) =
            concretePrepared s t b (fun q => y (directRawAddress s ⟨b,q⟩)) := by
          have slot : ∀ p : SixRoundPort P D b,
              y (.inl (sixRoundAddresses P D ⟨b,.inl (.inr p)⟩)) = false := blank.1 b
          have work : ∀ q : SixRoundWork P D b,
              y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false := blank.2 b
          simp only [cleanInput,Function.comp_apply,ite_eq_left work,ite_eq_left slot]
          rfl
        simp only [clean]
        ac_rfl
      · rw [show occupiedBeforeCubic s t y = 0 from
          by by_contra nz; exact blank (occupied_route_blank s t y nz)]
        have bad : ∃ b : PairIndex P,
            ¬ (∀ p : SixRoundPort P D b,
              y (.inl (sixRoundAddresses P D ⟨b,.inl (.inr p)⟩)) = false) ∨
            ¬ (∀ q : SixRoundWork P D b, y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false) := by
          by_contra! clear
          exact blank ⟨fun b => (clear b).1, fun b => (clear b).2⟩
        obtain ⟨b,bad⟩ := bad
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (empty_local_column s t y b bad),mul_zero])

@[simp] theorem concrete_input_prepared (t : SignTuples P) (w : ExtraWord s) (u : UnusedWord s) (b : PairIndex P) :
    (concreteInput s t).prepared w u b = concretePrepared s t b := rfl

@[simp] theorem concrete_input_amplitude (t : SignTuples P) (w : ExtraWord s) (u : UnusedWord s) :
    (concreteInput s t).amplitude w u = concreteAmplitude s t w u := rfl

end
end DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct
