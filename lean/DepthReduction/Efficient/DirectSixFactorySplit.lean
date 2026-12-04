module

public import DepthReduction.Efficient.DirectSixCubicPlacement
public import DepthReduction.Efficient.FiveLevelProbeRelayCleanup
public import DepthReduction.Efficient.ProbeSixLoaders
public import DepthReduction.Efficient.FactoryTurnSchedule
public import DepthReduction.Efficient.OverlappingPrograms
public import DepthReduction.AdaptiveBlock
public import DepthReduction.RoundWriteClocks

/-! # Reflected factory and one-clock pairing blocks on the same register -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Circuit.NativeBank GeneralClifford Pivots
open Pairing Pairing.RoundLayout OccurrenceGraph

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev DirectFactoryReg := SixRoundReg ps cut ⊕ FactoryExtra ps ConjugateExtra

noncomputable instance direct_factory_eq : DecidableEq (DirectFactoryReg ps cut) :=
  inferInstanceAs (DecidableEq (SixRoundReg ps cut ⊕ FactoryExtra ps ConjugateExtra))

noncomputable instance direct_factory_finite : Fintype (DirectFactoryReg ps cut) := by
  unfold DirectFactoryReg
  infer_instance

/-- The prepared Bell labels keep their old names. The cubic block work
and the new emitted coordinates enter as additional vacuum spectators. -/
def factoryInto : ProbeSix.Placement.FactoryProbe ps cut ↪ DirectFactoryReg ps cut :=
  ((ProbeSix.Placement.fromPhysical ps cut).trans Function.Embedding.inl).sumMap (Function.Embedding.refl _)

abbrev FactoryPadding := {w : DirectFactoryReg ps cut // w ∉ Set.range (factoryInto ps cut)}

def factoryPadLayout : ProbeSix.Placement.FactoryProbe ps cut ⊕ FactoryPadding ps cut ≃
    DirectFactoryReg ps cut :=
  (Equiv.sumCongr (Equiv.ofInjective _ (factoryInto ps cut).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (factoryInto ps cut)))

def liftFactory (p : Program (ProbeSix.Placement.FactoryProbe ps cut)) : Program (DirectFactoryReg ps cut) :=
  (parallel p ([] : Program (FactoryPadding ps cut))).map (Layer.rename (factoryPadLayout ps cut).toEmbedding)

def liftFactoryState (φ : Ket (ProbeSix.Placement.FactoryProbe ps cut)) : Ket (DirectFactoryReg ps cut) :=
  relabel (factoryPadLayout ps cut) (tensor φ (Relay.vacuum (FactoryPadding ps cut)))

private theorem lift_factory_run (p : Program (ProbeSix.Placement.FactoryProbe ps cut))
    (φ : Ket (ProbeSix.Placement.FactoryProbe ps cut)) :
    run (liftFactory ps cut p) (liftFactoryState ps cut φ) = liftFactoryState ps cut (run p φ) := by
  rw [liftFactory, liftFactoryState, rename_run, parallel_run, run_nil]
  rfl

private theorem vacuum_relabel {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V) :
    relabel e (Relay.vacuum U) = Relay.vacuum V := by
  funext x
  have zero : x ∘ e = (fun _ => false) ↔ x = fun _ => false := by
    constructor
    · intro h
      funext w
      simpa using congrFun h (e.symm w)
    · rintro rfl
      rfl
  simp [Relay.vacuum,relabel,basis,zero]

private theorem lift_factory_vacuum :
    liftFactoryState ps cut (Relay.vacuum _) = Relay.vacuum (DirectFactoryReg ps cut) := by
  rw [liftFactoryState, ← vacuum_sum]
  exact vacuum_relabel (factoryPadLayout ps cut)

private theorem lift_factory_depth (p : Program (ProbeSix.Placement.FactoryProbe ps cut)) :
    depth (liftFactory ps cut p) = depth p := by
  have q := parallel_depth p ([] : Program (FactoryPadding ps cut))
  simpa only [liftFactory, depth, List.length_map, List.length_nil, Nat.max_zero] using q

private theorem lift_factory_clifford {p : Program (ProbeSix.Placement.FactoryProbe ps cut)} (hp : IsClifford p) :
    IsClifford (liftFactory ps cut p) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ hp (fun _ mem => (List.not_mem_nil mem).elim))

def preparedReflection : Ket (DirectFactoryReg ps cut) :=
  liftFactoryState ps cut (ProbeSix.Placement.reflectedState ps cut
    (tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false)))

def directFactoryPrefix : Program (DirectFactoryReg ps cut) := liftFactory ps cut
  (ProbeSix.Placement.reflectedBody ps cut (fiveLevelReflected.placedPrefix ps cut))

def directFactoryExterior : Program (DirectFactoryReg ps cut) := liftFactory ps cut
  (ProbeSix.Placement.reflectedBody ps cut (fiveLevelReflected.placedExterior ps cut))

def directFactoryInverseExterior : Program (DirectFactoryReg ps cut) := liftFactory ps cut
  (ProbeSix.Placement.reflectedBody ps cut (fiveLevelReflected.placedInverseExterior ps cut))

def directFactorySuffix : Program (DirectFactoryReg ps cut) := liftFactory ps cut
  (ProbeSix.Placement.reflectedBody ps cut (fiveLevelRelay.placedInverseSuffix ps cut))

theorem direct_factory_exterior_clifford : IsClifford (directFactoryExterior ps cut) :=
  lift_factory_clifford ps cut (ProbeSix.Placement.reflected_factory_cliffords ps cut).1

theorem direct_factory_inverse_exterior_clifford : IsClifford (directFactoryInverseExterior ps cut) :=
  lift_factory_clifford ps cut (ProbeSix.Placement.reflected_factory_cliffords ps cut).2

theorem direct_factory_prepared :
    run (directFactoryExterior ps cut) (run (directFactoryPrefix ps cut) (Relay.vacuum _)) =
      preparedReflection ps cut := by
  rw [directFactoryExterior, directFactoryPrefix, ← lift_factory_vacuum ps cut,
    lift_factory_run, lift_factory_run, ← run_append, preparedReflection]
  exact congrArg (liftFactoryState ps cut) (ProbeSix.Placement.reflected_factory_exact ps cut)

theorem direct_factory_restored :
    run (directFactorySuffix ps cut) (run (directFactoryInverseExterior ps cut)
      (preparedReflection ps cut)) = Relay.vacuum _ := by
  rw [directFactorySuffix, directFactoryInverseExterior, preparedReflection,
    lift_factory_run, lift_factory_run, ← run_append, ProbeSix.Placement.reflected_relay_factory_clear]
  exact lift_factory_vacuum ps cut

theorem direct_factory_depths (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    depth (directFactoryPrefix ps cut) ≤ 35 ∧ depth (directFactorySuffix ps cut) ≤ 35 := by
  rw [directFactoryPrefix, directFactorySuffix, lift_factory_depth, lift_factory_depth]
  exact ⟨(ProbeSix.Placement.reflected_factory_depth ps cut h).1,
    ProbeSix.Placement.reflected_relay_factory_depth ps cut h⟩

theorem direct_factory_exit_clocks (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    Factory.Schedule.TreeClock.ExitClocks (directFactorySuffix ps cut) := by
  unfold directFactorySuffix liftFactory
  exact ((ProbeSix.Placement.reflected_relay_factory_exit_clocks ps cut h).parallel
    Factory.Schedule.TreeClock.ExitClocks.nil).rename _

def paddedCubicClocks (undo : Bool) : NamedClocks (DirectFactoryReg ps cut) 1 :=
  (directSixRoundClocks ps cut undo).parallel (NamedClocks.idleClocks (FactoryExtra ps ConjugateExtra) 1)

private theorem pad_cubic_program (undo : Bool) : (paddedCubicClocks ps cut undo).program =
    parallel (directSixRoundClocks ps cut undo).program ([] : Program (FactoryExtra ps ConjugateExtra)) := by
  let c := directSixRoundClocks ps cut undo
  have pad (p : Program (SixRoundReg ps cut)) :
      parallel p ([] : Program (FactoryExtra ps ConjugateExtra)) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  change (c.parallel (NamedClocks.idleClocks _ 1)).program = _
  simp [NamedClocks.program, NamedClocks.parallel, NamedClocks.idleClocks, pad, List.map_append]
  rfl

/-- Additional catalyst work can be entangled with the block data. Only
blank incoming slots and cubic work are needed for exact reversal. -/
theorem padded_cubic_undo (ψ : Ket (DirectFactoryReg ps cut))
    (blank : ∀ x, ψ x ≠ 0 → SixRoundBlank ps cut (x ∘ Sum.inl)) :
    run (paddedCubicClocks ps cut true).program
      (run (paddedCubicClocks ps cut false).program ψ) = ψ := by
  rw [pad_cubic_program ps cut true, pad_cubic_program ps cut false]
  funext x
  let z := x ∘ Sum.inr
  have h : Spectator.slice (run (parallel (directSixRoundClocks ps cut true).program [])
      (run (parallel (directSixRoundClocks ps cut false).program []) ψ)) z = Spectator.slice ψ z := by
    rw [Spectator.parallel_slice, Spectator.parallel_slice]
    apply direct_six_round_undo_supported
    intro x hx
    exact blank (Sum.elim x z) hx
  have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext q; cases q <;> rfl
  simpa only [Spectator.slice, z, eta] using congrFun h (x ∘ Sum.inl)

/-- The actual numbered factory up to the prepared block state. The
Clifford route can initialize detector data or change its basis. Its only
cleanup precondition is that it leaves the slot and cubic work qubits blank. -/
def directFactorySplit (routing : Program (DirectFactoryReg ps cut)) (cliff : IsClifford routing)
    (arity : ∀ v : Site ps, (term ps v).length ≤ 10)
    (blank : ∀ x, run routing (preparedReflection ps cut) x ≠ 0 → SixRoundBlank ps cut (x ∘ Sum.inl)) :
    FactorySplit (run (paddedCubicClocks ps cut false).program (run routing (preparedReflection ps cut))) 35 true where
  prepare := directFactoryPrefix ps cut
  finish := ((NamedClocks.ofClifford (directFactoryExterior ps cut) (direct_factory_exterior_clifford ps cut)).append
    (NamedClocks.ofClifford routing cliff)).append (paddedCubicClocks ps cut false)
  startCleanup := ((paddedCubicClocks ps cut true).append
    (NamedClocks.ofClifford (Inverse.program routing) (inverse_clifford routing cliff))).append
      (NamedClocks.ofClifford (directFactoryInverseExterior ps cut) (direct_factory_inverse_exterior_clifford ps cut))
  cleanup := directFactorySuffix ps cut
  prep_depth := (direct_factory_depths ps cut arity).1
  cleanup_depth := (direct_factory_depths ps cut arity).2
  cleanup_clocks _ := direct_factory_exit_clocks ps cut arity
  prepared := by
    simp only [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      direct_factory_prepared]
  restored := by
    simp only [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [padded_cubic_undo ps cut _ blank, Inverse.cancel, direct_factory_restored]

/-- The initial basis of the ordinary Bell endpoints. The six detector
record qubits receive their separate warmup and final readout. -/
def oneHotBellMask : ProbeSix.Placement.Physical ps cut → Bool
  | .inl (.inl w) => BlockBasis.select false w.val
  | _ => false

/-- Physical Bell eigenbit copies and the two initial bases for the
optimized graph. The controlled edges are handled by the cubic block. -/
def sixCliffordRoute : Program (ProbeSix.Placement.Physical ps cut) :=
  ProbeSix.Placement.loaders ps cut ++ ProbeSix.Placement.warmup ps cut ++
    [TerminalChain.boundary (oneHotBellMask ps cut)]

theorem six_route_clifford : IsClifford (sixCliffordRoute ps cut) :=
  CubicStage.clifford_append
    (CubicStage.clifford_append (ProbeSix.Placement.loaders_clifford ps cut)
      (ProbeSix.Placement.warmup_clifford ps cut))
    (reflection_clifford (PreparationUndo.reflection_boundary _))

def placedSixRoute : Program (DirectFactoryReg ps cut) :=
  liftFactory ps cut (parallel (sixCliffordRoute ps cut) ([] : Program (FactoryExtra ps ConjugateExtra)))

theorem placed_six_route_clifford : IsClifford (placedSixRoute ps cut) :=
  lift_factory_clifford ps cut (CubicStage.clifford_parallel _ _ (six_route_clifford ps cut)
    (fun _ mem => (List.not_mem_nil mem).elim))

private theorem gate_preserves_bit {W : Type} [DecidableEq W] (q : W) (bit : Bool) (g : Gate W)
    (untouched : q ∉ g.support) (ψ : Ket W) (zero : ∀ x, x q ≠ bit → ψ x = 0)
    (x : W → Bool) (mismatch : x q ≠ bit) : g.act ψ x = 0 := by
  cases g with
  | H w =>
    have distinct : q ≠ w := by simpa [Gate.support] using untouched
    have zero_after (b : Bool) : ψ (Function.update x w b) = 0 :=
      zero _ (by rw [Function.update_of_ne distinct]; exact mismatch)
    simp [Gate.act, Slots.H, zero_after]
  | S _ | T _ => simp [Gate.act, zero x mismatch]
  | cnot c t h =>
    have away : q ∉ ({t} : Finset W) := fun ht => untouched (Finset.mem_insert_of_mem ht)
    exact zero _ (by simpa [flipTargets, away] using mismatch)
  | fanout c ts h =>
    have away : q ∉ ts := fun ht => untouched (Finset.mem_insert_of_mem ht)
    exact zero _ (by simpa [flipTargets, away] using mismatch)

private theorem sweep_preserves_bit {W : Type} [DecidableEq W] (q : W) (bit : Bool) (gs : List (Gate W))
    (untouched : ∀ g ∈ gs, q ∉ g.support) (ψ : Ket W) (zero : ∀ x, x q ≠ bit → ψ x = 0) :
    ∀ x, x q ≠ bit → sweep gs ψ x = 0 := by
  induction gs generalizing ψ with
  | nil => exact zero
  | cons g gs ih =>
    rw [sweep_cons]
    exact ih (fun a ha => untouched a (List.mem_cons_of_mem _ ha)) _
      (gate_preserves_bit q bit g (untouched g List.mem_cons_self) ψ zero)

private theorem run_preserves_bit {W : Type} [DecidableEq W] (q : W) (bit : Bool) (p : Program W)
    (untouched : ∀ l ∈ p, ∀ g ∈ l.gates, q ∉ g.support) (ψ : Ket W)
    (fixed : ∀ x, ψ x ≠ 0 → x q = bit) (y : W → Bool) (nz : run p ψ y ≠ 0) : y q = bit := by
  suffices zero : ∀ x, x q ≠ bit → run p ψ x = 0 by
    by_contra mismatch
    exact nz (zero y mismatch)
  have input : ∀ x, x q ≠ bit → ψ x = 0 := by
    intro x mismatch
    by_contra nz
    exact mismatch (fixed x nz)
  clear fixed y nz
  induction p generalizing ψ with
  | nil => exact input
  | cons l p ih =>
    rw [run_cons]
    exact ih (fun a ha => untouched a (List.mem_cons_of_mem _ ha)) _
      (sweep_preserves_bit q bit l.gates (untouched l List.mem_cons_self) ψ input)

open Circuit.OverlappingPrograms
open RoundWriteClocks (startBit)

/-- Only Bell endpoints and numbered detector ports are touched among
public names during the Clifford route. -/
def routeName : Wire → Prop
  | .early .. | .lateBell .. | .probeExit .. => True
  | _ => False

private def routeCoordinate (w : ProbeSix.Placement.Physical ps cut) : Prop :=
  match w with
  | .inl (.inl n) => Preparation.destination n.val = none ∧ Preparation.Adaptive.readWire n.val ∧ routeName n.val
  | _ => True

private theorem load_port_route_coordinate (g : ProbeSix.Placement.RoundGroup ps)
    (q : ProbeSix.Placement.LoadArea ps cut g) :
    routeCoordinate ps cut (ProbeSix.Placement.loadPort ps cut g q) := by
  rcases q with b|⟨p,b⟩
  · let w := blockName ps cut (ProbeSix.Placement.dataBlock ps cut g b)
    change Preparation.destination w = none ∧ Preparation.Adaptive.readWire w ∧ routeName w
    rw [show w =
      ProbeProgram.Load.dataName ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 b from
        ProbeProgram.Load.placement_name ..]
    exact ⟨rfl,trivial,trivial⟩
  · rw [ProbeSix.Placement.loadPort, ProbeSix.Placement.embed_port]
    exact ⟨rfl,trivial,trivial⟩

private theorem detector_port_route_coordinate (j : ProbeSix.Placement.RoundJob ps cut)
    (w : ProbeSix.Placement.Local ps cut j) :
    routeCoordinate ps cut (ProbeSix.Placement.embed ps cut ⟨j,w⟩) := by
  rcases w with (a|p)|t
  · rw [ProbeSix.Placement.embed_selector]
    trivial
  · rw [ProbeSix.Placement.embed_port]
    exact ⟨rfl,trivial,trivial⟩
  · rw [ProbeSix.Placement.embed_work]
    trivial

private theorem selected_bell_route_name {w : Wire} (selected : BlockBasis.select false w = true) :
    Preparation.destination w = none ∧ Preparation.Adaptive.readWire w ∧ routeName w := by
  cases w with
  | early id m j dst => cases dst <;> simp_all [BlockBasis.select, Preparation.destination, Preparation.Adaptive.readWire, routeName]
  | lateBell _ _ _ => exact ⟨rfl,trivial,trivial⟩
  | station _ _ _ _ _ incoming _ _ => cases incoming <;> simp [BlockBasis.select] at selected
  | _ => simp [BlockBasis.select] at selected

private theorem six_route_support : Uses (sixCliffordRoute ps cut) (routeCoordinate ps cut) := by
  have loaders : Uses (ProbeSix.Placement.loaders ps cut) (routeCoordinate ps cut) := by
    apply Uses.family
    intro j _ l _ g _ w _
    exact load_port_route_coordinate ps cut j w
  have warm : Uses (ProbeSix.Placement.warmup ps cut) (routeCoordinate ps cut) := by
    apply Uses.family
    intro j _ l _ g _ w _
    exact detector_port_route_coordinate ps cut j w
  have hot : Uses [TerminalChain.boundary (oneHotBellMask ps cut)] (routeCoordinate ps cut) := by
    intro l hl g hg w hw
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have same : w = a := Finset.mem_singleton.mp hw
    subst w
    have selected := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    rcases a with (name|p)|d
    · exact selected_bell_route_name selected
    · cases selected
    · cases selected
  intro l hl
  rcases List.mem_append.mp hl with pref|tail
  · exact (List.mem_append.mp pref).elim (loaders l) (warm l)
  · exact hot l tail

private def routeWire (w : DirectFactoryReg ps cut) : Prop :=
  ∃ z : ProbeSix.Placement.Physical ps cut, w = factoryInto ps cut (.inl z) ∧ routeCoordinate ps cut z

private theorem placed_six_route_support : Uses (placedSixRoute ps cut) (routeWire ps cut) := by
  have idle {W : Type} [DecidableEq W] : Uses ([] : Program W) (fun _ => False) :=
    fun _ h => (List.not_mem_nil h).elim
  unfold placedSixRoute liftFactory
  refine Uses.rename (Q := routeWire ps cut)
    (((six_route_support ps cut).parallel idle).parallel idle)
    (factoryPadLayout ps cut).toEmbedding ?_
  rintro ((z|t)|u) member
  · exact ⟨z,rfl,member⟩
  · exact member.elim
  · exact member.elim

private theorem vacuum_word {W : Type} [Fintype W] (x : W → Bool) (nz : Relay.vacuum W x ≠ 0) :
    x = fun _ => false := by
  by_contra ne
  exact nz (by simp [Relay.vacuum, basis, ne])

private theorem lift_factory_state_value (φ : Ket (ProbeSix.Placement.FactoryProbe ps cut))
    (x : DirectFactoryReg ps cut → Bool) :
    liftFactoryState ps cut φ x =
      φ (x ∘ factoryInto ps cut) * Relay.vacuum (FactoryPadding ps cut) (x ∘ Subtype.val) := rfl

private theorem prepared_outside_blank (q : DirectFactoryReg ps cut)
    (outside : q ∉ Set.range (factoryInto ps cut)) (x : DirectFactoryReg ps cut → Bool)
    (nz : preparedReflection ps cut x ≠ 0) : x q = false := by
  rw [preparedReflection, lift_factory_state_value] at nz
  exact congrFun (vacuum_word _ (mul_ne_zero_iff.mp nz).2) (⟨q,outside⟩ : FactoryPadding ps cut)

private theorem choi_name_no_receiver (id : SiteId) (n : ℕ) (c : ChoiBits n) :
    Preparation.destination (choiName id n c) = none := by
  cases n with
  | zero => exact nomatch c
  | succ k =>
    rcases c with (a|a)|⟨m,j⟩
    · rfl
    · rfl
    · by_cases first : id.bank % 2 = 0 <;> simp [choiName, signName, first, Preparation.destination]

private theorem prepared_receiver_blank (w : ProbeSix.Placement.Named ps cut)
    (receiver : Preparation.destination w.val ≠ none) (x : DirectFactoryReg ps cut → Bool)
    (nz : preparedReflection ps cut x ≠ 0) : x (factoryInto ps cut (.inl (.inl (.inl w)))) = false := by
  let name : ProbeSix.Placement.FactoryProbe ps cut := .inl (.inl (.inl w))
  let y := x ∘ factoryInto ps cut
  rw [preparedReflection, lift_factory_state_value] at nz
  have active := (mul_ne_zero_iff.mp nz).1
  change ProbeSix.Placement.reflectedState ps cut _ y ≠ 0 at active
  rw [ProbeSix.Placement.reflected_state_at] at active
  have data := (mul_ne_zero_iff.mp active).1
  by_cases inside : name ∈ Set.range (ProbeSix.Placement.factoryEmbed ps cut)
  · obtain ⟨q|e, eq⟩ := inside
    swap
    · change (Sum.inr e : ProbeSix.Placement.FactoryProbe ps cut) = .inl (.inl (.inl w)) at eq
      cases eq
    have off : q ∉ Set.range (choiAddress ps cut) := by
      rintro ⟨⟨v,c⟩,rfl⟩
      have labels : choiName (siteId ps v) _ c = w.val := by
        exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq)))
      exact receiver (labels ▸ choi_name_no_receiver _ _ c)
    have raw := resourceProduct_clean ps cut codedFactoryAmplitude _ (mul_ne_zero_iff.mp data).1 off
    change y name = false
    rw [← eq]
    exact raw
  · have unused : (basis (fun _ : ProbeSix.Placement.FactoryUnused ps cut => false))
        (fun z => y z.val) ≠ 0 := (mul_ne_zero_iff.mp active).2
    change y name = false
    exact congrFun (vacuum_word _ unused) (⟨name,inside⟩ : ProbeSix.Placement.FactoryUnused ps cut)

/-- Detector preparation leaves all incoming copy slots and cubic work
untouched for any input satisfying their joint blankness condition. -/
theorem placed_six_route_preserves_blank (φ : Ket (DirectFactoryReg ps cut))
    (blank : ∀ y, φ y ≠ 0 → SixRoundBlank ps cut (y ∘ Sum.inl))
    (x : DirectFactoryReg ps cut → Bool) (nz : run (placedSixRoute ps cut) φ x ≠ 0) :
    SixRoundBlank ps cut (x ∘ Sum.inl) := by
  have use := placed_six_route_support ps cut
  have survives (q : DirectFactoryReg ps cut) (off : ¬ routeWire ps cut q)
      (clear : ∀ y, φ y ≠ 0 → y q = false) : x q = false :=
    run_preserves_bit q false _ (fun l hl g hg h => off (use l hl g hg q h)) _ clear x nz
  constructor
  · intro b p
    let w := sixRoundNamed ps cut ⟨b,.inr p⟩
    let q := factoryInto ps cut (.inl (.inl (.inl w)))
    change x q = false
    have receiver : Preparation.destination w.val ≠ none := by
      change Preparation.destination (sixPortName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) ≠ none
      unfold sixPortName
      rw [(Preparation.port_specs (innerCut ps cut b) (leftSites ps b) (rightSites ps b) _ p.2).2]
      exact Option.some_ne_none _
    apply survives q _ (fun y hy => (blank y hy).1 b p)
    rintro ⟨z,eq,h⟩
    have same := Sum.inl.inj ((factoryInto ps cut).injective eq)
    subst z
    exact receiver h.1
  · intro b w
    let q : DirectFactoryReg ps cut := .inl (.inr ⟨b,w⟩)
    change x q = false
    apply survives q _ (fun y hy => (blank y hy).2 b w)
    rintro ⟨z,eq,_⟩
    change (Sum.inl (.inr ⟨b,w⟩) : DirectFactoryReg ps cut) =
      .inl (.inl (ProbeSix.Placement.fromPhysical ps cut z)) at eq
    cases Sum.inl.inj eq

private theorem prepared_reflection_blank (x : DirectFactoryReg ps cut → Bool)
    (nz : preparedReflection ps cut x ≠ 0) : SixRoundBlank ps cut (x ∘ Sum.inl) := by
  constructor
  · intro b p
    let w := sixRoundNamed ps cut ⟨b,.inr p⟩
    have receiver : Preparation.destination w.val ≠ none := by
      change Preparation.destination (sixPortName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) ≠ none
      unfold sixPortName
      rw [(Preparation.port_specs (innerCut ps cut b) (leftSites ps b) (rightSites ps b) _ p.2).2]
      exact Option.some_ne_none _
    exact prepared_receiver_blank ps cut w receiver x nz
  · intro b w
    let q : DirectFactoryReg ps cut := .inl (.inr ⟨b,w⟩)
    apply prepared_outside_blank ps cut q _ x nz
    rintro ⟨(z|v),eq⟩
    · change (Sum.inl (.inl (ProbeSix.Placement.fromPhysical ps cut z)) : DirectFactoryReg ps cut) =
        .inl (.inr ⟨b,w⟩) at eq
      cases Sum.inl.inj eq
    · change (Sum.inr v : DirectFactoryReg ps cut) = .inl (.inr ⟨b,w⟩) at eq
      cases eq

theorem placed_six_route_blank (x : DirectFactoryReg ps cut → Bool)
    (nz : run (placedSixRoute ps cut) (preparedReflection ps cut) x ≠ 0) :
    SixRoundBlank ps cut (x ∘ Sum.inl) :=
  placed_six_route_preserves_blank ps cut (preparedReflection ps cut) (prepared_reflection_blank ps cut) x nz

private theorem read_not_initial {w : Wire} (h : Preparation.Adaptive.readWire w) :
    startBit w = false := by
  cases w <;> simp_all [Preparation.Adaptive.readWire, startBit]

private theorem six_round_read_name (b : PairIndex ps) (q : SixRoundBits ps cut b) :
    Preparation.Adaptive.readWire (sixRoundName ps cut b q) := by
  let k := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  cases q with
  | inl q =>
    change Preparation.Adaptive.readWire (sixName k ls rs q)
    rcases six_raw_cover k ls rs q with ⟨p,h⟩ | fresh
    · rw [← h]
      exact Preparation.Adaptive.named_read k ls rs (.inl p)
    · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp fresh
      obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨swap,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h <;> rw [h] <;> trivial
  | inr q =>
    obtain ⟨p,h⟩ := six_port_cover k ls rs q
    change Preparation.Adaptive.readWire (sixPortName k ls rs q)
    rw [← h]
    exact Preparation.Adaptive.named_read k ls rs (.inr p)

private theorem padded_cubic_support (undo : Bool) :
    Uses (paddedCubicClocks ps cut undo).program
      (Sum.elim (fun q => q ∈ Set.range (sixRoundAddresses ps cut)) (fun _ => False)) := by
  rw [pad_cubic_program, directSixRoundClocks, place_family_program]
  let R := SixRoundLocal ps cut
  let ids := roundIndices ps
  let batch := FamilyClocks.batch R (sixRoundLocalClocks ps cut undo) ids
  have localUse : Uses batch.program (fun _ => True) := fun _ _ _ _ _ _ => trivial
  have idle {W : Type} [DecidableEq W] : Uses ([] : Program W) (fun _ => False) :=
    fun _ h => (List.not_mem_nil h).elim
  apply Uses.parallel _ idle
  refine Uses.rename (localUse.parallel idle) (sixRoundLayout ps cut).toEmbedding ?_
  rintro (q|q) member
  · exact ⟨FamilyPreparation.index R ids q,rfl⟩
  · exact member.elim

private theorem direct_fixed_if_unused (q : DirectFactoryReg ps cut) (bit : Bool)
    (routeOff : ¬ routeWire ps cut q)
    (cubicOff : ¬ Sum.elim (fun z => z ∈ Set.range (sixRoundAddresses ps cut)) (fun _ => False) q)
    (φ : Ket (DirectFactoryReg ps cut)) (fixed : ∀ x, φ x ≠ 0 → x q = bit)
    (x : DirectFactoryReg ps cut → Bool)
    (nz : run (paddedCubicClocks ps cut false).program (run (placedSixRoute ps cut) φ) x ≠ 0) :
    x q = bit := by
  have before : ∀ y, run (placedSixRoute ps cut) φ y ≠ 0 → y q = bit :=
    run_preserves_bit q bit _ (fun l hl g hg h => routeOff (placed_six_route_support ps cut l hl g hg q h))
      φ fixed
  exact run_preserves_bit q bit _
    (fun l hl g hg h => cubicOff (padded_cubic_support ps cut false l hl g hg q h)) _ before x nz

/-- A named coordinate outside both gate supports retains the bit prepared
by the reflected factory. This includes stations of the routed compiler. -/
theorem direct_outside_named_preserve (w : ProbeSix.Placement.Named ps cut)
    (outsideRoute : ¬ routeName w.val)
    (outsideBlock : ∀ (b : PairIndex ps) (q : SixRoundBits ps cut b), sixRoundName ps cut b q ≠ w.val)
    (bit : Bool) (φ : Ket (DirectFactoryReg ps cut))
    (fixed : ∀ x, φ x ≠ 0 → x (factoryInto ps cut (.inl (.inl (.inl w)))) = bit)
    (x : DirectFactoryReg ps cut → Bool)
    (nz : run (paddedCubicClocks ps cut false).program (run (placedSixRoute ps cut) φ) x ≠ 0) :
    x (factoryInto ps cut (.inl (.inl (.inl w)))) = bit := by
  let p : ProbeSix.Placement.Physical ps cut := .inl (.inl w)
  let q := factoryInto ps cut (.inl p)
  apply direct_fixed_if_unused ps cut q bit _ _ φ fixed x nz
  · rintro ⟨z, hz, used⟩
    have eq : p = z := Sum.inl.inj ((factoryInto ps cut).injective hz)
    subst z
    exact outsideRoute used.2.2
  · change Sum.inl (ProbeSix.Placement.fromPhysical ps cut p) ∉ Set.range (sixRoundAddresses ps cut)
    rintro ⟨⟨b,z|z⟩, eq⟩
    · rw [six_round_addresses_named] at eq
      have same : sixRoundName ps cut b z = w.val := congrArg Subtype.val
        (Sum.inl.inj (Sum.inl.inj ((ProbeSix.Placement.fromPhysical ps cut).injective (Sum.inl.inj eq))))
      exact outsideBlock b z same
    · rw [six_round_addresses_private] at eq
      cases eq

/-- Padding outside both the original factory and the numbered cubic
addresses remains in its vacuum state after both preparation stages. -/
theorem direct_padding_blank (φ : Ket (ProbeSix.Placement.FactoryProbe ps cut))
    (q : ProbeSix.Placement.RoundResource ps cut)
    (unused : q ∉ Set.range (ProbeSix.Placement.fromPhysical ps cut))
    (x : DirectFactoryReg ps cut → Bool)
    (nz : run (paddedCubicClocks ps cut false).program
      (run (placedSixRoute ps cut) (liftFactoryState ps cut φ)) x ≠ 0) :
    x (.inl (.inl q)) = false := by
  let w : DirectFactoryReg ps cut := .inl (.inl q)
  have away : w ∉ Set.range (factoryInto ps cut) := by
    rintro ⟨v|c, eq⟩
    · exact unused ⟨v, Sum.inl.inj (Sum.inl.inj eq)⟩
    · change (Sum.inr c : DirectFactoryReg ps cut) = .inl (.inl q) at eq
      cases eq
  have cubic : (Sum.inl q : SixRoundReg ps cut) ∉ Set.range (sixRoundAddresses ps cut) := by
    rintro ⟨⟨b,p|p⟩, eq⟩
    · rw [six_round_addresses_named] at eq
      exact unused ⟨_, Sum.inl.inj eq⟩
    · rw [six_round_addresses_private] at eq
      cases eq
  have initial : ∀ y, liftFactoryState ps cut φ y ≠ 0 → y w = false := by
    intro y hy
    rw [lift_factory_state_value] at hy
    exact congrFun (vacuum_word _ (mul_ne_zero_iff.mp hy).2) (⟨w,away⟩ : FactoryPadding ps cut)
  exact direct_fixed_if_unused ps cut w false (fun ⟨v, eq, _⟩ => away ⟨.inl v,eq.symm⟩)
    cubic _ initial x nz

private theorem choi_name_not_initial (id : SiteId) (n : ℕ) (c : ChoiBits n) :
    startBit (choiName id n c) = false := by
  cases n with
  | zero => exact nomatch c
  | succ k =>
    rcases c with (a|a)|⟨m,j⟩
    · rfl
    · rfl
    · by_cases first : id.bank % 2 = 0 <;> simp [choiName, signName, first, startBit]

theorem initial_name_outside_choi (w : RoundLayout.Named ps cut) (initial : startBit w.val = true) :
    (Sum.inl w : Fresh ps cut) ∉ Set.range (choiAddress ps cut) := by
  rintro ⟨⟨v,c⟩,eq⟩
  have same : choiName (siteId ps v) _ c = w.val := congrArg Subtype.val (Sum.inl.inj eq)
  rw [← same, choi_name_not_initial] at initial
  cases initial

private theorem prepared_initial_blank (w : RoundLayout.Named ps cut) (initial : startBit w.val = true)
    (x : DirectFactoryReg ps cut → Bool) (nz : preparedReflection ps cut x ≠ 0) :
    x (factoryInto ps cut (.inl (ProbeSix.Placement.oldWire ps cut (.inl w)))) = false := by
  rw [preparedReflection, lift_factory_state_value] at nz
  have payload := (mul_ne_zero_iff.mp nz).1
  rw [ProbeSix.Placement.reflected_state_at] at payload
  have data := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp payload).1).1
  exact resourceProduct_clean ps cut codedFactoryAmplitude _ data (initial_name_outside_choi ps cut w initial)

/-- The detector route and cubic write preserve a fixed bit on any
numbered wire outside the Bell graph and its Fourier slots. -/
theorem direct_route_and_cubic_preserve (w : RoundLayout.Named ps cut)
    (outside : ¬ Preparation.Adaptive.readWire w.val) (bit : Bool) (φ : Ket (DirectFactoryReg ps cut))
    (fixed : ∀ x, φ x ≠ 0 → x (factoryInto ps cut (.inl (ProbeSix.Placement.oldWire ps cut (.inl w)))) = bit)
    (x : DirectFactoryReg ps cut → Bool)
    (nz : run (paddedCubicClocks ps cut false).program (run (placedSixRoute ps cut) φ) x ≠ 0) :
    x (factoryInto ps cut (.inl (ProbeSix.Placement.oldWire ps cut (.inl w)))) = bit := by
  let p := ProbeSix.Placement.oldWire ps cut (.inl w)
  let q := factoryInto ps cut (.inl p)
  have routeOff : ¬ routeWire ps cut q := by
    rintro ⟨z,hz,use⟩
    have eq : p = z := Sum.inl.inj ((factoryInto ps cut).injective hz)
    subst z
    exact outside use.2.1
  have cubicOff : ¬ Sum.elim (fun z => z ∈ Set.range (sixRoundAddresses ps cut)) (fun _ => False) q := by
    change Sum.inl (ProbeSix.Placement.fromPhysical ps cut p) ∉ Set.range (sixRoundAddresses ps cut)
    rintro ⟨⟨b,z|z⟩,eq⟩
    · rw [six_round_addresses_named] at eq
      have same : sixRoundName ps cut b z = w.val := congrArg Subtype.val
        (Sum.inl.inj (Sum.inl.inj ((ProbeSix.Placement.fromPhysical ps cut).injective (Sum.inl.inj eq))))
      exact outside (same ▸ six_round_read_name ps cut b z)
    · rw [six_round_addresses_private] at eq
      cases eq
  exact direct_fixed_if_unused ps cut q bit routeOff cubicOff φ fixed x nz

/-- The reflected factory, detector route and cubic write all leave the
later private and terminal Fourier targets at zero. -/
theorem direct_resource_initial_blank (w : RoundLayout.Named ps cut) (initial : startBit w.val = true)
    (x : DirectFactoryReg ps cut → Bool) (nz : run (paddedCubicClocks ps cut false).program
      (run (placedSixRoute ps cut) (preparedReflection ps cut)) x ≠ 0) :
    x (factoryInto ps cut (.inl (ProbeSix.Placement.oldWire ps cut (.inl w)))) = false :=
  direct_route_and_cubic_preserve ps cut w
    (fun h => Bool.false_ne_true ((read_not_initial h).symm.trans initial)) false _
    (prepared_initial_blank ps cut w initial) x nz

/-- Read a sampled Choi basis bit through both vacuum extensions. -/
theorem lifted_reflected_basis_bit (sample : Fresh ps cut → Bool) (w : Fresh ps cut)
    (x : DirectFactoryReg ps cut → Bool)
    (nz : liftFactoryState ps cut (ProbeSix.Placement.reflectedState ps cut
      (tensor (basis sample) (basis fun _ => false))) x ≠ 0) :
    x (factoryInto ps cut (.inl (ProbeSix.Placement.oldWire ps cut w))) = sample w := by
  rw [lift_factory_state_value] at nz
  have payload := (mul_ne_zero_iff.mp nz).1
  rw [ProbeSix.Placement.reflected_state_at] at payload
  have data : basis sample (x ∘ factoryInto ps cut ∘ .inl ∘ ProbeSix.Placement.oldWire ps cut) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp payload).1).1
  by_contra bad
  apply data
  have different : (x ∘ factoryInto ps cut ∘ .inl ∘ ProbeSix.Placement.oldWire ps cut) ≠ sample :=
    fun agree => bad (congrFun agree w)
  simp [basis, different]

/-- The basis column extends the occupied original word by zero on every
new numbered wire before the detector route. -/
theorem lifted_reflected_physical_basis_bit (sample : Fresh ps cut → Bool)
    (w : ProbeSix.Placement.Physical ps cut) (x : DirectFactoryReg ps cut → Bool)
    (nz : liftFactoryState ps cut (ProbeSix.Placement.reflectedState ps cut
      (tensor (basis sample) (basis fun _ => false))) x ≠ 0) :
    x (factoryInto ps cut (.inl w)) = Function.extend (ProbeSix.Placement.oldWire ps cut) sample (fun _ => false) w := by
  by_cases present : w ∈ Set.range (ProbeSix.Placement.oldWire ps cut)
  · obtain ⟨v,rfl⟩ := present
    rw [(ProbeSix.Placement.oldWire ps cut).injective.extend_apply]
    exact lifted_reflected_basis_bit ps cut sample v x nz
  · rw [Function.extend_apply' _ _ _ present]
    rw [lift_factory_state_value] at nz
    have active := (mul_ne_zero_iff.mp nz).1
    rw [ProbeSix.Placement.reflected_state_at] at active
    have free : (Sum.inl w : ProbeSix.Placement.FactoryProbe ps cut) ∉
        Set.range (ProbeSix.Placement.factoryEmbed ps cut) := by
      rintro ⟨v|v, eq⟩
      · exact present ⟨v, Sum.inl.inj eq⟩
      · cases eq
    exact congrFun (vacuum_word _ (mul_ne_zero_iff.mp active).2)
      (⟨.inl w,free⟩ : ProbeSix.Placement.FactoryUnused ps cut)

/-- The native route and reflected factory form the split on the actual
numbered register for all supported arities. -/
def nativeSixFactorySplit (arity : ∀ v : Site ps, (term ps v).length ≤ 10) :=
  directFactorySplit ps cut (placedSixRoute ps cut) (placed_six_route_clifford ps cut) arity
    (placed_six_route_blank ps cut)

end
end DepthReduction.Efficient.CubicPreparation
