module

public import DepthReduction.Efficient.Certified99Turn
public import DepthReduction.Efficient.SeedSpatialSplit
public import DepthReduction.SpreadReduction
public import DepthReduction.SpreadIncidence

/-! # Lifting spread and ordinary seeds into budget-23 `CliffordStep` chains

Composes:
1. the source encoder (`s.stage.toPass` with budget-23 Clifford factory split, or
   `OrdinaryFlagPass.pass` with `SeedSpatialSplit.ordinaryAt`),
2. the spatial seed (`Seed.Native.Spatial.pass` with `SeedSpatialSplit.spatialAtEntrance`), and
3. the zero-cost identity pass lifting `TerminalChain.Step` (`HadamardOnly` single-layer
   boundaries) into `CliffordStep`,

producing a `PreparedCliffordChain23` with degree-≤-4 sign banks, pure single-wire
Hadamard boundaries, and explicit polynomial bounds on both the bank count and
`Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum`. -/

@[expose] public section

namespace DepthReduction.Efficient.CliffordTurn

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open Pivots (NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)
open Relay.EntrancePrefill (EntranceClocks)

noncomputable section

set_option synthInstance.maxSize 4096

/-! ## Lifting `TerminalChain.Step` into `CliffordStep` -/

/-- A `CliffordStep` whose boundary is a single layer of single-qubit Hadamard gates. -/
def PureHadamardBoundary {W : Type} [DecidableEq W] (st : CliffordStep W) : Prop :=
  ∃ l : Layer W, st.boundary = [l] ∧ ∀ g ∈ l.gates, ∃ q : W, g = .H q

/-- Lift a list of `HadamardOnly` terminal steps into `CliffordStep`s. -/
def liftTerminalSteps {W : Type} [DecidableEq W] :
    (ss : List (TerminalChain.Step W)) → (∀ st ∈ ss, st.HadamardOnly) → List (CliffordStep W)
  | [], _ => []
  | st :: ss, h =>
    CliffordStep.ofTerminal st (h st (by simp)) ::
      liftTerminalSteps ss (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem liftTerminalSteps_length {W : Type} [DecidableEq W]
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly) :
    (liftTerminalSteps ss h).length = ss.length := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp [liftTerminalSteps, ih]

theorem liftTerminalSteps_banks {W : Type} [DecidableEq W]
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly) :
    (liftTerminalSteps ss h).map CliffordStep.bank = ss.map TerminalChain.Step.bank := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp [liftTerminalSteps, CliffordStep.ofTerminal, ih]

theorem liftTerminalSteps_bank_lengths {W : Type} [DecidableEq W]
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly) :
    ((liftTerminalSteps ss h).map fun st => st.bank.length).sum =
      (ss.map fun st => st.bank.length).sum := by
  have hmap : ((liftTerminalSteps ss h).map fun st => st.bank.length) =
      ((liftTerminalSteps ss h).map CliffordStep.bank).map List.length := by
    rw [List.map_map]; rfl
  have hmap' : (ss.map fun st => st.bank.length) =
      (ss.map TerminalChain.Step.bank).map List.length := by
    rw [List.map_map]; rfl
  rw [hmap, hmap', liftTerminalSteps_banks]

theorem liftTerminalSteps_execute {W : Type} [DecidableEq W]
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly) (ψ : Ket W) :
    CliffordChain.execute (liftTerminalSteps ss h) ψ = TerminalChain.execute ss ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change CliffordChain.execute (liftTerminalSteps ss _)
      (CliffordChain.action (CliffordStep.ofTerminal st _) ψ) =
      TerminalChain.execute ss (TerminalChain.action st ψ)
    rw [CliffordChain.ofTerminal_action, ih]

theorem liftTerminalSteps_degree {W : Type} [DecidableEq W] {d : ℕ}
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly)
    (hdeg : ∀ st ∈ ss, Bank.degreeLE st.bank d) :
    ∀ st ∈ liftTerminalSteps ss h, Bank.degreeLE st.bank d := by
  induction ss with
  | nil => intro st hst; cases hst
  | cons st₀ ss ih =>
    intro st hst
    simp only [liftTerminalSteps, List.mem_cons] at hst
    rcases hst with rfl | hst
    · exact hdeg st₀ (by simp)
    · exact ih _ (fun t ht => hdeg t (List.mem_cons_of_mem _ ht)) st hst

theorem liftTerminalSteps_pure_hadamard {W : Type} [DecidableEq W]
    (ss : List (TerminalChain.Step W)) (h : ∀ st ∈ ss, st.HadamardOnly) :
    ∀ st ∈ liftTerminalSteps ss h, PureHadamardBoundary st := by
  induction ss with
  | nil => intro st hst; cases hst
  | cons st₀ ss ih =>
    intro st hst
    simp only [liftTerminalSteps, List.mem_cons] at hst
    rcases hst with rfl | hst
    · exact ⟨st₀.boundary, rfl, h st₀ (by simp)⟩
    · exact ih _ st hst

/-- Zero-cost identity pass lifting `Paper.Composition.banks r ss` into
`CliffordChain.banks r (liftTerminalSteps ss h)`. -/
def liftTerminalPass (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (h : ∀ st ∈ ss, st.HadamardOnly) :
    Paper.Composition.Pass (Paper.Composition.banks r ss)
      (CliffordChain.banks r (liftTerminalSteps ss h)) where
  resource := ⟨Empty, inferInstance, inferInstance⟩
  layout := Equiv.sumEmpty r.Wire Empty
  prep := []
  before := []
  after := []
  transcript := Relay.vacuum Empty
  correct := by
    intro ψ
    have unpad (χ : Ket r.Wire) :
        relabel (Equiv.sumEmpty r.Wire Empty) (tensor χ (Relay.vacuum Empty)) = χ := by
      funext x
      have hvac : NativeBank.basis (fun _ : Empty => false)
          (fun e : Empty => x (Equiv.sumEmpty r.Wire Empty (.inr e))) = 1 := by
        simp [NativeBank.basis, funext_iff]
      simp only [relabel, tensor, Relay.vacuum, Function.comp_def, Equiv.sumEmpty_apply_inl, hvac,
        mul_one]
    change CliffordChain.execute (liftTerminalSteps ss h)
      (relabel (Equiv.sumEmpty r.Wire Empty) (tensor ψ (Relay.vacuum Empty))) =
      relabel (Equiv.sumEmpty r.Wire Empty)
        (tensor (TerminalChain.execute ss ψ) (Relay.vacuum Empty))
    rw [unpad, unpad, liftTerminalSteps_execute]
  unprep := []
  restores := rfl

theorem liftTerminalPass_cliffords (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (h : ∀ st ∈ ss, st.HadamardOnly) : (liftTerminalPass r ss h).cliffords :=
  ⟨by simp [liftTerminalPass, CliffordProgram], by simp [liftTerminalPass, CliffordProgram]⟩

def liftTerminalPass_factory (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (h : ∀ st ∈ ss, st.HadamardOnly) (budget : ℕ) :
    FactorySplit (Circuit.run (liftTerminalPass r ss h).prep
      (Relay.vacuum (liftTerminalPass r ss h).resource.Wire)) budget true where
  prepare := []
  finish := NamedClocks.idleClocks Empty 1
  startCleanup := NamedClocks.idleClocks Empty 1
  cleanup := []
  prep_depth := Nat.zero_le _
  cleanup_depth := Nat.zero_le _
  cleanup_clocks _ := ExitClocks.nil
  prepared := NamedClocks.idleClocks_exact _ _
  restored := NamedClocks.idleClocks_exact _ _

theorem liftTerminalPass_entrance (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (h : ∀ st ∈ ss, st.HadamardOnly) {budget : ℕ} (hb : 1 ≤ budget) :
    EntranceClocks budget (liftTerminalPass_factory r ss h budget).prepare :=
  EntranceClocks.nil hb

/-! ## Generic spatial-seed lifting into `PreparedCliffordChain23` -/

theorem spatial_seed_hadamard {k : ℕ} (q : Program (Fin k)) :
    ∀ st ∈ (Seed.Native.Spatial.roundState q).steps, st.HadamardOnly := by
  intro st hs
  change st ∈ (Seed.Native.Spatial.roundState q).chain.steps.map
    (retain (Seed.Native.Spatial.roundState q).spectators) at hs
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
  exact retain_hadamard _ orig ((Seed.Native.Spatial.roundState q).chain.steps_hadamard orig horig)

private theorem spatial_seed_degree_four {k : ℕ} (q : Program (Fin k)) :
    ∀ st ∈ (Seed.Native.Spatial.roundState q).steps, Bank.degreeLE st.bank 4 := by
  have bankDeg : ∀ b ∈ (Seed.Native.Spatial.roundState q).chain.banks, Bank.degreeLE b 4 := by
    intro b hb
    exact Seed.emit_degree 0 (fun _ => []) (q.map Seed.ofPhysical) (by simp [Bank.degreeLE]) b hb
  intro st hs t ht
  change st ∈ (Seed.Native.Spatial.roundState q).chain.steps.map
    (retain (Seed.Native.Spatial.roundState q).spectators) at hs
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
  obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp ht
  simpa only [List.length_map] using
    (Seed.Native.Spatial.roundState q).chain.steps_by_arity 4 bankDeg orig horig term hterm

/-- Lift any budget-23 source pass targeting `Seed.Native.Spatial.source q` into a
`PreparedCliffordChain23` with degree-≤-4 banks and pure single-wire Hadamard cuts. -/
theorem encoded_to_clifford_seed_23 {L F : Type} [Fintype L] [DecidableEq L]
    [Fintype F] [DecidableEq F] {k : ℕ}
    (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (Circuit.run encoded.prep (Relay.vacuum encoded.resource.Wire)) 23 true)
    (ent : EntranceClocks 23 factory.prepare) :
    let seed := Seed.Native.Spatial.roundState q
    let ss := liftTerminalSteps seed.steps (spatial_seed_hadamard q)
    Nonempty (PreparedCliffordChain23 label p seed.old ss) ∧
    (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
    (∀ st ∈ ss, PureHadamardBoundary st) ∧
    ss.length = q.length + 1 ∧
    Fintype.card seed.old.Wire = 15 * k * q.length + 3 * k ∧
    (ss.map fun st => st.bank.length).sum =
      ((Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).map List.length).sum := by
  intro seed ss
  obtain ⟨record, contract⟩ := Seed.Native.Spatial.native_contracts q
  let p2 := Seed.Native.Spatial.pass q record contract
  let p3 := liftTerminalPass seed.old seed.steps (spatial_seed_hadamard q)
  let c1 : Chain (flagged label p) (Seed.Native.Spatial.source q) := Chain.first encoded
  let c2 : Chain (flagged label p) seed.model := c1.snoc p2
  let c3 : Chain (flagged label p) (CliffordChain.banks seed.old ss) := c2.snoc p3
  let f2 := SeedSpatialSplit.spatialAtEntrance (budget := 23) (by decide) q record contract
  let f3 := liftTerminalPass_factory seed.old seed.steps (spatial_seed_hadamard q) 23
  let f12 := FactorySplit.appendPass c1.fold p2 factory f2
  let f123 := FactorySplit.appendPass c2.fold p3 f12 f3
  have e2 : EntranceClocks 23 f2.prepare :=
    SeedSpatialSplit.spatialAtEntrance_entrance_clocks (budget := 23) (by decide) q record contract
  have e3 : EntranceClocks 23 f3.prepare :=
    liftTerminalPass_entrance seed.old seed.steps (spatial_seed_hadamard q) (by decide)
  have e12 : EntranceClocks 23 f12.prepare :=
    appendPass_entrance_clocks_any c1.fold p2 factory f2 ent e2
  have e123 : EntranceClocks 23 f123.prepare :=
    appendPass_entrance_clocks_any c2.fold p3 f12 f3 e12 e3
  let bundle : PreparedCliffordChain23 label p seed.old ss :=
    { s := c3
      cliff := ⟨⟨cliff, Seed.Native.Spatial.pass_cliffords q record contract⟩,
        liftTerminalPass_cliffords seed.old seed.steps (spatial_seed_hadamard q)⟩
      factory := f123
      ent := e123 }
  refine ⟨⟨bundle⟩,
    liftTerminalSteps_degree seed.steps (spatial_seed_hadamard q) (spatial_seed_degree_four q),
    liftTerminalSteps_pure_hadamard seed.steps (spatial_seed_hadamard q), ?_, ?_, ?_⟩
  · rw [liftTerminalSteps_length]
    change (seed.chain.steps.map (retain seed.spectators)).length = q.length + 1
    rw [List.length_map, seed.chain.steps_length]
    change (Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).length = q.length + 1
    rw [Seed.emit_length, List.length_map]
  · exact (Fintype.card_congr (Seed.Native.Spatial.split q)).trans
      (Seed.Native.Spatial.register_width k q.length)
  · rw [liftTerminalSteps_bank_lengths]
    change (seed.steps.map fun st => st.bank.length).sum = seed.chain.sites
    simpa only [RoundState.steps, List.map_map, Function.comp_def, retain, List.length_map]
      using seed.chain.steps_sites

/-! ## Quantitative polynomial bounds for spread and ordinary seeds -/

private theorem seed_mass_bound {k b : ℕ} (q : Program (Fin k))
    (small : Seed.Native.Spread.Bound (b + 2) q) :
    15 * k * q.length + 3 * k +
      ((Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).map List.length).sum ≤
      200 * k * (q.length + 1) * (b + 2) := by
  obtain ⟨sites, _⟩ := Seed.Native.Spread.initial_bounds q b small
  have hD : 1 ≤ q.length + 1 := by omega
  calc
    _ ≤ 15 * k * q.length + 3 * k + (q.length * (2 * k * ((1 + 6 * (b + 2)) * 9)) + 12 * k) :=
      Nat.add_le_add_left sites _
    _ ≤ 15 * k * (q.length + 1) + 3 * (k * (q.length + 1)) +
        ((q.length + 1) * (2 * k * ((7 * (b + 2)) * 9)) + 12 * (k * (q.length + 1))) := by
      have hk := Nat.le_mul_of_pos_right k hD
      have hb : 1 + 6 * (b + 2) ≤ 7 * (b + 2) := by omega
      gcongr <;> omega
    _ = k * (q.length + 1) * (30 + 126 * (b + 2)) := by ring
    _ ≤ k * (q.length + 1) * (200 * (b + 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- Lift any bounded-spread source `s : Seed.Native.Spread.Source W b` into a
budget-23 `PreparedCliffordChain23` with degree-≤-4 banks, pure single-wire
Hadamard boundaries, and explicit polynomial bounds in `(W, b, s.tDepth)`. -/
theorem spread_to_clifford_seed {W b : ℕ} (s : Seed.Native.Spread.Source W b) :
    ∃ (r : Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23 OrdinaryFlag.label s.flatten r ss) ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
      (∀ st ∈ ss, PureHadamardBoundary st) ∧
      ss.length ≤ 100 * (s.tDepth + 1) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        20000000 * (W + 1) ^ 2 * (b + 2) ^ 2 * (s.tDepth + 1) ^ 2 := by
  let q := s.stage.numbered
  let f1 : FactorySplit (Circuit.run s.stage.toPass.prep
      (Relay.vacuum s.stage.toPass.resource.Wire)) 23 true :=
    SeedFactorySplit.clifford _ (SeedFactorySplit.spread_preparation_clifford s)
  have e1 : EntranceClocks 23 f1.prepare := EntranceClocks.nil (by decide)
  obtain ⟨bundle, hdeg, hhad, hlen, hcard, hsites⟩ :=
    encoded_to_clifford_seed_23 OrdinaryFlag.label s.flatten q
      s.stage.toPass s.stage.pass_cliffords f1 e1
  obtain ⟨_, time, width, _, _⟩ := s.physical_limits
  have hd : q.length + 1 ≤ 100 * (s.tDepth + 1) := by
    unfold depth Seed.Native.Spread.Source.clocks at time
    dsimp only [q]
    omega
  have hw : Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) ≤
      1000 * (W + 1) ^ 2 * (s.tDepth + 1) * (b + 2) := by
    apply width.trans
    unfold Seed.Native.Spread.Source.wires Seed.Native.Spread.Source.widthPerClifford
    let size := (W + 1) ^ 2 * (b + 2)
    have hn : W ≤ (W + 1) ^ 2 := by nlinarith
    have hscale : (W + 1) ^ 2 ≤ size := Nat.le_mul_of_pos_right _ (by omega)
    have hBig := hn.trans hscale
    have hOne : 1 ≤ size := by
      simpa using Nat.mul_le_mul (Nat.one_le_pow 2 (W + 1) (by omega)) (show 1 ≤ b + 2 by omega)
    have hb : 2 * W * b ≤ 2 * size := by
      rw [show 2 * size = 2 * (W + 1) ^ 2 * (b + 2) by simp [size, mul_assoc]]
      gcongr; omega
    have hBase : 69 * (2 * W) + 86 * (2 * W) ^ 2 ≤ 482 * (W + 1) ^ 2 := by nlinarith
    have hCliff : 69 * (2 * W) + 86 * (2 * W) ^ 2 + 2 * W * b ≤ 484 * size := by
      calc
        _ ≤ 482 * size + 2 * size := Nat.add_le_add (hBase.trans (Nat.mul_le_mul_left _ hscale)) hb
        _ = _ := by rw [← Nat.add_mul]
    have hD : 1 ≤ s.tDepth + 1 := by omega
    calc
      _ ≤ 2 * ((2 * W + 1) + (s.tDepth + 1) * (484 * size) + s.tDepth * W) := by gcongr
      _ ≤ 2 * (3 * size + (s.tDepth + 1) * (484 * size) + (s.tDepth + 1) * size) := by
        gcongr <;> omega
      _ ≤ 1000 * size * (s.tDepth + 1) := by
        have hconst := Nat.le_mul_of_pos_right (3 * size) hD
        nlinarith only [hconst, Nat.zero_le (size * (s.tDepth + 1))]
      _ = _ := by dsimp only [size]; ac_rfl
  refine ⟨_, _, bundle, hdeg, hhad, hlen.le.trans hd, ?_⟩
  rw [hcard, hsites]
  have hMass := seed_mass_bound q (s.stage.numbered_support (s.resources).2.2.2)
  calc
    _ ≤ 200 * Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) * (q.length + 1) * (b + 2) := hMass
    _ ≤ 200 * (1000 * (W + 1) ^ 2 * (s.tDepth + 1) * (b + 2)) * (100 * (s.tDepth + 1)) * (b + 2) := by
      gcongr
    _ = 20000000 * (W + 1) ^ 2 * (b + 2) ^ 2 * (s.tDepth + 1) ^ 2 := by ring

/-- Specialization to full-spread sources `s : Seed.Native.Spread.Source W (2 * W)`
(any arbitrary Clifford stage on `W` logical wires has symplectic spread `≤ 2 * W`),
giving a tighter cubic-in-`W` wire + site bound
`40000000 * (W + 1) ^ 3 * (s.tDepth + 1) ^ 2` and `ss.length ≤ 100 * (s.tDepth + 1)`. -/
theorem spread_full_to_clifford_seed {W : ℕ} (s : Seed.Native.Spread.Source W (2 * W)) :
    ∃ (r : Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23 OrdinaryFlag.label s.flatten r ss) ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
      (∀ st ∈ ss, PureHadamardBoundary st) ∧
      ss.length ≤ 100 * (s.tDepth + 1) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        40000000 * (W + 1) ^ 3 * (s.tDepth + 1) ^ 2 := by
  let q := s.stage.numbered
  let f1 : FactorySplit (Circuit.run s.stage.toPass.prep
      (Relay.vacuum s.stage.toPass.resource.Wire)) 23 true :=
    SeedFactorySplit.clifford _ (SeedFactorySplit.spread_preparation_clifford s)
  have e1 : EntranceClocks 23 f1.prepare := EntranceClocks.nil (by decide)
  obtain ⟨bundle, hdeg, hhad, hlen, hcard, hsites⟩ :=
    encoded_to_clifford_seed_23 OrdinaryFlag.label s.flatten q
      s.stage.toPass s.stage.pass_cliffords f1 e1
  obtain ⟨_, time, width, _, _⟩ := s.physical_limits
  have hd : q.length + 1 ≤ 100 * (s.tDepth + 1) := by
    unfold depth Seed.Native.Spread.Source.clocks at time
    dsimp only [q]
    omega
  have hw : Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) ≤
      1000 * (W + 1) ^ 2 * (s.tDepth + 1) := by
    apply width.trans
    unfold Seed.Native.Spread.Source.wires Seed.Native.Spread.Source.widthPerClifford
    let sq := (W + 1) ^ 2
    have hW : W ≤ sq := by dsimp [sq]; nlinarith
    have h1 : 1 ≤ sq := Nat.one_le_pow 2 (W + 1) (by omega)
    have hCliff : 69 * (2 * W) + 86 * (2 * W) ^ 2 + 2 * W * (2 * W) ≤ 486 * sq := by
      dsimp [sq]; nlinarith
    have hD : 1 ≤ s.tDepth + 1 := by omega
    calc
      _ ≤ 2 * ((2 * W + 1) + (s.tDepth + 1) * (486 * sq) + s.tDepth * W) := by gcongr
      _ ≤ 2 * (3 * sq + (s.tDepth + 1) * (486 * sq) + (s.tDepth + 1) * sq) := by
        gcongr <;> omega
      _ ≤ 1000 * sq * (s.tDepth + 1) := by
        have hconst := Nat.le_mul_of_pos_right (3 * sq) hD
        nlinarith only [hconst, Nat.zero_le (sq * (s.tDepth + 1))]
      _ = _ := by dsimp [sq]
  refine ⟨_, _, bundle, hdeg, hhad, hlen.le.trans hd, ?_⟩
  rw [hcard, hsites]
  have hMass := seed_mass_bound q (s.stage.numbered_support (s.resources).2.2.2)
  calc
    _ ≤ 200 * Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) *
          (q.length + 1) * (2 * W + 2) := hMass
    _ ≤ 200 * (1000 * (W + 1) ^ 2 * (s.tDepth + 1)) * (100 * (s.tDepth + 1)) * (2 * (W + 1)) := by
      have h2w : 2 * W + 2 = 2 * (W + 1) := by omega
      rw [h2w]
      gcongr
    _ = 40000000 * (W + 1) ^ 3 * (s.tDepth + 1) ^ 2 := by ring

/-- Lift any bounded-arity ordinary circuit `p : Program (Fin n)` into a budget-23
`PreparedCliffordChain23` with degree-≤-4 banks and pure single-wire Hadamard cuts. -/
theorem ordinary_to_clifford_seed {n : ℕ} (p : Program (Fin n))
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ∃ (r : Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23 OrdinaryFlag.label p r ss) ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
      (∀ st ∈ ss, PureHadamardBoundary st) ∧
      ss.length ≤ 100 * (p.length + 1) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        160000 * (n + 1) * (p.length + 1) := by
  let q := OrdinaryFlag.program p
  let f1 := SeedSpatialSplit.ordinaryAt (budget := 23) (by decide) p
  have e1 : EntranceClocks 23 f1.prepare :=
    SeedSpatialSplit.ordinaryAt_entrance_clocks (budget := 23) (by decide) p
  obtain ⟨bundle, hdeg, hhad, hlen, hcard, hsites⟩ :=
    encoded_to_clifford_seed_23 OrdinaryFlag.label p q
      (OrdinaryFlagPass.pass p) (OrdinaryFlagPass.cliffords p) f1 e1
  have small : Seed.Native.Spread.Bound 2 q := by
    intro l hl g hg
    have ordinary := OrdinaryFlag.program_ordinary p h l hl g hg
    cases g with
    | H a | S a | T a => simp [Gate.support]
    | cnot c t ne => simp [Gate.support, ne]
    | fanout c qs ne => exact ordinary.elim
  have hd : q.length + 1 ≤ 100 * (p.length + 1) := by
    have hDepth := OrdinaryFlag.program_depth p
    unfold depth at hDepth
    dsimp only [q]
    omega
  have hw : Fintype.card (OrdinaryFlag.Ambient n) ≤ 4 * (n + 1) := by
    rw [OrdinaryFlag.ambient_width]
    omega
  refine ⟨_, _, bundle, hdeg, hhad, hlen.le.trans hd, ?_⟩
  rw [hcard, hsites]
  have hMass := seed_mass_bound (b := 0) q small
  calc
    _ ≤ 200 * Fintype.card (OrdinaryFlag.Ambient n) * (q.length + 1) * 2 := hMass
    _ ≤ 200 * (4 * (n + 1)) * (100 * (p.length + 1)) * 2 := by gcongr
    _ = 160000 * (n + 1) * (p.length + 1) := by ring

end
end DepthReduction.Efficient.CliffordTurn
