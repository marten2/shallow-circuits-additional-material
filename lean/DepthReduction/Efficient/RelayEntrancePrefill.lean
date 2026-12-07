module

public import DepthReduction.Efficient.DirectSixFactorySplit
public import DepthReduction.Efficient.RelayCleanupPrefix
public import DepthReduction.Efficient.SeedFactorySplit
public import DepthReduction.Efficient.TerminalFactoryTiming

/-! # Entrance prefill and reversed relay boundary (Cut 1)

Absorbs the first relay's Bell CNOT layer into the last three clocks of
factory preparation whenever the Choi preparation finishes at least three
clocks earlier, saving one layer at zero width overhead.
-/

@[expose] public section

namespace DepthReduction.Efficient.Relay.RailDelay

open Circuit

noncomputable section

variable {A : Type} [DecidableEq A]

theorem copyWord_involutive (selected : Finset A) : Function.Involutive (copyWord selected) := by
  intro v
  funext q
  cases q with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ selected <;> simp [copyWord, hi]

theorem copy_twice (selected : Finset A) (ψ : Ket (A ⊕ A)) :
    run [copyLayer selected, copyLayer selected] ψ = ψ := by
  funext v
  simp only [run_cons, run_nil, copy_action, Function.comp_apply]
  rw [copyWord_involutive]

/-- Time-reversal of `RailDelay.delay`: move a Bell CNOT layer backward past a
clock of diagonal gates and fanouts, extending fanouts onto the partner rails. -/
theorem advance (selected : Finset A) (clock : Layer A) (h : ∀ g ∈ clock.gates, CanDelay selected g)
    (ψ : Ket (A ⊕ A)) :
    run [clock.rename Function.Embedding.inl, copyLayer selected] ψ =
      run [copyLayer selected, layer selected clock] ψ := by
  let φ := run [copyLayer selected] ψ
  have rev : run [copyLayer selected] φ = ψ := copy_twice selected ψ
  have moved := delay selected clock h φ
  have step := congrArg (run [copyLayer selected]) moved
  have lhs_eq : run [copyLayer selected] (run [copyLayer selected, clock.rename Function.Embedding.inl] φ) =
      run [clock.rename Function.Embedding.inl, copyLayer selected] ψ := by
    change run [copyLayer selected] (run [clock.rename Function.Embedding.inl] (run [copyLayer selected] φ)) = _
    rw [rev]
    rfl
  have rhs_eq : run [copyLayer selected] (run [layer selected clock, copyLayer selected] φ) =
      run [copyLayer selected, layer selected clock] ψ := by
    change run [copyLayer selected, copyLayer selected] (run [layer selected clock] φ) = _
    rw [copy_twice]
    rfl
  rw [← lhs_eq, ← rhs_eq]
  exact step

theorem advance_placed {W : Type} [Fintype W] [DecidableEq W]
    (e : (A ⊕ A) ↪ W) (selected : Finset A) (clock : Layer A)
    (h : ∀ g ∈ clock.gates, CanDelay selected g) (ψ : Ket W) :
    run (([clock.rename Function.Embedding.inl, copyLayer selected]).map (Layer.rename e)) ψ =
      run (([copyLayer selected, layer selected clock]).map (Layer.rename e)) ψ :=
  run_renamed_eq e _ _ (advance selected clock h) ψ

end
end DepthReduction.Efficient.Relay.RailDelay

namespace DepthReduction.Efficient.Relay.EntrancePrefill

open Circuit Circuit.NativeBank Seed Seed.Native
open DepthReduction.Efficient.Factory.Schedule (mergeHead merge_head_run)
open DepthReduction.Efficient.Factory.Schedule.TreeClock (tick ClockAt PhaseAt downLevel down_clock_at)
open DepthReduction.Efficient.Relay.ExitPrefill (CleanupPrefix)

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-! ## Entrance clock condition at a given preparation budget -/

section EntranceClocks

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- Exact time-reverse of `ExitClocks` at a preparation budget `n`:
the last clock (`n - 1`) is pure T (or idle), the preceding clock (`n - 2`)
places no Hadamard on those T wires, and clock `n - 3` is disjoint from them. -/
structure EntranceClocks (n : ℕ) (p : Program A) : Prop where
  lastT : ∀ g ∈ (tick p (n - 1)).gates, ∃ q, g = Gate.T q
  prevHClear : ∀ g ∈ (tick p (n - 1)).gates, ∀ q, Gate.H q ∈ (tick p (n - 2)).gates → q ∉ g.support
  prevTwoClear : ∀ g ∈ (tick p (n - 1)).gates, ∀ h ∈ (tick p (n - 3)).gates, Disjoint g.support h.support

theorem tick_eq_getD (p : Program A) (i : ℕ) : tick p i = p[i]?.getD idle := by
  rw [tick, List.headD_eq_getD]
  change ((p.drop i)[0]?).getD idle = _
  rw [List.getElem?_drop, Nat.add_zero]

theorem tick_of_le (p : Program A) {i : ℕ} (hi : p.length ≤ i) : tick p i = idle := by
  rw [tick_eq_getD, List.getElem?_eq_none hi]
  rfl

theorem tick_parallel (p : Program A) (q : Program B) (i : ℕ) :
    tick (parallel p q) i = parallelLayer (tick p i) (tick q i) := by
  simp only [tick, Factory.Schedule.drop_parallel]
  cases p.drop i <;> cases q.drop i <;> rfl

theorem tick_padRight (p : Program A) (k i : ℕ) :
    tick (p ++ List.replicate k idle) i = tick p i := by
  rw [tick_eq_getD, tick_eq_getD]
  by_cases hi : i < p.length
  · rw [List.getElem?_append_left hi]
  · have hle : p.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none hle, List.getElem?_append_right hle]
    by_cases hk : i - p.length < k
    · rw [List.getElem?_replicate]
      simp [hk]
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem run_padRight (p : Program A) (k : ℕ) (ψ : Ket A) :
    run (p ++ List.replicate k idle) ψ = run p ψ := by
  rw [run_append]
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, run_cons]
    exact ih ψ

/-- Any program strictly shorter than the budget ends with an idle tick at `n - 1`. -/
theorem EntranceClocks.of_depth_lt {n : ℕ} {p : Program A} (hn : 1 ≤ n) (h : depth p < n) :
    EntranceClocks n p := by
  have hIdle : tick p (n - 1) = idle := tick_of_le p (by unfold depth at h; omega)
  constructor <;> simp [hIdle, idle]

theorem EntranceClocks.nil {n : ℕ} (hn : 1 ≤ n) : EntranceClocks n ([] : Program A) :=
  EntranceClocks.of_depth_lt hn (by change 0 < n; omega)

theorem EntranceClocks.weaken {n m : ℕ} {p : Program A} (hm : 1 ≤ m)
    (hd : depth p ≤ n) (hle : n ≤ m) (hc : EntranceClocks n p) : EntranceClocks m p := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hc
  · exact EntranceClocks.of_depth_lt hm (lt_of_le_of_lt hd hlt)

theorem EntranceClocks.padRight {n : ℕ} {p : Program A} (hc : EntranceClocks n p) (k : ℕ) :
    EntranceClocks n (p ++ List.replicate k idle) := by
  constructor
  · simpa only [tick_padRight] using hc.lastT
  · simpa only [tick_padRight] using hc.prevHClear
  · simpa only [tick_padRight] using hc.prevTwoClear

private theorem renamed_hadamard (e : A ↪ B) (q : B) (g : Gate A) (eq : g.rename e = Gate.H q) :
    ∃ a, g = Gate.H a ∧ e a = q := by
  cases g <;> simp [Gate.rename] at eq
  exact ⟨_, rfl, eq⟩

theorem EntranceClocks.rename {n : ℕ} {p : Program A} (h : EntranceClocks n p) (e : A ↪ B) :
    EntranceClocks n (p.map (Layer.rename e)) := by
  have mapped (i : ℕ) : tick (p.map (Layer.rename e)) i = (tick p i).rename e := by
    rw [tick_eq_getD, tick_eq_getD, List.getElem?_map]
    cases p[i]? <;> rfl
  constructor
  · rw [mapped]
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q, rfl⟩ := h.lastT f hf
    exact ⟨e q, rfl⟩
  · rw [mapped, mapped]
    intro g hg q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨g₀, hg₀, equality⟩ := List.mem_map.mp hq
    obtain ⟨a, rfl, rfl⟩ := renamed_hadamard e q g₀ equality
    rw [Gate.support_rename, Finset.mem_map']
    exact h.prevHClear f hf a hg₀
  · rw [mapped, mapped]
    intro g hg f hf
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    simpa only [Gate.support_rename, Finset.disjoint_map] using h.prevTwoClear g₀ hg₀ f₀ hf₀

theorem EntranceClocks.parallel {n : ℕ} {p : Program A} {q : Program B}
    (hp : EntranceClocks n p) (hq : EntranceClocks n q) : EntranceClocks n (Circuit.parallel p q) := by
  let l : A ↪ A ⊕ B := Function.Embedding.inl
  let r : B ↪ A ⊕ B := Function.Embedding.inr
  have split (i : ℕ) : (tick (Circuit.parallel p q) i).gates =
      (tick p i).gates.map (Gate.rename l) ++ (tick q i).gates.map (Gate.rename r) := by
    rw [tick_parallel]
    rfl
  constructor
  · intro g hg
    rw [split] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      obtain ⟨v, rfl⟩ := hp.lastT f hf
      exact ⟨.inl v, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      obtain ⟨v, rfl⟩ := hq.lastT f hf
      exact ⟨.inr v, rfl⟩
  · intro g hg w hw
    rw [split] at hg hw
    rcases List.mem_append.mp hg with hg | hg <;> rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀, hf₀, eq⟩ := List.mem_map.mp hw
      obtain ⟨a, rfl, rfl⟩ := renamed_hadamard l w f₀ eq
      rw [Gate.support_rename, Finset.mem_map']
      exact hp.prevHClear g₀ hg₀ a hf₀
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀, hf₀, eq⟩ := List.mem_map.mp hw
      obtain ⟨a, rfl, rfl⟩ := renamed_hadamard r w f₀ eq
      rw [Gate.support_rename, Finset.mem_map]
      rintro ⟨b, _, equal⟩
      cases equal
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀, hf₀, eq⟩ := List.mem_map.mp hw
      obtain ⟨a, rfl, rfl⟩ := renamed_hadamard l w f₀ eq
      rw [Gate.support_rename, Finset.mem_map]
      rintro ⟨b, _, equal⟩
      cases equal
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀, hf₀, eq⟩ := List.mem_map.mp hw
      obtain ⟨a, rfl, rfl⟩ := renamed_hadamard r w f₀ eq
      rw [Gate.support_rename, Finset.mem_map']
      exact hq.prevHClear g₀ hg₀ a hf₀
  · intro g hg f hf
    rw [split] at hg hf
    rcases List.mem_append.mp hg with hg | hg <;> rcases List.mem_append.mp hf with hf | hf <;>
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg <;> obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    · simpa only [Gate.support_rename, Finset.disjoint_map] using hp.prevTwoClear g₀ hg₀ f₀ hf₀
    · simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, e⟩
      cases e
    · simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, e⟩
      cases e
    · simpa only [Gate.support_rename, Finset.disjoint_map] using hq.prevTwoClear g₀ hg₀ f₀ hf₀

theorem EntranceClocks.together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ i ∈ is, EntranceClocks n (p i)) :
    EntranceClocks n (FamilyPreparation.runTogether W p is) := by
  induction is with
  | nil => exact EntranceClocks.nil hn
  | cons i is ih =>
    exact (h i (by simp)).parallel (ih fun j hj => h j (by simp [hj]))

end EntranceClocks

/-! ## Concrete entrance-clock proofs for all factory components at budget 35 -/

section ConcreteFactories

open Factory Factory.Schedule Factory.TemporaryAnd
open Pairing RoundLayout
open OccurrenceGraph (Site term)

local instance relayChoiEq (k : ℕ) : DecidableEq (ChoiBits (k + 1)) :=
  DepthReduction.Catalyst.SignResource.physicalEq k

private theorem tick_append_right {A : Type} [DecidableEq A] (p q : Program A) (i : ℕ)
    (h : p.length ≤ i) : tick (p ++ q) i = tick q (i - p.length) := by
  simp only [tick, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem tick_take_lt {A : Type} [DecidableEq A] (p : Program A) {len i : ℕ} (hi : i < len) :
    tick (p.take len) i = tick p i := by
  rw [tick_eq_getD, tick_eq_getD, List.getElem?_take_of_lt hi]

/-- Any height-five `leadingWithCenter` with `depth center ≤ 5` satisfies
`EntranceClocks 35`: if shorter than 35 it ends with idle; if equal to 35,
its last three clocks are `down` ticks 10 (H on level 3), 11 (fanout on level 3),
and 12 (T on level 4). -/
theorem entrance_clocks_leadingWithCenter {X : Type} [Fintype X] [DecidableEq X]
    (seed : Layer X) (ps ws : Rows.Polys X) (center : Program (Rows.Work ps ws))
    (hc : depth center ≤ 5) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    EntranceClocks 35 (LeafFusion.leadingWithCenter seed ps ws center) := by
  let p := LeafFusion.leadingWithCenter seed ps ws center
  by_cases short : depth p < 35
  · exact EntranceClocks.of_depth_lt (by decide) short
  · have hle : depth p ≤ 35 := LeafFusion.leading_with_center_depth seed ps ws center hc h
    have hEq : depth p = 35 := by omega
    let init := (LeafFusion.initializeWith seed (ps ++ ws)).take 2
    let bank := LeafFusion.completeBank (ps ++ ws)
    let tail := (down ([] : Trees X) (ps ++ ws)).take 13
    have hInit : init.length ≤ 2 := by simp [init]
    have hBank : bank.length ≤ 15 := LeafFusion.complete_bank_depth (ps ++ ws) 5 (by decide) h
    have hCenter : center.length ≤ 5 := hc
    have hTail : tail.length ≤ 13 := by simp [tail]
    have hTotal : p.length = init.length + (bank.length + center.length + tail.length) := by
      have parLen : (parallel ([] : Program X) (bank ++ center ++ tail)).length =
          (bank ++ center ++ tail).length := by
        simpa [depth] using parallel_depth ([] : Program X) (bank ++ center ++ tail)
      change (init ++ parallel ([] : Program X) (bank ++ center ++ tail)).length = _
      rw [List.length_append, parLen, List.length_append, List.length_append]
    have eqInit : init.length = 2 := by unfold depth at hEq; omega
    have eqBank : bank.length = 15 := by unfold depth at hEq; omega
    have eqCenter : center.length = 5 := by unfold depth at hEq; omega
    have eqTail : tail.length = 13 := by unfold depth at hEq; omega
    have tickAt (j : ℕ) (hj : j < 13) :
        tick p (22 + j) = parallelLayer (idle : Layer X)
          (tick (down ([] : Trees X) (ps ++ ws)) j) := by
      change tick (init ++ parallel ([] : Program X) (bank ++ center ++ tail)) (22 + j) = _
      rw [tick_append_right _ _ _ (by omega), eqInit, tick_parallel]
      have hIdle : tick ([] : Program X) (22 + j - 2) = idle := by simp [tick]
      rw [hIdle, List.append_assoc, tick_append_right _ _ _ (by omega), eqBank,
        tick_append_right _ _ _ (by omega), eqCenter]
      have idx : 22 + j - 2 - 15 - 5 = j := by omega
      rw [idx]
      exact congrArg (parallelLayer (idle : Layer X)) (tick_take_lt _ hj)
    have c10 := down_clock_at ([] : Trees X) (ps ++ ws) 3 1
    have c11 := down_clock_at ([] : Trees X) (ps ++ ws) 3 2
    have c12 := down_clock_at ([] : Trees X) (ps ++ ws) 4 0
    have t32 : tick p (35 - 3) = parallelLayer (idle : Layer X)
        (tick (down ([] : Trees X) (ps ++ ws)) 10) := tickAt 10 (by decide)
    have t33 : tick p (35 - 2) = parallelLayer (idle : Layer X)
        (tick (down ([] : Trees X) (ps ++ ws)) 11) := tickAt 11 (by decide)
    have t34 : tick p (35 - 1) = parallelLayer (idle : Layer X)
        (tick (down ([] : Trees X) (ps ++ ws)) 12) := tickAt 12 (by decide)
    have gatesRight (l : Layer (Rows.Work ps ws)) :
        (parallelLayer (idle : Layer X) l).gates = l.gates.map (Gate.rename Function.Embedding.inr) := by
      simp [parallelLayer, idle, Layer.rename]
    constructor
    · intro g hg
      rw [t34, gatesRight] at hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      have hf' := c12 f hf
      cases f <;> simp [PhaseAt] at hf'
      exact ⟨_, rfl⟩
    · intro g hg q hq
      rw [t33, gatesRight] at hq
      obtain ⟨f, hf, eq⟩ := List.mem_map.mp hq
      obtain ⟨a, rfl, rfl⟩ := renamed_hadamard Function.Embedding.inr q f eq
      have bad := c11 (.H a) hf
      simp [PhaseAt] at bad
    · intro g hg h hh
      rw [t34, gatesRight] at hg
      rw [t32, gatesRight] at hh
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
      have tg := c12 g₀ hg₀
      have th := c10 h₀ hh₀
      cases g₀ <;> cases h₀ <;> simp [PhaseAt] at tg th
      simp only [Gate.support_rename, Finset.disjoint_map]
      exact Finset.disjoint_left.mpr fun w hw hw' => by
        simp only [Gate.support, Finset.mem_singleton] at hw hw'
        rw [← hw] at tg
        rw [← hw'] at th
        exact (by decide : (4 : ℕ) ≠ 3) (Option.some.inj (tg.symm.trans th))

theorem entrance_clocks_positivePrefix (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    EntranceClocks 35 (Rows.CodedPlacement.WithPhases.SharedTail.positivePrefix k) := by
  unfold Rows.CodedPlacement.WithPhases.SharedTail.positivePrefix
    Rows.CodedPlacement.WithPhases.placeRows
    Rows.CodedPlacement.WithPhases.SharedTail.maskedLeading
  exact ((entrance_clocks_leadingWithCenter _ _ _ _
    (Rows.CodedPlacement.WithPhases.SharedTail.masked_center_depth _ _ _)
    (Rows.CodedPlacement.WithPhases.negative_height k lo hi)).parallel
    (EntranceClocks.nil (by decide))).rename _

theorem entrance_clocks_fiveLevelPlace (k : ℕ) (lo : 3 ≤ k + 3) (hi : k + 3 ≤ 10) :
    EntranceClocks 35 (fiveLevelPlace k (Rows.CodedPlacement.WithPhases.SharedTail.positivePrefix (k + 3))) := by
  unfold fiveLevelPlace Factory.Placement.program
  exact (((entrance_clocks_positivePrefix (k + 3) lo hi).parallel
    (EntranceClocks.nil (by decide))).rename _).rename _

theorem entrance_clocks_siteLeading (n : ℕ) (hn : n ≤ 10) :
    EntranceClocks 35 (siteLeading n) := by
  match n with
  | 0 =>
    exact EntranceClocks.of_depth_lt (by decide) (by decide)
  | 1 =>
    rw [siteLeading]
    have hd : depth (smallLeading 0) ≤ 24 := by
      unfold smallLeading smallPlace
      simpa only [depth, List.length_map] using
        Factory.SmallPaper.placed_prefix_depth (smallInto 0) (by decide)
    exact EntranceClocks.of_depth_lt (by decide) (by omega)
  | 2 =>
    rw [siteLeading]
    have hd : depth (smallLeading 1) ≤ 24 := by
      unfold smallLeading smallPlace
      simpa only [depth, List.length_map] using
        Factory.SmallPaper.placed_prefix_depth (smallInto 1) (by decide)
    exact EntranceClocks.of_depth_lt (by decide) (by omega)
  | k + 3 =>
    rw [siteLeading, ite_eq_left hn]
    exact entrance_clocks_fiveLevelPlace k (by omega) hn

theorem entrance_clocks_fiveLevelReflected {A : Type} [DecidableEq A]
    (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)
    (arity : ∀ v : Site ps, (term ps v).length ≤ 10) :
    EntranceClocks 35 (fiveLevelReflected.placedPrefix ps cut) := by
  classical
  unfold FactorySplit.placedPrefix factoryStage FamilyPreparation.program
  exact ((EntranceClocks.together (FactorySite ps ConjugateExtra)
    (fun v => siteLeading (term ps v).length) (siteIndices ps) (by decide)
    (fun v _ => entrance_clocks_siteLeading _ (arity v))).parallel
    (EntranceClocks.nil (by decide))).rename _

theorem entrance_clocks_directFactoryPrefix {A : Type} [DecidableEq A]
    (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)
    (arity : ∀ v : Site ps, (term ps v).length ≤ 10) :
    EntranceClocks 35 (CubicPreparation.directFactoryPrefix ps cut) := by
  unfold CubicPreparation.directFactoryPrefix CubicPreparation.liftFactory
    ProbeSix.Placement.reflectedBody
  exact ((((entrance_clocks_fiveLevelReflected ps cut arity).parallel
    (EntranceClocks.nil (by decide))).rename _).parallel
    (EntranceClocks.nil (by decide))).rename _

theorem entrance_clocks_seed_ordinary {n : ℕ} (p : Program (Fin n)) :
    EntranceClocks 35 (SeedFactorySplit.ordinary p).prepare :=
  EntranceClocks.of_depth_lt (by decide) (by
    change depth ([] : Program (Paper.Composition.OrdinaryFlagPass.pass p).resource.Wire) < 35
    simp [depth])

theorem entrance_clocks_seed_spread {n b : ℕ} (s : Seed.Native.Spread.Source n b) :
    EntranceClocks 35 (SeedFactorySplit.spread s).prepare :=
  EntranceClocks.of_depth_lt (by decide) (by
    change depth ([] : Program s.stage.toPass.resource.Wire) < 35
    simp [depth])

theorem entrance_clocks_seed_spatial {n : ℕ} (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    EntranceClocks 35 (SeedFactorySplit.spatial p record contract).prepare := by
  have hd : depth (SeedFactorySplit.spatial p record contract).prepare ≤ 7 :=
    Seed.Native.Spatial.pass_depth p record contract
  exact EntranceClocks.of_depth_lt (by decide) (by omega)

theorem entrance_clocks_toggleFlags {F : Type} [Fintype F] [DecidableEq F]
    {B : ℕ} (hB : 7 ≤ B) :
    EntranceClocks B (Paper.Restoration.toggleFlags (F := F)) :=
  EntranceClocks.of_depth_lt (by omega) (by
    rw [show depth (Paper.Restoration.toggleFlags (F := F)) = 6 from rfl]
    omega)

/-- Prepare the all-true flag state from vacuum in 5 layers (dropping the
initial no-op fanout of `toggleFlags`), so it fits strictly inside `max 6 budget`
for every budget and `choiDepth`. -/
def initFlags (F : Type) [Fintype F] [DecidableEq F] : Program (Paper.Restoration.Flags F) :=
  serial (xGate (.inl ())) ++ [Scatter.layer (fun _ : F => some ())]

theorem initFlags_depth (F : Type) [Fintype F] [DecidableEq F] :
    depth (initFlags F) = 5 := rfl

theorem initFlags_uniform (F : Type) [Fintype F] [DecidableEq F] :
    run (initFlags F) (Relay.vacuum (Paper.Restoration.Flags F)) = basis (fun _ => true) := by
  let fan : Layer (Paper.Restoration.Flags F) := Scatter.layer (fun _ : F => some ())
  have fanZero : run [fan] (basis (fun _ : Paper.Restoration.Flags F => false)) =
      basis (fun _ : Paper.Restoration.Flags F => false) := by
    funext x
    rw [run_singleton, Scatter.layer_act]
    have eq : Scatter.copyWord (fun _ : F => some ()) x = (fun _ => false) ↔ x = fun _ => false := by
      constructor
      · intro h
        funext j
        cases j with
        | inl u => cases u; exact congrFun h (.inl ())
        | inr f =>
          have h0 : x (.inl ()) = false := congrFun h (.inl ())
          have hf := congrFun h (.inr f)
          simpa [Scatter.copyWord, h0] using hf
      · rintro rfl
        funext j
        cases j <;> rfl
    simp [basis, eq]
  have same : Paper.Restoration.toggleFlags (F := F) = [fan] ++ initFlags F := by
    simp [Paper.Restoration.toggleFlags, initFlags, fan]
  have h := Paper.Restoration.toggleFlags_uniform (F := F) false
  rw [same, run_append, fanZero] at h
  exact h

theorem entrance_clocks_initFlags (F : Type) [Fintype F] [DecidableEq F]
    {B : ℕ} (hB : 6 ≤ B) : EntranceClocks B (initFlags F) :=
  EntranceClocks.of_depth_lt (by omega) (by rw [initFlags_depth]; omega)

end ConcreteFactories

/-! ## Extracting the last three clocks as an `EntranceSuffix` -/

section EntranceSuffix

structure EntranceSuffix {W : Type} [DecidableEq W] (p : Program W) where
  selected : Finset W
  prefixProg : Program W
  first : Layer W
  second : Layer W
  third : Layer W
  tape : p = prefixProg ++ [first, second, third]
  separate : ∀ g ∈ first.gates, Disjoint g.support selected
  safe : ∀ g ∈ second.gates, RailDelay.CanDelay selected g
  phase : ∀ g ∈ third.gates, ∃ i ∈ selected, g = .T i

namespace EntranceSuffix

variable {W V : Type} [DecidableEq W] [DecidableEq V]

theorem split_last_three (p : Program W) {B : ℕ} (hB : 3 ≤ B) (hd : p.length = B) :
    p = p.take (B - 3) ++ [tick p (B - 3), tick p (B - 2), tick p (B - 1)] := by
  have h1 : B - 3 < p.length := by omega
  have h2 : B - 2 < p.length := by omega
  have h3 : B - 1 < p.length := by omega
  have ht (i : ℕ) (hi : i < p.length) : tick p i = p[i] := by
    rw [tick_eq_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [ht (B - 3) h1, ht (B - 2) h2, ht (B - 1) h3]
  have hlen : (p.take (B - 3)).length = B - 3 := by
    rw [List.length_take, hd]
    omega
  apply List.ext_getElem
  · rw [List.length_append, hlen]
    simp [hd]
    omega
  · intro i hi₁ hi₂
    by_cases hlt : i < B - 3
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega)]
      have idx : i - (p.take (B - 3)).length = 0 ∨ i - (p.take (B - 3)).length = 1 ∨
          i - (p.take (B - 3)).length = 2 := by omega
      rcases idx with h | h | h
      · simp only [h, List.getElem_cons_zero]
        congr 1; omega
      · simp only [h, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; omega
      · simp only [h, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; omega

def ofEntranceClocks {p : Program W} {B : ℕ} (hB : 3 ≤ B) (hd : depth p = B)
    (c : EntranceClocks B p) : EntranceSuffix p where
  selected := CleanupPrefix.supportOf (tick p (B - 1))
  prefixProg := p.take (B - 3)
  first := tick p (B - 3)
  second := tick p (B - 2)
  third := tick p (B - 1)
  tape := split_last_three p hB hd
  separate g hg := by
    refine Finset.disjoint_left.mpr fun q hq hsel => ?_
    obtain ⟨f, hf, hit⟩ := (CleanupPrefix.mem_supportOf _ _).1 hsel
    exact Finset.disjoint_left.mp (c.prevTwoClear f hf g hg) hit hq
  safe g hg := by
    cases g <;> try trivial
    intro hq
    obtain ⟨f, hf, hs⟩ := (CleanupPrefix.mem_supportOf _ _).1 hq
    exact c.prevHClear f hf _ hg hs
  phase g hg := by
    obtain ⟨q, rfl⟩ := c.lastT g hg
    exact ⟨q, (CleanupPrefix.mem_supportOf _ _).2 ⟨.T q, hg, by simp [Gate.support]⟩, rfl⟩

def rename {p : Program W} (c : EntranceSuffix p) (e : W ↪ V) :
    EntranceSuffix (p.map (Layer.rename e)) where
  selected := c.selected.map e
  prefixProg := c.prefixProg.map (Layer.rename e)
  first := c.first.rename e
  second := c.second.rename e
  third := c.third.rename e
  tape := (congrArg (List.map (Layer.rename e)) c.tape).trans (by simp)
  separate g hg := by
    change g ∈ c.first.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [Gate.support_rename] using c.separate f hf
  safe g hg := by
    change g ∈ c.second.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    have h := c.safe f hf
    cases f <;> simp_all [RailDelay.CanDelay, Gate.rename]
  phase g hg := by
    change g ∈ c.third.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q, hq, rfl⟩ := c.phase f hf
    exact ⟨e q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩

theorem prefix_depth {p : Program W} (c : EntranceSuffix p) :
    depth c.prefixProg + 3 = depth p := by
  have h := congrArg depth c.tape
  simpa [depth] using h.symm

end EntranceSuffix
end EntranceSuffix

/-! ## Reversed three-clock boundary absorbing a Bell CNOT layer -/

section EntranceBoundary

variable {n : ℕ} {W : Type} [DecidableEq W]

theorem layer_eq {A : Type} [DecidableEq A] {l r : Layer A}
    (h : l.gates = r.gates) : l = r := by
  cases l; cases r; cases h; rfl

theorem rename_trans {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (g : Gate A) : (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename, Finset.map_map]

theorem rename_layer_trans {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (l : Layer A) : (l.rename e).rename f = l.rename (e.trans f) := by
  apply layer_eq
  simp [Layer.rename, List.map_map, Function.comp_def, rename_trans]

def liveOf (e : (Fin n ⊕ Fin n) ↪ W) : Fin n ↪ W := Function.Embedding.inl.trans e

private theorem copy_has_support (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (g : Gate W) (hg : g ∈ ((RailDelay.copyLayer selected).rename e).gates) (q : W) (hq : q ∈ g.support) :
    ∃ i ∈ selected, q = e (.inl i) ∨ q = e (.inr i) := by
  change g ∈ (RailDelay.copyLayer selected).gates.map (Gate.rename e) at hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
  rw [Gate.support_rename] at hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
  simp only [RailDelay.copyGate, Gate.support, Finset.mem_insert, Finset.mem_singleton] at ha
  exact ⟨i, Finset.mem_toList.mp hi, ha.imp (congrArg e) (congrArg e)⟩

theorem copy_layer_disjoint (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n)) (l : Layer (Fin n))
    (away : ∀ g ∈ l.gates, Disjoint g.support selected) :
    ∀ f ∈ ((RailDelay.copyLayer selected).rename e).gates, ∀ g ∈ (l.rename (liveOf e)).gates,
      Disjoint f.support g.support := by
  intro f hf g hg
  change g ∈ l.gates.map (Gate.rename (liveOf e)) at hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  refine Finset.disjoint_left.mpr fun q hq hr => ?_
  obtain ⟨i, hi, eq | eq⟩ := copy_has_support e selected f hf q hq <;>
    rw [Gate.support_rename] at hr <;>
    obtain ⟨j, hj, link⟩ := Finset.mem_map.mp hr
  · have ij : j = i := by
      have rel := e.injective (link.trans eq)
      exact Sum.inl.inj rel
    subst j
    exact (Finset.disjoint_left.mp (away orig ho)) hj hi
  · have bad := e.injective (link.trans eq)
    cases bad

theorem split_copy_univ (selected : Finset (Fin n)) (ψ : Ket (Fin n ⊕ Fin n)) :
    run [RailDelay.copyLayer selected, RailDelay.copyLayer selectedᶜ] ψ =
      run [RailDelay.copyLayer Finset.univ] ψ := by
  funext x
  simp only [run_cons, run_nil, RailDelay.copy_action, Function.comp_apply]
  apply congrArg ψ
  funext q
  cases q with
  | inl i => rfl
  | inr i => by_cases hi : i ∈ selected <;> simp [RailDelay.copyWord, hi]

theorem sweep_exchange {A : Type} [DecidableEq A] (p q : List (Gate A)) (ψ : Ket A)
    (commute : ∀ f ∈ p, ∀ g ∈ q, ∀ φ, f.act (g.act φ) = g.act (f.act φ)) :
    sweep p (sweep q ψ) = sweep q (sweep p ψ) := by
  have one (f : Gate A) (gs : List (Gate A)) (φ : Ket A)
      (h : ∀ g ∈ gs, ∀ χ, f.act (g.act χ) = g.act (f.act χ)) :
      f.act (sweep gs φ) = sweep gs (f.act φ) := by
    induction gs generalizing φ with
    | nil => rfl
    | cons g gs ih =>
      rw [sweep_cons, sweep_cons, ih (g.act φ) (fun a ha => h a (by simp [ha])), h g (by simp)]
  induction p generalizing ψ with
  | nil => rfl
  | cons f p ih =>
    rw [sweep_cons, sweep_cons, one f q ψ (commute f (by simp)),
      ih _ (fun a ha => commute a (by simp [ha]))]

theorem disjoint_gates_commute {A : Type} [DecidableEq A] (f g : Gate A)
    (dis : Disjoint f.support g.support) (ψ : Ket A) :
    f.act (g.act ψ) = g.act (f.act ψ) := by
  have ne_of_mem {a b : A} (ha : a ∈ f.support) (hb : b ∈ g.support) : a ≠ b :=
    fun eq => (Finset.disjoint_left.mp dis) ha (eq ▸ hb)
  have flip_upd {c q : A} {qs : Finset A} (hcq : c ≠ q) (hq : q ∉ qs) (x : A → Bool) (b : Bool) :
      flipTargets c qs (Function.update x q b) = Function.update (flipTargets c qs x) q b := by
    funext j
    by_cases jq : j = q
    · subst j; simp [flipTargets, hq]
    · by_cases hqs : j ∈ qs <;> simp [flipTargets, jq, hqs, Function.update_of_ne hcq]
  have flip_comm {c₁ c₂ : A} {qs₁ qs₂ : Finset A}
      (h1 : c₁ ∉ qs₂) (h2 : c₂ ∉ qs₁) (x : A → Bool) :
      flipTargets c₁ qs₁ (flipTargets c₂ qs₂ x) = flipTargets c₂ qs₂ (flipTargets c₁ qs₁ x) := by
    funext j
    by_cases j1 : j ∈ qs₁ <;> by_cases j2 : j ∈ qs₂ <;>
      simp [flipTargets, j1, j2, h1, h2, Bool.xor_comm, Bool.xor_left_comm]
  cases f with
  | H a =>
    have ha : a ∈ (Gate.H a).support := by simp [Gate.support]
    cases g with
    | H b =>
      have hab : a ≠ b := ne_of_mem ha (by simp [Gate.support])
      funext x
      simp only [Gate.act, Slots.H]
      have swap (u v : Bool) : Function.update (Function.update x b v) a u =
          Function.update (Function.update x a u) b v := Function.update_comm hab.symm ..
      simp only [Function.update_of_ne hab, Function.update_of_ne hab.symm, swap]
      ring
    | S b | T b =>
      have hab : a ≠ b := ne_of_mem ha (by simp [Gate.support])
      funext x
      simp only [Gate.act, Slots.H, Function.update_of_ne hab.symm]
      ring
    | cnot c t h =>
      have hac : c ≠ a := (ne_of_mem ha (by simp [Gate.support])).symm
      have hat : a ∉ ({t} : Finset A) := by
        simpa using ne_of_mem ha (by simp [Gate.support])
      funext x
      simp only [Gate.act, Slots.H, flip_upd hac hat]
      have hxa : flipTargets c {t} x a = x a := by simp [flipTargets, hat]
      rw [hxa]
    | fanout c qs h =>
      have hac : c ≠ a := (ne_of_mem ha (by simp [Gate.support])).symm
      have haqs : a ∉ qs := fun hm => ne_of_mem ha (Finset.mem_insert_of_mem hm) rfl
      funext x
      simp only [Gate.act, Slots.H, flip_upd hac haqs]
      have hxa : flipTargets c qs x a = x a := by simp [flipTargets, haqs]
      rw [hxa]
  | S a =>
    have ha : a ∈ (Gate.S a).support := by simp [Gate.support]
    cases g with
    | H b =>
      have hab : a ≠ b := ne_of_mem ha (by simp [Gate.support])
      funext x
      simp only [Gate.act, Slots.H, Function.update_of_ne hab]
      ring
    | S b | T b =>
      funext x; simp only [Gate.act]; ring
    | cnot c t h =>
      have hat : a ∉ ({t} : Finset A) := by
        simpa using ne_of_mem ha (by simp [Gate.support])
      funext x; simp [Gate.act, flipTargets, hat]
    | fanout c qs h =>
      have haqs : a ∉ qs := fun hm => ne_of_mem ha (Finset.mem_insert_of_mem hm) rfl
      funext x; simp [Gate.act, flipTargets, haqs]
  | T a =>
    have ha : a ∈ (Gate.T a).support := by simp [Gate.support]
    cases g with
    | H b =>
      have hab : a ≠ b := ne_of_mem ha (by simp [Gate.support])
      funext x
      simp only [Gate.act, Slots.H, Function.update_of_ne hab]
      ring
    | S b | T b =>
      funext x; simp only [Gate.act]; ring
    | cnot c t h =>
      have hat : a ∉ ({t} : Finset A) := by
        simpa using ne_of_mem ha (by simp [Gate.support])
      funext x; simp [Gate.act, flipTargets, hat]
    | fanout c qs h =>
      have haqs : a ∉ qs := fun hm => ne_of_mem ha (Finset.mem_insert_of_mem hm) rfl
      funext x; simp [Gate.act, flipTargets, haqs]
  | cnot c₁ t₁ h₁ =>
    have hc₁ : c₁ ∈ (Gate.cnot c₁ t₁ h₁).support := by simp [Gate.support]
    have ht₁ : t₁ ∈ (Gate.cnot c₁ t₁ h₁).support := by simp [Gate.support]
    cases g with
    | H b =>
      have hcb : c₁ ≠ b := ne_of_mem hc₁ (by simp [Gate.support])
      have htb : b ∉ ({t₁} : Finset A) := by
        simpa using (ne_of_mem ht₁ (by simp [Gate.support])).symm
      funext x
      simp only [Gate.act, Slots.H, flip_upd hcb htb]
      have hxb : flipTargets c₁ {t₁} x b = x b := by simp [flipTargets, htb]
      rw [hxb]
    | S b | T b =>
      have htb : b ∉ ({t₁} : Finset A) := by
        simpa using (ne_of_mem ht₁ (by simp [Gate.support])).symm
      funext x; simp [Gate.act, flipTargets, htb]
    | cnot c₂ t₂ h₂ =>
      have h1 : c₁ ∉ ({t₂} : Finset A) := by
        simpa using ne_of_mem hc₁ (by simp [Gate.support])
      have h2 : c₂ ∉ ({t₁} : Finset A) := by
        simpa using (ne_of_mem ht₁ (by simp [Gate.support])).symm
      funext x; exact congrArg ψ (flip_comm h2 h1 x)
    | fanout c₂ qs₂ h₂ =>
      have h1 : c₁ ∉ qs₂ := fun hm => ne_of_mem hc₁ (Finset.mem_insert_of_mem hm) rfl
      have h2 : c₂ ∉ ({t₁} : Finset A) := by
        simpa using (ne_of_mem ht₁ (by simp [Gate.support])).symm
      funext x; exact congrArg ψ (flip_comm h2 h1 x)
  | fanout c₁ qs₁ h₁ =>
    have hc₁ : c₁ ∈ (Gate.fanout c₁ qs₁ h₁).support := by simp [Gate.support]
    cases g with
    | H b =>
      have hcb : c₁ ≠ b := ne_of_mem hc₁ (by simp [Gate.support])
      have htb : b ∉ qs₁ := fun hm => ne_of_mem (Finset.mem_insert_of_mem hm) (by simp [Gate.support]) rfl
      funext x
      simp only [Gate.act, Slots.H, flip_upd hcb htb]
      have hxb : flipTargets c₁ qs₁ x b = x b := by simp [flipTargets, htb]
      rw [hxb]
    | S b | T b =>
      have htb : b ∉ qs₁ := fun hm => ne_of_mem (Finset.mem_insert_of_mem hm) (by simp [Gate.support]) rfl
      funext x; simp [Gate.act, flipTargets, htb]
    | cnot c₂ t₂ h₂ =>
      have h1 : c₁ ∉ ({t₂} : Finset A) := by
        simpa using ne_of_mem hc₁ (by simp [Gate.support])
      have h2 : c₂ ∉ qs₁ := fun hm => ne_of_mem (Finset.mem_insert_of_mem hm) (by simp [Gate.support]) rfl
      funext x; exact congrArg ψ (flip_comm h2 h1 x)
    | fanout c₂ qs₂ h₂ =>
      have h1 : c₁ ∉ qs₂ := fun hm => ne_of_mem hc₁ (Finset.mem_insert_of_mem hm) rfl
      have h2 : c₂ ∉ qs₁ := fun hm => ne_of_mem (Finset.mem_insert_of_mem hm) (by simp [Gate.support]) rfl
      funext x; exact congrArg ψ (flip_comm h2 h1 x)

private theorem phase_commutes_copy (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (three : Layer (Fin n)) (pure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) (ψ : Ket W) :
    run [(RailDelay.copyLayer selected).rename e, three.rename (liveOf e)] ψ =
      run [three.rename (liveOf e), (RailDelay.copyLayer selected).rename e] ψ := by
  simp only [run_cons, run_nil]
  apply sweep_exchange
  intro f hf g hg φ
  change f ∈ three.gates.map (Gate.rename (liveOf e)) at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  obtain ⟨j, _, rfl⟩ := pure f₀ hf₀
  change g ∈ (RailDelay.copyLayer selected).gates.map (Gate.rename e) at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₀
  funext x
  have ne : e (.inl j) ≠ e (.inr i) := fun h => by cases e.injective h
  simp [RailDelay.copyGate, liveOf, Gate.rename, Gate.act, flipTargets, ne]

theorem last_phase_disjoint (selected : Finset (Fin n)) (three : Layer (Fin n))
    (pure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) :
    ∀ g ∈ three.gates, Disjoint g.support selectedᶜ := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := pure g hg
  simpa [Gate.support] using hi

/-- The reversed three-clock boundary: merges `CNOT(ν → μ)` into the last
three preparation clocks `[one, two, three]`. -/
def entranceBoundary (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (one two three : Layer (Fin n))
    (firstDisj : ∀ g ∈ one.gates, Disjoint g.support selected)
    (lastPure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) : Program W :=
  mergeHead ((RailDelay.copyLayer selected).rename e) [one.rename (liveOf e)]
    (by simpa using copy_layer_disjoint e selected one firstDisj) ++
  [(RailDelay.layer selected two).rename e] ++
  mergeHead ((RailDelay.copyLayer selectedᶜ).rename e) [three.rename (liveOf e)]
    (by simpa using copy_layer_disjoint e selectedᶜ three (last_phase_disjoint selected three lastPure))

theorem entranceBoundary_depth (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (one two three : Layer (Fin n))
    (firstDisj : ∀ g ∈ one.gates, Disjoint g.support selected)
    (lastPure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) :
    depth (entranceBoundary e selected one two three firstDisj lastPure) = 3 := rfl

theorem entranceBoundary_exact [Fintype W] (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (one two three : Layer (Fin n))
    (firstDisj : ∀ g ∈ one.gates, Disjoint g.support selected)
    (safe : ∀ g ∈ two.gates, RailDelay.CanDelay selected g)
    (lastPure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) (ψ : Ket W) :
    run (entranceBoundary e selected one two three firstDisj lastPure) ψ =
      run ([one, two, three].map (Layer.rename (liveOf e)) ++
        [(RailDelay.copyLayer Finset.univ).rename e]) ψ := by
  let cSel := (RailDelay.copyLayer selected).rename e
  let cComp := (RailDelay.copyLayer selectedᶜ).rename e
  let l1 := one.rename (liveOf e)
  let l2 := two.rename (liveOf e)
  let l2' := (RailDelay.layer selected two).rename e
  let l3 := three.rename (liveOf e)
  have dis1 := copy_layer_disjoint e selected one firstDisj
  have dis3 := copy_layer_disjoint e selectedᶜ three (last_phase_disjoint selected three lastPure)
  have comm1 (φ : Ket W) : run [cSel, l1] φ = run [l1, cSel] φ := by
    simp only [run_cons, run_nil]
    exact sweep_exchange l1.gates cSel.gates φ (fun f hf g hg χ =>
      (disjoint_gates_commute g f (dis1 g hg f hf) χ).symm)
  have comm3 (φ : Ket W) : run [cComp, l3] φ = run [l3, cComp] φ := by
    simp only [run_cons, run_nil]
    exact sweep_exchange l3.gates cComp.gates φ (fun f hf g hg χ =>
      (disjoint_gates_commute g f (dis3 g hg f hf) χ).symm)
  have adv (φ : Ket W) : run [cSel, l2'] φ = run [l2, cSel] φ := by
    have h := RailDelay.advance_placed e selected two safe φ
    simpa only [List.map_cons, List.map_nil, rename_layer_trans, cSel, l2, l2', liveOf] using h.symm
  have ph (φ : Ket W) : run [cSel, l3] φ = run [l3, cSel] φ :=
    phase_commutes_copy e selected three lastPure φ
  have combine (φ : Ket W) : run [cSel, cComp] φ = run [(RailDelay.copyLayer Finset.univ).rename e] φ := by
    simpa only [cSel, cComp, List.map_cons, List.map_nil] using
      RailDelay.run_renamed_eq e [RailDelay.copyLayer selected, RailDelay.copyLayer selectedᶜ]
        [RailDelay.copyLayer Finset.univ] (split_copy_univ selected) φ
  unfold entranceBoundary
  rw [run_append, run_append, merge_head_run, merge_head_run]
  simp only [List.cons_append, List.nil_append, run_cons, run_nil, List.map_cons, List.map_nil]
  have h1 := comm1 ψ
  have h2 := adv (sweep l1.gates ψ)
  have h3 := ph (sweep l2.gates (sweep l1.gates ψ))
  have h4 := comm3 (sweep l2'.gates (sweep cSel.gates (sweep l1.gates ψ)))
  have h5 := combine (sweep l3.gates (sweep l2.gates (sweep l1.gates ψ)))
  simp only [run_cons, run_nil] at h1 h2 h3 h4 h5
  change sweep l3.gates (sweep cComp.gates (sweep l2'.gates (sweep l1.gates (sweep cSel.gates ψ)))) =
    sweep ((RailDelay.copyLayer Finset.univ).rename e).gates
      (sweep l3.gates (sweep l2.gates (sweep l1.gates ψ)))
  rw [h1, h4, h2, h3, h5]

end EntranceBoundary

/-! ## Splitting `s.enter` and `s.leave` into Bell0, 5-layer body, and Flip -/

section RelaySplit

variable {n : ℕ}

private theorem copy_univ_eq_scatter (ψ : Ket (Register n)) :
    run [RailDelay.copyLayer Finset.univ] ψ = run [Scatter.layer (some : Fin n → Option (Fin n))] ψ := by
  funext x
  rw [run_singleton, run_singleton, RailDelay.copy_action, Scatter.layer_act]
  apply congrArg ψ
  funext q
  cases q <;> simp [RailDelay.copyWord, Scatter.copyWord]

/-- The Hadamard clock of `bellProgram id`, placed on `RelayRegister n`. -/
def bellTail (n : ℕ) : Layer (RelayRegister n) :=
  parallelLayer (parallelLayer (allH n) idle) idle

/-- Five-layer relay body: `H(ν)`, `ExitPrefill.load`, and `correctionClocks`. -/
def bodyNoBell0 (p : Program (Fin n)) : Program (RelayRegister n) :=
  [bellTail n] ++ ExitPrefill.correction p

theorem bodyNoBell0_depth (p : Program (Fin n)) : depth (bodyNoBell0 p) = 5 := rfl

/-- Six-layer relay body (keeping `flipLayer` inside): used for small `q < 2`. -/
def bodyFullNoBell0 (p : Program (Fin n)) : Program (RelayRegister n) :=
  [bellTail n] ++ correctProgram p

theorem bodyFullNoBell0_depth (p : Program (Fin n)) : depth (bodyFullNoBell0 p) = 6 := rfl

private theorem bell0_on_relay (ψ : Ket (RelayRegister n)) :
    run [(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ψ =
      run [parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n))] ψ := by
  have sameLayer : (Scatter.layer (some : Fin n → Option (Fin n))).rename
      (Function.Embedding.inl : Register n ↪ RelayRegister n) =
      parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n)) := by
    apply layer_eq
    simp [parallelLayer, idle, Layer.rename]
  rw [← sameLayer]
  simpa only [List.map_cons, List.map_nil] using
    RailDelay.run_renamed_eq (Function.Embedding.inl : Register n ↪ RelayRegister n)
      [RailDelay.copyLayer Finset.univ] [Scatter.layer (some : Fin n → Option (Fin n))]
      copy_univ_eq_scatter ψ

private theorem bellProgram_split :
    parallel (bellProgram (n := n) id) ([] : Program (Core n)) =
      [parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n)),
        bellTail n] := by
  simp [bellProgram, parallel, bellTail]

theorem bodyFull_split_exact (p : Program (Fin n)) (ψ : Ket (RelayRegister n)) :
    run ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++ bodyFullNoBell0 p) ψ =
      run (liveProgram p) ψ := by
  rw [liveProgram, bellProgram_split, bodyFullNoBell0]
  rw [show [parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n)),
      bellTail n] ++ correctProgram p =
      [parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n))] ++
        ([bellTail n] ++ correctProgram p) from rfl]
  rw [run_append, run_append, run_append, run_append, bell0_on_relay]

theorem bodyPrefill_split_exact (p : Program (Fin n)) (ψ : Ket (RelayRegister n)) :
    relabel ExitPrefill.correctionExchange
      (run ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++
        bodyNoBell0 p ++ [parallelLayer idle flipLayer]) ψ) =
      run (liveProgram p) ψ := by
  rw [← ExitPrefill.bell_correction_exact p ψ, ExitPrefill.bellCorrection, bellProgram_split]
  congr 1
  simp only [bodyNoBell0, List.append_assoc, run_append]
  change run ([bellTail n] ++ ExitPrefill.correction p ++ [parallelLayer idle flipLayer])
      (run [(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ψ) =
    run ([bellTail n] ++ ExitPrefill.correction p ++ [parallelLayer idle flipLayer])
      (run [parallelLayer (Scatter.layer (some : Fin n → Option (Fin n))) (idle : Layer (Core n))] ψ)
  rw [bell0_on_relay]

private theorem left_only {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (parallelLayer · idle) := by
  cases p <;> rfl

private theorem left_only_append {A B : Type} [DecidableEq A] [DecidableEq B] (p q : Program A) :
    parallel (p ++ q) ([] : Program B) = parallel p [] ++ parallel q [] := by
  simp only [left_only, List.map_append]

private theorem relabel_back {A B : Type} (e : A ≃ B) (φ : Ket A) :
    relabel e.symm (relabel e φ) = φ := by
  funext w
  apply congrArg φ
  funext j
  simp [Function.comp_def]

private theorem overlap_map {A B C W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq W]
    (e : W ≃ B ⊕ C) (a : A ≃ B) (p : Program A) :
    ScheduleGlues.overlap e (p.map (Layer.rename a.toEmbedding)) [] =
      ScheduleGlues.overlap (e.trans (Equiv.sumCongr a.symm (Equiv.refl C))) p [] := by
  simp only [ScheduleGlues.overlap, left_only, List.map_map]
  apply List.map_congr_left
  intro l _
  apply layer_eq
  simp only [Function.comp_apply, parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil,
    List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply, rename_trans]
  apply congrArg (fun f : A ↪ W => g.rename f)
  ext x
  rfl

private theorem overlap_singleton_left {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : W ≃ A ⊕ B) (l : Layer A) :
    ScheduleGlues.overlap e [l] [] = [l.rename (Function.Embedding.inl.trans e.symm.toEmbedding)] := by
  simp only [ScheduleGlues.overlap, left_only, List.map_cons, List.map_nil]
  congr 1
  apply layer_eq
  simp only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil, List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply, rename_trans]

private theorem parallel_body_exact {K : Type} [DecidableEq K] [Fintype K]
    (p q : Program (RelayRegister n)) (h : ∀ φ, run p φ = run q φ)
    (ψ : Ket (RelayRegister n ⊕ K)) :
    run (parallel p []) ψ = run (parallel q []) ψ := by
  funext w
  let x := w ∘ Sum.inl
  let k := w ∘ Sum.inr
  have split : Sum.elim x k = w := by funext i; cases i <;> rfl
  rw [← split]
  change Spectator.slice (run (parallel p []) ψ) k x = Spectator.slice (run (parallel q []) ψ) k x
  rw [Spectator.parallel_slice, Spectator.parallel_slice]
  exact congrFun (h (Spectator.slice ψ k)) x

private theorem parallel_body_exchange {K : Type} [DecidableEq K] [Fintype K]
    (p : Program (Fin n)) (φ : Ket (RelayRegister n ⊕ K)) :
    relabel (Equiv.sumCongr ExitPrefill.correctionExchange (Equiv.refl K))
      (run (parallel ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++
        bodyNoBell0 p ++ [parallelLayer idle flipLayer]) []) φ) =
      run (parallel (liveProgram p) []) φ := by
  funext w
  let x := w ∘ Sum.inl
  let k := w ∘ Sum.inr
  have split : Sum.elim x k = w := by funext i; cases i <;> rfl
  rw [← split]
  have exchange : Sum.elim x k ∘ Equiv.sumCongr ExitPrefill.correctionExchange (Equiv.refl K) =
      Sum.elim (x ∘ ExitPrefill.correctionExchange) k := by funext i; cases i <;> rfl
  simp only [relabel, exchange]
  change Spectator.slice (run (parallel _ []) φ) k (x ∘ ExitPrefill.correctionExchange) =
    Spectator.slice (run (parallel (liveProgram p) []) φ) k x
  rw [Spectator.parallel_slice, Spectator.parallel_slice]
  exact congrFun (bodyPrefill_split_exact p (Spectator.slice φ k)) x

variable (s : Exterior n)

abbrev EntryRest := s.InWork ⊕ RelaySlot s.last s.last_clifford

def entryArrangement : s.Physical ≃ RelayRegister n ⊕ EntryRest s :=
  s.entryLayout.trans (Equiv.sumCongr relayInputLayout (Equiv.refl _))

/-- The input live wire `ν` (left) and first Choi half `μ` (right) of `s.first`. -/
def entryPair : (Fin n ⊕ Fin n) ↪ s.Physical :=
  Function.Embedding.inl.trans (Function.Embedding.inl.trans (entryArrangement s).symm.toEmbedding)

theorem entryPair_inl (i : Fin n) : entryPair s (.inl i) = .inl i := rfl

def entryCoreInto : Core n ↪ s.Physical :=
  Function.Embedding.inr.trans (Function.Embedding.inl.trans (entryArrangement s).symm.toEmbedding)

def enterExchange : s.Physical ≃ s.Physical :=
  (entryArrangement s).trans
    ((Equiv.sumCongr ExitPrefill.correctionExchange (Equiv.refl _)).trans (entryArrangement s).symm)

theorem enterExchange_symm : (enterExchange s).symm = enterExchange s := by
  apply Equiv.ext
  intro x
  unfold enterExchange
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]
  congr 1

theorem enterExchange_old (i : Fin n) : enterExchange s (.inl i) = .inl i := rfl

def enterBell0 : Layer s.Physical :=
  (RailDelay.copyLayer Finset.univ).rename (entryPair s)

def enterBody : Program s.Physical :=
  ScheduleGlues.overlap (entryArrangement s) (bodyNoBell0 s.first) []

def enterFullBody : Program s.Physical :=
  ScheduleGlues.overlap (entryArrangement s) (bodyFullNoBell0 s.first) []

def enterFlip : Layer s.Physical :=
  flipLayer.rename (entryCoreInto s)

theorem enterBody_depth : depth (enterBody s) = 5 := by
  rw [enterBody, ScheduleGlues.overlap_depth, bodyNoBell0_depth]; rfl

theorem enterFullBody_depth : depth (enterFullBody s) = 6 := by
  rw [enterFullBody, ScheduleGlues.overlap_depth, bodyFullNoBell0_depth]; rfl

theorem enter_full_split_exact (φ : Ket s.Physical) :
    run ([enterBell0 s] ++ enterFullBody s) φ = run s.enter φ := by
  let _ : DecidableEq s.OutWork := FastCliffordState.workWEq _ (choi_clifford s.last s.last_clifford)
  let _ : DecidableEq s.InWork := FastCliffordState.workWEq _ (choi_clifford s.first s.first_clifford)
  let _ : DecidableEq (EntryRest s) := inferInstanceAs (DecidableEq (s.InWork ⊕ RelaySlot s.last s.last_clifford))
  let _ : Fintype s.OutWork := FastCliffordState.workWFinite _ (choi_clifford s.last s.last_clifford)
  let _ : Fintype s.InWork := FastCliffordState.workWFinite _ (choi_clifford s.first s.first_clifford)
  let _ : Fintype (EntryRest s) := inferInstanceAs (Fintype (s.InWork ⊕ RelaySlot s.last s.last_clifford))
  let a := entryArrangement s
  have first : s.enter = ScheduleGlues.overlap a (liveProgram s.first) [] :=
    overlap_map s.entryLayout relayInputLayout.symm _
  have both : [enterBell0 s] ++ enterFullBody s =
      ScheduleGlues.overlap a
        ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++ bodyFullNoBell0 s.first) [] := by
    simp only [enterFullBody, ScheduleGlues.overlap, left_only_append, List.map_append]
    congr 1
    simpa [ScheduleGlues.overlap, enterBell0, entryPair, rename_layer_trans, a] using
      (overlap_singleton_left a ((RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl)).symm
  rw [both, first, ScheduleGlues.overlap, ScheduleGlues.overlap]
  conv_lhs => arg 2; rw [← relabel_back a φ]
  conv_rhs => arg 2; rw [← relabel_back a φ]
  rw [rename_run, rename_run]
  exact congrArg (relabel a.symm) (parallel_body_exact _ _ (bodyFull_split_exact s.first) _)

theorem enter_prefill_split_exact (φ : Ket s.Physical) :
    relabel (enterExchange s) (run ([enterBell0 s] ++ enterBody s ++ [enterFlip s]) φ) =
      run s.enter φ := by
  let _ : DecidableEq s.OutWork := FastCliffordState.workWEq _ (choi_clifford s.last s.last_clifford)
  let _ : DecidableEq s.InWork := FastCliffordState.workWEq _ (choi_clifford s.first s.first_clifford)
  let _ : DecidableEq (EntryRest s) := inferInstanceAs (DecidableEq (s.InWork ⊕ RelaySlot s.last s.last_clifford))
  let _ : Fintype s.OutWork := FastCliffordState.workWFinite _ (choi_clifford s.last s.last_clifford)
  let _ : Fintype s.InWork := FastCliffordState.workWFinite _ (choi_clifford s.first s.first_clifford)
  let _ : Fintype (EntryRest s) := inferInstanceAs (Fintype (s.InWork ⊕ RelaySlot s.last s.last_clifford))
  let a := entryArrangement s
  have first : s.enter = ScheduleGlues.overlap a (liveProgram s.first) [] :=
    overlap_map s.entryLayout relayInputLayout.symm _
  have bellEq : [enterBell0 s] =
      ScheduleGlues.overlap a [(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] [] := by
    simpa [ScheduleGlues.overlap, enterBell0, entryPair, rename_layer_trans, a] using
      (overlap_singleton_left a ((RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl)).symm
  have flipEq : [enterFlip s] =
      ScheduleGlues.overlap a [parallelLayer (idle : Layer (Register n)) flipLayer] [] := by
    rw [overlap_singleton_left]
    congr 1
    apply layer_eq
    simp only [enterFlip, entryCoreInto, parallelLayer, Layer.rename, idle, List.map_nil,
      List.nil_append, List.map_map]
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_trans, a]
  have both : [enterBell0 s] ++ enterBody s ++ [enterFlip s] =
      ScheduleGlues.overlap a
        ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++
          bodyNoBell0 s.first ++ [parallelLayer idle flipLayer]) [] := by
    simp only [enterBody, bellEq, flipEq, ScheduleGlues.overlap, left_only_append, List.map_append, a]
  rw [both, first, ScheduleGlues.overlap, ScheduleGlues.overlap]
  conv_lhs => arg 2; arg 2; rw [← relabel_back a φ]
  conv_rhs => arg 2; rw [← relabel_back a φ]
  rw [rename_run, rename_run]
  have move (χ : Ket (RelayRegister n ⊕ EntryRest s)) :
      relabel (enterExchange s) (relabel a.symm χ) = relabel a.symm
        (relabel (Equiv.sumCongr ExitPrefill.correctionExchange (Equiv.refl _)) χ) := by
    funext x
    apply congrArg χ
    funext j
    simp [Function.comp_def, enterExchange, a]
  rw [move, parallel_body_exchange]

/-! ### Exit relay split (for Cut 3) -/

/-- The middle live wire `ν` (left) and first Choi half `μ` (right) of `s.last`,
directly inside `s.Middle`. -/
def middleExitPair : (Fin n ⊕ Fin n) ↪ s.Middle where
  toFun
    | .inl i => .inl (.inl i)
    | .inr i => .inl (.inr (.inl (.inl (.inl i))))
  inj' := by
    rintro (i | i) (j | j) h <;> simp at h <;> simp [h]

def exitPair : (Fin n ⊕ Fin n) ↪ s.Physical :=
  Function.Embedding.inl.trans (Function.Embedding.inl.trans
    (ExitPrefill.exitArrangement s).symm.toEmbedding)

theorem exitPair_eq_middle :
    exitPair s = (middleExitPair s).trans
      (Function.Embedding.inl.trans s.middleLayout.symm.toEmbedding) := by
  ext x
  cases x <;> rfl

def leaveBell0 : Layer s.Physical :=
  (RailDelay.copyLayer Finset.univ).rename (exitPair s)

def leaveBody : Program s.Physical :=
  ScheduleGlues.overlap (ExitPrefill.exitArrangement s) (bodyNoBell0 s.last) []

theorem leaveBody_depth : depth (leaveBody s) = 5 := by
  rw [leaveBody, ScheduleGlues.overlap_depth, bodyNoBell0_depth]; rfl

theorem leave_prefill_split_exact (φ : Ket s.Physical) :
    relabel (ExitPrefill.exchange s) (run ([leaveBell0 s] ++ leaveBody s ++ [ExitPrefill.leaveRear s]) φ) =
      run s.leave φ := by
  let _ : DecidableEq s.OutWork := FastCliffordState.workWEq _ (choi_clifford s.last s.last_clifford)
  let _ : DecidableEq s.InWork := FastCliffordState.workWEq _ (choi_clifford s.first s.first_clifford)
  let _ : DecidableEq (ExitPrefill.ExitRest s) := inferInstanceAs
    (DecidableEq (s.OutWork ⊕ (s.InWork ⊕ Retired n)))
  let _ : Fintype s.OutWork := FastCliffordState.workWFinite _ (choi_clifford s.last s.last_clifford)
  let _ : Fintype s.InWork := FastCliffordState.workWFinite _ (choi_clifford s.first s.first_clifford)
  let _ : Fintype (ExitPrefill.ExitRest s) := inferInstanceAs (Fintype (s.OutWork ⊕ (s.InWork ⊕ Retired n)))
  let a := ExitPrefill.exitArrangement s
  have last : s.leave = ScheduleGlues.overlap a (liveProgram s.last) [] :=
    overlap_map s.exitLayout relayInputLayout.symm _
  have bellEq : [leaveBell0 s] =
      ScheduleGlues.overlap a [(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] [] := by
    simpa [ScheduleGlues.overlap, leaveBell0, exitPair, rename_layer_trans, a] using
      (overlap_singleton_left a ((RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl)).symm
  have flipEq : [ExitPrefill.leaveRear s] =
      ScheduleGlues.overlap a [parallelLayer (idle : Layer (Register n)) flipLayer] [] := by
    rw [overlap_singleton_left]
    congr 1
    apply layer_eq
    simp only [ExitPrefill.leaveRear, ExitPrefill.coreInto, parallelLayer, Layer.rename, idle,
      List.map_nil, List.nil_append, List.map_map]
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_trans, a]
    congr 1
  have both : [leaveBell0 s] ++ leaveBody s ++ [ExitPrefill.leaveRear s] =
      ScheduleGlues.overlap a
        ([(RailDelay.copyLayer Finset.univ).rename Function.Embedding.inl] ++
          bodyNoBell0 s.last ++ [parallelLayer idle flipLayer]) [] := by
    simp only [leaveBody, bellEq, flipEq, ScheduleGlues.overlap, left_only_append, List.map_append, a]
  rw [both, last, ScheduleGlues.overlap, ScheduleGlues.overlap]
  conv_lhs => arg 2; arg 2; rw [← relabel_back a φ]
  conv_rhs => arg 2; rw [← relabel_back a φ]
  rw [rename_run, rename_run]
  have move (χ : Ket (RelayRegister n ⊕ ExitPrefill.ExitRest s)) :
      relabel (ExitPrefill.exchange s) (relabel a.symm χ) = relabel a.symm
        (relabel (Equiv.sumCongr ExitPrefill.correctionExchange (Equiv.refl _)) χ) := by
    funext x
    apply congrArg χ
    funext j
    simp [Function.comp_def, ExitPrefill.exchange, a]
  rw [move, parallel_body_exchange]

/-- The post-`enterExchange` pair of live wire (in `s.Middle`) and retired
wire (in `s.first`'s `Retired n`), which `enterFlip` couples. -/
def middleEnterPair : (Fin n ⊕ Fin n) ↪ s.Physical where
  toFun
    | .inl i => s.middleLayout.symm (.inl (.inl (.inl i)))
    | .inr i => s.middleLayout.symm (.inr (.inr (.inr (.inl (.inl i)))))
  inj' := by
    rintro (i | i) (j | j) h <;>
      have h' := s.middleLayout.symm.injective h <;> simp at h' <;> simp [h']

theorem middleEnterPair_inl (i : Fin n) :
    middleEnterPair s (.inl i) = s.middleLayout.symm (.inl (.inl (.inl i))) := rfl

private theorem flipLayer_eq_copy (ψ : Ket (Core n)) :
    run [flipLayer] ψ = run [(RailDelay.copyLayer Finset.univ).rename
      (ExitPrefill.railInto (Function.Embedding.refl (Core n)))] ψ := by
  have h := ExitPrefill.split_last_flip (n := n) Finset.univ ψ
  have hEmpty : (ExitPrefill.flipOn (n := n) (Finset.univᶜ)).gates = [] := by
    simp [ExitPrefill.flipOn]
  rw [run_cons, hEmpty, sweep_nil] at h
  have eqL : (RailDelay.copyLayer (Finset.univ : Finset (Fin n))).rename
      (ExitPrefill.railInto (Function.Embedding.refl (Core n))) =
      ExitPrefill.flipOn Finset.univ := by
    apply layer_eq
    simp only [RailDelay.copyLayer, ExitPrefill.flipOn, Layer.rename, List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  rw [eqL]
  exact h.symm

/-- After transporting coordinates by `enterExchange s`, `enterFlip s` is
the standard `copyLayer Finset.univ` on `middleEnterPair s`. -/
theorem enterFlip_after_exchange (φ : Ket s.Physical) :
    run [(enterFlip s).rename (enterExchange s).toEmbedding] φ =
      run [(RailDelay.copyLayer Finset.univ).rename (middleEnterPair s)] φ := by
  have mapPair : (ExitPrefill.railInto (Function.Embedding.refl (Core n))).trans
      ((entryCoreInto s).trans (enterExchange s).toEmbedding) = middleEnterPair s := by
    ext x
    cases x <;> rfl
  have lhs_eq : (enterFlip s).rename (enterExchange s).toEmbedding =
      flipLayer.rename ((entryCoreInto s).trans (enterExchange s).toEmbedding) :=
    rename_layer_trans _ _ _
  have rhs_eq : (RailDelay.copyLayer Finset.univ).rename (middleEnterPair s) =
      ((RailDelay.copyLayer Finset.univ).rename
        (ExitPrefill.railInto (Function.Embedding.refl (Core n)))).rename
        ((entryCoreInto s).trans (enterExchange s).toEmbedding) := by
    rw [rename_layer_trans, mapPair]
  rw [lhs_eq, rhs_eq]
  simpa only [List.map_cons, List.map_nil] using
    RailDelay.run_renamed_eq ((entryCoreInto s).trans (enterExchange s).toEmbedding)
      [flipLayer]
      [(RailDelay.copyLayer Finset.univ).rename (ExitPrefill.railInto (Function.Embedding.refl (Core n)))]
      flipLayer_eq_copy φ

end RelaySplit

end
end DepthReduction.Efficient.Relay.EntrancePrefill
