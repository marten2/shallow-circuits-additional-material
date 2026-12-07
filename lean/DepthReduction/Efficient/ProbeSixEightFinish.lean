module

public import DepthReduction.Efficient.ProbeSixShortFinish
public import DepthReduction.Efficient.ProbeSixPaddedShape

/-! # Empty-bank prepend finish for eight terminal T clocks -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper.Composition Paper.Restoration
open Pairing.RoundLayout (BlockSite atSite occurrence_old occurrenceOf)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Shift cut indices by one after prepending an empty bank, leaving cuts 0 and 1 empty. -/
def padCut {A : Type} (cut : ℕ → A → Bool) : ℕ → A → Bool
  | 0, _ => false
  | 1, _ => false
  | j + 2, w => cut (j + 1) w

/-- Prepend an empty bank to an active chain with no Hadamards across the new boundary. -/
def padChain (c : ActiveChain) : ActiveChain where
  Name := c.Name
  eqName := c.eqName
  banks := [] :: c.banks
  cut := padCut c.cut

/-- Prepend an empty bank to a round state, preserving spectators. -/
def padRound (s : RoundState) : RoundState where
  chain := padChain s.chain
  spectators := s.spectators

theorem padChain_wires (c : ActiveChain) : (padChain c).wires = c.wires := by
  unfold ActiveChain.wires padChain
  simp

theorem padChain_sites (c : ActiveChain) : (padChain c).sites = c.sites := by
  simp [ActiveChain.sites, padChain]

/-- Register equivalence between a chain and its empty-bank-prepended chain. -/
def padRegEquiv (c : ActiveChain) : c.Register ≃ (padChain c).Register :=
  Equiv.subtypeEquivRight fun a => by rw [padChain_wires]

/-- Ambient wire equivalence between a round state and its padded round state. -/
def padOldEquiv (s : RoundState) : s.old.Wire ≃ (padRound s).old.Wire :=
  Equiv.sumCongr (padRegEquiv s.chain) (Equiv.refl s.spectators.Wire)

theorem padRound_layoutMass (s : RoundState) : layoutMass (padRound s) = layoutMass s := by
  unfold layoutMass
  rw [← Fintype.card_congr (padOldEquiv s), show (padRound s).chain = padChain s.chain from rfl,
    padChain_sites]

private def padSiteEquivList {A : Type} (ps : List (Poly A)) :
    OccurrenceGraph.Site ps ≃ OccurrenceGraph.Site ([] :: ps) where
  toFun u := ⟨u.1.succ, u.2⟩
  invFun v := by
    rcases v with ⟨i, j⟩
    refine Fin.cases ?_ (fun k j => ⟨k, j⟩) i j
    intro j
    exact Fin.elim0 j
  left_inv := by
    rintro ⟨i, j⟩
    rfl
  right_inv := by
    rintro ⟨i, j⟩
    refine Fin.cases ?_ (fun k j => rfl) i j
    intro j
    exact Fin.elim0 j

private theorem padSiteEquivList_forward {A : Type} [DecidableEq A]
    (ps : List (Poly A)) (cut : ℕ → A → Bool) (u v : OccurrenceGraph.Site ps) :
    OccurrenceGraph.forward ([] :: ps) (padCut cut) (padSiteEquivList ps u) (padSiteEquivList ps v) ↔
      OccurrenceGraph.forward ps cut u v := by
  simp only [OccurrenceGraph.forward, padSiteEquivList, Equiv.coe_fn_mk, Fin.val_succ,
    OccurrenceGraph.term]
  constructor
  · rintro ⟨hidx, a, hu, hc, hv⟩
    have hvpos : v.1.val = u.1.val + 1 := by omega
    refine ⟨hvpos.symm, a, hu, ?_, hv⟩
    rw [hvpos] at hc ⊢
    exact hc
  · rintro ⟨hidx, a, hu, hc, hv⟩
    refine ⟨by omega, a, hu, ?_, hv⟩
    rw [← hidx] at hc ⊢
    exact hc

theorem padChain_incidence (c : ActiveChain) : Paper.incidence (padChain c) = Paper.incidence c := by
  unfold Paper.incidence Stage.degree
  congr 1
  change (OccurrenceGraph.graph ([] :: c.banks) (padCut c.cut)).degree =
    (OccurrenceGraph.graph c.banks c.cut).degree
  unfold Stage.degree
  let e := padSiteEquivList c.banks
  have hcard (u : OccurrenceGraph.Site c.banks) :
      ((OccurrenceGraph.graph ([] :: c.banks) (padCut c.cut)).neighbors (e u)).card =
        ((OccurrenceGraph.graph c.banks c.cut).neighbors u).card := by
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext w
    constructor
    · intro hw
      rw [Finset.mem_map]
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [OccurrenceGraph.adjacent] at hw ⊢
      rw [← e.apply_symm_apply w] at hw
      exact hw.imp (padSiteEquivList_forward c.banks c.cut u (e.symm w)).mp
        (padSiteEquivList_forward c.banks c.cut (e.symm w) u).mp
    · intro hw
      rw [Finset.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [OccurrenceGraph.adjacent] at hv ⊢
      exact hv.imp (padSiteEquivList_forward c.banks c.cut u v).mpr
        (padSiteEquivList_forward c.banks c.cut v u).mpr
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [← e.apply_symm_apply v, hcard (e.symm v)]
    exact Finset.le_sup (f := fun u => ((OccurrenceGraph.graph c.banks c.cut).neighbors u).card)
      (Finset.mem_univ _)
  · apply Finset.sup_le
    intro u _
    rw [← hcard u]
    exact Finset.le_sup
      (f := fun v => ((OccurrenceGraph.graph ([] :: c.banks) (padCut c.cut)).neighbors v).card)
      (Finset.mem_univ _)

theorem padChain_well_formed {c : ActiveChain} (h : BellWellFormed c) :
    BellWellFormed (padChain c) := by
  constructor
  · intro j p hp t ht w hw b hb
    cases j with
    | zero =>
      change ([] :: c.banks)[0]? = some p at hp
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst p
      exact (List.not_mem_nil ht).elim
    | succ k =>
      change ([] :: c.banks)[k + 1]? = some p at hp
      simp only [List.getElem?_cons_succ] at hp
      cases b with
      | zero => simp [padChain, padCut] at hb
      | succ b =>
        cases b with
        | zero => simp [padChain, padCut] at hb
        | succ m =>
          have hcut : c.cut (m + 1) w = true := by simpa [padChain, padCut] using hb
          rcases h.1 k p hp t ht w hw (m + 1) hcut with h1 | h2 <;> omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.not_mem_nil
    · exact h.2 p hp

theorem padRound_arity {s : RoundState} (h : ArityTen s) : ArityTen (padRound s) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · intro t ht
    exact (List.not_mem_nil ht).elim
  · exact h p hp

private theorem boundary_rename_eq {A : Type} [DecidableEq A] {S T : Finset A} (h : S = T)
    (e : ↥S ≃ ↥T) (he : ∀ x, (e x).val = x.val) (f : A → Bool) :
    (TerminalChain.boundary (fun a : ↥S => f a.val)).rename e.toEmbedding =
    TerminalChain.boundary (fun a : ↥T => f a.val) := by
  subst h
  have hrefl : e.toEmbedding = Function.Embedding.refl ↥S := by
    ext x
    exact he x
  rw [hrefl]
  cases hb : TerminalChain.boundary (fun a : ↥S => f a.val) with
  | mk gs hgs =>
    simp only [Layer.rename]
    congr 1
    have hgate : Gate.rename (Function.Embedding.refl ↥S) = id :=
      funext fun g => by cases g <;> simp [Gate.rename]
    simp [hgate]

private theorem gate_rename_comp {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I ↪ J) (f : J ↪ K) (g : Gate I) :
    (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename, Finset.map_map]

private theorem padChain_steps (c : ActiveChain) :
    (padChain c).steps =
      ⟨[], TerminalChain.boundary (fun _ : (padChain c).Register => false)⟩ ::
        c.steps.map (renameStep (padRegEquiv c)) := by
  have hbank (p : {p // p ∈ c.banks}) :
      (padChain c).restrictBank ⟨p.val, List.mem_cons_of_mem _ p.property⟩ =
        (c.restrictBank p).map (List.map (padRegEquiv c)) := by
    simp only [ActiveChain.restrictBank, padRegEquiv, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro t _
    apply List.map_congr_left
    intro a _
    rfl
  have hzip : ∀ (k : ℕ) (xs : List {p // p ∈ c.banks}),
      (xs.map fun p => (⟨p.val, List.mem_cons_of_mem _ p.property⟩ : {p // p ∈ (padChain c).banks})).zipIdx (k + 1) =
        (xs.zipIdx k).map fun (p, i) => (⟨p.val, List.mem_cons_of_mem _ p.property⟩, i + 1) := by
    intro k xs
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.zipIdx_cons, ih (k + 1)]
  have hhead_att : (padChain c).banks.attach =
      ⟨[], List.mem_cons_self⟩ ::
        c.banks.attach.map (fun p => ⟨p.val, List.mem_cons_of_mem _ p.property⟩) := by
    change ([] :: c.banks).attach = _
    rw [List.attach_cons]
  rw [ActiveChain.steps, hhead_att, List.zipIdx_cons, List.map_cons, hzip 0 c.banks.attach,
    List.map_map, ActiveChain.steps, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, i⟩ _
  simp only [Function.comp_def, renameStep]
  congr 1
  · exact hbank p
  · change TerminalChain.boundary (fun a : ↥(padChain c).wires => padCut c.cut (i + 1 + 1) a.val) =
      (TerminalChain.boundary (fun a : ↥c.wires => c.cut (i + 1) a.val)).rename (padRegEquiv c).toEmbedding
    exact (boundary_rename_eq (padChain_wires c).symm (padRegEquiv c) (fun _ => rfl)
      (fun a => c.cut (i + 1) a)).symm

private theorem retain_rename_comm (s : RoundState) (st : TerminalChain.Step s.chain.Register) :
    retain s.spectators (renameStep (padRegEquiv s.chain) st) =
      renameStep (padOldEquiv s) (retain s.spectators st) := by
  cases st with
  | mk b l =>
    simp only [retain, renameStep, padOldEquiv, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp_def, List.map_map]
      apply List.map_congr_left
      intro x _
      rfl
    · cases l with
      | mk gs hgs =>
        simp only [parallelLayer, idle, Layer.rename, List.map_nil, List.append_nil, List.map_map]
        congr 1
        apply List.map_congr_left
        intro g _
        simp only [Function.comp_def, gate_rename_comp]
        rfl

private theorem padRound_steps (s : RoundState) :
    (padRound s).steps =
      retain s.spectators ⟨[], TerminalChain.boundary (fun _ : (padChain s.chain).Register => false)⟩ ::
        s.steps.map (renameStep (padOldEquiv s)) := by
  change (padChain s.chain).steps.map (retain s.spectators) = _
  rw [padChain_steps, List.map_cons, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro st _
  exact retain_rename_comm s st

private theorem pad_head_action (s : RoundState) (ψ : Ket (padRound s).old.Wire) :
    TerminalChain.action
      (retain s.spectators ⟨[], TerminalChain.boundary (fun _ : (padChain s.chain).Register => false)⟩)
      ψ = ψ := by
  have hbank : NativeBank.action
      (retain s.spectators ⟨[], TerminalChain.boundary (fun _ : (padChain s.chain).Register => false)⟩).bank
      ψ = ψ := by
    funext x
    simp [retain, NativeBank.action, Bank.eval, Slots.phase]
  have hgates :
      (retain s.spectators ⟨[], TerminalChain.boundary (fun _ : (padChain s.chain).Register => false)⟩).boundary.gates =
        [] := by
    simp [retain, parallelLayer, idle, Layer.rename, TerminalChain.boundary]
  rw [TerminalChain.action, hbank, run_cons, run_nil, hgates, sweep_nil]

private theorem relabel_sumEmpty {A : Type} (ψ : Ket A) :
    relabel (Equiv.sumEmpty A Empty) (tensor ψ (NativeBank.basis fun _ : Empty => false)) = ψ := by
  funext x
  simp only [relabel, tensor, NativeBank.basis]
  have h : (x ∘ ⇑(Equiv.sumEmpty A Empty)) ∘ Sum.inr = fun _ => false := by
    funext e; exact Empty.elim e
  rw [ite_eq_left h]
  simp [Function.comp_def]

private theorem relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := rfl

/-- Zero-cost pass prepending an empty bank to the active chain. -/
def padPass (s : RoundState) : Paper.Composition.Pass s.model (padRound s).model where
  resource := ⟨Empty, inferInstance, inferInstance⟩
  layout := (Equiv.sumEmpty s.old.Wire Empty).trans (padOldEquiv s)
  prep := []
  before := []
  after := []
  unprep := []
  transcript := NativeBank.basis fun _ => false
  restores := rfl
  correct := by
    intro ψ
    change run [] (TerminalChain.execute (padRound s).steps
      (run [] (relabel ((Equiv.sumEmpty s.old.Wire Empty).trans (padOldEquiv s))
        (tensor ψ (run [] (NativeBank.basis fun _ : Empty => false)))))) =
      relabel ((Equiv.sumEmpty s.old.Wire Empty).trans (padOldEquiv s))
        (tensor (TerminalChain.execute s.steps ψ) (NativeBank.basis fun _ : Empty => false))
    rw [run_nil, run_nil, run_nil, relabel_trans, relabel_trans, relabel_sumEmpty, relabel_sumEmpty,
      padRound_steps]
    change TerminalChain.execute (s.steps.map (renameStep (padOldEquiv s)))
      (TerminalChain.action
        (retain s.spectators ⟨[], TerminalChain.boundary (fun _ : (padChain s.chain).Register => false)⟩)
        (relabel (padOldEquiv s) ψ)) = _
    rw [pad_head_action, rename_execute]

theorem padPass_cliffords (s : RoundState) : (padPass s).cliffords :=
  ⟨by simp [padPass, CliffordProgram], by simp [padPass, CliffordProgram]⟩

/-- The empty-bank prepend pass requires no factory resources at any budget. -/
def padPass_factory (s : RoundState) (budget : ℕ) :
    FactorySplit (run (padPass s).prep (Relay.vacuum (padPass s).resource.Wire)) budget true where
  prepare := []
  finish := Pivots.NamedClocks.idleClocks Empty 1
  startCleanup := Pivots.NamedClocks.idleClocks Empty 1
  cleanup := []
  prep_depth := Nat.zero_le _
  cleanup_depth := Nat.zero_le _
  cleanup_clocks _ := Factory.Schedule.TreeClock.ExitClocks.nil
  prepared := Pivots.NamedClocks.idleClocks_exact _ _
  restored := Pivots.NamedClocks.idleClocks_exact _ _

private theorem budget_pos (c : ActiveChain) : 0 < degreeBudget c :=
  Nat.mul_pos (by unfold envelopeBase; omega) (Nat.succ_pos _)

private theorem steps_count (s : RoundState) : s.steps.length = s.chain.banks.length := by
  change (s.chain.steps.map (retain s.spectators)).length = _
  rw [List.length_map, s.chain.steps_length]

private theorem padded_numbered_round (s : RoundState) (valid : BellWellFormed s.chain)
    (arity : ArityTen s) : Nonempty (PhysicalRound s (physicalExtra s)) := by
  classical
  have localArity (v : OccurrenceGraph.Site s.chain.banks) :
      (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
    arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
  have positive (q : BlockSite s.chain.banks) : 0 < (atSite s.chain.banks q).axes.length := by
    rw [← occurrence_old s.chain.banks q]
    exact valid.positive (occurrenceOf s.chain.banks q)
  choose record branches using measured_factorization s positive valid.1
    (routed_factors_of_recorded_blocks s (recorded_block_factors s))
  exact ⟨PhysicalRound.ofPhysicalBasisBranches s localArity record
    (fun x r => branches r (NativeBank.basis x))⟩

/-- After reaching three banks, prepend an empty bank and run one pairing
round. The resulting three-bank chain has a cubic head bank and degree at
most seven (hence eight) on all banks, at the same layout-mass envelope. -/
theorem finish_numbered_eight_rounds_with {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (d : ℕ) (boundDegree : 8 ≤ d)
    (shortDegree : ∀ t : RoundState, RoundOf seed t.chain → ArityTen t → t.chain.banks.length ≤ 2 →
      ∀ st ∈ t.steps, Bank.degreeLE st.bank d) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank d) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.head? = some st → Bank.degreeLE st.bank 3) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain)^(2*(4^(passCount s.chain.banks.length+1)-1)) := by
  obtain ⟨last, ⟨chain⟩, reached, bound, stop, degree, mass⟩ :=
    finish_numbered_rounds_with_bounds s initial reachable arity valid (numbered_contractions seed)
  by_cases two : last.chain.banks.length ≤ 2
  · have exponent : 2*(4^passCount s.chain.banks.length-1) ≤
        2*(4^(passCount s.chain.banks.length+1)-1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ _)) _)
    refine ⟨last, ⟨chain⟩, bound, shortDegree last reached bound two, stop,
      Or.inl ((steps_count last).le.trans two), mass.trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (budget_pos s.chain) exponent)
  · have three : last.chain.banks.length = 3 := by omega
    let p := padRound last
    have pValid : BellWellFormed p.chain := padChain_well_formed (reached.bell_well_formed valid)
    have pArity : ArityTen p := padRound_arity bound
    obtain ⟨round⟩ := padded_numbered_round p pValid pArity
    let t := nextRound p (physicalExtra p)
    have next_count : t.chain.banks.length ≤ 3 := by
      change (Placement.nextChain p.chain.banks p.chain.cut).banks.length ≤ 3
      have hlen : p.chain.banks.length = 4 := by
        change ([] :: last.chain.banks).length = 4
        simp [three]
      simpa only [Placement.next_count, hlen] using (show pairCount 4 ≤ 3 by decide)
    have pBudget : degreeBudget p.chain = degreeBudget last.chain := by
      unfold degreeBudget
      exact congrArg (envelopeBase * ·) (padChain_incidence last.chain)
    have size : layoutMass t ≤ layoutMass last * (degreeBudget last.chain)^6 := by
      have hstep : layoutMass t ≤ layoutMass p * (degreeBudget p.chain)^6 :=
        layout_mass_step p t rfl pArity (direct_next_width p _ (physicalFactoryLayout p) pArity)
      simpa only [p, padRound_layoutMass, pBudget] using hstep
    let chainPadded := chain.snoc (padPass last) (padPass_cliffords last) (padPass_factory last 35)
    refine ⟨t, ⟨chainPadded.snoc round.pass round.pass_cliffords round.splitFactory⟩,
      Placement.next_degree p.chain.banks p.chain.cut,
      (fun st h => Bank.degree_mono (physical_padded_three_degree_eight p last.chain.banks rfl three st h)
        boundDegree),
      next_count,
      Or.inr (physical_padded_three_head_cubic p last.chain.banks rfl three),
      size.trans ?_⟩
    refine (Nat.mul_le_mul mass (Nat.pow_le_pow_left degree _)).trans_eq ?_
    rw [← pow_mul, Nat.mul_assoc, ← pow_add, pow_succ 4]
    congr 2
    have one : 1 ≤ 4^passCount s.chain.banks.length := Nat.one_le_pow _ _ (by decide)
    omega

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Connect the exact seeded chain to the eight-clock terminal compiler,
exposing a cubic head bank on three-bank terminal chains at the same
total-wire envelope `sourceWidth147 q`. -/
theorem encoded_eight_rounds_with_arity (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true) :
    ∃ last : RoundState, Nonempty (PreparedChain (flagged label p) last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank 8) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.head? = some st → Bank.degreeLE st.bank 3) ∧
      Turn.twelveClockWidth (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
        (last.steps.map fun st => st.bank.length).sum) ≤ sourceWidth147 q := by
  obtain ⟨record, correct⟩ := Seed.Native.Spatial.native_contracts q
  let start : PreparedChain (flagged label p) (Seed.Native.Spatial.source q) :=
    ⟨Chain.first encoded, cliff, factory⟩
  let seed := Seed.Native.Spatial.roundState q
  have seedDegree : ∀ b ∈ seed.chain.banks, Bank.degreeLE b 8 := by
    intro b hb
    exact Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) b hb) (by decide)
  have arity : ArityTen seed := fun b hb => Bank.degree_mono (seedDegree b hb) (by decide)
  obtain ⟨last, full, arityLast, shortArity, small, head, mass⟩ := finish_numbered_eight_rounds_with seed
    (start.snoc (Seed.Native.Spatial.pass q record correct)
      (Seed.Native.Spatial.pass_cliffords q record correct) (SeedFactorySplit.spatial q record correct))
    RoundOf.first arity (seeded_well_formed q) 8 le_rfl
    (fun t reach _ short => physical_degree_of_chain t 8 (reach.small_degree_eight seedDegree short))
  have capped : layoutMass last ≤ layoutMass seed *
      (degreeBudget seed.chain)^(32*(seed.chain.banks.length+1)^2) := by
    apply mass.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (budget_pos _)
    have h := passCount_square seed.chain.banks.length
    rw [pow_succ 4]
    omega
  exact ⟨last, full, arityLast, shortArity, small, head, terminal_width_from_mass last capped⟩

end
end DepthReduction.Efficient.ProbeSix
