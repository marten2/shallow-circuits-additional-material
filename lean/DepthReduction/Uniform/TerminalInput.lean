module

public import DepthReduction.Uniform.TerminalCompose
public import DepthReduction.RoundComposition
public import DepthReduction.Efficient.HadamardFusion
public import Mathlib.Data.List.NodupEquivFin

/-! # Numbering the manuscript's terminal input

The active coordinates are ordered by their last occurrences in the
literal stream. The names come from the actual active banks, including
repeated occurrences, before the compiler restricts to their finite
support. This gives an exact boundary specification for a bounded
generator of the preceding passes. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalInput

open Circuit TerminalChain Paper.Composition TerminalOriginTape

/-- Keep only occurrences whose name is absent from the later suffix.
This form only needs indexed reads and an equality test on names. -/
def lastOccurrences {α : Type} [DecidableEq α] (raw : List α) : List (α × ℕ) :=
  raw.zipIdx.filter fun p => decide (p.1 ∉ raw.drop (p.2+1))

theorem lastOccurrences_names {α : Type} [DecidableEq α] (raw : List α) :
    (lastOccurrences raw).map Prod.fst = raw.dedup := by
  induction raw with
  | nil => rfl
  | cons a raw ih =>
    have shift :
        ((raw.zipIdx 1).filter (fun p => decide (p.1 ∉ (a::raw).drop (p.2+1)))).map Prod.fst =
          (lastOccurrences raw).map Prod.fst := by
      rw [List.zipIdx_succ, List.filter_map, List.map_map]
      rfl
    by_cases h : a ∈ raw
    · simp only [lastOccurrences, List.zipIdx_cons, List.filter_cons, List.drop_succ_cons,
        List.drop_zero, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
        List.dedup_cons_of_mem h]
      exact shift.trans ih
    · simp only [lastOccurrences, List.zipIdx_cons, List.filter_cons, List.drop_succ_cons,
        List.drop_zero, h, not_false_eq_true, decide_true, ite_true, List.map_cons,
        List.dedup_cons_of_notMem h]
      exact congrArg (a::·) (shift.trans ih)

theorem mem_lastOccurrences {α : Type} [DecidableEq α] (raw : List α) (a : α) (i : ℕ) :
    (a,i) ∈ lastOccurrences raw ↔ raw[i]? = some a ∧ a ∉ raw.drop (i+1) := by
  simp [lastOccurrences, List.mk_mem_zipIdx_iff_getElem?]

private theorem pairRank {α : Type} [DecidableEq α] (pairs : List (α × ℕ))
    (unique : (pairs.map Prod.fst).Nodup)
    (asc : pairs.Pairwise (fun a b => a.2 < b.2)) (a : α) (i : ℕ)
    (ha : (a,i) ∈ pairs) :
    (pairs.map Prod.fst).idxOf a = (pairs.filter (fun p => p.2 < i)).length := by
  induction pairs with
  | nil => simp at ha
  | cons b ps ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp unique
    obtain ⟨before, ascTail⟩ := List.pairwise_cons.mp asc
    rcases List.mem_cons.mp ha with eq | inside
    · subst b
      have h : (ps.filter (fun p => p.2 < i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have strict := before p hp
        simp only [decide_eq_true_eq]
        omega
      simp [h]
    · have low := before (a,i) inside
      have sep : b.1 ≠ a := by
        intro eq
        apply absent
        exact List.mem_map.mpr ⟨(a,i), inside, eq.symm⟩
      simp only [List.map_cons, List.idxOf_cons_ne _ sep, List.filter_cons, low,
        decide_true, ite_true, List.length_cons, ih nd ascTail inside]

/-- The index of a name is the count of retained last occurrences
before its own. A bounded generator can obtain these two quantities
with nested scans of the same read-only name stream. -/
theorem lastOccurrences_rank {α : Type} [DecidableEq α] (raw : List α) (a : α) (i : ℕ)
    (atLast : (a,i) ∈ lastOccurrences raw) :
    raw.dedup.idxOf a = ((lastOccurrences raw).filter (fun p => p.2 < i)).length := by
  rw [← lastOccurrences_names]
  apply pairRank _ ?_ ?_ a i atLast
  · rw [lastOccurrences_names]
    exact List.nodup_dedup _
  · apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    intro j k hj hk h
    simpa [List.getElem_zipIdx] using h


/-- The raw table of names may contain repetitions. Removing earlier
occurrences fixes an order independent of `Finset.toList`. -/
def activeNames (c : ActiveChain) : List c.Name :=
  (c.banks.flatMap List.flatten).dedup

theorem activeNames_mem (c : ActiveChain) (a : c.Name) :
    a ∈ activeNames c ↔ a ∈ c.wires := by
  simp [activeNames, ActiveChain.wires]

theorem activeNames_toFinset (c : ActiveChain) :
    (activeNames c).toFinset = c.wires := by
  ext a
  exact (List.mem_toFinset.trans (activeNames_mem c a))

def activeDepthLayout (c : ActiveChain) : c.Register ≃ Fin (activeNames c).length :=
  (Equiv.subtypeEquivRight (fun a => (activeNames_mem c a).symm)).trans
    ((List.nodup_dedup _).getEquiv _).symm

theorem activeDepthLayout_val (c : ActiveChain) (a : c.Register) :
    (activeDepthLayout c a).val = (activeNames c).idxOf a.val := rfl

theorem activeDepthLayout_symm (c : ActiveChain) (i : Fin (activeNames c).length) :
    ((activeDepthLayout c).symm i).val = (activeNames c).get i := rfl

/-- Encode each term using only the ordered set of active names and
their occurrences in the source term. -/
def indexedBank (c : ActiveChain) (p : Bank.Poly c.Name) : List (List ℕ) :=
  p.map (List.map ((activeNames c).idxOf))

private theorem indexedBank_restrict (c : ActiveChain) (p : {p // p ∈ c.banks}) :
    ((c.restrictBank p).map (List.map (activeDepthLayout c))).map (List.map Fin.val) =
      indexedBank c p.val := by
  simp only [List.map_map, Function.comp_def, activeDepthLayout_val, indexedBank]
  unfold ActiveChain.restrictBank
  let idx := (activeNames c).idxOf
  calc
    _ = (p.val.attach.map Subtype.val).map (List.map idx) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, List.map_map]
      calc
        _ = (t.val.attach.map Subtype.val).map idx := by simp only [List.map_map]; rfl
        _ = _ := by rw [List.attach_map_subtype_val]
    _ = _ := by rw [List.attach_map_subtype_val]

/-- Number the retained spectator block after the active block. None of
the monomial literals is routed to one of those spectator wires. -/
def retainedLayout (c : ActiveChain) (v : Register) {m : ℕ} (spectator : v.Wire ≃ Fin m) :
    (c.Register ⊕ v.Wire) ≃ Fin ((activeNames c).length+m) :=
  (Equiv.sumCongr (activeDepthLayout c) spectator).trans finSumFinEquiv

theorem retainedLayout_inl (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (a : c.Register) :
    (retainedLayout c v spectator (.inl a)).val = (activeNames c).idxOf a.val := rfl

theorem retainedLayout_inr (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (a : v.Wire) :
    (retainedLayout c v spectator (.inr a)).val = (activeNames c).length+(spectator a).val := rfl

noncomputable def retainedSteps (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) : List (Step (Fin ((activeNames c).length+m))) :=
  (c.steps.map (retain v)).map (renameStep (retainedLayout c v spectator))

/-- Retaining and numbering the manuscript input leaves the literal
order intact and maps every literal to its next compiler wire. -/
theorem retainedSteps_bank_ids (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) :
    ((retainedSteps c v spectator).map (fun st => st.bank.map (List.map Fin.val))) =
      c.banks.map (indexedBank c) := by
  unfold retainedSteps ActiveChain.steps
  simp only [List.map_map, Function.comp_def, renameStep, retain]
  calc
    _ = (c.banks.attach.zipIdx.map Prod.fst).map (fun p => indexedBank c p.val) := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨p, i⟩ _
      simp only [Function.comp_apply, retainedLayout_inl]
      simpa only [List.map_map, Function.comp_def, activeDepthLayout_val] using indexedBank_restrict c p
    _ = (c.banks.attach.map Subtype.val).map (indexedBank c) := by
      rw [List.zipIdx_map_fst, List.map_map]
      rfl
    _ = _ := by rw [List.attach_map_subtype_val]

theorem retainedSteps_degree (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    ∀ st ∈ retainedSteps c v spectator, Bank.degreeLE st.bank 12 := by
  intro st hst term ht
  obtain ⟨retained, hr, rfl⟩ := List.mem_map.mp hst
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  change term ∈ (s.bank.map (List.map Sum.inl)).map (List.map (retainedLayout c v spectator)) at ht
  rw [List.map_map] at ht
  obtain ⟨original, hOriginal, rfl⟩ := List.mem_map.mp ht
  simpa only [Function.comp_apply, List.length_map] using c.steps_degree bounded s hs original hOriginal

/-- The raw monomial tapes required by the checked terminal queries,
in their exact position and wire layout in the manuscript. -/
theorem retainedSteps_tapes (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) :
    ((retainedSteps c v spectator).map
      (fun st => rawTape ((activeNames c).length+m) (st.bank.map (List.map Fin.val)))) =
        c.banks.map (fun p => rawTape ((activeNames c).length+m) (indexedBank c p)) := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map (rawTape ((activeNames c).length+m))) (retainedSteps_bank_ids c v spectator)

theorem retainedSteps_execute (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (ψ : Ket (c.Register ⊕ v.Wire)) :
    execute (retainedSteps c v spectator) (relabel (retainedLayout c v spectator) ψ) =
      relabel (retainedLayout c v spectator) (execute (c.steps.map (retain v)) ψ) :=
  rename_execute _ _ _

/-- The complete numbered terminal clock code keeps the existing
terminal depth bound for the actual retained steps. -/
theorem retainedSteps_depth (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    (TerminalCompose.terminalChainCode (retainedSteps c v spectator)).clocks.length ≤ 4*bankDepthBound := by
  have h := TerminalCompose.terminalChainCode_depth_bound (retainedSteps c v spectator)
    (retainedSteps_degree c v spectator bounded)
  have count : (retainedSteps c v spectator).length ≤ 4 := by
    simpa [retainedSteps, c.steps_length] using bounded.1
  exact h.trans (Nat.mul_le_mul_right _ count)

section Boundary

open HadamardFusion

/-- The streamable boundary chart enumerates the wires satisfying the
cut predicate in increasing physical order. -/
def sortedBoundary {n : ℕ} (cut : Fin n → Bool) : Layer (Fin n) :=
  ⟨((List.finRange n).filter cut).map Gate.H,
    List.pairwise_map.mpr (((List.nodup_finRange n).filter cut).imp (by
      intro a b h
      simpa [Gate.support] using h))⟩

def sortedBoundaryRow {n : ℕ} (cut : Fin n → Bool) : List GateCode :=
  ((List.finRange n).filter cut).map (fun i => .H i.val)

theorem sortedBoundaryRow_encode {n : ℕ} (cut : Fin n → Bool) :
    (sortedBoundary cut).gates.map GateCode.encode = sortedBoundaryRow cut := by
  simp only [sortedBoundary, sortedBoundaryRow, List.map_map]
  rfl

private theorem pure_clock_equal {W : Type} [DecidableEq W] (s t : Layer W)
    (hs : Pure s) (ht : Pure t) (ports : (wires s.gates).toFinset = (wires t.gates).toFinset)
    (ψ : Ket W) : run [s] ψ = run [t] ψ := by
  have hIdle : Pure (idle : Layer W) := by simp [HadamardFusion.Pure, idle]
  have same : fuse s idle = fuse t idle := by rw [fuse, fuse, ports]
  have eq := congrArg (fun l => run [l] ψ) same
  rw [fuse_run _ _ hs hIdle, fuse_run _ _ ht hIdle] at eq
  simpa [run_singleton, idle, sweep_nil] using eq

private theorem wireNames_mapH {W : Type} [DecidableEq W] (ws : List W) :
    wires (ws.map Gate.H) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wires] at *

theorem sortedBoundary_action {n : ℕ} (cut : Fin n → Bool) (ψ : Ket (Fin n)) :
    run [sortedBoundary cut] ψ = run [TerminalChain.boundary cut] ψ := by
  apply pure_clock_equal
  · intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · simp only [sortedBoundary, TerminalChain.boundary, wireNames_mapH]
    ext p
    simp

/-- The actual retained step's cut differs from its active cut only by
zero bits on the spectator coordinates. -/
def retainedCut (c : ActiveChain) (v : Register) {m : ℕ} (spectator : v.Wire ≃ Fin m)
    (k : ℕ) (i : Fin ((activeNames c).length+m)) : Bool :=
  match (retainedLayout c v spectator).symm i with
  | .inl a => c.cut k a.val
  | .inr _ => false

/-- Moving a cut to the retained chart and ordering its Hadamards
preserves the exact outcome on the entire physical data register. -/
theorem retainedCut_action (c : ActiveChain) (v : Register) {m : ℕ}
    (spectator : v.Wire ≃ Fin m) (k : ℕ)
    (p : Bank.Poly c.Register) (ψ : Ket (Fin ((activeNames c).length+m))) :
    let step : Step c.Register := ⟨p, TerminalChain.boundary (fun a => c.cut k a.val)⟩
    run [sortedBoundary (retainedCut c v spectator k)] ψ =
      run [(renameStep (retainedLayout c v spectator) (retain v step)).boundary] ψ := by
  let e := retainedLayout c v spectator
  let wiresOn := (Finset.univ.filter (fun a : c.Register => c.cut k a.val)).toList
  let labels := wiresOn.map (fun a => e (.inl a))
  let actual := (renameStep e (retain v
    (⟨p, TerminalChain.boundary (fun a => c.cut k a.val)⟩ : Step c.Register))).boundary
  have ha : actual.gates = labels.map Gate.H := by
    change (((wiresOn.map Gate.H).map (Gate.rename Function.Embedding.inl) ++ []).map
      (Gate.rename e.toEmbedding)) = _
    simp only [List.append_nil, List.map_map, labels]
    rfl
  change run [sortedBoundary (retainedCut c v spectator k)] ψ = run [actual] ψ
  apply pure_clock_equal
  · intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · intro g hg
    rw [ha] at hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · simp only [ha, sortedBoundary, wireNames_mapH]
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, labels, List.mem_map,
      wiresOn, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro h
      cases z : e.symm j with
      | inl a =>
        refine ⟨a, ?_, ?_⟩
        · change retainedCut c v spectator k j = true at h
          simpa [retainedCut, e, z] using h
        · rw [← z]
          exact e.apply_symm_apply j
      | inr a =>
        change retainedCut c v spectator k j = true at h
        simp [retainedCut, e, z] at h
    · rintro ⟨a, ha, rfl⟩
      simpa [retainedCut, e] using ha

end Boundary

end DepthReduction.Uniform.TerminalInput
