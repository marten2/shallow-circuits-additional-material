module

public import DepthReduction.Efficient.SeedFactorySplit
public import DepthReduction.Efficient.RelayEntrancePrefill
public import DepthReduction.CircuitInverseCompact

/-! # Splitting the spatial seed into a depth-3 prefix and Clifford tail

In `Seed.Native.Spatial.prepare p`, clocks 0 and 1 consist exclusively of
Hadamard and copy layers (all reflections), clock 2 contains the source layer
(which may carry `T` gates) and `S` gates, and clocks `≥ 3` together with
`graph p` are purely Clifford. Moving the Clifford tail into `finish` and its
inverse into `startCleanup` leaves a preparation prefix of depth `≤ 3` whose
compact native inverse has depth `≤ 6`, fitting both preparation and cleanup
inside any budget `≥ 7`.
-/

@[expose] public section

namespace DepthReduction.Efficient.SeedSpatialSplit

open Circuit NativeBank
open Paper.Composition
open Pivots (NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)
open Pairing.PreparationUndo (Reflection reflectionProgram reverse reflection_append
  reflection_rename reflection_parallel)
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel map_clifford scatter_clifford)

noncomputable section

section Combinators

variable {R : Type} [DecidableEq R] [Fintype R]

/-- Split a factory preparation `pre ++ tail` whose tail is Clifford by moving
`tail` into `finish` and `Inverse.program tail` into `startCleanup`. -/
def splitTail {budget : ℕ} (pre tail u : Program R)
    (htail : IsClifford tail)
    (hp : depth pre ≤ budget)
    (hu : depth (idle :: u) ≤ budget)
    (cancel : run u (run pre (Relay.vacuum R)) = Relay.vacuum R) :
    FactorySplit (run (pre ++ tail) (Relay.vacuum R)) budget true where
  prepare := pre
  finish := (NamedClocks.idleClocks R 1).append (NamedClocks.ofClifford tail htail)
  startCleanup := (NamedClocks.ofClifford (Inverse.program tail) (Pivots.inverse_clifford tail htail)).append
    (NamedClocks.idleClocks R 1)
  cleanup := idle :: u
  prep_depth := hp
  cleanup_depth := hu
  cleanup_clocks _ := ExitClocks.frontIdle _
  prepared := by
    rw [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact, run_append]
  restored := by
    rw [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact, run_append, Inverse.cancel,
      run_cons, show idle.gates = [] from rfl, sweep_nil, cancel]

/-- Variant of `splitTail` appending a trailing `idle` layer to `prepare`.
Its reversed preparation starts with `idle`, so both `ExitClocks (reverse prepare)`
and `EntranceClocks budget prepare` hold immediately. -/
def splitTailWithBackIdle {budget : ℕ} (pre tail u : Program R)
    (htail : IsClifford tail)
    (hp : depth (pre ++ [idle]) ≤ budget)
    (hu : depth (idle :: u) ≤ budget)
    (cancel : run u (run pre (Relay.vacuum R)) = Relay.vacuum R) :
    FactorySplit (run (pre ++ tail) (Relay.vacuum R)) budget true where
  prepare := pre ++ [idle]
  finish := (NamedClocks.idleClocks R 1).append (NamedClocks.ofClifford tail htail)
  startCleanup := (NamedClocks.ofClifford (Inverse.program tail) (Pivots.inverse_clifford tail htail)).append
    (NamedClocks.idleClocks R 1)
  cleanup := idle :: u
  prep_depth := hp
  cleanup_depth := hu
  cleanup_clocks _ := ExitClocks.frontIdle _
  prepared := by
    rw [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact, run_append, run_singleton,
      show (idle : Layer R).gates = [] from rfl, sweep_nil, run_append]
  restored := by
    rw [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact, run_append, Inverse.cancel,
      run_cons, show idle.gates = [] from rfl, sweep_nil, cancel]

omit [Fintype R] in
theorem reverse_append_idle (pre : Program R) :
    reverse (pre ++ [idle]) = idle :: reverse pre := by
  simp [reverse, Inverse.reversed, idle]

theorem splitTailWithBackIdle_reverse_exit {budget : ℕ} (pre tail u : Program R)
    (htail : IsClifford tail)
    (hp : depth (pre ++ [idle]) ≤ budget)
    (hu : depth (idle :: u) ≤ budget)
    (cancel : run u (run pre (Relay.vacuum R)) = Relay.vacuum R) :
    ExitClocks (reverse (splitTailWithBackIdle pre tail u htail hp hu cancel).prepare) := by
  change ExitClocks (reverse (pre ++ [idle]))
  rw [reverse_append_idle]
  exact ExitClocks.frontIdle _

theorem splitTailWithBackIdle_entrance_clocks {budget : ℕ} (pre tail u : Program R)
    (htail : IsClifford tail)
    (hp : depth (pre ++ [idle]) ≤ budget)
    (hu : depth (idle :: u) ≤ budget)
    (cancel : run u (run pre (Relay.vacuum R)) = Relay.vacuum R) :
    Relay.EntrancePrefill.EntranceClocks budget
      (splitTailWithBackIdle pre tail u htail hp hu cancel).prepare := by
  change Relay.EntrancePrefill.EntranceClocks budget (pre ++ [idle])
  have hIdle : Factory.Schedule.TreeClock.tick (pre ++ [idle]) (budget - 1) = idle := by
    rw [Relay.EntrancePrefill.tick_eq_getD]
    have hlen : pre.length + 1 ≤ budget := by simpa [depth] using hp
    rcases eq_or_lt_of_le hlen with rfl | hlt
    · simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  constructor <;> (rw [hIdle]; simp [idle])

end Combinators

section Structural

private theorem parallel_nil_right {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (parallelLayer · idle) := by
  cases p <;> rfl

private theorem take_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (k : ℕ) (p : Program A) (q : Program B) :
    (parallel p q).take k = parallel (p.take k) (q.take k) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    cases p with
    | nil => simp [parallel, List.map_take]
    | cons a ps =>
      cases q with
      | nil => simp [parallel, List.map_take]
      | cons b qs => simp [parallel, ih]

private theorem drop_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (k : ℕ) (p : Program A) (q : Program B) :
    (parallel p q).drop k = parallel (p.drop k) (q.drop k) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    cases p with
    | nil => simp [parallel, List.map_drop]
    | cons a ps =>
      cases q with
      | nil =>
        rw [parallel_nil_right, ← List.map_drop, ← parallel_nil_right]
        rfl
      | cons b qs => simp [parallel, ih]

private theorem take_runTogether {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (k : ℕ) (p : (i : I) → Program (W i)) (is : List I) :
    (FamilyPreparation.runTogether W p is).take k =
      FamilyPreparation.runTogether W (fun i => (p i).take k) is := by
  induction is with
  | nil => simp [FamilyPreparation.runTogether]
  | cons i is ih =>
    change (parallel (p i) (FamilyPreparation.runTogether W p is)).take k =
      parallel ((p i).take k) (FamilyPreparation.runTogether W (fun j => (p j).take k) is)
    rw [take_parallel, ih]

private theorem drop_runTogether {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (k : ℕ) (p : (i : I) → Program (W i)) (is : List I) :
    (FamilyPreparation.runTogether W p is).drop k =
      FamilyPreparation.runTogether W (fun i => (p i).drop k) is := by
  induction is with
  | nil => simp [FamilyPreparation.runTogether]
  | cons i is ih =>
    change (parallel (p i) (FamilyPreparation.runTogether W p is)).drop k =
      parallel ((p i).drop k) (FamilyPreparation.runTogether W (fun j => (p j).drop k) is)
    rw [drop_parallel, ih]

private theorem take_together {W : Type} [DecidableEq W] (k m : ℕ) (p : Fin m → Program W) :
    (Seed.Native.Spatial.together m p).take k =
      Seed.Native.Spatial.together m (fun i => (p i).take k) := by
  unfold Seed.Native.Spatial.together FamilyPreparation.program
  classical
  rw [← List.map_take, take_parallel, take_runTogether, List.take_nil]

private theorem drop_together {W : Type} [DecidableEq W] (k m : ℕ) (p : Fin m → Program W) :
    (Seed.Native.Spatial.together m p).drop k =
      Seed.Native.Spatial.together m (fun i => (p i).drop k) := by
  unfold Seed.Native.Spatial.together FamilyPreparation.program
  classical
  rw [← List.map_drop, drop_parallel, drop_runTogether, List.drop_nil]

private theorem reflection_nil' {W : Type} [DecidableEq W] : reflectionProgram ([] : Program W) := by
  intro l hl
  exact False.elim (List.not_mem_nil hl)

private theorem reflection_allH (n : ℕ) : reflectionProgram [Seed.Native.allH n] := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
  trivial

private theorem reflection_plus (n : ℕ) : reflectionProgram (Seed.Native.Spatial.plus n) :=
  reflection_parallel (reflection_allH n) (reflection_allH n)

private theorem reflection_copy (n : ℕ) : reflectionProgram [Seed.Native.copy (n := n)] := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  unfold Seed.Native.copy at hg
  exact Pairing.PreparationUndo.reflection_scatter some _ (List.mem_singleton_self _) g hg

private theorem reflection_choi_take_two (p : Program (Fin n)) :
    reflectionProgram ((Seed.Native.choiProgram p).take 2) := by
  unfold Seed.Native.choiProgram
  have eq : (parallel [Seed.Native.allH n] ([] : Program (Fin n)) ++
      [Seed.Native.copy (n := n)] ++ parallel ([] : Program (Fin n)) p).take 2 =
      parallel [Seed.Native.allH n] ([] : Program (Fin n)) ++ [Seed.Native.copy (n := n)] := by
    simp [parallel]
  rw [eq]
  exact reflection_append (reflection_parallel (reflection_allH n) reflection_nil') (reflection_copy n)

private theorem reflection_runTogether {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (h : ∀ i ∈ is, reflectionProgram (p i)) :
    reflectionProgram (FamilyPreparation.runTogether W p is) := by
  induction is with
  | nil => exact reflection_nil'
  | cons i is ih =>
    exact reflection_parallel (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem reflection_together {W : Type} [DecidableEq W] (m : ℕ) (p : Fin m → Program W)
    (h : ∀ i, reflectionProgram (p i)) :
    reflectionProgram (Seed.Native.Spatial.together m p) := by
  unfold Seed.Native.Spatial.together FamilyPreparation.program
  classical
  exact reflection_rename _ (reflection_parallel (reflection_runTogether _ _ _ fun i _ => h i) reflection_nil')

/-- Clocks 0 and 1 of `Seed.Native.Spatial.prepare p` contain only Hadamard and copy
gates, hence form a reflection program. -/
theorem prepare_take_two_reflection (p : Program (Fin n)) :
    reflectionProgram ((Seed.Native.Spatial.prepare p).take 2) := by
  unfold Seed.Native.Spatial.prepare
  rw [take_parallel, take_together]
  apply reflection_parallel
  · apply reflection_together
    intro j
    unfold Seed.Native.Spatial.stageProgram
    rw [take_parallel, take_parallel, take_parallel, take_parallel, take_together]
    refine reflection_parallel (reflection_choi_take_two _)
      (reflection_parallel (reflection_together _ _ fun q => ?_)
        (reflection_parallel reflection_nil' (reflection_parallel reflection_nil' ?_)))
    · unfold Seed.Native.Spatial.railProgram
      split
      · exact reflection_nil'
      · rw [take_parallel]
        exact reflection_parallel (reflection_choi_take_two _) (reflection_choi_take_two _)
    · intro l hl
      exact reflection_plus n l (List.mem_of_mem_take hl)
  · intro l hl
    exact reflection_plus n l (List.mem_of_mem_take hl)

private theorem nil_clifford {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

private theorem drop_clifford {W : Type} [DecidableEq W] {p : Program W} (k : ℕ)
    (hp : IsClifford p) : IsClifford (p.drop k) := fun l hl => hp l (List.mem_of_mem_drop hl)

private theorem allH_clifford (n : ℕ) : IsClifford [Seed.Native.allH n] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
  intro h; cases h

private theorem runTogether_clifford {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (h : ∀ i ∈ is, IsClifford (p i)) :
    IsClifford (FamilyPreparation.runTogether W p is) := by
  induction is with
  | nil => exact nil_clifford
  | cons i is ih =>
    exact clifford_parallel _ _ (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem together_clifford {W : Type} [DecidableEq W] (m : ℕ) (p : Fin m → Program W)
    (h : ∀ i, IsClifford (p i)) :
    IsClifford (Seed.Native.Spatial.together m p) := by
  unfold Seed.Native.Spatial.together FamilyPreparation.program
  classical
  exact map_clifford _ (clifford_parallel _ _ (runTogether_clifford _ _ _ fun i _ => h i) nil_clifford)

private theorem middle_clifford (r : Seed.Rotation) :
    IsClifford (serial (Seed.Native.middle r)) := by
  intro l hl g hg i
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  cases r <;> simp [Seed.Native.middle] at hq <;> rcases hq with rfl | rfl | rfl <;> intro h <;> cases h

private theorem railProgram_clifford (r : Seed.Rotation) :
    IsClifford (Seed.Native.Spatial.railProgram r) := by
  unfold Seed.Native.Spatial.railProgram
  split
  · exact nil_clifford
  · exact clifford_parallel _ _
      (Relay.choi_clifford _ (middle_clifford r))
      (Relay.choi_clifford _ nil_clifford)

private theorem graph_clifford (p : Program (Fin n)) :
    IsClifford (Seed.Native.Spatial.graph p) := by
  unfold Seed.Native.Spatial.graph Seed.Native.Spatial.placed Seed.Native.Spatial.graphBasis
  classical
  apply map_clifford
  apply clifford_parallel _ _ _ nil_clifford
  apply clifford_append (scatter_clifford some)
  exact clifford_parallel _ _ nil_clifford (allH_clifford _)

/-- Clocks `≥ 3` of `Seed.Native.Spatial.prepare p` together with `graph p`
are purely Clifford (no `T` gates). -/
theorem prepare_drop_three_clifford (p : Program (Fin n)) :
    IsClifford ((Seed.Native.Spatial.prepare p).drop 3 ++ Seed.Native.Spatial.graph p) := by
  apply clifford_append _ (graph_clifford p)
  unfold Seed.Native.Spatial.prepare
  rw [drop_parallel, drop_together]
  apply clifford_parallel
  · apply together_clifford
    intro j
    unfold Seed.Native.Spatial.stageProgram
    rw [drop_parallel, drop_parallel, drop_parallel, drop_parallel, drop_together]
    have hchoi : (Seed.Native.choiProgram [p.get j]).drop 3 = [] :=
      List.drop_eq_nil_of_le (by simp [Seed.Native.choiProgram, parallel])
    have hplus : (Seed.Native.Spatial.plus n).drop 3 = [] :=
      List.drop_eq_nil_of_le (by simp [Seed.Native.Spatial.plus, parallel])
    rw [hchoi, hplus]
    refine clifford_parallel _ _ nil_clifford
      (clifford_parallel _ _ (together_clifford _ _ fun q => drop_clifford 3 (railProgram_clifford _))
        (clifford_parallel _ _ nil_clifford (clifford_parallel _ _ nil_clifford nil_clifford)))
  · have hplus : (Seed.Native.Spatial.plus n).drop 3 = [] :=
      List.drop_eq_nil_of_le (by simp [Seed.Native.Spatial.plus, parallel])
    rw [hplus]
    exact nil_clifford

/-- The compact native inverse of the depth-`≤ 3` spatial seed prefix has depth `≤ 6`,
since clocks 0 and 1 are reflections and only clock 2 can incur phase corrections. -/
theorem prepare_take_three_compact_depth (p : Program (Fin n)) :
    depth (Inverse.compact ((Seed.Native.Spatial.prepare p).take 3)) ≤ 6 := by
  let pre := (Seed.Native.Spatial.prepare p).take 3
  have hlen : depth pre ≤ 3 := List.length_take_le 3 _
  have hsplit : pre = pre.take 2 ++ pre.drop 2 := (List.take_append_drop 2 pre).symm
  have htake2 : pre.take 2 = (Seed.Native.Spatial.prepare p).take 2 := by
    simp [pre, List.take_take]
  have hrefl : (pre.take 2).countP Inverse.phaseClock = 0 := by
    rw [htake2, List.countP_eq_zero]
    intro l hl
    simp [(Inverse.phaseClock_off_iff l).mpr (prepare_take_two_reflection p l hl)]
  have hdrop2 : (pre.drop 2).length ≤ 1 := by
    rw [List.length_drop]
    unfold depth at hlen
    omega
  have hcount : pre.countP Inverse.phaseClock ≤ 1 := by
    rw [hsplit, List.countP_append, hrefl, Nat.zero_add]
    exact (List.countP_le_length).trans hdrop2
  have hcompact := Inverse.compact_depth pre
  change depth (Inverse.compact pre) ≤ 6
  omega

end Structural

section Splits

theorem prepareAll_split (p : Program (Fin n)) :
    Seed.Native.Spatial.prepareAll p =
      (Seed.Native.Spatial.prepare p).take 3 ++
        ((Seed.Native.Spatial.prepare p).drop 3 ++ Seed.Native.Spatial.graph p) := by
  rw [Seed.Native.Spatial.prepareAll, ← List.append_assoc, List.take_append_drop]

/-- Spatial seed `FactorySplit` at any budget `≥ 7`:
`prepare` has depth `≤ 3` and `cleanup := idle :: Inverse.compact prepare` has depth `≤ 7`. -/
def spatialAt {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    FactorySplit (run (Seed.Native.Spatial.pass p record contract).prep
      (Relay.vacuum (Seed.Native.Spatial.pass p record contract).resource.Wire)) budget true :=
  let pre := (Seed.Native.Spatial.prepare p).take 3
  let tail := (Seed.Native.Spatial.prepare p).drop 3 ++ Seed.Native.Spatial.graph p
  let base := splitTail pre tail (Inverse.compact pre)
    (prepare_drop_three_clifford p)
    ((List.length_take_le 3 _).trans (by omega))
    (by
      have hcomp := prepare_take_three_compact_depth p
      change (Inverse.compact ((Seed.Native.Spatial.prepare p).take 3)).length + 1 ≤ budget
      unfold depth at hcomp
      omega)
    (Inverse.compact_cancel pre _)
  { prepare := base.prepare
    finish := base.finish
    startCleanup := base.startCleanup
    cleanup := base.cleanup
    prep_depth := base.prep_depth
    cleanup_depth := base.cleanup_depth
    cleanup_clocks := base.cleanup_clocks
    prepared := by
      change run base.finish.program (run base.prepare (Relay.vacuum _)) =
        run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _)
      rw [prepareAll_split p]
      exact base.prepared
    restored := by
      change run base.cleanup (run base.startCleanup.program
        (run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _))) = Relay.vacuum _
      rw [prepareAll_split p]
      exact base.restored }

theorem spatialAt_prep_depth {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    depth (spatialAt hb p record contract).prepare ≤ 3 :=
  List.length_take_le 3 _

theorem spatialAt_entrance_clocks {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    Relay.EntrancePrefill.EntranceClocks budget (spatialAt hb p record contract).prepare :=
  Relay.EntrancePrefill.EntranceClocks.of_depth_lt (by omega)
    (lt_of_le_of_lt (spatialAt_prep_depth hb p record contract) (by omega))

/-- Entrance-prefill-ready spatial seed `FactorySplit` at any budget `≥ 7`:
`prepare := pre ++ [idle]` has depth `≤ 4`, satisfies `ExitClocks (reverse prepare)`
and `EntranceClocks budget prepare`, and `cleanup := idle :: Inverse.compact pre`
has depth `≤ 7`. -/
def spatialAtEntrance {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    FactorySplit (run (Seed.Native.Spatial.pass p record contract).prep
      (Relay.vacuum (Seed.Native.Spatial.pass p record contract).resource.Wire)) budget true :=
  let pre := (Seed.Native.Spatial.prepare p).take 3
  let tail := (Seed.Native.Spatial.prepare p).drop 3 ++ Seed.Native.Spatial.graph p
  let base := splitTailWithBackIdle pre tail (Inverse.compact pre)
    (prepare_drop_three_clifford p)
    (by
      have h3 : depth pre ≤ 3 := List.length_take_le 3 _
      simp only [depth, List.length_append, List.length_singleton] at h3 ⊢
      omega)
    (by
      have hcomp := prepare_take_three_compact_depth p
      change (Inverse.compact ((Seed.Native.Spatial.prepare p).take 3)).length + 1 ≤ budget
      unfold depth at hcomp
      omega)
    (Inverse.compact_cancel pre _)
  { prepare := base.prepare
    finish := base.finish
    startCleanup := base.startCleanup
    cleanup := base.cleanup
    prep_depth := base.prep_depth
    cleanup_depth := base.cleanup_depth
    cleanup_clocks := base.cleanup_clocks
    prepared := by
      change run base.finish.program (run base.prepare (Relay.vacuum _)) =
        run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _)
      rw [prepareAll_split p]
      exact base.prepared
    restored := by
      change run base.cleanup (run base.startCleanup.program
        (run (Seed.Native.Spatial.prepareAll p) (Relay.vacuum _))) = Relay.vacuum _
      rw [prepareAll_split p]
      exact base.restored }

theorem spatialAtEntrance_prep_depth {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    depth (spatialAtEntrance hb p record contract).prepare ≤ 4 := by
  have h3 : depth ((Seed.Native.Spatial.prepare p).take 3) ≤ 3 := List.length_take_le 3 _
  change ((Seed.Native.Spatial.prepare p).take 3 ++ [idle]).length ≤ 4
  simp only [depth, List.length_append, List.length_singleton] at h3 ⊢
  omega

theorem spatialAtEntrance_reverse_exit {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    ExitClocks (reverse (spatialAtEntrance hb p record contract).prepare) := by
  have h : ExitClocks (reverse ((Seed.Native.Spatial.prepare p).take 3 ++ [idle])) := by
    rw [reverse_append_idle]
    exact ExitClocks.frontIdle _
  exact h

theorem spatialAtEntrance_entrance_clocks {budget : ℕ} (hb : 7 ≤ budget) (p : Program (Fin n))
    (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    Relay.EntrancePrefill.EntranceClocks budget (spatialAtEntrance hb p record contract).prepare :=
  Relay.EntrancePrefill.EntranceClocks.of_depth_lt (by omega)
    (lt_of_le_of_lt (spatialAtEntrance_prep_depth hb p record contract) (by omega))

/-- Ordinary-flag source `FactorySplit` at any budget `≥ 1` (depth-0 preparation `[]`,
depth-1 cleanup `[idle]`). -/
def ordinaryAt {budget : ℕ} (hb : 1 ≤ budget) (p : Program (Fin n)) :
    FactorySplit (run (OrdinaryFlagPass.pass p).prep
      (Relay.vacuum (OrdinaryFlagPass.pass p).resource.Wire)) budget true :=
  SeedFactorySplit.bounded _ (OrdinaryFlagPass.pass p).unprep (Nat.zero_le _) hb
    (OrdinaryFlagPass.pass p).restores

theorem ordinaryAt_reverse_exit {budget : ℕ} (hb : 1 ≤ budget) (p : Program (Fin n)) :
    ExitClocks (reverse (ordinaryAt hb p).prepare) :=
  ExitClocks.nil

theorem ordinaryAt_entrance_clocks {budget : ℕ} (hb : 1 ≤ budget) (p : Program (Fin n)) :
    Relay.EntrancePrefill.EntranceClocks budget (ordinaryAt hb p).prepare :=
  Relay.EntrancePrefill.EntranceClocks.nil hb

end Splits

end
end DepthReduction.Efficient.SeedSpatialSplit
