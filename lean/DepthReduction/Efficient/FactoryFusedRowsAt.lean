module

public import DepthReduction.Efficient.FactoryFusedRows
public import DepthReduction.Efficient.SmallFactoryClock
public import DepthReduction.Efficient.RelayRailTree
public import DepthReduction.Efficient.RelayEntrancePrefill

/-! # Parametric leaf-fused row factory cut and generalized exit/entrance clocks

Generalizes `FactoryFusedRows.leadingWithCenter` from cut `13` (height 5, depth 35)
to an arbitrary downward cut `cut`, yielding depth `6 * h + 5` for height `h ≥ 1`
at `cut = 3 * h - 2` (`23` for `h = 3`, `17` for `h = 2`), and generalizes the
tree-level exit and entrance clock theorems to any height `h ≥ 2`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.LeafFusion

open Circuit NativeBank

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Leaf-fused row factory prefix cut after `cut` clocks of the downward pass. -/
def leadingWithCenterAt (cut : ℕ) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) : Program (X ⊕ Rows.Work ps ws) :=
  (initializeWith seed (ps ++ ws)).take 2 ++
    parallel [] (completeBank (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take cut)

theorem leadingWithCenterAt_thirteen (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) :
    leadingWithCenterAt 13 seed ps ws center = leadingWithCenter seed ps ws center := rfl

theorem leading_with_center_at_depth (h : ℕ) (hh : 1 ≤ h) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (hc : depth center ≤ 5)
    (ht : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ h) :
    depth (leadingWithCenterAt (3 * h - 2) seed ps ws center) ≤ 6 * h + 5 := by
  have hu := complete_bank_depth (ps ++ ws) h hh ht
  unfold leadingWithCenterAt
  have d (p q : Program (X ⊕ Rows.Work ps ws)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [d, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

theorem leading_with_center_at_short_depth (h : ℕ) (hh : 1 ≤ h) (seed : Layer X)
    (ps ws : Rows.Polys X) (center : Program (Rows.Work ps ws)) (hc : depth center ≤ 5)
    (ht : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ h)
    (short : (down [] (ps ++ ws)).length < 3 * h - 2) :
    depth (leadingWithCenterAt (3 * h - 2) seed ps ws center) ≤ 6 * h + 4 := by
  have hu := complete_bank_depth (ps ++ ws) h hh ht
  unfold leadingWithCenterAt
  have d (p q : Program (X ⊕ Rows.Work ps ws)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [d, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

omit [Fintype X] in
private theorem init_run_at {W : Type} [DecidableEq W] (seed : Layer X) (p : Program W)
    (cp : Layer (X ⊕ W))
    (first : ∀ f ∈ cp.gates, ∀ g ∈ ((parallel ([] : Program X) p).headD idle).gates,
      Disjoint f.support g.support)
    (second : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) p)).gates,
      Disjoint f.support g.support)
    (cut : Bool) (ψ : Ket (X ⊕ W)) :
    let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
    run (if cut then init.take 2 else init) ψ =
      run (parallel ([] : Program X) (if cut then p.take 2 else p))
        (run [cp] (run (parallel [seed] []) ψ)) := by
  let q := if cut then p.take 2 else p
  have firstQ : ∀ f ∈ cp.gates, ∀ g ∈ (parallel ([] : Program X) q).headD idle |>.gates,
      Disjoint f.support g.support := by
    have eq : (parallel ([] : Program X) q).headD idle =
        (parallel ([] : Program X) p).headD idle := by
      dsimp only [q]
      cases cut <;> cases p <;> rfl
    rw [eq]
    exact first
  have secondQ : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) q)).gates,
      Disjoint f.support g.support := by
    have eq : SeedClock.second (parallel ([] : Program X) q) =
        SeedClock.second (parallel ([] : Program X) p) := by
      dsimp only [q]
      cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
    rw [eq]
    exact second
  have schedule :
      (let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
       if cut then init.take 2 else init) =
        parallelLayer seed (q.headD idle) :: mergeHead cp ((parallel [] q).drop 1) secondQ := by
    dsimp only [q]
    revert firstQ secondQ first second
    cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> intros <;> rfl
  change run (if cut then (_ :: mergeHead cp _ second).take 2
    else _ :: mergeHead cp _ second) ψ = _
  rw [schedule, SeedClock.copy_on_second_clock seed cp q firstQ secondQ, merge_head_run, run_cons,
    run_singleton]

private theorem cleaned_expansion_at (φ : Ket X) (W : Type) [Fintype W] :
    cleanInput (A := W) φ = ∑ x : X → Bool, φ x • basis (Sum.elim x (fun _ : W => false)) := by
  classical
  funext y
  have eq (x : X → Bool) : y = Sum.elim x (fun _ : W => false) ↔
      y ∘ Sum.inl = x ∧ ∀ j, y (.inr j) = false := by
    constructor
    · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h, r⟩
      funext j
      cases j with
      | inl a => exact congrFun h a
      | inr b => exact r b
  by_cases h : ∀ j, y (.inr j) = false <;>
    simp [cleanInput, Finset.sum_apply, basis, eq, h, mul_ite]

private theorem same_bank_at (φ : Ket X) (rows : List (Trees X)) :
    run (parallel ([] : Program X) ((setup [] rows).take 2 ++ completeBank rows))
        (run [copyLiterals [] rows] (cleanInput φ)) =
      run (parallel ([] : Program X) (setup [] rows ++ up [] rows))
        (run [copyLiterals [] rows] (cleanInput φ)) := by
  classical
  rw [cleaned_expansion_at φ (Work [] rows), ← run_append, ← run_append,
    ← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_smul, linearRun_apply, linearRun_apply, run_append, run_append,
    copy_literals_exact, ← raw_state_basis, parallel_run, parallel_run, complete_bank_run]

/-- Exact run theorem for `leadingWithCenterAt`, parametric in `cut`. -/
theorem leading_with_center_at_exact (cut : ℕ) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (ψ : Ket (X ⊕ Rows.Work ps ws)) (φ : Ket X)
    (h : run (parallel [seed] ([] : Program (Rows.Work ps ws))) ψ = cleanInput φ) :
    run (leadingWithCenterAt cut seed ps ws center) ψ =
      run (initializeWith seed (ps ++ ws) ++
        parallel [] (up [] (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take cut)) ψ := by
  have pad (a b : Program (Rows.Work ps ws)) :
      parallel ([] : Program X) (a ++ b) = parallel [] a ++ parallel [] b := by
    simp [parallel]
  have start (c : Bool) := init_run_at seed (setup [] (ps ++ ws)) (copyLiterals [] (ps ++ ws))
    (copy_separate [] (ps ++ ws)) (SeedClock.copy_second [] (ps ++ ws)) c ψ
  have short := start true
  have long := start false
  change run ((initializeWith seed (ps ++ ws)).take 2) ψ = _ at short
  change run (initializeWith seed (ps ++ ws)) ψ = _ at long
  simp only [leadingWithCenterAt, pad, run_append]
  rw [short, long, h]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← run_append (parallel ([] : Program X) ((setup [] (ps ++ ws)).take 2)), ← pad,
      ← run_append (parallel ([] : Program X) (setup [] (ps ++ ws))), ← pad, same_bank_at]

/-- Stitching `leadingWithCenterAt cut` with `SmallClock.finishAt cut` reproduces
the full unfused row factory for any `center` program. -/
theorem leading_with_center_at_finish_run (cut : ℕ) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (ψ : Ket (X ⊕ Rows.Work ps ws)) (φ : Ket X)
    (h : run (parallel [seed] ([] : Program (Rows.Work ps ws))) ψ = cleanInput φ) :
    run (Rows.SmallClock.finishAt cut ps ws) (run (leadingWithCenterAt cut seed ps ws center) ψ) =
      run (Rows.cleanup ps ws) (run (parallel ([] : Program X)
        (setup [] (ps ++ ws) ++ up [] (ps ++ ws) ++ center ++ down [] (ps ++ ws)))
        (run [copyLiterals [] (ps ++ ws)] (run (parallel [seed] []) ψ))) := by
  have pad (p q : Program (Rows.Work ps ws)) :
      parallel ([] : Program X) (p ++ q) = parallel [] p ++ parallel [] q := by simp [parallel]
  rw [leading_with_center_at_exact cut seed ps ws center ψ φ h, initializeWith, run_append,
    SeedClock.copy_on_second_clock seed (copyLiterals [] (ps ++ ws))
      (setup [] (ps ++ ws)) (copy_separate [] (ps ++ ws)) (SeedClock.copy_second [] (ps ++ ws)),
    merge_head_run, Rows.SmallClock.finishAt, Rows.SmallClock.tailAt, run_append]
  rw [← run_append (parallel ([] : Program X)
    (up [] (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take cut))
    (parallel [] ((down [] (ps ++ ws)).drop cut)), ← pad]
  rw [List.append_assoc, List.take_append_drop]
  simp only [pad, run_append, run_cons, run_nil]

/-- For the standard `Rows.center`, `leadingWithCenterAt cut ++ finishAt cut` agrees
with `SmallClock.leadingWithAt cut ++ finishAt cut` and the standard row factory. -/
theorem leading_with_standard_center_at_finish (cut : ℕ) (seed : Layer X) (ps ws : Rows.Polys X)
    (ψ : Ket (X ⊕ Rows.Work ps ws)) (φ : Ket X)
    (h : run (parallel [seed] ([] : Program (Rows.Work ps ws))) ψ = cleanInput φ) :
    run (Rows.SmallClock.finishAt cut ps ws)
        (run (leadingWithCenterAt cut seed ps ws (Rows.center ps ws)) ψ) =
      run (Rows.finish ps ws) (run (Rows.leading ps ws) (run (parallel [seed] []) ψ)) := by
  rw [leading_with_center_at_exact cut seed ps ws (Rows.center ps ws) ψ φ h]
  change run (Rows.SmallClock.finishAt cut ps ws)
    (run (Rows.SmallClock.leadingWithAt cut seed ps ws) ψ) = _
  rw [Rows.SmallClock.run_finishAt_same, SeedClock.leading_with_run]

end
end DepthReduction.Efficient.Factory.Schedule.LeafFusion

namespace DepthReduction.Efficient.Factory.Schedule.TreeClock

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo (reverse reverse_depth)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem reverse_involutive {A : Type} [DecidableEq A] (p : Program A) :
    reverse (reverse p) = p := by
  have rev_layer (l : Layer A) : Inverse.reversed (Inverse.reversed l) = l := by
    cases l
    simp [Inverse.reversed]
  simp only [reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  have comp : Inverse.reversed ∘ Inverse.reversed = (id : Layer A → Layer A) := funext rev_layer
  rw [comp, List.map_id]

private theorem reflected_clock_at {A : Type} [DecidableEq A] {s : Fin 3} {f : A → Prop}
    {l : Layer A} (h : ClockAt s f l) : ClockAt s f (Inverse.reversed l) := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

/-- First three clocks of a height-`h` (`2 ≤ h`) truncated descent at `cut = 3 * h - 2`,
read in cleanup order: level `h - 1` T, level `h - 2` fanout, level `h - 2` H. -/
theorem reversed_down_first_clocks_at {X : Type} (ps : Trees X) (ws : List (Trees X))
    (h : ℕ) (hh : 2 ≤ h) (enough : 3 * h - 2 ≤ (down ps ws).length) :
    let p := reverse ((down ps ws).take (3 * h - 2))
    ClockAt 0 (fun w => downLevel ps ws w = some (h - 1)) (tick p 0) ∧
      ClockAt 2 (fun w => downLevel ps ws w = some (h - 2)) (tick p 1) ∧
      ClockAt 1 (fun w => downLevel ps ws w = some (h - 2)) (tick p 2) := by
  dsimp only
  rw [tick_reverse_take _ enough (by omega : 0 < 3 * h - 2),
    tick_reverse_take _ enough (by omega : 1 < 3 * h - 2),
    tick_reverse_take _ enough (by omega : 2 < 3 * h - 2)]
  have e0 : 3 * h - 2 - 1 - 0 = 3 * (h - 1) + (0 : Fin 3).val := by omega
  have e1 : 3 * h - 2 - 1 - 1 = 3 * (h - 2) + (2 : Fin 3).val := by omega
  have e2 : 3 * h - 2 - 1 - 2 = 3 * (h - 2) + (1 : Fin 3).val := by omega
  rw [e0, e1, e2]
  exact ⟨reflected_clock_at (down_clock_at ps ws (h - 1) 0),
    reflected_clock_at (down_clock_at ps ws (h - 2) 2),
    reflected_clock_at (down_clock_at ps ws (h - 2) 1)⟩

theorem exit_clocks_reversed_down_at {X : Type} (ps : Trees X) (ws : List (Trees X))
    (h : ℕ) (hh : 2 ≤ h) (enough : 3 * h - 2 ≤ (down ps ws).length) :
    ExitClocks (reverse ((down ps ws).take (3 * h - 2))) := by
  have shape := reversed_down_first_clocks_at ps ws h hh enough
  constructor
  · intro g hg
    have only := shape.1 g hg
    cases g <;> simp [PhaseAt] at only
    exact ⟨_, rfl⟩
  · intro g hg q hq
    have impossible := shape.2.1 (.H q) hq
    simp [PhaseAt] at impossible
  · intro g hg f hf
    have t := shape.1 g hg
    have u := shape.2.2 f hf
    cases g <;> cases f <;> simp [PhaseAt] at t u
    exact Finset.disjoint_left.mpr fun w hw hw' => by
      simp only [Gate.support, Finset.mem_singleton] at hw hw'
      rw [← hw] at t
      rw [← hw'] at u
      have hne : h - 1 ≠ h - 2 := by omega
      exact hne (Option.some.inj (t.symm.trans u))

private theorem reverse_append_at {A : Type} [DecidableEq A] (p q : Program A) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp [reverse, List.reverse_append]

private theorem reverse_right_at {A B : Type} [DecidableEq A] [DecidableEq B] (q : Program B) :
    reverse (Circuit.parallel ([] : Program A) q) = Circuit.parallel [] (reverse q) := by
  change ((q.map (parallelLayer idle)).reverse.map Inverse.reversed) =
    (q.reverse.map Inverse.reversed).map (parallelLayer idle)
  rw [← List.map_reverse]
  simp only [List.map_map]
  apply List.map_congr_left
  intro l _
  cases l
  simp only [Function.comp_apply, Inverse.reversed, parallelLayer, idle, Layer.rename,
    List.map_nil, List.nil_append, List.map_reverse]

/-- Generalized `exit_clocks_reversed_prefix` for any tree height `h ≥ 2` at `cut = 3 * h - 2`. -/
theorem exit_clocks_reversed_prefix_at {X : Type} [DecidableEq X] (ps : Trees X)
    (ws : List (Trees X)) (pre : Program (X ⊕ Work ps ws)) (middle : Program (Work ps ws))
    (h : ℕ) (hh : 2 ≤ h) (enough : 3 * h - 2 ≤ (down ps ws).length) :
    ExitClocks (reverse (pre ++ Circuit.parallel [] (middle ++ (down ps ws).take (3 * h - 2)))) := by
  let tail := (down ps ws).take (3 * h - 2)
  have schedule : Circuit.parallel ([] : Program X) (middle ++ tail) =
      Circuit.parallel [] middle ++ Circuit.parallel [] tail := by
    simp [Circuit.parallel]
  change ExitClocks (reverse (pre ++ Circuit.parallel [] (middle ++ tail)))
  rw [schedule, ← List.append_assoc, reverse_append_at, reverse_right_at]
  refine (ExitClocks.nil.parallel (exit_clocks_reversed_down_at ps ws h hh enough)).append _ ?_
  have length_t : (reverse tail).length = 3 * h - 2 := by
    simp [tail, reverse, Nat.min_eq_left enough]
  change 3 ≤ depth (Circuit.parallel ([] : Program X) (reverse tail))
  rw [parallel_depth, show depth (reverse tail) = 3 * h - 2 from length_t]
  exact (by omega : 3 ≤ 3 * h - 2).trans (Nat.le_max_right ..)

/-- Both cleanup (`ExitClocks (reverse prefix)`) and its double-reverse alias
(`ExitClocks (reverse (reverse (reverse prefix)))`) hold for `leadingWithCenterAt (3 * h - 2)`
whenever `3 * h - 2 ≤ (down [] (ps ++ ws)).length`. -/
theorem exit_clocks_leadingWithCenterAt {X : Type} [Fintype X] [DecidableEq X]
    (h : ℕ) (hh : 2 ≤ h) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws))
    (enough : 3 * h - 2 ≤ (down [] (ps ++ ws)).length) :
    ExitClocks (reverse (LeafFusion.leadingWithCenterAt (3 * h - 2) seed ps ws center)) := by
  let initial := (LeafFusion.initializeWith seed (ps ++ ws)).take 2
  let middle := LeafFusion.completeBank (ps ++ ws) ++ center
  simpa only [LeafFusion.leadingWithCenterAt, initial, middle, List.append_assoc] using
    exit_clocks_reversed_prefix_at [] (ps ++ ws) initial middle h hh enough

theorem exit_clocks_reverse_reverse {A : Type} [DecidableEq A] {p : Program A}
    (h : ExitClocks p) : ExitClocks (reverse (reverse p)) := by
  rwa [reverse_involutive]

/-- General bridge: `ExitClocks (reverse p)` at exact budget `n` implies `EntranceClocks n p`. -/
theorem entrance_clocks_of_exit_clocks_reverse {A : Type} [DecidableEq A] {n : ℕ} (hn : 3 ≤ n)
    {p : Program A} (hd : depth p ≤ n) (he : depth p = n → ExitClocks (reverse p)) :
    Relay.EntrancePrefill.EntranceClocks n p := by
  by_cases hlt : depth p < n
  · exact Relay.EntrancePrefill.EntranceClocks.of_depth_lt (by omega) hlt
  · have heq : depth p = n := by omega
    have hex := he heq
    have revTick (i : ℕ) (hi : i < n) :
        tick (reverse p) i = Inverse.reversed (tick p (n - 1 - i)) := by
      have htake : p.take n = p := List.take_of_length_le hd
      have h := tick_reverse_take p (len := n) (by unfold depth at heq; omega) hi
      rwa [htake] at h
    have r0 : tick (reverse p) 0 = Inverse.reversed (tick p (n - 1)) := by
      simpa using revTick 0 (by omega)
    have r1 : tick (reverse p) 1 = Inverse.reversed (tick p (n - 2)) := by
      have h := revTick 1 (by omega)
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    have r2 : tick (reverse p) 2 = Inverse.reversed (tick p (n - 3)) := by
      have h := revTick 2 (by omega)
      rwa [show n - 1 - 2 = n - 3 by omega] at h
    have mem_rev (l : Layer A) (g : Gate A) : g ∈ (Inverse.reversed l).gates ↔ g ∈ l.gates := by
      cases l
      exact List.mem_reverse
    constructor
    · intro g hg
      exact hex.firstT g (by rw [r0, mem_rev]; exact hg)
    · intro g hg q hq
      exact hex.secondHClear g (by rw [r0, mem_rev]; exact hg) q (by rw [r1, mem_rev]; exact hq)
    · intro g hg f hf
      exact hex.thirdClear g (by rw [r0, mem_rev]; exact hg) f (by rw [r2, mem_rev]; exact hf)

/-- Unconditional `EntranceClocks (6 * h + 5)` for any height-`h` (`2 ≤ h`)
`leadingWithCenterAt (3 * h - 2)` with `depth center ≤ 5`. -/
theorem entrance_clocks_leadingWithCenterAt {X : Type} [Fintype X] [DecidableEq X]
    (h : ℕ) (hh : 2 ≤ h) (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (hc : depth center ≤ 5)
    (ht : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ h) :
    Relay.EntrancePrefill.EntranceClocks (6 * h + 5)
      (LeafFusion.leadingWithCenterAt (3 * h - 2) seed ps ws center) := by
  apply entrance_clocks_of_exit_clocks_reverse (by omega)
    (LeafFusion.leading_with_center_at_depth h (by omega) seed ps ws center hc ht)
  intro heq
  have enough : 3 * h - 2 ≤ (down [] (ps ++ ws)).length := by
    by_contra hlt
    have hs := LeafFusion.leading_with_center_at_short_depth h (by omega) seed ps ws center hc ht
      (Nat.lt_of_not_ge hlt)
    omega
  exact exit_clocks_leadingWithCenterAt h hh seed ps ws center enough

/-- Align a reversed prefix to satisfy `ExitClocks` unconditionally at cut `cut`:
when the downward pass is strictly shorter than `cut`, prepend a single `idle`
layer (still staying within `6 * h + 5` layers!). -/
def alignedReverse {W : Type} [DecidableEq W] (cut downLen : ℕ) (p : Program W) : Program W :=
  if downLen < cut then idle :: reverse p else reverse p

theorem alignedReverse_run {W : Type} [Fintype W] [DecidableEq W] (cut downLen : ℕ)
    (p : Program W) (ψ : Ket W) :
    run (alignedReverse cut downLen p) ψ = run (reverse p) ψ := by
  unfold alignedReverse
  split <;> simp [run_cons, idle]

theorem alignedReverse_depth {W : Type} [DecidableEq W] {cut downLen B : ℕ} {p : Program W}
    (hlong : depth p ≤ B) (hshort : downLen < cut → depth p + 1 ≤ B) :
    depth (alignedReverse cut downLen p) ≤ B := by
  unfold alignedReverse
  split
  · rename_i hs
    change depth (reverse p) + 1 ≤ B
    rw [reverse_depth]
    exact hshort hs
  · simpa only [reverse_depth] using hlong

theorem alignedReverse_exit_clocks {W : Type} [DecidableEq W] {cut downLen : ℕ} {p : Program W}
    (h : cut ≤ downLen → ExitClocks (reverse p)) :
    ExitClocks (alignedReverse cut downLen p) := by
  unfold alignedReverse
  split
  · exact ExitClocks.frontIdle _
  · rename_i hn
    exact h (Nat.le_of_not_gt hn)

/-- Align a forward prefix so that its reverse satisfies `ExitClocks` unconditionally
while preserving exact action, depth `≤ B`, and `EntranceClocks B`. -/
def alignedForward {W : Type} [DecidableEq W] (cut downLen : ℕ) (p : Program W) : Program W :=
  if downLen < cut then p ++ [idle] else p

theorem alignedForward_run {W : Type} [Fintype W] [DecidableEq W] (cut downLen : ℕ)
    (p : Program W) (ψ : Ket W) :
    run (alignedForward cut downLen p) ψ = run p ψ := by
  unfold alignedForward
  split
  · simp [run_append, run_singleton, idle, sweep_nil]
  · rfl

theorem reverse_alignedForward {W : Type} [DecidableEq W] (cut downLen : ℕ) (p : Program W) :
    reverse (alignedForward cut downLen p) = alignedReverse cut downLen p := by
  unfold alignedForward alignedReverse
  split
  · simp [reverse, Inverse.reversed, idle]
  · rfl

theorem alignedForward_depth {W : Type} [DecidableEq W] {cut downLen B : ℕ} {p : Program W}
    (hlong : depth p ≤ B) (hshort : downLen < cut → depth p + 1 ≤ B) :
    depth (alignedForward cut downLen p) ≤ B := by
  unfold alignedForward
  split
  · rename_i hs
    simpa only [depth, List.length_append, List.length_singleton] using hshort hs
  · exact hlong

theorem alignedForward_exit_clocks_reverse {W : Type} [DecidableEq W] {cut downLen : ℕ}
    {p : Program W} (h : cut ≤ downLen → ExitClocks (reverse p)) :
    ExitClocks (reverse (alignedForward cut downLen p)) := by
  rw [reverse_alignedForward]
  exact alignedReverse_exit_clocks h

theorem alignedForward_entrance_clocks {W : Type} [DecidableEq W] {cut downLen B : ℕ}
    (hB : 3 ≤ B) {p : Program W}
    (hlong : depth p ≤ B) (hshort : downLen < cut → depth p + 1 ≤ B)
    (h : cut ≤ downLen → ExitClocks (reverse p)) :
    Relay.EntrancePrefill.EntranceClocks B (alignedForward cut downLen p) :=
  entrance_clocks_of_exit_clocks_reverse hB
    (alignedForward_depth hlong hshort)
    (fun _ => alignedForward_exit_clocks_reverse h)

end
end DepthReduction.Efficient.Factory.Schedule.TreeClock
