module

public import DepthReduction.Efficient.FactoryClock

/-! # The control levels of the three tree-uncompute clocks -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.TreeClock

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo (reverse)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A missing tick is an idle layer. -/
def tick {A : Type} [DecidableEq A] (p : Program A) (i : ℕ) : Layer A :=
  (p.drop i).headD idle

private theorem tick_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (i : ℕ) :
    tick (parallel p q) i = parallelLayer (tick p i) (tick q i) := by
  simp only [tick, drop_parallel]
  cases p.drop i <;> cases q.drop i <;> rfl

private theorem tick_append_right {A : Type} [DecidableEq A]
    (p q : Program A) (i : ℕ) (h : p.length ≤ i) :
    tick (p ++ q) i = tick q (i - p.length) := by
  simp only [tick, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

/-- A tree-uncompute tick is T, H, or fanout respectively, on controls
belonging to one tree level. -/
def PhaseAt {A : Type} [DecidableEq A] (s : Fin 3) (P : A → Prop) : Gate A → Prop
  | .T q => s.val = 0 ∧ P q
  | .H q => s.val = 1 ∧ P q
  | .fanout q _ _ => s.val = 2 ∧ P q
  | _ => False

def ClockAt {A : Type} [DecidableEq A] (s : Fin 3) (P : A → Prop) (l : Layer A) : Prop :=
  ∀ g ∈ l.gates, PhaseAt s P g

private theorem clock_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) {s : Fin 3} {P : A → Prop} {Q : B → Prop} {l : Layer A}
    (step : ∀ q, P q → Q (e q)) (h : ClockAt s P l) :
    ClockAt s Q (l.rename e) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have data := h f hf
  cases f <;> simp only [PhaseAt, Gate.rename] at data ⊢
  all_goals exact ⟨data.1, step _ data.2⟩

private theorem clock_mono {A : Type} [DecidableEq A]
    {s : Fin 3} {P Q : A → Prop} {l : Layer A}
    (step : ∀ q, P q → Q q) (h : ClockAt s P l) : ClockAt s Q l := by
  intro g hg
  have data := h g hg
  cases g <;> simp only [PhaseAt] at data ⊢
  all_goals exact ⟨data.1, step _ data.2⟩

private theorem clock_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    {s : Fin 3} {P : A → Prop} {Q : B → Prop} {l : Layer A} {r : Layer B}
    (hl : ClockAt s P l) (hr : ClockAt s Q r) :
    ClockAt s (Sum.elim P Q) (parallelLayer l r) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact clock_map Function.Embedding.inl (fun _ h => h) hl g hg
  · exact clock_map Function.Embedding.inr (fun _ h => h) hr g hg

set_option backward.isDefEq.respectTransparency false in
private theorem clock_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (P : (i : I) → W i → Prop) (p : (i : I) → Program (W i)) (is : List I) (j : ℕ)
    {s : Fin 3} (h : ∀ i ∈ is, ClockAt s (P i) (tick (p i) j)) :
    ClockAt s (fun w => P (index W is w).1 (index W is w).2)
      (tick (runTogether W p is) j) := by
  induction is with
  | nil => simp [ClockAt, runTogether, tick, idle]
  | cons i is ih =>
    change ClockAt s (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2)
      (tick (parallel (p i) (runTogether W p is)) j)
    have addresses : (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2) =
        Sum.elim (P i) (fun w => P (index W is w).1 (index W is w).2) := by
      funext w
      cases w <;> rfl
    rw [addresses, tick_parallel]
    exact clock_parallel (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

private theorem idle_clock {A : Type} [DecidableEq A] (s : Fin 3) (P : A → Prop) (j : ℕ) :
    ClockAt s P (tick ([] : Program A) j) := by simp [ClockAt, tick, idle]

/-- Depth of a wire's owning tree node, measured from the outer root. -/
def wireLevel {X : Type} : (t : AndTree X) → Tree.Wires t → ℕ
  | .leaf _, _ => 0
  | .node _l _r, .inl _ => 0
  | .node l r, .inr w =>
      match (index (fun _ => Port (Tree.Wires l) (Tree.Wires r)) queries w).2 with
      | .inl _ => 0
      | .inr (.inl q) => wireLevel l q + 1
      | .inr (.inr q) => wireLevel r q + 1

private theorem port_root {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    (useL : L → Bool) (useR : R → Bool) (a : Query) (s : Fin 3) :
    ClockAt s (fun q : Port L R => q = .inl ()) (tick (reversePort useL useR a) s.val) := by
  obtain ⟨s, hs⟩ := s
  interval_cases s <;> simp [ClockAt, tick, reversePort, phaseClock, serial, had, fan, PhaseAt, idle]
  split <;> simp

private theorem backward_root {X : Type} (l r : AndTree X) (s : Fin 3) :
    ClockAt s (fun q => wireLevel (.node l r) q = 0)
      (tick (backward (Tree.maskOn l) (Tree.maskOn r)) s.val) := by
  rw [backward, tick_parallel]
  let port := Port (Tree.Wires l) (Tree.Wires r)
  have child := clock_together (fun _ : Query => port)
    (fun _ q => q = .inl ()) (reversePort (Tree.maskOn l) (Tree.maskOn r)) queries s.val
    (fun a _ => port_root (Tree.maskOn l) (Tree.maskOn r) a s)
  refine clock_mono ?_ (clock_parallel (idle_clock s (fun _ : Unit => False) _) child)
  · intro q hq
    cases q with
    | inl w => rfl
    | inr w =>
      change (index (fun _ : Query => port) queries w).2 = .inl () at hq
      change (match (index (fun _ : Query => port) queries w).2 with
        | .inl _ => 0 | .inr (.inl q) => wireLevel l q + 1
        | .inr (.inr q) => wireLevel r q + 1) = 0
      rw [hq]

private theorem descend {X : Type} (l r : AndTree X) {pl : Program (Tree.Wires l)}
    {pr : Program (Tree.Wires r)} (i d : ℕ) (s : Fin 3)
    (hl : ClockAt s (fun q => wireLevel l q = d) (tick pl i))
    (hr : ClockAt s (fun q => wireLevel r q = d) (tick pr i)) :
    ClockAt s (fun q => wireLevel (.node l r) q = d + 1) (tick (onChildren pl pr) i) := by
  let port := Port (Tree.Wires l) (Tree.Wires r)
  let P : port → Prop := Sum.elim (fun _ : Unit => False)
    (Sum.elim (fun q => wireLevel l q = d) (fun q => wireLevel r q = d))
  have portClock : ClockAt s P (tick (parallel ([] : Program Unit) (parallel pl pr)) i) := by
    rw [tick_parallel, tick_parallel]
    exact clock_parallel (idle_clock s _ i) (clock_parallel hl hr)
  rw [onChildren, tick_parallel]
  have children := clock_together (fun _ : Query => port) (fun _ => P)
    (fun _ => parallel ([] : Program Unit) (parallel pl pr)) queries i (fun _ _ => portClock)
  refine clock_mono ?_ (clock_parallel (idle_clock s (fun _ : Unit => False) _) children)
  · rintro (a|w) hw
    · exact False.elim hw
    change P (index (fun _ : Query => port) queries w).2 at hw
    change (match (index (fun _ : Query => port) queries w).2 with
      | .inl _ => 0 | .inr (.inl q) => wireLevel l q + 1
      | .inr (.inr q) => wireLevel r q + 1) = d + 1
    generalize idx : (index (fun _ : Query => port) queries w).2 = a at hw ⊢
    rcases a with a|(a|a)
    · exact False.elim hw
    · exact congrArg (· + 1) hw
    · exact congrArg (· + 1) hw

/-- Different levels' T and H ticks have disjoint supports. The last
clock of each level's block uses fanout with a control at that same level. -/
theorem uncompute_clock_at {X : Type} (t : AndTree X) (d : ℕ) (s : Fin 3) :
    ClockAt s (fun q => wireLevel t q = d) (tick (Tree.uncompute t) (3*d+s.val)) := by
  induction t generalizing d with
  | leaf a => exact idle_clock s _ _
  | node l r hl hr =>
    let p := backward (Tree.maskOn l) (Tree.maskOn r)
    let q := onChildren (Tree.uncompute l) (Tree.uncompute r)
    have len : p.length = 3 := backward_length _ _
    change ClockAt s _ (tick (p ++ q) (3*d+s.val))
    cases d with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      have eq : tick (p ++ q) s.val = tick p s.val := by
        have positive : s.val < p.length := by omega
        rw [tick, List.drop_append_of_le_length (by omega)]
        change ((p.drop s.val) ++ q).headD idle = (p.drop s.val).headD idle
        cases hh : p.drop s.val with
        | nil =>
          have h := congrArg List.length hh
          simp only [List.length_drop, List.length_nil] at h
          omega
        | cons => rfl
      rw [eq]
      exact backward_root l r s
    | succ d =>
      rw [tick_append_right p q _ (by omega), len]
      have eq : 3*(d+1) + s.val - 3 = 3*d+s.val := by omega
      rw [eq]
      exact descend l r _ d s (hl d) (hr d)


def forestLevel {X : Type} (ts : Trees X) (w : Forest ts) : ℕ :=
  wireLevel (index Tree.Wires ts w).1 (index Tree.Wires ts w).2

theorem forest_clock_at {X : Type} (ts : Trees X) (d : ℕ) (s : Fin 3) :
    ClockAt s (fun w => forestLevel ts w = d) (tick (uncompute ts) (3*d+s.val)) :=
  clock_together Tree.Wires (fun t w => wireLevel t w = d) Tree.uncompute ts _
    (fun t _ => uncompute_clock_at t d s)

def dataLevel {A : Type} (f : A → ℕ) : Port A Empty → Option ℕ :=
  Sum.elim (fun _ => none) (Sum.elim (some ∘ f) Empty.elim)

private theorem clock_with_data {A : Type} [DecidableEq A] {f : A → ℕ} {p : Program A} {i d : ℕ}
    {s : Fin 3} (h : ClockAt s (fun w => f w = d) (tick p i)) :
    ClockAt s (fun w => dataLevel f w = some d) (tick (withData p) i) := by
  rw [withData, tick_parallel, tick_parallel]
  refine clock_mono ?_ (clock_parallel (idle_clock s (fun _ : Unit => False) i)
    (clock_parallel h (idle_clock s (fun _ : Empty => False) i)))
  rintro (_ | (w | w)) hw
  · exact False.elim hw
  · exact congrArg some hw
  · exact w.elim

def downLevel {X : Type} (ps : Trees X) (ws : List (Trees X)) : Work ps ws → Option ℕ :=
  Sum.elim
    (fun w => dataLevel (wireLevel (index PhaseWire ps w).1) (index PhaseWire ps w).2)
    (fun w => dataLevel (forestLevel (index WriteWire ws w).1) (index WriteWire ws w).2)

/-- The full factory descent schedules parallel trees at the same level. -/
theorem down_clock_at {X : Type} (ps : Trees X) (ws : List (Trees X)) (d : ℕ) (s : Fin 3) :
    ClockAt s (fun w => downLevel ps ws w = some d) (tick (down ps ws) (3*d+s.val)) := by
  rw [down, tick_parallel]
  refine clock_mono ?_ (clock_parallel
    (clock_together PhaseWire (fun t w => dataLevel (wireLevel t) w = some d)
      (fun t => withData (Tree.uncompute t)) ps _ (fun t _ => clock_with_data (uncompute_clock_at t d s)))
    (clock_together WriteWire (fun ts w => dataLevel (forestLevel ts) w = some d)
      (fun ts => withData (uncompute ts)) ws _ (fun ts _ => clock_with_data (forest_clock_at ts d s))))
  rintro (w|w) hw <;> exact hw

private theorem tick_getD {A : Type} [DecidableEq A] (p : Program A) (i : ℕ) :
    tick p i = p[i]?.getD idle := by
  rw [tick, List.headD_eq_getD]
  change ((p.drop i)[0]?).getD idle = _
  rw [List.getElem?_drop, Nat.add_zero]

/-- Read a tick from the end of a full-length truncated descent. -/
theorem tick_reverse_take {A : Type} [DecidableEq A] (p : Program A) {len i : ℕ}
    (enough : len ≤ p.length) (index : i < len) :
    tick (reverse (p.take len)) i = Inverse.reversed (tick p (len-1-i)) := by
  have lengthTake : (p.take len).length = len := by simpa only [List.length_take] using min_eq_left enough
  have idle_reversed : Inverse.reversed (idle : Layer A) = idle := rfl
  simp only [tick_getD, reverse, List.getElem?_map]
  rw [List.getElem?_reverse (by omega), lengthTake,
    List.getElem?_take_of_lt (by omega)]
  cases p[len-1-i]? with
  | none => exact idle_reversed.symm
  | some l => rfl

/-- The actual first three clocks of a height-five truncated descent,
read in cleanup order. -/
theorem reversed_down_first_clocks {X : Type} (ps : Trees X) (ws : List (Trees X))
    (enough : 13 ≤ (down ps ws).length) :
    let p := reverse ((down ps ws).take 13)
    ClockAt 0 (fun w => downLevel ps ws w = some 4) (tick p 0) ∧
      ClockAt 2 (fun w => downLevel ps ws w = some 3) (tick p 1) ∧
      ClockAt 1 (fun w => downLevel ps ws w = some 3) (tick p 2) := by
  dsimp only
  have reflected {A : Type} [DecidableEq A] {s : Fin 3} {f : A → Prop}
      {l : Layer A} (h : ClockAt s f l) : ClockAt s f (Inverse.reversed l) := by
    intro g hg
    exact h g (List.mem_reverse.mp hg)
  rw [tick_reverse_take _ enough (by decide : 0 < 13),
    tick_reverse_take _ enough (by decide : 1 < 13),
    tick_reverse_take _ enough (by decide : 2 < 13)]
  exact ⟨reflected (down_clock_at ps ws 4 0), reflected (down_clock_at ps ws 3 2),
    reflected (down_clock_at ps ws 3 1)⟩


section ExitClocks
variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The first cleanup layer is diagonal, and its T targets avoid any
Hadamard in the second layer and every gate in the third. -/
structure ExitClocks (p : Program A) : Prop where
  firstT : ∀ g ∈ (tick p 0).gates, ∃ q, g = Gate.T q
  secondHClear : ∀ g ∈ (tick p 0).gates, ∀ q, Gate.H q ∈ (tick p 1).gates → q ∉ g.support
  thirdClear : ∀ g ∈ (tick p 0).gates, ∀ h ∈ (tick p 2).gates, Disjoint g.support h.support

private theorem tick_append_left (p q : Program A) (i : ℕ) (hi : i < p.length) :
    tick (p ++ q) i = tick p i := by
  rw [tick_getD, tick_getD, List.getElem?_append_left hi]

theorem ExitClocks.append {p : Program A} (h : ExitClocks p) (q : Program A)
    (enough : 3 ≤ p.length) : ExitClocks (p ++ q) := by
  constructor
  · rw [tick_append_left _ _ _ (by omega)]
    exact h.firstT
  · rw [tick_append_left _ _ _ (by omega), tick_append_left _ _ _ (by omega)]
    exact h.secondHClear
  · rw [tick_append_left _ _ _ (by omega), tick_append_left _ _ _ (by omega)]
    exact h.thirdClear

theorem ExitClocks.frontIdle (p : Program A) : ExitClocks (idle :: p) := by
  constructor <;> simp [tick, idle]

theorem ExitClocks.nil : ExitClocks ([] : Program A) := by
  constructor <;> simp [tick, idle]

private theorem renamed_hadamard (e : A ↪ B) (q : B) (g : Gate A) (eq : g.rename e = Gate.H q) :
    ∃ a, g = Gate.H a ∧ e a = q := by
  cases g <;> simp [Gate.rename] at eq
  exact ⟨_, rfl, eq⟩

theorem ExitClocks.rename {p : Program A} (h : ExitClocks p) (e : A ↪ B) :
    ExitClocks (p.map (Layer.rename e)) := by
  have mapped (i : ℕ) : tick (p.map (Layer.rename e)) i = (tick p i).rename e := by
    rw [tick_getD, tick_getD, List.getElem?_map]
    cases p[i]? <;> rfl
  constructor
  · rw [mapped]
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨q,rfl⟩ := h.firstT f hf
    exact ⟨e q,rfl⟩
  · rw [mapped, mapped]
    intro g hg q hq
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨g₀,hg₀,equality⟩ := List.mem_map.mp hq
    obtain ⟨a,rfl,rfl⟩ := renamed_hadamard e q g₀ equality
    rw [Gate.support_rename, Finset.mem_map']
    exact h.secondHClear f hf a hg₀
  · rw [mapped, mapped]
    intro g hg f hf
    obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    simpa only [Gate.support_rename, Finset.disjoint_map] using h.thirdClear g₀ hg₀ f₀ hf₀

theorem ExitClocks.parallel {p : Program A} {q : Program B}
    (hp : ExitClocks p) (hq : ExitClocks q) : ExitClocks (Circuit.parallel p q) := by
  let l : A ↪ A ⊕ B := Function.Embedding.inl
  let r : B ↪ A ⊕ B := Function.Embedding.inr
  have split (i : ℕ) : (tick (Circuit.parallel p q) i).gates =
      (tick p i).gates.map (Gate.rename l) ++ (tick q i).gates.map (Gate.rename r) := by
    rw [tick_parallel]
    rfl
  constructor
  · intro g hg
    rw [split] at hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      obtain ⟨v, rfl⟩ := hp.firstT f hf
      exact ⟨.inl v,rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      obtain ⟨v, rfl⟩ := hq.firstT f hf
      exact ⟨.inr v,rfl⟩
  · intro g hg w hw
    rw [split] at hg hw
    rcases List.mem_append.mp hg with hg|hg <;> rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀,hf₀,eq⟩ := List.mem_map.mp hw
      obtain ⟨a,rfl,rfl⟩ := renamed_hadamard l w f₀ eq
      rw [Gate.support_rename, Finset.mem_map']
      exact hp.secondHClear g₀ hg₀ a hf₀
    · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀,hf₀,eq⟩ := List.mem_map.mp hw
      obtain ⟨a,rfl,rfl⟩ := renamed_hadamard r w f₀ eq
      rw [Gate.support_rename, Finset.mem_map]
      rintro ⟨b,_,equal⟩
      cases equal
    · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀,hf₀,eq⟩ := List.mem_map.mp hw
      obtain ⟨a,rfl,rfl⟩ := renamed_hadamard l w f₀ eq
      rw [Gate.support_rename, Finset.mem_map]
      rintro ⟨b,_,equal⟩
      cases equal
    · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
      obtain ⟨f₀,hf₀,eq⟩ := List.mem_map.mp hw
      obtain ⟨a,rfl,rfl⟩ := renamed_hadamard r w f₀ eq
      rw [Gate.support_rename, Finset.mem_map']
      exact hq.secondHClear g₀ hg₀ a hf₀
  · intro g hg f hf
    rw [split] at hg hf
    rcases List.mem_append.mp hg with hg|hg <;> rcases List.mem_append.mp hf with hf|hf <;>
      obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg <;> obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    · simpa only [Gate.support_rename, Finset.disjoint_map] using hp.thirdClear g₀ hg₀ f₀ hf₀
    · simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨a,_,rfl⟩ ⟨b,_,e⟩
      cases e
    · simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨a,_,rfl⟩ ⟨b,_,e⟩
      cases e
    · simpa only [Gate.support_rename, Finset.disjoint_map] using hq.thirdClear g₀ hg₀ f₀ hf₀

theorem exit_clocks_reversed_down {X : Type} (ps : Trees X) (ws : List (Trees X))
    (enough : 13 ≤ (down ps ws).length) : ExitClocks (reverse ((down ps ws).take 13)) := by
  have shape := reversed_down_first_clocks ps ws enough
  constructor
  · intro g hg
    have only := shape.1 g hg
    cases g <;> simp [PhaseAt] at only
    exact ⟨_,rfl⟩
  · intro g hg q hq
    have impossible := shape.2.1 (.H q) hq
    simp [PhaseAt] at impossible
  · intro g hg h hh
    have t := shape.1 g hg
    have u := shape.2.2 h hh
    cases g <;> cases h <;> simp [PhaseAt] at t u
    exact Finset.disjoint_left.mpr fun w hw hw' => by
      simp only [Gate.support, Finset.mem_singleton] at hw hw'
      rw [← hw] at t
      rw [← hw'] at u
      exact (by decide : (4 : ℕ) ≠ 3) (Option.some.inj (t.symm.trans u))


private theorem reverse_append (p q : Program A) : reverse (p ++ q) = reverse q ++ reverse p := by
  simp [reverse, List.reverse_append]

private theorem reverse_right (q : Program B) :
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

/-- Attach any earlier factory schedule to a height-five tree descent.
The first three clocks in cleanup order retain the same support. -/
theorem exit_clocks_reversed_prefix {X : Type} [DecidableEq X] (ps : Trees X)
    (ws : List (Trees X)) (pre : Program (X ⊕ Work ps ws)) (middle : Program (Work ps ws))
    (enough : 13 ≤ (down ps ws).length) :
    ExitClocks (reverse (pre ++ Circuit.parallel [] (middle ++ (down ps ws).take 13))) := by
  let tail := (down ps ws).take 13
  have schedule : Circuit.parallel ([] : Program X) (middle ++ tail) =
      Circuit.parallel [] middle ++ Circuit.parallel [] tail := by
    simp [Circuit.parallel]
  change ExitClocks (reverse (pre ++ Circuit.parallel [] (middle ++ tail)))
  rw [schedule, ← List.append_assoc, reverse_append, reverse_right]
  refine (ExitClocks.nil.parallel (exit_clocks_reversed_down ps ws enough)).append _ ?_
  have length_t : (reverse tail).length = 13 := by
    simp [tail, reverse, Nat.min_eq_left enough]
  change 3 ≤ depth (Circuit.parallel ([] : Program X) (reverse tail))
  rw [parallel_depth, show depth (reverse tail) = 13 from length_t]
  exact (by decide : 3 ≤ 13).trans (Nat.le_max_right ..)


theorem ExitClocks.together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (h : ∀ i ∈ is, ExitClocks (p i)) :
    ExitClocks (runTogether W p is) := by
  induction is with
  | nil => exact ExitClocks.nil
  | cons i is ih =>
    exact (h i (by simp)).parallel (ih fun j hj => h j (by simp [hj]))

private theorem reverse_renamed (p : Program A) (e : A ↪ B) :
    reverse (p.map (Layer.rename e)) = (reverse p).map (Layer.rename e) := by
  simp only [reverse, ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro l _
  cases l
  simp only [Inverse.reversed, Layer.rename, List.map_reverse, Function.comp_apply]

theorem ExitClocks.reverseRename {p : Program A} (h : ExitClocks (reverse p)) (e : A ↪ B) :
    ExitClocks (reverse (p.map (Layer.rename e))) := by
  rw [reverse_renamed]
  exact h.rename e

private theorem reverse_left (p : Program A) :
    reverse (Circuit.parallel p ([] : Program B)) = Circuit.parallel (reverse p) [] := by
  have pad (q : Program A) : Circuit.parallel q ([] : Program B) = q.map (parallelLayer · idle) := by
    cases q <;> rfl
  simp only [pad, reverse, ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro l _
  cases l
  simp only [Function.comp_apply, Inverse.reversed, parallelLayer, idle, Layer.rename,
    List.map_nil, List.append_nil, List.map_reverse]

theorem ExitClocks.reverseParallelLeft {p : Program A} (h : ExitClocks (reverse p)) :
    ExitClocks (reverse (Circuit.parallel p ([] : Program B))) := by
  rw [reverse_left]
  exact h.parallel ExitClocks.nil

end ExitClocks

end
end DepthReduction.Efficient.Factory.Schedule.TreeClock
