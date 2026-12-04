module

public import DepthReduction.Efficient.FactoryInverseCompact

/-! # Counting phase-bearing clocks in the temporary-AND factory -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit TemporaryAnd FamilyPreparation

private abbrev Allowed := ℕ → Bool

private def Within {W : Type} [DecidableEq W] (p : Program W) (allowed : Allowed) : Prop :=
  ∀ i l, p[i]? = some l → Inverse.phaseClock l = true → allowed i = true

private theorem within_nil {W : Type} [DecidableEq W] (allowed : Allowed) :
    Within ([] : Program W) allowed := by
  simp [Within]

private theorem within_cons {W : Type} [DecidableEq W] {p : Program W} {l : Layer W} {allowed : Allowed} :
    Within (l :: p) allowed ↔ (Inverse.phaseClock l = true → allowed 0 = true) ∧
      Within p (fun i => allowed (i + 1)) := by
  constructor
  · intro h
    refine ⟨fun hf => h 0 l rfl hf, ?_⟩
    intro i q he hf
    exact h (i+1) q he hf
  · rintro ⟨head, tail⟩ (i|i) q he hf
    · have eq : l = q := Option.some.inj he
      subst q
      exact head hf
    · exact tail i q he hf

private theorem within_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (f : Layer A → Layer B) (same : ∀ l, Inverse.phaseClock (f l) = Inverse.phaseClock l)
    (allowed : Allowed) (h : Within p allowed) : Within (p.map f) allowed := by
  induction p generalizing allowed with
  | nil => exact within_nil _
  | cons l p ih =>
    rw [List.map_cons, within_cons, same]
    rw [within_cons] at h
    exact ⟨h.1, ih _ h.2⟩

private theorem within_parallel {A B : Type} [DecidableEq A] [DecidableEq B] {p : Program A} {q : Program B}
    {f : Allowed} (hp : Within p f) (hq : Within q f) :
    Within (parallel p q) f := by
  induction p generalizing q f with
  | nil =>
    exact within_map q (parallelLayer idle) (by simp) f hq
  | cons l p ih =>
    cases q with
    | nil =>
      have e : parallel (l :: p) ([] : Program B) = (l :: p).map (parallelLayer · idle) := rfl
      rw [e]
      exact within_map (l :: p) (parallelLayer · idle) (by simp) f hp
    | cons r q =>
      rw [within_cons] at hp hq
      change Within (parallelLayer l r :: parallel p q) f
      rw [within_cons]
      refine ⟨?_, ih hp.2 hq.2⟩
      rw [Inverse.phaseClock_parallel, Bool.or_eq_true]
      exact fun h => h.elim hp.1 hq.1

private theorem within_append {W : Type} [DecidableEq W] {p q : Program W} {f : Allowed}
    (hp : Within p f) (hq : Within q (fun i => f (p.length + i))) : Within (p ++ q) f := by
  intro i l he hf
  by_cases h : i < p.length
  · exact hp i l (by simpa only [List.getElem?_append_left h] using he) hf
  · have hi := Nat.le_of_not_lt h
    rw [List.getElem?_append_right hi] at he
    have hv := hq (i - p.length) l he hf
    simpa only [Nat.add_sub_of_le hi] using hv

private theorem within_take {W : Type} [DecidableEq W] {p : Program W} {f : Allowed}
    (h : Within p f) (n : ℕ) : Within (p.take n) f := by
  intro i l he hf
  apply h i l _ hf
  rw [List.getElem?_take] at he
  split at he <;> simp_all

private def budget : Allowed → ℕ → ℕ
  | _, 0 => 0
  | f, n + 1 => (f 0).toNat + budget (fun i => f (i + 1)) n

private theorem within_count {W : Type} [DecidableEq W] (p : Program W) (f : Allowed)
    (h : Within p f) (n : ℕ) (hn : depth p ≤ n) : p.countP Inverse.phaseClock ≤ budget f n := by
  induction n generalizing p f with
  | zero =>
    have hp : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    subst p
    rfl
  | succ n ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons l p =>
      rw [within_cons] at h
      have hz : depth p ≤ n := Nat.le_of_succ_le_succ hn
      have hb := ih p _ h.2 hz
      have hl : (Inverse.phaseClock l).toNat ≤ (f 0).toNat := by
        cases e : Inverse.phaseClock l
        · exact Nat.zero_le _
        · rw [h.1 e]
      rw [budget]
      have hstep : (l :: p).countP Inverse.phaseClock = (Inverse.phaseClock l).toNat + p.countP Inverse.phaseClock := by
        cases h : Inverse.phaseClock l <;> simp [h, Nat.add_comm]
      rw [hstep]
      exact Nat.add_le_add hl hb

private def everyThird (offset : ℕ) (i : ℕ) : Bool := i % 3 == offset

private def ThreeClock {W : Type} [DecidableEq W] (offset : ℕ) (p : Program W) : Prop :=
  depth p % 3 = 0 ∧ Within p (everyThird offset)

private theorem three_nil {W : Type} [DecidableEq W] (r : ℕ) : ThreeClock r ([] : Program W) :=
  ⟨rfl, within_nil _⟩

private theorem three_append {W : Type} [DecidableEq W] {p q : Program W} {r : ℕ}
    (hp : ThreeClock r p) (hq : ThreeClock r q) : ThreeClock r (p ++ q) := by
  refine ⟨?_, within_append hp.2 ?_⟩
  · have hp0 : p.length % 3 = 0 := hp.1
    have hq0 : q.length % 3 = 0 := hq.1
    rw [depth, List.length_append]
    simp [Nat.add_mod p.length q.length 3, hp0, hq0]
  · intro i l hl hf
    have hp0 : p.length % 3 = 0 := hp.1
    have h := hq.2 i l hl hf
    simpa [everyThird, Nat.add_mod p.length i 3, hp0] using h

private theorem three_parallel {A B : Type} [DecidableEq A] [DecidableEq B] {p : Program A} {q : Program B}
    {r : ℕ} (hp : ThreeClock r p) (hq : ThreeClock r q) : ThreeClock r (parallel p q) := by
  refine ⟨?_, within_parallel hp.2 hq.2⟩
  rw [parallel_depth, max_def]
  split
  · exact hq.1
  · exact hp.1

private theorem within_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (f : Allowed)
    (h : ∀ i ∈ is, Within (p i) f) : Within (runTogether W p is) f := by
  induction is with
  | nil => exact within_nil _
  | cons i is ih => exact within_parallel (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem three_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (r : ℕ)
    (h : ∀ i ∈ is, ThreeClock r (p i)) : ThreeClock r (runTogether W p is) := by
  induction is with
  | nil => exact three_nil _
  | cons i is ih => exact three_parallel (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem three_forward (u : A → Bool) (v : B → Bool) : ThreeClock 2 (forward u v) := by
  unfold forward
  apply three_parallel (three_nil _)
  apply three_together
  intro q _
  refine ⟨by simp [depth, forwardPort, serial], ?_⟩
  change Within [_, _, TemporaryAnd.phaseClock q.forwardPhase] (everyThird 2)
  simp [within_cons, within_nil, Inverse.phaseClock, Inverse.phaseGate, fan, had, everyThird]

private theorem three_backward (u : A → Bool) (v : B → Bool) : ThreeClock 0 (backward u v) := by
  unfold backward
  apply three_parallel (three_nil _)
  apply three_together
  intro q _
  refine ⟨by simp [depth, reversePort, serial], ?_⟩
  change Within [TemporaryAnd.phaseClock q.reversePhase, _, _] (everyThird 0)
  simp [within_cons, within_nil, Inverse.phaseClock, Inverse.phaseGate, fan, had, everyThird]

omit [Fintype A] [Fintype B] in
private theorem three_children {p : Program A} {q : Program B} {r : ℕ}
    (hp : ThreeClock r p) (hq : ThreeClock r q) : ThreeClock r (onChildren p q) := by
  unfold onChildren
  apply three_parallel (three_nil _)
  apply three_together
  intro i _
  exact three_parallel (three_nil _) (three_parallel hp hq)

variable {X : Type}

private theorem three_compute (t : AndTree X) : ThreeClock 2 (Tree.compute t) := by
  induction t with
  | leaf => exact three_nil _
  | node l r il ir =>
    exact three_append (three_children il ir) (three_forward (Tree.maskOn l) (Tree.maskOn r))

private theorem three_uncompute (t : AndTree X) : ThreeClock 0 (Tree.uncompute t) := by
  induction t with
  | leaf => exact three_nil _
  | node l r il ir =>
    exact three_append (three_backward (Tree.maskOn l) (Tree.maskOn r)) (three_children il ir)

private theorem three_withData {W : Type} [DecidableEq W] {r : ℕ} {p : Program W}
    (h : ThreeClock r p) : ThreeClock r (withData p) :=
  three_parallel (three_nil _) (three_parallel h (three_nil _))

private theorem three_up (ps : Trees X) (ws : List (Trees X)) : ThreeClock 2 (up ps ws) := by
  unfold up
  apply three_parallel
  · apply three_together
    intro t _
    exact three_withData (three_compute t)
  · apply three_together
    intro ts _
    apply three_withData
    apply three_together
    intro t _
    exact three_compute t

private theorem three_down (ps : Trees X) (ws : List (Trees X)) : ThreeClock 0 (down ps ws) := by
  unfold down
  apply three_parallel
  · apply three_together
    intro t _
    exact three_withData (three_uncompute t)
  · apply three_together
    intro ts _
    apply three_withData
    apply three_together
    intro t _
    exact three_uncompute t

private theorem within_center (ps ws : Polys X) : Within (center ps ws) (fun i => i == 2) := by
  unfold center
  apply within_parallel (within_nil _)
  induction ps with
  | nil =>
    apply within_together
    intro ts _
    unfold writeCenter writePointer
    simp [serial, within_cons, within_nil, Inverse.phaseClock, Inverse.phaseGate, fan, had]
  | cons ts ps ih =>
    change Within (parallel (phase ts) (bankCenter ps ws)) _
    refine within_parallel ?_ ih
    unfold phase phasePointer forwardPort
    simp [serial, within_cons, within_nil, Inverse.phaseClock, Inverse.phaseGate, fan, had, readQuery, TemporaryAnd.phaseClock]

/-- Five computation rounds, one pointer clock, and five inverse computation
rounds account for all phase-bearing clocks in the leading circuit. -/
theorem and_clocks_phase_count (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    (up [] (ps ++ ws) ++ center ps ws ++ (down [] (ps ++ ws)).take 13).countP Inverse.phaseClock ≤ 11 := by
  have hu := within_count _ _ (three_up ([] : Trees X) (ps ++ ws)).2 15
    (up_depth [] (ps ++ ws) (by simp) h)
  have hc := within_count _ _ (within_center ps ws) 5 (center_depth ps ws)
  have hd := within_count _ _ (within_take (three_down ([] : Trees X) (ps ++ ws)).2 13) 13
    (by simp [depth])
  have bu : budget (everyThird 2) 15 = 5 := by decide
  have bc : budget (fun i => i == 2) 5 = 1 := by decide
  have bd : budget (everyThird 0) 13 = 5 := by decide
  rw [bu] at hu
  rw [bc] at hc
  rw [bd] at hd
  simp only [List.countP_append]
  omega

private theorem count_parallel_nil {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program B) :
    (parallel ([] : Program A) p).countP Inverse.phaseClock = p.countP Inverse.phaseClock := by
  simp [parallel, List.countP_map, Function.comp_def]

variable [Fintype X] [DecidableEq X]

theorem leading_with_phase_count (seed : Layer X)
    (hs : ∀ g ∈ seed.gates, Pairing.PreparationUndo.Reflection g)
    (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    (SeedClock.leadingWith seed ps ws).countP Inverse.phaseClock ≤ 11 := by
  rw [SeedClock.leadingWith, List.countP_append, phase_count_reflection (leading_with_head_reflection seed hs ps ws),
    Nat.zero_add, count_parallel_nil]
  exact and_clocks_phase_count ps ws h

/-- At height at most seven, the unsplit downward circuit contributes seven
phase clocks. Counting it once avoids treating its tail as Clifford. -/
theorem complete_phase_count_seven (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 7) :
    (leading ps ws ++ finish ps ws).countP Inverse.phaseClock ≤ 15 := by
  have hu := within_count _ _ (three_up ([] : Trees X) (ps ++ ws)).2 21
    (up_depth [] (ps ++ ws) (by simp) h)
  have hc := within_count _ _ (within_center ps ws) 5 (center_depth ps ws)
  have hd := within_count _ _ (three_down ([] : Trees X) (ps ++ ws)).2 21
    (down_depth [] (ps ++ ws) (by simp) h)
  rw [show budget (everyThird 2) 21 = 7 by decide] at hu
  rw [show budget (fun i => i == 2) 5 = 1 by decide] at hc
  rw [show budget (everyThird 0) 21 = 7 by decide] at hd
  have he :
      ((down [] (ps ++ ws)).take 13).countP Inverse.phaseClock +
      ((down [] (ps ++ ws)).drop 13).countP Inverse.phaseClock =
      (down [] (ps ++ ws)).countP Inverse.phaseClock := by
    rw [← List.countP_append, List.take_append_drop]
  simp only [leading, finish, tail, copiedTail, Schedule.tail, List.countP_append,
    count_parallel_nil, phase_count_reflection (leading_head_reflection ps ws),
    phase_count_reflection (cleanup_reflection ps ws), Nat.zero_add, Nat.add_zero]
  omega

end DepthReduction.Efficient.Factory.Schedule.Rows
