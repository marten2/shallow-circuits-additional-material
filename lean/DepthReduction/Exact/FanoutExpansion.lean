module

public import DepthReduction.Efficient.OverlappingPrograms
public import Mathlib.Data.Nat.Log

/-! # Ancilla-free CNOT expansion of a fanout gate -/

@[expose] public section

namespace DepthReduction.Exact.FanoutExpansion

open Circuit

variable {W : Type*} [DecidableEq W]

/-- Every other target remains active after one pairing round. -/
def keep : List W → List W
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: keep xs

omit [DecidableEq W] in
private theorem mem_keep {xs : List W} {j : W} (h : j ∈ keep xs) : j ∈ xs := by
  induction xs using keep.induct with
  | case1 => exact h
  | case2 => exact h
  | case3 a b xs ih =>
    rcases List.mem_cons.mp h with e | e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih e))

omit [DecidableEq W] in
private theorem keep_nodup (xs : List W) (h : xs.Nodup) : (keep xs).Nodup := by
  induction xs using keep.induct with
  | case1 => exact h
  | case2 => exact h
  | case3 a b xs ih =>
    exact List.nodup_cons.mpr
      ⟨fun hm => (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ (mem_keep hm)), ih h.of_cons.of_cons⟩

omit [DecidableEq W] in
private theorem keep_length (xs : List W) : (keep xs).length = (xs.length + 1) / 2 := by
  induction xs using keep.induct with
  | case1 => simp [keep]
  | case2 => simp [keep]
  | case3 a b xs ih =>
    simp only [keep, List.length_cons, ih]
    omega

/-- Apply the disjoint pairwise CNOTs to a computational-basis word. -/
def pairWord : List W → (W → Bool) → W → Bool
  | [], x | [_], x => x
  | a :: b :: xs, x => flipTargets a {b} (pairWord xs x)

private theorem pairWord_outside (xs : List W) (x : W → Bool) (j : W)
    (hj : j ∉ xs) : pairWord xs x j = x j := by
  induction xs using keep.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ih =>
    have hne : j ≠ b := fun e => hj (by simp [e])
    have ht : j ∉ xs := fun h => hj (by simp [h])
    simpa [pairWord, flipTargets, hne] using ih ht

private theorem pairWord_agree (xs : List W) (u v : W → Bool)
    (h : ∀ j ∈ xs, u j = v j) {j : W} (hj : j ∈ xs) :
    pairWord xs u j = pairWord xs v j := by
  induction xs using keep.induct generalizing j with
  | case1 => simp at hj
  | case2 => exact h j hj
  | case3 d e ts ih =>
    simp only [pairWord, flipTargets]
    have agree : ∀ i ∈ ts, u i = v i := fun i hi => h i (by simp [hi])
    have same (i : W) (hi : i ∈ d :: e :: ts) : pairWord ts u i = pairWord ts v i := by
      by_cases ht : i ∈ ts
      · exact ih agree ht
      · rw [pairWord_outside ts u i ht, pairWord_outside ts v i ht]
        exact h _ hi
    rw [same j hj, same d (by simp)]

private theorem pair_conjugates (c : W) (xs : List W) (nd : xs.Nodup) (hc : c ∉ xs)
    (x : W → Bool) :
    pairWord xs (flipTargets c (keep xs).toFinset (pairWord xs x)) =
      flipTargets c xs.toFinset x := by
  induction xs using keep.induct generalizing x with
  | case1 => simp [pairWord, keep]
  | case2 => rfl
  | case3 a b xs ih =>
    have hab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have ha : a ∉ xs := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have hb : b ∉ xs := (List.nodup_cons.mp nd.of_cons).1
    have hc' : c ∉ xs := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun e => hc (by simp [e])
    have hbK : b ∉ keep xs := fun h => hb (mem_keep h)
    let y := flipTargets a {b} (pairWord xs x)
    let z := flipTargets c (a :: keep xs).toFinset y
    have hyc : y c = x c := by simp [y, flipTargets, hcb, pairWord_outside xs x c hc']
    have hya : y a = x a := by simp [y, flipTargets, hab, pairWord_outside xs x a ha]
    have hyb : y b = xor (x b) (x a) := by
      simp [y, flipTargets, pairWord_outside xs x a ha, pairWord_outside xs x b hb]
    have hz : ∀ j ∈ xs, z j = flipTargets c (keep xs).toFinset (pairWord xs x) j := by
      intro j hj
      have ja : j ≠ a := fun e => ha (e ▸ hj)
      have jb : j ≠ b := fun e => hb (e ▸ hj)
      simp [z, y, flipTargets, ja, jb, hcb]
    funext j
    change flipTargets a {b} (pairWord xs z) j = _
    by_cases ja : j = a
    · subst j
      rw [flipTargets, ite_eq_right (by simpa using hab), pairWord_outside xs z a ha]
      simp [flipTargets, z, hya, hyc]
    by_cases jb : j = b
    · subst j
      have hxor (p q r : Bool) : xor (xor p q) (xor q r) = xor p r := by decide +revert
      rw [flipTargets, ite_eq_left (by simp), pairWord_outside xs z a ha, pairWord_outside xs z b hb]
      simp [flipTargets, Ne.symm hab, z, hya, hyb, hyc, hbK, hxor]
    by_cases hj : j ∈ xs
    · simp only [flipTargets, Finset.mem_singleton, jb, ite_false]
      rw [pairWord_agree xs z _ hz hj, congrFun (ih nd.of_cons.of_cons hc' x) j]
      simp [flipTargets, hj]
    · have hK : j ∉ keep xs := fun h => hj (mem_keep h)
      rw [flipTargets, ite_eq_right (by simpa using jb), pairWord_outside xs z j hj]
      simp [flipTargets, jb, z, y, ja, hK, hj, pairWord_outside xs x j hj]


/-- The gate set used by a CNOT-only network. -/
def IsCNOT : Gate W → Prop
  | .cnot .. => True
  | _ => False

private theorem matching (xs : List W) (nd : xs.Nodup) :
    ∃ l : Layer W, (∀ g ∈ l.gates, IsCNOT g ∧ ∀ j ∈ g.support, j ∈ xs) ∧
      ∀ ψ x, sweep l.gates ψ x = ψ (pairWord xs x) := by
  induction xs using keep.induct with
  | case1 => exact ⟨⟨[], by simp⟩, by simp, fun _ _ => rfl⟩
  | case2 => exact ⟨⟨[], by simp⟩, by simp, fun _ _ => rfl⟩
  | case3 a b xs ih =>
    obtain ⟨l, hl, act⟩ := ih nd.of_cons.of_cons
    have hab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have ha : a ∉ xs := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have hb : b ∉ xs := (List.nodup_cons.mp nd.of_cons).1
    let g : Gate W := .cnot a b hab
    refine ⟨⟨g :: l.gates, List.pairwise_cons.mpr ⟨?_, l.disjoint⟩⟩, ?_, ?_⟩
    · intro k hk
      apply Finset.disjoint_left.mpr
      intro j hj hjk
      have jt := (hl k hk).2 j hjk
      simp only [g, Gate.support, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ha jt
      · exact hb jt
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · refine ⟨trivial, ?_⟩
        intro j hj
        simp only [g, Gate.support, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp
      · exact ⟨(hl k hk).1, fun j hj => by simp [(hl k hk).2 j hj]⟩
    · intro ψ x
      rw [sweep_cons, act]
      rfl

private theorem list_expansion (c : W) (xs : List W) (nd : xs.Nodup) (hc : c ∉ xs) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 xs.length + 1 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsCNOT g ∧ ∀ j ∈ g.support, j = c ∨ j ∈ xs) ∧
      ∀ ψ x, run p ψ x = ψ (flipTargets c xs.toFinset x) := by
  generalize eq : xs.length = k
  induction k using Nat.strong_induction_on generalizing xs with
  | ind k ih =>
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
    · exact ⟨[], by simp [depth], by simp, fun ψ x => by
        change ψ x = ψ (flipTargets c ∅ x)
        congr 1
        ⟩
    · have ne : c ≠ a := by simpa using hc
      let g : Gate W := .cnot c a ne
      refine ⟨serial [g], by simp [serial, depth], ?_, fun _ _ => rfl⟩
      intro l hl k hk
      simp only [serial, List.map_cons, List.map_nil, List.mem_singleton] at hl
      subst l
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨trivial, by simp [g, Gate.support]⟩
    · let targets := a :: b :: xs
      have len : (keep targets).length = (targets.length + 1) / 2 := keep_length _
      have lt : (keep targets).length < targets.length := by
        rw [len]
        simp only [targets, List.length_cons]
        omega
      obtain ⟨sub, dep, gates, subAction⟩ :=
        ih (keep targets).length (lt.trans_eq eq) (keep targets)
          (keep_nodup _ nd) (fun h => hc (mem_keep h)) rfl
      obtain ⟨l, matched, action⟩ := matching targets nd
      refine ⟨l :: (sub ++ [l]), ?_, ?_, ?_⟩
      · have hlog : Nat.clog 2 targets.length = Nat.clog 2 (keep targets).length + 1 := by
          rw [len, Nat.clog_of_two_le (by decide : 1 < 2) (by simp [targets])]
          congr 2

        rw [← eq]
        change depth (l :: (sub ++ [l])) ≤ 2 * Nat.clog 2 targets.length + 1
        rw [hlog]
        simp only [depth, List.length_cons, List.length_append, List.length_nil] at dep ⊢
        omega
      · intro t ht g hg
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨(matched g hg).1, fun j hj => .inr ((matched g hg).2 j hj)⟩
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨hgate, hsupport⟩ := gates t ht g hg
          exact ⟨hgate, fun j hj => (hsupport j hj).imp_right mem_keep⟩
        · obtain rfl := List.mem_singleton.mp ht
          exact ⟨(matched g hg).1, fun j hj => .inr ((matched g hg).2 j hj)⟩
      · intro ψ x
        rw [run_cons, run_append, run_singleton, action, subAction, action,
          pair_conjugates c targets nd hc]


/-- An ancilla-free CNOT circuit on the original gate support with exactly the
same action on every ket as the native fanout gate, at logarithmic depth. -/
theorem expand_gate (c : W) (targets : Finset W) (hc : c ∉ targets) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 targets.card + 1 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsCNOT g ∧ g.support ⊆ insert c targets) ∧
      ∀ ψ, run p ψ = (Gate.fanout c targets hc).act ψ := by
  obtain ⟨p, dep, gates, action⟩ :=
    list_expansion c targets.toList (Finset.nodup_toList _) (by simpa using hc)
  refine ⟨p, by simpa using dep, ?_, ?_⟩
  · intro l hl g hg
    refine ⟨(gates l hl g hg).1, ?_⟩
    intro j hj
    simpa using (gates l hl g hg).2 j hj
  · intro ψ
    funext x
    simpa [Gate.act] using action ψ x


/-- The native basis with the unbounded fanout gate removed. -/
def IsOrdinary : Gate W → Prop
  | .fanout .. => False
  | _ => True

/-- A layer that contains no T gate. -/
def NoT (l : Layer W) : Prop := ∀ g ∈ l.gates, ∀ w, g ≠ .T w

open OverlappingPrograms
section Layers

variable {W : Type} [DecidableEq W]

private theorem zip_gates {P : Gate W → Prop} (p q : Program W) (h : Separate p q)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, P g) (hq : ∀ l ∈ q, ∀ g ∈ l.gates, P g) :
    ∀ l ∈ zip p q h, ∀ g ∈ l.gates, P g := by
  induction p generalizing q with
  | nil => exact hq
  | cons l p ih =>
    cases q with
    | nil => exact hp
    | cons r q =>
      intro a ha g hg
      rcases List.mem_cons.mp ha with rfl | ht
      · exact (List.mem_append.mp hg).elim (hp l (by simp) g) (hq r (by simp) g)
      · exact ih q (separate_tail h) (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun a ha => hq a (List.mem_cons_of_mem _ ha)) a ht g hg

private theorem zip_tail_noT (p q : Program W) (h : Separate p q)
    (hp : ∀ l ∈ p.drop 1, NoT l) (hq : ∀ l ∈ q.drop 1, NoT l) :
    ∀ l ∈ (zip p q h).drop 1, NoT l := by
  cases p with
  | nil => exact hq
  | cons l p =>
    cases q with
    | nil => exact hp
    | cons r q => exact zip_gates p q (separate_tail h) hp hq

private theorem replacement_tracked (g : Gate W) (k : ℕ) (size : g.support.card ≤ k) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ f ∈ l.gates, IsOrdinary f ∧ f.support ⊆ g.support) ∧
      (∀ l ∈ p.drop 1, NoT l) ∧ ((∀ i, g ≠ .T i) → ∀ l ∈ p, NoT l) ∧ ∀ ψ, run p ψ = g.act ψ := by
  have one (hg : IsOrdinary g) :
      ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ f ∈ l.gates, IsOrdinary f ∧ f.support ⊆ g.support) ∧
      (∀ l ∈ p.drop 1, NoT l) ∧ ((∀ i, g ≠ .T i) → ∀ l ∈ p, NoT l) ∧ ∀ ψ, run p ψ = g.act ψ := by
    refine ⟨serial [g], by simp [serial, depth], ?_, by simp [serial], ?_,fun _ => rfl⟩
    · intro l hl f hf
      simp [serial] at hl
      subst l
      simp only [List.mem_singleton] at hf
      subst f
      exact ⟨hg, Finset.Subset.rfl⟩
    · intro nt l hl f hf
      simp [serial] at hl
      subst l
      obtain rfl := List.mem_singleton.mp hf
      exact nt
  cases g with
  | H | S | T | cnot => exact one trivial
  | fanout c s hc =>
    obtain ⟨p, dep, gates, action⟩ := expand_gate c s hc
    have hs : s.card ≤ k := (Finset.card_le_card (Finset.subset_insert c s)).trans size
    refine ⟨p, dep.trans (by gcongr), ?_, ?_, ?_, action⟩
    · intro l hl f hf
      obtain ⟨hf', support⟩ := gates l hl f hf
      exact ⟨by cases f <;> trivial, support⟩
    · intro l hl f hf w e
      subst f
      exact (gates l (List.mem_of_mem_drop hl) _ hf).1

    · intro _ l hl f hf w e
      subst f
      exact (gates l hl _ hf).1

theorem replacement (g : Gate W) (k : ℕ) (size : g.support.card ≤ k) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ f ∈ l.gates, IsOrdinary f ∧ f.support ⊆ g.support) ∧
      (∀ l ∈ p.drop 1, NoT l) ∧ ∀ ψ, run p ψ = g.act ψ := by
  obtain ⟨p,d,o,t,_,h⟩ := replacement_tracked g k size
  exact ⟨p,d,o,t,h⟩

private theorem expand_list (gs : List (Gate W))
    (disj : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (k : ℕ) (size : ∀ g ∈ gs, g.support.card ≤ k) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ f ∈ l.gates, IsOrdinary f ∧ ∃ g ∈ gs, f.support ⊆ g.support) ∧
      (∀ l ∈ p.drop 1, NoT l) ∧ ((∀ g ∈ gs, ∀ i, g ≠ .T i) → ∀ l ∈ p, NoT l) ∧
      ∀ ψ, run p ψ = sweep gs ψ := by
  induction gs with
  | nil => exact ⟨[], by simp [depth], by simp, by simp, by simp, fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨p, dp, pg, pt, pn, pa⟩ := replacement_tracked g k (size g (by simp))
    obtain ⟨q, dq, qg, qt, qn, qa⟩ := ih disj.tail (fun h hh => size h (List.mem_cons_of_mem _ hh))
    have sep : Separate p q := by
      intro l hl r hr f hf h hh
      obtain ⟨u, hu, hsub⟩ := (qg r hr h hh).2
      exact ((List.pairwise_cons.mp disj).1 u hu).mono (pg l hl f hf).2 hsub
    refine ⟨zip p q sep, by rw [zip_depth]; exact max_le dp dq, ?_,
      zip_tail_noT p q sep pt qt, ?_,?_⟩
    · apply zip_gates (P := fun f => IsOrdinary f ∧ ∃ u ∈ g :: gs, f.support ⊆ u.support) p q sep
      · intro l hl f hf
        exact ⟨(pg l hl f hf).1, g, by simp, (pg l hl f hf).2⟩
      · intro l hl f hf
        obtain ⟨ord, u, hu, sub⟩ := qg l hl f hf
        exact ⟨ord, u, List.mem_cons_of_mem _ hu, sub⟩
    · intro nt
      exact zip_gates p q sep (pn (nt g List.mem_cons_self))
        (qn (fun x hx => nt x (List.mem_cons_of_mem _ hx)))
    · intro ψ
      rw [zip_run, pa, qa, sweep_cons]

/-- Expand every gate in one clock in parallel, preserving its exact action.
Any T gates in the resulting program occur in its first clock. -/
theorem expand_layer (l : Layer W) (k : ℕ) (size : ∀ g ∈ l.gates, g.support.card ≤ k) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g) ∧
      (∀ l ∈ p.drop 1, NoT l) ∧ ∀ ψ, run p ψ = run [l] ψ := by
  obtain ⟨p, dep, gates, noT, _,act⟩ := expand_list l.gates l.disjoint k size
  exact ⟨p, dep, fun l hl g hg => (gates l hl g hg).1, noT, act⟩

/-- Fanout expansion of a Clifford clock stays in the Clifford alphabet. -/
theorem expand_layer_clifford (l : Layer W) (k : ℕ) (size : ∀ g ∈ l.gates, g.support.card ≤ k)
    (cl : NoT l) :
    ∃ p : Program W, depth p ≤ 2 * Nat.clog 2 k + 1 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g) ∧
      (∀ l ∈ p, NoT l) ∧ ∀ ψ, run p ψ = run [l] ψ := by
  obtain ⟨p,d,o,_,nt,act⟩ := expand_list l.gates l.disjoint k size
  exact ⟨p,d,fun l hl g hg => (o l hl g hg).1,nt cl,act⟩

/-- Count the clocks in a native program that contain at least one T gate. -/
noncomputable def tClocks (p : Program W) : ℕ := by
  classical
  exact p.countP (fun l => decide (¬ NoT l))

private theorem tClocks_append (p q : Program W) : tClocks (p ++ q) = tClocks p + tClocks q := by
  classical
  simp [tClocks]

private theorem tClocks_le_one (p : Program W) (h : ∀ l ∈ p.drop 1, NoT l) : tClocks p ≤ 1 := by
  classical
  cases p with
  | nil => simp [tClocks]
  | cons l q =>
    have zero : q.countP (fun a => decide (¬ NoT a)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha
      simpa using h a ha
    simp only [tClocks, List.countP_cons, zero, Nat.zero_add]
    split <;> omega

/-- Eliminate fanout on a fixed register. The T-depth is at most the original
clock depth and each source clock costs at most logarithmically many clocks. -/
theorem expand_program (p : Program W) (k : ℕ) (size : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k) :
    ∃ q : Program W, depth q ≤ depth p * (2 * Nat.clog 2 k + 1) ∧ tClocks q ≤ depth p ∧
      (∀ l ∈ q, ∀ g ∈ l.gates, IsOrdinary g) ∧ ∀ ψ, run q ψ = run p ψ := by
  induction p with
  | nil => exact ⟨[], by simp [depth], by simp [tClocks, depth], by simp, fun _ => rfl⟩
  | cons l p ih =>
    obtain ⟨a, da, ga, ta, ea⟩ := expand_layer l k (size l (by simp))
    obtain ⟨b, db, tb, gb, eb⟩ := ih (fun r hr => size r (List.mem_cons_of_mem _ hr))
    refine ⟨a ++ b, ?_, ?_, ?_, ?_⟩
    · simp only [depth, List.length_append, List.length_cons, Nat.succ_mul] at da db ⊢
      omega
    · rw [tClocks_append]
      have h := tClocks_le_one a ta
      change _ ≤ depth p + 1
      omega
    · intro r hr
      exact (List.mem_append.mp hr).elim (ga r) (gb r)
    · intro ψ
      simp only [run_append, eb, ea, run_cons, run_nil]

end Layers
abbrev OrdinaryProgram (p : Program W) := ∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g

theorem ordinary_append {p q : Program W} (hp : OrdinaryProgram p) (hq : OrdinaryProgram q) :
    OrdinaryProgram (p ++ q) :=
  fun l hl => (List.mem_append.mp hl).elim (hp l) (hq l)

theorem ordinary_rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    {p : Program A} (h : OrdinaryProgram p) : OrdinaryProgram (p.map (Layer.rename e)) := by
  intro l hl g hg
  obtain ⟨layer, hLayer, rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate, hGate, rfl⟩ := List.mem_map.mp hg
  cases gate <;> exact h layer hLayer _ hGate

theorem ordinary_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (hp : OrdinaryProgram p) (hq : OrdinaryProgram q) :
    OrdinaryProgram (parallel p q) := by
  have layer {l : Layer A} {r : Layer B}
      (hl : ∀ g ∈ l.gates, IsOrdinary g) (hr : ∀ g ∈ r.gates, IsOrdinary g) :
      ∀ g ∈ (parallelLayer l r).gates, IsOrdinary g := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      cases f <;> exact hl _ hf
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      cases f <;> exact hr _ hf
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact layer (by simp [idle]) (hq r hr)
  | cons l p ih =>
    cases q with
    | nil =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact layer (hp l (by simp)) (by simp [idle])
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        exact layer (hp r (List.mem_cons_of_mem _ hr)) (by simp [idle])
    | cons r q =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact layer (hp l (by simp)) (hq r (by simp))
      · exact ih q (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun a ha => hq a (List.mem_cons_of_mem _ ha)) a ha

end DepthReduction.Exact.FanoutExpansion
