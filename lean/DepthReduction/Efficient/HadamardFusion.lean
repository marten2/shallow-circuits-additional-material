module

public import DepthReduction.ExtractionOrdering
public import DepthReduction.FamilyPreparation
public import Mathlib.Data.Finset.SymmDiff

/-! # Fuse consecutive Hadamard layers using their symmetric difference -/

@[expose] public section
namespace DepthReduction.Circuit.HadamardFusion

open scoped symmDiff

variable {W : Type} [DecidableEq W]

def Pure (l : Layer W) : Prop := ∀ g ∈ l.gates, ∃ z, g = Gate.H z

/-- The Hadamard wires of a gate list in its original order. -/
def wires (gs : List (Gate W)) : List W :=
  gs.filterMap fun g => match g with
  | .H z => some z
  | _ => none

noncomputable def on (s : Finset W) : Layer W :=
  ⟨s.toList.map Gate.H, List.Pairwise.map _ (fun a b (h : a ≠ b) => by
    simpa [Gate.support] using h) s.nodup_toList⟩

/-- If both layers are Hadamard layers, a wire needs a gate exactly when
one of the layers used it. -/
noncomputable def fuse (l r : Layer W) : Layer W :=
  on ((wires l.gates).toFinset ∆ (wires r.gates).toFinset)

private theorem sweep_perm {xs ys : List W} (perm : xs.Perm ys) (ψ : Ket W) :
    sweep (xs.map Gate.H) ψ = sweep (ys.map Gate.H) ψ := by
  induction perm generalizing ψ with
  | nil => rfl
  | cons x h ih => simpa only [List.map_cons, sweep_cons] using ih ((Gate.H x).act ψ)
  | swap x y zs =>
    simp only [List.map_cons, sweep_cons]
    by_cases eq : x = y
    · subst y; rfl
    · rw [ExtractionOrdering.gate_commute (.H x) (.H y) (by simp [Gate.support, eq])]
  | trans h k ih ih' => exact (ih ψ).trans (ih' ψ)

private theorem insert_clock {s : Finset W} {a : W} (ha : a ∉ s) (ψ : Ket W) :
    run [on (insert a s)] ψ = (Gate.H a).act (run [on s] ψ) := by
  have move : (insert a s).toList.Perm (s.toList ++ [a]) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 ?_
    · exact List.nodup_append'.mpr ⟨s.nodup_toList, by simp, by simpa [List.disjoint_singleton]⟩
    · intro z; simp [or_comm]
  rw [run_singleton, run_singleton, on, on, sweep_perm move, List.map_append, sweep_append]
  rfl

private theorem hadamard_twice (a : W) (ψ : Ket W) :
    (Gate.H a).act ((Gate.H a).act ψ) = ψ := by
  funext x
  simpa [Gate.act, Slots.H, Function.update_idem] using
    congrFun (Slots.H_twice (fun b => ψ (Function.update x a b))) (x a)

private theorem toggle_clock (s : Finset W) (a : W) (ψ : Ket W) :
    (Gate.H a).act (run [on s] ψ) = run [on (if a ∈ s then s.erase a else insert a s)] ψ := by
  by_cases h : a ∈ s
  · simp only [h, ite_true]
    rw [← Finset.insert_erase h, insert_clock (Finset.notMem_erase _ _), hadamard_twice]
    simp
  · simp only [h, ite_false, insert_clock h]

private theorem on_fuse (s t : Finset W) (ψ : Ket W) :
    run [on (s ∆ t)] ψ = run [on t] (run [on s] ψ) := by
  induction t using Finset.induction_on with
  | empty => simp [on, run_singleton, symmDiff, sweep_nil]
  | @insert a t h ih =>
    rw [insert_clock h, ← ih, toggle_clock]
    apply congrArg (fun v => run [on v] ψ)
    ext z
    by_cases z = a
    · subst z
      by_cases ha : a ∈ s <;> simp [Finset.mem_symmDiff, ha, h]
    · rename_i ne
      by_cases ha : a ∈ s <;> simp [Finset.mem_symmDiff, ha, h, ne]

private theorem list_shape {gs : List (Gate W)} (h : ∀ g ∈ gs, ∃ z, g = Gate.H z) :
    (wires gs).map Gate.H = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨z,rfl⟩ := h g (List.mem_cons_self ..)
    exact congrArg (Gate.H z :: ·) (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private theorem clock_shape (l : Layer W) (h : Pure l) (ψ : Ket W) :
    run [l] ψ = run [on (wires l.gates).toFinset] ψ := by
  have nd : (wires l.gates).Nodup := by
    have dis := l.disjoint
    rw [← list_shape h, List.pairwise_map] at dis
    apply dis.imp
    intro a b
    simp [Gate.support]
  have perm : (wires l.gates).Perm (wires l.gates).toFinset.toList := by
    exact (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).2 (by simp)
  simpa only [run_singleton, on, list_shape h] using sweep_perm perm ψ

/-- Fuse on arbitrary inputs, including inputs entangled with work registers. -/
theorem fuse_run (l r : Layer W) (hl : Pure l) (hr : Pure r) (ψ : Ket W) :
    run [fuse l r] ψ = run [r] (run [l] ψ) := by
  rw [fuse, on_fuse, ← clock_shape l hl, ← clock_shape r hr]

theorem pure_fuse (l r : Layer W) : Pure (fuse l r) := by
  intro g hg
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨z, rfl⟩

theorem Pure.rename {V : Type} [DecidableEq V] {l : Layer W} (h : Pure l) (e : W ↪ V) :
    Pure (l.rename e) := by
  intro g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  obtain ⟨z,rfl⟩ := h q hq
  exact ⟨e z,rfl⟩

theorem Pure.parallelIdle {V : Type} [DecidableEq V] {l : Layer W} (h : Pure l) :
    Pure (parallelLayer l (idle : Layer V)) := by
  intro g hg
  change g ∈ l.gates.map (Gate.rename (Function.Embedding.inl : W ↪ W ⊕ V)) ++ [] at hg
  rw [List.append_nil] at hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  obtain ⟨z,rfl⟩ := h q hq
  exact ⟨.inl z,rfl⟩

/-- For a nonempty program, the first layer is a Hadamard clock. -/
def PureFirst (p : Program W) : Prop := ∀ l, p.head? = some l → Pure l

/-- For a nonempty program, the last layer is a Hadamard clock. -/
def PureLast (p : Program W) : Prop := ∀ l, p.getLast? = some l → Pure l

theorem pure_idle : Pure (idle : Layer W) := fun _ h => (List.not_mem_nil h).elim

theorem Pure.parallel {V : Type} [DecidableEq V] {l : Layer W} {r : Layer V}
    (h : Pure l) (k : Pure r) : Pure (parallelLayer l r) := by
  intro g hg
  exact (List.mem_append.mp hg).elim ((h.rename Function.Embedding.inl) g)
    ((k.rename Function.Embedding.inr) g)

theorem Pure.reversed {l : Layer W} (h : Pure l) : Pure (Inverse.reversed l) :=
  fun g hg => h g (List.mem_reverse.mp hg)

theorem pure_boundary [Fintype W] (m : W → Bool) : Pure (TerminalChain.boundary m) := by
  intro g hg
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨z,rfl⟩

theorem PureFirst.cons {l : Layer W} (h : Pure l) (p : Program W) : PureFirst (l :: p) := by
  intro a eq
  obtain rfl : l = a := Option.some.inj eq
  exact h

theorem PureLast.concat {l : Layer W} (h : Pure l) (p : Program W) : PureLast (p ++ [l]) := by
  intro a eq
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at eq
  obtain rfl := Option.some.inj eq
  exact h

theorem PureFirst.map {V : Type} [DecidableEq V] {p : Program W} (h : PureFirst p)
    (f : Layer W → Layer V) (hf : ∀ l, Pure l → Pure (f l)) : PureFirst (p.map f) := by
  intro r eq
  rw [List.head?_map] at eq
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact hf l (h l hl)

theorem PureLast.map {V : Type} [DecidableEq V] {p : Program W} (h : PureLast p)
    (f : Layer W → Layer V) (hf : ∀ l, Pure l → Pure (f l)) : PureLast (p.map f) := by
  intro r eq
  rw [List.getLast?_map] at eq
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact hf l (h l hl)

theorem pure_first_parallel {V : Type} [DecidableEq V] (p : Program W) (q : Program V)
    (h : PureFirst p) (k : PureFirst q) : PureFirst (parallel p q) := by
  cases p with
  | nil => exact k.map _ (fun _ h => pure_idle.parallel h)
  | cons l p =>
    cases q with
    | nil => exact PureFirst.cons ((h l rfl).parallel pure_idle) _
    | cons r q => exact PureFirst.cons ((h l rfl).parallel (k r rfl)) _

theorem pure_last_parallel {V : Type} [DecidableEq V] (p : Program W) (q : Program V)
    (h : PureLast p) (k : PureLast q) : PureLast (parallel p q) := by
  induction p generalizing q with
  | nil => exact k.map _ (fun _ h => pure_idle.parallel h)
  | cons l p ih =>
    cases q with
    | nil =>
      have eq : parallel (l :: p) ([] : Program V) = (l :: p).map (parallelLayer · idle) := rfl
      rw [eq]
      exact h.map _ (fun _ h => h.parallel pure_idle)
    | cons r q =>
      by_cases hp : p = []
      · by_cases hq : q = []
        · subst p; subst q
          exact PureLast.concat ((h l rfl).parallel (k r rfl)) []
        · have hn : parallel p q ≠ [] := by
            intro eq
            have dep := parallel_depth p q
            rw [eq, depth, List.length_nil, hp, depth, List.length_nil, Nat.zero_max] at dep
            exact hq (List.length_eq_zero_iff.mp dep.symm)
          intro a eq
          change (parallelLayer l r :: parallel p q).getLast? = some a at eq
          rw [List.getLast?_cons_of_ne_nil hn] at eq
          exact ih q (fun z hz => by simp [hp] at hz)
            (fun z hz => k z ((List.getLast?_cons_of_ne_nil hq).trans hz)) a eq
      · have hn : parallel p q ≠ [] := by
          intro eq
          have dep := parallel_depth p q
          rw [eq, depth, List.length_nil] at dep
          exact hp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
            ((Nat.le_max_left (depth p) (depth q)).trans_eq dep.symm)))
        intro a eq
        change (parallelLayer l r :: parallel p q).getLast? = some a at eq
        rw [List.getLast?_cons_of_ne_nil hn] at eq
        apply ih q (fun z hz => h z ((List.getLast?_cons_of_ne_nil hp).trans hz)) _ a eq
        intro z hz
        have hq : q ≠ [] := fun hq => by simp [hq] at hz
        exact k z ((List.getLast?_cons_of_ne_nil hq).trans hz)

theorem pure_first_family {I : Type} (T : I → Type) [∀ i, DecidableEq (T i)]
    (f : ((i : I) × T i) ↪ W) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (T i)) (h : ∀ i, PureFirst (p i)) :
    PureFirst (FamilyPreparation.program T f is nd p) := by
  classical
  have bundled : ∀ js, PureFirst (FamilyPreparation.runTogether T p js) := by
    intro js
    induction js with
    | nil => simp [PureFirst, FamilyPreparation.runTogether]
    | cons j js ih => exact pure_first_parallel (p j) _ (h j) ih
  unfold FamilyPreparation.program
  exact (pure_first_parallel _ [] (bundled is) (by simp [PureFirst])).map _ (fun _ hp => hp.rename _)

theorem pure_last_family {I : Type} (T : I → Type) [∀ i, DecidableEq (T i)]
    (f : ((i : I) × T i) ↪ W) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (T i)) (h : ∀ i, PureLast (p i)) :
    PureLast (FamilyPreparation.program T f is nd p) := by
  classical
  have bundled : ∀ js, PureLast (FamilyPreparation.runTogether T p js) := by
    intro js
    induction js with
    | nil => simp [PureLast, FamilyPreparation.runTogether]
    | cons j js ih => exact pure_last_parallel (p j) _ (h j) ih
  unfold FamilyPreparation.program
  exact (pure_last_parallel _ [] (bundled is) (by simp [PureLast])).map _ (fun _ hp => hp.rename _)

noncomputable def prepend (l : Layer W) (p : Program W) : Program W := by
  classical
  exact match p with
  | [] => [l]
  | r :: rest => if Pure l ∧ Pure r then fuse l r :: rest else l :: r :: rest

/-- Collapse adjacent Hadamard clocks wherever their masks overlap or are disjoint. -/
noncomputable def compress (p : Program W) : Program W := p.foldr prepend []

theorem prepend_run (l : Layer W) (p : Program W) (ψ : Ket W) :
    run (prepend l p) ψ = run p (run [l] ψ) := by
  cases p with
  | nil => rfl
  | cons r rest =>
    simp only [prepend]
    split
    · next h =>
      rw [run_cons, run_cons, ← run_singleton, ← run_singleton, fuse_run _ _ h.1 h.2]
    · rfl

theorem compress_run (p : Program W) (ψ : Ket W) : run (compress p) ψ = run p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change run (prepend l (compress p)) ψ = _
    rw [prepend_run, ih]
    rfl

private theorem prepend_length (l : Layer W) (p : Program W) :
    (prepend l p).length ≤ p.length + 1 := by
  cases p with
  | nil => rfl
  | cons r rest => simp only [prepend]; split <;> simp

theorem compress_length (p : Program W) : (compress p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons l p ih => exact (prepend_length _ _).trans (Nat.add_le_add_right ih 1)

private theorem prepend_has_pure_head (l : Layer W) (p : Program W) (h : Pure l) :
    ∃ r rest, prepend l p = r :: rest ∧ Pure r := by
  cases p with
  | nil => exact ⟨l, [], rfl, h⟩
  | cons r rest =>
    simp only [prepend]
    split
    · exact ⟨fuse l r, rest, rfl, pure_fuse l r⟩
    · exact ⟨l, r :: rest, rfl, h⟩

theorem compress_saves_adjacent (pre : Program W) (l r : Layer W) (post : Program W)
    (hl : Pure l) (hr : Pure r) :
    (compress (pre ++ l :: r :: post)).length + 1 ≤ (pre ++ l :: r :: post).length := by
  induction pre with
  | nil =>
    obtain ⟨u,v,head,hu⟩ := prepend_has_pure_head r (compress post) hr
    have plu : (prepend l (u :: v)).length = (u :: v).length := by simp [prepend, hl, hu]
    change (prepend l (prepend r (compress post))).length + 1 ≤ post.length + 2
    rw [head, plu, ← head]
    have bound := prepend_length r (compress post)
    have below := compress_length post
    omega
  | cons a pre ih =>
    change (prepend a (compress (pre ++ l :: r :: post))).length + 1 ≤
      (pre ++ l :: r :: post).length + 1
    have h := prepend_length a (compress (pre ++ l :: r :: post))
    omega

/-- Two distinct junctions save two clocks. The intervening list may be empty. -/
theorem compress_saves_two (pre mid post : Program W) (a b c d : Layer W)
    (ha : Pure a) (hb : Pure b) (hc : Pure c) (hd : Pure d) :
    (compress (pre ++ a :: b :: (mid ++ c :: d :: post))).length + 2 ≤
      (pre ++ a :: b :: (mid ++ c :: d :: post)).length := by
  induction pre with
  | nil =>
    let q := mid ++ c :: d :: post
    obtain ⟨u,v,head,hu⟩ := prepend_has_pure_head b (compress q) hb
    have eq : (compress (a :: b :: q)).length = (compress (b :: q)).length := by
      change (prepend a (prepend b (compress q))).length = (prepend b (compress q)).length
      rw [head]
      simp [prepend, ha, hu]
    change (compress (a :: b :: q)).length + 2 ≤ q.length + 2
    rw [eq]
    have sub := compress_saves_adjacent (b :: mid) c d post hc hd
    change (compress (b :: q)).length + 1 ≤ q.length + 1 at sub
    omega
  | cons x pre ih =>
    let rest := pre ++ a :: b :: (mid ++ c :: d :: post)
    change (compress rest).length + 2 ≤ rest.length at ih
    change (prepend x (compress rest)).length + 2 ≤ rest.length + 1
    have h := prepend_length x (compress rest)
    omega


theorem pure_first_compress (p : Program W) (h : PureFirst p) : PureFirst (compress p) := by
  cases p with
  | nil => exact h
  | cons l p =>
    obtain ⟨r, rest, eq, pure⟩ := prepend_has_pure_head l (compress p) (h l rfl)
    change PureFirst (prepend l (compress p))
    rw [eq]
    exact PureFirst.cons pure rest

private theorem pure_last_prepend (l : Layer W) (p : Program W) (hl : PureLast (l :: p))
    (h : PureLast p) : PureLast (prepend l p) := by
  cases p with
  | nil => exact hl
  | cons r p =>
    classical
    simp only [prepend]
    split
    · next pure =>
      intro a eq
      cases p with
      | nil =>
        obtain rfl : fuse l r = a := Option.some.inj eq
        exact pure_fuse l r
      | cons z zs =>
        rw [List.getLast?_cons_cons] at eq
        exact h a (List.getLast?_cons_cons.trans eq)
    · exact hl

theorem pure_last_compress (p : Program W) (h : PureLast p) : PureLast (compress p) := by
  induction p with
  | nil => exact h
  | cons l p ih =>
    have tailPure : PureLast p := by
      intro a eq
      have ne : p ≠ [] := fun he => by simp [he] at eq
      exact h a ((List.getLast?_cons_of_ne_nil ne).trans eq)
    change PureLast (prepend l (compress p))
    apply pure_last_prepend l (compress p) _ (ih tailPure)
    cases p with
    | nil => exact h
    | cons r p =>
      have hc : compress (r :: p) ≠ [] := by
        change prepend r (compress p) ≠ []
        cases compress p with
        | nil => simp [prepend]
        | cons z zs => simp only [prepend]; split <;> simp
      intro a eq
      rw [List.getLast?_cons_of_ne_nil hc] at eq
      exact ih tailPure a eq

/-- A single Hadamard clock at the entrance fits into the first clock of
an existing Hadamard-led schedule. -/
theorem compress_single_first {p q : Program W} (small : depth p ≤ 1) (hp : PureFirst p)
    (hq : PureFirst q) : depth (compress (p ++ q)) ≤ max 1 (depth q) := by
  by_cases he : p = []
  · subst p
    exact (compress_length q).trans (Nat.le_max_right ..)
  have one : p.length = 1 := by
    change p.length ≤ 1 at small
    have := List.length_pos_iff.mpr he
    omega
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
  cases q with
  | nil => exact (compress_length [a]).trans (Nat.le_max_left ..)
  | cons b q =>
    have h := compress_saves_adjacent [] a b q (hp _ rfl) (hq _ rfl)
    have len : depth (b :: q) ≤ max 1 (depth (b :: q)) := Nat.le_max_right ..
    change (compress (a :: b :: q)).length ≤ max 1 (b :: q).length
    change (b :: q).length ≤ max 1 (b :: q).length at len
    simp only [List.nil_append, List.length_cons] at h len ⊢
    omega

/-- A single Hadamard clock at the exit fits into the last clock of an
existing schedule ending with Hadamards. -/
theorem compress_single_last {p q : Program W} (small : depth q ≤ 1) (hp : PureLast p)
    (hq : PureFirst q) : depth (compress (p ++ q)) ≤ max 1 (depth p) := by
  by_cases he : q = []
  · subst q
    rw [List.append_nil]
    exact (compress_length p).trans (Nat.le_max_right ..)
  have one : q.length = 1 := by
    change q.length ≤ 1 at small
    have := List.length_pos_iff.mpr he
    omega
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
  induction p using List.reverseRecOn with
  | nil => exact (compress_length [a]).trans (Nat.le_max_left ..)
  | append_singleton p b ih =>
    have last : (p ++ [b]).getLast? = some b := by simp
    have h := compress_saves_adjacent p b a [] (hp _ last) (hq _ rfl)
    rw [List.append_assoc]
    change (compress (p ++ [b,a])).length ≤ max 1 (p ++ [b]).length
    simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
    omega

end DepthReduction.Circuit.HadamardFusion
