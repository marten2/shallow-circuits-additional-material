module

public import DepthReduction.Exact.FanoutExpansion
public import DepthReduction.Exact.TreeGateSupport
public import DepthReduction.NativePauli
public import DepthReduction.Exact.CleanCompression

/-! # Clean arithmetic from balanced AND trees -/

@[expose] public section

namespace DepthReduction.Exact.SmallArithmetic

open Circuit NativeBank FanoutExpansion TreeGateSupport

/-- The input bits and one arbitrary XOR target. -/
abbrev Logical (n : ℕ) := Fin n ⊕ Unit

private noncomputable def copyLayer (t : AndTree (Fin n)) : Layer (Logical n ⊕ t.Wires) :=
  Scatter.layer (fun i => (t.origin i).map Sum.inl)

private def treeBody (t : AndTree (Fin n)) : Program (Logical n ⊕ t.Wires) :=
  parallel ([] : Program (Logical n)) t.up ++
    serial [.cnot (.inr t.root) (.inl (.inr ())) (by simp)] ++
    parallel ([] : Program (Logical n)) t.down

private noncomputable def toggleTree (t : AndTree (Fin n)) : Program (Logical n ⊕ t.Wires) :=
  [copyLayer t] ++ treeBody t ++ [copyLayer t]

def toggleWord (x : Logical n → Bool) (b : Bool) : Logical n → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun u => xor (x (.inr u)) b)

private theorem copy_action (t : AndTree (Fin n)) (x : Logical n ⊕ t.Wires → Bool) :
    run [copyLayer t] (basis x) =
      basis (Scatter.copyWord (fun i => (t.origin i).map Sum.inl) x) := by
  classical
  let src : t.Wires → Option (Logical n) := fun i => (t.origin i).map Sum.inl
  funext y
  have eq : Scatter.copyWord src y = x ↔ y = Scatter.copyWord src x :=
    ⟨fun e => by rw [← e, Scatter.copy_twice], fun e => by rw [e, Scatter.copy_twice]⟩
  rw [run_singleton, copyLayer, Scatter.layer_act]
  change basis x (Scatter.copyWord src y) = basis (Scatter.copyWord src x) y
  simp only [basis, eq]
  split <;> rfl

private theorem copy_zero (t : AndTree (Fin n)) (x : Logical n → Bool) :
    Scatter.copyWord (fun i => (t.origin i).map Sum.inl)
        (Sum.elim x (fun _ => false)) = Sum.elim x (t.loaded (x ∘ Sum.inl)) := by
  funext j
  cases j with
  | inl a => rfl
  | inr i => cases h : t.origin i <;> simp [Scatter.copyWord, AndTree.loaded, h]

private theorem cnot_basis {W : Type*} [DecidableEq W] (c y : W) (ne : c ≠ y) (x : W → Bool) :
    run (serial [.cnot c y ne]) (basis x) = basis (flipTargets c {y} x) := by
  classical
  funext z
  have inv := flipTargets_twice c {y} (by simpa using ne)
  have eq : flipTargets c {y} z = x ↔ z = flipTargets c {y} x :=
    ⟨fun e => by rw [← e, inv], fun e => by rw [e, inv]⟩
  change basis x (flipTargets c {y} z) = _
  simp only [basis, eq]

private theorem toggleTree_basis (t : AndTree (Fin n)) (x : Logical n → Bool) :
    run (toggleTree t) (basis (Sum.elim x (fun _ => false))) =
      basis (Sum.elim (toggleWord x (t.all (x ∘ Sum.inl))) (fun _ => false)) := by
  let data := x ∘ Sum.inl
  let y := toggleWord x (t.all data)
  have hy : y ∘ Sum.inl = data := rfl
  have middle :
      flipTargets (.inr t.root) {(.inl (.inr ()) : Logical n ⊕ t.Wires)}
        (Sum.elim x (t.raised data)) = Sum.elim y (t.raised data) := by
    funext j
    rcases j with (i | u) | i
    · simp [flipTargets, y, toggleWord]
    · cases u
      simp [flipTargets, y, toggleWord, AndTree.raised_root]
    · simp [flipTargets]
  simp only [toggleTree, treeBody, run_append]
  rw [copy_action, copy_zero, tensor_basis, parallel_run, run_nil, AndTree.up_basis,
    ← tensor_basis, cnot_basis, middle, tensor_basis, parallel_run, run_nil,
    AndTree.down_basis, ← tensor_basis, copy_action, ← hy, ← copy_zero, Scatter.copy_twice]

private def negateInputs (n : ℕ) : Program (Logical n) :=
  parallel (NativePauli.program (fun _ => true) (fun _ => false)) ([] : Program Unit)

private def negateWord (x : Logical n → Bool) : Logical n → Bool :=
  Sum.elim (fun i => !x (.inl i)) (x ∘ Sum.inr)

private theorem negate_basis (x : Logical n → Bool) :
    run (negateInputs n) (basis x) = basis (negateWord x) := by
  classical
  have split : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  have action (v : Fin n → Bool) :
      PauliRigidity.pauli (fun _ => true) (fun _ => false) (basis v) =
        basis (fun i => !v i) := by
    funext y
    have eq : (fun i => !y i) = v ↔ y = (fun i => !v i) := by
      constructor <;> intro h <;> funext j
      · have e := congrFun h j
        cases hj : y j <;> simp_all
      · have e := congrFun h j
        cases hj : v j <;> simp_all
    have shift : PauliRigidity.shift (fun _ => true) y = (fun i => !y i) := by
      funext i; simp [PauliRigidity.shift]
    simp [PauliRigidity.pauli, PauliRigidity.weight, shift, basis, eq, Slots.phase]
  calc
    _ = run (negateInputs n) (basis (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))) :=
      congrArg (run (negateInputs n) ∘ basis) split.symm
    _ = _ := by
      rw [tensor_basis, negateInputs, parallel_run, run_nil, NativePauli.exact_action,
        action, ← tensor_basis]
      rfl

/-- XOR the all-zero predicate into the target. -/
def zeroWord (x : Logical n → Bool) : Logical n → Bool :=
  toggleWord x (decide (∀ i : Fin n, x (.inl i) = false))

/-- The clean all-zero oracle on arbitrary kets. -/
def zeroTest (ψ : Ket (Logical n)) : Ket (Logical n) := ψ ∘ zeroWord

private theorem zeroWord_involutive : Function.Involutive (zeroWord (n := n)) := by
  intro x
  funext j
  by_cases h : ∀ i : Fin n, x (.inl i) = false <;>
    cases j <;> simp [zeroWord, toggleWord, Function.comp_def, h]

private theorem zeroTest_basis (x : Logical n → Bool) : zeroTest (basis x) = basis (zeroWord x) := by
  classical
  funext y
  have inv := zeroWord_involutive (n := n)
  have eq : zeroWord y = x ↔ y = zeroWord x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  simp [zeroTest, basis, eq]

private theorem lift_basis {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A)
    (x : A → Bool) (z : B → Bool) (y : A → Bool) (act : run p (basis x) = basis y) :
    run (parallel p ([] : Program B)) (basis (Sum.elim x z)) = basis (Sum.elim y z) := by
  rw [tensor_basis, parallel_run, act, run_nil, ← tensor_basis]

private def zeroLinear (n : ℕ) : Ket (Logical n) →ₗ[ℂ] Ket (Logical n) where
  toFun := zeroTest
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cleanLinear {L A : Type} [Fintype A] : Ket L →ₗ[ℂ] Ket (L ⊕ A) where
  toFun := cleanInput
  map_add' x y := by
    funext j
    by_cases h : ∀ a : A, j (.inr a) = false <;> simp [cleanInput, h]
  map_smul' c x := by
    funext j
    by_cases h : ∀ a : A, j (.inr a) = false <;> simp [cleanInput, h]

private theorem exact_of_basis {A : Type} [Fintype A] [DecidableEq A]
    (p : Program (Logical n ⊕ A))
    (h : ∀ x : Logical n → Bool,
      run p (basis (Sum.elim x (fun _ => false))) =
        basis (Sum.elim (zeroWord x) (fun _ => false))) (ψ : Ket (Logical n)) :
    run p (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  classical
  have expansion : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, mul_ite]
  rw [← linearRun_apply]
  change ((linearRun p).comp cleanLinear) ψ = (cleanLinear.comp (zeroLinear n)) ψ
  rw [expansion, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_smul]
  congr 1
  change linearRun p (cleanInput (basis x)) = cleanInput (zeroTest (basis x))
  rw [linearRun_apply, zeroTest_basis, clean_tensor, clean_tensor, ← tensor_basis, ← tensor_basis]
  exact h x


private theorem bounded_negate (n : ℕ) : BoundedThree (negateInputs n) := by
  apply bounded_parallel _ _ ?_ (by simp [BoundedThree])
  have each (k : NativePauli.Kind) (m : Fin n → Bool) :
      ∀ g ∈ (NativePauli.gates k m).gates, g.support.card ≤ 3 := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    cases k <;> simp [NativePauli.Kind.gate, Gate.support]
  intro l hl
  simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact each _ _

private theorem bounded_body (t : AndTree (Fin n)) : BoundedThree (treeBody t) :=
  bounded_append (bounded_append
    (bounded_parallel _ _ (by simp [BoundedThree]) (bounded_tree t).1)
    (bounded_serial (by intro g hg; obtain rfl := List.mem_singleton.mp hg; apply cnot_small)))
    (bounded_parallel _ _ (by simp [BoundedThree]) (bounded_tree t).2)

private theorem depth_body (t : AndTree (Fin n)) : depth (treeBody t) = 20 * t.height + 1 := by
  have dep (p q : Program (Logical n ⊕ t.Wires)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  simp only [treeBody, dep, parallel_depth, AndTree.depth_up, AndTree.depth_down]
  change max 0 (10 * t.height) + 1 + max 0 (10 * t.height) = _
  omega

/-- Test whether all bits read by a prescribed tree are zero. The load and
unload share one native fanout clock each. -/
@[no_expose] noncomputable def nativeZeroReadout (t : AndTree (Fin n)) :
    Program (Logical n ⊕ t.Wires) :=
  let negate := parallel (negateInputs n) ([] : Program t.Wires)
  negate ++ toggleTree t ++ negate

theorem nativeZeroReadout_depth (t : AndTree (Fin n)) :
    depth (nativeZeroReadout t) = 20 * t.height + 15 := by
  change (parallel (negateInputs n) ([] : Program t.Wires) ++
    ([copyLayer t] ++ treeBody t ++ [copyLayer t]) ++
    parallel (negateInputs n) ([] : Program t.Wires)).length = _
  simp only [List.length_append, List.length_singleton]
  have neg : depth (parallel (negateInputs n) ([] : Program t.Wires)) = 6 := rfl
  have body := depth_body t
  unfold depth at neg body
  omega

theorem nativeZeroReadout_exact (t : AndTree (Fin n))
    (covers : ∀ x : Fin n → Bool, t.all x = decide (∀ i, x i = true))
    (ψ : Ket (Logical n)) :
    run (nativeZeroReadout t) (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  apply exact_of_basis
  intro x
  have bits : t.all (negateWord x ∘ Sum.inl) =
      decide (∀ i : Fin n, x (.inl i) = false) := by
    rw [covers]
    simp [negateWord, Function.comp_def]
  have word : negateWord (toggleWord (negateWord x)
      (t.all (negateWord x ∘ Sum.inl))) = zeroWord x := by
    rw [bits]
    funext i
    cases i <;> simp [negateWord, toggleWord, zeroWord, Function.comp_def]
  have neg (y : Logical n → Bool) :
      run (parallel (negateInputs n) ([] : Program t.Wires))
        (basis (Sum.elim y (fun _ => false))) =
        basis (Sum.elim (negateWord y) (fun _ => false)) :=
    lift_basis _ _ _ _ (negate_basis y)
  rw [nativeZeroReadout, run_append, run_append, neg, toggleTree_basis, neg, word]

private theorem all_bits (k : ℕ) (x : Fin (k + 1) → Bool) :
    (AndTree.ofList (0 : Fin (k + 1)) ((List.finRange k).map Fin.succ)).all x =
      decide (∀ i, x i = true) := by
  rw [AndTree.all_ofList]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  have covers (i : Fin (k + 1)) :
      i ∈ (0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ :=
    Fin.cases (by simp) (fun j => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simp, rfl⟩)) i
  exact ⟨fun h i => h i (covers i), fun h i _ => h i⟩

private theorem all_zero_succ (k : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Logical (k + 1) ⊕ a.Wire)),
      Fintype.card (Logical (k + 1) ⊕ a.Wire) ≤ 3 * (k + 1) + 1 ∧
      depth p ≤ 100 * Nat.clog 2 (k + 1) + 4 * Nat.clog 2 (3 * (k + 1) + 1) + 67 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  let t := AndTree.ofList (0 : Fin (k + 1)) ((List.finRange k).map Fin.succ)
  have size : t.size = k + 1 := by
    simp [t, AndTree.size_ofList]
  have ht := (t.height_le (AndTree.balanced_ofList ..))
  rw [size] at ht
  have width : Fintype.card (Logical (k + 1) ⊕ t.Wires) ≤ 3 * (k + 1) + 1 := by
    have hc := t.card_wires
    rw [size] at hc
    simp only [Logical, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨load, dl, ol, _, al⟩ := expand_layer (copyLayer t) (3 * (k + 1) + 1)
    (fun g _ => (Finset.card_le_univ g.support).trans width)
  obtain ⟨body, db, _, ob, ab⟩ := expand_program (treeBody t) 3 (bounded_body t)
  let neg := parallel (negateInputs (k + 1)) ([] : Program t.Wires)
  obtain ⟨flip, df, _, oflip, af⟩ := expand_program neg 3
    (bounded_parallel _ _ (bounded_negate _) (by simp [BoundedThree]))
  have nd : depth neg = 6 := rfl
  rw [nd] at df
  rw [depth_body] at db
  let p := flip ++ load ++ body ++ load ++ flip
  refine ⟨⟨t.Wires, inferInstance, inferInstance⟩, p, width, ?_, ?_, exact_of_basis p ?_⟩
  · have c : Nat.clog 2 3 = 2 := by decide
    rw [c] at df db
    simp only [p, depth, List.length_append] at dl db df ⊢
    omega
  · intro l hl g hg
    simp only [p, List.mem_append] at hl
    rcases hl with (((h | h) | h) | h) | h
    · exact oflip l h g hg
    · exact ol l h g hg
    · exact ob l h g hg
    · exact ol l h g hg
    · exact oflip l h g hg
  · intro x
    have clean := nativeZeroReadout_exact t (all_bits k) (basis x)
    rw [zeroTest_basis, clean_tensor, clean_tensor, ← tensor_basis, ← tensor_basis] at clean
    simpa only [p, nativeZeroReadout, toggleTree, run_append, af, al, ab] using clean


/-- The clock bound for testing an n-bit word with a balanced AND tree. -/
def depthBudget (n : ℕ) : ℕ :=
  100 * Nat.clog 2 n + 4 * Nat.clog 2 (3 * n + 1) + 67

/-- A zero flag can be XORed into an arbitrary target with logarithmic depth,
linear wire count and exact return of every scratch wire. -/
theorem all_zero (n : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Logical n ⊕ a.Wire)),
      Fintype.card (Logical n ⊕ a.Wire) ≤ 3 * n + 1 ∧ depth p ≤ depthBudget n ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  cases n with
  | succ k => exact all_zero_succ k
  | zero =>
    let target : Logical 0 ⊕ Empty := .inl (.inr ())
    let p : Program (Logical 0 ⊕ Empty) := serial (xGate target)
    refine ⟨⟨Empty, inferInstance, inferInstance⟩, p, by simp [Logical],
      by decide +revert, ?_, exact_of_basis p ?_⟩
    · intro l hl g hg
      simp only [p, xGate, zGate, serial, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        (obtain rfl := List.mem_singleton.mp hg; trivial)
    · intro x
      classical
      let v : Logical 0 ⊕ Empty → Bool := Sum.elim x (fun _ => false)
      let update (y : Logical 0 ⊕ Empty → Bool) := Function.update y target (!y target)
      have inv : Function.Involutive update := by
        intro y
        funext j
        by_cases e : j = target
        · subst j; simp [update]
        · simp [update, Function.update_of_ne e]
      have word : update v = Sum.elim (zeroWord x) (fun _ => false) := by
        funext j
        rcases j with (i | u) | i
        · exact Fin.elim0 i
        · cases u
          change Function.update v target (!v target) target = _
          have all : ∀ i : Fin 0, x (.inl i) = false := fun i => Fin.elim0 i
          simp [v, target, zeroWord, toggleWord, all]
        · exact Empty.elim i
      funext y
      change run p (basis v) y = _
      dsimp only [p]
      rw [run_serial, xGate_act, ← word]
      have eq : update y = v ↔ y = update v :=
        ⟨fun e => by rw [← e, inv], fun e => by rw [e, inv]⟩
      change basis v (update y) = basis (update v) y
      simp only [basis, eq]
      split <;> rfl


open Manuscript.Assembly

/-- Compress the bounded-arity all-zero test using the ordinary clause of the
manuscript theorem. Both the AND-tree workspace and the compiler workspace
are returned to zero. -/
theorem all_zero_constant_depth (n : ℕ) :
    ∃ (a : Paper.Composition.Register) (q : Program (Logical n ⊕ a.Wire)),
      Clean q (zeroTest (n := n)) ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (Logical n ⊕ a.Wire) ≤
        ordinaryPolynomial (3 * n + 1) (depthBudget n) *
          2 ^ (ordinaryExponent * (depthBudget n + 1) ^ 2) := by
  obtain ⟨a, p, width, dep, ordinary, action⟩ := all_zero n
  exact CleanCompression.compress a p zeroTest _ _ width dep ordinary action

end DepthReduction.Exact.SmallArithmetic
