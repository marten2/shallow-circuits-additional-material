module

public import DepthReduction.Exact.FormulaBarrier

/-! # Logarithmic-depth balancing for Boolean formulas

A cut isolates a subtree with between one third and two thirds of the
leaves. Replacing that subtree by each Boolean constant and selecting
between the results gives two extra levels per round. -/

@[expose] public section

namespace DepthReduction.Exact.FormulaBarrier

open Manuscript.Classical
open Circuit (Clean Program depth)
open Paper.Composition (Register)

noncomputable section

private def leafCount {I : Type} : Formula I → ℕ
  | .const _ | .lit .. => 1
  | .and l r | .or l r => leafCount l + leafCount r

private theorem leafCount_pos {I : Type} (f : Formula I) : 0 < leafCount f := by
  induction f <;> simp only [leafCount] <;> omega

private theorem leafCount_le_size {I : Type} (f : Formula I) : leafCount f ≤ f.size := by
  induction f <;> simp only [leafCount, Formula.size] <;> omega

private def join {I : Type} (andGate : Bool) (l r : Formula I) : Formula I :=
  if andGate then .and l r else .or l r

private theorem leafCount_join {I : Type} (b : Bool) (l r : Formula I) :
    leafCount (join b l r) = leafCount l + leafCount r := by
  cases b <;> rfl

private theorem eval_join {I : Type} (b : Bool) (x : I → Bool) (l r : Formula I) :
    (join b l r).eval x = (if b then (l.eval x && r.eval x) else (l.eval x || r.eval x)) := by
  cases b <;> rfl

private structure Cut {I : Type} (f : Formula I) where
  subtree : Formula I
  plug : Formula I → Formula I
  outside : ℕ
  rebuild : plug subtree = f
  count : ∀ g, leafCount (plug g) = outside + leafCount g
  congrEval : ∀ (x : I → Bool) (g h : Formula I), g.eval x = h.eval x →
    (plug g).eval x = (plug h).eval x

private def Cut.root {I : Type} (f : Formula I) : Cut f :=
  ⟨f, id, 0, rfl, by simp, fun _ _ _ eq => eq⟩

private def Cut.left {I : Type} {l : Formula I} (c : Cut l) (r : Formula I) (b : Bool) :
    Cut (join b l r) :=
  ⟨c.subtree, fun g => join b (c.plug g) r, c.outside + leafCount r,
    by rw [c.rebuild],
    fun g => by rw [leafCount_join, c.count]; ac_rfl,
    fun x g h same => by simp only [eval_join, c.congrEval x g h same]⟩

private def Cut.right {I : Type} {r : Formula I} (c : Cut r) (l : Formula I) (b : Bool) :
    Cut (join b l r) :=
  ⟨c.subtree, fun g => join b l (c.plug g), leafCount l + c.outside,
    by rw [c.rebuild],
    fun g => by rw [leafCount_join, c.count, Nat.add_assoc],
    fun x g h same => by simp only [eval_join, c.congrEval x g h same]⟩

private def MediumCut {I : Type} {f : Formula I} (c : Cut f) (m : ℕ) : Prop :=
  m < leafCount c.subtree ∧ leafCount c.subtree ≤ 2*m

private theorem cut_join {I : Type} (l r : Formula I) (b : Bool) (m : ℕ)
    (ihL : m < leafCount l → ∃ c : Cut l, MediumCut c m)
    (ihR : m < leafCount r → ∃ c : Cut r, MediumCut c m)
    (large : m < leafCount (join b l r)) :
    ∃ c : Cut (join b l r), MediumCut c m := by
  by_cases small : leafCount (join b l r) ≤ 2*m
  · exact ⟨Cut.root _, large, small⟩
  rw [leafCount_join] at small
  by_cases leftLarge : m < leafCount l
  · obtain ⟨c, hc⟩ := ihL leftLarge
    exact ⟨c.left r b, hc⟩
  · obtain ⟨c, hc⟩ := ihR (by omega)
    exact ⟨c.right l b, hc⟩

private theorem exists_cut {I : Type} (f : Formula I) (m : ℕ) (hm : 0 < m)
    (large : m < leafCount f) : ∃ c : Cut f, MediumCut c m := by
  induction f with
  | const b => simp [leafCount] at large; omega
  | lit i b => simp [leafCount] at large; omega
  | and l r ihL ihR => exact cut_join l r true m ihL ihR large
  | or l r ihL ihR => exact cut_join l r false m ihL ihR large

private theorem Cut.shrinks {I : Type} {f : Formula I} (c : Cut f) (b : Bool)
    (h : MediumCut c (leafCount f / 3)) (big : 12 ≤ leafCount f) :
    4*leafCount c.subtree ≤ 3*leafCount f ∧
      4*leafCount (c.plug (.const b)) ≤ 3*leafCount f := by
  have hc := c.count c.subtree
  rw [c.rebuild] at hc
  have hb := c.count (.const b)
  simp only [leafCount] at hb
  obtain ⟨low, high⟩ := h
  omega

private theorem Cut.eval_select {I : Type} {f : Formula I} (c : Cut f) (x : I → Bool) :
    f.eval x =
      if c.subtree.eval x then (c.plug (.const true)).eval x else (c.plug (.const false)).eval x := by
  have eq := c.congrEval x c.subtree (.const (c.subtree.eval x)) rfl
  rw [c.rebuild] at eq
  cases h : c.subtree.eval x <;> simp_all

private def treeEval {I : Type} {d : ℕ} (t : Tree I d) (x : I → Bool) : Bool :=
  evalTrees (fun _ : Unit => t) x ()

@[simp] private theorem treeEval_leaf {I : Type} (i : I) (x : I → Bool) :
    treeEval (.leaf i) x = x i := rfl

@[simp] private theorem treeEval_branch {I : Type} {d : ℕ} (b : Bool → Bool → Bool)
    (l r : Tree I d) (x : I → Bool) :
    treeEval (.branch b l r) x = b (treeEval l x) (treeEval r x) := rfl

private def inputAtDepth {I : Type} (i : I) : (d : ℕ) → Tree I d
  | 0 => .leaf i
  | d+1 => .branch (fun a _ => a) (inputAtDepth i d) (inputAtDepth i d)

@[simp] private theorem inputAtDepth_eval {I : Type} (i : I) (d : ℕ) (x : I → Bool) :
    treeEval (inputAtDepth i d) x = x i := by
  induction d <;> simp [inputAtDepth, *]

private theorem plain_tree {I : Type} (i : I) (f : Formula I) :
    ∀ d, leafCount f ≤ d → ∃ t : Tree I d, ∀ x, treeEval t x = f.eval x := by
  induction f with
  | const b =>
    intro d hd
    cases d with
    | zero => simp [leafCount] at hd
    | succ d =>
      exact ⟨.branch (fun _ _ => b) (inputAtDepth i d) (inputAtDepth i d), fun _ => rfl⟩
  | lit j b =>
    intro d hd
    cases d with
    | zero => simp [leafCount] at hd
    | succ d =>
      exact ⟨.branch (fun a _ => xor a b) (inputAtDepth j d) (inputAtDepth j d),
        fun x => by simp [Formula.eval]⟩
  | and l r ihL ihR =>
    intro d hd
    have lpos := leafCount_pos l
    have rpos := leafCount_pos r
    simp only [leafCount] at hd
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨t, ht⟩ := ihL d (by omega)
      obtain ⟨u, hu⟩ := ihR d (by omega)
      exact ⟨.branch (· && ·) t u, fun x => by simp [Formula.eval, ht, hu]⟩
  | or l r ihL ihR =>
    intro d hd
    have lpos := leafCount_pos l
    have rpos := leafCount_pos r
    simp only [leafCount] at hd
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨t, ht⟩ := ihL d (by omega)
      obtain ⟨u, hu⟩ := ihR d (by omega)
      exact ⟨.branch (· || ·) t u, fun x => by simp [Formula.eval, ht, hu]⟩

private def selectTree {I : Type} {d : ℕ} (s t u : Tree I d) : Tree I (d+2) :=
  .branch (· || ·) (.branch (· && ·) s t) (.branch (fun a b => !a && b) s u)

@[simp] private theorem selectTree_eval {I : Type} {d : ℕ} (s t u : Tree I d)
    (x : I → Bool) :
    treeEval (selectTree s t u) x = if treeEval s x then treeEval t x else treeEval u x := by
  simp only [selectTree, treeEval_branch]
  cases treeEval s x <;> simp

/-- Cubing the leaf count turns a three-quarter reduction into a drop
of one bit in its logarithmic budget. -/
private theorem cube_shrinks {m n k : ℕ} (shrink : 4*m ≤ 3*n) (bound : n^3 ≤ 2^(k+1)) :
    m^3 ≤ 2^k := by
  have h := Nat.pow_le_pow_left shrink 3
  simp only [mul_pow] at h
  norm_num at h
  rw [pow_succ 2 k] at bound
  omega

private theorem balance_at_depth {I : Type} (input : I) (k : ℕ) (f : Formula I)
    (bound : leafCount f ^ 3 ≤ 2^k) :
    ∃ t : Tree I (2*k+11), ∀ x, treeEval t x = f.eval x := by
  induction k generalizing f with
  | zero =>
    have small : leafCount f ≤ 11 := by
      by_contra! h
      have bad : 12^3 ≤ leafCount f ^ 3 := Nat.pow_le_pow_left h 3
      norm_num at bad bound
      omega
    exact plain_tree input f _ (by omega)
  | succ k ih =>
    by_cases small : leafCount f ≤ 11
    · exact plain_tree input f _ (by omega)
    have big : 12 ≤ leafCount f := by omega
    obtain ⟨c, hc⟩ := exists_cut f (leafCount f / 3) (by omega) (by omega)
    obtain ⟨s, hs⟩ := ih c.subtree (cube_shrinks (c.shrinks true hc big).1 bound)
    obtain ⟨t, ht⟩ := ih (c.plug (.const true)) (cube_shrinks (c.shrinks true hc big).2 bound)
    obtain ⟨u, hu⟩ := ih (c.plug (.const false)) (cube_shrinks (c.shrinks false hc big).2 bound)
    have depth_eq : 2*k+11+2 = 2*(k+1)+11 := by omega
    refine ⟨cast (congrArg (Tree I) depth_eq) (selectTree s t u), fun x => ?_⟩
    have eval_cast {d e : ℕ} (eq : d = e) (v : Tree I d) :
        treeEval (cast (congrArg (Tree I) eq) v) x = treeEval v x := by subst e; rfl
    rw [eval_cast depth_eq (selectTree s t u), selectTree_eval, hs, ht, hu]
    exact (c.eval_select x).symm

/-- The padded-tree formulation of Boolean formula balancing used by
the oracle theorem, with an explicit factor and an empty-input case. -/
theorem balance_formula {I : Type} (f : Formula I) :
    (∃ b : Bool, ∀ x, f.eval x = b) ∨
    ∃ (d : ℕ) (t : Tree I d), d ≤ 17*Nat.clog 2 (f.size+2) ∧
      ∀ x, evalTrees (fun _ : Unit => t) x () = f.eval x := by
  classical
  by_cases hi : Nonempty I
  · obtain ⟨i⟩ := hi
    let k := Nat.clog 2 (leafCount f ^ 3)
    let L := Nat.clog 2 (f.size+2)
    have prime : 1 < (2 : ℕ) := by decide
    obtain ⟨t, ht⟩ := balance_at_depth i k f (Nat.le_pow_clog prime _)
    refine Or.inr ⟨_, t, ?_, ht⟩
    have hb : f.size+2 ≤ 2^L := Nat.le_pow_clog prime _
    have hbase : 1 ≤ L := by
      by_contra! h
      have h₁ := leafCount_pos f
      have h₂ := leafCount_le_size f
      have eq : L = 0 := by omega
      rw [eq, pow_zero] at hb
      omega
    have bounded : leafCount f ^ 3 ≤ 2^(3*L) := by
      rw [Nat.mul_comm 3, pow_mul]
      exact Nat.pow_le_pow_left ((leafCount_le_size f).trans (by omega)) _
    have hk : k ≤ 3*L := (Nat.clog_le_iff_le_pow prime).mpr bounded
    omega
  · refine Or.inl ⟨f.eval (fun _ => false), fun x => ?_⟩
    have same : x = fun _ => false := funext fun i => (hi ⟨i⟩).elim
    rw [same]

/-- Self-contained inhabitant of the balancing contract. -/
def spiraBalancing : FormulaBalancing :=
  ⟨17, fun f => balance_formula f⟩

/-- Formula-width upper bound without an external balancing input. -/
theorem formula_oracle_unconditional :
    ∃ C : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] (f : Formula I),
      ∃ (a : Register) (p : Program ((I ⊕ Unit) ⊕ a.Wire)),
        Clean p (· ∘ xorWrite (fun x _ => f.eval x)) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((I ⊕ Unit) ⊕ a.Wire) ≤
          Fintype.card I+2^(C*(Nat.clog 2 (f.size+2)+1)^2) :=
  formula_oracle spiraBalancing

/-- Arbitrarily large oracle-width lower bounds imply superpolynomial
formula size, without a separate balancing assumption. -/
theorem superpolynomial_formula_lower_bound_unconditional
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (wide : ∀ C n₀ : ℕ, ∃ n ≥ n₀, ∀ (a : Register) (p : Program ((Fin n ⊕ Unit) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (fun x _ => f n x)) → depth p ≤ Manuscript.depthBound →
      2^(C*(Nat.clog 2 (n+2)+1)^2) < Fintype.card ((Fin n ⊕ Unit) ⊕ a.Wire)) :
    ∀ k n₀ : ℕ, ∃ n ≥ n₀, ∀ g : Formula (Fin n), (∀ x, g.eval x = f n x) → (n+2)^k < g.size :=
  superpolynomial_formula_lower_bound spiraBalancing f wide

end

end DepthReduction.Exact.FormulaBarrier
