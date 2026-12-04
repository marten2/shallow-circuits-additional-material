module

public import DepthReduction.Manuscript.ClassicalGates
public import DepthReduction.Exact.SuppliedFamilies

/-! # Parallel ordinary evaluation of unrolled binary trees -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Exact.FanoutExpansion

noncomputable section

/-- All paths are padded to the same depth. A gate that uses fewer than
two inputs can ignore either argument or both. -/
inductive Tree (I : Type) : ℕ → Type
  | leaf (i : I) : Tree I 0
  | branch {d : ℕ} (f : Bool → Bool → Bool) (left right : Tree I d) : Tree I (d+1)

/-- Maximum number of nonlinear binary nodes along a root-to-leaf path. -/
def Tree.andDepth {I : Type} : {d : ℕ} → Tree I d → ℕ
  | _, .leaf _ => 0
  | _, .branch f l r => max l.andDepth r.andDepth + (if nonlinear f then 1 else 0)

theorem Tree.andDepth_le_depth {I : Type} {d : ℕ} (t : Tree I d) : t.andDepth ≤ d := by
  induction t with
  | leaf i => exact le_rfl
  | @branch d f l r hl hr =>
    unfold Tree.andDepth
    have h := max_le hl hr
    split <;> omega

def Leaves : ℕ → Type
  | 0 => Unit
  | d+1 => Leaves d ⊕ Leaves d

def Wires : ℕ → Type
  | 0 => Unit
  | d+1 => (Wires d ⊕ Wires d) ⊕ Unit

instance leavesDec : (d : ℕ) → DecidableEq (Leaves d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 =>
    have : DecidableEq (Leaves d) := leavesDec d
    inferInstanceAs (DecidableEq (Leaves d ⊕ Leaves d))

instance wiresDec : (d : ℕ) → DecidableEq (Wires d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 =>
    have : DecidableEq (Wires d) := wiresDec d
    inferInstanceAs (DecidableEq ((Wires d ⊕ Wires d) ⊕ Unit))

instance leavesFin : (d : ℕ) → Fintype (Leaves d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    have : Fintype (Leaves d) := leavesFin d
    inferInstanceAs (Fintype (Leaves d ⊕ Leaves d))

instance wiresFin : (d : ℕ) → Fintype (Wires d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    have : Fintype (Wires d) := wiresFin d
    inferInstanceAs (Fintype ((Wires d ⊕ Wires d) ⊕ Unit))

def root : (d : ℕ) → Wires d
  | 0 => ()
  | _+1 => .inr ()

def leafWire : (d : ℕ) → Leaves d ↪ Wires d
  | 0 => Function.Embedding.refl Unit
  | d+1 => ((leafWire d).sumMap (leafWire d)).trans Function.Embedding.inl

def load : (d : ℕ) → (Leaves d → Bool) → (Wires d → Bool)
  | 0,x => x
  | d+1,x => Sum.elim (Sum.elim (load d (x ∘ Sum.inl)) (load d (x ∘ Sum.inr))) (fun _ => false)

def labels {I : Type} : {d : ℕ} → Tree I d → Leaves d → I
  | _, .leaf i => fun _ => i
  | _, .branch _ l r => Sum.elim (labels l) (labels r)

def value {I : Type} : {d : ℕ} → Tree I d → (Leaves d → Bool) → Bool
  | _, .leaf _, x => x ()
  | _, .branch f l r, x => f (value l (x ∘ Sum.inl)) (value r (x ∘ Sum.inr))

theorem load_leaf (d : ℕ) (x : Leaves d → Bool) (i : Leaves d) :
    load d x (leafWire d i) = x i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases i with i|i
    · exact ih (x ∘ Sum.inl) i
    · exact ih (x ∘ Sum.inr) i

theorem load_nonleaf (d : ℕ) (x : Leaves d → Bool) (i : Wires d)
    (out : i ∉ Set.range (leafWire d)) : load d x i = false := by
  induction d with
  | zero => exact (out ⟨i,rfl⟩).elim
  | succ d ih =>
    rcases i with (i|i)|i
    · exact ih (x ∘ Sum.inl) i (fun ⟨j,h⟩ => out ⟨.inl j,congrArg (fun q : Wires d => (Sum.inl (Sum.inl q) : (Wires d ⊕ Wires d) ⊕ Unit)) h⟩)
    · exact ih (x ∘ Sum.inr) i (fun ⟨j,h⟩ => out ⟨.inr j,congrArg (fun q : Wires d => (Sum.inl (Sum.inr q) : (Wires d ⊕ Wires d) ⊕ Unit)) h⟩)
    · rfl

theorem leaves_card (d : ℕ) : Fintype.card (Leaves d) = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Leaves d ⊕ Leaves d) = _
    rw [Fintype.card_sum, ih, pow_succ]
    omega

theorem wires_card (d : ℕ) : Fintype.card (Wires d) + 1 = 2*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card ((Wires d ⊕ Wires d) ⊕ Unit) + 1 = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,pow_succ]
    omega

theorem run_pullback_of_basis {A : Type} [Fintype A] [DecidableEq A] (p : Program A)
    (f : (A → Bool) → A → Bool) (h : ∀ v, run p (basis v) = basis v ∘ f)
    (ψ : Ket A) : run p ψ = ψ ∘ f := by
  classical
  have expand : ψ = ∑ v : A → Bool, ψ v • basis v := by
    funext x
    simp [basis,Finset.sum_ite_eq]
  conv_lhs => rw [expand]
  rw [← linearRun_apply,map_sum]
  simp only [map_smul,linearRun_apply,h]
  funext x
  simp [basis,Finset.sum_ite_eq]

def sumWord {A B : Type} (e : Equiv.Perm (A → Bool)) (f : Equiv.Perm (B → Bool)) :
    Equiv.Perm (A ⊕ B → Bool) where
  toFun x := Sum.elim (e (x ∘ Sum.inl)) (f (x ∘ Sum.inr))
  invFun x := Sum.elim (e.symm (x ∘ Sum.inl)) (f.symm (x ∘ Sum.inr))
  left_inv x := by
    funext i
    rcases i with i|i
    · exact congrFun (e.symm_apply_apply _) i
    · exact congrFun (f.symm_apply_apply _) i
  right_inv x := by
    funext i
    rcases i with i|i
    · exact congrFun (e.apply_symm_apply _) i
    · exact congrFun (f.apply_symm_apply _) i

theorem parallel_pullback {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (e : Equiv.Perm (A → Bool)) (f : Equiv.Perm (B → Bool))
    (hp : ∀ ψ, run p ψ = ψ ∘ e.symm) (hq : ∀ ψ, run q ψ = ψ ∘ f.symm)
    (ψ : Ket (A ⊕ B)) : run (parallel p q) ψ = ψ ∘ (sumWord e f).symm := by
  apply run_pullback_of_basis
  intro v
  have packed : tensor (basis (v ∘ Sum.inl)) (basis (v ∘ Sum.inr)) = basis v := by
    rw [← tensor_basis]
    congr 1
    funext i
    cases i <;> rfl
  conv_lhs => rw [← packed]
  rw [parallel_run,hp,hq,← packed]
  rfl

/-- Compute all nodes in one forward sweep. The intermediate values
remain in their own wires for one subsequent inverse sweep. -/
theorem compute_tree_path {I : Type} {d : ℕ} (t : Tree I d) :
    ∃ (p : Program (Wires d)) (e : Equiv.Perm (Wires d → Bool)),
      depth p ≤ 43*d ∧ OrdinaryProgram p ∧ (∀ ψ, run p ψ = ψ ∘ e.symm) ∧
      (∀ x, e (load d x) (root d) = value t x) ∧
      PathBudget.Bound p (fun _ => 0) (fun _ => 43*t.andDepth) := by
  induction t with
  | leaf i => exact ⟨[],Equiv.refl _,Nat.zero_le _,by simp [OrdinaryProgram],fun _ => rfl,fun _ => rfl,.nil (fun _ => le_rfl)⟩
  | @branch d f l r il ir =>
    obtain ⟨p,e,dp,op,ep,vp,bp⟩ := il
    obtain ⟨q,g,dq,oq,eq,vq,bq⟩ := ir
    let a : (Wires d ⊕ Wires d) ⊕ Unit := .inl (.inl (root d))
    let b : (Wires d ⊕ Wires d) ⊕ Unit := .inl (.inr (root d))
    let c : (Wires d ⊕ Wires d) ⊕ Unit := .inr ()
    have ab : a ≠ b := by simp [a,b]
    have ac : a ≠ c := by simp [a,c]
    have bc : b ≠ c := by simp [b,c]
    obtain ⟨s,ds,os,bs,es⟩ := binary_gate_path a b c ab ac bc f
    let pre : Program ((Wires d ⊕ Wires d) ⊕ Unit) := parallel (parallel p q) ([] : Program Unit)
    let E := sumWord (sumWord e g) (Equiv.refl (Unit → Bool))
    let f' := (writeBit_twice a b c ac bc f).toPerm _
    refine ⟨pre++s,E.trans f',?_,?_,?_,?_,?_⟩
    · have dd := parallel_depth (parallel p q) ([] : Program Unit)
      have de : depth (parallel p q) ≤ 43*d := (parallel_depth p q).trans_le (max_le dp dq)
      have preD : depth pre ≤ 43*d := dd.trans_le (max_le de (Nat.zero_le _))
      have z : depth (pre++s) = depth pre+depth s := List.length_append
      exact z.trans_le (by omega)
    · exact ordinary_append (ordinary_parallel _ _ (ordinary_parallel p q op oq) (by simp [OrdinaryProgram])) os
    · intro ψ
      have act : run pre ψ = ψ ∘ E.symm :=
        parallel_pullback (parallel p q) [] (sumWord e g) (Equiv.refl _)
          (parallel_pullback p q e g ep eq) (fun _ => rfl) ψ
      exact (run_append pre s ψ).trans ((congrArg (run s) act).trans
        ((es (ψ ∘ E.symm)).trans rfl))
    · intro x
      change Function.update (E (load (d+1) x)) c
        (xor ((E (load (d+1) x)) c) (f ((E (load (d+1) x)) a) ((E (load (d+1) x)) b))) c = _
      rw [Function.update_self]
      change xor false (f (e (load d (x ∘ Sum.inl)) (root d)) (g (load d (x ∘ Sum.inr)) (root d))) = _
      rw [Bool.false_xor,vp,vq]
      rfl

    · let B := max l.andDepth r.andDepth
      have hp := PathBudget.weaken (PathBudget.parallel_uniform bp bq) (fun _ => le_rfl)
        (fun _ => max_le (Nat.mul_le_mul_left _ (le_max_left l.andDepth r.andDepth))
          (Nat.mul_le_mul_left _ (le_max_right l.andDepth r.andDepth)))
      have preBudget := PathBudget.parallel_uniform (q := ([] : Program Unit)) hp
        (.nil (fun _ => Nat.zero_le (43*B)))
      have h : PathBudget.Bound pre (fun _ => 0) (fun _ => 43*B) := by
        simpa [pre,B] using preBudget
      have total := PathBudget.append_uniform h bs
      change PathBudget.Bound (pre++s) (fun _ => 0)
        (fun _ => 43*(Tree.branch f l r).andDepth)
      cases q : nonlinear f <;> simpa [Tree.andDepth,q,B,Nat.mul_add] using total

/-- Phase-one computation of the tree in its own wires for clean readout. -/
theorem compute_tree {I : Type} {d : ℕ} (t : Tree I d) :
    ∃ (p : Program (Wires d)) (e : Equiv.Perm (Wires d → Bool)),
      depth p ≤ 43*d ∧ OrdinaryProgram p ∧ (∀ ψ, run p ψ = ψ ∘ e.symm) ∧
      ∀ x, e (load d x) (root d) = value t x := by
  obtain ⟨p,e,d,o,act,v,_⟩ := compute_tree_path t
  exact ⟨p,e,d,o,act,v⟩


end

end DepthReduction.Manuscript.Classical
