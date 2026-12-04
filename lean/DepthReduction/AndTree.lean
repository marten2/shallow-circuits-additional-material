module

public import DepthReduction.LayeredToffoli

/-! # Balanced AND trees for monomial signs

A monomial sign is evaluated on private copies of its literals. The copies
are the leaves of a balanced binary tree, and every internal node owns one
fresh wire that can receive the AND of its two children through a layered
Toffoli. The two subtrees of a node work at the same time. A controlled sign
on their roots applies the sign of the whole tree, and the reversed subtrees
restore every internal wire. A single leaf gets a one-qubit sign.
-/

@[expose] public section

namespace DepthReduction.Circuit.NativeBank

noncomputable def basis {W : Type*} (v : W → Bool) : Ket W := fun y => by
  classical exact if y = v then 1 else 0

theorem tensor_basis {A B : Type*} (a : A → Bool) (b : B → Bool) :
    basis (Sum.elim a b) = tensor (basis a) (basis b) := by
  classical
  funext y
  have eq : y = Sum.elim a b ↔ y ∘ Sum.inl = a ∧ y ∘ Sum.inr = b := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨ha,hb⟩; funext j; cases j with
      | inl i => exact congrFun ha i
      | inr i => exact congrFun hb i
  by_cases l : y ∘ Sum.inl = a <;> by_cases r : y ∘ Sum.inr = b <;>
    simp [basis,tensor,eq,l,r]

end DepthReduction.Circuit.NativeBank

namespace DepthReduction.Circuit
open NativeBank

variable {W : Type*} [DecidableEq W]

/-- A layered Toffoli permutes the computational basis. -/
theorem toffoliLayers_basis (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (v : W → Bool) :
    run (toffoliLayers a b t ab at' bt) (basis v) =
      basis (Function.update v t (xor (v t) (v a && v b))) := by
  classical
  funext y
  rw [toffoliLayers_act]
  let σ (z : W → Bool) := Function.update z t (xor (z t) (z a && z b))
  have inv (z : W → Bool) : σ (σ z) = z := by
    funext j
    by_cases h : j = t
    · subst j; simp [σ, Function.update_of_ne at', Function.update_of_ne bt]
    · simp [σ, Function.update_of_ne h]
  have eq : σ y = v ↔ y = σ v := ⟨fun e => by rw [← e, inv], fun e => by rw [e, inv]⟩
  change basis v (σ y) = basis (σ v) y
  simp only [basis, eq]

theorem zGate_basis (q : W) (v : W → Bool) :
    sweep (zGate q) (basis v) = Slots.phase (v q) • basis v := by
  classical
  funext y
  rw [zGate_act]
  by_cases h : y = v
  · subst y; rfl
  · simp [basis, h]

theorem czLayers_basis (a b : W) (ab : a ≠ b) (v : W → Bool) :
    run (czLayers a b ab) (basis v) = Slots.phase (v a && v b) • basis v := by
  classical
  funext y
  rw [czLayers_act]
  by_cases h : y = v
  · subst y; rfl
  · simp [basis, h]

/-- A binary tree whose leaves are the literal occurrences of one monomial. -/
inductive AndTree (α : Type*) where
  | leaf (a : α)
  | node (l r : AndTree α)

namespace AndTree
variable {α : Type*}

def size : AndTree α → ℕ
  | leaf _ => 1
  | node l r => l.size + r.size

def height : AndTree α → ℕ
  | leaf _ => 0
  | node l r => max l.height r.height + 1

def all (x : α → Bool) : AndTree α → Bool
  | leaf a => x a
  | node l r => l.all x && r.all x

/-- Insert one more literal, exchanging the subtrees to keep their sizes
within one of each other. -/
def insert (a : α) : AndTree α → AndTree α
  | leaf b => node (leaf a) (leaf b)
  | node l r => node (insert a r) l

def ofList (a : α) : List α → AndTree α
  | [] => leaf a
  | b :: t => insert a (ofList b t)

def Balanced : AndTree α → Prop
  | leaf _ => True
  | node l r => (l.size = r.size ∨ l.size = r.size + 1) ∧ l.Balanced ∧ r.Balanced

theorem size_pos (t : AndTree α) : 0 < t.size := by
  induction t with
  | leaf a => exact Nat.one_pos
  | node l r hl hr => exact Nat.add_pos_left hl _

theorem size_insert (a : α) (t : AndTree α) : (insert a t).size = t.size + 1 := by
  induction t with
  | leaf b => rfl
  | node l r _ hr => simp only [insert, size, hr]; omega

theorem all_insert (a : α) (t : AndTree α) (x : α → Bool) :
    (insert a t).all x = (x a && t.all x) := by
  induction t with
  | leaf b => rfl
  | node l r _ hr =>
    simp only [insert, all, hr]
    cases x a <;> cases l.all x <;> cases r.all x <;> rfl

theorem balanced_insert (a : α) (t : AndTree α) (h : t.Balanced) : (insert a t).Balanced := by
  induction t with
  | leaf b => exact ⟨Or.inl rfl,trivial,trivial⟩
  | node l r _ hr =>
    obtain ⟨sizes,bl,br⟩ := h
    refine ⟨?_,hr br,bl⟩
    rw [size_insert]
    omega

theorem size_ofList (a : α) (t : List α) : (ofList a t).size = t.length + 1 := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => rw [ofList, size_insert, ih, List.length_cons]

theorem all_ofList (a : α) (t : List α) (x : α → Bool) : (ofList a t).all x = (a :: t).all x := by
  induction t generalizing a with
  | nil => simp [ofList, all]
  | cons b t ih => rw [ofList, all_insert, ih]; rfl

theorem balanced_ofList (a : α) (t : List α) : (ofList a t).Balanced := by
  induction t generalizing a with
  | nil => trivial
  | cons b t ih => exact balanced_insert a _ (ih b)

/-- A balanced tree is as shallow as its number of leaves permits. -/
theorem height_le (t : AndTree α) (h : t.Balanced) : t.height ≤ Nat.clog 2 t.size := by
  induction t with
  | leaf a => exact Nat.zero_le _
  | node l r hl hr =>
    obtain ⟨sizes,bl,br⟩ := h
    have pl := size_pos l
    have pr := size_pos r
    change max l.height r.height + 1 ≤ Nat.clog 2 (l.size + r.size)
    rw [Nat.clog_of_two_le (by decide) (by omega)]
    apply Nat.succ_le_succ
    apply max_le
    · exact (hl bl).trans (Nat.clog_mono_right 2 (by omega))
    · exact (hr br).trans (Nat.clog_mono_right 2 (by omega))

/-- One wire for every leaf and one for every internal node. -/
abbrev Wires : AndTree α → Type
  | leaf _ => Unit
  | node l r => (Wires l ⊕ Wires r) ⊕ Unit

instance wiresFintype : (t : AndTree α) → Fintype (Wires t)
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node l r => letI := wiresFintype l; letI := wiresFintype r
                inferInstanceAs (Fintype ((Wires l ⊕ Wires r) ⊕ Unit))

instance wiresEq : (t : AndTree α) → DecidableEq (Wires t)
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | node l r => letI := wiresEq l; letI := wiresEq r
                inferInstanceAs (DecidableEq ((Wires l ⊕ Wires r) ⊕ Unit))

theorem card_wires (t : AndTree α) : Fintype.card (Wires t) + 1 = 2 * t.size := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    change Fintype.card ((Wires l ⊕ Wires r) ⊕ Unit) + 1 = 2 * (l.size + r.size)
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega

def root : (t : AndTree α) → Wires t
  | leaf _ => ()
  | node _ _ => .inr ()

/-- The literal copied onto a leaf wire. Internal wires start at zero. -/
def origin : (t : AndTree α) → Wires t → Option α
  | leaf a, _ => some a
  | node l _, .inl (.inl i) => origin l i
  | node _ r, .inl (.inr i) => origin r i
  | node _ _, .inr _ => none

def loaded (x : α → Bool) (t : AndTree α) (i : Wires t) : Bool := ((origin t i).map x).getD false

/-- The values after the upward pass: every internal wire holds the AND of the leaves below it. -/
def raised (x : α → Bool) : (t : AndTree α) → Wires t → Bool
  | leaf a, _ => x a
  | node l _, .inl (.inl i) => raised x l i
  | node _ r, .inl (.inr i) => raised x r i
  | node l r, .inr _ => l.all x && r.all x

theorem loaded_node (x : α → Bool) (l r : AndTree α) :
    loaded x (node l r) = Sum.elim (Sum.elim (loaded x l) (loaded x r)) (fun _ => false) := by
  funext j; rcases j with (i|i)|i <;> rfl

theorem raised_node (x : α → Bool) (l r : AndTree α) :
    raised x (node l r) =
      Sum.elim (Sum.elim (raised x l) (raised x r)) (fun _ => l.all x && r.all x) := by
  funext j; rcases j with (i|i)|i <;> rfl

theorem raised_root (x : α → Bool) (t : AndTree α) : raised x t (root t) = t.all x := by
  cases t <;> rfl

/-- The Toffoli at a node, from the roots of its two children to its own wire. -/
def join (l r : AndTree α) : Program (Wires (node l r)) :=
  toffoliLayers (.inl (.inl (root l))) (.inl (.inr (root r))) (.inr ())
    (by simp) (by simp) (by simp)

def up : (t : AndTree α) → Program (Wires t)
  | leaf _ => []
  | node l r => parallel (parallel (up l) (up r)) ([] : Program Unit) ++ join l r

def down : (t : AndTree α) → Program (Wires t)
  | leaf _ => []
  | node l r => join l r ++ parallel (parallel (down l) (down r)) ([] : Program Unit)

/-- Apply a sign to the product and restore the intermediate values. The
two-child case uses a controlled sign directly on the two computed products. -/
def sign : (t : AndTree α) → Program (Wires t)
  | leaf _ => serial (zGate ())
  | node l r => parallel (parallel (up l) (up r)) ([] : Program Unit) ++
      czLayers (.inl (.inl (root l))) (.inl (.inr (root r))) (by simp) ++
      parallel (parallel (down l) (down r)) ([] : Program Unit)

private theorem join_basis (l r : AndTree α) (x : α → Bool) (c : Bool) :
    run (join l r) (basis (Sum.elim (Sum.elim (raised x l) (raised x r)) (fun _ => c))) =
      basis (Sum.elim (Sum.elim (raised x l) (raised x r)) (fun _ => xor c (l.all x && r.all x))) := by
  rw [join, toffoliLayers_basis]
  apply congrArg basis
  funext j
  rcases j with (i|i)|i
  · rfl
  · rfl
  · simp [raised_root]

theorem up_basis (x : α → Bool) (t : AndTree α) :
    run (up t) (basis (loaded x t)) = basis (raised x t) := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    rw [up, run_append, loaded_node, tensor_basis, tensor_basis, parallel_run,
      parallel_run, run_nil, hl, hr, ← tensor_basis, ← tensor_basis, join_basis, raised_node]
    simp

theorem down_basis (x : α → Bool) (t : AndTree α) :
    run (down t) (basis (raised x t)) = basis (loaded x t) := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    rw [down, run_append, raised_node, join_basis, Bool.xor_self, tensor_basis,
      tensor_basis, parallel_run, parallel_run, run_nil, hl, hr, ← tensor_basis, ← tensor_basis,
      loaded_node]

/-- On the loaded copies the tree multiplies by the sign of the monomial
and returns every wire to its loaded value. -/
theorem sign_basis (x : α → Bool) (t : AndTree α) :
    run (sign t) (basis (loaded x t)) = Slots.phase (t.all x) • basis (loaded x t) := by
  cases t with
  | leaf a =>
    rw [sign, run_serial, zGate_basis]
    rfl
  | node l r =>
    rw [sign, run_append, run_append, loaded_node, tensor_basis, tensor_basis,
      parallel_run, parallel_run, run_nil, up_basis, up_basis, ← tensor_basis, ← tensor_basis,
      czLayers_basis, ← linearRun_apply, map_smul, linearRun_apply,
      tensor_basis, tensor_basis, parallel_run, parallel_run, run_nil, down_basis, down_basis,
      ← tensor_basis, ← tensor_basis]
    change Slots.phase (raised x l (root l) && raised x r (root r)) • _ = _
    rw [raised_root, raised_root]
    rfl

theorem depth_up (t : AndTree α) : depth (up t) = toffoliDepth * t.height := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    have tail : depth (join l r) = toffoliDepth := toffoliLayers_depth ..
    have body : depth (parallel (parallel (up l) (up r)) ([] : Program Unit)) =
        max (max (toffoliDepth * l.height) (toffoliDepth * r.height)) 0 := by
      rw [parallel_depth, parallel_depth, hl, hr]; rfl
    have split : depth (up (node l r)) =
        depth (parallel (parallel (up l) (up r)) ([] : Program Unit)) + depth (join l r) :=
      List.length_append
    rw [split, body, tail]
    change max (max (toffoliDepth * l.height) (toffoliDepth * r.height)) 0 + toffoliDepth = toffoliDepth * (max l.height r.height + 1)
    unfold toffoliDepth
    omega

theorem depth_down (t : AndTree α) : depth (down t) = toffoliDepth * t.height := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    have head : depth (join l r) = toffoliDepth := toffoliLayers_depth ..
    have body : depth (parallel (parallel (down l) (down r)) ([] : Program Unit)) =
        max (max (toffoliDepth * l.height) (toffoliDepth * r.height)) 0 := by
      rw [parallel_depth, parallel_depth, hl, hr]; rfl
    have split : depth (down (node l r)) =
        depth (join l r) + depth (parallel (parallel (down l) (down r)) ([] : Program Unit)) :=
      List.length_append
    rw [split, body, head]
    change toffoliDepth + max (max (toffoliDepth * l.height) (toffoliDepth * r.height)) 0 = toffoliDepth * (max l.height r.height + 1)
    unfold toffoliDepth
    omega

theorem depth_sign (t : AndTree α) : depth (sign t) ≤ 20 * (t.height - 1) + 3 := by
  cases t with
  | leaf a =>
    change 2 ≤ 3
    decide
  | node l r =>
    have appendDepth (p q : Program (Wires (node l r))) : depth (p ++ q) = depth p + depth q :=
      List.length_append
    have upDepth : depth (parallel (parallel (up l) (up r)) ([] : Program Unit)) =
        max (toffoliDepth * l.height) (toffoliDepth * r.height) := by
      rw [parallel_depth, parallel_depth, depth_up, depth_up]
      exact Nat.max_zero _
    have downDepth : depth (parallel (parallel (down l) (down r)) ([] : Program Unit)) =
        max (toffoliDepth * l.height) (toffoliDepth * r.height) := by
      rw [parallel_depth, parallel_depth, depth_down, depth_down]
      exact Nat.max_zero _
    simp only [sign, appendDepth, upDepth, downDepth, czLayers_depth, height, toffoliDepth]
    omega

end AndTree
end DepthReduction.Circuit
