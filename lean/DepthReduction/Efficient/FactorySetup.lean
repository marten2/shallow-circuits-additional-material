module

public import DepthReduction.Efficient.TemporaryAnd

/-! # Concurrent setup for the temporary-AND trees

Separate a node's repetition controls from its descendants by relabelling
the physical wires. Repetition preparation and all descendant preparation
can then share the same three clock layers.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule

open Circuit TemporaryAnd FamilyPreparation

variable {L R : Type}

/-- Group the two first summands and the two second summands, keeping the
relative order within each pair. -/
def transposeSums (A B C D : Type) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr d) => .inr (.inr d)
  left_inv := by rintro ((a|b)|(c|d)) <;> rfl
  right_inv := by rintro ((a|c)|(b|d)) <;> rfl

abbrev Children (L R : Type) (is : List Query) := Bundle (fun _ => L ⊕ R) is
abbrev Controls (is : List Query) := Bundle (fun _ => Port Empty Empty) is

def controlPort : Port Empty Empty ≃ Unit := Equiv.sumEmpty Unit (Empty ⊕ Empty)

def joinRows (L R : Type) : (is : List Query) →
    (Controls is ⊕ Children L R is) ≃ Bundle (fun _ => Port L R) is
  | [] => Equiv.sumEmpty Empty Empty
  | _ :: is =>
    (transposeSums (Port Empty Empty) (Controls is) (L ⊕ R) (Children L R is)).trans
      (Equiv.sumCongr (Equiv.sumCongr controlPort (Equiv.refl _)) (joinRows L R is))

def joinNode (L R : Type) : Wire Empty Empty ⊕ Children L R queries ≃ Wire L R :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (joinRows L R queries))

def emptyState : Ket Empty := fun _ => 1

noncomputable def leafBasis (b : Bool) : Ket Unit :=
  fun x => bitBasis b (x ())

private theorem rows_state (v : Ket Unit) (ψ : Ket L) (φ : Ket R) (is : List Query) :
    relabel (joinRows L R is)
      (tensor (product (fun _ => Port Empty Empty)
          (fun _ => tensor v (tensor emptyState emptyState)) is)
        (product (fun _ => L ⊕ R) (fun _ => tensor ψ φ) is)) =
      product (fun _ => Port L R) (fun _ => tensor v (tensor ψ φ)) is := by
  induction is with
  | nil => funext x; simp [relabel,tensor,product]
  | cons q is ih =>
    funext x
    let y : Port L R ⊕ Bundle (fun _ => Port L R) is → Bool := x
    let s := y ∘ Sum.inr
    have ih' := congrFun ih s
    simp only [relabel, product, tensor, emptyState, mul_one, Function.comp_def]
    change (v (fun i => y (.inl (.inl i))) *
        product (fun _ => Port Empty Empty)
          (fun _ => tensor v (tensor emptyState emptyState)) is
          (fun i => s (joinRows L R is (.inl i)))) *
        ((ψ (fun i => y (.inl (.inr (.inl i)))) * φ (fun i => y (.inl (.inr (.inr i))))) *
          product (fun _ => L ⊕ R) (fun _ => tensor ψ φ) is
            (fun i => s (joinRows L R is (.inr i)))) =
      (v (fun i => y (.inl (.inl i))) *
        (ψ (fun i => y (.inl (.inr (.inl i)))) * φ (fun i => y (.inl (.inr (.inr i)))))) *
        product (fun _ => Port L R) (fun _ => tensor v (tensor ψ φ)) is s
    change product (fun _ => Port Empty Empty)
          (fun _ => tensor v (tensor emptyState emptyState)) is
          (fun i => s (joinRows L R is (.inl i))) *
        product (fun _ => L ⊕ R) (fun _ => tensor ψ φ) is
          (fun i => s (joinRows L R is (.inr i))) =
      product (fun _ => Port L R) (fun _ => tensor v (tensor ψ φ)) is s at ih'
    rw [← ih']
    ring

def childState (ψ : Ket L) (φ : Ket R) : Ket (Children L R queries) :=
  product (fun _ => L ⊕ R) (fun _ => tensor ψ φ) queries

theorem node_bare (ψ : Ket L) (φ : Ket R) (r : Bool) :
    relabel (joinNode L R) (tensor (bareBranch emptyState emptyState r) (childState ψ φ)) =
      bareBranch ψ φ r := by
  funext x
  have h := congrFun (rows_state (leafBasis r) ψ φ queries) (x ∘ Sum.inr)
  trans bitBasis r (x (.inl ())) *
    relabel (joinRows L R queries)
      (tensor (product (fun _ => Port Empty Empty)
          (fun _ => tensor (leafBasis r) (tensor emptyState emptyState)) queries)
        (childState ψ φ)) (x ∘ Sum.inr)
  · exact mul_assoc _ _ _
  · exact congrArg (bitBasis r (x (.inl ())) * ·) h

private theorem node_loadedBranch (ψ : Ket L) (φ : Ket R) (r : Bool) :
    relabel (joinNode L R) (tensor (loadedBranch emptyState emptyState r) (childState ψ φ)) =
      loadedBranch ψ φ r := by
  funext x
  let b : Ket Unit := fun y => bitFourier r (y ())
  have h := congrFun (rows_state b ψ φ queries) (x ∘ Sum.inr)
  trans bitBasis r (x (.inl ())) *
    relabel (joinRows L R queries)
      (tensor (product (fun _ => Port Empty Empty)
          (fun _ => tensor b (tensor emptyState emptyState)) queries)
        (childState ψ φ)) (x ∘ Sum.inr)
  · exact mul_assoc _ _ _
  · exact congrArg (bitBasis r (x (.inl ())) * ·) h

theorem node_loaded (ψ : Ket L) (φ : Ket R) :
    relabel (joinNode L R) (tensor (loaded emptyState emptyState) (childState ψ φ)) =
      loaded ψ φ := by
  funext x
  have h₀ := congrFun (node_loadedBranch ψ φ false) x
  have h₁ := congrFun (node_loadedBranch ψ φ true) x
  simp only [loaded, relabel, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h₀ h₁ ⊢
  rw [← h₀, ← h₁]
  ring

variable [DecidableEq L] [DecidableEq R]

noncomputable def setupNode (p : Program L) (q : Program R) : Program (Wire L R) :=
  (parallel (TemporaryAnd.prepare (L := Empty) (R := Empty))
    (runTogether (fun _ : Query => L ⊕ R) (fun _ => parallel p q) queries)).map
      (Layer.rename (joinNode L R).toEmbedding)

theorem setupNode_exact (p : Program L) (q : Program R) (ψ : Ket L) (φ : Ket R) :
    run (setupNode p q) (bareBranch ψ φ false) = loaded (run p ψ) (run q φ) := by
  rw [setupNode, ← node_bare, rename_run, parallel_run, TemporaryAnd.prepare_exact, childState,
    runTogether_exact]
  simp only [parallel_run]
  exact node_loaded _ _

theorem setupNode_depth (p : Program L) (q : Program R) (hp : depth p ≤ 3) (hq : depth q ≤ 3) :
    depth (setupNode p q) ≤ 3 := by
  unfold setupNode
  change (List.map _ _).length ≤ _
  rw [List.length_map]
  change depth (parallel _ _) ≤ _
  rw [parallel_depth, max_le_iff]
  constructor
  · exact TemporaryAnd.prepare_depth
  · exact runTogether_depth _ _ _ _ (fun _ _ => by rw [parallel_depth]; exact max_le hp hq)

namespace TreeSetup

variable {A : Type}

noncomputable def raw (x : A → Bool) : (t : AndTree A) → Ket (Tree.Wires t)
  | .leaf a => leafBasis (x a)
  | .node l r => bareBranch (raw x l) (raw x r) false

noncomputable def setup : (t : AndTree A) → Program (Tree.Wires t)
  | .leaf _ => [idle, idle] ++ serial [.H ()]
  | .node l r => setupNode (setup l) (setup r)

theorem setup_exact (x : A → Bool) (t : AndTree A) :
    run (setup t) (raw x t) = Tree.furnished x t := by
  induction t with
  | leaf a =>
    change run ([idle, idle] ++ serial [.H ()]) (leafBasis (x a)) =
      fun w => bitFourier (x a) (w ())
    rw [run_append]
    have e : run [idle, idle] (leafBasis (x a)) = leafBasis (x a) := rfl
    rw [e, run_serial, sweep_cons, sweep_nil]
    funext w
    change Slots.H (fun z => bitBasis (x a) (Function.update w () z ())) (w ()) = _
    simp only [Function.update_self, bitFourier]
  | node l r hl hr =>
    change run (setupNode (setup l) (setup r)) (bareBranch (raw x l) (raw x r) false) =
      loaded (Tree.furnished x l) (Tree.furnished x r)
    rw [setupNode_exact, hl, hr]

theorem setup_depth (t : AndTree A) : depth (setup t) ≤ 3 := by
  induction t with
  | leaf _ =>
    change 3 ≤ 3
    decide
  | node l r hl hr =>
    change depth (setupNode (setup l) (setup r)) ≤ 3
    exact setupNode_depth _ _ hl hr

/-- The source of each leaf occurrence. All node controls begin at zero. -/
def origin : (t : AndTree A) → Tree.Wires t → Option A
  | .leaf a, _ => some a
  | .node l r, w =>
    match w with
    | .inl _ => none
    | .inr q =>
      match (index (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries q).2 with
      | .inl _ => none
      | .inr (.inl a) => origin l a
      | .inr (.inr b) => origin r b

def assignment (x : A → Bool) (t : AndTree A) (w : Tree.Wires t) : Bool :=
  ((origin t w).map x).getD false

private theorem leaf_basis (b : Bool) : leafBasis b = NativeBank.basis (fun _ => b) := by
  funext y
  have key : y () = b ↔ y = fun _ => b :=
    ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
  classical
  by_cases h : y = fun _ => b <;> simp [leafBasis, bitBasis, NativeBank.basis, key, h]

theorem raw_basis (x : A → Bool) (t : AndTree A) :
    raw x t = NativeBank.basis (assignment x t) := by
  induction t with
  | leaf a => exact leaf_basis (x a)
  | node l r ihl ihr =>
    change bareBranch (raw x l) (raw x r) false = _
    rw [ihl, ihr]
    let v := Sum.elim (fun _ : Unit => false) (Sum.elim (assignment x l) (assignment x r))
    have localBasis : barePort (NativeBank.basis (assignment x l)) (NativeBank.basis (assignment x r)) false =
        NativeBank.basis v := by
      change tensor (leafBasis false)
        (tensor (NativeBank.basis (assignment x l)) (NativeBank.basis (assignment x r))) = _
      rw [leaf_basis, ← NativeBank.tensor_basis, ← NativeBank.tensor_basis]
    change tensor (leafBasis false) (product (fun _ : Query => Port _ _)
      (fun _ => barePort (NativeBank.basis (assignment x l)) (NativeBank.basis (assignment x r)) false)
        queries) = _
    rw [leaf_basis]
    simp only [localBasis]
    rw [show product (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r))
          (fun _ => NativeBank.basis v) queries = _ from
          product_basis (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r))
            (fun w => v w.2) queries,
      ← NativeBank.tensor_basis]
    congr 1
    funext w
    rcases w with _|w
    · rfl
    · change v (index _ queries w).2 = _
      cases h : (index (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries w).2 with
      | inl _ => simp [assignment, origin, h, v]
      | inr u =>
        cases u <;> simp [assignment, origin, h, v]

end TreeSetup

end DepthReduction.Efficient.Factory.Schedule
