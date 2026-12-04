module

public import DepthReduction.Efficient.FactorySetup

/-! # Computing an AND directly from computational-basis leaves -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.LeafFusion

open Circuit NativeBank TemporaryAnd FamilyPreparation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type}

def addLeft : Gate (Port Unit Unit) := .cnot (.inr (.inl ())) (.inl ()) (by simp)
def addRight : Gate (Port Unit Unit) := .cnot (.inr (.inr ())) (.inl ()) (by simp)

def readLeaves (q : Query) : Program (Port Unit Unit) :=
  [if q.left then (serial [addLeft]).headD idle else idle,
   if q.right then (serial [addRight]).headD idle else idle]

def singleT (on : Bool) : Layer Unit :=
  if on then ⟨[.T ()], by simp⟩ else idle

def singleH : Layer Unit := ⟨[.H ()], by simp⟩

def finishLeaves (on : Bool) : Program (Port Unit Unit) :=
  [parallelLayer (singleT on) (parallelLayer singleH singleH)]

/-- Read the two leaves into each repetition copy while they are still computational bits.
The leaf Hadamards share the T layer on the repetition copies. -/
def readAndPhase (q : Query) : Program (Port Unit Unit) :=
  readLeaves q ++ finishLeaves q.forwardPhase

theorem read_and_phase_depth (q : Query) : depth (readAndPhase q) = 3 := rfl

private theorem add_left (r a b : Bool) :
    addLeft.act (barePort (leafBasis a) (leafBasis b) r) =
      barePort (leafBasis a) (leafBasis b) (xor r a) := by
  funext x
  have eq (u v a : Bool) : bitBasis r (xor u v) * bitBasis a v =
      bitBasis (xor r a) u * bitBasis a v := by
    cases r <;> cases u <;> cases v <;> cases a <;> simp [bitBasis]
  simp only [addLeft, Gate.act, barePort, leafBasis, tensor, Function.comp_apply,
    flipTargets, Finset.mem_singleton, reduceCtorEq, ite_false, ite_true]
  rw [← mul_assoc, eq, mul_assoc]

private theorem add_right (r a b : Bool) :
    addRight.act (barePort (leafBasis a) (leafBasis b) r) =
      barePort (leafBasis a) (leafBasis b) (xor r b) := by
  funext x
  have eq (u v b : Bool) : bitBasis r (xor u v) * bitBasis b v =
      bitBasis (xor r b) u * bitBasis b v := by
    cases r <;> cases u <;> cases v <;> cases b <;> simp [bitBasis]
  simp only [addRight, Gate.act, barePort, leafBasis, tensor, Function.comp_apply,
    flipTargets, Finset.mem_singleton, reduceCtorEq, ite_false, ite_true]
  rw [mul_left_comm _ (bitBasis a _), eq, mul_left_comm (bitBasis a _)]

private theorem read_leaves_exact (q : Query) (r a b : Bool) :
    run (readLeaves q) (barePort (leafBasis a) (leafBasis b) r) =
      barePort (leafBasis a) (leafBasis b) (xor r (mask q a b)) := by
  rcases q with ⟨l, h, f, s⟩
  cases l <;> cases h <;>
    simp [readLeaves, serial, run_cons, run_nil, sweep_cons, idle, mask, add_left, add_right]

private theorem run_single_t (on bit : Bool) :
    run [singleT on] (leafBasis bit) = eighthRoot ^ tPower on bit • leafBasis bit := by
  funext x
  cases on <;> cases bit <;> cases h : x () <;>
    simp [singleT, leafBasis, run_singleton, idle, sweep_cons, Gate.act, h, bitBasis, tPower]

private theorem run_single_h (bit : Bool) :
    run [singleH] (leafBasis bit) = fun x => bitFourier bit (x ()) := by
  funext x
  simp [singleH, run_singleton, sweep_cons, Gate.act, leafBasis, bitFourier]

theorem read_and_phase_exact (q : Query) (r a b : Bool) :
    run (readAndPhase q) (barePort (leafBasis a) (leafBasis b) r) =
      eighthRoot ^ tPower q.forwardPhase (xor r (mask q a b)) •
        localRead (fun x => bitFourier a (x ())) (fun x => bitFourier b (x ())) q r a b := by
  rw [readAndPhase, run_append, read_leaves_exact]
  change run (parallel [singleT q.forwardPhase] (parallel [singleH] [singleH]))
    (tensor (leafBasis (xor r (mask q a b))) (tensor (leafBasis a) (leafBasis b))) = _
  rw [parallel_run, parallel_run, run_single_t, run_single_h, run_single_h]
  funext x
  simp only [tensor, localRead, Function.comp_apply, leafBasis, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc]

theorem take_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (n : ℕ) (p : Program A) (q : Program B) :
    (parallel p q).take n = parallel (p.take n) (q.take n) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    cases p <;> cases q <;> simp [parallel, ih, List.map_take]

theorem take_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (n : ℕ) (p : (i : I) → Program (W i)) (is : List I) :
    (runTogether W p is).take n = runTogether W (fun i => (p i).take n) is := by
  induction is with
  | nil => simp [runTogether]
  | cons i is ih =>
    change (parallel (p i) (runTogether W p is)).take n =
      parallel ((p i).take n) (runTogether W (fun i => (p i).take n) is)
    rw [take_parallel, ih]

variable {L R : Type} [DecidableEq L] [DecidableEq R]

/-- Reuse a node's wire layout, scheduling its own controls independently of its descendants. -/
def atNode (controls : Program (Wire Empty Empty)) (p : Program L) (q : Program R) :
    Program (Wire L R) :=
  (parallel controls (runTogether (fun _ : Query => L ⊕ R)
    (fun _ => parallel p q) queries)).map (Layer.rename (joinNode L R).toEmbedding)

theorem setup_take_two (p : Program L) (q : Program R) :
    (setupNode p q).take 2 =
      atNode ((TemporaryAnd.prepare (L := Empty) (R := Empty)).take 2) (p.take 2) (q.take 2) := by
  simp only [setupNode, ← List.map_take, take_parallel, take_together, atNode]

private theorem at_node_exact (c : Program (Wire Empty Empty)) (p : Program L) (q : Program R)
    (ψ : Ket (Wire Empty Empty)) (χ : Ket L) (η : Ket R) :
    run (atNode c p q) (relabel (joinNode L R) (tensor ψ (childState χ η))) =
      relabel (joinNode L R) (tensor (run c ψ) (childState (run p χ) (run q η))) := by
  rw [atNode, rename_run, parallel_run, childState, runTogether_exact]
  simp only [parallel_run, childState]

private theorem start_controls :
    run ((TemporaryAnd.prepare (L := Empty) (R := Empty)).take 2)
      (bareBranch emptyState emptyState false) =
      Slots.scale • (bareBranch emptyState emptyState false + bareBranch emptyState emptyState true) := by
  change run (serial [Gate.H (.inl ()), repeatGate]) (bareBranch emptyState emptyState false) = _
  rw [run_serial, sweep_cons, sweep_cons, sweep_nil, hadAnchor]
  change repeatGate.linear (Slots.scale • (spreadBranch emptyState emptyState false +
    spreadBranch emptyState emptyState true)) = _
  rw [map_smul, map_add]
  exact congrArg (Slots.scale • ·)
    (congrArg₂ (· + ·) (spreadAnchor _ _ false) (spreadAnchor _ _ true))

private theorem start_node (p : Program L) (q : Program R) (ψ : Ket L) (φ : Ket R) :
    run (atNode ((TemporaryAnd.prepare (L := Empty) (R := Empty)).take 2) p q)
      (bareBranch ψ φ false) =
      Slots.scale • (bareBranch (run p ψ) (run q φ) false + bareBranch (run p ψ) (run q φ) true) := by
  rw [← node_bare, at_node_exact, start_controls]
  simp only [← node_bare (run p ψ) (run q φ)]
  funext x
  simp only [relabel, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/- The basis leaves are already copied by the time this program starts. -/
def finishLeafPair : Program (Wire Unit Unit) :=
  parallel ([] : Program Unit) (runTogether (fun _ : Query => Port Unit Unit) readAndPhase queries)

theorem finish_leaf_pair_depth : depth finishLeafPair ≤ 3 := by
  rw [finishLeafPair, parallel_depth, show depth ([] : Program Unit) = 0 from rfl, Nat.zero_max]
  exact runTogether_depth _ _ _ _ (fun q _ => (read_and_phase_depth q).le)

private theorem forward_leaf_branch (r a b : Bool) :
    run finishLeafPair (bareBranch (leafBasis a) (leafBasis b) r) =
      andAmplitude r a b • readBranch (fun x => bitFourier a (x ()))
        (fun x => bitFourier b (x ())) r a b := by
  rw [finishLeafPair, bareBranch, parallel_run, run_nil, runTogether_exact]
  simp only [read_and_phase_exact, product_power, tensor_smul', readBranch, andAmplitude]
  change eighthRoot ^ forwardPower r a b • _ = eighthRoot ^ (andPower r a b % 8) • _
  rw [forwardPower_and, ← pow_eq_pow_mod _ root_eight]

private theorem finish_leaf_pair_exact (x : A → Bool) (a b : A) :
    run finishLeafPair (run ((TreeSetup.setup (.node (.leaf a) (.leaf b))).take 2)
      (TreeSetup.raw x (.node (.leaf a) (.leaf b)))) =
      Tree.evaluated x (.node (.leaf a) (.leaf b)) := by
  change run finishLeafPair (run ((setupNode ([idle,idle] ++ serial [Gate.H ()])
    ([idle,idle] ++ serial [Gate.H ()])).take 2) (bareBranch (leafBasis (x a)) (leafBasis (x b)) false)) = _
  rw [setup_take_two, start_node]
  change run finishLeafPair (Slots.scale • (bareBranch (leafBasis (x a)) (leafBasis (x b)) false +
    bareBranch (leafBasis (x a)) (leafBasis (x b)) true)) = _
  rw [← linearRun_apply, map_smul, map_add, linearRun_apply, linearRun_apply,
    forward_leaf_branch, forward_leaf_branch]
  rfl

def finishNode {A : Type} (l r : AndTree A) (p : Program (Tree.Wires l)) (q : Program (Tree.Wires r)) :
    Program (Tree.Wires (.node l r)) :=
  atNode spreadHadamards p q ++ forward (Tree.maskOn l) (Tree.maskOn r)

/-- Finish the computation after the first two factory layers. Non-leaf pairs
prepare their controls while the recursively optimized descendants compute. -/
def complete : (t : AndTree A) → Program (Tree.Wires t)
  | .leaf _ => [singleH]
  | .node (.leaf _) (.leaf _) => finishLeafPair
  | .node (.leaf a) (.node r s) => finishNode (.leaf a) (.node r s) [singleH] (complete (.node r s))
  | .node (.node l r) (.leaf a) => finishNode (.node l r) (.leaf a) (complete (.node l r)) [singleH]
  | .node (.node a b) (.node c d) =>
    finishNode (.node a b) (.node c d) (complete (.node a b)) (complete (.node c d))

private theorem finish_node_exact (x : A → Bool) (l r : AndTree A)
    (p : Program (Tree.Wires l)) (q : Program (Tree.Wires r))
    (hl : run p (run ((TreeSetup.setup l).take 2) (TreeSetup.raw x l)) = Tree.evaluated x l)
    (hr : run q (run ((TreeSetup.setup r).take 2) (TreeSetup.raw x r)) = Tree.evaluated x r) :
    run (finishNode l r p q) (run ((TreeSetup.setup (.node l r)).take 2)
      (TreeSetup.raw x (.node l r))) = Tree.evaluated x (.node l r) := by
  change run (finishNode l r p q) (run ((setupNode (TreeSetup.setup l) (TreeSetup.setup r)).take 2)
    (bareBranch (TreeSetup.raw x l) (TreeSetup.raw x r) false)) = _
  rw [setup_take_two]
  rw [← node_bare, at_node_exact, finishNode, run_append, at_node_exact, hl, hr]
  have controls : run spreadHadamards
      (run ((TemporaryAnd.prepare (L := Empty) (R := Empty)).take 2)
        (bareBranch emptyState emptyState false)) = loaded emptyState emptyState := by
    rw [← run_append]
    exact TemporaryAnd.prepare_exact _ _
  rw [controls, node_loaded]
  exact forward_exact _ _ _ _ _ _ (Tree.evaluated_carries x l) (Tree.evaluated_carries x r)

theorem complete_exact (x : A → Bool) (t : AndTree A) :
    run (complete t) (run ((TreeSetup.setup t).take 2) (TreeSetup.raw x t)) = Tree.evaluated x t := by
  induction t with
  | leaf a => exact run_single_h (x a)
  | node l r hl hr =>
    cases l <;> cases r
    · exact finish_leaf_pair_exact x _ _
    all_goals exact finish_node_exact x _ _ _ _ hl hr

private theorem finish_node_depth (l r : AndTree A) (p : Program (Tree.Wires l)) (q : Program (Tree.Wires r))
    (nonleaf : 0 < max l.height r.height)
    (hl : depth p ≤ max 1 (3*l.height)) (hr : depth q ≤ max 1 (3*r.height)) :
    depth (finishNode l r p q) ≤ 3*(AndTree.node l r).height := by
  let n := 3 * max l.height r.height
  have h₁ : depth p ≤ n := hl.trans (max_le (by omega)
    (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  have h₂ : depth q ≤ n := hr.trans (max_le (by omega)
    (Nat.mul_le_mul_left _ (Nat.le_max_right ..)))
  have hcontrol : depth (spreadHadamards (L := Empty) (R := Empty)) ≤ 1 := by
    rw [spreadHadamards, parallel_depth]
    apply max_le (by decide)
    exact runTogether_depth _ _ _ _ (fun _ _ => Nat.le_refl _)
  have hnode : depth (atNode spreadHadamards p q) ≤ n := by
    unfold atNode
    simp only [depth, List.length_map]
    change depth (parallel _ _) ≤ _
    rw [parallel_depth]
    apply max_le (hcontrol.trans (by omega))
    apply runTogether_depth
    intro _ _
    rw [parallel_depth]
    exact max_le h₁ h₂
  have hforward := forward_depth (Tree.maskOn l) (Tree.maskOn r)
  change (atNode spreadHadamards p q ++ forward (Tree.maskOn l) (Tree.maskOn r)).length ≤ _
  rw [List.length_append]
  simpa only [depth, n, AndTree.height, Nat.mul_succ] using Nat.add_le_add hnode hforward

theorem complete_depth (t : AndTree A) : depth (complete t) ≤ max 1 (3*t.height) := by
  induction t with
  | leaf _ => exact (show 1 ≤ max 1 0 by decide)
  | node l r hl hr =>
    cases l <;> cases r
    · exact finish_leaf_pair_depth.trans (show 3 ≤ max 1 3 by decide)
    all_goals
      apply (finish_node_depth _ _ _ _ ?_ hl hr).trans (Nat.le_max_right ..)
      simp [AndTree.height]

end
end DepthReduction.Efficient.Factory.Schedule.LeafFusion
