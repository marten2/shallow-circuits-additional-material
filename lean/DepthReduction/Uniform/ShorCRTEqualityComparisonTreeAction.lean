module

public import DepthReduction.Uniform.ShorCRTEqualityComparisonEmit

/-! # Exact actions on the numbered equality-tree registers -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityComparisonEmit

open Circuit NativeBank ShorCountingReadout ShorCRTEqualityFlags TerminalSource
open ShorCRTEqualityLeavesEmit (localWidth prefixWidth treeWidth leafClock)
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorResidueSource (residueScatter_basis residuePlaced_basis)
open Manuscript.Pair (placeProg placeProg_eq placeEquiv_inl placeEquiv_inr index_surj)

set_option backward.isDefEq.respectTransparency false

def comparisonChart (n : ℕ) : Wires n ≃ Fin (localWidth n) :=
  (ShorCRTEqualityCopyEmit.scatterChart n).trans (finCongr (width_eq n))

theorem comparisonChart_address (n : ℕ) (i : Address n) :
    (comparisonChart n (.inl (.inl i))).val = i.val := rfl

theorem comparisonChart_flag (n : ℕ) (i : Candidate n) :
    (comparisonChart n (.inl (.inr i))).val = n+i.val := rfl

theorem comparisonChart_literal (n : ℕ) (i : RowInput n) :
    (comparisonChart n (.inr (.inl i))).val = n+2^n+(finProdFinEquiv i).val := by
  change (ShorCRTEqualityCopyEmit.scatterChart n (.inr (.inl i))).val = _
  rw [ShorCRTEqualityCopyEmit.chart_numeric]
  rfl

theorem comparisonChart_tree (n : ℕ) (r : Candidate n) (i : RowWork n) :
    (comparisonChart n (.inr (.inr (r,i)))).val = prefixWidth n+(i.val+nodes (height n)*r.val) := by
  change (ShorCRTEqualityCopyEmit.scatterChart n (.inr (.inr (r,i)))).val = _
  rw [ShorCRTEqualityCopyEmit.chart_numeric]
  change n+2^n+(2^n*(n+1)+(i.val+nodes (height n)*r.val)) = _
  simp only [prefixWidth, Nat.add_assoc]

def workState {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) : Wires n → Bool :=
  Sum.elim (Sum.elim x f) (Sum.elim u (fun i => v i.1 ((workChart n).symm i.2)))

abbrev numberedState {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) : Fin (localWidth n) → Bool :=
  workState x f u v ∘ (comparisonChart n).symm

theorem numberedState_relabeled {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    relabel (comparisonChart n) (basis (workState x f u v)) = basis (numberedState x f u v) :=
  relabel_basis _ _

private theorem prefix_tree_pos (n : ℕ) (r : Candidate n) (j : (tree n).Wires) :
    finSumFinEquiv (.inr (finProdFinEquiv (r,workChart n j))) =
      comparisonChart n (.inr (.inr (r,workChart n j))) := by
  apply Fin.ext
  rw [comparisonChart_tree]
  rfl

private theorem prefix_literal_pos (n : ℕ) (r : Candidate n) (j : Fin (n+1)) :
    finSumFinEquiv (.inl (ShorCRTEqualityLeavesEmit.literal n r j)) =
      comparisonChart n (.inr (.inl (r,j))) := by
  apply Fin.ext
  rw [comparisonChart_literal]
  change n+2^n+r.val*(n+1)+j.val = n+2^n+(j.val+(n+1)*r.val)
  rw [Nat.mul_comm r.val (n+1)]
  omega

private theorem scatterXor_basis {a b : ℕ}
    (o : Fin b → Option (Fin a)) (z : Fin a ⊕ Fin b → Bool) :
    run [TerminalSource.generatedLayer o] (basis z) = basis (Scatter.copyWord o z) := by
  rw [TerminalSource.generatedLayer_action, residueScatter_basis]

/-- Load the leaves of each comparison tree from its numbered literal bank.
The action is XOR, including the inverse on already loaded wires. -/
theorem leafClock_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (leafClock n) (basis (numberedState x f u v)) =
      basis (numberedState x f u (fun r j => xor (v r j) ((tree n).loaded (fun k => u (r,k)) j))) := by
  classical
  let e : Fin (prefixWidth n) ⊕ Fin (treeWidth n) ≃ Fin (localWidth n) := finSumFinEquiv
  let before := numberedState x f u v
  let after := numberedState x f u (fun r j => xor (v r j) ((tree n).loaded (fun k => u (r,k)) j))
  have lift (z : Fin (localWidth n) → Bool) : relabel e (basis (z ∘ e)) = basis z := by
    rw [relabel_basis]
    congr 1
    funext j
    simp [Function.comp_def]
  have move : Scatter.copyWord (ShorCRTEqualityLeavesEmit.origin n) (before ∘ e) = after ∘ e := by
    funext i
    rcases i with i|i
    · obtain ⟨j,hj⟩ := (comparisonChart n).surjective (e (.inl i))
      change before (e (.inl i)) = after (e (.inl i))
      rw [← hj]
      simp only [before,after,numberedState, Function.comp_apply, Equiv.symm_apply_apply]
      rcases j with j|(j|j)
      · rfl
      · rfl
      · have val := congrArg Fin.val hj
        have iBound := i.isLt
        rcases j with ⟨r,j⟩
        obtain ⟨a,rfl⟩ := (workChart n).surjective j
        rw [comparisonChart_tree] at val
        change prefixWidth n+_ = i.val at val
        omega
    · obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨j,rfl⟩ := (workChart n).surjective k
      simp only [Scatter.copyWord,Sum.elim_inr,Function.comp_apply, before, after]
      rw [ShorCRTEqualityLeavesEmit.origin_numbered n r j]
      change xor (numberedState x f u v (e (.inr (finProdFinEquiv (r,workChart n j)))))
        ((((tree n).origin j).map (ShorCRTEqualityLeavesEmit.literal n r)).map
          (fun k => numberedState x f u v (e (.inl k))) |>.getD false) =
        numberedState x f u _ (e (.inr (finProdFinEquiv (r,workChart n j))))
      rw [show e (.inr (finProdFinEquiv (r,workChart n j))) = _ from prefix_tree_pos n r j]
      simp only [Function.comp_apply, Equiv.symm_apply_apply,workState,Sum.elim_inr]
      rw [AndTree.loaded]
      cases h : (tree n).origin j with
      | none => simp
      | some a =>
        simp only [Option.map_some,Option.getD_some]
        rw [show e (.inl (ShorCRTEqualityLeavesEmit.literal n r a)) = _ from prefix_literal_pos n r a]
        rw [Equiv.symm_apply_apply]
        rfl
  change run (leafClock n) (basis before) = basis after
  rw [← lift before,← lift after]
  change run ([TerminalSource.generatedLayer (ShorCRTEqualityLeavesEmit.origin n)].map
    (Layer.rename e.toEmbedding)) (relabel e (basis (before ∘ e))) = _
  rw [rename_run,scatterXor_basis,move]

private theorem treePort_eq (n : ℕ) (r : Candidate n) (j : (tree n).Wires) :
    ShorCRTEqualityTreeCode.ports n (height n) ⟨r,j⟩ =
      comparisonChart n (.inr (.inr (r,workChart n j))) := by
  apply Fin.ext
  rw [ShorCRTEqualityTreeCode.ports_value,comparisonChart_tree]
  rfl

private theorem treeRestriction {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) (r : Candidate n) :
    (fun j => numberedState x f u v (ShorCRTEqualityTreeCode.ports n (height n) ⟨r,j⟩)) = v r := by
  funext j
  rw [treePort_eq]
  change workState x f u v ((comparisonChart n).symm (comparisonChart n _)) = _
  rw [Equiv.symm_apply_apply]
  simp [workState]

private theorem treeOutside {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v w : Candidate n → (tree n).Wires → Bool)
    (b : FamilyPreparation.Unused (fun _ : Candidate n => (tree n).Wires)
      (ShorCRTEqualityTreeCode.ports n (height n)) (List.finRange (2^n)) (List.nodup_finRange _)) :
    numberedState x f u v b.val = numberedState x f u w b.val := by
  obtain ⟨a,ha⟩ := (comparisonChart n).surjective b.val
  rw [← ha]
  simp only [numberedState, Function.comp_apply, Equiv.symm_apply_apply]
  rcases a with a|(a|⟨r,i⟩)
  · rfl
  · rfl
  · obtain ⟨j,rfl⟩ := (workChart n).surjective i
    exfalso
    apply b.property
    obtain ⟨p,hp⟩ := index_surj (fun _ : Candidate n => (ShorIntervalTreeClock.shapedTree n (height n)).Wires)
      (List.finRange _) r (List.mem_finRange _) j
    refine ⟨p,?_⟩
    change ShorCRTEqualityTreeCode.ports n (height n) (FamilyPreparation.index _ _ p) = b.val
    rw [hp,treePort_eq,ha]

/-- Every numbered upward pass computes the conjunction in its own tree row. -/
theorem up_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool) :
    run (ShorCRTEqualityTreeCode.program true n (height n))
      (basis (numberedState x f u (fun r => (tree n).loaded (fun k => u (r,k))))) =
      basis (numberedState x f u (fun r => (tree n).raised (fun k => u (r,k)))) := by
  unfold ShorCRTEqualityTreeCode.program
  apply Exact.PlacedReversibleRows.run_basis
  · intro r
    rw [treeRestriction,treeRestriction]
    exact AndTree.up_basis _ _
  · exact treeOutside _ _ _ _ _

/-- The downward pass reverses each raised row, leaving the copied leaves. -/
theorem down_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool) :
    run (ShorCRTEqualityTreeCode.program false n (height n))
      (basis (numberedState x f u (fun r => (tree n).raised (fun k => u (r,k))))) =
      basis (numberedState x f u (fun r => (tree n).loaded (fun k => u (r,k)))) := by
  unfold ShorCRTEqualityTreeCode.program
  apply Exact.PlacedReversibleRows.run_basis
  · intro r
    rw [treeRestriction,treeRestriction]
    exact AndTree.down_basis _ _
  · exact treeOutside _ _ _ _ _

private theorem rootPort_eq (n : ℕ) (r : Candidate n) :
    ShorCRTEqualityRootEmit.rootPort n r =
      comparisonChart n (.inr (.inr (r,workChart n (tree n).root))) := by
  apply Fin.ext
  rw [ShorCRTEqualityRootEmit.rootPort_val]
  exact rootAddress_chart n r

private theorem flagPort_eq (n : ℕ) (r : Candidate n) :
    ShorCRTEqualityRootEmit.flagPort n r = comparisonChart n (.inl (.inr r)) := by
  apply Fin.ext
  rw [ShorCRTEqualityRootEmit.flagPort_val]
  exact flagAddress_chart n r

private def flipFlags {n : ℕ} (rs : List (Candidate n)) (f : Candidate n → Bool)
    (v : Candidate n → (tree n).Wires → Bool) : Candidate n → Bool :=
  fun r => xor (f r) (if r ∈ rs then v r (tree n).root else false)

private theorem copyRoot_basis {n : ℕ} (r : Candidate n) (x : Address n → Bool)
    (f : Candidate n → Bool) (u : RowInput n → Bool)
    (v : Candidate n → (tree n).Wires → Bool) :
    (ShorCRTEqualityRootEmit.copyGate n r).act (basis (numberedState x f u v)) =
      basis (numberedState x (flipFlags [r] f v) u v) := by
  classical
  let c := ShorCRTEqualityRootEmit.rootPort n r
  let q := ShorCRTEqualityRootEmit.flagPort n r
  have inv : Function.Involutive (flipTargets c {q}) := by
    apply flipTargets_twice
    rw [Finset.mem_singleton,show c = _ from rootPort_eq n r,show q = _ from flagPort_eq n r]
    intro h
    cases (comparisonChart n).injective h
  let z := numberedState x f u v
  have bits : flipTargets c {q} z = numberedState x (flipFlags [r] f v) u v := by
    funext j
    obtain ⟨j,rfl⟩ := (comparisonChart n).surjective j
    rw [show c = _ from rootPort_eq n r,show q = _ from flagPort_eq n r]
    simp only [flipTargets,Finset.mem_singleton,(comparisonChart n).injective.eq_iff,
      z,numberedState, Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with (i|i)|(i|i)
    · simp [workState]
    · by_cases eq : i = r <;> simp [workState,flipFlags,eq]
    · simp [workState]
    · simp [workState]
  funext y
  have eq : flipTargets c {q} y = z ↔ y = flipTargets c {q} z :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  rw [← bits]
  rw [ShorCRTEqualityRootEmit.copyGate_act]
  change basis z (flipTargets c {q} y) = basis (flipTargets c {q} z) y
  by_cases h : y = flipTargets c {q} z <;> simp only [basis,eq,h,inv z,ite_true,ite_false]

private theorem rootSweep_basis {n : ℕ} (rs : List (Candidate n)) (nd : rs.Nodup)
    (x : Address n → Bool) (f : Candidate n → Bool) (u : RowInput n → Bool)
    (v : Candidate n → (tree n).Wires → Bool) :
    sweep (rs.map (ShorCRTEqualityRootEmit.copyGate n)) (basis (numberedState x f u v)) =
      basis (numberedState x (flipFlags rs f v) u v) := by
  induction rs generalizing f with
  | nil =>
    rw [List.map_nil,sweep_nil]
    have eq : flipFlags [] f v = f := by funext i; simp [flipFlags]
    rw [eq]
  | cons r rs ih =>
    rw [List.map_cons,sweep_cons,copyRoot_basis,ih nd.of_cons]
    have eq : flipFlags rs (flipFlags [r] f v) v = flipFlags (r::rs) f v := by
      funext i
      by_cases h : i = r
      · subst i; simp [flipFlags,(List.nodup_cons.mp nd).1]
      · simp [flipFlags,h]
    rw [eq]

/-- Copy the root bit of each comparison tree to its own dirty target. -/
theorem rootClock_basis {n : ℕ} (x : Address n → Bool)
    (f : Candidate n → Bool) (u : RowInput n → Bool)
    (v : Candidate n → (tree n).Wires → Bool) :
    run [ShorCRTEqualityRootEmit.rootLayer n] (basis (numberedState x f u v)) =
      basis (numberedState x (fun r => xor (f r) (v r (tree n).root)) u v) := by
  rw [run_singleton]
  rw [ShorCRTEqualityRootEmit.rootLayer_gates]
  rw [rootSweep_basis _ (List.nodup_finRange _)]
  have all : flipFlags (List.finRange _) f v = fun r => xor (f r) (v r (tree n).root) := by
    funext r
    simp [flipFlags, List.mem_finRange]
  rw [all]

end DepthReduction.Uniform.ShorCRTEqualityComparisonEmit
