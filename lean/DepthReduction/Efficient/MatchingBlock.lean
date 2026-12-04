module

public import DepthReduction.Efficient.DefaultMatching
public import DepthReduction.PhysicalPairing

/-! # Use the matching compiler for the physical pairing block -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout

open Bank Circuit OccurrenceGraph
open PreparationGraph
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem renamed_run_congr {U V : Type} [DecidableEq U] [DecidableEq V]
    (e : U ≃ V) {p q : Program U} (h : ∀ φ, run p φ = run q φ) (ψ : Ket V) :
    run (p.map (Layer.rename e.toEmbedding)) ψ = run (q.map (Layer.rename e.toEmbedding)) ψ := by
  have ready : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext w
    simp [Function.comp_def]
  rw [← ready, rename_run, rename_run, h]

theorem padded_run_congr {U V : Type} [DecidableEq U] [DecidableEq V] [Fintype V]
    {p q : Program U} (h : ∀ φ, run p φ = run q φ) (ψ : Ket (U ⊕ V)) :
    run (parallel p ([] : Program V)) ψ = run (parallel q ([] : Program V)) ψ := by
  funext x
  have word : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext w
    cases w <;> rfl
  have lhs := congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  have rhs := congrFun (Spectator.parallel_slice q ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  simp only [Spectator.slice] at lhs rhs
  rw [word] at lhs rhs
  exact lhs.trans ((congrFun (h _) _).trans rhs.symm)

private theorem appendWork_run_congr {L U V : Type} [DecidableEq L] [DecidableEq U]
    [DecidableEq V] [Fintype V] {p q : Program (L ⊕ U)}
    (h : ∀ φ, run p φ = run q φ) (ψ : Ket (L ⊕ (U ⊕ V))) :
    run (appendWork (B := V) p) ψ = run (appendWork (B := V) q) ψ :=
  renamed_run_congr _ (padded_run_congr h) ψ

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev matchingSwitches (b : PairIndex ps) :=
  blockSwitches (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev matchingEdges (b : PairIndex ps) :=
  defaultEdges (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev matchingReadouts (b : PairIndex ps) :=
  Preparation.readouts (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

def shortGraph (b : PairIndex ps) :
    Program (RawBlock ps cut b ⊕ Fin (matchingEdges ps cut b).length) :=
  GraphPhase.matchingCompile
    (Preparation.first (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.second (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.default_second_injective (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (number_unique (2*b.val) (bankAt ps (2*b.val)))
      (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))))
    (Preparation.default_first_ne_second (innerCut ps cut b) (leftSites ps b) (rightSites ps b))

private theorem short_graph_run (b : PairIndex ps)
    (ψ : Ket (RawBlock ps cut b ⊕ Fin (matchingEdges ps cut b).length)) :
    run (shortGraph ps cut b) ψ = run (GraphPhase.compile
      (Preparation.first (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
      (Preparation.second (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))) ψ :=
  GraphPhase.matching_compile_exact _ _ _ _ ψ

def shortBlock (b : PairIndex ps) : Program (RawBlock ps cut b ⊕ BlockWork ps cut b) :=
  onSharedData (shortGraph ps cut b) (CoherentWrite.compile
    (Preparation.liftedRows (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b)))

def shortUnblock (b : PairIndex ps) : Program (RawBlock ps cut b ⊕ BlockWork ps cut b) :=
  onSharedDataReverse (shortGraph ps cut b) (CoherentWrite.compile
    (Preparation.liftedRows (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b)))

private theorem short_block_run (b : PairIndex ps) (ψ : Ket (RawBlock ps cut b ⊕ BlockWork ps cut b)) :
    run (shortBlock ps cut b) ψ = run (Preparation.paper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) ψ := by
  rw [shortBlock, Preparation.paper, Preparation.program, onSharedData, onSharedData, run_append, run_append,
    appendWork_run_congr (short_graph_run ps cut b)]

private theorem short_unblock_run (b : PairIndex ps) (ψ : Ket (RawBlock ps cut b ⊕ BlockWork ps cut b)) :
    run (shortUnblock ps cut b) ψ = run (PreparationUndo.unprogram
      (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b)) ψ := by
  rw [shortUnblock, PreparationUndo.unprogram, onSharedDataReverse, onSharedDataReverse, run_append, run_append,
    appendWork_run_congr (short_graph_run ps cut b)]

def matchingLocalBlock (b : PairIndex ps) : Program (blockFamily ps cut b) :=
  Preparation.withSlots (shortBlock ps cut b)
    (fun p : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b) => p.1)

def matchingLocalUnblock (b : PairIndex ps) : Program (blockFamily ps cut b) :=
  PreparationUndo.withUnslots (shortUnblock ps cut b)
    (fun p : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b) => p.1)

private theorem matching_local_block_run (b : PairIndex ps) (ψ : Ket (blockFamily ps cut b)) :
    run (matchingLocalBlock ps cut b) ψ =
      run (Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) ψ := by
  rw [matchingLocalBlock, Preparation.slottedPaper, Preparation.withSlots, Preparation.withSlots, run_append, run_append,
    renamed_run_congr _ (padded_run_congr (short_block_run ps cut b))]

private theorem matching_local_unblock_run (b : PairIndex ps) (ψ : Ket (blockFamily ps cut b)) :
    run (matchingLocalUnblock ps cut b) ψ =
      run (PreparationUndo.unslottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) ψ := by
  rw [matchingLocalUnblock, PreparationUndo.unslottedPaper, PreparationUndo.withUnslots, PreparationUndo.withUnslots,
    run_append, run_append, renamed_run_congr _ (padded_run_congr (short_unblock_run ps cut b))]

private theorem short_block_bound (b : PairIndex ps) : depth (shortBlock ps cut b) ≤ 16 := by
  rw [shortBlock, onSharedData_depth, shortGraph, GraphPhase.matching_compile_depth]
  exact Nat.add_le_add_left (CoherentWrite.depth_quadratic _ (Preparation.row_degree _ _ _)) 3

theorem matching_local_block_depth (b : PairIndex ps) : depth (matchingLocalBlock ps cut b) ≤ 19 := by
  rw [matchingLocalBlock, Preparation.withSlots_depth]
  exact Nat.add_le_add_right (short_block_bound ps cut b) 3

private theorem unslots_depth {L U V : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V]
    [Fintype L] [Fintype U] (p : Program (L ⊕ V)) (src : U → L) :
    depth (PreparationUndo.withUnslots p src) = 3 + depth p := by
  have e : depth (PreparationUndo.withUnslots p src) =
      depth (parallel (PreparationUndo.reverse (Preparation.slotProgram src)) ([] : Program V)) +
        depth (parallel p ([] : Program U)) := by
    simp only [PreparationUndo.withUnslots, depth, List.length_append, List.length_map]
  rw [e, parallel_depth, parallel_depth, PreparationUndo.reverse_depth]
  simp only [depth, List.length_nil, Nat.max_zero]
  rfl

theorem matching_local_unblock_depth (b : PairIndex ps) : depth (matchingLocalUnblock ps cut b) ≤ 19 := by
  have same : depth (shortUnblock ps cut b) = depth (shortBlock ps cut b) := by
    rw [shortUnblock, shortBlock, onSharedDataReverse_depth, onSharedData_depth, Nat.add_comm]
  rw [matchingLocalUnblock, unslots_depth, same]
  exact Nat.add_le_add_left (short_block_bound ps cut b) 3

/-- The physical block on its original wires, using the three-layer
compiler for the default matching. -/
def matchingBlockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _) (matchingLocalBlock ps cut)

/-- Undo the shortened physical block on the same wires. -/
def matchingUnblockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _) (matchingLocalUnblock ps cut)

theorem block_family_congr (p q : (b : PairIndex ps) → Program (blockFamily ps cut b))
    (h : ∀ b φ, run (p b) φ = run (q b) φ) (ψ : Ket (Fresh ps cut)) :
    run (FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
      (List.finRange _) (List.nodup_finRange _) p) ψ =
    run (FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
      (List.finRange _) (List.nodup_finRange _) q) ψ := by
  classical
  have basisCase (x : Fresh ps cut → Bool) :
      run (FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
        (List.finRange _) (List.nodup_finRange _) p) (NativeBank.basis x) =
      run (FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
        (List.finRange _) (List.nodup_finRange _) q) (NativeBank.basis x) := by
    simp only [FamilyPreparation.program_basis, h]
  have expand : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y
    simp [Finset.sum_apply, Pi.smul_apply, NativeBank.basis, mul_ite]
  rw [← linearRun_apply, ← linearRun_apply]
  conv_lhs => arg 2; rw [expand]
  conv_rhs => arg 2; rw [expand]
  simp only [map_sum, map_smul, linearRun_apply, basisCase]

theorem matching_block_stage_run (ψ : Ket (Fresh ps cut)) :
    run (matchingBlockStage ps cut) ψ = run (blockStage ps cut) ψ :=
  block_family_congr ps cut _ _ (matching_local_block_run ps cut) ψ

theorem matching_unblock_stage_run (ψ : Ket (Fresh ps cut)) :
    run (matchingUnblockStage ps cut) ψ = run (unblockStage ps cut) ψ :=
  block_family_congr ps cut _ _ (matching_local_unblock_run ps cut) ψ

theorem matchingUnblockStage_undo : PreparationUndo.Undoes (matchingBlockStage ps cut) (matchingUnblockStage ps cut) := by
  intro ψ
  rw [matching_unblock_stage_run, matching_block_stage_run]
  exact unblockStage_undo ps cut ψ

theorem matchingBlockStage_depth : depth (matchingBlockStage ps cut) ≤ 19 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun b _ => matching_local_block_depth ps cut b)

theorem matchingUnblockStage_depth : depth (matchingUnblockStage ps cut) ≤ 19 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun b _ => matching_local_unblock_depth ps cut b)

end
end DepthReduction.Pairing.RoundLayout
