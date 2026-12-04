module

public import DepthReduction.Efficient.MatchingBlock
public import DepthReduction.Efficient.HadamardFusion

/-! # Fuse the graph and coherent write Hadamards within each pairing block -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout

open Bank Circuit OccurrenceGraph PreparationGraph
open Circuit.HadamardFusion
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

section Schedule
variable {L U V S : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V] [DecidableEq S]

private theorem padded_map (p : Program L) :
    parallel p ([] : Program U) = p.map (fun l => parallelLayer l idle) := by
  cases p <;> rfl

def leftLayer (l : Layer (L ⊕ U)) : Layer (L ⊕ (U ⊕ V)) :=
  (parallelLayer l idle).rename (Equiv.sumAssoc L U V).toEmbedding

def rightLayer (l : Layer (L ⊕ V)) : Layer (L ⊕ (U ⊕ V)) :=
  ((parallelLayer l idle).rename (Equiv.sumAssoc L V U).toEmbedding).rename swapWork.toEmbedding

theorem shared_map (p : Program (L ⊕ U)) (q : Program (L ⊕ V)) :
    onSharedData p q = p.map leftLayer ++ q.map rightLayer := by
  simp only [onSharedData, appendWork, padded_map, List.map_map, Function.comp_def]
  rfl

theorem shared_reverse_map (p : Program (L ⊕ U)) (q : Program (L ⊕ V)) :
    onSharedDataReverse p q = q.map rightLayer ++ p.map leftLayer := by
  simp only [onSharedDataReverse, appendWork, padded_map, List.map_map, Function.comp_def]
  rfl

theorem left_pure {l : Layer (L ⊕ U)} (h : Pure l) : Pure (leftLayer (V := V) l) :=
  h.parallelIdle.rename _

theorem right_pure {l : Layer (L ⊕ V)} (h : Pure l) : Pure (rightLayer (U := U) l) :=
  (h.parallelIdle.rename _).rename _

variable [Fintype L] [Fintype S]

def slotLayer (l : Layer (L ⊕ U)) : Layer ((L ⊕ S) ⊕ U) :=
  (parallelLayer l idle).rename Preparation.exchange.toEmbedding

omit [Fintype L] [Fintype S] in
theorem slot_pure {l : Layer (L ⊕ U)} (h : Pure l) : Pure (slotLayer (S := S) l) :=
  h.parallelIdle.rename _

theorem slots_map (p : Program (L ⊕ U)) (src : S → L) :
    Preparation.withSlots p src = p.map slotLayer ++ parallel (Preparation.slotProgram src) [] := by
  simp only [Preparation.withSlots, padded_map, List.map_map, Function.comp_def]
  rfl

theorem unslots_map (p : Program (L ⊕ U)) (src : S → L) :
    PreparationUndo.withUnslots p src =
      parallel (PreparationUndo.reverse (Preparation.slotProgram src)) [] ++ p.map slotLayer := by
  simp only [PreparationUndo.withUnslots, padded_map, List.map_map, Function.comp_def]
  rfl

theorem uniform_pure {X : Type} [DecidableEq X] [Fintype X] :
    Pure (SignedCube.uniformLayer (A := X)) := by
  intro g hg
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨z,rfl⟩

private theorem reversed_pure {X : Type} [DecidableEq X] {l : Layer X} (h : Pure l) :
    Pure (Inverse.reversed l) := fun _ hg => h _ (List.mem_reverse.mp hg)

theorem slot_clocks (src : S → L) :
    ∃ a b c : Layer ((L ⊕ S) ⊕ U),
      parallel (Preparation.slotProgram src) [] = [a,b,c] ∧ Pure a := by
  let a := parallelLayer (SignedCube.uniformLayer (A := L)) (idle : Layer S)
  let b := Scatter.layer (some ∘ src)
  let c := SignedCube.uniformLayer (A := L ⊕ S)
  exact ⟨parallelLayer a idle, parallelLayer b idle, parallelLayer c idle,
    rfl, uniform_pure.parallelIdle.parallelIdle⟩

theorem unslot_clocks (src : S → L) :
    ∃ a b c : Layer ((L ⊕ S) ⊕ U),
      parallel (PreparationUndo.reverse (Preparation.slotProgram src)) [] = [a,b,c] ∧ Pure c := by
  let a := parallelLayer (SignedCube.uniformLayer (A := L)) (idle : Layer S)
  let b := Scatter.layer (some ∘ src)
  let c := SignedCube.uniformLayer (A := L ⊕ S)
  exact ⟨parallelLayer (Inverse.reversed c) idle, parallelLayer (Inverse.reversed b) idle,
    parallelLayer (Inverse.reversed a) idle, rfl, (reversed_pure uniform_pure.parallelIdle).parallelIdle⟩

private theorem forward_fusion (a b c : Layer (L ⊕ U)) (d e : Layer (L ⊕ V))
    (mid : Program (L ⊕ V)) (src : S → L) (hc : Pure c) (hd : Pure d) (he : Pure e) :
    depth (compress (Preparation.withSlots (onSharedData [a,b,c] (d :: mid ++ [e])) src)) + 2 ≤
      depth (Preparation.withSlots (onSharedData [a,b,c] (d :: mid ++ [e])) src) := by
  obtain ⟨f,g,h,slots,hf⟩ := slot_clocks (U := U ⊕ V) src
  rw [slots_map, shared_map, slots]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_append]
  have bound := compress_saves_two [slotLayer (leftLayer a), slotLayer (leftLayer b)]
    ((mid.map rightLayer).map slotLayer) [g,h] (slotLayer (leftLayer c)) (slotLayer (rightLayer d))
    (slotLayer (rightLayer e)) f (slot_pure (left_pure hc)) (slot_pure (right_pure hd))
    (slot_pure (right_pure he)) hf
  simpa only [depth, List.append_assoc, List.cons_append, List.nil_append] using bound

private theorem reverse_fusion (a b c : Layer (L ⊕ U)) (d e : Layer (L ⊕ V))
    (mid : Program (L ⊕ V)) (src : S → L) (ha : Pure a) (hd : Pure d) (he : Pure e) :
    depth (compress (PreparationUndo.withUnslots (onSharedDataReverse [a,b,c] (d :: mid ++ [e])) src)) + 2 ≤
      depth (PreparationUndo.withUnslots (onSharedDataReverse [a,b,c] (d :: mid ++ [e])) src) := by
  obtain ⟨f,g,h,slots,hh⟩ := unslot_clocks (U := U ⊕ V) src
  rw [unslots_map, shared_reverse_map, slots]
  simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
  have bound := compress_saves_two [f,g] ((mid.map rightLayer).map slotLayer)
    [slotLayer (leftLayer b), slotLayer (leftLayer c)] h (slotLayer (rightLayer d))
    (slotLayer (rightLayer e)) (slotLayer (leftLayer a)) hh (slot_pure (right_pure hd))
    (slot_pure (right_pure he)) (slot_pure (left_pure ha))
  simpa only [depth, List.append_assoc, List.cons_append, List.nil_append] using bound

end Schedule

section Shape
variable {L R T : Type} [DecidableEq L] [DecidableEq R] [DecidableEq T]
variable [Fintype L] [Fintype R] [Fintype T]

omit [Fintype L] [Fintype T] in
private theorem write_boundary_pure (bs : List T) (nd : bs.Nodup) :
    Pure (CoherentWrite.boundary (A := L) bs nd) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨.inr i,rfl⟩

theorem graph_shape (u v : R → L) (hv : Function.Injective v) (sep : ∀ i j, u i ≠ v j) :
    ∃ a b c, GraphPhase.matchingCompile u v hv sep = [a,b,c] ∧ Pure a ∧ Pure c := by
  classical
  let e := (GraphPhase.matchingLayout v hv).toEmbedding
  let bs := CoherentWrite.controls (B := R ⊕ R)
  let nd := Finset.nodup_toList (Finset.univ : Finset (R ⊕ R))
  exact ⟨(CoherentWrite.boundary bs.reverse (List.nodup_reverse.mpr nd)).rename e,
    (Scatter.layer (some ∘ GraphPhase.matchingControl u v sep)).rename e,
    (CoherentWrite.boundary bs nd).rename e, rfl,
    (write_boundary_pure bs.reverse _).rename e, (write_boundary_pure bs nd).rename e⟩

theorem write_shape (ps : T → Poly L) :
    ∃ a b mid, CoherentWrite.compile ps = a :: mid ++ [b] ∧ Pure a ∧ Pure b := by
  let bs := CoherentWrite.controls (B := T)
  let nd := Finset.nodup_toList (Finset.univ : Finset T)
  let p := CoherentWrite.polynomial ps bs
  exact ⟨parallelLayer (CoherentWrite.boundary bs nd) idle,
    parallelLayer (CoherentWrite.boundary bs.reverse (List.nodup_reverse.mpr nd)) idle,
    NativeBank.compile p, rfl, (write_boundary_pure bs nd).parallelIdle,
    (write_boundary_pure bs.reverse _).parallelIdle⟩
end Shape

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

theorem short_graph_shape (b : PairIndex ps) :
    ∃ a g c, shortGraph ps cut b = [a,g,c] ∧ Pure a ∧ Pure c := by
  unfold shortGraph
  exact graph_shape _ _ _ _

def fusedLocalBlock (b : PairIndex ps) : Program (blockFamily ps cut b) :=
  compress (matchingLocalBlock ps cut b)

def fusedLocalUnblock (b : PairIndex ps) : Program (blockFamily ps cut b) :=
  compress (matchingLocalUnblock ps cut b)

private theorem fused_local_block_saves (b : PairIndex ps) :
    depth (fusedLocalBlock ps cut b) + 2 ≤ depth (matchingLocalBlock ps cut b) := by
  obtain ⟨a,g,c,hgraph,ha,hc⟩ := graph_shape
    (Preparation.first (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.second (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.default_second_injective (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (number_unique (2*b.val) (bankAt ps (2*b.val)))
      (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))))
    (Preparation.default_first_ne_second (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
  obtain ⟨d,e,mid,hwrite,hd,he⟩ := write_shape
    (Preparation.liftedRows (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
  rw [fusedLocalBlock, matchingLocalBlock, shortBlock, shortGraph, hgraph, hwrite]
  exact forward_fusion a g c d e mid _ hc hd he

private theorem fused_local_unblock_saves (b : PairIndex ps) :
    depth (fusedLocalUnblock ps cut b) + 2 ≤ depth (matchingLocalUnblock ps cut b) := by
  obtain ⟨a,g,c,hgraph,ha,hc⟩ := graph_shape
    (Preparation.first (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.second (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
    (Preparation.default_second_injective (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (number_unique (2*b.val) (bankAt ps (2*b.val)))
      (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))))
    (Preparation.default_first_ne_second (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
  obtain ⟨d,e,mid,hwrite,hd,he⟩ := write_shape
    (Preparation.liftedRows (matchingSwitches ps cut b) (matchingEdges ps cut b) (matchingReadouts ps cut b))
  rw [fusedLocalUnblock, matchingLocalUnblock, shortUnblock, shortGraph, hgraph, hwrite]
  exact reverse_fusion a g c d e mid _ ha hd he

private theorem fused_local_block_first (b : PairIndex ps) : PureFirst (fusedLocalBlock ps cut b) := by
  apply pure_first_compress
  obtain ⟨a,g,c,shape,ha,_⟩ := short_graph_shape ps cut b
  rw [matchingLocalBlock, shortBlock, slots_map, shared_map, shape]
  change PureFirst (slotLayer (leftLayer a) :: _)
  exact PureFirst.cons (slot_pure (left_pure ha)) _

private theorem fused_local_unblock_last (b : PairIndex ps) : PureLast (fusedLocalUnblock ps cut b) := by
  apply pure_last_compress
  obtain ⟨a,g,c,shape,_,hc⟩ := short_graph_shape ps cut b
  rw [matchingLocalUnblock, shortUnblock, unslots_map, shared_reverse_map, shape]
  intro l eq
  simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
    List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at eq
  obtain rfl := Option.some.inj eq
  exact slot_pure (left_pure hc)

/-- The unchanged physical block family with its two Hadamard junctions fused. -/
def fusedBlockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _) (fusedLocalBlock ps cut)

/-- The unchanged physical inverse block family with the same junctions fused. -/
def fusedUnblockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _) (fusedLocalUnblock ps cut)

theorem fused_block_stage_run (ψ : Ket (Fresh ps cut)) :
    run (fusedBlockStage ps cut) ψ = run (blockStage ps cut) ψ :=
  (block_family_congr ps cut (fusedLocalBlock ps cut) (matchingLocalBlock ps cut)
    (fun _ => compress_run _) ψ).trans (matching_block_stage_run ps cut ψ)

theorem fused_unblock_stage_run (ψ : Ket (Fresh ps cut)) :
    run (fusedUnblockStage ps cut) ψ = run (unblockStage ps cut) ψ :=
  (block_family_congr ps cut (fusedLocalUnblock ps cut) (matchingLocalUnblock ps cut)
    (fun _ => compress_run _) ψ).trans (matching_unblock_stage_run ps cut ψ)

theorem fusedUnblockStage_undo : PreparationUndo.Undoes (fusedBlockStage ps cut) (fusedUnblockStage ps cut) := by
  intro ψ
  rw [fused_unblock_stage_run, fused_block_stage_run]
  exact unblockStage_undo ps cut ψ

theorem fusedBlockStage_depth : depth (fusedBlockStage ps cut) ≤ 17 := by
  apply FamilyPreparation.program_depth
  intro b _
  have savings := (fused_local_block_saves ps cut b).trans (matching_local_block_depth ps cut b)
  omega

theorem fusedUnblockStage_depth : depth (fusedUnblockStage ps cut) ≤ 17 := by
  apply FamilyPreparation.program_depth
  intro b _
  have savings := (fused_local_unblock_saves ps cut b).trans (matching_local_unblock_depth ps cut b)
  omega

theorem fused_block_stage_first : PureFirst (fusedBlockStage ps cut) :=
  pure_first_family _ _ _ _ _ (fused_local_block_first ps cut)

theorem fused_unblock_stage_last : PureLast (fusedUnblockStage ps cut) :=
  pure_last_family _ _ _ _ _ (fused_local_unblock_last ps cut)

end
end DepthReduction.Pairing.RoundLayout
