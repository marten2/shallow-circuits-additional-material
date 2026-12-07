module

public import DepthReduction.Uniform.TerminalMergeExitCompile
public import DepthReduction.Uniform.TerminalMergeExitSignature

/-! # The source axis paths determine the physical exit compiler tables -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit ExitTransfer

variable {W : Type} [DecidableEq W]

@[simp] theorem encode_wireBit (i : W) : LinearNetwork.encode (wireBit i) = Pi.single i 1 := by
  funext w
  by_cases same : w = i <;> simp [wireBit,LinearNetwork.encode,same]

private theorem axisMap_symm_eq (a : Axis W) : (axisMap a).symm = axisMap a := by
  unfold axisMap
  split
  · apply LinearEquiv.ext
    intro x
    rfl
  · rfl

/-- The suffix map acts first on an output coordinate. -/
theorem linear_append (us vs : List (Axis W)) :
    linear (us ++ vs) = (linear vs).trans (linear us) := by
  induction us with
  | nil => simp [linear]
  | cons a us ih =>
    rw [List.cons_append,linear,ih,linear]
    apply LinearEquiv.ext
    intro x
    rfl

/-- Native axis maps are involutions. The inverse table reads the reverse
axis order, with the original control and target at every occurrence. -/
theorem linear_reverse (us : List (Axis W)) : linear us.reverse = (linear us).symm := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    rw [List.reverse_cons,linear_append,ih]
    simp only [linear,LinearEquiv.refl_trans,LinearEquiv.trans_symm,axisMap_symm_eq]

variable [Fintype W]

theorem rowSupport_mem_backward (F : LinearNetwork.Map W) (source target : W) :
    source ∈ rowSupport F target ↔ LinearNetwork.backward F (wireBit source) target = true := by
  rw [rowSupport_mem]
  simp [LinearNetwork.backward]

/-- The row support is exactly the singleton-monomial column set in the
physical linear compiler. -/
theorem rows_eq_map_rowSupport (F : LinearNetwork.Map W) (target : W) :
    LinearNetwork.rows F target = (rowSupport F target).map (fun i => [i]) := rfl

theorem axisEdges_eq_product (a : Axis W) (F : LinearNetwork.Map W) :
    axisEdges a F = if a.x then [] else (rowSupport F a.port).product (rowSupport F a.data) := rfl

theorem axisEdges_mem (a : Axis W) (F : LinearNetwork.Map W) (i j : W) :
    (i,j) ∈ axisEdges a F ↔ a.x = false ∧ i ∈ rowSupport F a.port ∧ j ∈ rowSupport F a.data := by
  cases flag : a.x <;> simp [axisEdges_eq_product,flag]

/-- An admitted pair of wire ordinals names one edge of this axis's
phase block. The repeated contributions from *different* axes are
handled separately by the surrounding schedule. -/
def axisEdgeAdmitted (a : Axis W) (bits : W → W → Bool) (i j : W) : Bool :=
  !a.x && bits i a.port && bits j a.data

/-- Enumerate each physical ordered pair once and keep the pairs for which
both scalar tests on the selected suffix return true. -/
def axisEdgesScan (wires : List W) (a : Axis W) (bits : W → W → Bool) : List (W × W) :=
  (wires.product wires).filter (fun ij => axisEdgeAdmitted a bits ij.1 ij.2)

theorem axisEdgesScan_perm (wires : List W) (unique : wires.Nodup) (total : ∀ w : W, w ∈ wires)
    (a : Axis W) (F : LinearNetwork.Map W) (bits : W → W → Bool)
    (exactBit : ∀ i j, bits i j = LinearNetwork.backward F (wireBit i) j) :
    (axisEdgesScan wires a bits).Perm (axisEdges a F) := by
  have canonical (q : W) : (rowSupport F q).Nodup := Finset.nodup_toList _
  have exactUnique : (axisEdges a F).Nodup := by
    rw [axisEdges_eq_product]
    split
    · exact List.nodup_nil
    · exact (canonical a.port).product (canonical a.data)
  apply (List.perm_ext_iff_of_nodup ((unique.product unique).filter _) exactUnique).mpr
  rintro ⟨i,j⟩
  simp only [List.mem_filter,List.mem_product,total,true_and,axisEdgeAdmitted,
    Bool.and_eq_true,Bool.not_eq_true',axisEdges_mem,exactBit,rowSupport_mem_backward]
  tauto


/-- A dense scan of one source-dependent row has the same singleton
monomials as the canonical linear compiler row. -/
theorem rowScan_perm (wires : List W) (unique : wires.Nodup) (total : ∀ w : W, w ∈ wires)
    (F : LinearNetwork.Map W) (target : W) (bit : W → Bool)
    (exactBit : ∀ source, bit source = LinearNetwork.backward F (wireBit source) target) :
    (wires.filter bit).Perm (rowSupport F target) := by
  apply (List.perm_ext_iff_of_nodup (unique.filter _) (Finset.nodup_toList _)).mpr
  intro source
  change source ∈ wires.filter bit ↔ source ∈ rowSupport F target
  simp only [rowSupport_mem_backward,List.mem_filter,exactBit,total source,true_and]

/-- The compiler lists phase blocks in reverse source ordinal order.
A block reads only the axis occurrence and the strictly later suffix. -/
theorem edges_eq_reverseIndex (us : List (Axis W)) :
    edges us = (List.finRange us.length).reverse.flatMap
      (fun i => axisEdges us[i.val] (linear (us.drop (i.val+1)))) := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    change edges (a::us) = (List.finRange (us.length+1)).reverse.flatMap
      (fun i => axisEdges (a::us)[i.val] (linear ((a::us).drop (i.val+1))))
    rw [edges,List.finRange_succ,List.reverse_cons,← List.map_reverse,List.flatMap_append,
      List.flatMap_map,ih]
    simp only [Fin.val_succ,List.getElem_cons_succ,List.drop_succ_cons,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Fin.val_zero,List.drop_zero,List.getElem_cons_zero]

omit [DecidableEq W] [Fintype W] in
theorem graphBit_perm {es fs : List (W × W)} (h : es.Perm fs) (y : W → Bool) :
    PreparationGraph.bit es y = PreparationGraph.bit fs y := by
  unfold PreparationGraph.bit Junction.parity
  exact (h.map (fun e : W × W => y e.1 && y e.2)).foldr_eq' (f := xor)
    (fun x _ z _ acc => Bool.xor_left_comm z x acc) false

end DepthReduction.Uniform.ExitCompile

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit ExitTransfer ExitCompile

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)

local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "axes" => ordinaryCollectedExitAxes p ord k

/-- The compiler's backwards binary row on a suffix is the scalar
path test on the reverse order of that exact source suffix. -/
theorem ordinaryCollectedExit_suffix_rowSupport (cut : ℕ) (source target : ambient) :
    source ∈ rowSupport (linear ((axes).drop cut)) target ↔
      pathInfluence ((axes).drop cut).reverse source target = true := by
  rw [rowSupport_mem_backward,linear_backward,ordinaryCollectedExit_suffix_path]

/-- In particular the full backwards binary table reads the complete
reverse axis stream. -/
theorem ordinaryCollectedExit_backward_rowSupport (source target : ambient) :
    source ∈ rowSupport (linear axes) target ↔ pathInfluence (axes).reverse source target = true := by
  simpa only [List.drop_zero] using ordinaryCollectedExit_suffix_rowSupport p ord k 0 source target

/-- The other physical linear table uses the same queries in original
chronological order. -/
theorem ordinaryCollectedExit_forward_rowSupport (source target : ambient) :
    source ∈ rowSupport (linear axes).symm target ↔ pathInfluence axes source target = true := by
  rw [← linear_reverse,rowSupport_mem_backward,linear_backward,transfer_reverse_bits,
    ordinaryCollectedExit_path]

/-- Selection predicate for an individual phase edge among the actual
source axis's ordered wire pairs. If the ordinal is invalid, there is no
axis occurrence and hence no edge. -/
def ordinaryCollectedExit_edgeCandidate (index : ℕ) (i j : ambient) : Bool :=
  ((axes)[index]?).any fun a =>
    axisEdgeAdmitted a (pathInfluence ((axes).drop (index+1)).reverse) i j

theorem ordinaryCollectedExit_axisEdge_mem (index : Fin (axes).length) (i j : ambient) :
    (i,j) ∈ axisEdges (axes)[index.val] (linear ((axes).drop (index.val+1))) ↔
      ordinaryCollectedExit_edgeCandidate p ord k index.val i j = true := by
  rw [axisEdges_mem,ordinaryCollectedExit_suffix_rowSupport,ordinaryCollectedExit_suffix_rowSupport]
  rw [ordinaryCollectedExit_edgeCandidate,List.getElem?_eq_getElem index.isLt]
  simp [axisEdgeAdmitted,Bool.and_eq_true,and_assoc]

/-- A dense, ordered source scan for one selected axis yields exactly its
phase edges up to a permutation. This includes `(i,i)` loops and does
not deduplicate a contribution against any other axis. -/
theorem ordinaryCollectedExit_axisEdgesScan_perm (wires : List ambient)
    (unique : wires.Nodup) (total : ∀ w : ambient, w ∈ wires) (idx : Fin (axes).length) :
    (axisEdgesScan wires (axes)[idx.val] (pathInfluence ((axes).drop (idx.val+1)).reverse)).Perm
      (axisEdges (axes)[idx.val] (linear ((axes).drop (idx.val+1)))) := by
  apply axisEdgesScan_perm wires unique total
  intro i j
  rw [linear_backward,ordinaryCollectedExit_suffix_path]


/-- The two row orientations are independent fixed scans over actual wire
ordinals. Only their path-query direction differs. -/
theorem ordinaryCollectedExit_rowScans_perm (wires : List ambient)
    (unique : wires.Nodup) (total : ∀ w : ambient, w ∈ wires) (target : ambient) :
    (wires.filter (fun i => pathInfluence (axes).reverse i target)).Perm (rowSupport (linear axes) target) ∧
      (wires.filter (fun i => pathInfluence axes i target)).Perm (rowSupport (linear axes).symm target) := by
  constructor
  · apply rowScan_perm wires unique total
    intro i
    rw [linear_backward]
    simpa only [List.drop_zero] using (ordinaryCollectedExit_suffix_path p ord k 0 i target).symm
  · apply rowScan_perm wires unique total
    intro i
    rw [← linear_reverse,linear_backward,transfer_reverse_bits,ordinaryCollectedExit_path]

/-- Dense candidate scan for the whole phase table. It retains the reverse
source-occurrence order, including repeated contributions across blocks. -/
def ordinaryCollectedExit_edgesScan (wires : List ambient) : List (ambient × ambient) :=
  (List.finRange (axes).length).reverse.flatMap fun i =>
    axisEdgesScan wires (axes)[i.val] (pathInfluence ((axes).drop (i.val+1)).reverse)

theorem ordinaryCollectedExit_edgesScan_perm (wires : List ambient)
    (unique : wires.Nodup) (total : ∀ w : ambient, w ∈ wires) :
    (ordinaryCollectedExit_edgesScan p ord k wires).Perm (edges axes) := by
  rw [ordinaryCollectedExit_edgesScan,edges_eq_reverseIndex]
  exact List.Perm.flatMap_left _ (fun i _ => ordinaryCollectedExit_axisEdgesScan_perm p ord k wires unique total i)

/-- This phase equality permits the actual fixed-width ordinal scan to
enter the existing exact compiler, with no need to sort graph edges. -/
theorem ordinaryCollectedExit_edgesScan_bit (wires : List ambient)
    (unique : wires.Nodup) (total : ∀ w : ambient, w ∈ wires) (y : ambient → Bool) :
    PreparationGraph.bit (ordinaryCollectedExit_edgesScan p ord k wires) y = (ExitTransfer.transfer axes y).2 :=
  (graphBit_perm (ordinaryCollectedExit_edgesScan_perm p ord k wires unique total) y).trans
    (edges_bit axes y)

end
end DepthReduction.Uniform.TerminalMergeReceiver
