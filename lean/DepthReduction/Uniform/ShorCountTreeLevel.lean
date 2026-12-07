module

public import DepthReduction.Uniform.ShorCountTreeReplay
public import DepthReduction.Uniform.ShorIntervalTreeClock
public import DepthReduction.Uniform.ShorCountTreeLeafQuery

/-! # Exact placements of complete count-tree levels -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit ShorIntervalTreeClock
open Manuscript.Pair (gate_rename_rename)

set_option backward.isDefEq.respectTransparency false

def leftPort (d : ℕ) : Wires d ↪ Wires (d+1) :=
  Function.Embedding.inl.trans (Function.Embedding.inl.trans Function.Embedding.inr)

def rightPort (d : ℕ) : Wires d ↪ Wires (d+1) :=
  Function.Embedding.inr.trans (Function.Embedding.inl.trans Function.Embedding.inr)

/-- Place a local subtree by its left-to-right rank within its level. -/
def subtreePort (d : ℕ) : (p : ℕ) → ℕ → Wires d ↪ Wires (d+p)
  | 0, _ => Function.Embedding.refl _
  | p+1, j =>
    if j < 2^p then (subtreePort d p j).trans (leftPort (d+p))
    else (subtreePort d p (j-2^p)).trans (rightPort (d+p))

noncomputable def subtreeBase (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, j =>
    size (d+(p+1))+1 + if j < 2^p then subtreeBase d p j
      else physicalWidth (d+p)+subtreeBase d p (j-2^p)

theorem numbering_subtreePort (d p j : ℕ) (q : Wires d) :
    (numbering (d+p) (subtreePort d p j q)).val =
      subtreeBase d p j+(numbering d q).val := by
  induction p generalizing j with
  | zero => rw [subtreeBase,Nat.zero_add]; rfl
  | succ p ih =>
    by_cases left : j < 2^p
    · simp only [subtreePort,subtreeBase,left,ite_true,Function.Embedding.trans_apply,leftPort]
      change (numbering ((d+p)+1) (.inr (.inl (.inl (subtreePort d p j q))))).val = _
      rw [numbering_left,ih]
      simp only [← Nat.add_assoc]
    · simp only [subtreePort,subtreeBase,left,ite_false,Function.Embedding.trans_apply,rightPort]
      change (numbering ((d+p)+1) (.inr (.inl (.inr (subtreePort d p (j-2^p) q))))).val = _
      rw [numbering_right,ih]
      simp only [← Nat.add_assoc]

@[simp] theorem subtreeBase_zero_rank (d p : ℕ) :
    subtreeBase d p 0 + inputIndex d 0 = inputIndex (d+p) 0 := by
  induction p with
  | zero => rw [subtreeBase,Nat.zero_add]; rfl
  | succ p ih =>
    have pos : 0 < 2^p := by positivity
    have dpos : 0 < size (d+p) := by rw [size_pow]; positivity
    simp only [subtreeBase,pos,ite_true]
    change _ = inputIndex ((d+p)+1) 0
    rw [inputIndex,ite_eq_left dpos,← ih]
    simp only [← Nat.add_assoc]

/-- The physical address of a subtree is the address of its first
leaf, minus the address of the first leaf within that subtree. -/
theorem subtreeBase_from_leaf (d p j : ℕ) (valid : j < 2^p) :
    subtreeBase d p j+inputIndex d 0 = inputIndex (d+p) (j*2^d) := by
  induction p generalizing j with
  | zero =>
    have jz : j = 0 := by simpa using Nat.lt_one_iff.mp valid
    simp [subtreeBase,jz]
  | succ p ih =>
    have powPos : 0 < 2^d := by positivity
    have dp : 2^(d+p) = 2^p * 2^d := by rw [pow_add,Nat.mul_comm]
    have shift : (j*2^d < size (d+p)) ↔ j < 2^p := by
      rw [size_pow,dp]
      exact Nat.mul_lt_mul_right powPos
    change subtreeBase d (p+1) j+inputIndex d 0 = inputIndex ((d+p)+1) (j*2^d)
    by_cases left : j < 2^p
    · simp only [subtreeBase,left,ite_true,inputIndex,ite_eq_left (shift.mpr left)]
      rw [← ih j left]
      simp only [← Nat.add_assoc]
    · have h : j-2^p < 2^p := by rw [pow_succ] at valid; omega
      have m : j*2^d-size (d+p) = (j-2^p)*2^d := by
        rw [size_pow,dp,Nat.sub_mul]
      change _ = inputIndex ((d+p)+1) (j*2^d)
      simp only [subtreeBase,left,ite_false,inputIndex,ite_eq_right (mt shift.mp left),m]
      rw [← ih _ h]
      simp only [← Nat.add_assoc]

/-- Run every subtree's local clocks simultaneously, in lexical
subtree order. -/
@[no_expose] noncomputable def spliceLevel (d : ℕ) (program : Program (Wires d)) :
    (p : ℕ) → Program (Wires (d+p))
  | 0 => program
  | p+1 => children (d+p) (spliceLevel d program p)

theorem spliceLevel_zero (d : ℕ) (program : Program (Wires d)) :
    spliceLevel d program 0 = program := by rw [spliceLevel]

theorem spliceLevel_succ (d : ℕ) (program : Program (Wires d)) (p : ℕ) :
    spliceLevel d program (p+1) = children (d+p) (spliceLevel d program p) := by rw [spliceLevel]

private theorem gates_empty {W : Type} [DecidableEq W] (k : ℕ) :
    gates ([] : Program W) k = [] := by cases k <;> rfl

theorem children_gates (d : ℕ) (p : Program (Wires d)) (k : ℕ) :
    gates (children d p) k =
      (gates p k).map (Gate.rename (leftPort d)) ++
        (gates p k).map (Gate.rename (rightPort d)) := by
  rw [children,gates_parallel,gates_parallel,gates_parallel]
  simp only [gates_empty,List.map_nil,List.nil_append,List.append_nil,List.map_append,List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro g _ <;>
    simp only [Function.comp_def,gate_rename_rename,leftPort,rightPort,
      Function.Embedding.trans_assoc]

/-- Every encoded native gate in a level has its exact translated
numerical coordinates, including when a local clock is idle. -/
theorem spliceLevel_clock (d p : ℕ) (program : Program (Wires d)) (k : ℕ) :
    gates (spliceLevel d program p) k =
      (List.range (2^p)).flatMap (fun j => (gates program k).map (Gate.rename (subtreePort d p j))) := by
  induction p with
  | zero =>
    simp only [spliceLevel,pow_zero,show List.range 1 = [0] from rfl, List.flatMap_cons,
      List.flatMap_nil,List.append_nil,subtreePort]
    have same : Gate.rename (Function.Embedding.refl (Wires d)) = id := by
      funext g
      cases g <;> first | rfl | (simp only [Gate.rename,Finset.map_refl,id_eq]; rfl)
    rw [same,List.map_id]
  | succ p ih =>
    rw [spliceLevel,children_gates,ih,pow_succ,Nat.mul_two,List.range_add,List.flatMap_append]
    simp only [List.flatMap_map,List.map_flatMap,Function.comp_def,List.map_map]
    congr 1
    · apply List.flatMap_congr
      intro j hj
      rw [subtreePort,ite_eq_left (List.mem_range.mp hj)]
      exact List.map_congr_left (fun g _ => gate_rename_rename _ _ _)
    · apply List.flatMap_congr
      intro j hj
      rw [subtreePort,ite_eq_right (by omega : ¬2^p+j < 2^p),Nat.add_sub_cancel_left]
      exact List.map_congr_left (fun g _ => gate_rename_rename _ _ _)

theorem spliceLevel_depth (d p : ℕ) (program : Program (Wires d)) :
    depth (spliceLevel d program p) = depth program := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [spliceLevel,children,parallel_depth,parallel_depth,parallel_depth]
    change max 0 (max (max (depth (spliceLevel d program p)) (depth (spliceLevel d program p))) 0) = _
    simp [ih]

end DepthReduction.Uniform.ShorCountTree
