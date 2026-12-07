module

public import DepthReduction.Uniform.ShorCountTreePorts
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.ShorProductCandidateTape

/-! # Exact stride of the balanced count tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit ShorCountCombine TerminalOrigins ShorProductCandidateTape
open scoped BigOperators

private theorem rowsPartition (a b : ℕ) (xs : List (Fin (a+1) × Fin (b+1))) :
    (∑ k : Result a b, (xs.filter fun ij => sumIndex ij.1 ij.2 == k).length) = xs.length := by
  induction xs with
  | nil => simp
  | cons ij xs ih =>
    have step (k : Result a b) :
        (List.filter (fun ij => sumIndex ij.1 ij.2 == k) (ij :: xs)).length =
          (if sumIndex ij.1 ij.2 = k then 1 else 0) +
            (List.filter (fun ij => sumIndex ij.1 ij.2 == k) xs).length := by
      by_cases good : sumIndex ij.1 ij.2 = k <;> simp [good,Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,ih,List.length_cons]
    rw [Finset.sum_eq_single (sumIndex ij.1 ij.2)]
    · simp [Nat.add_comm]
    · intro k _ h
      simp [Ne.symm h]
    · simp

theorem nodeBankLength (a b : ℕ) : (bank a b).length = (a+1)*(b+1) := by
  rw [bank,CoherentWrite.write_sites]
  rw [show (orderedTargets a b).map (fun j => (rows j).length) =
      List.ofFn (fun j : Result a b => (rows j).length) by simp only [orderedTargets,List.finRange,List.map_ofFn,Function.comp_def]]
  rw [List.sum_ofFn]
  simp only [rows,List.length_map,rowsPartition,pairs,List.length_finRange]

private theorem nodeTermShape (a b : ℕ) (t : List (ShorCountCombine.Wires a b))
    (h : t ∈ bank a b) : ∃ p q r, t = [p,q,r] := by
  obtain ⟨r,hr,ht⟩ := List.mem_flatten.mp h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨_,_,_,rfl⟩

/-- Each merge term has the same three literal slots. -/
theorem nodeBankSlotsLength (a b : ℕ) : (bankSlots (bank a b)).length = 3*((a+1)*(b+1)) := by
  have count (xs : List (List (ShorCountCombine.Wires a b)))
      (ok : ∀ t ∈ xs, ∃ p q r, t = [p,q,r]) :
      (bankSlots xs).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      have each := ih (fun s h => ok s (List.mem_cons_of_mem _ h))
      obtain ⟨p,q,r,rfl⟩ := ok t List.mem_cons_self
      have slot : (monomialSlots [p,q,r]).length = 3 := by
        simp [monomialSlots,monomialChart,tripleChart,tripleSlots,AndTree.Triple.ofList,AndTree.ofList,treeSlots]
      change ((monomialSlots [p,q,r]) ++ bankSlots xs).length = _
      rw [List.length_append,slot,each,List.length_cons]
      omega
  rw [count (bank a b) (nodeTermShape _ _),nodeBankLength]

theorem physicalWidth_zero : physicalWidth 0 = 10 := by
  have order : (CoherentWrite.controls (B:=Fin 2)).Perm [0,1] := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (by decide) ?_
    ext k
    fin_cases k <;> simp [CoherentWrite.controls]
  have terms : leafBank.Perm (CoherentWrite.polynomial leafRows [0,1]) := by
    simpa [leafBank,CoherentWrite.polynomial,Bank.sum,List.flatMap_def] using
      order.flatMap_right (fun k => CoherentWrite.row (leafRows k) k)
  rw [physicalWidth,bankSlots,(terms.flatMap_right monomialSlots).length_eq]
  simp [CoherentWrite.polynomial,leafRows,Bank.sum,CoherentWrite.row,monomialSlots,
    monomialChart,binaryChart,AndTree.ofList,AndTree.insert,treeSlots]

theorem physicalWidth_succ (d : ℕ) :
    physicalWidth (d+1) = 2*physicalWidth d + (3*(size d)^2+8*size d+4) := by
  rw [physicalWidth,nodeBankSlotsLength,size]
  ring

/-- Closed arithmetic form of the exact count-tree width. -/
theorem physicalWidth_formula (d : ℕ) :
    2*physicalWidth d+8 = 3*(2^d)^2+(8*d+25)*2^d := by
  induction d with
  | zero => rw [physicalWidth_zero]; decide
  | succ d ih =>
    rw [physicalWidth_succ,size_pow,pow_succ]
    have double := congrArg (2*·) ih
    calc
      _ = 2*(2*physicalWidth d+8) + (6*(2^d)^2+16*2^d) := by ring
      _ = _ := by rw [ih]; ring

/-- Count vertices in the original balanced layout without using either
the witness circuit or a precomputed table as input. -/
@[no_expose] def physicalWidthQuery (h : Query) : Query :=
  let n := Query.reindex ShorCountPrepRadix.twoPowAt h
  let k := smallConstant
  .arithAt .div
    (.arithAt .sub
      (.arithAt .add (.arithAt .mul (k 3) (.arithAt .mul n n))
        (.arithAt .mul (.arithAt .add (.arithAt .mul (k 8) h) (k 25)) n))
      (k 8))
    (k 2)

theorem physicalWidthQuery_eval (h : Query) (t : Input) (i : ℕ)
    (power : 2^(h.eval t i) ≤ t.length+2) :
    (physicalWidthQuery h).eval t i = physicalWidth (h.eval t i) := by
  let d := h.eval t i
  have c (k : ℕ) (valid : k ≤ 25) : (smallConstant k).eval t i = k :=
    smallConstant_eval _ _ _ (by omega)
  change (((smallConstant 3).eval t i *
      (ShorCountPrepRadix.twoPowAt.eval t d * ShorCountPrepRadix.twoPowAt.eval t d) +
      ((smallConstant 8).eval t i*d+(smallConstant 25).eval t i) *
        ShorCountPrepRadix.twoPowAt.eval t d - (smallConstant 8).eval t i) /
          (smallConstant 2).eval t i) = physicalWidth d
  rw [c 3 (by decide),c 8 (by decide),c 25 le_rfl,c 2 (by decide),
    ShorCountPrepRadix.twoPowAt_eval _ _ power]
  have equal := physicalWidth_formula d
  rw [pow_two] at equal
  rw [← equal,Nat.add_sub_cancel]
  omega

theorem physicalWidthQuery_workspace (h : Query) :
    ∃ C, ∀ n, (physicalWidthQuery h).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(physicalWidthQuery h).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountTree
