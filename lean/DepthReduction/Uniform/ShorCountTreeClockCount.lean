module

public import DepthReduction.Uniform.ShorCountTreeNodeEmit

/-! # Exact clock counts for the numbered count-tree stages -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank CircuitCode TerminalCompose TerminalMiddle
open ShorCountCombine

set_option backward.isDefEq.respectTransparency false

private theorem slot_arity (a b : ℕ) {t : List (ShorCountCombine.Wires a b)}
    (ht : t ∈ ShorCountCombine.bank a b) : t.length = 3 := by
  obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp ht
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hu
  rfl

private theorem arity (a b : ℕ) {t : List (Fin (ShorCountCombine.width a b))}
    (ht : t ∈ numericBank a b) : t.length = 3 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  rw [List.length_map]
  exact slot_arity a b hr

private theorem bankHasTerm (a b : ℕ) : ∃ t, t ∈ numericBank a b := by
  let i : Fin (a+1) := 0
  let j : Fin (b+1) := 0
  let k := sumIndex i j
  let pair : List (Inputs a b) := [.inl i,.inr j]
  have target : k ∈ orderedTargets a b := List.mem_finRange _
  have row : pair ∈ rows k := by
    unfold rows
    exact List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨mem_pairs i j,by simp [k]⟩,rfl⟩
  let t := (List.map Sum.inl pair ++ [.inr k] : List (ShorCountCombine.Wires a b))
  have p : t ∈ ShorCountCombine.bank a b := by
    unfold ShorCountCombine.bank CoherentWrite.polynomial
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_map.mpr ⟨k,target,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨pair,row,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨t,p,rfl⟩⟩

private theorem tripleDepth {α : Type} (t : List α) (h : t.length = 3) : depth (localProgram t) = 9 := by
  have eq := congrArg (fun c : CircuitCode => c.clocks.length) (monomialCode_arity t)
  rw [h] at eq
  have concrete : (monomialCode (List.replicate 3 ())).clocks.length = 9 := by decide
  rw [concrete] at eq
  simpa only [monomialCode,CircuitCode.encode,numberedMonomial,depth,List.length_map] using eq

private theorem privateDepth {α : Type} (p : Bank.Poly α) (h : ∀ t ∈ p, t.length = 3)
    (existsTerm : ∃ t, t ∈ p) : depth (privateProgram p) = 9 := by
  have bound : depth (privateProgram p) ≤ 9 := by
    clear existsTerm
    induction p with
    | nil => exact Nat.zero_le _
    | cons hd tl ih =>
      rw [privateProgram,parallel_depth,tripleDepth hd (h hd (by simp))]
      exact max_le le_rfl (ih (fun t ht => h t (by simp [ht])))
  cases p with
  | nil => simp at existsTerm
  | cons hd tl =>
    have lower : 9 ≤ depth (privateProgram (hd :: tl)) := by
      rw [privateProgram,parallel_depth,tripleDepth hd (h hd (by simp))]
      exact Nat.le_max_left _ _
    omega

/-- All sites and all non-leaf levels have the same 13-clock node
schedule, including the lowest merge where both child counts are bits. -/
theorem numberedNode_depth_exact (a b : ℕ) : depth (numberedNode a b) = 13 := by
  let p := numericBank a b
  have middle := privateDepth p (fun _ => arity a b) (bankHasTerm a b)
  have tail := terminalBankCode_depth p
  rw [← terminalBankCode_encode] at tail
  have transport : depth (terminalBankProgram p) = depth (compile p) := by
    simpa only [CircuitCode.encode,depth,List.length_map] using tail
  have par := parallel_depth ([] : Program (Fin (ShorCountCombine.width a b))) (privateProgram p)
  change depth (parallel ([] : Program (Fin (ShorCountCombine.width a b))) (privateProgram p)) =
    max 0 (depth (privateProgram p)) at par
  rw [Nat.zero_max,middle] at par
  have compiled : depth (compile p) = 11 := by
    unfold compile
    simp only [depth,List.length_append,List.length_cons,List.length_nil]
    change 1 + (depth (parallel ([] : Program (Fin (ShorCountCombine.width a b))) (privateProgram p))+1) = _
    rw [par]
  have nodes : depth (numberedNode a b) = 1+(depth (terminalBankProgram p)+1) := by
    simp [numberedNode,depth,p]
    omega
  rw [nodes,transport,compiled]

theorem emittedNodeStage_depth_exact (d : ℕ) : depth (emittedNodeStage d) = 13 := by
  rw [emittedNodeStage_placed]
  simpa only [depth,List.length_map] using numberedNode_depth_exact (size d) (size d)

open ShorIntervalTreeClock

private theorem childDepth (d : ℕ) (p : Program (Wires d)) : depth (children d p) = depth p :=
by
  rw [children,parallel_depth,parallel_depth,parallel_depth]
  simp [depth]

theorem emittedCountUp_length (d : ℕ) :
    depth (emittedCountUp d) = depth leafProgram+13*d := by
  induction d with
  | zero => simp [emittedCountUp_zero]
  | succ d ih =>
    rw [emittedCountUp_succ]
    rw [show depth (children d (emittedCountUp d) ++ emittedNodeStage d) =
      depth (children d (emittedCountUp d))+depth (emittedNodeStage d) from List.length_append]
    rw [childDepth,ih,emittedNodeStage_depth_exact]
    omega

theorem emittedCountDown_length (d : ℕ) :
    depth (emittedCountDown d) = depth (Inverse.compact leafProgram)+13*d := by
  induction d with
  | zero => simp [emittedCountDown_zero]
  | succ d ih =>
    rw [emittedCountDown_succ]
    rw [show depth (emittedNodeStage d ++ children d (emittedCountDown d)) =
      depth (emittedNodeStage d)+depth (children d (emittedCountDown d)) from List.length_append]
    rw [childDepth,ih,emittedNodeStage_depth_exact]
    omega

private theorem clock_before {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : i < depth p) : gates (p++q) i = gates p i := by
  unfold gates
  rw [List.getElem?_append_left h]

private theorem clock_after {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : depth p ≤ i) : gates (p++q) i = gates q (i-depth p) := by
  unfold gates
  rw [List.getElem?_append_right h]
  rfl

private theorem child_clocks_congr (d : ℕ) (p q : Program (Wires d)) (i j : ℕ)
    (h : gates p i = gates q j) :
    gates (children d p) i = gates (children d q) j := by
  rw [children_gates,children_gates,h]

/-- At every forward merge clock, the actual ordered native gates are
exactly those of one level, with the site order from spliceLevel_clock. -/
theorem emittedCountUp_mergeClock (d p tick : ℕ) (ht : tick < 13) :
    gates (emittedCountUp ((d+1)+p)) (depth leafProgram+13*d+tick) =
      gates (spliceLevel (d+1) (emittedNodeStage d) p) tick := by
  induction p with
  | zero =>
    simp only [Nat.add_zero,emittedCountUp_succ,spliceLevel_zero]
    rw [clock_after _ _ _ (by rw [childDepth,emittedCountUp_length]; omega)]
    rw [childDepth,emittedCountUp_length,Nat.add_sub_cancel_left]
  | succ p ih =>
    rw [spliceLevel_succ]
    change gates (emittedCountUp (((d+1)+p)+1)) (depth leafProgram+13*d+tick) = _
    rw [emittedCountUp_succ]
    rw [clock_before _ _ _ (by rw [childDepth,emittedCountUp_length]; omega)]
    exact child_clocks_congr _ _ _ _ _ ih

/-- On the reverse pass the same merge bytes occur in the opposite
level order, with exactly 13 clocks per level. -/
theorem emittedCountDown_mergeClock (d p tick : ℕ) (ht : tick < 13) :
    gates (emittedCountDown ((d+1)+p)) (13*p+tick) =
      gates (spliceLevel (d+1) (emittedNodeStage d) p) tick := by
  induction p with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add,emittedCountDown_succ,spliceLevel_zero]
    rw [clock_before _ _ _ (by rw [emittedNodeStage_depth_exact]; exact ht)]
  | succ p ih =>
    rw [spliceLevel_succ]
    change gates (emittedCountDown (((d+1)+p)+1)) (13*(p+1)+tick) = _
    rw [emittedCountDown_succ]
    rw [clock_after _ _ _ (by rw [emittedNodeStage_depth_exact]; omega),emittedNodeStage_depth_exact]
    rw [show 13*(p+1)+tick-13 = 13*p+tick by omega]
    exact child_clocks_congr _ _ _ _ _ ih

theorem emittedCountUp_leafClock (height tick : ℕ) (ht : tick < depth leafProgram) :
    gates (emittedCountUp (0+height)) tick = gates (spliceLevel 0 leafProgram height) tick := by
  induction height with
  | zero => rw [emittedCountUp_zero,spliceLevel_zero]
  | succ height ih =>
    change gates (emittedCountUp ((0+height)+1)) tick = _
    rw [emittedCountUp_succ,spliceLevel_succ]
    rw [clock_before _ _ _ (by rw [childDepth,emittedCountUp_length]; omega)]
    exact child_clocks_congr _ _ _ _ _ ih

theorem emittedCountDown_leafClock (height tick : ℕ) :
    gates (emittedCountDown (0+height)) (13*height+tick) =
      gates (spliceLevel 0 (Inverse.compact leafProgram) height) tick := by
  induction height with
  | zero => simp [emittedCountDown_zero,spliceLevel_zero]
  | succ height ih =>
    change gates (emittedCountDown ((0+height)+1)) (13*(height+1)+tick) = _
    rw [emittedCountDown_succ,spliceLevel_succ]
    rw [clock_after _ _ _ (by rw [emittedNodeStage_depth_exact]; omega),emittedNodeStage_depth_exact]
    rw [show 13*(height+1)+tick-13 = 13*height+tick by omega]
    exact child_clocks_congr _ _ _ _ _ ih

end DepthReduction.Uniform.ShorCountTree
