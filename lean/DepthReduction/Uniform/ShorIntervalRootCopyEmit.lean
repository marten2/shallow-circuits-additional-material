module

public import DepthReduction.Uniform.ShorIntervalFrameEmit

/-! # Copy each numbered readout root into its clause flag -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorWideCorrectionTape
open ShorProductCandidateTape ShorProductCoefficientStream

abbrev rowNodes (w : ℕ) := ShorCountingReadout.nodes (ShorCountingReadout.height w)

/-- Scratch is row-major, with the root at the last postorder slot. -/
def rootAddress (w r : ℕ) : ℕ := scatterWidth w+flagWidth w+rowNodes w*r+(rowNodes w-1)
def clauseAddress (w r : ℕ) : ℕ := scatterWidth w+r

def rootCopyCode (w : ℕ) : CircuitCode :=
  ⟨frameWidth w,[(List.range (clauseRows w)).map (fun r => .cnot (rootAddress w r) (clauseAddress w r))]⟩

private def nQuery : Query := .reindex paddedModulus.lengthQuery (smallConstant 0)
private def side : Query := .arithAt .add nQuery (smallConstant 1)
private def count : Query := .arithAt .mul side nQuery
private def base : Query := .arithAt .add railWidthQuery literalWidthQuery
private def gather : Query := .arithAt .add (.arithAt .add count
  (.arithAt .mul (.arithAt .mul nQuery (smallConstant 2)) side)) side
private def work : Query := .arithAt .sub
  (.reindex (.pullback rowCountPower nQuery (blankLength nQuery).bitQuery) (smallConstant 0)) (smallConstant 1)
private def address : Query := .counter ⟨0,5,.set 0 .position⟩
private def row : Query := .arithAt .div address (smallConstant 3)
private def slot : Query := .arithAt .mod address (smallConstant 3)
private def flag : Query := .arithAt .add base row
private def root : Query := .arithAt .add (.arithAt .add (.arithAt .add base gather) (.arithAt .mul work row))
  (.arithAt .sub work (smallConstant 1))
private def first : Query := .arithAt .less slot (smallConstant 1)
private def beforeLast : Query := .arithAt .less slot (smallConstant 2)
private def field : Query := .arithAt .add (.arithAt .add
  (.arithAt .mul first (smallConstant 3))
  (.arithAt .mul (.arithAt .sub beforeLast first) root))
  (.arithAt .mul (.arithAt .sub (smallConstant 1) beforeLast) flag)

private theorem nEval (src : Source) (i : ℕ) : nQuery.eval src.tape i = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),h]

private theorem sideEval (src : Source) (i : ℕ) : side.eval src.tape i = src.paddedWidth+1 := by
  change nQuery.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [nEval,smallConstant_eval _ _ _ (by decide)]

private theorem countEval (src : Source) (i : ℕ) : count.eval src.tape i = clauseRows src.paddedWidth := by
  change side.eval src.tape i*nQuery.eval src.tape i = _
  rw [sideEval,nEval]

private theorem baseEval (src : Source) (i : ℕ) : base.eval src.tape i = scatterWidth src.paddedWidth := by
  change railWidthQuery.eval src.tape i+literalWidthQuery.eval src.tape i = _
  rw [railWidthQuery_eval,literalWidthQuery_eval]

private theorem gatherEval (src : Source) (i : ℕ) : gather.eval src.tape i = flagWidth src.paddedWidth := by
  change count.eval src.tape i+nQuery.eval src.tape i*(smallConstant 2).eval src.tape i*side.eval src.tape i+
    side.eval src.tape i = _
  rw [countEval,nEval,sideEval,smallConstant_eval _ _ _ (by decide)]

private theorem workEval (src : Source) (i : ℕ) : work.eval src.tape i = rowNodes src.paddedWidth := by
  change rowCountPower.eval ((blankLength nQuery).output src.tape) ((smallConstant 0).eval src.tape i) -
    (smallConstant 1).eval src.tape i = _
  rw [smallConstant_eval _ _ _ (by decide : 0 < 32),rowCountPower_eval,smallConstant_eval _ _ _ (by decide)]
  change 2^(Nat.clog 2 (nQuery.eval src.tape 0+1)+1)-1 = _
  rw [nEval,← ShorCountingReadout.height,← ShorCountingReadout.nodes_formula,Nat.add_sub_cancel]

private theorem addressFit (src : Source) : 3*clauseRows src.paddedWidth ≤ (src.tape.length+2)^6 := by
  let B := src.tape.length+2
  let w := src.paddedWidth
  have len := src.tape_length
  have b : 2 ≤ B := by dsimp [B]; omega
  have wl : w+1 ≤ 2*B := by unfold w Source.paddedWidth B; omega
  have localWidth : w+1 ≤ B^2 := wl.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ b)
  have three : 3 ≤ B^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left b _)
  change 3*((w+1)*w) ≤ _
  exact (Nat.mul_le_mul three (Nat.mul_le_mul localWidth ((Nat.le_succ w).trans localWidth))).trans_eq (by ring)

private theorem fieldEval (src : Source) (r j : ℕ) (hr : r < clauseRows src.paddedWidth) (hj : j < 3) :
    field.eval src.tape (r*3+j) = if j = 0 then 3 else if j = 1 then rootAddress src.paddedWidth r
      else clauseAddress src.paddedWidth r := by
  let i := r*3+j
  let t := src.tape
  have ad : address.eval t i = i := Nat.mod_eq_of_lt
    ((show r*3+j < 3*clauseRows src.paddedWidth from by omega).trans_le (addressFit src))
  have const (k : ℕ) (h : k < 32) : (smallConstant k).eval t i = k := smallConstant_eval _ _ _ h
  have rr : row.eval t i = r := by
    change address.eval t i / (smallConstant 3).eval t i = r
    rw [ad,const 3 (by decide)]
    dsimp [i]
    omega
  have ss : slot.eval t i = j := by
    change address.eval t i % (smallConstant 3).eval t i = j
    rw [ad,const 3 (by decide)]
    dsimp [i]
    omega
  have rv : root.eval t i = rootAddress src.paddedWidth r := by
    change base.eval t i+gather.eval t i+work.eval t i*row.eval t i+
      (work.eval t i-(smallConstant 1).eval t i) = _
    rw [baseEval,gatherEval,workEval,rr,const 1 (by decide)]
    rfl
  have fv : flag.eval t i = clauseAddress src.paddedWidth r := by
    change base.eval t i+row.eval t i = _
    rw [baseEval,rr]
    rfl
  change Arith.less.eval (slot.eval t i) ((smallConstant 1).eval t i)*(smallConstant 3).eval t i+
    (Arith.less.eval (slot.eval t i) ((smallConstant 2).eval t i)-
      Arith.less.eval (slot.eval t i) ((smallConstant 1).eval t i))*root.eval t i+
    ((smallConstant 1).eval t i-Arith.less.eval (slot.eval t i) ((smallConstant 2).eval t i))*flag.eval t i = _
  rw [ss,rv,fv,const 1 (by decide),const 2 (by decide),const 3 (by decide)]
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> simp [Arith.eval]

private theorem split_triples {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.range (n*3)).flatMap f = (List.range n).flatMap (fun i => f (i*3) ++ f (i*3+1) ++ f (i*3+2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : List.range (n*3+3) = List.range (n*3) ++ [n*3,n*3+1,n*3+2] := by
      rw [List.range_add,show List.range 3 = [0,1,2] by decide]
      simp
    rw [Nat.succ_mul,step,List.flatMap_append,ih]
    simp [show List.range (n+1) = List.range n ++ [n] from List.range_succ,List.append_assoc]

@[no_expose] def emitRootCopy : Transducer :=
  (emitUnary frameWidthQuery).append ((emitUnary (smallConstant 1)).append
    ((emitUnary count).append (unaryBank (.arithAt .mul count (smallConstant 3)) field)))

theorem emitRootCopy_output (src : Source) :
    emitRootCopy.output src.tape = Input.ofList (rootCopyCode src.paddedWidth).bits := by
  let w := src.paddedWidth
  have total : (.arithAt .mul count (smallConstant 3) : Query).eval src.tape 0 = clauseRows w*3 := by
    change count.eval src.tape 0 * (smallConstant 3).eval src.tape 0 = _
    rw [countEval,smallConstant_eval _ _ _ (by decide)]
  rw [emitRootCopy,Transducer.append_output,Transducer.append_output,Transducer.append_output,
    emitUnary_output,emitUnary_output,emitUnary_output,frameWidthQuery_eval,countEval,unaryBank_output,
    smallConstant_eval _ _ _ (by decide),total,Input.append_ofList,Input.append_ofList,Input.append_ofList]
  simp only [rootCopyCode,bits,putList,List.length_singleton,List.length_map,List.length_range,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map]
  congr 1
  congr 1
  congr 1
  congr 1
  rw [split_triples]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  rw [show r*3 = r*3+0 from rfl,fieldEval src r 0 (List.mem_range.mp hr) (by decide),
    fieldEval src r 1 (List.mem_range.mp hr) (by decide),fieldEval src r 2 (List.mem_range.mp hr) (by decide)]
  rfl

/-- The root wire agrees with the checked postorder numbering of the actual AND tree. -/
theorem rootAddress_numbered (w : ℕ) (r : Fin (clauseRows w)) :
    rootAddress w r.val = scatterWidth w+flagWidth w+
      (finProdFinEquiv (r,ShorCountingReadout.workChart w (ShorCountingReadout.tree w).root)).val := by
  change rootAddress w r.val = scatterWidth w+flagWidth w+
    ((ShorCountingReadout.workChart w (ShorCountingReadout.tree w).root).val+rowNodes w*r.val)
  have nav : (ShorCountingReadout.workChart w (ShorCountingReadout.tree w).root).val = rowNodes w-1 :=
    ShorCountingReadout.numbered_root (ShorCountingReadout.paddedLabel w) (ShorCountingReadout.height w) 0
  rw [nav,rootAddress]
  omega

private theorem positiveNodes (w : ℕ) : 0 < rowNodes w := by
  change 0 < ShorCountingReadout.nodes (ShorCountingReadout.height w)
  cases ShorCountingReadout.height w <;> simp [ShorCountingReadout.nodes]

def rootWire (w : ℕ) (r : Fin (clauseRows w)) : Fin (frameWidth w) :=
  ⟨rootAddress w r.val,by
    have h := Nat.mul_le_mul_left (rowNodes w) r.isLt
    have pos := positiveNodes w
    rw [Nat.mul_succ] at h
    change scatterWidth w+flagWidth w+rowNodes w*r.val+(rowNodes w-1) <
      scatterWidth w+flagWidth w+clauseRows w*rowNodes w
    rw [Nat.mul_comm (clauseRows w)]
    omega⟩

def clauseWire (w : ℕ) (r : Fin (clauseRows w)) : Fin (frameWidth w) :=
  ⟨clauseAddress w r.val,by
    have h := r.isLt
    change scatterWidth w+r.val < scatterWidth w+(clauseRows w+gatherWires w+(w+1))+rowBankWidth w
    omega⟩

private theorem rootWire_injective (w : ℕ) : Function.Injective (rootWire w) := by
  intro a b h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change scatterWidth w+flagWidth w+rowNodes w*a.val+(rowNodes w-1) =
    scatterWidth w+flagWidth w+rowNodes w*b.val+(rowNodes w-1) at eq
  exact Nat.eq_of_mul_eq_mul_left (positiveNodes w) (by omega)

private theorem clauseWire_injective (w : ℕ) : Function.Injective (clauseWire w) := by
  intro a b h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change scatterWidth w+a.val = scatterWidth w+b.val at eq
  omega

private theorem root_clause_disjoint (w : ℕ) (a b : Fin (clauseRows w)) : rootWire w a ≠ clauseWire w b := by
  intro eq
  have value := congrArg Fin.val eq
  have bound := b.isLt
  change scatterWidth w+(clauseRows w+gatherWires w+(w+1))+rowNodes w*a.val+(rowNodes w-1) =
    scatterWidth w+b.val at value
  omega

private def rootGate (w : ℕ) (r : Fin (clauseRows w)) : Gate (Fin (frameWidth w)) :=
  .cnot (rootWire w r) (clauseWire w r) (root_clause_disjoint w r r)

/-- All controls and targets are distinct across rows, so the root copies take one clock. -/
@[no_expose] def rootCopyLayer (w : ℕ) : Layer (Fin (frameWidth w)) :=
  ⟨(List.finRange (clauseRows w)).map (rootGate w), by
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro a b h
    have ra := (rootWire_injective w).ne h
    have rb := (clauseWire_injective w).ne h
    simp [rootGate,Gate.support,ra.symm,rb.symm,root_clause_disjoint,(root_clause_disjoint w a b).symm]⟩

theorem rootCopyCode_encode (w : ℕ) : rootCopyCode w = encode [rootCopyLayer w] := by
  have ids : (List.finRange (clauseRows w)).map Fin.val = List.range (clauseRows w) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_range]
  unfold rootCopyCode encode
  rw [← ids]
  simp only [rootCopyLayer,List.map_cons,List.map_nil,List.map_map]
  rfl

theorem emitRootCopy_read (src : Source) :
    read (emitRootCopy.output src.tape).toList = some ⟨frameWidth src.paddedWidth,[rootCopyLayer src.paddedWidth]⟩ := by
  rw [emitRootCopy_output,Input.toList_ofList,rootCopyCode_encode,read_encode_bits]

@[no_expose] def rootCopyWord (w : ℕ) (x : Fin (frameWidth w) → Bool) : Fin (frameWidth w) → Bool :=
  frames ((List.finRange (clauseRows w)).map (rootGate w)) x

private theorem frames_untouched (w : ℕ) (rs : List (Fin (clauseRows w))) (x : Fin (frameWidth w) → Bool)
    (j : Fin (frameWidth w)) (off : ∀ r ∈ rs, j ≠ clauseWire w r) :
    frames (rs.map (rootGate w)) x j = x j := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,frames,rootGate,Gate.frame,flipTargets,Finset.mem_singleton,
      ite_eq_right (off r List.mem_cons_self)]
    exact ih fun q hq => off q (List.mem_cons_of_mem _ hq)

/-- Every bit outside the flag bank is preserved, including all tree controls. -/
theorem rootCopyWord_untouched (w : ℕ) (x : Fin (frameWidth w) → Bool) (j : Fin (frameWidth w))
    (off : ∀ r, j ≠ clauseWire w r) : rootCopyWord w x j = x j := by
  rw [rootCopyWord]
  exact frames_untouched w _ _ _ (fun r _ => off r)

private theorem frames_flag (w : ℕ) (rs : List (Fin (clauseRows w))) (nd : rs.Nodup)
    (x : Fin (frameWidth w) → Bool) (j : Fin (clauseRows w)) :
    frames (rs.map (rootGate w)) x (clauseWire w j) =
      if j ∈ rs then xor (x (clauseWire w j)) (x (rootWire w j)) else x (clauseWire w j) := by
  induction rs with
  | nil => simp [frames]
  | cons a rs ih =>
    by_cases eq : j = a
    · subst j
      have miss := (List.nodup_cons.mp nd).1
      have rootFixed := frames_untouched w rs x (rootWire w a) (fun r _ => root_clause_disjoint w a r)
      have flagFixed := ih (List.nodup_cons.mp nd).2
      simp only [List.map_cons,frames,rootGate,Gate.frame,flipTargets,Finset.mem_singleton,ite_true,
        List.mem_cons_self,flagFixed,ite_eq_right miss,rootFixed]
    · have ne := (clauseWire_injective w).ne eq
      simpa only [List.map_cons,frames,rootGate,Gate.frame,flipTargets,Finset.mem_singleton,ne,ite_false,
        List.mem_cons,eq,false_or] using ih (List.nodup_cons.mp nd).2

theorem rootCopyWord_clause (w : ℕ) (x : Fin (frameWidth w) → Bool) (j : Fin (clauseRows w)) :
    rootCopyWord w x (clauseWire w j) = xor (x (clauseWire w j)) (x (rootWire w j)) := by
  rw [rootCopyWord,frames_flag w _ (List.nodup_finRange _)]
  simp

/-- The emitted clock XORs each retained tree root into its flag with phase one
on arbitrary kets, including entanglement between rows. -/
theorem rootCopyLayer_exact (w : ℕ) (ψ : Ket (Fin (frameWidth w))) :
    run [rootCopyLayer w] ψ = ψ ∘ rootCopyWord w := by
  have one (rs : List (Fin (clauseRows w))) (x : Fin (frameWidth w) → Bool) :
      weights (rs.map (rootGate w)) x = 1 := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [weights,rootGate,Gate.weight,ih]
  funext x
  rw [run_singleton]
  change sweep ((List.finRange (clauseRows w)).map (rootGate w)) ψ x =
    ψ (frames ((List.finRange (clauseRows w)).map (rootGate w)) x)
  rw [sweep_frames _ (by simp [rootGate,Gate.classical]),one,one_mul]

theorem rootCopyCode_gates (w : ℕ) : ((rootCopyCode w).clocks.map List.length).sum = clauseRows w := by
  simp [rootCopyCode]

theorem emitRootCopy_workspace : ∃ C, ∀ n, emitRootCopy.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitRootCopy.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
