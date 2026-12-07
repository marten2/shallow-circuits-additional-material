module

public import DepthReduction.Uniform.ShorIntervalLeafQuery
public import DepthReduction.Uniform.ShorIntervalRootCopyEmit

/-! # Source-driven loading and unloading of numbered interval-tree literals -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorWideCorrectionTape
open ShorProductCandidateTape ShorProductCoefficientStream
open TerminalSource TerminalScatterEmit

abbrev treePrefix (w : ℕ) := scatterWidth w+flagWidth w

private theorem rowNodes_pos (w : ℕ) : 0 < rowNodes w := by
  change 0 < ShorCountingReadout.nodes (ShorCountingReadout.height w)
  cases ShorCountingReadout.height w <;> simp [ShorCountingReadout.nodes]

private def rowOf (w : ℕ) (j : Fin (rowBankWidth w)) : Fin (clauseRows w) :=
  ⟨j.val / rowNodes w, (Nat.div_lt_iff_lt_mul (rowNodes_pos w)).mpr j.isLt⟩

def literalControl (w : ℕ) (r : Fin (clauseRows w)) (k : Fin (w+1)) : Fin (treePrefix w) :=
  ⟨railWires w+r.val*(w+1)+k.val,by
    have bound := Nat.mul_le_mul_right (w+1) r.isLt
    have port := k.isLt
    rw [Nat.succ_mul] at bound
    change railWires w+r.val*(w+1)+k.val < railWires w+clauseRows w*(w+1)+flagWidth w
    omega⟩

/-- Internal work wires have no origin. Leaf work wires point into their own
literal row, using the very same repeated input zero as the checked tree. -/
@[no_expose] def treeLeafOrigin (w : ℕ) (j : Fin (rowBankWidth w)) : Option (Fin (treePrefix w)) :=
  (ShorCountingReadout.leafOfWire (ShorCountingReadout.height w) 0 (j.val % rowNodes w)).map
    (fun k => literalControl w (rowOf w j) (ShorCountingReadout.paddedLabel w k))

/-- The numerical scatter agrees with each checked native tree's origin chart. -/
theorem treeLeafOrigin_numbered (w : ℕ) (r : Fin (clauseRows w)) (q : (ShorCountingReadout.tree w).Wires) :
    treeLeafOrigin w (finProdFinEquiv (r,ShorCountingReadout.workChart w q)) =
      ((ShorCountingReadout.tree w).origin q).map (literalControl w r) := by
  let u := ShorCountingReadout.workChart w q
  let j : Fin (rowBankWidth w) := finProdFinEquiv (r,u)
  have val : j.val = u.val+rowNodes w*r.val := rfl
  have rem : j.val % rowNodes w = u.val := by
    rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt]
  have divisor : rowOf w j = r := by
    apply Fin.ext
    change j.val / rowNodes w = r.val
    rw [val,Nat.add_mul_div_left _ _ (rowNodes_pos w),Nat.div_eq_of_lt u.isLt,Nat.zero_add]
  have origin := ShorCountingReadout.numbered_origin (ShorCountingReadout.paddedLabel w)
    (ShorCountingReadout.height w) 0 q
  change (ShorCountingReadout.tree w).origin q =
    (ShorCountingReadout.leafOfWire (ShorCountingReadout.height w) 0 u.val).map
      (ShorCountingReadout.paddedLabel w) at origin
  change treeLeafOrigin w j = _
  rw [treeLeafOrigin,rem,divisor,origin,Option.map_map,Function.comp_def]

private def wQuery : Query := .reindex paddedModulus.lengthQuery (smallConstant 0)
private def side : Query := .arithAt .add wQuery (smallConstant 1)
private def rows : Query := .arithAt .mul side wQuery
private def twiceLeaves : Query := .reindex
  (.pullback rowCountPower wQuery (blankLength wQuery).bitQuery) (smallConstant 0)
private def leaves : Query := .arithAt .div twiceLeaves (smallConstant 2)
private def rowSize : Query := .arithAt .sub twiceLeaves (smallConstant 1)
private def treeBank : Query := .arithAt .mul rows rowSize
private def treeStart : Query := .arithAt .sub (.reindex frameWidthQuery (smallConstant 0)) treeBank
private def address : Query := .counter ⟨0,5,.set 0 .position⟩
private def row : Query := .arithAt .div address rowSize
private def localNode : Query := .arithAt .mod address rowSize
private def leaf : Query := .reindex (.pullback postorderLeaf leaves (blankLength leaves).bitQuery) localNode
private def hasOrigin : Query := .arithAt .less (smallConstant 0) leaf
private def label : Query := .arithAt .mul (.arithAt .less leaf (.arithAt .add side (smallConstant 1)))
  (.arithAt .sub leaf (smallConstant 1))
private def originField : Query := .arithAt .mul hasOrigin (.arithAt .add
  (.arithAt .add (.arithAt .add railWidthQuery (.arithAt .mul row side)) label) (smallConstant 1))

private theorem wQuery_eval (src : Source) (i : ℕ) : wQuery.eval src.tape i = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),h]

private theorem side_eval (src : Source) (i : ℕ) : side.eval src.tape i = src.paddedWidth+1 := by
  change wQuery.eval src.tape i + (smallConstant 1).eval src.tape i = _
  rw [wQuery_eval,smallConstant_eval _ _ _ (by decide)]

private theorem rows_eval (src : Source) (i : ℕ) : rows.eval src.tape i = clauseRows src.paddedWidth := by
  change side.eval src.tape i * wQuery.eval src.tape i = _
  rw [side_eval,wQuery_eval]

private theorem twiceLeaves_eval (src : Source) (i : ℕ) :
    twiceLeaves.eval src.tape i = 2^(ShorCountingReadout.height src.paddedWidth+1) := by
  change rowCountPower.eval ((blankLength wQuery).output src.tape) ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),rowCountPower_eval]
  change 2^(Nat.clog 2 (wQuery.eval src.tape 0+1)+1) = _
  rw [wQuery_eval]
  rfl

private theorem leaves_eval (src : Source) (i : ℕ) : leaves.eval src.tape i = 2^ShorCountingReadout.height src.paddedWidth := by
  change twiceLeaves.eval src.tape i / (smallConstant 2).eval src.tape i = _
  rw [twiceLeaves_eval,smallConstant_eval _ _ _ (by decide),pow_succ]
  simp

private theorem rowSize_eval (src : Source) (i : ℕ) : rowSize.eval src.tape i = rowNodes src.paddedWidth := by
  change twiceLeaves.eval src.tape i - (smallConstant 1).eval src.tape i = _
  rw [twiceLeaves_eval,smallConstant_eval _ _ _ (by decide),← ShorCountingReadout.nodes_formula]
  simp

private theorem treeBank_eval (src : Source) (i : ℕ) : treeBank.eval src.tape i = rowBankWidth src.paddedWidth := by
  change rows.eval src.tape i * rowSize.eval src.tape i = _
  rw [rows_eval,rowSize_eval]

private theorem treeStart_eval (src : Source) (i : ℕ) : treeStart.eval src.tape i = treePrefix src.paddedWidth := by
  change frameWidthQuery.eval src.tape ((smallConstant 0).eval src.tape i) - treeBank.eval src.tape i = _
  rw [smallConstant_eval _ _ _ (by decide),frameWidthQuery_eval,treeBank_eval]
  exact Nat.add_sub_cancel _ _

private theorem address_fit (src : Source) : rowBankWidth src.paddedWidth ≤ (src.tape.length+2)^6 := by
  let B := src.tape.length+2
  let w := src.paddedWidth
  have len := src.tape_length
  have b : 2 ≤ B := by dsimp [B]; omega
  have wl : w+1 ≤ 2*B := by unfold w Source.paddedWidth B; omega
  have localWidth : w+1 ≤ B^2 := wl.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ b)
  have size := ShorCountingReadout.program_width w
  simp only [Exact.SmallArithmetic.Logical,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at size
  change w+1+1+rowNodes w ≤ 5*(w+1) at size
  have nb : rowNodes w ≤ 4*B^2 := by omega
  have nb' : rowNodes w ≤ B^3 := by
    have four : 4 ≤ B := by rw [show B = src.tape.length+2 from rfl,len]; omega
    exact nb.trans ((Nat.mul_le_mul_right (B^2) four).trans_eq (by ring))
  have rowSmall : clauseRows w ≤ (2*B)*(2*B) := Nat.mul_le_mul wl ((Nat.le_succ w).trans wl)
  have total := Nat.mul_le_mul rowSmall nb'
  change clauseRows w * rowNodes w ≤ _
  have four : 4 ≤ B := by rw [show B = src.tape.length+2 from rfl,len]; omega
  exact total.trans (((show (2*B)*(2*B)*B^3 = 4*B^5 from by ring).le.trans
    ((Nat.mul_le_mul_right (B^5) four).trans_eq (by ring))))

private theorem leaf_eval (src : Source) (j : Fin (rowBankWidth src.paddedWidth)) :
    leaf.eval src.tape j.val =
      (ShorCountingReadout.leafOfWire (ShorCountingReadout.height src.paddedWidth) 0
        (j.val % rowNodes src.paddedWidth)).elim 0 (·+1) := by
  let w := src.paddedWidth
  have addr : address.eval src.tape j.val = j.val := Nat.mod_eq_of_lt (j.isLt.trans_le (address_fit src))
  have idx : localNode.eval src.tape j.val = j.val % rowNodes w := by
    change address.eval src.tape j.val % rowSize.eval src.tape j.val = _
    rw [addr,rowSize_eval]
  change postorderLeaf.eval ((blankLength leaves).output src.tape) (localNode.eval src.tape j.val) = _
  rw [idx]
  apply postorderLeaf_eval
  · exact leaves_eval src 0
  · exact Nat.mod_lt _ (rowNodes_pos w)

private theorem originField_eval (src : Source) (j : Fin (rowBankWidth src.paddedWidth)) :
    originField.eval src.tape j.val = (treeLeafOrigin src.paddedWidth j).elim 0 (fun k => k.val+1) := by
  let w := src.paddedWidth
  let t := src.tape
  have addr : address.eval t j.val = j.val := Nat.mod_eq_of_lt (j.isLt.trans_le (address_fit src))
  have rr : row.eval t j.val = (rowOf w j).val := by
    change address.eval t j.val / rowSize.eval t j.val = _
    rw [addr,rowSize_eval]
    rfl
  have tag := leaf_eval src j
  have const (k : ℕ) (h : k < 32) : (smallConstant k).eval t j.val = k := smallConstant_eval _ _ _ h
  change (if (smallConstant 0).eval t j.val < leaf.eval t j.val then 1 else 0)*
    (railWidthQuery.eval t j.val + row.eval t j.val*side.eval t j.val+
      (if leaf.eval t j.val < side.eval t j.val+(smallConstant 1).eval t j.val then 1 else 0)*
        (leaf.eval t j.val-(smallConstant 1).eval t j.val)+(smallConstant 1).eval t j.val) = _
  rw [rr,side_eval,railWidthQuery_eval,const 0 (by decide),const 1 (by decide),tag]
  cases h : ShorCountingReadout.leafOfWire (ShorCountingReadout.height w) 0 (j.val%rowNodes w) with
  | none => simp [treeLeafOrigin,h,w]
  | some a =>
    change (if 0 < a+1 then 1 else 0)*(railWires w+(rowOf w j).val*(w+1)+
      (if a+1 < w+1+1 then 1 else 0)*(a+1-1)+1) = _
    have opt : treeLeafOrigin w j = some (literalControl w (rowOf w j) (ShorCountingReadout.paddedLabel w a)) := by
      simp [treeLeafOrigin,h]
    rw [opt]
    by_cases live : a < w+1
    · have fit : a+1 < w+1+1 := by omega
      simp [fit,ShorCountingReadout.paddedLabel,live,literalControl]
    · have off : ¬a+1 < w+1+1 := by omega
      simp [off,ShorCountingReadout.paddedLabel,live,literalControl]

@[no_expose] def treeOriginTape : Transducer :=
  (emitUnary treeStart).append ((emitUnary treeBank).append (unaryBank treeBank originField))

theorem treeOriginTape_output (src : Source) :
    treeOriginTape.output src.tape = originTape (treePrefix src.paddedWidth)
      (originRecords (treeLeafOrigin src.paddedWidth)) := by
  have len : (originRecords (treeLeafOrigin src.paddedWidth)).length = rowBankWidth src.paddedWidth := by
    simp [originRecords]
  have values : (List.range (rowBankWidth src.paddedWidth)).map (originField.eval src.tape) =
      originRecords (treeLeafOrigin src.paddedWidth) := by
    apply List.ext_getElem (by simp [len])
    intro j hleft hright
    have hj : j < rowBankWidth src.paddedWidth := by simpa using hleft
    simp only [List.getElem_map,List.getElem_range,originRecords,List.getElem_ofFn]
    exact originField_eval src ⟨j,hj⟩
  rw [treeOriginTape,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    unaryBank_output,treeStart_eval,treeBank_eval,Input.append_ofList,Input.append_ofList]
  simp only [originTape,putList,len]
  rw [← values,List.flatMap_map]

def treeLoadLayer (w : ℕ) : Layer (Fin (frameWidth w)) :=
  (generatedLayer (treeLeafOrigin w)).rename finSumFinEquiv.toEmbedding

/-- Replay the same native clock for scratch unloading. -/
@[no_expose] def emitTreeLoad : Transducer :=
  (emitUnary frameWidthQuery).append ((emitUnary (smallConstant 1)).append (rowSerializer.comp treeOriginTape))

theorem emitTreeLoad_output (src : Source) :
    emitTreeLoad.output src.tape = Input.ofList (encode [treeLoadLayer src.paddedWidth]).bits := by
  rw [emitTreeLoad,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    Transducer.comp_output,treeOriginTape_output,rowSerializer_output,Input.append_ofList,Input.append_ofList,
    frameWidthQuery_eval,smallConstant_eval _ _ _ (by decide),scatterRows_eq_boundary]
  simp only [CircuitCode.bits,encode,List.map_cons,List.map_nil,putList,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show (treeLoadLayer src.paddedWidth).gates.map GateCode.encode =
    TerminalCompose.scatterRow (treePrefix src.paddedWidth) (originRecords (treeLeafOrigin src.paddedWidth))
      from TerminalCompose.scatterRow_encode (treeLeafOrigin src.paddedWidth)]

theorem emitTreeLoad_read (src : Source) : read (emitTreeLoad.output src.tape).toList =
    some ⟨frameWidth src.paddedWidth,[treeLoadLayer src.paddedWidth]⟩ := by
  rw [emitTreeLoad_output,Input.toList_ofList,read_encode_bits]

/-- Exact arbitrary-ket action on the entire native frame. -/
theorem treeLoad_exact (w : ℕ) (ψ : Ket (Fin (treePrefix w) ⊕ Fin (rowBankWidth w))) :
    run [treeLoadLayer w] (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (ψ ∘ Scatter.copyWord (treeLeafOrigin w)) := by
  rw [treeLoadLayer,← List.map_singleton,rename_run,generatedLayer_action]
  congr 1
  funext y
  rw [run_singleton,Scatter.layer_act]
  rfl

theorem treeLoad_twice (w : ℕ) (ψ : Ket (Fin (frameWidth w))) :
    run [treeLoadLayer w,treeLoadLayer w] ψ = ψ := by
  let e : Fin (treePrefix w) ⊕ Fin (rowBankWidth w) ≃ Fin (frameWidth w) := finSumFinEquiv
  have chart : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    simp [relabel,Function.comp_def]
  rw [← chart]
  change run [treeLoadLayer w] (run [treeLoadLayer w] (relabel e (relabel e.symm ψ))) = _
  rw [treeLoad_exact,treeLoad_exact]
  congr 1
  funext x
  simp only [Function.comp_apply,Scatter.copy_twice]

theorem emitTreeLoad_workspace : ∃ C, ∀ n, emitTreeLoad.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitTreeLoad.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
