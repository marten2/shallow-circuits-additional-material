module

public import DepthReduction.Uniform.ShorProductReciprocalNormalization
public import DepthReduction.Uniform.ShorProductBitSource

/-! # Virtual factors for the reciprocal powers

A request for exponent j materializes the shape of j copies of the
normalized reciprocal gap on a virtual tape. The existing product
query then reads a specified bit of the power.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductReciprocalRows

open CircuitCode SerializedScan ShorPowerTape ShorWideArithmetic ShorProductCandidateTape
open ShorProductTrialSource ShorProductExtensionPacking ShorProductBitSource
open ShorProductReciprocalNormalization ShorProductCoefficientStream

private def one : Query := smallConstant 1
private def zero : Query := smallConstant 0

@[no_expose] def indexedUnary (k : ℕ) (q : Query) : Transducer :=
  let l := Query.arithAt .add q one
  ⟨l, .arithAt .less (packedOffset k l.outputDegree) (.reindex q (packedRequest k l.outputDegree))⟩

theorem indexedUnary_output (k : ℕ) (q : Query) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^k) :
    indexedOutput k (indexedUnary k q) t r = Input.ofList (putNat (q.eval t r)) := by
  let a := indexedOutput k (indexedUnary k q) t r
  let b := Input.ofList (putNat (q.eval t r))
  let l := Query.arithAt .add q one
  let d := l.outputDegree
  have len : a.length = q.eval t r+1 := by
    change q.eval t (r%(t.length+2)^k) + one.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt fit,show one.eval t r = 1 from smallConstant_eval _ _ _ (by decide)]
  have bl : b.length = q.eval t r+1 := by simp [b,Input.ofList,putNat]
  apply Input.eq_of_read (len.trans bl.symm)
  intro i
  by_cases hi : i < b.length
  · have ai : i < a.length := by rwa [len, ← bl]
    have iFit : i < (t.length+2)^d := ai.trans (l.eval_lt t _)
    obtain ⟨req,off⟩ := packedSplit_eval k d t r i fit iFit
    rw [Input.read,dite_eq_left ai]
    change ((if (packedOffset k d).eval t (Query.requestAddress k d t.length r i) <
      q.eval t ((packedRequest k d).eval t (Query.requestAddress k d t.length r i))
      then 1 else 0 : ℕ)).testBit 0 = b.read i
    rw [show Query.requestAddress k d t.length r i = addressOf t d r i by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit],req,off]
    have h : i ≤ q.eval t r := by omega
    have read : b.read i = decide (i < q.eval t r) := by
      simpa [b] using read_unary_field [] [] (q.eval t r) i h
    rw [read]
    split <;> simp_all
  · rw [Input.read,dite_eq_right (by rwa [len,← bl]),Input.read,dite_eq_right hi]

@[no_expose] def indexedAppend (k : ℕ) (a b : Transducer) : Transducer :=
  let l := Query.arithAt .add a.lengthQuery b.lengthQuery
  let req := packedRequest k l.outputDegree
  let off := packedOffset k l.outputDegree
  let left := Query.reindex a.lengthQuery req
  let takeLeft := Query.arithAt .less off left
  let posA := packAddress a.lengthQuery.outputDegree req off
  let posB := packAddress b.lengthQuery.outputDegree req (.arithAt .sub off left)
  ⟨l, .arithAt .add (.arithAt .mul takeLeft (.reindex a.bitQuery posA))
    (.arithAt .mul (.arithAt .sub one takeLeft) (.reindex b.bitQuery posB))⟩

theorem indexedAppend_output (k : ℕ) (a b : Transducer) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^k) :
    indexedOutput k (indexedAppend k a b) t r =
      (indexedOutput k a t r).append (indexedOutput k b t r) := by
  let l := Query.arithAt .add a.lengthQuery b.lengthQuery
  let d := l.outputDegree
  let req := packedRequest k d
  let off := packedOffset k d
  let A := indexedOutput k a t r
  let B := indexedOutput k b t r
  let C := indexedOutput k (indexedAppend k a b) t r
  have len : C.length = A.length+B.length := rfl
  apply Input.eq_of_read len
  intro i
  by_cases bound : i < C.length
  · have iFit : i < (t.length+2)^d := bound.trans (l.eval_lt t _)
    obtain ⟨reqValue,offValue⟩ := packedSplit_eval k d t r i fit iFit
    let p := addressOf t d r i
    have addr : Query.requestAddress k d t.length r i = p := by
      simp [p,Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit]
    have al : a.lengthQuery.eval t r = A.length := by
      change a.lengthQuery.eval t r = a.lengthQuery.eval t (r%(t.length+2)^k)
      rw [Nat.mod_eq_of_lt fit]
    let valA := a.bitQuery.eval t (addressOf t a.lengthQuery.outputDegree r i)
    let valB := b.bitQuery.eval t (addressOf t b.lengthQuery.outputDegree r (i-A.length))
    rw [Input.read,dite_eq_left bound,Input.read_append]
    change (((if off.eval t (Query.requestAddress k d t.length r i) <
        a.lengthQuery.eval t (req.eval t (Query.requestAddress k d t.length r i)) then 1 else 0 : ℕ) *
      a.bitQuery.eval t ((packAddress a.lengthQuery.outputDegree req off).eval t
        (Query.requestAddress k d t.length r i)) +
      (one.eval t (Query.requestAddress k d t.length r i) -
        (if off.eval t (Query.requestAddress k d t.length r i) <
          a.lengthQuery.eval t (req.eval t (Query.requestAddress k d t.length r i)) then 1 else 0)) *
      b.bitQuery.eval t ((packAddress b.lengthQuery.outputDegree req
        (.arithAt .sub off (.reindex a.lengthQuery req))).eval t
        (Query.requestAddress k d t.length r i)))).testBit 0 = _
    rw [addr,packAddress_eval,packAddress_eval]
    change (((if off.eval t p < a.lengthQuery.eval t (req.eval t p) then 1 else 0 : ℕ)*
      a.bitQuery.eval t (addressOf t a.lengthQuery.outputDegree (req.eval t p) (off.eval t p)) +
      (one.eval t p-(if off.eval t p < a.lengthQuery.eval t (req.eval t p) then 1 else 0))*
      b.bitQuery.eval t (addressOf t b.lengthQuery.outputDegree (req.eval t p)
        (off.eval t p-a.lengthQuery.eval t (req.eval t p))))).testBit 0 = _
    rw [show req.eval t p = r from reqValue,show off.eval t p = i from offValue,al,
      show one.eval t p = 1 from smallConstant_eval _ _ _ (by decide)]
    change _ = if i < A.length then A.read i else B.read (i-A.length)
    by_cases first : i < A.length
    · simp only [ite_eq_left first,Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      rw [Input.read,dite_eq_left first]
      change valA.testBit 0 = (a.bitQuery.eval t
        (Query.requestAddress k a.lengthQuery.outputDegree t.length r i)).testBit 0
      simp [valA,addressOf,Query.requestAddress,Nat.mod_eq_of_lt fit]
    · have second : i-A.length < B.length := by omega
      simp only [ite_eq_right first,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add]
      rw [Input.read,dite_eq_left second]
      change valB.testBit 0 = (b.bitQuery.eval t (Query.requestAddress k b.lengthQuery.outputDegree
        t.length r (i-A.length))).testBit 0
      simp [valB,addressOf,Query.requestAddress,Nat.mod_eq_of_lt fit]
  · have out : ¬i < (A.append B).length := by
      change ¬i < A.length+B.length
      rwa [← len]
    rw [Input.read,dite_eq_right bound,Input.read,dite_eq_right out]

private def exponentQuery : Query := .counter ⟨0,2,.set 0 .position⟩

private theorem exponentQuery_eval (t : Input) (j : ℕ) (fit : j < (t.length+2)^2) :
    exponentQuery.eval t j = j :=
  Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))

private def gapMatrixLength : Query := .arithAt .mul exponentQuery divisorWidth

private def gapMatrix : Transducer :=
  let req := packedRequest 2 gapMatrixLength.outputDegree
  let off := packedOffset 2 gapMatrixLength.outputDegree
  ⟨gapMatrixLength, .reindex gapBit (.arithAt .mod off (.reindex divisorWidth req))⟩

private def divisorTail : Transducer := reindexTape 2 divisorTape zero

private def divisorTrailer : Transducer :=
  indexedAppend 2 (indexedUnary 2 divisorWidth) divisorTail

/-- The operand tape for computing the requested power of the gap.
Every factor row is generated from a binary divisor bit query. -/
@[no_expose] def gapOperands : Transducer :=
  indexedAppend 2 (indexedUnary 2 exponentQuery)
    (indexedAppend 2 (indexedUnary 2 divisorWidth) (indexedAppend 2 gapMatrix divisorTrailer))

private theorem gapMatrix_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (j : ℕ) (fit : j < ((operandTape factors divisor).length+2)^2) (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let g := reciprocalBase divisor.toNat-divisor.toNat
    let G := BitVec.ofNat b g
    indexedOutput 2 gapMatrix t j =
      Input.ofList (List.ofFn (fun v : Fin (j*b) => G.getLsbD (v.val%b))) := by
  let t := operandTape factors divisor
  let g := reciprocalBase divisor.toNat-divisor.toNat
  let G := BitVec.ofNat b g
  let a := indexedOutput 2 gapMatrix t j
  let a' := Input.ofList (List.ofFn (fun v : Fin (j*b) => G.getLsbD (v.val%b)))
  let d := gapMatrixLength.outputDegree
  have len : a.length = j*b := by
    change exponentQuery.eval t (j%(t.length+2)^2)*divisorWidth.eval t (j%(t.length+2)^2) = _
    rw [Nat.mod_eq_of_lt fit,exponentQuery_eval t j fit,divisorWidth_eval factors divisor]
  have bl : a'.length = j*b := by simp [a',Input.ofList]
  apply Input.eq_of_read (len.trans bl.symm)
  intro i
  by_cases hi : i < j*b
  · have ai : i < a.length := by rwa [len]
    have av : i < a'.length := by rwa [bl]
    have bp : 0 < b := by by_contra h; simp [show b=0 by omega] at hi
    have iFit : i < (t.length+2)^d := ai.trans (gapMatrixLength.eval_lt t _)
    obtain ⟨req,off⟩ := packedSplit_eval 2 d t j i fit iFit
    rw [Input.read,dite_eq_left ai,Input.read,dite_eq_left av]
    change (gapBit.eval t ((packedOffset 2 d).eval t (Query.requestAddress 2 d t.length j i) %
      divisorWidth.eval t ((packedRequest 2 d).eval t (Query.requestAddress 2 d t.length j i)))).testBit 0 =
      (List.ofFn (fun v : Fin (j*b) => G.getLsbD (v.val%b)))[i]'(by simpa using hi)
    have jf : j < (t.length+2)^2 := fit
    rw [show Query.requestAddress 2 d t.length j i = addressOf t d j i by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt jf],req,off,divisorWidth_eval factors divisor,
      gapBit_eval factors divisor ⟨i%b,Nat.mod_lt i bp⟩ positive,List.getElem_ofFn]
    change g.testBit (i%b) = (BitVec.ofNat b g).getLsbD (i%b)
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.mod_lt i bp]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [bl])]

theorem gapOperands_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (j : ℕ) (fit : j < ((operandTape factors divisor).length+2)^2) (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let G := BitVec.ofNat b (reciprocalBase divisor.toNat-divisor.toNat)
    indexedOutput 2 gapOperands t j = operandTape (fun _ : Fin j => G) divisor := by
  let t := operandTape factors divisor
  let G := BitVec.ofNat b (reciprocalBase divisor.toNat-divisor.toNat)
  have tail : indexedOutput 2 divisorTail t j =
      Input.ofList (List.ofFn (fun k : Fin b => divisor.getLsbD k.val)) := by
    rw [divisorTail,reindexTape_output 2 0 divisorTape zero t j 0 fit (by simp)
      (smallConstant_eval _ _ _ (by decide))]
    simpa [indexedOutput,Transducer.output,Query.requestAddress] using divisorTape_output factors divisor
  have rows : indexedOutput 2 gapMatrix t j =
      Input.ofList (List.ofFn ((fun v : Fin j × Fin b => G.getLsbD v.2.val) ∘
        (finProdFinEquiv : (Fin j × Fin b) ≃ Fin (j*b)).symm)) := by
    rw [gapMatrix_output factors divisor j fit positive]
    congr 1
  change indexedOutput 2 gapOperands t j = operandTape (fun _ : Fin j => G) divisor
  rw [gapOperands,divisorTrailer,indexedAppend_output _ _ _ _ _ fit,
    indexedAppend_output _ _ _ _ _ fit,indexedAppend_output _ _ _ _ _ fit,
    indexedAppend_output _ _ _ _ _ fit,indexedUnary_output _ _ _ _ fit,indexedUnary_output _ _ _ _ fit,
    exponentQuery_eval t j fit,divisorWidth_eval factors divisor,rows,tail]
  simp only [Input.append_ofList,operandTape,factorTape,List.append_assoc]

private def powerPosition : Query := .counter ⟨0,4,.set 0 .position⟩

private def readWholeProduct : Query :=
  .arithAt .mul
    (.arithAt .less powerPosition (.reindex allFactors.lengthQuery zero))
    allFactors.bitQuery

private theorem readWholeProduct_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : ℕ) (fit : i < ((operandTape factors divisor).length+2)^4) :
    (readWholeProduct.eval (operandTape factors divisor) i).testBit 0 =
      (∏ j, (factors j).toNat).testBit i := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let X := ∏ j, (factors j).toNat
  let out := allFactors.output t
  have shape : out = (⟨W, fun j => X.testBit j.val⟩ : Input) := allFactors_output factors divisor
  have size : allFactors.lengthQuery.eval t 0 = W := congrArg Input.length shape
  have pos : powerPosition.eval t i = i := by
    change i%(t.length+2)^5 = i
    exact Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  change (((if powerPosition.eval t i < allFactors.lengthQuery.eval t (zero.eval t i)
    then 1 else 0 : ℕ)*allFactors.bitQuery.eval t i)).testBit 0 = X.testBit i
  rw [pos,show zero.eval t i = 0 from smallConstant_eval _ _ _ (by decide),size]
  by_cases inside : i < W
  · rw [ite_eq_left inside,Nat.one_mul]
    have read : out.read i = X.testBit i := by rw [shape]; simp [Input.read,inside]
    have outFit : i < out.length := by rw [shape]; exact inside
    rw [Input.read,dite_eq_left outFit] at read
    exact read
  · rw [ite_eq_right inside,Nat.zero_mul,Nat.zero_testBit]
    have len : (1 : ℕ) ≤ t.length := by
      have l := operandTape_length factors divisor
      change t.length = _ at l
      omega
    have bound := scaledProduct_bound factors divisor r 1 len
    rw [Nat.one_mul,selectedProduct_all] at bound
    exact (Nat.testBit_eq_false_of_lt (bound.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))).symm

def powerBitPosition (t : Input) (row col : ℕ) : ℕ := addressOf t 4 row col

private def powerColumn : Query := packedOffset 2 4

private def powerRow : Query := packedRequest 2 4

private def gapPowerWidth : Query :=
  .arithAt .add (.arithAt .mul powerRow divisorWidth) one

/-- Exact power bits of the reciprocal gap, with natural zero
padding past each term's product width. -/
@[no_expose] def gapPowerBit : Query :=
  .arithAt .mul (.arithAt .less powerColumn gapPowerWidth)
    (.pullbackIndexed 2 4 readWholeProduct gapOperands.lengthQuery gapOperands.bitQuery)

private theorem pullbackIndexed_output (k d : ℕ) (outer : Query) (m : Transducer) (t : Input)
    (p : ℕ) (fit : p < (t.length+2)^(k+d)) :
    let req := p/(t.length+2)^d
    (.pullbackIndexed k d outer m.lengthQuery m.bitQuery : Query).eval t p =
      outer.eval (indexedOutput k m t req) (p%(t.length+2)^d) := by
  let stride := (t.length+2)^d
  let req := p/stride
  have bound : req < (t.length+2)^k := by
    have hp : 0 < stride := Nat.pow_pos (by omega)
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    change p < (t.length+2)^k*(t.length+2)^d
    rwa [← Nat.pow_add]
  change outer.eval
    ⟨m.lengthQuery.eval t ((p%(t.length+2)^(k+d))/stride),
      fun i => (m.bitQuery.eval t (Query.requestAddress k m.lengthQuery.outputDegree t.length
        ((p%(t.length+2)^(k+d))/stride) i.val)).testBit 0⟩ _ = _
  simp only [Nat.mod_eq_of_lt fit]
  unfold indexedOutput
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt fit]

set_option maxHeartbeats 1000000 in
theorem gapPowerBit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (row col : ℕ) (rowFit : row < ((operandTape factors divisor).length+2)^2)
    (colFit : col < ((operandTape factors divisor).length+2)^4) (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let g := reciprocalBase divisor.toNat-divisor.toNat
    (gapPowerBit.eval t (powerBitPosition t row col)).testBit 0 = (g^row).testBit col := by
  let t := operandTape factors divisor
  let g := reciprocalBase divisor.toNat-divisor.toNat
  let G := BitVec.ofNat b g
  let p := powerBitPosition t row col
  let v := operandTape (fun _ : Fin row => G) divisor
  have e : divisor.toNat.log2+1 ≤ b := by
    have low := Nat.log2_self_le (Nat.ne_of_gt positive)
    have h := divisor.isLt
    by_contra tooLarge
    exact (not_le_of_gt h) ((Nat.pow_le_pow_right (by decide)
      (by omega : b ≤ divisor.toNat.log2)).trans low)
  have gFit : g < 2^b := by
    have base := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) e
    have pos := Nat.two_pow_pos (divisor.toNat.log2+1)
    unfold g reciprocalBase
    omega
  have vNat : G.toNat = g := by
    change (BitVec.ofNat b g).toNat = g
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt gFit]
  have prod : (∏ j : Fin row, (G : BitVec b).toNat) = g^row := by simp [vNat]
  obtain ⟨rowVal,colVal⟩ := packedSplit_eval 2 4 t row col rowFit colFit
  have width : gapPowerWidth.eval t p = row*b+1 := by
    change powerRow.eval t p * divisorWidth.eval t p + one.eval t p = _
    rw [show powerRow.eval t p = row from rowVal,divisorWidth_eval factors divisor,
      show one.eval t p = 1 from smallConstant_eval _ _ _ (by decide)]
  change (((if powerColumn.eval t p < gapPowerWidth.eval t p then 1 else 0 : ℕ)*
    (.pullbackIndexed 2 4 readWholeProduct gapOperands.lengthQuery gapOperands.bitQuery : Query).eval
      t p)).testBit 0 = _
  rw [show powerColumn.eval t p = col from colVal,width]
  by_cases inside : col < row*b+1
  · rw [ite_eq_left inside,Nat.one_mul]
    have pFit : p < (t.length+2)^6 := addressOf_bound t rowFit colFit
    have hc : p%(t.length+2)^4 = col := by
      change (row*(t.length+2)^4+col)%(t.length+2)^4 = col
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt colFit]
    have hr : p/(t.length+2)^4 = row := by
      have pos := Nat.pow_pos (show 0 < t.length+2 by omega) (n:=4)
      change (row*(t.length+2)^4+col)/(t.length+2)^4 = row
      rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt colFit,Nat.zero_add]
    rw [pullbackIndexed_output 2 4 readWholeProduct gapOperands t p pFit,hr,hc,
      gapOperands_output factors divisor row rowFit positive]
    have lv := operandTape_length (fun _ : Fin row => G) divisor
    change v.length = _ at lv
    have colVirtual : col < (v.length+2)^4 := by
      have h : v.length+2 ≤ (v.length+2)^4 := by
        simpa using Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 4)
      omega
    rw [readWholeProduct_eval (fun _ : Fin row => G) divisor col colVirtual,prod]
  · rw [ite_eq_right inside,Nat.zero_mul,Nat.zero_testBit]
    have h : g^row ≤ 2^(b*row) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left gFit.le _
    have h' : 2^(b*row) < 2^col :=
      Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_comm]; omega)
    exact (Nat.testBit_eq_false_of_lt (h.trans_lt h')).symm

end DepthReduction.Uniform.ShorProductReciprocalRows
