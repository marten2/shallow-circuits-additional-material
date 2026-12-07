module

public import DepthReduction.Uniform.ShorProductNumeratorSourceContext
public import DepthReduction.Uniform.ShorProductCoefficientObservation
public import DepthReduction.Uniform.ShorProductCoefficientBasis

/-! # Source-driven numerator and denominator coordinates

One request supplies the deleted factor, scale, target bit and odd
auxiliary modulus. The operand tape supplies the only factor data.
The indexed short context contains bounded observations, not wide
products or a table supplied to the transducer.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductNumeratorSource

open CircuitCode ShorProductCoefficientStream ShorProductCoefficientObservation
open ShorProductCoefficientBasis ShorProductNumeratorSourceContext
open ShorProductCoefficientSlice ShorProductPrimePool ShorProductExtraction ShorProductHalve
open ShorProductResidueRange ShorProductResidues ShorProductResidueBits ShorWideArithmetic
open ShorWideBatch ShorCRTParameters
open ShorProductExtensionPacking

def position (t : Input) (deleted scale bit p : ℕ) : ℕ :=
  let B := t.length+2
  ((deleted*B+scale)*B^2+bit)*B^9+p

private def constant (n : ℕ) : Query := .counter ⟨0,n,.set 0 (.const n)⟩

private theorem constant_eval (n : ℕ) (t : Input) (i : ℕ) : (constant n).eval t i = n := by
  change n%(t.length+2)^(n+1) = n
  have h : n < 2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_left (by omega) _))

private def positionQuery (d : ℕ) : Query := .counter ⟨0,d,.set 0 .position⟩

private theorem positionQuery_eval (d : ℕ) (t : Input) (i : ℕ)
    (fits : i < (t.length+2)^(d+1)) : (positionQuery d).eval t i = i :=
  Nat.mod_eq_of_lt fits

private def powerExpr : ℕ → Expr 1
  | 0 => .const 1
  | d+1 => .arith .mul (powerExpr d) (.arith .add .length (.const 2))

private theorem powerExpr_eval (d : ℕ) (t : Input) (i c : ℕ) (h : 0 < c)
    (base : t.length+2 < c) (fits : (t.length+2)^d < c) (s : Fin 1 → Fin c) :
    ((powerExpr d).eval h t i s).val = (t.length+2)^d := by
  induction d with
  | zero => change 1%c = 1; exact Nat.mod_eq_of_lt (by omega)
  | succ d ih =>
    have prev : (t.length+2)^d < c :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)).trans_lt fits
    change (((powerExpr d).eval h t i s).val*((t.length%c+2%c)%c))%c = _
    rw [ih prev,Nat.mod_eq_of_lt (show t.length < c by omega),
      Nat.mod_eq_of_lt (show 2 < c by omega),Nat.mod_eq_of_lt base,← pow_succ,Nat.mod_eq_of_lt fits]

private def basePower (d : ℕ) : Query := .counter ⟨0,d+1,.set 0 (powerExpr d)⟩

private theorem basePower_eval (d : ℕ) (t : Input) (i : ℕ) :
    (basePower d).eval t i = (t.length+2)^d := by
  let c := (t.length+2)^(d+1+1)
  have positive : 0 < c := by positivity
  have big : (t.length+2)^1 < c := Nat.pow_lt_pow_right (by omega) (by omega)
  have fits : (t.length+2)^d < c := Nat.pow_lt_pow_right (by omega) (by omega)
  exact powerExpr_eval d t i c positive (by simpa using big) fits _

private def params : Query := .arithAt .div (positionQuery 13) (basePower 9)
private def lead : Query := .arithAt .div params (basePower 2)
private def primeField : Query := .arithAt .mod (positionQuery 13) (basePower 9)
private def bitField : Query := .arithAt .mod params (basePower 2)
private def deletedField : Query := .arithAt .div lead (basePower 1)
private def scaleField : Query := .arithAt .mod lead (basePower 1)

private theorem decodePosition (t : Input) (deleted scale bit p : ℕ)
    (hd : deleted < t.length+2) (ha : scale < t.length+2)
    (hb : bit < (t.length+2)^2) (hp : p < (t.length+2)^9) :
    let request := position t deleted scale bit p
    request < (t.length+2)^13 ∧ primeField.eval t request = p ∧
      bitField.eval t request = bit ∧ deletedField.eval t request = deleted ∧ scaleField.eval t request = scale := by
  let B := t.length+2
  let req := position t deleted scale bit p
  let a := deleted*B+scale
  let b := a*B^2+bit
  have pos : 0 < B := by dsimp [B]; omega
  have A : a < B^2 := calc
    a < (deleted+1)*B := by dsimp [a]; rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left ha _
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hd
  have C : b < B^4 := calc
    b < (a+1)*B^2 := by
      rw [show (a+1)*B^2 = a*B^2+B^2 by ring]
      exact Nat.add_lt_add_left hb _
    _ ≤ _ := by rw [show B^4 = B^2*B^2 by ring]; exact Nat.mul_le_mul_right _ A
  have bound : req < B^13 := calc
    req < (b+1)*B^9 := by
      change b*B^9+p < _
      rw [show (b+1)*B^9 = b*B^9+B^9 by ring]
      exact Nat.add_lt_add_left hp _
    _ ≤ _ := by rw [show B^13=B^4*B^9 by ring]; exact Nat.mul_le_mul_right _ C
  have val := positionQuery_eval 13 t req (bound.trans_le
    (Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)))
  have hi : req/B^9 = b := by
    change (b*B^9+p)/B^9 = _
    rw [Nat.mul_comm b,Nat.mul_add_div (Nat.pow_pos pos),Nat.div_eq_of_lt hp,Nat.add_zero]
  have lo : req%B^9 = p := by
    change (b*B^9+p)%B^9 = _
    rw [Nat.mul_comm b,Nat.mul_add_mod,Nat.mod_eq_of_lt hp]
  have bh : b/B^2 = a := by
    dsimp only [b]
    rw [Nat.mul_comm a,Nat.mul_add_div (Nat.pow_pos pos),Nat.div_eq_of_lt hb,Nat.add_zero]
  have bl : b%B^2 = bit := by
    dsimp only [b]
    rw [Nat.mul_comm a,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have ah : a/B = deleted := by
    dsimp only [a]
    rw [Nat.mul_comm deleted,Nat.mul_add_div pos,Nat.div_eq_of_lt ha,Nat.add_zero]
  have al : a%B = scale := by
    dsimp only [a]
    rw [Nat.mul_comm deleted,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  refine ⟨bound,?_,?_,?_,?_⟩
  · change (positionQuery 13).eval t req%(basePower 9).eval t req = _
    rw [val,basePower_eval,lo]
  · change ((positionQuery 13).eval t req/(basePower 9).eval t req)%(basePower 2).eval t req = _
    rw [val,basePower_eval,basePower_eval,hi,bl]
  · change (((positionQuery 13).eval t req/(basePower 9).eval t req)/(basePower 2).eval t req)/(basePower 1).eval t req = _
    rw [val,basePower_eval,basePower_eval,basePower_eval,hi,bh,show B^1=B by simp,ah]
  · change (((positionQuery 13).eval t req/(basePower 9).eval t req)/(basePower 2).eval t req)%(basePower 1).eval t req = _
    rw [val,basePower_eval,basePower_eval,basePower_eval,hi,bh,show B^1=B by simp,al]

private def paddedBase : Query :=
  .arithAt .add (.reindex expandedOperands.lengthQuery (constant 0)) (constant 2)

private def paddedStride : Query :=
  .arithAt .add (.arithAt .mul paddedBase paddedBase) (constant 1)

private def observationAddress : Query :=
  .arithAt .add (.arithAt .mul
    (.arithAt .add (.arithAt .mul deletedField paddedStride) primeField) paddedBase) scaleField

private def observation : Query := .reindex expandedScaledProductResidue observationAddress

private theorem observation_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit p : ℕ) (valid : deleted ≤ r) (ppos : 0 < p)
    (pFit : p ≤ (gridSize (operandTape factors divisor))^2)
    (scaleFit : scale ≤ (operandTape factors divisor).length)
    (hb : bit < ((operandTape factors divisor).length+2)^2)
    (hp : p < ((operandTape factors divisor).length+2)^9) :
    let t := operandTape factors divisor
    observation.eval t (position t deleted scale bit p) =
      (scale*∏ i, selectedFactors factors deleted i)%p := by
  let t := operandTape factors divisor
  let req := position t deleted scale bit p
  have len := operandTape_length factors divisor
  change t.length = _ at len
  change scale ≤ t.length at scaleFit
  obtain ⟨_,pEq,_,dEq,aEq⟩ := decodePosition t deleted scale bit p (by omega) (by omega) hb hp
  have baseEval : paddedBase.eval t req = (expandedOperands.output t).length+2 := by
    change expandedOperands.lengthQuery.eval t ((constant 0).eval t req)+(constant 2).eval t req = _
    rw [constant_eval,constant_eval]
    rfl
  have strideEval : paddedStride.eval t req = auxiliaryBound (expandedOperands.output t)+1 := by
    change paddedBase.eval t req*paddedBase.eval t req+(constant 1).eval t req = _
    rw [baseEval,constant_eval,auxiliaryBound,pow_two]
  have addr : observationAddress.eval t req = expandedScaledPosition t deleted p scale := by
    change (deletedField.eval t req*paddedStride.eval t req+primeField.eval t req)*paddedBase.eval t req+
      scaleField.eval t req = _
    rw [dEq,pEq,aEq,baseEval,strideEval]
    rfl
  change expandedScaledProductResidue.eval t (observationAddress.eval t req) = _
  rw [addr]
  exact expandedScaledProductResidue_eval factors divisor deleted p scale valid ppos pFit scaleFit


private def slots (includeDividend : Bool) : ℕ := if includeDividend then 3 else 2

private def contextFieldCount (includeDividend : Bool) : Query :=
  .arithAt .add bitField (constant (slots includeDividend))

private def contextFieldWidth : Query :=
  .arithAt .add (.arithAt .add primeField bitField) (constant 4)

private def slotRequest (count : Query) : Query :=
  .arithAt .div (positionQuery (13+count.outputDegree)) (basePower count.outputDegree)

private def slotNumber (count : Query) : Query :=
  .arithAt .mod (positionQuery (13+count.outputDegree)) (basePower count.outputDegree)

private def fieldAddress (t : Input) (count : Query) (req slot : ℕ) : ℕ :=
  req*(t.length+2)^count.outputDegree+slot

private theorem slotDecoded (count : Query) (t : Input) (req slot : ℕ)
    (hreq : req < (t.length+2)^13) (hslot : slot < count.eval t req) :
    let addr := fieldAddress t count req slot
    addr < (t.length+2)^(13+count.outputDegree) ∧
      (slotRequest count).eval t addr = req ∧ (slotNumber count).eval t addr = slot := by
  let addr := fieldAddress t count req slot
  let d := count.outputDegree
  have bound : slot < (t.length+2)^d := hslot.trans (count.eval_lt t req)
  have pack : Query.requestAddress 13 d t.length req slot = addr := by
    change (req%(t.length+2)^13)*(t.length+2)^d+slot = addr
    rw [Nat.mod_eq_of_lt hreq]
    rfl
  have addressBound : addr < (t.length+2)^(13+d) := by
    rw [← pack]
    exact Query.requestAddress_lt bound
  obtain ⟨reqEq,slotEq⟩ := Query.requestAddress_decode (degree := 13) (request := req) bound
  change (Query.requestAddress 13 d t.length req slot)/(t.length+2)^d = _ at reqEq
  change (Query.requestAddress 13 d t.length req slot)%(t.length+2)^d = _ at slotEq
  rw [pack,Nat.mod_eq_of_lt hreq] at reqEq
  rw [pack] at slotEq
  have val := positionQuery_eval (13+d) t addr
    (addressBound.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  refine ⟨addressBound,?_,?_⟩
  · change (positionQuery (13+d)).eval t addr/(basePower d).eval t addr = _
    rw [val,basePower_eval,reqEq]
  · change (positionQuery (13+d)).eval t addr%(basePower d).eval t addr = _
    rw [val,basePower_eval,slotEq]

private def recalledBit (count : Query) : Query := .reindex bitField (slotRequest count)
private def recalledPrime (count : Query) : Query := .reindex primeField (slotRequest count)
private def recalledDividend (count : Query) : Query := .reindex observation (slotRequest count)

private def observedBlock (includeDividend : Bool) : Query :=
  let count := contextFieldCount includeDividend
  let ordinal : Query := .arithAt .add
    (.arithAt .sub (slotNumber count) (constant (slots includeDividend))) (constant 1)
  let total := .reindex operandBasisCount (recalledBit count)
  readRecordAt (13+count.outputDegree) recordedBlockResidue
    [constant 0,total,operandWidth,ordinal,operandWidth,recalledPrime count]

private theorem observedBlock_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (includeDividend : Bool) (deleted scale bit p : ℕ)
    (valid : deleted ≤ r) (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFit : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hb : bit < ((operandTape factors divisor).length+2)^2)
    (hp : p < ((operandTape factors divisor).length+2)^9) (positive : 0 < p)
    (pFit : p ≤ primePoolBound 0 ((bit+1)*((operandTape factors divisor).length.log2+1+r*w)))
    (i : Fin bit) :
    let t := operandTape factors divisor
    let width := t.length.log2+1+r*w
    let req := position t deleted scale bit p
    let count := contextFieldCount includeDividend
    (observedBlock includeDividend).eval t (fieldAddress t count req (slots includeDividend+i.val)) =
      (∏ j, auxiliaryBlock 0 (bit+1) width i.succ j)%p := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let req := position t deleted scale bit p
  let count := contextFieldCount includeDividend
  let j := slots includeDividend+i.val
  let addr := fieldAddress t count req j
  let ordinal : Query := .arithAt .add
    (.arithAt .sub (slotNumber count) (constant (slots includeDividend))) (constant 1)
  let total := Query.reindex operandBasisCount (recalledBit count)
  have len := operandTape_length factors divisor
  change t.length = _ at len
  change scale ≤ t.length at scaleFit
  obtain ⟨hr,hpEq,hbEq,_,_⟩ := decodePosition t deleted scale bit p (by omega) (by omega) hb hp
  have lenEval : count.eval t req = bit+slots includeDividend := by
    change bitField.eval t req+(constant (slots includeDividend)).eval t req = _
    rw [hbEq,constant_eval]
  have inside : j < count.eval t req := by rw [lenEval]; have h := i.isLt; dsimp [j]; omega
  obtain ⟨fits,reqEq,slotEq⟩ := slotDecoded count t req j hr inside
  have width : operandWidth.eval t addr = W := operandWidth_eval factors divisor addr
  have hPrime : (recalledPrime count).eval t addr = p := by
    change primeField.eval t ((slotRequest count).eval t addr) = _
    rw [reqEq,hpEq]
  have hTotal : total.eval t addr = (bit+1)*W := by
    change operandBasisCount.eval t (bitField.eval t ((slotRequest count).eval t addr)) = _
    rw [reqEq,hbEq]
    exact operandBasisCount_eval factors divisor bit bitFit
  have hBlock : ordinal.eval t addr = i.succ.val := by
    change ((slotNumber count).eval t addr-(constant (slots includeDividend)).eval t addr)+
      (constant 1).eval t addr = _
    rw [slotEq,constant_eval,constant_eval]
    dsimp only [j,Fin.val_succ]
    omega
  change (readRecordAt (13+count.outputDegree) recordedBlockResidue
    [constant 0,total,operandWidth,ordinal,operandWidth,recalledPrime count]).eval t addr = _
  rw [blockResidueAt_eval _ _ _ _ _ _ _ t addr 0 (bit+1) W i.succ W p fits le_rfl positive pFit
    (constant_eval _ _ _) hTotal width hBlock width hPrime]
  apply congrArg (· % p)
  apply Finset.prod_congr rfl
  intro k _
  exact ite_eq_right (Nat.ne_of_lt k.isLt)

private def selectSlot (count : Query) (i : ℕ) (val : Query) : Query :=
  let upto := Query.arithAt .less (slotNumber count) (constant (i+1))
  let before := Query.arithAt .less (slotNumber count) (constant i)
  .arithAt .mul (.arithAt .sub upto before) val

private theorem selectSlot_eval (count : Query) (i : ℕ) (v : Query) (t : Input) (j : ℕ) :
    (selectSlot count i v).eval t j =
      if (slotNumber count).eval t j = i then v.eval t j else 0 := by
  let slot := (slotNumber count).eval t j
  change (((if slot < (constant (i+1)).eval t j then 1 else 0) -
    (if slot < (constant i).eval t j then 1 else 0))*v.eval t j) = _
  rw [constant_eval,constant_eval]
  change _ = if slot = i then v.eval t j else 0
  rcases lt_trichotomy slot i with h | rfl | h
  · simp [h,ne_of_lt h,show slot < i+1 by omega]
  · simp
  · simp [ne_of_gt h,show ¬slot < i+1 by omega,show ¬slot < i by omega]

private def selectTail (count : Query) (start : ℕ) (val : Query) : Query :=
  .arithAt .mul (.arithAt .sub (constant 1) (.arithAt .less (slotNumber count) (constant start))) val

private theorem selectTail_eval (count : Query) (start : ℕ) (v : Query) (t : Input) (j : ℕ) :
    (selectTail count start v).eval t j =
      if (slotNumber count).eval t j < start then 0 else v.eval t j := by
  change (((constant 1).eval t j -
    (if (slotNumber count).eval t j < (constant start).eval t j then 1 else 0))*v.eval t j) = _
  rw [constant_eval,constant_eval]
  split <;> simp_all

private def contextField (includeDividend : Bool) : Query :=
  let count := contextFieldCount includeDividend
  let first := selectSlot count 0 (recalledPrime count)
  let second := selectSlot count 1 (if includeDividend then recalledDividend count else recalledBit count)
  let third := selectSlot count 2 (if includeDividend then recalledBit count else constant 0)
  let tail := selectTail count (slots includeDividend) (observedBlock includeDividend)
  .arithAt .add first (.arithAt .add second (.arithAt .add third tail))

private theorem contextField_header (includeDividend : Bool) (t : Input) (req i : ℕ)
    (hreq : req < (t.length+2)^13) (hi : i < slots includeDividend)
    (fits : i < (contextFieldCount includeDividend).eval t req) :
    let count := contextFieldCount includeDividend
    (contextField includeDividend).eval t (fieldAddress t count req i) =
      if i = 0 then primeField.eval t req
      else if includeDividend && decide (i = 1) then observation.eval t req
      else bitField.eval t req := by
  let count := contextFieldCount includeDividend
  let addr := fieldAddress t count req i
  obtain ⟨_,reqEq,slotEq⟩ := slotDecoded count t req i hreq fits
  change (selectSlot count 0 (recalledPrime count)).eval t addr+
    ((selectSlot count 1 (if includeDividend then recalledDividend count else recalledBit count)).eval t addr+
    ((selectSlot count 2 (if includeDividend then recalledBit count else constant 0)).eval t addr+
      (selectTail count (slots includeDividend) (observedBlock includeDividend)).eval t addr)) = _
  rw [selectSlot_eval,selectSlot_eval,selectSlot_eval,selectTail_eval,slotEq,ite_eq_left hi]
  have primeEq : (recalledPrime count).eval t addr = primeField.eval t req :=
    congrArg (primeField.eval t) reqEq
  have dividendEq : (recalledDividend count).eval t addr = observation.eval t req :=
    congrArg (observation.eval t) reqEq
  have bitEq : (recalledBit count).eval t addr = bitField.eval t req :=
    congrArg (bitField.eval t) reqEq
  have maxSlots : slots includeDividend ≤ 3 := by cases includeDividend <;> decide
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    cases includeDividend <;> simp [primeEq,dividendEq,bitEq,slots] at hi ⊢

private theorem contextField_tail (includeDividend : Bool) (t : Input) (req i : ℕ)
    (hreq : req < (t.length+2)^13) (hi : slots includeDividend ≤ i)
    (fits : i < (contextFieldCount includeDividend).eval t req) :
    let count := contextFieldCount includeDividend
    let addr := fieldAddress t count req i
    (contextField includeDividend).eval t addr = (observedBlock includeDividend).eval t addr := by
  let count := contextFieldCount includeDividend
  let addr := fieldAddress t count req i
  obtain ⟨_,_,slotEq⟩ := slotDecoded count t req i hreq fits
  change (selectSlot count 0 (recalledPrime count)).eval t addr+
    ((selectSlot count 1 (if includeDividend then recalledDividend count else recalledBit count)).eval t addr+
    ((selectSlot count 2 (if includeDividend then recalledBit count else constant 0)).eval t addr+
      (selectTail count (slots includeDividend) (observedBlock includeDividend)).eval t addr)) =
      (observedBlock includeDividend).eval t addr
  rw [selectSlot_eval,selectSlot_eval,selectSlot_eval,selectTail_eval,slotEq]
  have nz : i ≠ 0 := by cases includeDividend <;> simp [slots] at hi <;> omega
  have no : i ≠ 1 := by cases includeDividend <;> simp [slots] at hi <;> omega
  simp only [nz,no,ite_false,not_lt_of_ge hi,Nat.zero_add]
  cases includeDividend
  · by_cases e : i = 2 <;> simp [e,constant_eval]
  · have nt : i ≠ 2 := by simp [slots] at hi; omega
    simp [nt]

/-- The generated short context, with a dividend field only for the numerator. -/
@[no_expose] def contextBank (includeDividend : Bool) : Transducer :=
  indexedUnaryBank 13 (contextFieldCount includeDividend) contextFieldWidth
    (contextField includeDividend)


theorem contextBank_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (includeDividend : Bool) (deleted scale bit p : ℕ)
    (valid : deleted ≤ r) (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFit : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (positive : 0 < p)
    (pFit : p ≤ primePoolBound 0 ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let X := scale*∏ i, selectedFactors factors deleted i
    let values := (extractionBlocks 0 W bit).map (·%p)
    indexedOutput 13 (contextBank includeDividend) t (position t deleted scale bit p) =
      if includeDividend then contextTape p (X%p) values else productTape p values := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let X := scale*∏ i, selectedFactors factors deleted i
  let A := extractionBlocks 0 W bit
  let values := A.map (·%p)
  let req := position t deleted scale bit p
  let count := contextFieldCount includeDividend
  let s := slots includeDividend
  let field := fun i => (contextField includeDividend).eval t (fieldAddress t count req i)
  have len := operandTape_length factors divisor
  change t.length = _ at len
  change scale ≤ t.length at scaleFit
  have hb : bit < (t.length+2)^2 := by
    have leLog := Nat.log2_le_self t.length
    change bit ≤ W at bitFit
    dsimp [W] at bitFit
    rw [pow_two]
    nlinarith
  have padFit : p ≤ gridSize t^2 :=
    pFit.trans (primePool_fits_expanded factors divisor 0 bit (Nat.zero_le _) bitFit)
  have hp : p < (t.length+2)^9 := calc
    p ≤ gridSize t^2 := padFit
    _ = (t.length+2)^8 := by unfold gridSize; ring
    _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
  obtain ⟨hr,hpEq,hbEq,_,_⟩ := decodePosition t deleted scale bit p (by omega) (by omega) hb hp
  have obs : observation.eval t req = X%p :=
    observation_eval factors divisor deleted scale bit p valid positive padFit scaleFit hb hp
  have n : count.eval t req = s+bit := by
    change bitField.eval t req+(constant s).eval t req = _
    rw [hbEq,constant_eval,Nat.add_comm]
  have width : contextFieldWidth.eval t req = p+bit+4 := by
    change primeField.eval t req+bitField.eval t req+(constant 4).eval t req = _
    rw [hpEq,hbEq,constant_eval]
  have sPos : 1 < s := by cases includeDividend <;> decide
  have head (i : ℕ) (hi : i < s) :
      field i = if i = 0 then p else if includeDividend && decide (i=1) then X%p else bit := by
    change (contextField includeDividend).eval t (fieldAddress t count req i) = _
    rw [contextField_header _ _ _ _ hr hi (by rw [n]; omega),hpEq,hbEq,obs]
  have alen : A.length = bit := by simp [A,extractionBlocks]
  have rest (i : Fin bit) : field (s+i.val) = (∏ j, auxiliaryBlock 0 (bit+1) W i.succ j)%p := by
    change (contextField includeDividend).eval t (fieldAddress t count req (s+i.val)) = _
    have il := i.isLt
    rw [contextField_tail _ _ _ _ hr (Nat.le_add_right _ _) (by rw [n]; omega)]
    exact observedBlock_eval factors divisor includeDividend deleted scale bit p valid scaleFit
      bitFit hb hp positive pFit i
  have small (i : ℕ) (hi : i < count.eval t req) : field i < contextFieldWidth.eval t req := by
    rw [width]
    by_cases e : i < s
    · rw [head i e]
      have pos := Nat.mod_lt X positive
      split
      · omega
      · split <;> omega
    · have il : i-s < bit := by rw [n] at hi; omega
      let k : Fin bit := ⟨i-s,il⟩
      rw [← show s+k.val = i by dsimp [k]; omega,rest k]
      exact (Nat.mod_lt _ positive).trans_le (by omega)
  have bodyMap : (List.range bit).map (fun i => field (s+i)) = values := by
    apply List.ext_getElem
    · simp [values,alen]
    · intro k hk hvals
      have ki : k < bit := by simpa only [List.length_map,List.length_range] using hk
      let i : Fin bit := ⟨k,ki⟩
      simp only [List.getElem_map,List.getElem_range,values]
      rw [show field (s+k) = _ from rest i]
      change _ = A[k] % p
      unfold A extractionBlocks
      rw [List.getElem_ofFn]
  have body : (List.range bit).flatMap (fun i => putNat (field (s+i))) = values.flatMap putNat := by
    rw [← bodyMap,List.flatMap_map]
  have h0 : field 0 = p := by simpa using head 0 (by omega)
  have h1 : field 1 = if includeDividend then X%p else bit := by
    simpa using head 1 sPos
  have h2 : includeDividend = true → field 2 = bit := by
    intro active
    have two : 2 < s := by simp [s,slots,active]
    simpa using head 2 two
  change indexedOutput 13 (contextBank includeDividend) t req =
    if includeDividend then contextTape p (X%p) values else productTape p values
  rw [contextBank,indexedUnaryBank_output _ _ _ _ _ _ hr (by rw [width]; omega) small]
  change Input.ofList ((List.range (count.eval t req)).flatMap (putNat ∘ field)) = _
  rw [n,List.range_add,List.flatMap_append,List.flatMap_map]
  change Input.ofList ((List.range s).flatMap (putNat ∘ field) ++
    (List.range bit).flatMap (fun i => putNat (field (s+i)))) = _
  rw [body]
  have vl : values.length = bit := by simp [values,alen]
  cases includeDividend
  · change Input.ofList ((List.range 2).flatMap _ ++ _) = _
    rw [show List.range 2 = [0,1] by decide]
    simp only [List.flatMap_cons,List.flatMap_nil,Function.comp_apply,h0,h1,Bool.false_eq_true,ite_false,
      List.append_nil,productTape,putList,vl,List.append_assoc]
  · change Input.ofList ((List.range 3).flatMap _ ++ _) = _
    rw [show List.range 3 = [0,1,2] by decide]
    simp only [List.flatMap_cons,List.flatMap_nil,Function.comp_apply,h0,h1,h2 rfl,ite_true,
      List.append_nil,contextTape,putList,vl,List.append_assoc]

/-- Evaluate the numerator at the requested short coordinate. -/
@[no_expose] def sourceNumerator : Query :=
  .pullbackAt 13 contextNumerator (contextBank true).lengthQuery (contextBank true).bitQuery

/-- Evaluate the unlifted denominator product at the same coordinate. -/
@[no_expose] def sourceDenominator : Query :=
  .pullbackAt 13 productQuery (contextBank false).lengthQuery (contextBank false).bitQuery

theorem sourceNumerator_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit p : ℕ) (valid : deleted ≤ r)
    (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFit : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (positive : 0 < p) (odd : Odd p)
    (pFit : p ≤ primePoolBound 0 ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let A := extractionBlocks 0 (t.length.log2+1+r*w) bit
    let X := scale*∏ i, selectedFactors factors deleted i
    sourceNumerator.eval t (position t deleted scale bit p) = (X*halvedProduct A)%p := by
  change contextNumerator.eval (indexedOutput 13 (contextBank true) _ _) 0 = _
  rw [contextBank_output factors divisor true deleted scale bit p valid scaleFit bitFit positive pFit]
  exact contextNumerator_eval _ _ _ positive odd (extractionBlocks_odd _ _ _)

theorem sourceDenominator_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit p : ℕ) (valid : deleted ≤ r)
    (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFit : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (positive : 0 < p)
    (pFit : p ≤ primePoolBound 0 ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let A := extractionBlocks 0 (t.length.log2+1+r*w) bit
    sourceDenominator.eval t (position t deleted scale bit p) = A.prod%p := by
  change productQuery.eval (indexedOutput 13 (contextBank false) _ _) 0 = _
  rw [contextBank_output factors divisor false deleted scale bit p valid scaleFit bitFit positive pFit]
  simp only [Bool.false_eq_true,ite_false]
  rw [productQuery_eval _ _ positive]
  have productMod (A : List ℕ) : (A.map (·%p)).prod ≡ A.prod [MOD p] := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (Nat.mod_modEq a p).mul ih
  exact productMod _

theorem sourceResidues_workspace (n : ℕ) :
    sourceNumerator.workspaceBits n ≤ sourceNumerator.workWords*sourceNumerator.workDegree*Nat.clog 2 (n+2) ∧
      sourceDenominator.workspaceBits n ≤
        sourceDenominator.workWords*sourceDenominator.workDegree*Nat.clog 2 (n+2) :=
  ⟨sourceNumerator.workspaceBits_le n,sourceDenominator.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorProductNumeratorSource
