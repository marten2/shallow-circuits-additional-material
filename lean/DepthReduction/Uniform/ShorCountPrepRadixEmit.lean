module

public import DepthReduction.Uniform.ShorCountPrepRadix
public import DepthReduction.Uniform.ShorProductCoefficientStream
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Logarithmic-workspace emission of a numbered radix fanout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepRadix

open Circuit CircuitCode SerializedScan ShorProductCoefficientStream TerminalSeedSerialize

private def doubling : Code 1 := .set 0 (.arith .mul (.reg 0) (.const 2))

/-- Exponentiation by repeated doubling, within the bounded counter capacity. -/
@[no_expose] def twoPowAt : Query :=
  .counter ⟨0,2,.seq (.set 0 (.const 1)) (.repeat .position doubling)⟩

theorem twoPowAt_eval (t : Input) (i : ℕ) (h : 2^i ≤ t.length+2) :
    twoPowAt.eval t i = 2^i := by
  let cap := (t.length+2)^3
  have C : t.length+2 < cap := by
    simpa only [pow_one,cap] using
      Nat.pow_lt_pow_right (by omega : 1 < t.length+2) (by decide : 1 < 3)
  have p : 0 < cap := by omega
  have e1 : 1 < cap := by omega
  have e2 : 2 < cap := by omega
  have fit : i < cap := (Nat.lt_two_pow_self (n := i)).trans_le (h.trans C.le)
  let s : Fin 1 → Fin cap := fun _ => ⟨1,e1⟩
  have step (v : Fin 1 → Fin cap) :
      (doubling.run p t i v 0).val = ((v 0).val * (2%cap))%cap := rfl
  have iter (j : ℕ) (hj : j ≤ i) : ((doubling.run p t i)^[j] s 0).val = 2^j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',step]
      have small : 2^(j+1) < cap :=
        ((Nat.pow_le_pow_right (by decide) hj).trans h).trans_lt C
      rw [ih (by omega),Nat.mod_eq_of_lt e2,← pow_succ, Nat.mod_eq_of_lt small]
  change ((doubling.run p t i)^[i%cap]
    (Function.update (fun _ => (⟨0,p⟩ : Fin cap)) 0 ⟨1%cap,Nat.mod_lt _ p⟩) 0).val = _
  have init : Function.update (fun _ => (⟨0,p⟩ : Fin cap)) 0
      ⟨1%cap,Nat.mod_lt _ p⟩ = s := by
    funext z
    have eq : z = 0 := Subsingleton.elim ..
    subst z
    simp [s,Nat.mod_eq_of_lt e1]
  rw [init,Nat.mod_eq_of_lt fit,iter _ le_rfl]

private def fixedExponent (bq : Query) : Query := .reindex bq (smallQuery 0)

private def radix (bq : Query) : Query := .reindex twoPowAt (fixedExponent bq)
private def rowSlots (bq : Query) : Query := .arithAt .sub (radix bq) (smallQuery 1)
private def rowCount (bq : Query) : Query := .arithAt .add (radix bq) (smallQuery 1)
private def inputCount (bq : Query) : Query := .arithAt .mul (rowCount bq) (fixedExponent bq)
private def fullWidth (bq : Query) : Query :=
  .arithAt .add (inputCount bq) (.arithAt .mul (rowCount bq) (rowSlots bq))
private def fieldCount (bq : Query) : Query :=
  .arithAt .add (smallQuery 2) (.arithAt .mul (smallQuery 3) (inputCount bq))

private theorem basic_eval (bq : Query) (t : Input) (b f : ℕ)
    (exp : bq.eval t 0 = b) (fits : 2^b ≤ t.length+2) :
    (fixedExponent bq).eval t f = b ∧
    (radix bq).eval t f = 2^b ∧
    (fieldCount bq).eval t f = 2+3*inputs b := by
  have a : (fixedExponent bq).eval t f = b := by
    simp [fixedExponent, Query.eval, exp]
  have r : (radix bq).eval t f = 2^b := by
    change twoPowAt.eval t ((fixedExponent bq).eval t f) = _
    rw [a,twoPowAt_eval _ _ fits]
  exact ⟨a,r,by simp [fieldCount,inputCount,rowCount,Query.eval,Arith.eval,a,r,inputs]⟩

private theorem chooseEq_eval (t : Input) (p : ℕ) (a b yes no : Query) :
    (chooseQuery (eqQuery a b) yes no).eval t p =
      if a.eval t p = b.eval t p then yes.eval t p else no.eval t p := by
  have bit : (eqQuery a b).eval t p ≤ 1 := by rw [eqQuery_eval]; cases decide (a.eval t p = b.eval t p) <;> decide
  rw [chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval]
  split <;> simp_all
private def recordField (bq : Query) : Query :=
  let f := positionQuery 4
  let z := .arithAt .sub f (smallQuery 2)
  let slot := .arithAt .mod z (smallQuery 3)
  let source := .arithAt .div z (smallQuery 3)
  let i := .arithAt .mod source (fixedExponent bq)
  let row := .arithAt .div source (fixedExponent bq)
  let w := .reindex twoPowAt i
  let base := .arithAt .add (.arithAt .add (inputCount bq)
    (.arithAt .mul (rowSlots bq) row)) (.arithAt .sub w (smallQuery 1))
  chooseQuery (eqQuery f (smallQuery 0)) (fullWidth bq)
    (chooseQuery (eqQuery f (smallQuery 1)) (inputCount bq)
      (chooseQuery (eqQuery slot (smallQuery 0)) source
        (chooseQuery (eqQuery slot (smallQuery 1)) base w)))

private def weightAt (b j : ℕ) : ℕ := 2^(j%b)
private def baseAt (b j : ℕ) : ℕ := inputs b + slots b*(j/b) + (weightAt b j-1)

private def specField (b f : ℕ) : ℕ :=
  if f = 0 then width b else if f = 1 then inputs b else
    let j := (f-2)/3
    let slot := (f-2)%3
    if slot = 0 then j else if slot = 1 then baseAt b j else weightAt b j

private theorem fieldFit (b : ℕ) (t : Input) (fits : 2^b ≤ t.length+2) :
    2+3*inputs b ≤ (t.length+2)^4 := by
  let L := t.length+2
  have l2 : 2 ≤ L := by dsimp [L]; omega
  have be : b ≤ L-1 := Nat.le_sub_one_of_lt ((Nat.lt_two_pow_self (n := b)).trans_le fits)
  have bound : inputs b ≤ (L+1)*(L-1) := Nat.mul_le_mul (by omega) be
  have mul : 2+3*((L+1)*(L-1)) ≤ L^4 := by
    have eq : L-1+1=L := by omega
    calc
      _ ≤ 4*L^2 := by nlinarith
      _ ≤ _ := by
        rw [show L^4=L^2*L^2 by ring]
        exact Nat.mul_le_mul_right _ (by nlinarith)
  change 2+3*inputs b ≤ L^4
  omega

private theorem recordField_eval (bq : Query) (t : Input) (b f : ℕ)
    (exp : bq.eval t 0 = b) (fits : 2^b ≤ t.length+2)
    (inside : f < 2+3*inputs b) :
    (recordField bq).eval t f = specField b f := by
  obtain ⟨expAt,radAt,_⟩ := basic_eval bq t b f exp fits
  have modBound : (f-2)/3%b ≤ b := by
    by_cases zero : b = 0
    · have hw : inputs b = 0 := by rw [zero]; rfl
      rw [hw] at inside
      rw [zero,show f-2=0 by omega]
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero zero)).le
  have power : 2^((f-2)/3%b) ≤ t.length+2 :=
    (Nat.pow_le_pow_right (by decide) modBound).trans fits
  have pos := positionQuery_eval 4 t f (inside.trans_le (fieldFit b t fits))
  have iw : (inputCount bq).eval t f = inputs b := by
    simp [inputCount,rowCount,Query.eval,Arith.eval,expAt,radAt,inputs]
  have tw : (fullWidth bq).eval t f = width b := by
    simp [fullWidth, rowCount,rowSlots,Query.eval,Arith.eval,iw,radAt,width,work,slots]
  have w : twoPowAt.eval t ((f - 2) / 3 % b) = weightAt b ((f-2)/3) :=
    twoPowAt_eval _ _ power
  simp only [recordField, chooseEq_eval, Query.eval, Arith.eval,
    smallQuery_eval,pos,expAt,iw,tw,rowSlots,radAt,w,specField,baseAt,slots]

open ShorWeightedCopy (WeightRecord)

private theorem specTriples (b n : ℕ) :
    (List.range (3*n)).flatMap (fun f => putNat
      (if f%3 = 0 then f/3 else if f%3 = 1 then baseAt b (f/3) else weightAt b (f/3))) =
      (List.range n).flatMap (fun j => (WeightRecord.mk j (baseAt b j) (weightAt b j)).bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih]
    conv_rhs => rw [List.range_succ,List.flatMap_append]
    congr 1
    have h1 : (3*n+1)/3 = n := by omega
    have m1 : (3*n+1)%3 = 1 := by omega
    have h2 : (3*n+2)/3 = n := by omega
    have m2 : (3*n+2)%3 = 2 := by omega
    simp [show List.range 3 = [0,1,2] from rfl,h1,m1,h2,m2,
      WeightRecord.bits,ShorWeightedCopy.record,List.append_assoc]

private theorem canonicalRecords (b : ℕ) :
    (List.range (inputs b)).map (fun j => WeightRecord.mk j (baseAt b j) (weightAt b j)) =
      layerRecords b := by
  apply List.ext_getElem (by simp [layerRecords,orderedInputs])
  intro j left right
  have hj : j < inputs b := by simpa using left
  simp only [List.getElem_map,List.getElem_range,layerRecords,orderedInputs,List.getElem_finRange]
  let a : Fin (inputs b) := ⟨j,hj⟩
  change WeightRecord.mk j (baseAt b j) (weightAt b j) =
    record ((dataChart b).symm a)
  have sr : ((dataChart b).symm a).1.val = j/b := rfl
  have di : ((dataChart b).symm a).2.val = j%b := rfl
  have code : (dataChart b ((dataChart b).symm a)).val = j := by simp [a]
  simp only [record,wireBase,code,sr,di,baseAt,weightAt]

private theorem specBytes (b : ℕ) :
    (List.range (2+3*inputs b)).flatMap (fun f => putNat (specField b f)) =
      ShorWeightedCopy.layerRecord (width b) (layerRecords b) := by
  rw [List.range_add,List.flatMap_append]
  have tail : ((List.range (3*inputs b)).map (2+·)).flatMap (fun f => putNat (specField b f)) =
      (List.range (inputs b)).flatMap
        (fun j => (WeightRecord.mk j (baseAt b j) (weightAt b j)).bits) := by
    rw [List.flatMap_map,← specTriples]
    apply List.flatMap_congr
    intro j _
    simp [specField,show 2+j ≠ 1 by omega]
  rw [tail]
  have rows := congrArg (List.flatMap WeightRecord.bits) (canonicalRecords b)
  rw [List.flatMap_map] at rows
  rw [rows]
  simp [show List.range 2 = [0,1] from rfl,ShorWeightedCopy.layerRecord,
    putList,specField,layerRecords,orderedInputs,List.append_assoc]

private def recordTape (exponent : Query) : Transducer :=
  unaryBank (fieldCount exponent) (recordField exponent)

private theorem recordTape_output (exponent : Query) (t : Input) (b : ℕ)
    (readExponent : exponent.eval t 0 = b) (fits : 2^b ≤ t.length+2) :
    (recordTape exponent).output t =
      Input.ofList (ShorWeightedCopy.layerRecord (width b) (layerRecords b)) := by
  have number := (basic_eval exponent t b 0 readExponent fits).2.2
  rw [recordTape,unaryBank_output,number,← specBytes]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro f hf
  rw [recordField_eval exponent t b f readExponent fits (List.mem_range.mp hf)]

/-- Stream the physical unary loading clock by querying only the radix
exponent. Source and target IDs are generated from the row and digit. -/
@[no_expose] def emitRadix (exponent : Query) : Transducer :=
  ShorWeightedCopy.emitLayer.comp (recordTape exponent)

theorem emitRadix_output (exponent : Query) (t : Input) (b : ℕ)
    (readExponent : exponent.eval t 0 = b) (fits : 2^b ≤ t.length+2) :
    (emitRadix exponent).output t = Input.ofList (layerCode b).bits := by
  rw [emitRadix,Transducer.comp_output,recordTape_output _ _ _ readExponent fits]
  have bits := ShorWeightedCopy.emitLayer_compute (width b) (layerRecords b)
  simpa only [Transducer.compute,Input.ofList_toList,layerCode] using congrArg Input.ofList bits

theorem emitRadix_workspace (exponent : Query) :
    ∃ C, ∀ n, (emitRadix exponent).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (emitRadix exponent).workspaceBits_le⟩

theorem emitRadix_roundtrip (exponent : Query) (t : Input) (b : ℕ)
    (readExponent : exponent.eval t 0 = b) (fits : 2^b ≤ t.length+2) :
    CircuitCode.parse ((emitRadix exponent).output t).toList = some (layerCode b) ∧
      (layerCode b).decode = some [layer b] := by
  exact ⟨by rw [emitRadix_output _ _ _ readExponent fits,Input.toList_ofList,CircuitCode.parse_bits],
    layerCode_decode b⟩

end DepthReduction.Uniform.ShorCountPrepRadix
