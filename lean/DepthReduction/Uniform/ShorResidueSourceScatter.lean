module

public import DepthReduction.Uniform.ShorResidueSourcePacked
public import DepthReduction.Uniform.ShorWeightedCopy

/-! # Source-driven physical load of a CRT residue threshold bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode SerializedScan ShorUniform ShorWeightedCopy
open ShorProductCoefficientStream ShorProductExtensionPacking
open DepthReduction.Exact DepthReduction.Exact.ShorModExp

/-- Every exponent bit has its own padded block of private wires. -/
def occurrenceBlock (src : Source) : ℕ :=
  src.crtBound+(src.exponentWidth*src.crtBound+1)*src.crtBound

def copyWidth (src : Source) : ℕ := src.exponentWidth+src.exponentWidth*occurrenceBlock src

theorem copyWidth_le (src : Source) : copyWidth src ≤ (src.tape.length+2)^5 := by
  let B := src.tape.length+2
  have Bpos : 2 ≤ B := by dsimp [B]; omega
  have size := src.tape_length
  have rB : src.exponentWidth+1 ≤ B := by dsimp [B]; omega
  have kB : src.crtBound ≤ B := by
    change 2*(src.exponentWidth*src.residueWidth+4) ≤ src.tape.length+2
    omega
  have radix : src.exponentWidth*src.crtBound+1 ≤ B^2 := by
    rw [pow_two]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ kB) (show 1 ≤ B by omega)).trans
      (by simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right B rB)
  have large : B+1 ≤ B^3 := by
    have step : 2*B ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ Bpos
    exact (show B+1 ≤ 2*B by omega).trans
      (step.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have blockBound : occurrenceBlock src+1 ≤ B^4 := by
    calc
      _ ≤ B+B^2*B+1 :=
        Nat.add_le_add_right (Nat.add_le_add kB (Nat.mul_le_mul radix kB)) _
      _ = B^3+(B+1) := by ring
      _ ≤ B^3+B^3 := Nat.add_le_add_left large _
      _ = 2*B^3 := by ring
      _ ≤ B*B^3 := Nat.mul_le_mul_right _ Bpos
      _ = B^4 := by ring
  calc
    copyWidth src = src.exponentWidth*(occurrenceBlock src+1) := by unfold copyWidth; ring
    _ ≤ B*B^4 := Nat.mul_le_mul (by omega) blockBound
    _ = _ := by change B*B^4 = B^5; ring

def sourceWeight (src : Source) (bank row : ℕ) : ℕ :=
  packedWeightAt.eval src.tape (position src.tape bank row)

theorem sourceWeight_le (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    sourceWeight src i.val row.val ≤ occurrenceBlock src := by
  let j := ShorCRTBankRank.sortedPermutation src.crtBound i
  obtain ⟨p,_,small⟩ := oddBankPrime_properties
    (show 7 ≤ src.crtBound from by change 7 ≤ 2*(src.exponentWidth*src.residueWidth+4); omega) j
  have esmall : oddBankExponent src.crtBound j ≤ oddBankModulus src.crtBound j :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.two_le _)
  obtain ⟨v,b,_⟩ := sourceResidueWeights_eval src i row
  unfold occurrenceBlock sourceWeight
  rw [packedWeightAt_eval]
  exact Nat.add_le_add (v.trans (esmall.trans small)) (Nat.mul_le_mul_left _ (b.le.trans small))

private def constant (n : ℕ) : Query := .counter ⟨0,4,.set 0 (.const n)⟩

private theorem constant_eval (t : Input) (i n : ℕ) (small : n < 32) :
    (constant n).eval t i = n := by
  change n%(t.length+2)^5 = n
  exact Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) 5))

private def fieldCount : Query :=
  .arithAt .add (constant 2) (.arithAt .mul (constant 3) factorCount)

private theorem fieldCount_eval (src : Source) (i : ℕ) :
    fieldCount.eval src.tape i = 2+3*src.exponentWidth := by
  change (constant 2).eval src.tape i + (constant 3).eval src.tape i*factorCount.eval src.tape i = _
  rw [constant_eval _ _ _ (by decide),constant_eval _ _ _ (by decide),factorCount_eval]

private def bound : Query := .reindex sourceCRTBound (constant 0)

private theorem bound_eval (src : Source) (i : ℕ) :
    bound.eval src.tape i = src.crtBound := by
  change sourceCRTBound.eval src.tape ((constant 0).eval src.tape i) = _
  rw [constant_eval _ _ _ (by decide),sourceCRTBound_eval]

private def block : Query := .arithAt .add bound (.arithAt .mul sourceRadix bound)

private def width : Query := .arithAt .add factorCount (.arithAt .mul factorCount block)

private def fieldWidth : Query :=
  .arithAt .add (.arithAt .add width (.arithAt .add factorCount block)) (constant 1)

private theorem block_eval (src : Source) (i : ℕ) :
    block.eval src.tape i = occurrenceBlock src := by
  change bound.eval src.tape i + sourceRadix.eval src.tape i*bound.eval src.tape i = _
  rw [bound_eval,sourceRadix_eval,occurrenceBlock]

private theorem width_eval (src : Source) (i : ℕ) : width.eval src.tape i = copyWidth src := by
  change factorCount.eval src.tape i + factorCount.eval src.tape i*block.eval src.tape i = _
  rw [factorCount_eval,block_eval,copyWidth]

private theorem fieldWidth_eval (src : Source) (i : ℕ) :
    fieldWidth.eval src.tape i = copyWidth src+ (src.exponentWidth+occurrenceBlock src)+1 := by
  change width.eval src.tape i+(factorCount.eval src.tape i+block.eval src.tape i)+
    (constant 1).eval src.tape i = _
  rw [width_eval,factorCount_eval,block_eval,constant_eval _ _ _ (by decide)]

private def mask (index : Query) (v : ℕ) : Query :=
  .arithAt .sub (constant 1)
    (.arithAt .add (.arithAt .sub index (constant v)) (.arithAt .sub (constant v) index))

private theorem mask_eval (index : Query) (v : ℕ) (small : v < 32) (t : Input) (i : ℕ) :
    (mask index v).eval t i = if index.eval t i = v then 1 else 0 := by
  change (constant 1).eval t i -
    ((index.eval t i-(constant v).eval t i)+((constant v).eval t i-index.eval t i)) = _
  rw [constant_eval _ _ _ (by decide),constant_eval _ _ _ small]
  split <;> omega

private def fieldIndex : Query := packedOffset 1 fieldCount.outputDegree
private def rankField : Query := packedRequest 1 fieldCount.outputDegree
private def offset : Query := .arithAt .sub fieldIndex (constant 2)
private def rowIndex : Query := .arithAt .div offset (constant 3)
private def rowSlot : Query := .arithAt .mod offset (constant 3)
private def privateBase : Query := .arithAt .add factorCount (.arithAt .mul rowIndex block)
private def factorAt : Query := .reindex packedWeightAt (packAddress 1 rankField rowIndex)

private def recordField : Query :=
  .arithAt .add (.arithAt .mul (mask fieldIndex 0) width)
    (.arithAt .add (.arithAt .mul (mask fieldIndex 1) factorCount)
      (.arithAt .mul (.arithAt .sub (constant 1) (.arithAt .less fieldIndex (constant 2)))
        (.arithAt .add (.arithAt .mul (mask rowSlot 0) rowIndex)
          (.arithAt .add (.arithAt .mul (mask rowSlot 1) privateBase)
            (.arithAt .mul (mask rowSlot 2) factorAt)))))

private def specField (src : Source) (i f : ℕ) : ℕ :=
  if f = 0 then copyWidth src else if f = 1 then src.exponentWidth else
    let row := (f-2)/3
    let slot := (f-2)%3
    if slot = 0 then row else if slot = 1 then src.exponentWidth+row*occurrenceBlock src
    else sourceWeight src i row

private theorem rank_fit (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    i.val < (src.tape.length+2)^1 := by
  have h := i.isLt.trans_le (oddBankSize_bound src.crtBound)
  change i.val < 2*(src.exponentWidth*src.residueWidth+4)+1 at h
  rw [pow_one,src.tape_length]
  omega

private theorem recordField_eval (src : Source) (i : Fin (oddBankSize src.crtBound)) (f : ℕ)
    (hf : f < 2+3*src.exponentWidth) :
    recordField.eval src.tape (addressOf src.tape fieldCount.outputDegree i.val f) =
      specField src i.val f := by
  let k := addressOf src.tape fieldCount.outputDegree i.val f
  have fit : f < (src.tape.length+2)^fieldCount.outputDegree := by
    have h := fieldCount.eval_lt src.tape i.val
    rw [fieldCount_eval] at h
    exact hf.trans h
  obtain ⟨rank,index⟩ := packedSplit_eval 1 fieldCount.outputDegree src.tape i.val f
    (rank_fit src i) fit
  have rankEq : rankField.eval src.tape k = i.val := rank
  have atField : fieldIndex.eval src.tape k = f := index
  have rowEq : rowIndex.eval src.tape k = (f-2)/3 := by
    change (fieldIndex.eval src.tape k-(constant 2).eval src.tape k) /
      (constant 3).eval src.tape k = _
    rw [atField,constant_eval _ _ _ (by decide),constant_eval _ _ _ (by decide)]
  have slotEq : rowSlot.eval src.tape k = (f-2)%3 := by
    change (fieldIndex.eval src.tape k-(constant 2).eval src.tape k) %
      (constant 3).eval src.tape k = _
    rw [atField,constant_eval _ _ _ (by decide),constant_eval _ _ _ (by decide)]
  have baseEq : privateBase.eval src.tape k = src.exponentWidth+(f-2)/3*occurrenceBlock src := by
    change factorCount.eval src.tape k+rowIndex.eval src.tape k*block.eval src.tape k = _
    rw [factorCount_eval,rowEq,block_eval]
  have weightEq : factorAt.eval src.tape k = sourceWeight src i.val ((f-2)/3) := by
    change packedWeightAt.eval src.tape ((packAddress 1 rankField rowIndex).eval src.tape k) = _
    rw [packAddress_eval,rankEq,rowEq]
    rfl
  change ((mask fieldIndex 0).eval src.tape k)*(width.eval src.tape k) +
    ((mask fieldIndex 1).eval src.tape k*factorCount.eval src.tape k +
    ((constant 1).eval src.tape k - (if fieldIndex.eval src.tape k < (constant 2).eval src.tape k
      then 1 else 0)) *
    ((mask rowSlot 0).eval src.tape k*rowIndex.eval src.tape k +
    ((mask rowSlot 1).eval src.tape k*privateBase.eval src.tape k +
    (mask rowSlot 2).eval src.tape k*factorAt.eval src.tape k))) = _
  simp only [mask_eval fieldIndex 0 (by decide),mask_eval fieldIndex 1 (by decide),
    mask_eval rowSlot 0 (by decide),mask_eval rowSlot 1 (by decide),mask_eval rowSlot 2 (by decide),
    atField,slotEq,constant_eval _ _ _ (by decide : 1 < 32),
    constant_eval _ _ _ (by decide : 2 < 32),width_eval,factorCount_eval,rowEq,baseEq,weightEq,specField]
  rcases (show f = 0 ∨ f = 1 ∨ 2 ≤ f by omega) with f0 | f1 | other
  · simp [f0]
  · simp [f1]
  have rem := Nat.mod_lt (f-2) (by decide : 0 < 3)
  rcases (show (f-2)%3 = 0 ∨ (f-2)%3 = 1 ∨ (f-2)%3 = 2 by omega) with h | h | h <;>
    simp [show f ≠ 0 by omega,show f ≠ 1 by omega,show ¬ f < 2 by omega,h]

private theorem specField_small (src : Source) (i : Fin (oddBankSize src.crtBound)) (f : ℕ)
    (hf : f < 2+3*src.exponentWidth) :
    specField src i.val f < fieldWidth.eval src.tape i.val := by
  rw [fieldWidth_eval]
  unfold specField
  split
  · omega
  split
  · omega
  have row : (f-2)/3 < src.exponentWidth := by omega
  dsimp only
  split
  · omega
  split
  · have h := Nat.mul_le_mul_right (occurrenceBlock src) row.le
    unfold copyWidth
    omega
  · have b := sourceWeight_le src i ⟨(f-2)/3,row⟩
    change sourceWeight src i.val ((f-2)/3) ≤ occurrenceBlock src at b
    omega

private def recordTape : Transducer := indexedUnaryBank 1 fieldCount fieldWidth recordField

private theorem triples (r B : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    (List.range (3*n)).flatMap (fun f => putNat
      (if f%3 = 0 then f/3 else if f%3 = 1 then r+(f/3)*B else weight (f/3))) =
      (List.range n).flatMap (fun j => (WeightRecord.mk j (r+j*B) (weight j)).bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.flatMap_append,ih]
    conv_rhs => rw [List.range_succ,List.flatMap_append]
    congr 1
    have h1 : (3*n+1)/3 = n := by omega
    have m1 : (3*n+1)%3 = 1 := by omega
    have h2 : (3*n+2)/3 = n := by omega
    have m2 : (3*n+2)%3 = 2 := by omega
    simp [show List.range 3 = [0,1,2] from rfl,h1,m1,h2,m2,
      WeightRecord.bits,record,List.append_assoc]

private theorem specField_rows (src : Source) (i : ℕ) :
    (List.range (2+3*src.exponentWidth)).flatMap (fun j => putNat (specField src i j)) =
      layerRecord (copyWidth src)
        (rowRecords (occurrenceBlock src) (fun j : Fin src.exponentWidth => sourceWeight src i j.val)) := by
  rw [List.range_add,List.flatMap_append]
  have tail : ((List.range (3*src.exponentWidth)).map (2+·)).flatMap
      (fun j => putNat (specField src i j)) =
      (List.range src.exponentWidth).flatMap (fun j =>
        (WeightRecord.mk j (src.exponentWidth+j*occurrenceBlock src) (sourceWeight src i j)).bits) := by
    rw [List.flatMap_map,← triples]
    apply List.flatMap_congr
    intro j _
    simp [specField,show 2+j ≠ 1 by omega]
  rw [tail]
  have records :
      (List.range src.exponentWidth).map
        (fun j => WeightRecord.mk j (src.exponentWidth+j*occurrenceBlock src) (sourceWeight src i j)) =
      rowRecords (occurrenceBlock src) (fun j : Fin src.exponentWidth => sourceWeight src i j.val) := by
    apply List.ext_getElem (by simp [rowRecords])
    intro j left right
    simp [rowRecords]
  have rows := congrArg (List.flatMap WeightRecord.bits) records
  rw [List.flatMap_map] at rows
  rw [rows]
  simp [show List.range 2 = [0,1] from rfl,layerRecord,putList,specField,rowRecords,List.append_assoc]

private theorem recordTape_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 recordTape src.tape i.val = Input.ofList (layerRecord (copyWidth src)
      (rowRecords (occurrenceBlock src) (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val))) := by
  rw [recordTape,indexedUnaryBank_output _ _ _ _ _ _ (rank_fit src i)]
  · rw [fieldCount_eval,← specField_rows]
    apply congrArg Input.ofList
    apply List.flatMap_congr
    intro f hf
    rw [← addressOf,recordField_eval src i f (List.mem_range.mp hf)]
  · rw [fieldWidth_eval]
    omega
  · intro f hf
    rw [fieldCount_eval] at hf
    rw [← addressOf,recordField_eval src i f hf]
    exact specField_small src i f hf

private def emittedLength : Query :=
  .pullbackAt 1 emitLayer.lengthQuery recordTape.lengthQuery recordTape.bitQuery

/-- At any bounded CRT-bank rank, stream one serialized native copy
clock computed from the original source and the checked weights. -/
@[no_expose] def emitSourceScatter : Transducer :=
  ⟨emittedLength,.pullbackIndexed 1 emittedLength.outputDegree
    emitLayer.bitQuery recordTape.lengthQuery recordTape.bitQuery⟩

private theorem emission_comp (t : Input) (r : ℕ) (fit : r < (t.length+2)^1) :
    indexedOutput 1 emitSourceScatter t r = emitLayer.output (indexedOutput 1 recordTape t r) := by
  let m := indexedOutput 1 recordTape t r
  let out := indexedOutput 1 emitSourceScatter t r
  let d := emittedLength.outputDegree
  have lenE : emittedLength.eval t r = (emitLayer.output m).length := rfl
  have lens : out.length = (emitLayer.output m).length := by
    change emittedLength.eval t (r%(t.length+2)^1) = _
    rw [Nat.mod_eq_of_lt fit,lenE]
  apply Input.eq_of_read lens
  intro j
  by_cases inside : j < (emitLayer.output m).length
  · have inOut : j < out.length := lens ▸ inside
    have jFit : j < (t.length+2)^d := by
      rw [← lenE] at inside
      exact inside.trans (emittedLength.eval_lt t r)
    rw [Input.read,dite_eq_left inOut,Input.read,dite_eq_left inside]
    let k := Query.requestAddress 1 d t.length r j
    change ((Query.pullbackIndexed 1 d emitLayer.bitQuery recordTape.lengthQuery recordTape.bitQuery).eval
      t k).testBit 0 = (emitLayer.bitQuery.eval m j).testBit 0
    obtain ⟨req,off⟩ := Query.requestAddress_decode (degree := 1) (request := r) jFit
    have kFit : k < (t.length+2)^(1+d) := Query.requestAddress_lt jFit
    rw [Query.eval,Nat.mod_eq_of_lt kFit,show k/(t.length+2)^d = r%(t.length+2)^1 from req,
      show k%(t.length+2)^d = j from off,Nat.mod_eq_of_lt fit]
    simp only [m,indexedOutput]
    rw [Nat.mod_eq_of_lt fit]
  · rw [Input.read,dite_eq_right (show ¬ j < out.length by rwa [lens]),Input.read,dite_eq_right inside]

theorem emitSourceScatter_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 emitSourceScatter src.tape i.val = Input.ofList
      (layerCode (copyWidth src) (rowRecords (occurrenceBlock src)
        (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val))).bits := by
  rw [emission_comp _ _ (rank_fit src i),recordTape_output]
  have out := congrArg Input.ofList (emitLayer_compute (copyWidth src)
    (rowRecords (occurrenceBlock src) (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val)))
  simpa only [Transducer.compute,Input.ofList_toList] using out

theorem emitSourceScatter_workspace : ∃ C, ∀ n,
    emitSourceScatter.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceScatter.workspaceBits_le⟩

theorem emitSourceScatter_roundtrip (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    let weights (j : Fin src.exponentWidth) := sourceWeight src i.val j.val
    let code := layerCode (copyWidth src) (rowRecords (occurrenceBlock src) weights)
    let e : Fin src.exponentWidth ⊕ Fin (src.exponentWidth*occurrenceBlock src) ≃
      Fin (copyWidth src) := finSumFinEquiv
    ∃ l : Layer (Fin (copyWidth src)),
      parse (indexedOutput 1 emitSourceScatter src.tape i.val).toList = some code ∧
      code.decode = some [l] ∧ l.gates.length = src.exponentWidth ∧
      ∀ ψ : Ket (Fin src.exponentWidth ⊕ Fin (src.exponentWidth*occurrenceBlock src)),
        run [l] (relabel e ψ) =
          relabel e (run [Scatter.layer (rowOrigin (block := occurrenceBlock src) weights)] ψ) := by
  obtain ⟨l,_,decode,gates,act⟩ := emitRow_roundtrip (occurrenceBlock src)
    (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val) (sourceWeight_le src i)
  refine ⟨l,?_,decode,gates,act⟩
  rw [emitSourceScatter_output,Input.toList_ofList,parse_bits]

/-- On zero private input, the population count used by the residue
truth table is exactly the sum of the selected source weights. -/
theorem emitSourceScatter_weight (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) :
    WeightProbe.weight (fun k => ((rowOrigin (block := occurrenceBlock src)
      (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val) k).map x).getD false) =
      ∑ row, sourceWeight src i.val row.val * (x row).toNat :=
  rowOrigin_weight _ (sourceWeight_le src i) x

/-- Evaluating the residue truth table at the actual population count
of the emitted clock's clean occurrence bank gives the desired residue. -/
theorem emitSourceScatter_truthBit (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (bit : ℕ) :
    let j := ShorCRTBankRank.sortedPermutation src.crtBound i
    let p := oddBankPrime src.crtBound j
    let q := oddBankModulus src.crtBound j
    let g := sourceGenerator.eval src.tape i.val
    let radix := src.exponentWidth*src.crtBound+1
    let weights (row : Fin src.exponentWidth) := sourceWeight src i.val row.val
    let y := fun k => ((rowOrigin (block := occurrenceBlock src) weights k).map x).getD false
    let input := ShorResidueWeights.truthTape p g q radix
    (ShorResidueWeights.truthBitQuery.eval input
      (ShorTables.packedPosition input (WeightProbe.weight y) (min bit input.length))).testBit 0 =
      (selectedProduct src.factor x % q).testBit bit := by
  dsimp only
  rw [emitSourceScatter_weight]
  have weighted :
      (∑ row : Fin src.exponentWidth, sourceWeight src i.val row.val * (x row).toNat) =
      ∑ row : Fin src.exponentWidth,
        (valuationAt.eval src.tape (position src.tape i.val row.val) +
          (src.exponentWidth*src.crtBound+1)*logarithmAt.eval src.tape
            (position src.tape i.val row.val)) * (x row).toNat := by
    apply Finset.sum_congr rfl
    intro row _
    rw [sourceWeight,packedWeightAt_eval]
  rw [weighted]
  exact sourceResidueWeights_truthBit src i x bit

end DepthReduction.Uniform.ShorResidueSource
