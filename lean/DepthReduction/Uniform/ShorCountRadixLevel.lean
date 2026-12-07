module

public import DepthReduction.Uniform.ShorCountScale
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.ShorWideStream
public import DepthReduction.Uniform.TerminalNamedCutPipeline

/-! # Source-driven radix fanout at a recursion level -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountRadixLevel

open CircuitCode ShorCountScale ShorCountPrepRadix ShorWideStream
open TerminalNamedCut TerminalSerializedChain ShorProductExtensionPacking
open ShorProductCoefficientStream SerializedScan

private def tapeLength : Query := .counter ⟨0,1,.set 0 .length⟩

private theorem tapeLength_eval (t : Input) (i : ℕ) : tapeLength.eval t i = t.length := by
  change t.length%(t.length+2)^2 = t.length
  exact Nat.mod_eq_of_lt (by nlinarith)

/-- Read-only view of the selected level's exponent. The blank suffix
keeps the virtual input capacity large enough for its radix. -/
@[no_expose] def radixLevelTape (F : ℕ) : Transducer :=
  let d := tapeLength.outputDegree
  ⟨tapeLength,.arithAt .less (packedOffset 1 d)
    (.reindex (radixDigitsQuery F) (packedRequest 1 d))⟩

theorem radixLevelTape_output (F : ℕ) (positive : 0 < F) (t : Input)
    (size : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    let b := radixDigits F t.length i
    indexedOutput 1 (radixLevelTape F) t i =
      Input.ofList (putNat b ++ List.replicate (t.length-(b+1)) false) := by
  let b := radixDigits F t.length i
  let pad := List.replicate (t.length-(b+1)) false
  let view := indexedOutput 1 (radixLevelTape F) t i
  have rad : 2^b ≤ t.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.div_le_self ..).trans (levelExponent_le F _ i positive))).trans
        (Nat.log2_self_le (by omega))
  have bFit : b+1 ≤ t.length := (Nat.lt_two_pow_self (n := b)).trans_le rad
  have iFit : i < t.length+2 := by have := Nat.log2_le_self t.length; omega
  have a : view.length = t.length := by
    change tapeLength.eval t (i%(t.length+2)^1) = t.length
    exact tapeLength_eval _ _
  have z : (Input.ofList (putNat b ++ pad)).length = t.length := by
    simp [Input.ofList,putNat,pad]
    omega
  change view = Input.ofList (putNat b ++ pad)
  apply Input.eq_of_read (a.trans z.symm)
  intro j
  by_cases hit : j < t.length
  · have jFit : j < (t.length+2)^tapeLength.outputDegree := by
      change j < (t.length+2)^2
      nlinarith
    let d := tapeLength.outputDegree
    obtain ⟨request,offset⟩ := packedSplit_eval 1 d t i j (by simpa using iFit) jFit
    have address : Query.requestAddress 1 d t.length i j = addressOf t d i j := by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt iFit]
    have out : view.read j = decide (j < b) := by
      rw [Input.read,dite_eq_left (by rwa [a])]
      change ((if (packedOffset 1 d).eval t (Query.requestAddress 1 d t.length i j) <
          (radixDigitsQuery F).eval t ((packedRequest 1 d).eval t (Query.requestAddress 1 d t.length i j))
        then 1 else 0) : ℕ).testBit 0 = _
      rw [address,request,offset,radixDigitsQuery_eval F positive t size i fit]
      change ((if j < b then 1 else 0) : ℕ).testBit 0 = _
      split <;> simp_all
    rw [out]
    by_cases hj : j ≤ b
    · simpa using (read_unary_field [] pad b j hj).symm
    · have lengthList : (putNat b ++ pad).length = t.length := z
      have inside : j < (putNat b ++ pad).length := lengthList.symm ▸ hit
      rw [Input.read,dite_eq_left (by rwa [z])]
      change decide (j < b) = (putNat b ++ pad)[j]'inside
      rw [List.getElem_append_right (by simp [putNat]; omega)]
      simp [pad,show ¬j < b by omega]
  · rw [Input.read,dite_eq_right (by rwa [a]),Input.read,dite_eq_right (by rwa [z])]

/-- Given the original size and a bounded recursion-level index, emit
the actual forward (or erasing) radix clock. -/
def emitRadixAtLevel (F : ℕ) : Transducer :=
  indexedComp 1 (emitRadix logicalWidthQuery) (radixLevelTape F)

theorem emitRadixAtLevel_output (F : ℕ) (positive : 0 < F) (t : Input)
    (size : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    indexedOutput 1 (emitRadixAtLevel F) t i = Input.ofList (layerCode (radixDigits F t.length i)).bits := by
  let b := radixDigits F t.length i
  let pad := List.replicate (t.length-(b+1)) false
  have iFit : i < (t.length+2)^1 := by
    rw [pow_one]; have := Nat.log2_le_self t.length; omega
  have exponent : logicalWidthQuery.eval (Input.ofList (putNat b ++ pad)) 0 = b :=
    readFirstUnary b pad
  have radix : 2^b ≤ t.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.div_le_self ..).trans (levelExponent_le F _ i positive))).trans
        (Nat.log2_self_le (by omega))
  rw [emitRadixAtLevel,indexedComp_output _ _ _ _ _ iFit,radixLevelTape_output F positive t size i fit]
  apply emitRadix_output _ _ b exponent
  simp [Input.ofList,putNat,pad]
  omega

theorem emitRadixAtLevel_roundtrip (F : ℕ) (positive : 0 < F) (t : Input)
    (size : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    let b := radixDigits F t.length i
    CircuitCode.parse ((indexedOutput 1 (emitRadixAtLevel F) t i).toList) = some (layerCode b) ∧
      (layerCode b).decode = some [layer b] := by
  exact ⟨by rw [emitRadixAtLevel_output F positive t size i fit,Input.toList_ofList,CircuitCode.parse_bits],
    layerCode_decode _⟩

theorem emitRadixAtLevel_workspace (F : ℕ) :
    ∃ C, ∀ n, (emitRadixAtLevel F).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitRadixAtLevel F).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountRadixLevel
