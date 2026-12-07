module

public import DepthReduction.Uniform.ShorResidueSourceScatter
public import DepthReduction.Uniform.ShorProductCandidateTape

/-! # Selected-residue lookup entries streamed directly from the source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan ShorUniform ShorCRTBankRank ShorProductCoefficientStream
open ShorProductExtensionPacking ShorProductCandidateTape ShorResidueWeights
open DepthReduction.Exact.ShorModExp

private def fieldCount : Query := smallConstant 4

private def width : Query :=
  .arithAt .add (.arithAt .add sourceRadix (.reindex sourceCRTBound (smallConstant 0)))
    (smallConstant 1)

noncomputable def truthTapeFor (src : Source) (i : Fin (oddBankSize src.crtBound)) : Input :=
  let j := sortedPermutation src.crtBound i
  truthTape (oddBankPrime src.crtBound j) (sourceGenerator.eval src.tape i.val)
    (oddBankModulus src.crtBound j) (src.exponentWidth*src.crtBound+1)

private def tIndex : Query := packedOffset 1 fieldCount.outputDegree
private def tRank : Query := packedRequest 1 fieldCount.outputDegree

private def before (n : ℕ) : Query := .arithAt .less tIndex (smallConstant n)

private def field : Query :=
  let atRank := fun q => Query.reindex q tRank
  let withMask := fun low high q => Query.arithAt .mul
    (.arithAt .sub (before high) (before low)) q
  .arithAt .add (.arithAt .mul (before 1) (atRank sourceCRTPrime))
    (.arithAt .add (withMask 1 2 (atRank sourceGenerator))
      (.arithAt .add (withMask 2 3 (atRank (.reindex sourceCRTModulus sourceCRTPrime)))
        (.arithAt .mul (.arithAt .sub (smallConstant 1) (before 3)) sourceRadix)))

theorem sourceRank_fit (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    i.val < (src.tape.length+2)^1 := by
  have h := i.isLt.trans_le (oddBankSize_bound src.crtBound)
  change i.val < 2*(src.exponentWidth*src.residueWidth+4)+1 at h
  rw [pow_one,src.tape_length]
  omega

private theorem width_eval (src : Source) (i : ℕ) :
    width.eval src.tape i = (src.exponentWidth*src.crtBound+1)+src.crtBound+1 := by
  change sourceRadix.eval src.tape i+sourceCRTBound.eval src.tape ((smallConstant 0).eval src.tape i)+
    (smallConstant 1).eval src.tape i = _
  rw [smallConstant_eval _ _ _ (by decide),smallConstant_eval _ _ _ (by decide),
    sourceCRTBound_eval,sourceRadix_eval]

private noncomputable def fieldValues (src : Source) (i : Fin (oddBankSize src.crtBound)) : List ℕ :=
  let j := sortedPermutation src.crtBound i
  [oddBankPrime src.crtBound j,sourceGenerator.eval src.tape i.val,oddBankModulus src.crtBound j,
    src.exponentWidth*src.crtBound+1]

private theorem fieldValues_length (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    (fieldValues src i).length = 4 := rfl

private theorem field_eval (src : Source) (i : Fin (oddBankSize src.crtBound)) (f : ℕ) (hf : f < 4) :
    field.eval src.tape (addressOf src.tape fieldCount.outputDegree i.val f) =
      (fieldValues src i)[f]'(by rwa [fieldValues_length]) := by
  let r := addressOf src.tape fieldCount.outputDegree i.val f
  let j := sortedPermutation src.crtBound i
  have fit : f < (src.tape.length+2)^fieldCount.outputDegree := by
    have bound := fieldCount.eval_lt src.tape i.val
    have four : fieldCount.eval src.tape i.val = 4 := smallConstant_eval _ _ _ (by decide)
    exact hf.trans (four ▸ bound)
  obtain ⟨rq,slot⟩ := packedSplit_eval 1 fieldCount.outputDegree src.tape i.val f
    (sourceRank_fit src i) fit
  have hslot : tIndex.eval src.tape r = f := slot
  have hrank : tRank.eval src.tape r = i.val := rq
  have hb (n : ℕ) (small : n < 32) :
      (before n).eval src.tape r = if f < n then 1 else 0 := by
    change (if tIndex.eval src.tape r < (smallConstant n).eval src.tape r then 1 else 0) = _
    rw [hslot,smallConstant_eval _ _ _ small]
  obtain ⟨hp,hq,_⟩ := sourceCRTFields_eval src i
  change (before 1).eval src.tape r * sourceCRTPrime.eval src.tape (tRank.eval src.tape r) +
    (((before 2).eval src.tape r-(before 1).eval src.tape r) *
      sourceGenerator.eval src.tape (tRank.eval src.tape r) +
      (((before 3).eval src.tape r-(before 2).eval src.tape r) *
        sourceCRTModulus.eval src.tape (sourceCRTPrime.eval src.tape (tRank.eval src.tape r))+
        ((smallConstant 1).eval src.tape r-(before 3).eval src.tape r)*sourceRadix.eval src.tape r)) = _
  rw [hb 1 (by decide),hb 2 (by decide),hb 3 (by decide),hrank,
    hp,show sourceCRTModulus.eval src.tape (oddBankPrime src.crtBound j) = oddBankModulus src.crtBound j
      from by rw [← hp]; exact hq,
    smallConstant_eval _ _ _ (by decide),sourceRadix_eval]
  interval_cases f <;> simp [fieldValues,j]

private theorem sourceParameterBounds (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    let j := sortedPermutation src.crtBound i
    (oddBankPrime src.crtBound j).Prime ∧ oddBankPrime src.crtBound j ≤ src.crtBound ∧
    sourceGenerator.eval src.tape i.val < oddBankModulus src.crtBound j ∧
    oddBankModulus src.crtBound j ≤ src.crtBound := by
  let j := sortedPermutation src.crtBound i
  obtain ⟨prime,_,small⟩ := oddBankPrime_properties
    (show 7 ≤ src.crtBound from by change 7 ≤ 2*(src.exponentWidth*src.residueWidth+4); omega) j
  have pK : oddBankPrime src.crtBound j ≤ src.crtBound :=
    (Nat.mem_primesLE.mp (Finset.mem_erase.mp
      ((Fintype.equivFin (OddBankPrime src.crtBound)).symm j).property).2).1
  exact ⟨prime,pK,(sourceGenerator_eval src i).1,small⟩

/-- On-demand unary parameter tape for one requested sorted CRT rank. -/
@[no_expose] def sourceTruthTape : Transducer := indexedUnaryBank 1 fieldCount width field

theorem sourceTruthTape_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 sourceTruthTape src.tape i.val = truthTapeFor src i := by
  let j := sortedPermutation src.crtBound i
  have count : fieldCount.eval src.tape i.val = 4 := smallConstant_eval _ _ _ (by decide)
  rw [sourceTruthTape,indexedUnaryBank_output _ _ _ _ _ _ (sourceRank_fit src i)]
  · rw [count,show List.range 4 = [0,1,2,3] from rfl]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    repeat rw [← addressOf]
    rw [field_eval src i 0 (by decide),field_eval src i 1 (by decide),
      field_eval src i 2 (by decide),field_eval src i 3 (by decide)]
    simp [fieldValues,truthTapeFor,truthTape,List.append_assoc]
  · rw [width_eval]
    omega
  · intro f hf
    rw [count] at hf
    rw [← addressOf,field_eval src i f hf,width_eval]
    obtain ⟨_,pq,gq,qK⟩ := sourceParameterBounds src i
    interval_cases f <;> simp only [fieldValues,List.getElem_cons_zero,List.getElem_cons_succ] <;> omega

/-- The request serializes the sorted rank, packed popcount, then output bit. -/
def truthPosition (t : Input) (rank count bit : ℕ) : ℕ :=
  addressOf t 8 rank (addressOf t 2 count bit)

private def requestedRank : Query := packedRequest 1 8
private def countBit : Query := packedOffset 1 8
private def requestedCount : Query := .reindex (packedRequest 6 2) countBit
private def requestedBit : Query := .reindex (packedOffset 6 2) countBit
private def localLength : Query := .reindex sourceTruthTape.lengthQuery requestedRank
private def localBit : Query := .arithAt .sub requestedBit (.arithAt .sub requestedBit localLength)
private def localPosition : Query :=
  .arithAt .add (.arithAt .mul requestedCount (.arithAt .add localLength (smallConstant 1))) localBit

/-- A fixed query for the truth bit at an arbitrary represented count.
The generator and radix are derived from the original source tape. -/
@[no_expose] def sourceTruthBit : Query :=
  .reindex (.pullbackIndexed 1 10 truthBitQuery sourceTruthTape.lengthQuery sourceTruthTape.bitQuery)
    (packAddress 10 requestedRank localPosition)

private theorem truthPosition_decode (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count bit : ℕ) (hc : count < (src.tape.length+2)^6) (hb : bit < (src.tape.length+2)^2) :
    let t := src.tape
    let r := truthPosition t i.val count bit
    requestedRank.eval t r = i.val ∧ requestedCount.eval t r = count ∧ requestedBit.eval t r = bit := by
  let t := src.tape
  have countFit : count < (t.length+2)^6 := hc
  have inner : addressOf t 2 count bit < (t.length+2)^8 := by
    have le := Query.requestAddress_lt (degree := 6) (tapeDegree := 2) (n := t.length)
      (request := count) (offset := bit) hb
    unfold Query.requestAddress at le
    rw [Nat.mod_eq_of_lt countFit] at le
    exact le
  obtain ⟨rank,rest⟩ := packedSplit_eval 1 8 t i.val (addressOf t 2 count bit) (sourceRank_fit src i) inner
  obtain ⟨ct,bt⟩ := packedSplit_eval 6 2 t count bit hc hb
  refine ⟨rank,?_,?_⟩
  · exact (congrArg ((packedRequest 6 2).eval t) rest).trans ct
  · exact (congrArg ((packedOffset 6 2).eval t) rest).trans bt

theorem sourceTruthBit_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count bit : ℕ) (hc : count < (src.tape.length+2)^6) (hb : bit < (src.tape.length+2)^2)
    (fits : ShorTables.packedPosition (truthTapeFor src i) count (min bit (truthTapeFor src i).length) <
      (src.tape.length+2)^10) :
    (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count bit)).testBit 0 =
      (truthBitQuery.eval (truthTapeFor src i)
        (ShorTables.packedPosition (truthTapeFor src i) count (min bit (truthTapeFor src i).length))).testBit 0 := by
  let t := src.tape
  let r := truthPosition t i.val count bit
  let m := truthTapeFor src i
  let d := ShorTables.packedPosition m count (min bit m.length)
  obtain ⟨hr,hc',hb'⟩ := truthPosition_decode src i count bit hc hb
  have len : localLength.eval t r = m.length := by
    have l := congrArg Input.length (sourceTruthTape_output src i)
    change sourceTruthTape.lengthQuery.eval t (i.val%(t.length+2)^1) = m.length at l
    rw [Nat.mod_eq_of_lt (sourceRank_fit src i)] at l
    change sourceTruthTape.lengthQuery.eval t (requestedRank.eval t r) = _
    rw [show requestedRank.eval t r = i.val from hr,l]
  have b : localBit.eval t r = min bit m.length := by
    change requestedBit.eval t r - (requestedBit.eval t r-localLength.eval t r) = _
    rw [show requestedBit.eval t r = bit from hb',len]
    omega
  have pos : localPosition.eval t r = d := by
    change requestedCount.eval t r * (localLength.eval t r+(smallConstant 1).eval t r) + localBit.eval t r = _
    rw [show requestedCount.eval t r = count from hc',len,b,smallConstant_eval _ _ _ (by decide)]
    change count*(m.length+1)+min bit m.length = (m.length+1)*count+min bit m.length
    rw [Nat.mul_comm count]
  have locAddr : (packAddress 10 requestedRank localPosition).eval t r = addressOf t 10 i.val d := by
    rw [packAddress_eval,show requestedRank.eval t r = i.val from hr,pos]
  let k := addressOf t 10 i.val d
  have rankFit : i.val < (t.length+2)^1 := sourceRank_fit src i
  have kEq : Query.requestAddress 1 10 t.length i.val d = k := by
    unfold k Query.requestAddress addressOf
    rw [Nat.mod_eq_of_lt rankFit]
  have kFit : k < (t.length+2)^(1+10) := by
    rw [← kEq]
    exact Query.requestAddress_lt fits
  obtain ⟨idx,loc⟩ := Query.requestAddress_decode (degree := 1) (request := i.val)
    (show d < (t.length+2)^10 from fits)
  rw [kEq,Nat.mod_eq_of_lt rankFit] at idx
  rw [kEq] at loc
  change ((Query.pullbackIndexed 1 10 truthBitQuery sourceTruthTape.lengthQuery
    sourceTruthTape.bitQuery).eval t ((packAddress 10 requestedRank localPosition).eval t r)).testBit 0 = _
  rw [locAddr,Query.eval,Nat.mod_eq_of_lt kFit,idx,loc]
  have tapeEq : (⟨sourceTruthTape.lengthQuery.eval t i.val,fun j =>
      (sourceTruthTape.bitQuery.eval t
        (Query.requestAddress 1 sourceTruthTape.lengthQuery.outputDegree t.length i.val j.val)).testBit 0⟩ :
      Input) = m := by
    have proof := sourceTruthTape_output src i
    unfold indexedOutput at proof
    rw [Nat.mod_eq_of_lt rankFit] at proof
    exact proof
  rw [tapeEq]

theorem sourceTruthBit_workspace : ∃ C, ∀ n, sourceTruthBit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,sourceTruthBit.workspaceBits_le⟩

/-- The count bank includes all counts in the padded occurrence bank. -/
def lookupRows (src : Source) : ℕ := src.exponentWidth*occurrenceBlock src+1

/-- Each prime power is at most the CRT bound. Use a common padded
output bank whose low bits contain its whole residue. -/
def lookupColumns (src : Source) : ℕ := src.crtBound+1

private theorem truthTape_length (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    let j := sortedPermutation src.crtBound i
    (truthTapeFor src i).length = oddBankPrime src.crtBound j+
      sourceGenerator.eval src.tape i.val+oddBankModulus src.crtBound j+
      (src.exponentWidth*src.crtBound+1)+4 := by
  simp [truthTapeFor,truthTape,Input.ofList,putNat]
  omega

private theorem lookupIndex_fits (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count bit : ℕ) (h : count < lookupRows src) :
    count < (src.tape.length+2)^6 ∧
    ShorTables.packedPosition (truthTapeFor src i) count (min bit (truthTapeFor src i).length) <
      (src.tape.length+2)^10 := by
  let B := src.tape.length+2
  let m := truthTapeFor src i
  have sz := src.tape_length
  have b4 : 4 ≤ B := by dsimp [B]; omega
  have rB : src.exponentWidth+1 ≤ B := by dsimp [B]; omega
  have kB : src.crtBound ≤ B := by
    change 2*(src.exponentWidth*src.residueWidth+4) ≤ src.tape.length+2
    omega
  have radB : src.exponentWidth*src.crtBound+1 ≤ B^2 := by
    rw [pow_two]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ kB) (show 1 ≤ B by omega)).trans
      (by simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right B rB)
  have countCap : count < B^6 := by
    have w := copyWidth_le src
    change count < src.exponentWidth*occurrenceBlock src+1 at h
    have le : count ≤ copyWidth src := by unfold copyWidth; omega
    exact (le.trans w).trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
  have tapeB : m.length+1 ≤ B^4 := by
    obtain ⟨_,pK,gq,qK⟩ := sourceParameterBounds src i
    have s := truthTape_length src i
    have small : m.length+1 ≤ 3*B+B^2+5 := by
      change (truthTapeFor src i).length+1 ≤ _
      rw [s]
      omega
    have lower : 4*B ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ b4
    have step : 3*B+B^2+5 ≤ 3*B^2 := by nlinarith
    have high : 3*B^2 ≤ B^4 := by
      rw [show B^4 = B^2*B^2 by ring]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact small.trans (step.trans high)
  refine ⟨countCap,?_⟩
  calc
    _ < (m.length+1)*(count+1) := by
      change (m.length+1)*count+min bit m.length < _
      rw [Nat.mul_add,mul_one]
      omega
    _ ≤ B^4*B^6 := Nat.mul_le_mul tapeB countCap
    _ = _ := by change B^4*B^6 = B^10; ring

theorem lookupColumn_fit (src : Source) (bit : ℕ) (hb : bit < lookupColumns src) :
    bit < (src.tape.length+2)^2 := by
  have sz := src.tape_length
  have fit : src.crtBound ≤ src.tape.length+2 := by
    change 2*(src.exponentWidth*src.residueWidth+4) ≤ src.tape.length+2
    omega
  change bit < src.crtBound+1 at hb
  exact (show bit ≤ src.tape.length+2 by omega).trans_lt (by nlinarith)

theorem sourceTruthBit_forCount (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count bit : ℕ) (h : count < lookupRows src) (hb : bit < lookupColumns src) :
    let j := sortedPermutation src.crtBound i
    let p := oddBankPrime src.crtBound j
    let g := sourceGenerator.eval src.tape i.val
    let q := oddBankModulus src.crtBound j
    let r := src.exponentWidth*src.crtBound+1
    (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count bit)).testBit 0 =
      ((p^(count%r)*g^(count/r))%q).testBit bit := by
  let j := sortedPermutation src.crtBound i
  let p := oddBankPrime src.crtBound j
  let g := sourceGenerator.eval src.tape i.val
  let q := oddBankModulus src.crtBound j
  let r := src.exponentWidth*src.crtBound+1
  let m := truthTapeFor src i
  obtain ⟨hc,haddr⟩ := lookupIndex_fits src i count bit h
  rw [sourceTruthBit_eval src i count bit hc (lookupColumn_fit src bit hb) haddr]
  have llen : m.length = p+g+q+r+4 := truthTape_length src i
  have qc : 0 < q := Nat.pow_pos (sourceParameterBounds src i).1.pos
  have range : count < (m.length+2)^3 := by
    have id : lookupRows src = r^2 := by unfold lookupRows occurrenceBlock r; ring
    rw [id] at h
    exact h.trans_le
      ((Nat.pow_le_pow_left (by omega : r ≤ m.length+2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
  change (truthBitQuery.eval (truthTape p g q r)
    (ShorTables.packedPosition m count (min bit m.length))).testBit 0 = _
  have rp : 0 < r := by dsimp [r]; omega
  have bitFit : min bit m.length < ShorTables.stride (truthTape p g q r) :=
    Nat.lt_succ_of_le (min_le_right _ _)
  have read := truthBitQuery_eval p g q r count (min bit m.length) qc rp range bitFit
  change (truthBitQuery.eval (truthTape p g q r)
    (ShorTables.packedPosition (truthTape p g q r) count (min bit m.length))).testBit 0 =
    ((p^(count%r)*g^(count/r))%q).testBit bit
  rw [show (truthBitQuery.eval (truthTape p g q r)
    (ShorTables.packedPosition (truthTape p g q r) count (min bit m.length))).testBit 0 = _
    from read]
  by_cases fit : bit ≤ m.length
  · rw [min_eq_left fit]
  · have small : (p^(count%r)*g^(count/r))%q < 2^m.length :=
      ((Nat.mod_lt _ qc).trans_le (by omega : q ≤ m.length)).trans Nat.lt_two_pow_self
    change ((p^(count%r)*g^(count/r))%q).testBit (min bit m.length) = _
    rw [min_eq_right (by omega),Nat.testBit_lt_two_pow small,Nat.testBit_lt_two_pow
      (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- At the actual population count produced by the source-driven scatter,
the streamed lookup gives the corresponding selected-product residue. -/
theorem sourceTruthBit_onExponent (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (bit : ℕ) (hb : bit < lookupColumns src) :
    let j := sortedPermutation src.crtBound i
    let weights (row : Fin src.exponentWidth) := sourceWeight src i.val row.val
    let count := DepthReduction.Exact.WeightProbe.weight
      (fun k => ((ShorWeightedCopy.rowOrigin (block := occurrenceBlock src) weights k).map x).getD false)
    (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count bit)).testBit 0 =
      (selectedProduct src.factor x % oddBankModulus src.crtBound j).testBit bit := by
  let weights (row : Fin src.exponentWidth) := sourceWeight src i.val row.val
  let count := DepthReduction.Exact.WeightProbe.weight
    (fun k => ((ShorWeightedCopy.rowOrigin (block := occurrenceBlock src) weights k).map x).getD false)
  have sum : count = ∑ row, weights row*(x row).toNat := emitSourceScatter_weight src i x
  have h : count < lookupRows src := by
    rw [sum]
    have le : (∑ row, weights row*(x row).toNat) ≤ ∑ _ : Fin src.exponentWidth, occurrenceBlock src := by
      apply Finset.sum_le_sum
      intro j _
      cases hx : x j
      · simp
      · simpa only [hx,Bool.toNat_true,mul_one] using sourceWeight_le src i j
    simpa [lookupRows] using Nat.lt_succ_of_le le
  obtain ⟨hc,hpacked⟩ := lookupIndex_fits src i count bit h
  change (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count bit)).testBit 0 = _
  rw [sourceTruthBit_eval src i count bit hc (lookupColumn_fit src bit hb) hpacked]
  exact emitSourceScatter_truthBit src i x bit

end DepthReduction.Uniform.ShorResidueSource
