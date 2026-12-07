module

public import DepthReduction.Uniform.ShorResidueSourceTruth
public import DepthReduction.Uniform.ShorParityComposition
public import DepthReduction.Uniform.ShorProductReciprocalRows

/-! # Serialized clean selected-residue lookup

A rectangular table is evaluated on demand, directly from the original
source. The native lookup preserves replicated one-hot input flags,
XORs the residue bits into the output and clears its private occurrences.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CoherentWrite CircuitCode SerializedScan ShorUniform ShorProductCoefficientStream
open ShorProductExtensionPacking ShorProductCandidateTape ShorProductReciprocalRows
open ShorParityEmit ShorWeightedCopy ShorFinalEmit
open DepthReduction.Exact.ShorModExp

private def bound : Query := .reindex sourceCRTBound (smallConstant 0)
private def block : Query := .arithAt .add bound (.arithAt .mul sourceRadix bound)
private def rowCount : Query :=
  .arithAt .add (.arithAt .mul factorCount block) (smallConstant 1)
private def columnCount : Query := .arithAt .add bound (smallConstant 1)
private def area : Query := .arithAt .mul rowCount columnCount

private theorem bound_eval (src : Source) (i : ℕ) :
    bound.eval src.tape i = src.crtBound := by
  change sourceCRTBound.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),sourceCRTBound_eval]

private theorem block_eval (src : Source) (i : ℕ) :
    block.eval src.tape i = occurrenceBlock src := by
  change bound.eval src.tape i + sourceRadix.eval src.tape i*bound.eval src.tape i = _
  rw [bound_eval,sourceRadix_eval,occurrenceBlock]

private theorem rowCount_eval (src : Source) (i : ℕ) : rowCount.eval src.tape i = lookupRows src := by
  change factorCount.eval src.tape i*block.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [factorCount_eval,block_eval,smallConstant_eval _ _ _ (by decide),lookupRows]

private theorem columnCount_eval (src : Source) (i : ℕ) :
    columnCount.eval src.tape i = lookupColumns src := by
  change bound.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [bound_eval,smallConstant_eval _ _ _ (by decide),lookupColumns]

private theorem area_eval (src : Source) (i : ℕ) : area.eval src.tape i = lookupRows src*lookupColumns src := by
  change rowCount.eval src.tape i*columnCount.eval src.tape i = _
  rw [rowCount_eval,columnCount_eval]

abbrev lookupCells (src : Source) := lookupRows src*lookupColumns src

/-- The mask is row-major by packed count and residue bit. -/
def lookupMask (src : Source) (i : Fin (oddBankSize src.crtBound))
    (k : Fin (lookupRows src*lookupColumns src)) : Bool :=
  (sourceTruthBit.eval src.tape
    (truthPosition src.tape i.val (k.val/lookupColumns src) (k.val%lookupColumns src))).testBit 0

private def incidenceRank : Query := packedRequest 1 area.outputDegree
private def incidenceSlot : Query := packedOffset 1 area.outputDegree
private def incidenceCount : Query := .arithAt .div incidenceSlot columnCount
private def incidenceBit : Query := .arithAt .mod incidenceSlot columnCount

@[no_expose] def residueIncidence : Transducer :=
  ⟨area,.reindex sourceTruthBit
    (packAddress 8 incidenceRank (packAddress 2 incidenceCount incidenceBit))⟩

theorem residueIncidence_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 residueIncidence src.tape i.val =
      ⟨lookupRows src*lookupColumns src,lookupMask src i⟩ := by
  let t := src.tape
  let out := indexedOutput 1 residueIncidence t i.val
  let expected : Input := ⟨lookupRows src*lookupColumns src,lookupMask src i⟩
  have len : out.length = expected.length := by
    change area.eval t (i.val%(t.length+2)^1) = lookupRows src*lookupColumns src
    rw [Nat.mod_eq_of_lt (sourceRank_fit src i),area_eval]
  apply Input.eq_of_read len
  intro j
  by_cases hj : j < expected.length
  · have inside : j < out.length := (congrArg (fun n => j < n) len).mpr hj
    have jFit : j < (t.length+2)^area.outputDegree := by
      change j < area.eval t (i.val%(t.length+2)^1) at inside
      exact inside.trans (area.eval_lt t _)

    rw [Input.read,dite_eq_left inside,Input.read,dite_eq_left hj]
    let rq := addressOf t area.outputDegree i.val j
    have addr : Query.requestAddress 1 area.outputDegree t.length i.val j = rq := by
      unfold rq addressOf Query.requestAddress
      rw [Nat.mod_eq_of_lt (show i.val < (t.length+2)^1 from sourceRank_fit src i)]
    obtain ⟨rank,slot⟩ := packedSplit_eval 1 area.outputDegree t i.val j (sourceRank_fit src i) jFit
    have hi : incidenceSlot.eval t rq = j := slot
    have row : incidenceCount.eval t rq = j/lookupColumns src := by
      change incidenceSlot.eval t rq / columnCount.eval t rq = _
      rw [hi,columnCount_eval]
    have bit : incidenceBit.eval t rq = j%lookupColumns src := by
      change incidenceSlot.eval t rq % columnCount.eval t rq = _
      rw [hi,columnCount_eval]
    change (sourceTruthBit.eval t ((packAddress 8 incidenceRank
      (packAddress 2 incidenceCount incidenceBit)).eval t
        (Query.requestAddress 1 area.outputDegree t.length i.val j))).testBit 0 = lookupMask src i ⟨j,hj⟩
    rw [addr,packAddress_eval,packAddress_eval,show incidenceRank.eval t rq = i.val from rank,row,bit]
    rfl
  · rw [Input.read,dite_eq_right (show ¬ j < out.length by rwa [len]),Input.read,dite_eq_right hj]

/-- Compose a local transducer with an input selected by a one-coordinate
request on the original read-only tape. -/
@[no_expose] def indexedComp (outer inner : Transducer) : Transducer :=
  let l := Query.pullbackAt 1 outer.lengthQuery inner.lengthQuery inner.bitQuery
  ⟨l,.pullbackIndexed 1 l.outputDegree outer.bitQuery inner.lengthQuery inner.bitQuery⟩

theorem indexedComp_output (outer inner : Transducer) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^1) :
    indexedOutput 1 (indexedComp outer inner) t r = outer.output (indexedOutput 1 inner t r) := by
  let m := indexedOutput 1 inner t r
  let out := indexedOutput 1 (indexedComp outer inner) t r
  let l := Query.pullbackAt 1 outer.lengthQuery inner.lengthQuery inner.bitQuery
  let d := l.outputDegree
  have lenE : l.eval t r = (outer.output m).length := rfl
  have lens : out.length = (outer.output m).length := by
    change l.eval t (r%(t.length+2)^1) = _
    rw [Nat.mod_eq_of_lt fit,lenE]
  apply Input.eq_of_read lens
  intro j
  by_cases inside : j < (outer.output m).length
  · have inOut : j < out.length := lens ▸ inside
    have jFit : j < (t.length+2)^d := by
      rw [← lenE] at inside
      exact inside.trans (l.eval_lt t r)
    rw [Input.read,dite_eq_left inOut,Input.read,dite_eq_left inside]
    let k := Query.requestAddress 1 d t.length r j
    change ((Query.pullbackIndexed 1 d outer.bitQuery inner.lengthQuery inner.bitQuery).eval
      t k).testBit 0 = (outer.bitQuery.eval m j).testBit 0
    obtain ⟨req,off⟩ := Query.requestAddress_decode (degree := 1) (request := r) jFit
    have kFit : k < (t.length+2)^(1+d) := Query.requestAddress_lt jFit
    rw [Query.eval,Nat.mod_eq_of_lt kFit,show k/(t.length+2)^d = r%(t.length+2)^1 from req,
      show k%(t.length+2)^d = j from off,Nat.mod_eq_of_lt fit]
    simp only [m,indexedOutput]
    rw [Nat.mod_eq_of_lt fit]
  · rw [Input.read,dite_eq_right (show ¬ j < out.length by rwa [lens]),Input.read,dite_eq_right inside]

private def extraWires : Transducer := ⟨columnCount,smallConstant 1⟩

private theorem extraWires_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 extraWires src.tape i.val = Input.ofList (List.replicate (lookupColumns src) true) := by
  let t := src.tape
  let out := indexedOutput 1 extraWires t i.val
  have len : out.length = lookupColumns src := columnCount_eval _ _
  apply Input.eq_of_read (len.trans (by simp [Input.ofList]))
  intro j
  by_cases hj : j < lookupColumns src
  · rw [Input.read,dite_eq_left (show j < out.length by rwa [len]),Input.read,
      dite_eq_left (show j < (Input.ofList (List.replicate (lookupColumns src) true)).length
        by simpa [Input.ofList] using hj)]
    change ((smallConstant 1).eval t _).testBit 0 = _
    rw [smallConstant_eval _ _ _ (by decide)]
    simp [Input.ofList]
  · rw [Input.read,dite_eq_right (show ¬ j < out.length by rwa [len]),Input.read,
      dite_eq_right (show ¬ j < (Input.ofList (List.replicate (lookupColumns src) true)).length
        by simpa [Input.ofList] using hj)]

private def residueMask : Transducer := indexedAppend 1 extraWires (indexedComp emitMask residueIncidence)

def lookupMaskCode (src : Source) (i : Fin (oddBankSize src.crtBound)) : CircuitCode :=
  layerCode (lookupCells src+lookupCells src+lookupColumns src) (rowRecords 1 (fun k => (lookupMask src i k).toNat))

private theorem residueMask_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 residueMask src.tape i.val = Input.ofList (lookupMaskCode src i).bits := by
  rw [residueMask,indexedAppend_output _ _ _ _ _ (sourceRank_fit src i),extraWires_output]
  rw [indexedComp_output _ _ _ _ (sourceRank_fit src i),residueIncidence_output,emitMask_output,
    Input.append_ofList]
  have w : occurrenceWeights (⟨lookupCells src,lookupMask src i⟩ : Input) =
      fun k => (lookupMask src i k).toNat := by
    funext k
    simp [occurrenceWeights,Input.read,k.isLt]
  change Input.ofList (List.replicate (lookupColumns src) true ++
    (layerCode (lookupCells src+lookupCells src*1) (rowRecords 1 (occurrenceWeights
      (⟨lookupCells src,lookupMask src i⟩ : Input)))).bits) = _
  simp only [w,lookupMaskCode,layerCode,CircuitCode.bits,putNat,Nat.mul_one,List.append_assoc]
  rw [← List.append_assoc (List.replicate (lookupColumns src) true),← List.replicate_add,
    Nat.add_comm (lookupColumns src)]

private def gatherDimensions : Transducer :=
  indexedAppend 1 (indexedUnary 1 area)
    (indexedAppend 1 (indexedUnary 1 rowCount) (indexedUnary 1 columnCount))

private def residueGather : Transducer := indexedComp ShorParityEmit.emit gatherDimensions

private theorem residueGather_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 residueGather src.tape i.val =
      Input.ofList (schedule (lookupCells src) (lookupRows src) (lookupColumns src)).bits := by
  have h := sourceRank_fit src i
  rw [residueGather,indexedComp_output _ _ _ _ h,gatherDimensions,
    indexedAppend_output _ _ _ _ _ h,indexedAppend_output _ _ _ _ _ h,
    indexedUnary_output _ _ _ _ h,indexedUnary_output _ _ _ _ h,indexedUnary_output _ _ _ _ h,
    area_eval,rowCount_eval,columnCount_eval,Input.append_ofList,Input.append_ofList]
  simpa only [lookupCells,dimensions,List.append_assoc] using
    emit_output (lookupCells src) (lookupRows src) (lookupColumns src)

private def indexedSerial (l r : Transducer) : Transducer :=
  indexedComp serialTransducer (indexedAppend 1 l r)

private theorem indexedSerial_output (l r : Transducer) (t : Input) (i : ℕ)
    (fit : i < (t.length+2)^1) (p q : CircuitCode) (w : p.width = q.width)
    (left : indexedOutput 1 l t i = Input.ofList p.bits)
    (right : indexedOutput 1 r t i = Input.ofList q.bits) :
    indexedOutput 1 (indexedSerial l r) t i = Input.ofList
      (⟨p.width,p.clocks++q.clocks⟩ : CircuitCode).bits := by
  rw [indexedSerial,indexedComp_output _ _ _ _ fit,indexedAppend_output _ _ _ _ _ fit,
    left,right,Input.append_ofList]
  simpa only [Transducer.compute,Input.ofList_toList] using
    congrArg Input.ofList (serialTransducer_compute p q w)

/-- Emit the phase-exact mask, parity gather and inverse mask from the
original square table, at the requested bank rank. -/
@[no_expose] def emitResidueLookup : Transducer :=
  indexedSerial (indexedSerial residueMask residueGather) residueMask

def residueLookupCode (src : Source) (i : Fin (oddBankSize src.crtBound)) : CircuitCode :=
  ⟨lookupCells src+lookupCells src+lookupColumns src,
    (lookupMaskCode src i).clocks ++ (schedule (lookupCells src) (lookupRows src) (lookupColumns src)).clocks ++
      (lookupMaskCode src i).clocks⟩

theorem emitResidueLookup_output (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    indexedOutput 1 emitResidueLookup src.tape i.val = Input.ofList (residueLookupCode src i).bits := by
  let p := lookupMaskCode src i
  let q := schedule (lookupCells src) (lookupRows src) (lookupColumns src)
  have a := indexedSerial_output residueMask residueGather src.tape i.val (sourceRank_fit src i) p q rfl
    (residueMask_output src i) (residueGather_output src i)
  exact indexedSerial_output _ _ src.tape i.val (sourceRank_fit src i)
    ⟨p.width,p.clocks++q.clocks⟩ p rfl a (residueMask_output src i)

theorem emitResidueLookup_workspace :
    ∃ C, ∀ n, emitResidueLookup.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitResidueLookup.workspaceBits_le⟩

@[no_expose] noncomputable def residueLookupProgram (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    Program (Fin (lookupCells src+lookupCells src+lookupColumns src)) :=
  [maskLayer (lookupRows src) (lookupColumns src) (lookupMask src i)] ++
    nativeProgram (lookupCells src) (lookupRows src) (lookupColumns src) ++
      [maskLayer (lookupRows src) (lookupColumns src) (lookupMask src i)]

theorem residueLookupCode_decode (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    (residueLookupCode src i).decode = some (residueLookupProgram src i) := by
  have m := maskLayer_decode (lookupRows src) (lookupColumns src) (lookupMask src i)
  have g := schedule_decode (lookupCells src) (lookupRows src) (lookupColumns src)
  change (lookupMaskCode src i).clocks.mapM (decodeClock (lookupCells src+lookupCells src+lookupColumns src)) = _ at m
  change (schedule (lookupCells src) (lookupRows src) (lookupColumns src)).clocks.mapM
    (decodeClock (lookupCells src+lookupCells src+lookupColumns src)) = _ at g
  change ((lookupMaskCode src i).clocks ++
    (schedule (lookupCells src) (lookupRows src) (lookupColumns src)).clocks ++
    (lookupMaskCode src i).clocks).mapM (decodeClock (lookupCells src+lookupCells src+lookupColumns src)) = _
  rw [List.mapM_append,List.mapM_append,m,g]
  rfl

/-- Decoding the emitted clocks gives exact clean XOR into the residue
target bank for arbitrary joint amplitudes on row copies and targets. -/
theorem emitResidueLookup_roundtrip (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    let e := layout (lookupCells src) (lookupRows src) (lookupColumns src)
    read (indexedOutput 1 emitResidueLookup src.tape i.val).toList =
      some ⟨lookupCells src+lookupCells src+lookupColumns src,residueLookupProgram src i⟩ ∧
      depth (residueLookupProgram src i) = 5 ∧
      ∀ ψ : Ket (Fin (lookupCells src) ⊕ Fin (lookupColumns src)),
        run (residueLookupProgram src i) (relabel e (cleanOccurrences ψ)) =
          relabel e (cleanOccurrences (ψ ∘ maskedMove (r := lookupRows src) (c := lookupColumns src) (lookupMask src i))) := by
  refine ⟨?_,?_ ,maskedParity_rect_clean (lookupRows src) (lookupColumns src) (lookupMask src i)⟩
  · rw [emitResidueLookup_output,Input.toList_ofList,read_bits,residueLookupCode_decode]
    rfl
  · simp only [residueLookupProgram,depth,List.length_append,List.length_singleton]
    exact congrArg (fun d => 1+d+1) (nativeProgram_depth (lookupCells src) (lookupRows src) (lookupColumns src))

theorem lookupMask_pair (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count : Fin (lookupRows src)) (bit : Fin (lookupColumns src)) :
    lookupMask src i (finProdFinEquiv (count,bit)) =
      (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count.val bit.val)).testBit 0 := by
  let c := lookupColumns src
  have cp : 0 < c := Nat.zero_lt_of_lt bit.isLt
  have divide : (bit.val+c*count.val)/c = count.val := by
    rw [Nat.add_mul_div_left _ _ cp,Nat.div_eq_of_lt bit.isLt,Nat.zero_add]
  have modulo : (bit.val+c*count.val)%c = bit.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bit.isLt]
  unfold lookupMask
  change (sourceTruthBit.eval src.tape
    (truthPosition src.tape i.val ((bit.val+c*count.val)/c) ((bit.val+c*count.val)%c))).testBit 0 = _
  rw [divide,modulo]

/-- On exactly one flagged count row, column parity reads that row. -/
theorem lookupXor_onCount (src : Source) (i : Fin (oddBankSize src.crtBound))
    (count : Fin (lookupRows src)) (x : Bits (Fin (lookupCells src) ⊕ Fin (lookupColumns src)))
    (replicated : ∀ r : Fin (lookupRows src), ∀ b : Fin (lookupColumns src),
      x (.inl (finProdFinEquiv (r,b))) = decide (r = count))
    (bit : Fin (lookupColumns src)) :
    maskedMove (r := lookupRows src) (c := lookupColumns src) (lookupMask src i) x (.inr bit) =
      xor (x (.inr bit)) ((sourceTruthBit.eval src.tape
        (truthPosition src.tape i.val count.val bit.val)).testBit 0) := by
  rw [maskedMove_column]
  have pick : (∑ r : Fin (lookupRows src), (lookupMask src i (finProdFinEquiv (r,bit)) &&
      x (.inl (finProdFinEquiv (r,bit)))).toNat) =
      (lookupMask src i (finProdFinEquiv (count,bit))).toNat := by
    rw [Finset.sum_eq_single count]
    · simp [replicated]
    · intro r _ ne
      simp [replicated,ne]
    · simp
  rw [pick,lookupMask_pair]
  cases (sourceTruthBit.eval src.tape (truthPosition src.tape i.val count.val bit.val)).testBit 0 <;> rfl

/-- The one-hot row reached from a selected exponent gives exactly
the selected-product residue bits when the private bank is clean. -/
theorem lookupXor_onExponent (src : Source) (i : Fin (oddBankSize src.crtBound))
    (exponent : Fin src.exponentWidth → Bool) (count : Fin (lookupRows src))
    (num : count.val = DepthReduction.Exact.WeightProbe.weight
      (fun k => ((rowOrigin (block := occurrenceBlock src)
        (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val) k).map exponent).getD false))
    (x : Bits (Fin (lookupCells src) ⊕ Fin (lookupColumns src)))
    (replicated : ∀ r : Fin (lookupRows src), ∀ b : Fin (lookupColumns src),
      x (.inl (finProdFinEquiv (r,b))) = decide (r = count))
    (bit : Fin (lookupColumns src)) :
    let j := ShorCRTBankRank.sortedPermutation src.crtBound i
    maskedMove (r := lookupRows src) (c := lookupColumns src) (lookupMask src i) x (.inr bit) =
      xor (x (.inr bit)) ((selectedProduct src.factor exponent % oddBankModulus src.crtBound j).testBit bit.val) := by
  rw [lookupXor_onCount src i count x replicated bit,num]
  rw [sourceTruthBit_onExponent src i exponent bit.val bit.isLt]

theorem residueLookupWidth_le (src : Source) : lookupCells src+lookupCells src+lookupColumns src ≤
    (src.tape.length+2)^9 := by
  let B := src.tape.length+2
  have n := src.tape_length
  have B3 : 3 ≤ B := by dsimp [B]; omega
  have cols : lookupColumns src ≤ B^2 := by
    exact (Nat.succ_le_of_lt (lookupColumn_fit src src.crtBound
      (show src.crtBound < src.crtBound+1 by omega)))
  have rows : lookupRows src ≤ B^6 := by
    have w : copyWidth src ≤ B^5 := copyWidth_le src
    have p : 1 ≤ B^5 := Nat.one_le_pow _ _ (by omega)
    have h : lookupRows src ≤ B^5+1 := calc
      _ ≤ copyWidth src+1 := by unfold lookupRows copyWidth; omega
      _ ≤ _ := Nat.add_le_add_right w 1
    have step : B^5+1 ≤ B^5*B := by
      calc
        _ ≤ B^5+B^5 := Nat.add_le_add_left p _
        _ = B^5*2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact h.trans (by simpa only [← pow_succ] using step)
  have are : lookupCells src ≤ B^8 := by
    unfold lookupCells
    exact (Nat.mul_le_mul rows cols).trans_eq (by ring)
  have enough : lookupColumns src ≤ lookupCells src := by
    unfold lookupCells
    exact Nat.le_mul_of_pos_left _ (by unfold lookupRows; omega)
  calc
    _ ≤ lookupCells src+lookupCells src+lookupCells src := Nat.add_le_add_left enough _
    _ = 3*lookupCells src := by ring
    _ ≤ B*B^8 := Nat.mul_le_mul B3 are
    _ = _ := by change B*B^8 = B^9; ring

end DepthReduction.Uniform.ShorResidueSource
