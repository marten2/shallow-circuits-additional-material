module

public import DepthReduction.Uniform.ShorCRTEqualityComparisonEmit
public import DepthReduction.Uniform.LiteralTape

/-! # Emit comparisons at the correction quotient width

The comparator reads only its source dimensions. Derive a virtual
all-zero source whose CRT address width is the physical quotient width.
The smallest quotient width has a fixed native implementation.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionComparisonEmit

open Circuit CircuitCode ShorUniform ShorRawCRTArm ShorWideCorrectionTape ShorPowerTape
open TerminalSeedSerialize
open Exact.ShorModExp

/-- Number of quotient bits actually used by the CRT correction. -/
abbrev quotientWidth (src : Source) := Nat.clog 2 (oddBankSize src.crtBound+1)+1

private theorem threeOddPrimes (K : ℕ) (large : 7 ≤ K) : 3 ≤ oddBankSize K := by
  let small : Finset ℕ := {3,5,7}
  have sub : small ⊆ (Nat.primesLE K).erase 2 := by
    intro p hp
    simp only [small,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;>
      exact Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨by omega,by decide⟩⟩
  rw [oddBankSize,Fintype.card_coe]
  exact (show 3 = small.card from by decide).le.trans (Finset.card_le_card sub)

theorem quotientWidth_min (src : Source) : 3 ≤ quotientWidth src := by
  have large : 7 ≤ src.crtBound := by unfold Source.crtBound; omega
  have sites := threeOddPrimes src.crtBound large
  have low : 2 ≤ Nat.clog 2 (oddBankSize src.crtBound+1) := by
    by_contra! small
    have le : Nat.clog 2 (oddBankSize src.crtBound+1) ≤ 1 := by omega
    have bad := (Nat.clog_le_iff_le_pow (by decide : (1:ℕ)<2)).mp le
    omega
  change 3 ≤ Nat.clog 2 (oddBankSize src.crtBound+1)+1
  omega

private def syntheticRows (q : ℕ) : ℕ := (2^q/2-8)/2

private def syntheticSource (q : ℕ) : Source :=
  ⟨syntheticRows q,1,0,fun _ => false⟩

private theorem syntheticAddressWidth (q : ℕ) (large : 4 ≤ q) :
    addressWidth (syntheticSource q) = q := by
  let z := 2^(q-4)
  have p : 0 < z := Nat.two_pow_pos _
  have full : 2^q = 16*z := by
    dsimp [z]
    conv_lhs => rw [← show q-4+4 = q by omega,pow_add]
    exact Nat.mul_comm _ _
  have half : 2^(q-1) = 8*z := by
    dsimp [z]
    conv_lhs => rw [← show q-4+3 = q-1 by omega,pow_add]
    exact Nat.mul_comm _ _
  have K : (syntheticSource q).crtBound = 2^(q-1) := by
    change 2*(syntheticRows q*1+4) = _
    rw [syntheticRows,full,half]
    omega
  change Nat.clog 2 ((syntheticSource q).crtBound+1) = q
  rw [K]
  have upper : 2^(q-1)+1 ≤ 2^q := by rw [full,half]; omega
  apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide : (1:ℕ)<2)).mpr upper)
  by_contra! small
  have lp : Nat.clog 2 (2^(q-1)+1) ≤ q-1 := by omega
  have bad := (Nat.clog_le_iff_le_pow (by decide : (1:ℕ)<2)).mp lp
  omega

private def syntheticRowQuery : Query :=
  .arithAt .div (.arithAt .sub (.arithAt .div sourceCorrectionRows (smallQuery 2))
    (smallQuery 8)) (smallQuery 2)

private theorem syntheticRowQuery_eval (src : Source) :
    syntheticRowQuery.eval src.tape 0 = syntheticRows (quotientWidth src) := by
  change (sourceCorrectionRows.eval src.tape 0/(smallQuery 2).eval src.tape 0-
    (smallQuery 8).eval src.tape 0)/(smallQuery 2).eval src.tape 0 = _
  rw [smallQuery_eval,smallQuery_eval,sourceCorrectionRows_eval]
  rfl

private def zeroCount : Query := .arithAt .add (.arithAt .mul (smallQuery 3) syntheticRowQuery) (smallQuery 10)

private def emitSyntheticSource : Transducer :=
  (emitUnary syntheticRowQuery).append ((emitUnary (smallQuery 1)).append (blankLength zeroCount))

private theorem allZero_output (q : Query) (t : Input) :
    (blankLength q).output t = Input.ofList (List.replicate (q.eval t 0) false) := by
  apply Input.eq_of_read (by simp [blankLength,Transducer.output,Input.ofList])
  intro i
  have len : ((blankLength q).output t).length = q.eval t 0 := rfl
  by_cases h : i < q.eval t 0
  · have fit : i < (Input.ofList (List.replicate (q.eval t 0) false)).length := by simpa [Input.ofList] using h
    rw [Input.read, dite_eq_left (len ▸ h),Input.read,dite_eq_left fit]
    simp [blankLength,Transducer.output,Input.ofList,Query.eval,CounterMachine.eval,Code.run]
  · have far : ¬ i < (Input.ofList (List.replicate (q.eval t 0) false)).length := by simpa [Input.ofList] using h
    rw [Input.read,dite_eq_right (len ▸ h),Input.read,dite_eq_right far]

private theorem zeroSource_tape (e : ℕ) :
    (Source.mk e 1 0 (fun _ => false)).tape =
      Input.ofList (putNat e ++ (putNat 1 ++ List.replicate (3*e+10) false)) := by
  have modulus : (List.ofFn (fun i : Fin 2 => (0 : BitVec 2).getLsbD i.val)) = List.replicate 2 false := by decide
  have tail : List.replicate (e*1) false ++ (List.replicate 2 false ++ List.replicate (2*(e*1+4)) false) =
      List.replicate (3*e+10) false := by
    rw [← List.replicate_add,← List.replicate_add]
    exact congrArg (List.replicate · false) (by omega)
  change Input.ofList (putNat e ++ putNat 1 ++ List.ofFn (fun _ : Fin (e*1) => false) ++
    (List.ofFn (fun i : Fin 2 => (0 : BitVec 2).getLsbD i.val) ++ List.replicate (2*(e*1+4)) false)) = _
  simp only [List.append_assoc]
  rw [List.ofFn_const,modulus,tail]

private theorem emitSyntheticSource_output (src : Source) :
    emitSyntheticSource.output src.tape = (syntheticSource (quotientWidth src)).tape := by
  have count : zeroCount.eval src.tape 0 = 3*syntheticRows (quotientWidth src)+10 := by
    change (smallQuery 3).eval src.tape 0*syntheticRowQuery.eval src.tape 0+(smallQuery 10).eval src.tape 0 = _
    rw [syntheticRowQuery_eval,smallQuery_eval,smallQuery_eval]
  rw [emitSyntheticSource,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    allZero_output,count,syntheticRowQuery_eval,smallQuery_eval,Input.append_ofList,Input.append_ofList]
  exact (zeroSource_tape (syntheticRows (quotientWidth src))).symm

private def emitLarge : Transducer :=
  ShorCRTEqualityComparisonEmit.emit.comp emitSyntheticSource

private theorem emitLarge_output (src : Source) (large : 4 ≤ quotientWidth src) :
    emitLarge.output src.tape = Input.ofList (encode
      (ShorCRTEqualityComparisonEmit.comparisonProgram (quotientWidth src))).bits := by
  rw [emitLarge,Transducer.comp_output,emitSyntheticSource_output,
    ShorCRTEqualityComparisonEmit.emit_output,syntheticAddressWidth _ large]

open ShorCRTEqualityComparisonEmit (width_eq copy mask negateProgram comparisonProgram)
open ShorCRTEqualityCopyEmit (scatterChart)
open ShorCRTEqualityLeavesEmit (localWidth leafClock)
open ShorCountingReadout (height)

private def executableMask (n : ℕ) : Program (Fin (localWidth n)) :=
  width_eq n ▸ (NativePauli.program (ShorCRTEqualityFlags.maskBits n) (fun _ => false)).map
    (Layer.rename ((ShorCRTEqualityFlags.maskPorts n).trans (scatterChart n).toEmbedding))

private theorem executableMask_eq (n : ℕ) : executableMask n = mask n := by
  unfold executableMask mask ShorCRTEqualityMaskEmit.flatMask ShorCRTEqualityFlags.mask
  rw [Manuscript.Pair.placeProg_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact (Manuscript.Pair.layer_rename_rename ..).symm

/-- All gates for a small quotient, using literal byte encodings of the
same tree programs as the source-driven comparator. -/
private def fixedCode (n : ℕ) : CircuitCode :=
  let copyRows := (encode (copy n)).clocks
  let maskRows := (encode (executableMask n)).clocks
  let negRows := (encode (negateProgram n)).clocks
  let leafRows := (encode (leafClock n)).clocks
  ⟨localWidth n,copyRows ++ maskRows ++ negRows ++ leafRows ++
    (ShorCRTEqualityTreeCode.code true n (height n)).clocks ++
    (ShorCRTEqualityRootEmit.code n).clocks ++
    (ShorCRTEqualityTreeCode.code false n (height n)).clocks ++ leafRows ++ negRows ++ maskRows ++ copyRows⟩

private theorem fixedCode_encode (n : ℕ) : fixedCode n = encode (comparisonProgram n) := by
  rw [fixedCode,executableMask_eq,ShorCRTEqualityComparisonEmit.comparisonProgram_eq,
    ShorCRTEqualityTreeCode.code_encode,ShorCRTEqualityTreeCode.code_encode,
    ShorCRTEqualityRootEmit.code_encode]
  simp only [encode,List.map_append]

private def useFixed : Query := .arithAt .less sourceCorrectionRows (smallQuery 16)

private theorem useFixed_eval (src : Source) :
    useFixed.eval src.tape 0 = if 2^quotientWidth src < 16 then 1 else 0 := by
  change Arith.less.eval (sourceCorrectionRows.eval src.tape 0) ((smallQuery 16).eval src.tape 0) = _
  rw [sourceCorrectionRows_eval,smallQuery_eval]
  rfl

/-- Serialize the exact native comparison program on the correction
quotient width, using the supplied-square tape as its only input. -/
@[no_expose] def emit : Transducer :=
  chooseTape useFixed emitLarge (literalTape (fixedCode 3).bits)

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (comparisonProgram (quotientWidth src))).bits := by
  rw [emit,chooseTape_output,useFixed_eval]
  by_cases h : 4 ≤ quotientWidth src
  · have pow : 16 ≤ 2^quotientWidth src := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    rw [ite_eq_right (not_lt_of_ge pow),ite_eq_left rfl,emitLarge_output src h]
  · have q : quotientWidth src = 3 := by have := quotientWidth_min src; omega
    rw [q]
    simp only [show 2^3 < (16:ℕ) by decide,ite_true,show (1:ℕ) ≠ 0 by decide,ite_false,literalTape_output,fixedCode_encode]

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList = some ⟨localWidth (quotientWidth src),comparisonProgram (quotientWidth src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTCorrectionComparisonEmit
