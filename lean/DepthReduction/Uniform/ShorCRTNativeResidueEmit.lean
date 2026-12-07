module

public import DepthReduction.Uniform.ShorCRTNativeNumbering
public import DepthReduction.Uniform.ShorCRTEqualityCopyEmit
public import DepthReduction.Uniform.ShorIntervalFrameEmit

/-! # Source-emitted CRT residue stage on the full exponentiation layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit CircuitCode ShorUniform ShorManySum ShorRawCRTArm ShorResidueSource
open ShorCRTEqualityCopyEmit (sourceAddressWidth sourceTailWidth sourceTailWidth_eval)
open ShorWideCorrectionTape (blankLength rowCountPower rowCountPower_eval sourceCorrectionWidth
  sourceCorrectionWidth_eval sourceCorrectionRows sourceCorrectionRows_eval)
open ShorSubtotalRemainderBridge (sumWidthQuery sumWidthQuery_eval remainderWidthQuery remainderWidthQuery_eval)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorCRTTruthBank (workWidth)
open TerminalSeedSerialize (smallQuery smallQuery_eval)

set_option backward.isDefEq.respectTransparency false

noncomputable section

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def divide := Query.arithAt .div

@[no_expose] def roundWidthQuery : Query :=
  add (mul (add (mul (smallQuery 2) sourceCRTCount) (smallQuery 3)) roundedWidthQuery) (smallQuery 1)

theorem roundWidthQuery_eval (src : Source) : roundWidthQuery.eval src.tape 0 = roundWidth src := by
  simp only [roundWidthQuery,add,mul,Query.eval,Arith.eval,smallQuery_eval,sourceCRTCount_eval,roundedWidthQuery_eval]
  change (2*sourceArms src+3)*roundedWordWidth src+1 = _
  unfold roundWidth ShorManySum.width
  ring

@[no_expose] def correctionAddress : Query := divide (sub roundedWidthQuery (smallQuery 1)) (smallQuery 2)

theorem correctionAddress_eval (src : Source) :
    correctionAddress.eval src.tape 0 = ShorCRTCorrectionSelect.quotientWidth src := by
  simp only [correctionAddress,divide,sub,Query.eval,Arith.eval,roundedWidthQuery_eval,smallQuery_eval]
  change (2*sourceLog src+3-1)/2 = sourceLog src+1
  omega

private def correctionNodes : Query :=
  sub (.pullback rowCountPower correctionAddress (blankLength correctionAddress).bitQuery) (smallQuery 1)

private theorem correctionNodes_eval (src : Source) :
    correctionNodes.eval src.tape 0 =
      ShorCountingReadout.nodes (ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)) := by
  change rowCountPower.eval ((blankLength correctionAddress).output src.tape) 0 - (smallQuery 1).eval src.tape 0 = _
  rw [rowCountPower_eval,smallQuery_eval]
  change 2^(Nat.clog 2 (correctionAddress.eval src.tape 0+1)+1)-1 = _
  rw [correctionAddress_eval]
  have width := ShorCountingReadout.nodes_formula
    (ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src))
  change ShorCountingReadout.nodes (ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src))+1 =
    2^(Nat.clog 2 (ShorCRTCorrectionSelect.quotientWidth src+1)+1) at width
  omega

private def twiceCellWidth (rows digits : Query) : Query :=
  mul (smallQuery 2) (mul rows digits)

@[no_expose] def correctionWidthQuery : Query :=
  let inputCopies := mul sourceCorrectionRows (add correctionAddress (smallQuery 1))
  let tree := mul sourceCorrectionRows correctionNodes
  add (add sourceCorrectionRows (add inputCopies tree)) (twiceCellWidth sourceCorrectionRows sourceCorrectionWidth)

theorem correctionWidthQuery_eval (src : Source) :
    correctionWidthQuery.eval src.tape 0 = correctionWidth src := by
  simp only [correctionWidthQuery,twiceCellWidth,add,mul,Query.eval,Arith.eval,smallQuery_eval,
    sourceCorrectionRows_eval,correctionAddress_eval,correctionNodes_eval,sourceCorrectionWidth_eval]
  change _ = workWidth (sourceLog src+1) src.residueWidth
  unfold workWidth sourceLog
  ring

private def bankSelectorWidthQuery (wide : Bool) : Query :=
  let digits := if wide then sourceCorrectionWidth else roundedWidthQuery
  mul sourceCRTCount (add sourceTailWidth (twiceCellWidth sourceAddressRows digits))

private theorem bankSelectorWidthQuery_eval (wide : Bool) (src : Source) :
    (bankSelectorWidthQuery wide).eval src.tape 0 = selectorWidth wide src := by
  cases wide <;> simp only [bankSelectorWidthQuery,twiceCellWidth,add,mul,Query.eval,Arith.eval,
    smallQuery_eval,sourceCRTCount_eval,sourceTailWidth_eval,sourceAddressRows_eval,sourceCorrectionWidth_eval,
    roundedWidthQuery_eval,Bool.false_eq_true,ite_true,ite_false,digits,selectorWidth,workWidth,
    ShorCRTEqualityCopyEmit.tailWidth] <;> ring

/-- Read the exact width of the suffix layout from the canonical supplied-square tape. -/
@[no_expose] def sourceSuffixWidth : Query :=
  let tail := add sumWidthQuery remainderWidthQuery
  let recon := add roundWidthQuery (add tail correctionWidthQuery)
  add recon (add (bankSelectorWidthQuery false) (bankSelectorWidthQuery true))

theorem sourceSuffixWidth_eval (src : Source) : sourceSuffixWidth.eval src.tape 0 = suffixWidth src := by
  simp only [sourceSuffixWidth,add,Query.eval,Arith.eval,roundWidthQuery_eval,sumWidthQuery_eval,
    remainderWidthQuery_eval,correctionWidthQuery_eval,bankSelectorWidthQuery_eval]

/-- Width of the complete numbered layout on the same input tape. -/
@[no_expose] def sourceNumberedWidth : Query := add sourceResidueBankWidth sourceSuffixWidth

theorem sourceNumberedWidth_eval (src : Source) : sourceNumberedWidth.eval src.tape 0 = numberedWidth src := by
  simp only [sourceNumberedWidth,add,Query.eval,Arith.eval,residueNumberedWidth_eval,sourceSuffixWidth_eval]

/-- The residue-stage stream is widened with the computed idle suffix. -/
@[no_expose] def emitNumberedResidueStage : Transducer :=
  parallelFrame emitPhysicalResidueBank (idleFrame sourceSuffixWidth)

def numberedResidueStage (src : Source) : Program (Fin (numberedWidth src)) :=
  (residueStage src).map (Layer.rename (numberedChart src).toEmbedding)

private theorem parallelRows_nil (raw : List (List GateCode)) : parallelRows raw [] = raw := by
  cases raw <;> rfl

/-- The widening changes only the unary bank width, preserving clock payloads. -/
theorem emitNumberedResidueStage_output (src : Source) :
    emitNumberedResidueStage.output src.tape = Input.ofList
      (⟨numberedWidth src,(physicalResidueBankCode src).clocks⟩ : CircuitCode).bits := by
  have idle : (idleFrame sourceSuffixWidth).output src.tape =
      Input.ofList (⟨suffixWidth src,[]⟩ : CircuitCode).bits := by
    rw [idleFrame_output,sourceSuffixWidth_eval]
  rw [emitNumberedResidueStage,parallelFrame_output _ _ _ _ _ (emitPhysicalResidueBank_output src) idle]
  simp only [parallelCode,List.map_nil,parallelRows_nil,physicalResidueBankCode_width]

private theorem physicalResidueRows_decode (src : Source) :
    (physicalResidueBankCode src).clocks.mapM (decodeClock (residueNumberedWidth src)) =
      some (physicalResidueBankProgram src) := by
  let c : CircuitCode := ⟨residueNumberedWidth src,(physicalResidueBankCode src).clocks⟩
  have width : physicalResidueBankCode src = c :=
    congrArg (fun w => (⟨w,(physicalResidueBankCode src).clocks⟩ : CircuitCode)) (physicalResidueBankCode_width src)
  have p := emitPhysicalResidueBank_decode src
  rw [emitPhysicalResidueBank_output,Input.toList_ofList,width,read_bits] at p
  cases h : c.decode with
  | none => rw [h] at p; contradiction
  | some q =>
    rw [h] at p
    have same : q = physicalResidueBankProgram src := by
      change some (⟨residueNumberedWidth src,q⟩ : (w : ℕ) × Program (Fin w)) = _ at p
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj p)).2
    rw [← same]
    exact h

/-- The emitted bytes decode directly to the residue stage used by the full
numbered logical circuit, with its exact prefix embedding. -/
theorem emitNumberedResidueStage_decode (src : Source) :
    read (emitNumberedResidueStage.output src.tape).toList =
      some ⟨numberedWidth src,numberedResidueStage src⟩ := by
  let e := Fin.castAddEmb (n := residueNumberedWidth src) (suffixWidth src)
  have mapped := ShorIntervalSource.clocks_decode_rename e id (fun _ => rfl)
    (physicalResidueBankCode src).clocks (physicalResidueBankProgram src) (physicalResidueRows_decode src)
  have addr : GateCode.mapWires id = id := by
    funext g
    cases g <;> simp [GateCode.mapWires,id]
  simp only [addr,List.map_id_fun,List.map_id] at mapped
  have place : (residuePorts src).trans (numberedChart src).toEmbedding = e := by
    apply Function.Embedding.ext
    intro j
    exact numberedChart_residue src j
  have replace : numberedResidueStage src = (physicalResidueBankProgram src).map (Layer.rename e) := by
    rw [numberedResidueStage,residueStage,Manuscript.Pair.placeProg_eq,Manuscript.Pair.map_rename_rename,place]
  rw [emitNumberedResidueStage_output,Input.toList_ofList,read_bits,replace]
  change Option.map (@Sigma.mk Nat (fun w => Program (Fin w)) (numberedWidth src))
    ((physicalResidueBankCode src).clocks.mapM (decodeClock (numberedWidth src))) = _
  rw [mapped]
  rfl

theorem emitNumberedResidueStage_workspace :
    ∃ C, ∀ n, emitNumberedResidueStage.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitNumberedResidueStage.workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorCRTNativePipeline
