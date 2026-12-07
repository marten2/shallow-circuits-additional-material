module

public import DepthReduction.Uniform.ShorCRTTruthSelect
public import DepthReduction.Uniform.ShorResidueSourceLookup

/-! # Emit the five-clock masked parity stage at one source CRT site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthReadoutEmit

open Circuit CircuitCode ShorUniform
open ShorCRTTruthSelect ShorRawCRTArm ShorWideCorrectionTape ShorResidueSource
open ShorManySum (sourceArms roundedWidthQuery roundedWidthQuery_eval)
open ShorProductCoefficientStream ShorProductReciprocalRows ShorProductExtensionPacking
open ShorFinalEmit ShorWeightedCopy TerminalSeedSerialize ShorParityEmit SerializedScan

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul

private def zero (q : Query) : Query := .reindex q (N 0)
private def cols (wide : Bool) : Query := zero (if wide then sourceCorrectionWidth else roundedWidthQuery)
private def area (wide : Bool) : Query := mul sourceAddressRows (cols wide)

private theorem cols_eval (wide : Bool) (src : Source) (i : ℕ) :
    (cols wide).eval src.tape i = digits wide src := by
  cases wide <;> simp [cols,zero,N,Query.eval,sourceCorrectionWidth_eval,roundedWidthQuery_eval,digits]

private theorem area_eval (wide : Bool) (src : Source) (i : ℕ) :
    (area wide).eval src.tape i = 2^addressWidth src*digits wide src := by
  change sourceAddressRows.eval src.tape i*(cols wide).eval src.tape i = _
  rw [sourceAddressRows_eval,cols_eval]

private theorem rankFit (src : Source) (site : Fin (sourceArms src)) :
    site.val < (src.tape.length+2)^1 := by
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have h := site.isLt.trans_le ((Exact.ShorModExp.oddBankSize_bound _).trans K)
  simpa using h.trans_le (show src.tape.length ≤ src.tape.length+2 by omega)

/-- Read the required site's rectangular truth mask in row-major order. -/
@[no_expose] def siteTape (wide : Bool) : Transducer :=
  ⟨area wide,.reindex (emitTruth wide).bitQuery
    (add (mul (packedRequest 1 (area wide).outputDegree) (area wide))
      (packedOffset 1 (area wide).outputDegree))⟩

theorem siteTape_output (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    indexedOutput 1 (siteTape wide) src.tape site.val =
      ⟨2^addressWidth src * digits wide src,masks (sourceTable wide src site)⟩ := by
  let t := src.tape
  let A := 2^addressWidth src*digits wide src
  let o := indexedOutput 1 (siteTape wide) t site.val
  have rank := rankFit src site
  have len : o.length = A := by
    change (area wide).eval t (site.val%(t.length+2)^1) = _
    rw [Nat.mod_eq_of_lt rank,area_eval]
  apply Input.eq_of_read len
  intro j
  by_cases hj : j<A
  · let r := addressOf t (area wide).outputDegree site.val j
    have d : j < (t.length+2)^(area wide).outputDegree := by
      have h := (area wide).eval_lt t site.val
      rw [area_eval] at h
      exact hj.trans h
    obtain ⟨rq,off⟩ := packedSplit_eval 1 (area wide).outputDegree t site.val j rank d
    have p : (add (mul (packedRequest 1 (area wide).outputDegree) (area wide))
        (packedOffset 1 (area wide).outputDegree)).eval t r = site.val*A+j := by
      change (packedRequest 1 (area wide).outputDegree).eval t r*(area wide).eval t r+
        (packedOffset 1 (area wide).outputDegree).eval t r = _
      rw [rq,off,area_eval]
    have oFit : j < o.length := len.symm ▸ hj
    have addr : Query.requestAddress 1 (area wide).outputDegree t.length site.val j = r := by
      unfold r addressOf Query.requestAddress
      rw [Nat.mod_eq_of_lt rank]
    rw [Input.read,dite_eq_left oFit,Input.read,dite_eq_left hj]
    change ((emitTruth wide).bitQuery.eval t
      ((add (mul (packedRequest 1 (area wide).outputDegree) (area wide))
        (packedOffset 1 (area wide).outputDegree)).eval t
          (Query.requestAddress 1 (area wide).outputDegree t.length site.val j))).testBit 0 =
      masks (sourceTable wide src site) ⟨j,hj⟩
    rw [addr,p]
    let ij : Fin (2^addressWidth src) × Fin (digits wide src) := finProdFinEquiv.symm ⟨j,hj⟩
    have v : j = ij.1.val*digits wide src+ij.2.val := by
      have h := congrArg (fun k : Fin A => k.val)
        (finProdFinEquiv.apply_symm_apply (⟨j,hj⟩ : Fin A))
      change ij.2.val+digits wide src*ij.1.val = j at h
      rw [← h]
      ring
    change _ = ((emitTruth wide).output t).read
      ((site.val*2^addressWidth src+ij.1.val)*digits wide src+ij.2.val)
    rw [show (site.val*2^addressWidth src+ij.1.val)*digits wide src+ij.2.val = site.val*A+j by rw [v]; dsimp [A]; ring]
    have fits : site.val*A+j < ((emitTruth wide).output t).length := by
      rw [emitTruth_length]
      have h := Nat.mul_le_mul_right A (Nat.succ_le_of_lt site.isLt)
      rw [Nat.succ_mul] at h
      exact (Nat.add_lt_add_left hj _).trans_le h
    rw [Input.read,dite_eq_left fits]
    rfl
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right hj]

private def spare (wide : Bool) : Transducer := ⟨cols wide,N 1⟩

private theorem spare_output (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    indexedOutput 1 (spare wide) src.tape site.val =
      Input.ofList (List.replicate (digits wide src) true) := by
  let o := indexedOutput 1 (spare wide) src.tape site.val
  have len : o.length = digits wide src := cols_eval _ _ _
  apply Input.eq_of_read (len.trans (by simp [Input.ofList]))
  intro j
  by_cases h : j < digits wide src
  · rw [Input.read,dite_eq_left (len.symm ▸ h),Input.read,
      dite_eq_left (show j < (Input.ofList (List.replicate (digits wide src) true)).length by simpa [Input.ofList] using h)]
    change ((N 1).eval _ _).testBit 0 = _
    rw [show (N 1).eval _ _ = 1 from smallQuery_eval 1 _ _]
    simp [Input.ofList]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,
      dite_eq_right (show ¬ j < (Input.ofList (List.replicate (digits wide src) true)).length by simpa [Input.ofList] using h)]

private def emitMask (wide : Bool) : Transducer :=
  indexedAppend 1 (spare wide) (indexedComp ShorFinalEmit.emitMask (siteTape wide))

def maskCode (wide : Bool) (src : Source) (site : Fin (sourceArms src)) : CircuitCode :=
  let q := 2^addressWidth src
  let d := digits wide src
  layerCode (q*d+q*d+d) (rowRecords 1 (fun k => (masks (sourceTable wide src site) k).toNat))

private theorem emitMask_output (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    indexedOutput 1 (emitMask wide) src.tape site.val = Input.ofList (maskCode wide src site).bits := by
  rw [emitMask,indexedAppend_output _ _ _ _ _ (rankFit src site),spare_output]
  rw [indexedComp_output _ _ _ _ (rankFit src site),siteTape_output,ShorFinalEmit.emitMask_output,Input.append_ofList]
  let q := 2^addressWidth src
  let d := digits wide src
  have w : occurrenceWeights (⟨q*d,masks (sourceTable wide src site)⟩ : Input) =
      fun k => (masks (sourceTable wide src site) k).toNat := by
    funext k
    simp [occurrenceWeights,Input.read,k.isLt]
  change Input.ofList (List.replicate d true ++
    (layerCode (q*d+q*d*1) (rowRecords 1 (occurrenceWeights
      (⟨q*d,masks (sourceTable wide src site)⟩ : Input)))).bits) = _
  simp only [w,maskCode,layerCode,bits,putNat,Nat.mul_one,List.append_assoc]
  rw [← List.append_assoc (List.replicate d true),← List.replicate_add, Nat.add_comm d]

private def gatherDimensions (wide : Bool) : Transducer :=
  indexedAppend 1 (indexedUnary 1 (area wide))
    (indexedAppend 1 (indexedUnary 1 sourceAddressRows) (indexedUnary 1 (cols wide)))

private def emitGather (wide : Bool) : Transducer := indexedComp ShorParityEmit.emit (gatherDimensions wide)

private theorem emitGather_output (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    indexedOutput 1 (emitGather wide) src.tape site.val =
      Input.ofList (schedule (2^addressWidth src*digits wide src) (2^addressWidth src) (digits wide src)).bits := by
  have h := rankFit src site
  rw [emitGather,indexedComp_output _ _ _ _ h,gatherDimensions,
    indexedAppend_output _ _ _ _ _ h,indexedAppend_output _ _ _ _ _ h,
    indexedUnary_output _ _ _ _ h,indexedUnary_output _ _ _ _ h,indexedUnary_output _ _ _ _ h,
    area_eval,sourceAddressRows_eval,cols_eval,Input.append_ofList,Input.append_ofList]
  simpa only [ShorParityEmit.dimensions,List.append_assoc] using
    ShorParityEmit.emit_output (2^addressWidth src*digits wide src) (2^addressWidth src) (digits wide src)

private def serial (l r : Transducer) : Transducer := indexedComp serialTransducer (indexedAppend 1 l r)

private theorem serial_output (l r : Transducer) (t : Input) (i : ℕ) (fit : i < (t.length+2)^1)
    (p q : CircuitCode) (w : p.width = q.width) (hl : indexedOutput 1 l t i = Input.ofList p.bits)
    (hr : indexedOutput 1 r t i = Input.ofList q.bits) :
    indexedOutput 1 (serial l r) t i = Input.ofList (⟨p.width,p.clocks++q.clocks⟩ : CircuitCode).bits := by
  rw [serial,indexedComp_output _ _ _ _ fit,indexedAppend_output _ _ _ _ _ fit,hl,hr,Input.append_ofList]
  simpa only [Transducer.compute,Input.ofList_toList] using congrArg Input.ofList (serialTransducer_compute p q w)

@[no_expose] def emit (wide : Bool) : Transducer :=
  serial (serial (emitMask wide) (emitGather wide)) (emitMask wide)

def code (wide : Bool) (src : Source) (site : Fin (sourceArms src)) : CircuitCode :=
  let q := 2^addressWidth src
  let d := digits wide src
  ⟨q*d+q*d+d,(maskCode wide src site).clocks++(schedule (q*d) q d).clocks++(maskCode wide src site).clocks⟩

theorem emit_output (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    indexedOutput 1 (emit wide) src.tape site.val = Input.ofList (code wide src site).bits := by
  let q := 2^addressWidth src
  let d := digits wide src
  let m := maskCode wide src site
  let g := schedule (q*d) q d
  have first := serial_output _ _ src.tape site.val (rankFit src site) m g rfl
    (emitMask_output wide src site) (emitGather_output wide src site)
  exact serial_output _ _ src.tape site.val (rankFit src site) ⟨m.width,m.clocks++g.clocks⟩ m rfl
    first (emitMask_output wide src site)

noncomputable def native (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    Program (Fin (2^addressWidth src*digits wide src + 2^addressWidth src*digits wide src + digits wide src)) :=
  let q := 2^addressWidth src
  let d := digits wide src
  let b := masks (sourceTable wide src site)
  [maskLayer q d b] ++ nativeProgram (q*d) q d ++ [maskLayer q d b]

theorem code_decode (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    (code wide src site).decode = some (native wide src site) := by
  let q := 2^addressWidth src
  let d := digits wide src
  let w := q*d+q*d+d
  have m := maskLayer_decode q d (masks (sourceTable wide src site))
  have g := schedule_decode (q*d) q d
  change (maskCode wide src site).clocks.mapM (decodeClock w) = _ at m
  change (schedule (q*d) q d).clocks.mapM (decodeClock w) = _ at g
  change (((maskCode wide src site).clocks++(schedule (q*d) q d).clocks++
    (maskCode wide src site).clocks).mapM (decodeClock w)) = _
  rw [List.mapM_append,List.mapM_append,m,g]
  rfl

theorem emit_read (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    read (indexedOutput 1 (emit wide) src.tape site.val).toList =
      some ⟨_,native wide src site⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,code_decode]
  rfl

theorem emit_workspace (wide : Bool) : ∃ C, ∀ n, (emit wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit wide).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTTruthReadoutEmit
