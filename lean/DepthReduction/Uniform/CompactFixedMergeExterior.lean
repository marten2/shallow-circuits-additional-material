module

public import DepthReduction.Uniform.CompactFixedMergeExitScan
public import DepthReduction.Uniform.TerminalMergePreparedResource
public import DepthReduction.Uniform.TerminalMergeCompactBellEmit
public import DepthReduction.Uniform.TerminalMergeCompactExit
public import DepthReduction.Uniform.LinearExitEmit
public import DepthReduction.Uniform.GraphPhaseEmit
public import DepthReduction.Uniform.TerminalMergeExitSourceAction
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Constant-depth compact merge prefix and suffix transducers

Replaces the linear-depth `rawNativeMergePrefix` and `rawNativeMergeSuffix` with
strict `Logspace.Transducer` emitters whose decoded programs have:
- Prefix depth `≤ 65 + catDepth (max bound 5)`: `rawMergePrepareOnly` followed by
  the 3-clock `rawCompactPhysicalEnterCode`.
- Suffix depth `= 22`: the 4-clock `rawCompactPhysicalPreCode`, the 13-clock
  `LinearExitEmit.emit` (using `PortDisjoint` involution), and the 5-clock
  `GraphPhaseEmit.emit` routed onto the shared linear workspace.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair PairData
  Paper.Composition ExtractionClifford ExitTransfer ExitCompile LinearExitCircuit
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalCompose TerminalSerializedChain TerminalSeedSerialize TerminalNamedCut
  SerializedCircuitSerial SerializedCircuitRoute ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Merge.decRes

/-! ## Compact merge prefix (`depth ≤ 65 + catDepth (max bound 5)`) -/

/-- Resource preparation followed by the three-clock compact Bell entry, both
sharing the preparation's declared width. -/
@[no_expose] def compactNativeMergePrefix (bound : ℕ) (oldWidth : Query) : Transducer :=
  let prep := rawMergePrepareOnly bound oldWidth
  let enter := prefixCircuitEmitter (rawCompactPhysicalEnterCode bound oldWidth) (declaredCircuitWidth prep)
  serialGen prep enter

theorem compactNativeMergePrefix_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let n := CanonicalMergeOldWidth s
    let g := mergeGadget s
    ∃ (F : ℕ) (fits : n ≤ F) (front : Program (Fin F)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let entry := alignedPrepAmbient s h rows order old oldInj
      let child := extractionAmbient s h rows order old oldInj
      read ((compactNativeMergePrefix bound oldWidth).output t).toList = some ⟨F, front⟩ ∧
      depth front ≤ 65 + catDepth (max bound 5) ∧
      ∀ ψ : Ket s.old.Wire,
        run front (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
          cleanPrefix fits (relabel child (run (ι := Wl s.chain s.spectators.Wire) g.enter
            (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false))))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  obtain ⟨F, fits, prep, prepRead, prepDepth, prepAct⟩ :=
    rawMergePrepareOnly_read bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  let enter := physicalCompactEnter s h rows old oldInj hd hro
  have enterBytes := rawCompactPhysicalEnterCode_output bound oldWidth s name inj cuts table hd hro
    degree oldExact h symbolic
  have enterClocks : compactExteriorInputClocks s h old oldInj = (encode enter).clocks :=
    (physicalCompactEnter_clocks s h rows old oldInj hd hro).symm
  rw [enterClocks] at enterBytes
  have enterRead : read ((rawCompactPhysicalEnterCode bound oldWidth).output t).toList =
      some ⟨CanonicalMergeOldWidth s, enter⟩ := by
    rw [show (rawCompactPhysicalEnterCode bound oldWidth).output t = Input.ofList (encode enter).bits from enterBytes,
      Input.toList_ofList, read_encode_bits]
  let prepM := rawMergePrepareOnly bound oldWidth
  let enterLift := enter.map (Layer.rename (Fin.castLEEmb fits))
  have enterLiftRead : read ((prefixCircuitEmitter (rawCompactPhysicalEnterCode bound oldWidth)
      (declaredCircuitWidth prepM)).output t).toList = some ⟨F, enterLift⟩ :=
    prefixCircuitEmitter_read _ _ t enter fits enterRead (declaredCircuitWidth_eval prepM t prep prepRead 0)
  have fullRead : read ((compactNativeMergePrefix bound oldWidth).output t).toList = some ⟨F, prep ++ enterLift⟩ :=
    serialGen_read _ _ t F prep enterLift prepRead enterLiftRead
  refine ⟨F, fits, prep ++ enterLift, fullRead, ?_, ?_⟩
  · have hEnt : depth enter = 3 := physicalCompactEnter_depth s h rows old oldInj hd hro
    change (prep ++ enterLift).length ≤ 65 + catDepth (max bound 5)
    simp only [enterLift, List.length_append, List.length_map]
    change prep.length ≤ 62 + catDepth (max bound 5) at prepDepth
    change enter.length = 3 at hEnt
    omega
  · intro ψ
    rw [run_append, prepAct ψ, prefixCircuit_logical]
    congr 2
    exact (physicalCompactEnter_run s h rows old oldInj hd hro _).trans
      (exteriorEnterOnExtractionChart_action s h rows order old oldInj _)

/-! ## Compact merge suffix (`depth = 22`) -/

namespace CompactExit

/-- Base physical width `n = CanonicalMergeOldWidth s`, independent of query position. -/
@[no_expose] def baseWidthQuery (bound : ℕ) (oldWidth : Query) : Query :=
  Query.addLengths oldWidth (rawExteriorFreshWidth bound)

/-- The selected extraction clock stream encoding one round's controlled axes. -/
@[no_expose] def axesStream (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  rawExtractionClockList banks oldWidth retiredWidthQuery
    (selectedExtractionHeadQuery bound banks oldWidth retiredWidthQuery)

/-- Virtual tape prepending the unary width `n` before the selected extraction stream. -/
@[no_expose] def widthAxesTape (bound : ℕ) (oldWidth : Query) : Transducer :=
  (unaryStream (baseWidthQuery bound oldWidth)).append (axesStream bound oldWidth)

/-- Binary incidence matrix entry `(k / n, k % n)` for `ExitCompile.linear us`. -/
@[no_expose] def linearMatrixQuery (bound : ℕ) (oldWidth : Query) : Query :=
  queryThrough exitLinearBitQuery (widthAxesTape bound oldWidth)

/-- Thirteen-clock linear transfer emitter (involution: forward and backward tables coincide). -/
@[no_expose] def linearEmitter (bound : ℕ) (oldWidth : Query) : Transducer :=
  let mat := linearMatrixQuery bound oldWidth
  LinearExitEmit.emit (baseWidthQuery bound oldWidth) mat mat

/-- Direct graph-phase edge count and endpoints read from `axesStream`. -/
@[no_expose] def edgeCountQuery (bound : ℕ) (oldWidth : Query) : Query :=
  queryThrough (exitEdgeQuery .count) (axesStream bound oldWidth)

@[no_expose] def edgeLeftQuery (bound : ℕ) (oldWidth : Query) : Query :=
  queryThrough (exitEdgeQuery .left) (axesStream bound oldWidth)

@[no_expose] def edgeRightQuery (bound : ℕ) (oldWidth : Query) : Query :=
  queryThrough (exitEdgeQuery .right) (axesStream bound oldWidth)

/-- Unrouted five-clock graph phase emitter of width `n + m`. -/
@[no_expose] def phaseRawEmitter (bound : ℕ) (oldWidth : Query) : Transducer :=
  GraphPhaseEmit.emit (baseWidthQuery bound oldWidth) (edgeCountQuery bound oldWidth)
    (edgeLeftQuery bound oldWidth) (edgeRightQuery bound oldWidth)

/-- Linear workspace width `LinearExitCircuit.width n = n + n + n * n`, position-independent. -/
@[no_expose] def linWidthQuery (bound : ℕ) (oldWidth : Query) : Query :=
  let w := baseWidthQuery bound oldWidth
  (w.arithAt .add w).arithAt .add (w.arithAt .mul w)

/-- Total suffix width `LinearExitCircuit.width n + es.length`, position-independent. -/
@[no_expose] def suffixWidthQuery (bound : ℕ) (oldWidth : Query) : Query :=
  (linWidthQuery bound oldWidth).arithAt .add (edgeCountQuery bound oldWidth)

/-- Numeric routing address placing `[0, n)` at `[0, n)` and `[n, n+m)` at `[width n, width n + m)`. -/
def phaseRouteAddr (n m j : ℕ) : ℕ :=
  if j < n then j else if j < n + m then LinearExitCircuit.width n + (j - n) else 0

@[no_expose] def phaseRoutePort (bound : ℕ) (oldWidth : Query) (j : Query) : Query :=
  let w := baseWidthQuery bound oldWidth
  let m := edgeCountQuery bound oldWidth
  let linW := linWidthQuery bound oldWidth
  chooseQuery (lessQuery j w) j
    (chooseQuery (lessQuery j (w.arithAt .add m))
      (linW.arithAt .add (j.arithAt .sub w))
      (smallQuery 0))

/-- Routed five-clock graph phase emitter on the shared `LinearExitCircuit.width n + m` frame. -/
@[no_expose] def phasePlacedEmitter (bound : ℕ) (oldWidth : Query) : Transducer :=
  routeCircuit (phaseRawEmitter bound oldWidth) (suffixWidthQuery bound oldWidth)
    (phaseRoutePort bound oldWidth)

theorem phaseRouteAddr_bound (n m j : ℕ) :
    phaseRouteAddr n m j ≤ LinearExitCircuit.width n + m := by
  unfold phaseRouteAddr LinearExitCircuit.width
  split
  · omega
  · split <;> omega

theorem phaseRouteAddr_placement {n m : ℕ} (fits : n ≤ LinearExitCircuit.width n) (i : Fin (n + m)) :
    phaseRouteAddr n m i.val = (RuntimeGraphPhase.placement fits i).val := by
  have hi := i.isLt
  unfold phaseRouteAddr RuntimeGraphPhase.placement TerminalCompose.shiftAfter
  simp only [Function.Embedding.coeFn_mk]
  by_cases h : i.val < n
  · simp [h]
  · simp only [h, ite_false, hi, ite_true]
    omega

theorem sourceFrame_cleanPrefix {w m : ℕ} (fits : w ≤ LinearExitCircuit.width w + m) (ψ : Ket (Fin w)) :
    relabel (ExitCompile.sourceFrame w m) (cleanInput ψ) = cleanPrefix fits ψ := by
  funext x
  have clean : (∀ i : ExitCompile.SourceWork w m, x (ExitCompile.sourceFrame w m (.inr i)) = false) ↔
      (∀ j : Fin (LinearExitCircuit.width w + m - w),
        x (writePrefixLayout w (LinearExitCircuit.width w + m) fits (.inr j)) = false) := by
    rw [writePrefixClean_iff]
    constructor
    · intro h a ha
      obtain ⟨v | v, rfl⟩ := (ExitCompile.sourceFrame w m).surjective a
      · have hv := v.isLt
        rw [ExitCompile.sourceFrame_data] at ha
        omega
      · exact h v
    · intro h i
      apply h
      by_contra hlt
      have hlt' : (ExitCompile.sourceFrame w m (.inr i)).val < w := Nat.lt_of_not_ge hlt
      let j : Fin w := ⟨(ExitCompile.sourceFrame w m (.inr i)).val, hlt'⟩
      have eq : ExitCompile.sourceFrame w m (.inl j) = ExitCompile.sourceFrame w m (.inr i) :=
        Fin.ext (by rw [ExitCompile.sourceFrame_data])
      exact Sum.inl_ne_inr ((ExitCompile.sourceFrame w m).injective eq)
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  by_cases h : ∀ i : ExitCompile.SourceWork w m, x (ExitCompile.sourceFrame w m (.inr i)) = false
  · rw [ite_eq_left h, ite_eq_left (clean.mp h)]
    apply congrArg ψ
    funext j
    exact congrArg x (Fin.ext (ExitCompile.sourceFrame_data j))
  · rw [ite_eq_right h, ite_eq_right (mt clean.mpr h)]

end CompactExit

/-- Twenty-two-clock compact merge suffix: 4-clock pre-swaps, 13-clock linear
transfer, and 5-clock routed graph phase on clean trailing scratch. -/
@[no_expose] def compactNativeMergeSuffix (bound : ℕ) (oldWidth : Query) : Transducer :=
  let total := CompactExit.suffixWidthQuery bound oldWidth
  let pre := prefixCircuitEmitter (rawCompactPhysicalPreCode bound oldWidth) total
  let lin := prefixCircuitEmitter (CompactExit.linearEmitter bound oldWidth) total
  let phase := CompactExit.phasePlacedEmitter bound oldWidth
  serialGen (serialGen pre lin) phase

theorem compactNativeMergeSuffix_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let n := CanonicalMergeOldWidth s
    let g := mergeGadget s
    ∃ (S : ℕ) (sufFit : n ≤ S) (suffix : Program (Fin S)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := extractionAmbient s h rows order old oldInj
      read ((compactNativeMergeSuffix bound oldWidth).output t).toList = some ⟨S, suffix⟩ ∧
      depth suffix = 22 ∧
      ∀ ψ : Ket s.old.Wire,
        run suffix (cleanPrefix sufFit (relabel child (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s)
          (run (ι := Wl s.chain s.spectators.Wire) g.enter
            (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false))))))) =
          cleanPrefix sufFit (relabel child
            (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records)) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let n := CanonicalMergeOldWidth s
  let e := extractionAmbient s h rows order old oldInj
  let esAmb := selectedExtractionAmbient s h rows order old oldInj
  let rawAxes := (List.finRange _).flatMap (extractionSiteAxes c s.spectators.Wire)
  let us : List (ExitTransfer.Axis (Fin n)) := rawAxes.map (ExitTransfer.placeAxis esAmb.toEmbedding)
  have disjoint : PortDisjoint us := placeAxis_portDisjoint esAmb.toEmbedding rawAxes
  let codes : List ExitAxisCode := us.map axisCodeOfAxis
  let edges : List (Fin n × Fin n) := scanDirectEdges us
  let m := edges.length
  let header := (numberedExtractionClocks esAmb rawAxes).length
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl, rawExteriorBanks, Transducer.comp_output, symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have retExact := retiredWidthQuery_eval c name inj cuts table
  have freshExact := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact
  have baseW (i : ℕ) : (CompactExit.baseWidthQuery bound oldWidth).eval t i = n := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = n
    rw [oldExact, freshExact]
  have axesOut : (CompactExit.axesStream bound oldWidth).output t =
      Input.ofList (putNat header ++ codes.flatMap ExitAxisCode.bits) := by
    have raw := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
      s name inj cuts table hd hro degree h rows order bankExact oldExact retExact
    change (CompactExit.axesStream bound oldWidth).output t =
      Input.ofList (putNat header ++ (numberedExtractionClocks esAmb rawAxes).flatMap (putList putGate)) at raw
    rw [raw]
    congr 2
    simp only [numberedExtractionClocks, codes, us, List.flatMap_map, List.map_map,
      List.flatMap_assoc, ExitAxisCode.bits, Function.comp_def, axisCodeOfAxis, ExitTransfer.placeAxis]
    rfl
  have widthAxesOut : (CompactExit.widthAxesTape bound oldWidth).output t =
      Input.ofList (putNat n ++ putNat header ++ codes.flatMap ExitAxisCode.bits) := by
    rw [CompactExit.widthAxesTape, Transducer.append_output, unaryStream_output, baseW 0, axesOut,
      Input.append_ofList, List.append_assoc]
  -- 1. Pre-swap program (depth 4)
  let pre : Program (Fin n) := physicalCompactPre s hd h rows old oldInj order
  have preBytes : (rawCompactPhysicalPreCode bound oldWidth).output t = Input.ofList (encode pre).bits :=
    rawCompactPhysicalPreCode_output bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  have preRead : read ((rawCompactPhysicalPreCode bound oldWidth).output t).toList = some ⟨n, pre⟩ := by
    rw [preBytes, Input.toList_ofList, read_encode_bits]
  -- 2. Linear transfer program (depth 13)
  let coeff := LinearExitCircuit.coefficients (ExitCompile.linear us)
  have symmEq : (ExitCompile.linear us).symm = ExitCompile.linear us :=
    linear_symm_eq_of_portDisjoint us disjoint
  let lin : Program (Fin (LinearExitCircuit.width n)) :=
    LinearExitCircuit.program (LinearExitCircuit.coefficients (ExitCompile.linear us).symm) coeff
  have linMatEval (k : Incidence n) :
      (CompactExit.linearMatrixQuery bound oldWidth).eval t k.val = (coeff k).toNat := by
    change exitLinearBitQuery.eval ((CompactExit.widthAxesTape bound oldWidth).output t) k.val = _
    rw [widthAxesOut, exitLinearBitQuery_eval n header codes k, scanLinearBit_eq_coefficients us disjoint k]
  have linRead : read ((CompactExit.linearEmitter bound oldWidth).output t).toList =
      some ⟨LinearExitCircuit.width n, lin⟩ := by
    have hEmit := LinearExitEmit.emit_read (CompactExit.baseWidthQuery bound oldWidth)
      (CompactExit.linearMatrixQuery bound oldWidth) (CompactExit.linearMatrixQuery bound oldWidth) t
    generalize hW : (CompactExit.baseWidthQuery bound oldWidth).eval t 0 = W at hEmit
    have eqW : W = n := hW.symm.trans (baseW 0)
    subst eqW
    have hLin := hEmit coeff coeff linMatEval linMatEval
    simpa only [CompactExit.linearEmitter, lin, coeff, symmEq] using hLin
  -- 3. Graph-phase program (depth 5), routed onto `LinearExitCircuit.width n + m`
  have codeEdgesEq : scanDirectCodeEdges codes = edges.map (fun p => (p.1.val, p.2.val)) :=
    scanDirectCodeEdges_map us
  have edgeCountEval (i : ℕ) : (CompactExit.edgeCountQuery bound oldWidth).eval t i = m := by
    change (exitEdgeQuery .count).eval ((CompactExit.axesStream bound oldWidth).output t) i = m
    rw [axesOut, exitEdgeCountQuery_eval, codeEdgesEq, List.length_map]
  have edgeLeftEval (k : Fin m) :
      (CompactExit.edgeLeftQuery bound oldWidth).eval t k.val = (ExitCompile.first edges k).val := by
    change (exitEdgeQuery .left).eval ((CompactExit.axesStream bound oldWidth).output t) k.val = _
    rw [axesOut]
    let k' : Fin (scanDirectCodeEdges codes).length :=
      k.cast (by rw [codeEdgesEq, List.length_map])
    have ev := exitEdgeLeftQuery_eval header codes k'
    change (exitEdgeQuery .left).eval _ k.val = _ at ev
    rw [ev]
    have hGet : (scanDirectCodeEdges codes)[k.val]'(by rw [codeEdgesEq, List.length_map]; exact k.isLt) =
        ((edges[k.val]).1.val, (edges[k.val]).2.val) := by
      simp [codeEdgesEq]
    simpa only [k', Fin.val_cast, ExitCompile.first, List.get_eq_getElem] using congrArg Prod.fst hGet
  have edgeRightEval (k : Fin m) :
      (CompactExit.edgeRightQuery bound oldWidth).eval t k.val = (ExitCompile.second edges k).val := by
    change (exitEdgeQuery .right).eval ((CompactExit.axesStream bound oldWidth).output t) k.val = _
    rw [axesOut]
    let k' : Fin (scanDirectCodeEdges codes).length :=
      k.cast (by rw [codeEdgesEq, List.length_map])
    have ev := exitEdgeRightQuery_eval header codes k'
    change (exitEdgeQuery .right).eval _ k.val = _ at ev
    rw [ev]
    have hGet : (scanDirectCodeEdges codes)[k.val]'(by rw [codeEdgesEq, List.length_map]; exact k.isLt) =
        ((edges[k.val]).1.val, (edges[k.val]).2.val) := by
      simp [codeEdgesEq]
    simpa only [k', Fin.val_cast, ExitCompile.second, List.get_eq_getElem] using congrArg Prod.snd hGet
  let phaseRaw := GraphPhaseEmit.program (ExitCompile.first edges) (ExitCompile.second edges)
  have phaseRawOut : (CompactExit.phaseRawEmitter bound oldWidth).output t =
      Input.ofList (encode phaseRaw).bits := by
    have hOut := GraphPhaseEmit.emit_output (CompactExit.baseWidthQuery bound oldWidth)
      (CompactExit.edgeCountQuery bound oldWidth)
      (CompactExit.edgeLeftQuery bound oldWidth)
      (CompactExit.edgeRightQuery bound oldWidth) t
    generalize hW : (CompactExit.baseWidthQuery bound oldWidth).eval t 0 = W at hOut
    generalize hM : (CompactExit.edgeCountQuery bound oldWidth).eval t 0 = M at hOut
    have eqW : W = n := hW.symm.trans (baseW 0)
    have eqM : M = m := hM.symm.trans (edgeCountEval 0)
    subst eqW eqM
    exact hOut (ExitCompile.first edges) (ExitCompile.second edges) edgeLeftEval edgeRightEval
  have linWidthEval (i : ℕ) : (CompactExit.linWidthQuery bound oldWidth).eval t i = LinearExitCircuit.width n := by
    simp [CompactExit.linWidthQuery, Query.eval, Arith.eval, baseW, LinearExitCircuit.width]
  have sufWidthEval (i : ℕ) : (CompactExit.suffixWidthQuery bound oldWidth).eval t i = LinearExitCircuit.width n + m := by
    simp [CompactExit.suffixWidthQuery, Query.eval, Arith.eval, linWidthEval, edgeCountEval]
  have phasePortEval (q : Query) (i : ℕ) :
      (CompactExit.phaseRoutePort bound oldWidth q).eval t i = CompactExit.phaseRouteAddr n m (q.eval t i) := by
    have bit1 : (lessQuery q (CompactExit.baseWidthQuery bound oldWidth)).eval t i ≤ 1 := by
      rw [lessQuery_eval]; exact Bool.toNat_le _
    have bit2 : (lessQuery q ((CompactExit.baseWidthQuery bound oldWidth).arithAt .add
        (CompactExit.edgeCountQuery bound oldWidth))).eval t i ≤ 1 := by
      rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [CompactExit.phaseRoutePort, chooseQuery_eval _ _ _ _ _ bit1, lessQuery_eval, baseW i]
    by_cases h1 : q.eval t i < n
    · simp [CompactExit.phaseRouteAddr, h1]
    · simp only [CompactExit.phaseRouteAddr, h1, decide_false, Bool.toNat_false, zero_ne_one, ite_false]
      rw [chooseQuery_eval _ _ _ _ _ bit2, lessQuery_eval]
      simp only [Query.eval, Arith.eval, baseW, edgeCountEval, linWidthEval, smallQuery_eval]
      by_cases h2 : q.eval t i < n + m <;> simp [h2]
  have room : n ≤ LinearExitCircuit.width n := by dsimp [LinearExitCircuit.width]; omega
  let phasePlaced := RuntimeGraphPhase.placedProgram (ExitCompile.first edges) (ExitCompile.second edges) room
  have phasePlacedRead : read ((CompactExit.phasePlacedEmitter bound oldWidth).output t).toList =
      some ⟨LinearExitCircuit.width n + m, phasePlaced⟩ :=
    routeCircuit_read _ _ _ t (encode phaseRaw) (LinearExitCircuit.width n + m)
      (CompactExit.phaseRouteAddr n m) phaseRaw (RuntimeGraphPhase.placement room)
      phaseRawOut sufWidthEval phasePortEval
      (fun j _ => CompactExit.phaseRouteAddr_bound n m j)
      (CompactExit.phaseRouteAddr_placement room)
      (decode_encode phaseRaw)
  -- 4. Combine `pre`, `lin`, and `phasePlaced`
  let S := LinearExitCircuit.width n + m
  have wp : n ≤ S := room.trans (Nat.le_add_right ..)
  have wl : LinearExitCircuit.width n ≤ S := Nat.le_add_right ..
  let preLift := pre.map (Layer.rename (Fin.castLEEmb wp))
  let linLift := lin.map (Layer.rename (Fin.castLEEmb wl))
  let suffix : Program (Fin S) := preLift ++ linLift ++ phasePlaced
  have preLiftRead : read ((prefixCircuitEmitter (rawCompactPhysicalPreCode bound oldWidth)
      (CompactExit.suffixWidthQuery bound oldWidth)).output t).toList = some ⟨S, preLift⟩ :=
    prefixCircuitEmitter_read _ _ t pre wp preRead (sufWidthEval 0)
  have linLiftRead : read ((prefixCircuitEmitter (CompactExit.linearEmitter bound oldWidth)
      (CompactExit.suffixWidthQuery bound oldWidth)).output t).toList = some ⟨S, linLift⟩ :=
    prefixCircuitEmitter_read _ _ t lin wl linRead (sufWidthEval 0)
  have suffixRead : read ((compactNativeMergeSuffix bound oldWidth).output t).toList = some ⟨S, suffix⟩ :=
    serialGen_read _ _ t S (preLift ++ linLift) phasePlaced
      (serialGen_read _ _ t S preLift linLift preLiftRead linLiftRead)
      phasePlacedRead
  -- 5. Depth = 4 + 13 + 5 = 22
  have suffixDepth : depth suffix = 22 := by
    have dPre : pre.length = 4 := physicalCompactPre_depth s hd h rows old oldInj order
    have dLin : lin.length = 13 := LinearExitCircuit.program_depth _ _
    have dPhase : (GraphPhaseEmit.program (ExitCompile.first edges) (ExitCompile.second edges)).length = 5 :=
      GraphPhaseEmit.program_depth _ _
    change (preLift ++ linLift ++ phasePlaced).length = 22
    simp only [preLift, linLift, phasePlaced, RuntimeGraphPhase.placedProgram,
      List.length_append, List.length_map, dPre, dLin, dPhase]
  -- 6. Exact clean action on the post-child state
  obtain ⟨clocks, tailProg, tailBytes, tailDec, tailAct⟩ :=
    rawSelectedExtraction_contract bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro
      degree h rows order bankExact oldExact retExact
  have canonical := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
    s name inj cuts table hd hro degree h rows order bankExact oldExact retExact
  have clockUnique : clocks = numberedExtractionClocks esAmb rawAxes := by
    have eq := congrArg Input.toList (tailBytes.symm.trans canonical)
    simp only [Input.toList_ofList] at eq
    have codesEq := congrArg (fun ts => parse (putNat n ++ ts)) eq
    change parse (CircuitCode.mk n clocks).bits = parse (CircuitCode.mk n _).bits at codesEq
    rw [parse_bits, parse_bits, Option.some.injEq] at codesEq
    exact congrArg CircuitCode.clocks codesEq
  rw [clockUnique, numberedExtractionClocks_encode] at tailDec
  change (encode ((ExtractionClifford.interactions rawAxes).map (Layer.rename esAmb.toEmbedding))).decode =
    some tailProg at tailDec
  rw [decode_encode, Option.some.injEq] at tailDec
  have tailProgEq : tailProg = ExitTransfer.program us := by
    rw [← tailDec]
    exact (ExitTransfer.placedInteractions esAmb.toEmbedding rawAxes).symm
  refine ⟨S, wp, suffix, suffixRead, suffixDepth, ?_⟩
  intro ψ
  rw [← CompactExit.sourceFrame_cleanPrefix wp, ← CompactExit.sourceFrame_cleanPrefix wp]
  have cleanAct := ExitCompile.sourceProgram_clean pre us edges (scanDirectEdges_bit us disjoint) room
    (relabel e (execute (W := Wl c s.spectators.Wire) (mergeEmitter.namedSteps s)
      (run (ι := Wl c s.spectators.Wire) (mergeGadget s).enter
        (tensor ψ (run (ι := Res c) (mergeGadget s).prepare (NativeBank.basis fun _ => false))))))
  change run suffix _ = _
  rw [cleanAct]
  congr 2
  rw [run_append, physicalCompactPre_run s hd h rows old oldInj order, ← tailProgEq, ← run_append]
  exact tailAct ψ

/-! ## Combined around-child exterior contract -/

/-- Both the constant-depth compact prefix (`≤ 65 + catDepth (max bound 5)`) and
the 22-clock clean compact suffix decode from the same raw operand and share
one symbolic occurrence witness. -/
theorem compactNativeMergeAroundChild_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let n := CanonicalMergeOldWidth s
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (F S : ℕ) (preFit : n ≤ F) (sufFit : n ≤ S) (front : Program (Fin F)) (suffix : Program (Fin S)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let child := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((compactNativeMergePrefix bound oldWidth).output t).toList = some ⟨F, front⟩ ∧
        depth front ≤ 65 + catDepth (max bound 5) ∧
        read ((compactNativeMergeSuffix bound oldWidth).output t).toList = some ⟨S, suffix⟩ ∧
        depth suffix = 22 ∧
        (∀ ψ : Ket s.old.Wire,
          run front (cleanPrefix preFit (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix preFit (relabel child (run (ι := Wl s.chain s.spectators.Wire) g.enter
              (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) ∧
        ∀ ψ : Ket s.old.Wire,
          run suffix (cleanPrefix sufFit (relabel child (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s)
            (run (ι := Wl s.chain s.spectators.Wire) g.enter
              (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false))))))) =
            cleanPrefix sufFit (relabel child
              (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records)) := by
  obtain ⟨bs, h, symbolic⟩ := rawMergedBanks_output bound s.chain name inj cuts table hd hro degree
  obtain ⟨F, preFit, front, frontRead, frontDepth, frontAct⟩ :=
    compactNativeMergePrefix_read bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  obtain ⟨S, sufFit, suffix, suffixRead, suffixDepth, suffixAct⟩ :=
    compactNativeMergeSuffix_read bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  exact ⟨bs, h, F, S, preFit, sufFit, front, suffix,
    symbolic, frontRead, frontDepth, suffixRead, suffixDepth, frontAct, suffixAct⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
