module

public import DepthReduction.Uniform.TerminalMergeAroundChild
public import DepthReduction.Exact.SuppliedFamilies

/-! # The source-emitted preparation and the two separate merge exteriors -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks TerminalCompose
  TerminalSerializedChain TerminalSeedSerialize TerminalNamedCut SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] Merge.decRes

/-- Emit only the resource preparation. The input Clifford is a separate
stream and can run after resource preparations from other passes. -/
@[no_expose] def rawMergePrepareOnly (bound : ℕ) (oldWidth : Query) : Transducer :=
  let tel := rawTelSwapSchedule bound oldWidth
  let graph := rawGraphPreparationSerializer bound oldWidth
  let write := rawWriteOnAmbient bound oldWidth
  let copy := (unaryStream (declaredCircuitWidth graph)).append (rawCopyRetireClocks bound oldWidth)
  let tail := serialGen (serialGen graph write) copy
  serialGen tel (prefixCircuitEmitter tail (declaredCircuitWidth tel))

private theorem decodeClock_length {n : ℕ} (clocks : List (List GateCode)) (p : Program (Fin n))
    (decoded : clocks.mapM (decodeClock n) = some p) : depth p = clocks.length := by
  induction clocks generalizing p with
  | nil => simp at decoded; subst p; rfl
  | cons row rest ih =>
    cases h : decodeClock n row with
    | none => simp [h] at decoded
    | some l =>
      cases f : rest.mapM (decodeClock n) with
      | none => simp [h,f] at decoded
      | some q =>
        rw [List.mapM_cons,h,f] at decoded
        change some (l :: q) = some p at decoded
        cases Option.some.inj decoded
        simpa only [depth,List.length_cons] using congrArg Nat.succ (ih q f)

/-- The actual source stream produces the manuscript resource tensor on the
shared extraction chart. This equation holds with an arbitrary old ket
and exactly zero compiler workspace. -/
theorem rawMergePrepareOnly_read (bound : ℕ) (oldWidth : Query)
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
    ∃ (N : ℕ) (fits : n ≤ N) (prep : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let entry := alignedPrepAmbient s h rows order old oldInj
      let child := extractionAmbient s h rows order old oldInj
      read ((rawMergePrepareOnly bound oldWidth).output t).toList = some ⟨N,prep⟩ ∧
      depth prep ≤ 62 + catDepth (max bound 5) ∧
      ∀ ψ : Ket s.old.Wire,
        run prep (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
          cleanPrefix fits (relabel child
            (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let n := CanonicalMergeOldWidth s
  let m := CanonicalMergeWidth s
  let reach : n ≤ m := Nat.le_add_right ..
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let A := alignedPrepAmbient s h rows order old oldInj
  let E := canonicalTelAmbient s h rows order old oldInj
  let B := selectedExtractionAmbient s h rows order old oldInj
  let D := extractionAmbient s h rows order old oldInj
  let cap := (graphKeyLimitQuery bound).eval t 0
  let place := Function.Embedding.inr.trans A.toEmbedding
  let graph := physicalGraphPreparation old oldInj place cap
  let graphMachine := rawGraphPreparationSerializer bound oldWidth
  obtain ⟨N,tel,telFits,telRead,telDepth,telAct⟩ :=
    rawTelSwapSchedule_exact bound oldWidth s name inj cuts table hd hro degree h symbolic oldExact
  obtain ⟨write,writeRead,writeDepth,writeAct⟩ :=
    rawWriteOnAmbient_beforePairs bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  obtain ⟨copyCode,copy,_,copyClocks,copyBytes,copyRead,copyAct⟩ :=
    rawCopyRetireClocks_action bound oldWidth s name inj cuts table hd hro degree h symbolic oldExact
  have graphRead : read (graphMachine.output t).toList = some ⟨n,graph⟩ := by
    change read ((rawGraphPreparationSerializer bound oldWidth).output t).toList = _
    rw [rawGraphPreparationSerializer_output bound oldWidth s name inj cuts table hd hro degree h symbolic oldExact,
      Input.toList_ofList,read_encode_bits]
  let copyMachine := (unaryStream (declaredCircuitWidth graphMachine)).append (rawCopyRetireClocks bound oldWidth)
  have readCopy : read (copyMachine.output t).toList = some ⟨n,copy⟩ := by
    have width := declaredCircuitWidth_eval graphMachine t graph graphRead 0
    change read (((unaryStream (declaredCircuitWidth graphMachine)).append
      (rawCopyRetireClocks bound oldWidth)).output t).toList = _
    rw [Transducer.append_output,unaryStream_output,width,copyBytes,Input.append_ofList,Input.toList_ofList]
    change read (CircuitCode.mk n copyCode.clocks).bits = _
    rw [read_bits,copyRead]
    rfl
  let tail := (graph ++ write) ++ copy
  let tailMachine := serialGen (serialGen graphMachine (rawWriteOnAmbient bound oldWidth)) copyMachine
  have tailRead : read (tailMachine.output t).toList = some ⟨n,tail⟩ :=
    serialGen_read _ _ t n _ _ (serialGen_read _ _ t n _ _ graphRead writeRead) readCopy
  let fits : n ≤ N := reach.trans telFits
  let prep := tel ++ tail.map (Layer.rename (Fin.castLEEmb fits))
  refine ⟨N,fits,prep,?_,?_,?_⟩
  · have width := declaredCircuitWidth_eval _ t tel telRead 0
    exact serialGen_read _ _ t N _ _ telRead (prefixCircuitEmitter_read _ _ t tail fits tailRead width)
  · have graphDepth : depth graph = 6 := physicalGraphPreparation_depth old oldInj place cap
    have copyDepth : depth copy = 4 := (decodeClock_length copyCode.clocks copy copyRead).trans copyClocks
    simp only [prep,tail,depth,List.length_append,List.length_map]
    change tel.length ≤ _ at telDepth
    change graph.length = _ at graphDepth
    change write.length ≤ _ at writeDepth
    change copy.length = _ at copyDepth
    omega
  · intro ψ
    let init := NativeBank.basis (fun _ : Res c => false)
    let start := relabel A (tensor ψ init)
    let graphInput := relabel A (tensor ψ (run (ι := Res c) (beforeMergeGraph c) init))
    let prepared := relabel B (tensor ψ (run (ι := Res c) (pairsProg c) init))
    let preparedInChart := relabel D (tensor ψ (run (ι := Res c) (prepProgram c) init))
    have telAction : run tel (cleanPrefix fits start) = cleanPrefix fits graphInput := by
      have actual := telAct ψ
      change run tel (cleanPrefix telFits (relabel E (catalystZeroPad (tensor ψ init)))) =
        cleanPrefix telFits (relabel E (catalystZeroPad
          (tensor ψ (run (ι := Res c) (beforeMergeGraph c) init)))) at actual
      rw [canonicalTelAmbient_cleanPrefix,canonicalTelAmbient_cleanPrefix,cleanPrefix_trans,cleanPrefix_trans]
        at actual
      exact actual
    have tailAction : run tail graphInput = preparedInChart := by
      have graphAct : run graph graphInput =
          relabel A (tensor ψ (run (ι := Res c) (beforeMergeWrite c) init)) :=
        physicalGraph_beforeWrite old oldInj A cap
          (fun p => graphKeyLimitQuery_covers bound c name cuts hd hro degree 0 p) ψ
      change run ((graph ++ write) ++ copy) graphInput = preparedInChart
      rw [run_append (graph ++ write) copy,run_append graph write,graphAct,writeAct ψ]
      change run copy prepared = _
      rw [copyAct,copyRetire_prepared s h rows order old oldInj ψ]
      exact mergePreparation_onSelectedChart s h rows order old oldInj ψ
    change run prep (cleanPrefix fits start) = cleanPrefix fits preparedInChart
    rw [run_append,telAction,prefixCircuit_logical,tailAction]

/-- Run one resource preparation on a separate all-zero block. Its dummy
old register and its outer private work are both zero at the output.
The resource can be routed to the round independently of the live data. -/
theorem rawMergePrepareOnly_zero (bound : ℕ) (oldWidth : Query)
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
    ∃ (N : ℕ) (fits : n ≤ N) (prep : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := extractionAmbient s h rows order old oldInj
      read ((rawMergePrepareOnly bound oldWidth).output t).toList = some ⟨N,prep⟩ ∧
      depth prep ≤ 62 + catDepth (max bound 5) ∧
      run prep (NativeBank.basis fun _ => false) =
        cleanPrefix fits (relabel child
          (tensor (NativeBank.basis fun _ : s.old.Wire => false)
            (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))) := by
  obtain ⟨N,fits,prep,decoded,depth,act⟩ :=
    rawMergePrepareOnly_read bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic
  refine ⟨N,fits,prep,decoded,depth,?_⟩
  let old := fun a : s.chain.Register => name a.val
  let oldInj := inj.comp (Subtype.val_injective (p := fun v => v ∈ s.chain.wires))
  let entry := alignedPrepAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
  have zeroStart : cleanPrefix fits (relabel entry
      (tensor (NativeBank.basis fun _ : s.old.Wire => false)
        (NativeBank.basis fun _ : (mergeEmitter.fresh s).Wire => false))) = NativeBank.basis (fun _ => false) := by
    unfold cleanPrefix
    rw [Exact.ParallelKetFamilies.tensor_zero_basis,Exact.ParallelKetFamilies.relabel_zero_basis,
      clean_tensor,Exact.ParallelKetFamilies.tensor_zero_basis,Exact.ParallelKetFamilies.relabel_zero_basis]
  exact (congrArg (run prep) zeroStart.symm).trans (act (NativeBank.basis fun _ : s.old.Wire => false))

theorem rawMergePrepareOnly_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawMergePrepareOnly bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawMergePrepareOnly bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
