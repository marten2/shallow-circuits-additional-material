module

public import DepthReduction.Uniform.TerminalMergeFromZero
public import DepthReduction.Uniform.TerminalMergeSuccessor

/-! # Emit the exterior of a recursive native merge

The middle compiler is omitted. Preparation and entry leave exactly the
ket on the base register that the child will consume. The exit reads
the same physical chart and needs no additional work.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks TerminalCompose
  TerminalSerializedChain TerminalSeedSerialize TerminalNamedCut SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] Merge.decRes

/-- The copy-and-retire rows and the entry rows have the same base width. -/
@[no_expose] def rawNativeMergeEntry (bound : ℕ) (oldWidth : Query) : Transducer :=
  let width := oldWidth.addLengths (rawExteriorFreshWidth bound)
  let rows := countedClockAppend (rawCopyRetireClocks bound oldWidth) (rawEnterSerializer bound oldWidth)
  (unaryStream width).append rows

/-- The prefix stops at the child operation. It declares the width of
the preparation, which also accommodates every gate of the entry. -/
@[no_expose] def rawNativeMergePrefix (bound : ℕ) (oldWidth : Query) : Transducer :=
  let tel := rawTelSwapSchedule bound oldWidth
  let graph := rawGraphPreparationSerializer bound oldWidth
  let write := rawWriteOnAmbient bound oldWidth
  let enter := rawNativeMergeEntry bound oldWidth
  let next := serialGen (serialGen graph write) enter
  serialGen tel (prefixCircuitEmitter next (declaredCircuitWidth tel))

/-- The exit is the original source-emitted extraction, at base width. -/
@[no_expose] def rawNativeMergeSuffix (bound : ℕ) (oldWidth : Query) : Transducer :=
  rawPhysicalExteriorCode true bound oldWidth

private theorem rawNativeMergeEntry_read (bound : ℕ) (oldWidth : Query) (t : Input)
    {n : ℕ} (width : (oldWidth.addLengths (rawExteriorFreshWidth bound)).eval t 0 = n)
    (code : CircuitCode) (copy input : Program (Fin n))
    (copyBytes : (rawCopyRetireClocks bound oldWidth).output t =
      Input.ofList (putList (putList putGate) code.clocks))
    (copyRead : (CircuitCode.mk n code.clocks).decode = some copy)
    (inputBytes : (rawEnterSerializer bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode input).clocks)) :
    read ((rawNativeMergeEntry bound oldWidth).output t).toList = some ⟨n,copy ++ input⟩ := by
  rw [rawNativeMergeEntry,Transducer.append_output,unaryStream_output,width,
    countedClockAppend_output _ _ _ _ _ copyBytes inputBytes,Input.append_ofList,Input.toList_ofList]
  change read (CircuitCode.mk n (code.clocks ++ (encode input).clocks)).bits = _
  rw [read_bits]
  change Option.map (Sigma.mk (β := fun w => Program (Fin w)) n)
    ((code.clocks ++ (encode input).clocks).mapM (decodeClock n)) = _
  rw [List.mapM_append,show code.clocks.mapM (decodeClock n) = some copy from copyRead,
    show (encode input).clocks.mapM (decodeClock n) = some input from decode_encode input]
  rfl

/-- Prefix and suffix are decoded from the same raw operand and named by
the same symbolic occurrence witness. Between them the register of the
abstract named child has exactly the original extraction placement. -/
theorem rawNativeMergeAroundChild_read (bound : ℕ) (oldWidth : Query)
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
      (N : ℕ) (fits : n ≤ N) (front : Program (Fin N)) (suffix : Program (Fin n)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let child := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawNativeMergePrefix bound oldWidth).output t).toList = some ⟨N,front⟩ ∧
        read ((rawNativeMergeSuffix bound oldWidth).output t).toList = some ⟨n,suffix⟩ ∧
        (∀ ψ : Ket s.old.Wire,
          run front (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fits (relabel child (run (ι := Wl s.chain s.spectators.Wire) g.enter
              (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) ∧
        ∀ ψ : Ket s.old.Wire,
          run suffix (relabel child (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) (run (ι := Wl s.chain s.spectators.Wire) g.enter
            (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
            relabel child
              (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let n := CanonicalMergeOldWidth s
  let m := CanonicalMergeWidth s
  let reach : n ≤ m := Nat.le_add_right ..
  let g := mergeGadget s
  obtain ⟨bs,h,input,exit,bank,inputBytes,exitBytes,enterAct,exitAct⟩ :=
    rawPhysicalExterior_output bound oldWidth s name inj cuts table hd hro degree oldExact
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let A := alignedPrepAmbient s h rows order old oldInj
  let E := canonicalTelAmbient s h rows order old oldInj
  let B := selectedExtractionAmbient s h rows order old oldInj
  let D := extractionAmbient s h rows order old oldInj
  let cap := (graphKeyLimitQuery bound).eval t 0
  let graph := physicalGraphPreparation old oldInj (Function.Embedding.inr.trans A.toEmbedding) cap
  have bankExact : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,bank]
    exact factorPhysicalBanks_output old oldInj h
  have baseWidth : (oldWidth.addLengths (rawExteriorFreshWidth bound)).eval t 0 = n := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact]
  obtain ⟨N,tel,telFits,telRead,_,telAct⟩ :=
    rawTelSwapSchedule_exact bound oldWidth s name inj cuts table hd hro degree h bank oldExact
  obtain ⟨write,writeRead,_,writeAct⟩ :=
    rawWriteOnAmbient_beforePairs bound oldWidth s name inj cuts table hd hro degree oldExact h bank
  obtain ⟨copyCode,copy,_,_,copyBytes,copyRead,copyAct⟩ :=
    rawCopyRetireClocks_action bound oldWidth s name inj cuts table hd hro degree h bank oldExact
  have graphRead : read ((rawGraphPreparationSerializer bound oldWidth).output t).toList =
      some ⟨n,graph⟩ := by
    rw [rawGraphPreparationSerializer_output bound oldWidth s name inj cuts table hd hro degree h bank oldExact,
      Input.toList_ofList,read_encode_bits]
  have entryRead := rawNativeMergeEntry_read bound oldWidth t baseWidth copyCode copy input
    copyBytes copyRead inputBytes
  let tail := (graph ++ write) ++ (copy ++ input)
  let tailMachine := serialGen
    (serialGen (rawGraphPreparationSerializer bound oldWidth) (rawWriteOnAmbient bound oldWidth))
    (rawNativeMergeEntry bound oldWidth)
  have tailRead : read (tailMachine.output t).toList = some ⟨n,tail⟩ :=
    serialGen_read _ _ t n _ _ (serialGen_read _ _ t n _ _ graphRead writeRead) entryRead
  let fits : n ≤ N := reach.trans telFits
  let pre := tel ++ tail.map (Layer.rename (Fin.castLEEmb fits))
  have prefixRead : read ((rawNativeMergePrefix bound oldWidth).output t).toList = some ⟨N,pre⟩ := by
    have width := declaredCircuitWidth_eval _ t tel telRead 0
    exact serialGen_read _ _ t N _ _ telRead (prefixCircuitEmitter_read _ _ t tail fits tailRead width)
  have suffixRead : read ((rawNativeMergeSuffix bound oldWidth).output t).toList = some ⟨n,exit⟩ := by
    rw [rawNativeMergeSuffix,rawPhysicalExteriorCode,Transducer.append_output,unaryStream_output,baseWidth,
      ite_eq_left rfl,exitBytes,Input.append_ofList,Input.toList_ofList]
    exact read_encode_bits exit
  refine ⟨bs,h,N,fits,pre,exit,bank,prefixRead,suffixRead,?_,exitAct⟩
  intro ψ
  let init := NativeBank.basis (fun _ : Res c => false)
  let start := relabel A (tensor ψ init)
  let graphInput := relabel A (tensor ψ (run (ι := Res c) (beforeMergeGraph c) init))
  let prepared := relabel B (tensor ψ (run (ι := Res c) (pairsProg c) init))
  let entered := relabel D (run (ι := Wl s.chain s.spectators.Wire) g.enter (tensor ψ (run (ι := Res s.chain) g.prepare init)))
  have telAction : run tel (cleanPrefix fits start) = cleanPrefix fits graphInput := by
    have actual := telAct ψ
    change run tel (cleanPrefix telFits (relabel E (catalystZeroPad (tensor ψ init)))) =
      cleanPrefix telFits (relabel E (catalystZeroPad (tensor ψ (run (ι := Res c) (beforeMergeGraph c) init)))) at actual
    rw [canonicalTelAmbient_cleanPrefix,canonicalTelAmbient_cleanPrefix,cleanPrefix_trans,cleanPrefix_trans] at actual
    exact actual
  have tailAction : run tail graphInput = entered := by
    have graphAct : run graph graphInput =
        relabel A (tensor ψ (run (ι := Res c) (beforeMergeWrite c) init)) :=
      physicalGraph_beforeWrite old oldInj A cap
        (fun p => graphKeyLimitQuery_covers bound c name cuts hd hro degree 0 p) ψ
    change run ((graph ++ write) ++ (copy ++ input)) graphInput = entered
    rw [run_append (graph ++ write) (copy ++ input),run_append graph write,
      graphAct,writeAct ψ,run_append copy input]
    change run input (run copy prepared) = _
    rw [copyAct,copyRetire_prepared s h rows order old oldInj ψ,
      mergePreparation_onSelectedChart s h rows order old oldInj ψ,enterAct]
    rfl
  change run pre (cleanPrefix fits start) = cleanPrefix fits entered
  rw [run_append,telAction,prefixCircuit_logical,tailAction]

theorem rawNativeMergeAroundChild_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawNativeMergePrefix bound oldWidth).workspaceBits n +
      (rawNativeMergeSuffix bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) := by
  have pre : ∃ C, ∀ n, (rawNativeMergePrefix bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
    ⟨_,(rawNativeMergePrefix bound oldWidth).workspaceBits_le⟩
  have post : ∃ D, ∀ n, (rawNativeMergeSuffix bound oldWidth).workspaceBits n ≤ D*Nat.clog 2 (n+2) :=
    ⟨_,(rawNativeMergeSuffix bound oldWidth).workspaceBits_le⟩
  obtain ⟨C,h⟩ := pre
  obtain ⟨D,g⟩ := post
  refine ⟨C+D,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (h n) (g n)

end

end DepthReduction.Uniform.TerminalMergeReceiver
