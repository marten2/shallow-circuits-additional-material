module

public import DepthReduction.Uniform.TerminalMergeAfterPairs
public import DepthReduction.Uniform.TerminalMergeMiddleSemantics
public import DepthReduction.Uniform.TerminalMergeOrdinaryBody

/-! # Exact native body of a merge on the original ordinary encoding

The stage begins with the pair state already prepared. Its only further
workspace is the clean private workspace of the numbered middle.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalCompose TerminalNameFlatten TerminalMergeBanks
  TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Append the terminal compiler's workspace while retaining the
coordinates of the physical preparation, entry and exit. -/
def nativeBodyBoundary {n : ℕ} (ss : List (Step (Fin n))) (p : Program (Fin n)) :
    Program (Fin (n+privateWidth ss)) :=
  (parallel p ([] : Program (Aux ss))).map (Layer.rename (chainLayout ss).toEmbedding)

theorem nativeBodyBoundary_clean {n : ℕ} (ss : List (Step (Fin n)))
    (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    run (nativeBodyBoundary ss p) (relabel (chainLayout ss) (cleanInput ψ)) =
      relabel (chainLayout ss) (cleanInput (run p ψ)) := by
  rw [nativeBodyBoundary,rename_run,logical_action]

/-- Emit the physical copy/retire, entry, native middle and exit on
the same allocation. On the prepared pairs they compose exactly for
arbitrary logical and spectator kets and return the middle work to zero. -/
theorem rawNativeMergeAfterPairs_bank_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (prepCode : CircuitCode) (prep input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      (rawMergedBanks bound).output t =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawCopyRetireClocks bound oldWidth).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawPhysicalMiddle bound oldWidth).output t = Input.ofList (terminalChainCode ss).bits ∧
      (terminalChainCode ss).decode = some (terminalChainProgram ss) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run (nativeBodyBoundary ss (prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit)
          (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel (chainLayout ss) (cleanInput (relabel leave
          (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  obtain ⟨bs,h,code,prep,input,exit,bank,_,prepBytes,decode,entryBytes,exitBytes,act⟩ :=
    rawPhysicalMergeAfterPairs_output bound oldWidth s name inj cuts table hd hro degree oldExact
  refine ⟨bs,h,code,prep,input,exit,bank,prepBytes,decode,entryBytes,
    rawPhysicalMiddle_output bound oldWidth s name inj cuts table hd hro degree oldExact h bank,
    terminalChainCode_decode _,exitBytes,fun ψ => ?_⟩
  rw [run_append,run_append,nativeBodyBoundary_clean,terminalChainProgram_clean,nativeBodyBoundary_clean,
    physicalMiddleSteps_execute,act]

/-- The native body on the prepared pair state. -/
theorem rawNativeMergeAfterPairs_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (prepCode : CircuitCode) (prep input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      (rawCopyRetireClocks bound oldWidth).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawPhysicalMiddle bound oldWidth).output t = Input.ofList (terminalChainCode ss).bits ∧
      (terminalChainCode ss).decode = some (terminalChainProgram ss) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run (nativeBodyBoundary ss (prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit)
          (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel (chainLayout ss) (cleanInput (relabel leave
          (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  obtain ⟨bs,h,code,prep,input,exit,_,copyBytes,decode,entryBytes,midBytes,midDecode,exitBytes,act⟩ :=
    rawNativeMergeAfterPairs_bank_output bound oldWidth s name inj cuts table hd hro degree oldExact
  exact ⟨bs,h,code,prep,input,exit,copyBytes,decode,entryBytes,midBytes,midDecode,exitBytes,act⟩

/-- Starting with the original ordinary encoding, obtain all four native
body streams without supplied widths, layouts or intermediate banks.
The circuit's initialized boundary is the manuscript's pair state. -/
theorem ordinaryNativeMergeAfterPairs_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let name := ordinaryBodyName p
    let inj := ordinaryBodyName_injective p
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (prepCode : CircuitCode) (prep input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ((rawCopyRetireClocks 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      ((rawEnterSerializer 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      ((rawPhysicalMiddle 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (terminalChainCode ss).bits ∧
      (terminalChainCode ss).decode = some (terminalChainProgram ss) ∧
      ((rawLeaveSerializer 4 exteriorOldCount).comp ordinaryBodyOperand).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run (nativeBodyBoundary ss (prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit)
          (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel (chainLayout ss) (cleanInput (relabel leave
          (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let cuts := emittedEliminatedCuts p
  have source : ordinaryBodyOperand.output (Input.ofList (encode p).bits) =
      mergeTape cuts (encodedBanks s.chain name) :=
    ordinaryEliminatedRaw_output p ordinary
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← source,ordinaryBodyOperand_width p ordinary,show Fintype.card s.spectators.Wire = 0 by
      exact Fintype.card_pempty,Nat.add_zero]
  dsimp only
  simp only [Transducer.comp_output,source]
  exact rawNativeMergeAfterPairs_output 4 exteriorOldCount s name (ordinaryBodyName_injective p) cuts
    (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width

end

end DepthReduction.Uniform.TerminalMergeReceiver
