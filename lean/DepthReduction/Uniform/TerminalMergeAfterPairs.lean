module

public import DepthReduction.Uniform.TerminalMergePhysicalBody
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # Emit and execute the merge after the pair preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalChain
  TerminalInput TerminalNameFlatten TerminalMergeBanks TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The four emitted preparation clocks transform the pair state
exactly into the original fully prepared merge input. -/
theorem copyRetire_prepared (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket s.old.Wire) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := selectedExtractionAmbient s h rows order old inj
    let a := Function.Embedding.inr.trans e.toEmbedding
    run ((encProg s.chain ++ [retLayer s.chain]).map (Layer.rename a))
      (relabel e (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))) =
      relabel e (tensor ψ (run (prepProgram s.chain) (NativeBank.basis fun _ => false))) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := selectedExtractionAmbient s h rows order old inj
  let p := encProg s.chain ++ [retLayer s.chain]
  let r := run (pairsProg s.chain) (NativeBank.basis fun _ => false)
  change run (p.map (Layer.rename (Function.Embedding.inr.trans e.toEmbedding))) (relabel e (tensor ψ r)) = _
  rw [← Pair.map_rename_rename,← Pair.nil_parallel_eq,rename_run,parallel_run,run_nil]
  rw [show prepProgram s.chain = pairsProg s.chain ++ p from List.append_assoc _ _ _,
    run_append (pairsProg s.chain) p]

/-- With one common source-derived allocation, emit the copy and retire
preparation, both exteriors and the child tape. Starting after the pair
preparation, the decoded programs and the child steps implement the
entire merge exactly. -/
theorem rawPhysicalMergeAfterPairs_output (bound : ℕ) (oldWidth : Query)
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
      let child := factorChildChain rows
      let codes := factorPositionCode old
      let f := factorMiddleLayout s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      (rawMergedBanks bound).output t =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawMergeChildTape bound).output t = mergeTape (encodedCuts child codes) (encodedBanks child codes) ∧
      (rawCopyRetireClocks bound oldWidth).output t = Input.ofList (putList (putList putGate) prepCode.clocks) ∧
      (CircuitCode.mk N prepCode.clocks).decode = some prep ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (execute ((child.steps.map (retain (mergeEmitter.advance s).spectators)).map (renameStep f))
          (run (prep ++ input) (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
        relabel leave (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  obtain ⟨bs,h,input,exit,bank,child,inBytes,outBytes,body⟩ :=
    rawPhysicalMergeBody_bank_output bound oldWidth s name inj cuts table hd hro degree oldExact
  obtain ⟨code,prep,_,_,prepBytes,decode,act⟩ :=
    rawCopyRetireClocks_action bound oldWidth s name inj cuts table hd hro degree h bank oldExact
  refine ⟨bs,h,code,prep,input,exit,bank,child,prepBytes,decode,inBytes,outBytes,fun ψ => ?_⟩
  rw [run_append,act,copyRetire_prepared]
  exact body ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
