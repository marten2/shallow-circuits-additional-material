module

public import DepthReduction.Uniform.TerminalMergePhysicalExterior
public import DepthReduction.Uniform.TerminalMergeMiddleAction
public import DepthReduction.Uniform.TerminalMergePrepAlignment

/-! # Exact first-merge action from the physical preparation boundary -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalChain
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule
  TerminalNameFlatten TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The raw tape supplies both exterior programs and the child chain.
They compose exactly on the prepared state, including arbitrary
entanglement of active and spectator wires. -/
theorem rawPhysicalMergeBody_bank_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := factorChildChain rows
      let codes := factorPositionCode old
      let v := (mergeEmitter.advance s).spectators
      let f := factorMiddleLayout s h rows order old oldInj
      let e := extractionAmbient s h rows order old oldInj
      let ePrep := selectedExtractionAmbient s h rows order old oldInj
      (rawMergedBanks bound).output t =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawMergeChildTape bound).output t = mergeTape (encodedCuts child codes) (encodedBanks child codes) ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (execute ((child.steps.map (retain v)).map (renameStep f)) (run input
          (relabel ePrep (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel e (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  obtain ⟨bs,h,input,exit,bank,enterBytes,exitBytes,enterAct,exitAct⟩ :=
    rawPhysicalExterior_output bound oldWidth s name inj cuts table hd hro degree oldExact
  refine ⟨bs,h,input,exit,bank,rawFactorMiddleWitness s h bound name inj cuts bank,
    enterBytes,exitBytes,fun ψ => ?_⟩
  let old : s.chain.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let g := mergeGadget s
  let ξ : Ket (Wl s.chain s.spectators.Wire) :=
    tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false))
  have prep := mergePreparation_onSelectedChart s h rows order old oldInj ψ
  change _ = _ at prep
  have entry := enterAct ξ
  have middle := factorMiddleLayout_execute s h rows order old oldInj
    (run (ι := Wl s.chain s.spectators.Wire) g.enter ξ)
  have oldPrep : g.prepare = prepProgram s.chain := rfl
  change run exit (execute _ (run input (relabel (selectedExtractionAmbient s h rows order old oldInj) ξ))) = _
  rw [← oldPrep] at prep
  rw [prep,entry]
  exact (congrArg (run exit) middle).trans (exitAct ψ)

/-- The raw tape supplies both exterior programs and the child chain.
They compose exactly on the prepared state, including arbitrary
entanglement of active and spectator wires. -/
theorem rawPhysicalMergeBody_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := factorChildChain rows
      let codes := factorPositionCode old
      let v := (mergeEmitter.advance s).spectators
      let f := factorMiddleLayout s h rows order old oldInj
      let e := extractionAmbient s h rows order old oldInj
      let ePrep := selectedExtractionAmbient s h rows order old oldInj
      (rawMergeChildTape bound).output t = mergeTape (encodedCuts child codes) (encodedBanks child codes) ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (execute ((child.steps.map (retain v)).map (renameStep f)) (run input
          (relabel ePrep (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel e (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  obtain ⟨bs,h,input,exit,_,child,left,right,act⟩ :=
    rawPhysicalMergeBody_bank_output bound oldWidth s name inj cuts table hd hro degree oldExact
  exact ⟨bs,h,input,exit,child,left,right,act⟩

/-- Add the physical width to either counted exterior stream. -/
def rawPhysicalExteriorCode (outgoing : Bool) (bound : ℕ) (oldWidth : Query) : Transducer :=
  let width := Query.addLengths oldWidth (rawExteriorFreshWidth bound)
  (unaryStream width).append (if outgoing then rawLeaveSerializer bound oldWidth
    else rawEnterSerializer bound oldWidth)

/-- The production readers accept the raw entry and exit streams at
one source-computed width, on the same allocation as the emitted child. -/
theorem rawPhysicalMergeBody_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := factorChildChain rows
      let codes := factorPositionCode old
      let layout := factorMiddleLayout s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      (rawMergeChildTape bound).output t = mergeTape (encodedCuts child codes) (encodedBanks child codes) ∧
      read ((rawPhysicalExteriorCode false bound oldWidth).output t).toList = some ⟨N,input⟩ ∧
      read ((rawPhysicalExteriorCode true bound oldWidth).output t).toList = some ⟨N,exit⟩ ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (execute ((child.steps.map (retain (mergeEmitter.advance s).spectators)).map (renameStep layout))
          (run input (relabel entry (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel leave (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let old : c.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,_,_,bank,_,_,_,_⟩ :=
    rawPhysicalExterior_output bound oldWidth s name inj cuts table hd hro degree oldExact
  let rows := factorExpandedBanks h
  have actual : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,bank]
    exact factorPhysicalBanks_output old oldInj h
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h actual
  have width : (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 = N := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,fresh]
  obtain ⟨bs',h',input',exit',child,bytesIn,bytesOut,act⟩ :=
    rawPhysicalMergeBody_output bound oldWidth s name inj cuts table hd hro degree oldExact
  have parsed (b : Bool) (p : Program (Fin N))
      (bytes : (if b then rawLeaveSerializer bound oldWidth else rawEnterSerializer bound oldWidth).output t =
        Input.ofList (putList (putList putGate) (encode p).clocks)) :
      read ((rawPhysicalExteriorCode b bound oldWidth).output t).toList = some ⟨N,p⟩ := by
    rw [rawPhysicalExteriorCode,Transducer.append_output,unaryStream_output,width,bytes,
      Input.append_ofList,Input.toList_ofList]
    exact read_encode_bits p
  exact ⟨bs',h',input',exit',child,parsed false input' bytesIn,parsed true exit' bytesOut,act⟩

theorem rawPhysicalExteriorCode_workspace (outgoing : Bool) (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawPhysicalExteriorCode outgoing bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPhysicalExteriorCode outgoing bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
