module

public import DepthReduction.Uniform.TerminalMergeChildJoin
public import DepthReduction.Uniform.TerminalMergeSuccessorCounts
public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalFrame

/-! # Close a source-emitted merge with its actual terminal successor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks
  TerminalOrdinaryElimination SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- The selected middle is generated from the same raw operand as the
parent exteriors. All routing and width headers are computed from it. -/
@[no_expose] def rawMergeWithTerminalChild (bound : ℕ) (oldWidth : Query) : Transducer :=
  rawMergeWithPlacedChild bound oldWidth (rawFramedSuccessorTerminal bound oldWidth)

/-- One actual recursive merge boundary ending in the terminal case.
The compiler initializes and clears its child workspace and returns the
prescribed parent transcript on the extraction chart. -/
theorem rawMergeWithTerminalChild_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (base : pairCount s.chain.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N : ℕ) (fit : CanonicalMergeOldWidth s ≤ N) (p : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawMergeWithTerminalChild bound oldWidth).output t).toList = some ⟨N,p⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run p (cleanPrefix fit (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fit (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
  apply rawMergeWithPlacedChild_read bound oldWidth (rawFramedSuccessorTerminal bound oldWidth)
    s name inj cuts table hd hro degree oldExact
  dsimp only
  intro bs h symbolic
  have terminal : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4 :=
    (rawSuccessor_counts h).2.2.le.trans base
  obtain ⟨N,fit,p,decoded,_,action⟩ := rawFramedSuccessorTerminal_exact bound oldWidth
    s name inj cuts table hd hro degree h symbolic oldExact terminal
  exact ⟨N,fit,p,decoded,action⟩

/-- An ordinary-input transducer that actually routes and compiles the
terminal child instead of serializing the original bank executor. -/
@[no_expose] def ordinaryMergeWithTerminalChild : Transducer :=
  (rawMergeWithTerminalChild 4 exteriorOldCount).comp ordinaryBodyOperand

theorem ordinaryMergeWithTerminalChild_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (base : pairCount (ordinaryBodyState p).chain.banks.length ≤ 4) :
    let s := ordinaryBodyState p
    let t := Input.ofList (encode p).bits
    let name := ordinaryBodyName p
    let old := fun a : s.chain.Register => name a.val
    let oldInj := (ordinaryBodyName_injective p).comp Subtype.val_injective
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N : ℕ) (fits : CanonicalMergeOldWidth s ≤ N) (q : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        read (ordinaryMergeWithTerminalChild.output t).toList = some ⟨N,q⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run q (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fits (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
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
  obtain ⟨bs,h,N,fits,q,_,decoded,action⟩ := rawMergeWithTerminalChild_read 4 exteriorOldCount s name
    (ordinaryBodyName_injective p) cuts (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width base
  refine ⟨bs,h,N,fits,q,?_,action⟩
  rw [ordinaryMergeWithTerminalChild,Transducer.comp_output,source]
  exact decoded

theorem ordinaryMergeWithTerminalChild_workspace :
    ∃ C, ∀ n, ordinaryMergeWithTerminalChild.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryMergeWithTerminalChild.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
