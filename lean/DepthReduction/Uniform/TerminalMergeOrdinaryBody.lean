module

public import DepthReduction.Uniform.TerminalMergePhysicalBody
public import DepthReduction.Uniform.TerminalMergePortLabelSchedule

/-! # The prepared merge body on an encoded ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalChain
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule
  TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def ordinaryBodyOperand : Transducer := ordinaryEliminatedRaw

/-- The compact ordinary frame uses the active register and the newly
allocated merge wires. Existing spectators can be placed outside it. -/
def ordinaryBodyState {n : ℕ} (p : Program (Fin n)) : RoundState :=
  ⟨Elim.elimChain (orderedRelayChain p),⟨PEmpty,inferInstance,inferInstance⟩⟩

def ordinaryBodyName {n : ℕ} (p : Program (Fin n)) : (ordinaryBodyState p).chain.Name → ℕ :=
  eliminatedName wireName

theorem ordinaryBodyName_injective {n : ℕ} (p : Program (Fin n)) :
    Function.Injective (ordinaryBodyName p) :=
  eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective

def ordinaryBodyExterior (outgoing : Bool) : Transducer :=
  (rawPhysicalExteriorCode outgoing 4 exteriorOldCount).comp ordinaryBodyOperand

def ordinaryBodyChild : Transducer := (rawMergeChildTape 4).comp ordinaryBodyOperand

theorem ordinaryBodyOperand_width {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    exteriorOldCount.eval (ordinaryBodyOperand.output (Input.ofList (encode p).bits)) 0 =
      (activeNames (ordinaryBodyState p).chain).length := by
  rw [ordinaryBodyOperand,ordinaryEliminatedRaw_output p ordinary]
  exact exteriorOldCount_eval (ordinaryBodyState p).chain (ordinaryBodyName p)
    (ordinaryBodyName_injective p) (emittedEliminatedCuts p)

/-- Both exterior readers and the child tape use only the ordinary
circuit encoding. The exact action starts at the preparation boundary
of the compact eliminated chain. -/
theorem ordinaryBody_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let old := fun a : s.chain.Register => ordinaryBodyName p a.val
    let oldInj := (ordinaryBodyName_injective p).comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (input exit : Program (Fin N)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let child := factorChildChain rows
      let codes := factorPositionCode old
      let layout := factorMiddleLayout s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ordinaryBodyChild.output t = mergeTape (encodedCuts child codes) (encodedBanks child codes) ∧
      read ((ordinaryBodyExterior false).output t).toList = some ⟨N,input⟩ ∧
      read ((ordinaryBodyExterior true).output t).toList = some ⟨N,exit⟩ ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (execute ((child.steps.map (retain (mergeEmitter.advance s).spectators)).map (renameStep layout))
          (run input (relabel entry (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel leave (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let cuts := emittedEliminatedCuts p
  have source : ordinaryBodyOperand.output (Input.ofList (encode p).bits) =
      mergeTape cuts (encodedBanks s.chain name) :=
    ordinaryEliminatedRaw_output p ordinary
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [exteriorOldCount_eval _ _ (ordinaryBodyName_injective p),show Fintype.card s.spectators.Wire = 0 by
      exact Fintype.card_pempty,Nat.add_zero]
  dsimp only
  simp only [ordinaryBodyChild,ordinaryBodyExterior,Transducer.comp_output,source]
  exact rawPhysicalMergeBody_read 4 exteriorOldCount s name (ordinaryBodyName_injective p) cuts
    (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width

theorem ordinaryBodyExterior_workspace (outgoing : Bool) :
    ∃ C, ∀ size, (ordinaryBodyExterior outgoing).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,(ordinaryBodyExterior outgoing).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
