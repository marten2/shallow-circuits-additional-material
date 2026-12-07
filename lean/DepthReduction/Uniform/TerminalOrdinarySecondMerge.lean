module

public import DepthReduction.Uniform.TerminalMergeRawRecursive
public import DepthReduction.Uniform.TerminalMergeChildElimination

/-! # Compose two source-emitted symbolic merge passes

The intermediate raw operand is re-read through the verified read-only
elimination stream. The theorem is about the emitted banks and cuts.
The native gate preparation and exterior circuits of both passes are
separate from this source transformation.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalMergeRecords TerminalMergeReceiver TerminalNamedCut
  TerminalOrdinaryElimination TerminalSourceNamedFrame SerializedSeedNames

noncomputable section

def ordinarySecondMergeTape : Transducer :=
  (rawMergeChildTape 12).comp (TerminalMergeChildElimination.emitOperand.comp ordinaryMergeChildTape)

theorem ordinarySecondMergeTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      let first := factorChildChain (factorExpandedBanks h)
      let operand := Elim.elimChain first
      let operandName := eliminatedName (factorPositionCode old)
      ∃ rows : List (Poly (Sym operand)), ∃ h₂ : List.Forall₂ List.Perm rows (symBanks operand),
        let d := factorChildChain (factorExpandedBanks h₂)
        let names := factorPositionCode (fun a : operand.Register => operandName a.val)
        let cuts := encodedCuts d names
        ordinarySecondMergeTape.output (Input.ofList (encode p).bits) =
          mergeTape cuts (encodedBanks d names) ∧
        CutTable d names cuts ∧ IsHD d ∧ DegreeLE d 10 ∧
        List.Forall₂ List.Perm d.banks ((mergeBanks operand).map (rename (receiverRelabel h₂))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old := fun _ _ e => Subtype.ext
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective e)
  obtain ⟨banks,h,bytes,table,hd,deg,_⟩ := ordinaryMergeChildTape_output p ordinary
  let first := factorChildChain (factorExpandedBanks h)
  let firstName := factorPositionCode old
  let firstCuts := encodedCuts first firstName
  have inj₁ : Function.Injective firstName := factorPositionCode_injective old inj
  have degree : DegreeLE first 12 := fun b hb u hu => (deg b hb u hu).trans (by decide)
  obtain ⟨eliminated,table₂,hd₂,ro₂,width₂⟩ :=
    TerminalMergeChildElimination.emitOperand_next first firstName inj₁ firstCuts table hd degree
  refine ⟨banks,h,?_⟩
  rw [ordinarySecondMergeTape,Transducer.comp_output,Transducer.comp_output,bytes,eliminated]
  exact rawMergeChildTape_output 12 (Elim.elimChain first) (eliminatedName firstName)
    (eliminatedName_injective (c := first) firstName inj₁) _ table₂ hd₂ ro₂ width₂

theorem ordinarySecondMergeTape_workspace :
    ∃ C, ∀ n, ordinarySecondMergeTape.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinarySecondMergeTape.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
