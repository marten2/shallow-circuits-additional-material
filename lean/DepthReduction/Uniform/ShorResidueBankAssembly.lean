module

public import DepthReduction.Uniform.ShorResidueTreeTraversal
public import DepthReduction.Uniform.ShorResidueLookupDecode
public import DepthReduction.Uniform.ShorResidueBankBroadcast
public import DepthReduction.Uniform.ShorResidueBankScatterPlacement
public import DepthReduction.Uniform.ShorParityComposition

/-! # The complete source-emitted residue bank on the common physical layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorUniform ShorParityEmit TerminalSource

noncomputable section

private def copyCode (src : Source) : CircuitCode :=
  encode [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]

private theorem copyWidth_eq (src : Source) : (copyCode src).width = residueNumberedWidth src := by
  change src.exponentWidth+bankDestinations src = _
  unfold bankDestinations residueNumberedWidth
  omega

private def replayPrefix := serialGen emitBankBroadcast (serialGen emitBankScatter (emitResidueTree true))
private def replayBody := serialGen emitBankFlagBroadcast (serialGen emitBankLookup emitBankFlagBroadcast)
private def replaySuffix := serialGen (emitResidueTree false) (serialGen emitBankScatter emitBankBroadcast)

/-- Emit the physical residue oracle's exponent copies, all native
count and lookup clocks, and the cleanup stages on the original tape. -/
@[no_expose] def emitPhysicalResidueBank : Transducer := serialGen replayPrefix (serialGen replayBody replaySuffix)

@[no_expose] def physicalResidueBankCode (src : Source) : CircuitCode :=
  let copy := (copyCode src).clocks
  let scatter := [scatterRowSpec src]
  let flags := [placedLookupRows src .flagCopy]
  ⟨residueNumberedWidth src, copy ++ scatter ++ (residueTreeCode src true).clocks ++
    flags ++ lookupKinds.map (placedLookupRows src) ++ flags ++ (residueTreeCode src false).clocks ++
    scatter ++ copy⟩

theorem physicalResidueBankCode_width (src : Source) :
    (physicalResidueBankCode src).width = residueNumberedWidth src := by
  unfold physicalResidueBankCode
  rfl

theorem physicalResidueBankCode_clocks (src : Source) :
    (physicalResidueBankCode src).clocks =
      (encode [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]).clocks ++
        [scatterRowSpec src] ++ (residueTreeCode src true).clocks ++
        [placedLookupRows src .flagCopy] ++ lookupKinds.map (placedLookupRows src) ++
        [placedLookupRows src .flagCopy] ++ (residueTreeCode src false).clocks ++ [scatterRowSpec src] ++
        (encode [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]).clocks := by
  rfl

theorem emitPhysicalResidueBank_output (src : Source) :
    emitPhysicalResidueBank.output src.tape = Input.ofList (physicalResidueBankCode src).bits := by
  let C := (copyCode src).clocks
  let S := [scatterRowSpec src]
  let F := [placedLookupRows src .flagCopy]
  let L := lookupKinds.map (placedLookupRows src)
  let U := (residueTreeCode src true).clocks
  let D := (residueTreeCode src false).clocks
  let c := fun rows => (⟨residueNumberedWidth src,rows⟩ : CircuitCode)
  have copy : emitBankBroadcast.output src.tape = Input.ofList (c C).bits := by
    rw [emitBankBroadcast_output]
    change Input.ofList (copyCode src).bits = _
    have eq : copyCode src = c C := by
      change copyCode src = ⟨residueNumberedWidth src,(copyCode src).clocks⟩
      conv_rhs => rw [← copyWidth_eq src]
    rw [eq]
  have pre : replayPrefix.output src.tape = Input.ofList (c (C++(S++U))).bits := by
    exact serialGen_output _ _ _ (c C) (c (S++U)) rfl copy
      (serialGen_output _ _ _ (c S) (c U) rfl (emitBankScatter_output src) (emitResidueTree_output src true))
  have mid : replayBody.output src.tape = Input.ofList (c (F++(L++F))).bits := by
    exact serialGen_output _ _ _ (c F) (c (L++F)) rfl (emitBankFlagBroadcast_output src)
      (serialGen_output _ _ _ (c L) (c F) rfl (emitBankLookup_output src) (emitBankFlagBroadcast_output src))
  have post : replaySuffix.output src.tape = Input.ofList (c (D++(S++C))).bits := by
    exact serialGen_output _ _ _ (c D) (c (S++C)) rfl (emitResidueTree_output src false)
      (serialGen_output _ _ _ (c S) (c C) rfl (emitBankScatter_output src) copy)
  have joined := serialGen_output _ _ _ (c (C++(S++U))) (c ((F++(L++F))++(D++(S++C)))) rfl pre
    (serialGen_output _ _ _ (c (F++(L++F))) (c (D++(S++C))) rfl mid post)
  simpa only [emitPhysicalResidueBank,physicalResidueBankCode,c,C,S,F,L,U,D,List.append_assoc] using joined

theorem emitPhysicalResidueBank_workspace :
    ∃ C, ∀ n, emitPhysicalResidueBank.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitPhysicalResidueBank.workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorResidueSource
