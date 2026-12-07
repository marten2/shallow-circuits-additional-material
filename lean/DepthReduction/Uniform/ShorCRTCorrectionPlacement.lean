module

public import DepthReduction.Uniform.ShorCRTCorrectionNumbering
public import DepthReduction.Uniform.ShorCRTCorrectionSiteEmit
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # The complete serialized correction on its physical reconstruction layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionPlacement

open Circuit CircuitCode NativeBank ShorUniform ShorManySum ShorCRTNativePipeline
open ShorCRTCorrectionNumbering ShorCRTCorrectionSelect ShorResidueSource
open Exact.DyadicCatalysis Exact.PlacedReversibleRows
open Exact.CatalyticQFT (maskCRTHighWord)
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (placeProg placeProg_eq placeProg_run placeEquiv map_rename_rename)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 700000

noncomputable section

@[no_expose] def emit : Transducer :=
  SerializedCircuitRoute.routeCircuit ShorCRTCorrectionSiteEmit.emit widthQuery port

def program (src : Source) : Program (Fin (numberedWidth src)) :=
  placeProg (embedding src) (ShorCRTCorrectionSiteEmit.program src)

theorem emit_read (src : Source) : read (emit.output src.tape).toList =
    some ⟨numberedWidth src,program src⟩ := by
  rw [emit,program,placeProg_eq]
  exact SerializedCircuitRoute.routeCircuit_read _ _ _ src.tape
    (ShorCRTCorrectionSiteEmit.code src) _ (address src) _ (embedding src)
    (ShorCRTCorrectionSiteEmit.emit_output src) (widthQuery_eval src) (port_eval src)
    (fun j _ => address_le src j) (fun j => (embedding_val src j).symm)
    (ShorCRTCorrectionSiteEmit.code_decode src)

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

private def typedLocal (src : Source) : Program (ShorCRTTruthSelect.Wires (quotientWidth src) src.residueWidth) :=
  (ShorCRTCorrectionSiteEmit.program src).map (Layer.rename (ShorCRTTruthSiteEmit.chart _ _).symm.toEmbedding)

private theorem typedLocal_basis (src : Source) (x : Fin (quotientWidth src) → Bool) (out : ShorCRTCorrectionSelect.Answer src → Bool) :
    let t := ShorCRTCorrectionSelect.sourceTable src
    run (typedLocal src) (basis (ShorCRTTruthSelect.state x out (fun _ => false) (fun _ => false))) =
      basis (ShorCRTTruthSelect.state x (fun j => xor (out j) (t (ShorCRTTruthSelect.index x,j)))
        (fun _ => false) (fun _ => false)) := by
  dsimp only
  let e := ShorCRTTruthSiteEmit.chart (quotientWidth src) src.residueWidth
  have undo (φ : Ket (ShorCRTTruthSelect.Wires (quotientWidth src) src.residueWidth)) :
      relabel e.symm (relabel e φ) = φ := by
    funext y
    apply congrArg φ
    funext i
    exact congrArg y (e.symm_apply_apply i)
  have law := ShorCRTTruthSiteEmit.placedProgram_basis (ShorCRTCorrectionSelect.sourceTable src)
    (ShorCRTCorrectionReadoutEmit.native src) rfl x out
  have transported := congrArg (relabel e.symm) law
  rw [← rename_run e.symm,undo,undo] at transported
  exact transported

private def nativeSelect (src : Source) : Program (ShorCRTCorrectionSelect.Wires src) :=
  placeProg (ports src) (typedLocal src)

private theorem nativeSelect_basis (src : Source) (x : SumBits src → Bool) (z : ShorCRTCorrectionSelect.Answer src → Bool) :
    run (nativeSelect src) (basis (state src x z)) =
      basis (state src x (fun j => xor (z j) (sourceTable src (quotient src x,j)))) := by
  unfold nativeSelect
  apply residuePlaced_basis
  · have fit (y : ShorCRTCorrectionSelect.Answer src → Bool) : state src x y ∘ ports src =
        ShorCRTTruthSelect.state (maskCRTHighWord (quotientWidth src) (scaleWidth src) x)
          y (fun _ => false) (fun _ => false) := by
      funext w
      rcases w with (w|w)|((w|w)|(w|w)) <;> rfl
    rw [fit,fit]
    exact typedLocal_basis src _ z
  · rintro ((j|j)|w) outside
    · rfl
    · exact (outside ⟨.inl (.inr j),rfl⟩).elim
    · rfl

open ShorCRTReconstructionCircuit (correctionPorts tailWord_row roundedAnswer correctionColumn) in
private theorem recon_substitute (src : Source) (x : Fin src.exponentWidth → Bool)
    (a : ShorSubtotalRemainderBridge.ArmInput src → Bool) (out : ShorCRTCorrectionSelect.Answer src → Bool) :
    let f := ShorCRTReconstructionCircuit.frame src x (roundedAnswer src x) a out
    run (placeProg (correctionPorts src) (nativeSelect src)) (basis f) =
      run (ShorCRTReconstructionCircuit.correctionStage src) (basis f) := by
  dsimp only
  let e := correctionPorts src
  let f := ShorCRTReconstructionCircuit.frame src x (roundedAnswer src x) a out
  have restrict : f ∘ e = state src (roundedTotal src x) (fun j => a (0,correctionColumn src j)) := by
    funext j
    rcases j with (j|j)|j
    · rfl
    · exact tailWord_row src a out _
    · rfl
  have lift : relabel (placeEquiv e)
      (tensor (basis (f ∘ e)) (basis (fun b : Manuscript.Pair.PlaceOut e => f b.val))) = basis f := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨b,rfl⟩ := (placeEquiv e).surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases b with b|b <;> simp
  change run (placeProg e (nativeSelect src)) (basis f) =
    run (placeProg e (ShorCRTCorrectionSelect.program src)) (basis f)
  rw [← lift,placeProg_run,placeProg_run,restrict,nativeSelect_basis,ShorCRTCorrectionSelect.program_basis]

/-- The gate list placed by the serializer agrees with the already verified
correction update on the clean-work slice of the reconstruction stage. -/
theorem substitute_basis (src : Source) (x : Fin src.exponentWidth → Bool)
    (r : ResidueOutput src → Bool) (a : ShorSubtotalRemainderBridge.ArmInput src → Bool)
    (out : ShorCRTCorrectionSelect.Answer src → Bool) :
    let f : ShorCRTNativePipeline.Wires src → Bool :=
      Sum.elim (bankWord src x r (fun _ => false))
        (Sum.elim (ShorCRTReconstructionCircuit.frame src x (ShorCRTReconstructionCircuit.roundedAnswer src x) a out)
          (fun _ => false))
    run (program src) (relabel (numberedChart src) (basis f)) =
      run (numberedCorrection src) (relabel (numberedChart src) (basis f)) := by
  dsimp only
  let f : ShorCRTNativePipeline.Wires src → Bool :=
    Sum.elim (bankWord src x r (fun _ => false))
      (Sum.elim (ShorCRTReconstructionCircuit.frame src x (ShorCRTReconstructionCircuit.roundedAnswer src x) a out)
        (fun _ => false))
  have flatten : program src = (placeProg (reconPorts src)
      (placeProg (ShorCRTReconstructionCircuit.correctionPorts src) (nativeSelect src))).map
      (Layer.rename (numberedChart src).toEmbedding) := by
    unfold program embedding nativeSelect typedLocal
    simp only [placeProg_eq,map_rename_rename]
    apply Manuscript.Pair.rename_congr
    intro j
    simp only [Function.Embedding.trans_apply]
  rw [flatten,numberedCorrection,rename_run,rename_run]
  let e := reconPorts src
  have lift : relabel (placeEquiv e)
      (tensor (basis (f ∘ e)) (basis (fun b : Manuscript.Pair.PlaceOut e => f b.val))) = basis f := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨b,rfl⟩ := (placeEquiv e).surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases b with b|b <;> simp
  change relabel _ (run (placeProg e _) (basis f)) = relabel _ (run (placeProg e _) (basis f))
  rw [← lift,placeProg_run,placeProg_run]
  rw [show f ∘ e = ShorCRTReconstructionCircuit.frame src x
    (ShorCRTReconstructionCircuit.roundedAnswer src x) a out from rfl,recon_substitute]

end
end DepthReduction.Uniform.ShorCRTCorrectionPlacement
