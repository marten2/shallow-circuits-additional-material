module

public import DepthReduction.Uniform.ShorCRTFullEmit
public import DepthReduction.Uniform.ShorCRTNativeClean

/-! # The standard clean-input interface of the emitted Shor program -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit NativeBank ShorUniform Exact.PlacedReversibleRows
open Manuscript.Pair (placeEquiv_inl placeEquiv_inr)
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

/-- Boundary isomorphism identifying exponent and output on the exact
physical chart emitted by the transducer. -/
def emittedBoundaryChart (src : Source) : Logical src ⊕ Auxiliary src ≃ Fin (numberedWidth src) :=
  (boundaryChart src).trans (numberedChart src)

private theorem emittedBoundary_basis (src : Source) (q : Logical src → Bool) :
    relabel (emittedBoundaryChart src) (cleanInput (A := Auxiliary src) (basis q)) =
      numberedBasis src (inputFrame src (q ∘ Sum.inl) (q ∘ Sum.inr)) := by
  have split : relabel (boundaryChart src) (cleanInput (A := Auxiliary src) (basis q)) =
      basis (inputFrame src (q ∘ Sum.inl) (q ∘ Sum.inr)) := by
    rw [clean_basis,relabel_basis]
    apply congrArg basis
    funext u
    obtain ⟨u,rfl⟩ := (boundaryChart src).surjective u
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rcases u with u|u
    · have b := congrFun (inputFrame_logical src (q ∘ Sum.inl) (q ∘ Sum.inr)) u
      rw [boundaryChart,placeEquiv_inl]
      rcases u with j|j <;> exact b.symm
    · rw [boundaryChart,placeEquiv_inr]
      exact (inputFrame_work src (q ∘ Sum.inl) (q ∘ Sum.inr) u.val u.property).symm
  exact congrArg (relabel (numberedChart src)) split

/-- The physical emitted circuit itself, with its logical wires and clean
workspace exposed through the exact numbered boundary chart. -/
def emittedCleanProgram (src : Source) : Program (Logical src ⊕ Auxiliary src) :=
  (emittedProgram src).map (Layer.rename (emittedBoundaryChart src).symm.toEmbedding)

theorem emittedCleanProgram_exact (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (ψ : Ket (Logical src)) :
    run (emittedCleanProgram src) (cleanInput ψ) = cleanInput (ψ ∘ outputMove src base) := by
  let e := emittedBoundaryChart src
  have undo (φ : Ket (Logical src ⊕ Auxiliary src)) : relabel e.symm (relabel e φ) = φ := by
    funext y
    apply congrArg φ
    funext i
    exact congrArg y (e.symm_apply_apply i)
  apply of_basis (emittedCleanProgram src) (outputMove_involutive src base).toPerm _ ψ
  intro q
  have exactPhysical : run (emittedProgram src) (relabel e (cleanInput (basis q))) =
      relabel e (cleanInput (basis (outputMove src base q))) := by
    rw [emittedBoundary_basis,emittedBoundary_basis]
    exact emittedProgram_basis src base valid (q ∘ Sum.inl) (q ∘ Sum.inr)
  have h := congrArg (relabel e.symm) exactPhysical
  rw [← rename_run e.symm,undo,undo] at h
  exact h

end
end DepthReduction.Uniform.ShorCRTNativePipeline
