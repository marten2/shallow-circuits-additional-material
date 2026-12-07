module

public import DepthReduction.Uniform.ShorCRTNativeNumbering

/-! # The clean logical interface of the supplied-square native circuit -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit NativeBank ShorUniform
open Exact.ShorModExp Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (PlaceOut placeEquiv placeEquiv_inl placeEquiv_inr)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Auxiliary (src : Source) := PlaceOut (logicalPorts src)

noncomputable instance auxiliaryFintype (src : Source) : Fintype (Auxiliary src) :=
  Fintype.ofFinite _

/-- Keep the actual logical port assignment and all remaining physical
wires as an explicit complement. -/
def boundaryChart (src : Source) : Logical src ⊕ Auxiliary src ≃ Wires src :=
  placeEquiv (logicalPorts src)

def cleanProgram (src : Source) : Program (Logical src ⊕ Auxiliary src) :=
  (program src).map (Layer.rename (boundaryChart src).symm.toEmbedding)

private theorem boundary_basis (src : Source) (q : Logical src → Bool) :
    relabel (boundaryChart src) (cleanInput (A := Auxiliary src) (basis q)) =
      basis (inputFrame src (q ∘ Sum.inl) (q ∘ Sum.inr)) := by
  rw [clean_basis,relabel_basis]
  apply congrArg basis
  funext u
  obtain ⟨u,rfl⟩ := (boundaryChart src).surjective u
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  rcases u with u|u
  · have b := congrFun (inputFrame_logical src (q ∘ Sum.inl) (q ∘ Sum.inr)) u
    rw [boundaryChart,placeEquiv_inl]
    rcases u with j|j
    · exact b.symm
    · exact b.symm
  · rw [boundaryChart,placeEquiv_inr]
    exact (inputFrame_work src (q ∘ Sum.inl) (q ∘ Sum.inr) u.val u.property).symm

theorem cleanProgram_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (q : Logical src → Bool) :
    run (cleanProgram src) (cleanInput (basis q)) = cleanInput (basis (outputMove src a q)) := by
  let e := boundaryChart src
  have same : run (program src) (relabel e (cleanInput (basis q))) =
      relabel e (cleanInput (basis (outputMove src a q))) := by
    rw [boundary_basis,boundary_basis]
    exact program_basis src a valid (q ∘ Sum.inl) (q ∘ Sum.inr)
  have undo (ψ : Ket (Logical src ⊕ Auxiliary src)) : relabel e.symm (relabel e ψ) = ψ := by
    funext x
    change ψ ((x ∘ e.symm) ∘ e) = ψ x
    congr 1
    funext j
    simp [Function.comp_apply]
  have h := congrArg (relabel e.symm) same
  rw [← rename_run e.symm,undo,undo] at h
  exact h

theorem outputMove_involutive (src : Source) (a : ℕ) : Function.Involutive (outputMove src a) := by
  intro q
  funext j
  rcases j with i|i
  · rfl
  · change xor (xor (q (.inr i)) (modExpBits src.residueWidth src.modulus.toNat a (q ∘ Sum.inl) i))
      (modExpBits src.residueWidth src.modulus.toNat a (q ∘ Sum.inl) i) = q (.inr i)
    simp

theorem cleanProgram_exact (src : Source) (a : ℕ) (valid : src.ValidFor a) (ψ : Ket (Logical src)) :
    run (cleanProgram src) (cleanInput ψ) = cleanInput (ψ ∘ outputMove src a) := by
  exact of_basis (cleanProgram src) (outputMove_involutive src a).toPerm
    (cleanProgram_basis src a valid) ψ

theorem cleanProgram_clean (src : Source) (a : ℕ) (valid : src.ValidFor a) :
    Clean (cleanProgram src)
      (· ∘ Exact.ThresholdLayer.writeMove (modExpBits src.residueWidth src.modulus.toNat a)) := by
  refine ⟨1,norm_one,fun ψ => ?_⟩
  rw [one_smul]
  exact cleanProgram_exact src a valid ψ

theorem cleanProgram_depth (src : Source) : depth (cleanProgram src) = depth (program src) := by
  rw [cleanProgram,depth,List.length_map]
  rfl

end

end DepthReduction.Uniform.ShorCRTNativePipeline
