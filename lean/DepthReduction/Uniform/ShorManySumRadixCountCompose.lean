module

public import DepthReduction.Uniform.ShorManySumRadixCountDecode
public import DepthReduction.CircuitInverseCompact

/-! # Compute and erase the physical count flags around the emitted decoder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixCountCompose

open Circuit ShorManySumRadixCountDecode
open ShorManySumRadixPrepare (LocalInput)
open ShorCountDecode (encoded countMove decode_batched program_depth)

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Data (r : ℕ) := LocalInput r ⊕ Fin (resultWidth r)
abbrev Mark (r : ℕ) := Fin (flags r) ⊕ Fin (flags r*resultWidth r)
abbrev Core (r : ℕ) := LocalInput r ⊕ Fin (width r)

/-- Put the zero marker bank and private incidence wires on either side
of the live decoder targets in the checked physical chart. -/
def chart (r : ℕ) : Data r ⊕ Mark r ≃ Core r :=
  let shift : Fin (resultWidth r) ⊕ Mark r ≃ ShorParityEmit.SourceWires (flags r) (flags r) (resultWidth r) :=
    (Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (shift.trans (ShorParityEmit.layout (flags r) (flags r) (resultWidth r))))

def initialized (r : ℕ) (ψ : Ket (Data r)) : Ket (Core r) :=
  relabel (chart r) (cleanInput (A := Mark r) ψ)

/-- The concrete emitted decoder leaves flag-construction work idle. -/
def decoder (r w : ℕ) : Program (Core r ⊕ Fin w) :=
  parallel (parallel ([] : Program (LocalInput r)) (ShorCountDecode.program (flags r) (resultWidth r))) []

theorem decoder_depth (r w : ℕ) : depth (decoder r w) = 5 := by
  have d := ShorCountDecode.program_depth (flags r) (resultWidth r)
  unfold decoder
  rw [parallel_depth,parallel_depth,d]
  rfl

/-- The remaining flag producer creates the coherent one-hot count on the
actual marker bank from zero work. Its other wires hold a fixed ket
independent of the logical input, and are erased by the inverse. -/
structure FlagProducer (r w D : ℕ) where
  program : Program (Core r ⊕ Fin w)
  depth_le : depth program ≤ D
  phase : ℂ
  resource : Ket (Fin w)
  prepare (ψ : Ket (Data r)) :
    run program (cleanInput (initialized r ψ)) = phase • tensor (encoded (count r) ψ) resource

/-- Run the checked five-clock decoder between flag preparation and its
actual inverse. The common preparation phase cancels exactly. -/
def program {r w D : ℕ} (p : FlagProducer r w D) : Program (Core r ⊕ Fin w) :=
  p.program ++ decoder r w ++ Inverse.compact p.program

theorem program_exact {r w D : ℕ} (p : FlagProducer r w D) (ψ : Ket (Data r)) :
    run (program p) (cleanInput (initialized r ψ)) =
      cleanInput (initialized r (ψ ∘ countMove (count r))) := by
  have decode (v : Ket (Data r)) : run (decoder r w) (tensor (encoded (count r) v) p.resource) =
      tensor (encoded (count r) (v ∘ countMove (count r))) p.resource := by
    rw [decoder,parallel_run,run_nil,decode_batched]
  simp only [program,run_append]
  rw [p.prepare,Manuscript.run_smul,decode,← p.prepare (ψ ∘ countMove (count r)),Inverse.compact_cancel]

theorem program_depth {r w D : ℕ} (p : FlagProducer r w D) : depth (program p) ≤ 5*D+5 := by
  have h := Inverse.compact_depth_le p.program
  have b := p.depth_le
  have d := decoder_depth r w
  simp only [program,depth,List.length_append] at h b d ⊢
  omega

end
end DepthReduction.Uniform.ShorManySumRadixCountCompose
