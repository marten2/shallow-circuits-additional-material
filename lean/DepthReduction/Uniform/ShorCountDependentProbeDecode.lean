module

public import DepthReduction.Uniform.ShorCountDecodeSource
public import DepthReduction.CircuitInverseCompact

/-! # Decode correlated signed probes and erase their physical preparation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountDependentProbeDecode

open Circuit ShorCountDecode

noncomputable section

variable {I P : Type} [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P]
variable {u c : ℕ}

abbrev Frame (P : Type) (u c : ℕ) := P ⊕ Fin ((u+1)+(u+1)*c+c)

/-- The non-flag probe state can depend on all preserved data wires.
The amplitude is independent of the dirty result register. -/
def withProbes (data : I ↪ P) (amp : Ket P) (ψ : Ket (I ⊕ Fin c)) : Ket (P ⊕ Fin c) :=
  fun v => amp (v ∘ Sum.inl) * ψ (Sum.elim (v ∘ Sum.inl ∘ data) (v ∘ Sum.inr))

def liftedCount (data : I ↪ P) (count : (I → Bool) → Fin (u+1)) (v : P → Bool) : Fin (u+1) :=
  count (v ∘ data)

def sector (data : I ↪ P) (count : (I → Bool) → Fin (u+1)) (amp : Ket P)
    (ψ : Ket (I ⊕ Fin c)) : Ket (Frame P u c) :=
  encoded (liftedCount data count) (withProbes data amp ψ)

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] in
theorem withProbes_move (data : I ↪ P) (count : (I → Bool) → Fin (u+1)) (amp : Ket P)
    (ψ : Ket (I ⊕ Fin c)) :
    withProbes data amp ψ ∘ countMove (liftedCount data count) =
      withProbes data amp (ψ ∘ countMove count) := rfl

omit [DecidableEq I] [Fintype I] in
/-- The actual native decoder sees the entire retained probe frame as a
spectator. The input and result can already be entangled. -/
theorem decode_sector (data : I ↪ P) (count : (I → Bool) → Fin (u+1)) (amp : Ket P)
    (ψ : Ket (I ⊕ Fin c)) :
    run (parallel ([] : Program P) (ShorCountDecode.program (u+1) c))
      (sector data count amp ψ) = sector data count amp (ψ ∘ countMove count) := by
  unfold sector
  rw [decode_batched,withProbes_move]

omit [DecidableEq I] [Fintype I] in
/-- A producer that realizes the actual probe sector can be erased
using its compact physical inverse. Its data-dependent amplitudes and
common phase need not be recovered separately. -/
theorem prepare_decode_erase (p : Program (Frame P u c)) (init : Ket (I ⊕ Fin c) → Ket (Frame P u c))
    (data : I ↪ P) (count : (I → Bool) → Fin (u+1)) (amp : Ket P)
    (phase : ℂ) (prepare : ∀ ψ, run p (init ψ) = phase • sector data count amp ψ)
    (ψ : Ket (I ⊕ Fin c)) :
    run (p ++ parallel ([] : Program P) (ShorCountDecode.program (u+1) c) ++ Inverse.compact p)
      (init ψ) = init (ψ ∘ countMove count) := by
  rw [run_append,run_append,prepare,Manuscript.run_smul,decode_sector,← prepare,Inverse.compact_cancel]

omit [Fintype P] in
/-- The join adds five native clocks between preparation and erasure. -/
theorem prepare_decode_erase_depth (p : Program (Frame P u c)) :
    depth (p ++ parallel ([] : Program P) (ShorCountDecode.program (u+1) c) ++ Inverse.compact p) ≤
      5*depth p+5 := by
  have t := Inverse.compact_depth_le p
  have decode : depth (parallel ([] : Program P) (ShorCountDecode.program (u+1) c)) = 5 := by
    rw [parallel_depth,ShorCountDecode.program_depth]
    rfl
  simp only [depth,List.length_append] at decode t ⊢
  omega

end
end DepthReduction.Uniform.ShorCountDependentProbeDecode
