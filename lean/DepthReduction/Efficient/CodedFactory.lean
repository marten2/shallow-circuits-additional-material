module

public import DepthReduction.Efficient.EncodedFactory
public import DepthReduction.Efficient.FactoryCodePhase

/-! # The coded residue factory

The phase compiler emits the reflected residue phase on the same linear
coefficient seed that encodes the one-hot rows. The inverse restores that
seed and uncomputes the phase on the original scratch.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Coded
open Circuit Bank NativeBank
open Encoded (Seed Site normalization)
open Catalyst.SignResource

abbrev Work (k : ℕ) := Encoded.Work k (controlledPhaseRows (k+1))

noncomputable def prepare (k : ℕ) : Program ((Seed k ⊕ Site k) ⊕ Work k) :=
  Encoded.prepare k (controlledPhaseRows (k+1))

noncomputable def unprepare (k : ℕ) : Program ((Seed k ⊕ Site k) ⊕ Work k) :=
  Encoded.unprepare k (controlledPhaseRows (k+1))

theorem depth_small (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) :
    depth (prepare k) ≤ 264 ∧ depth (unprepare k) ≤ 270 :=
  Encoded.depth_small k hi (controlledPhaseRows (k+1))
    (controlledPhaseRows_degree (k+1) lo hi)

theorem depth_twelve (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 12) :
    depth (prepare k) ≤ 344 ∧ depth (unprepare k) ≤ 350 :=
  Encoded.depth_twelve k hi (controlledPhaseRows (k+1))
    (controlledPhaseRows_degree_twelve (k+1) lo hi)

theorem prepare_exact_all (k : ℕ) (lo : 3 ≤ k+1) :
    run (prepare k)
      (cleanInput (cleanInput (A := Site k) (basis (fun _ : Seed k => false)))) =
    cleanInput (tensor (basis (fun _ : Seed k => false))
      (siteState (codedAmplitude k (normalization k)))) := by
  apply Encoded.prepare_site_exact
  intro x
  exact controlledPhaseRows_exact (k+1) lo x

theorem prepare_exact (k : ℕ) (lo : 3 ≤ k+1) (_hi : k+1 ≤ 10) :
    run (prepare k)
      (cleanInput (cleanInput (A := Site k) (basis (fun _ : Seed k => false)))) =
    cleanInput (tensor (basis (fun _ : Seed k => false))
      (siteState (codedAmplitude k (normalization k)))) :=
  prepare_exact_all k lo

theorem unprepare_exact (k : ℕ) (ψ : Ket (Seed k ⊕ Site k)) :
    run (unprepare k) (run (prepare k) (cleanInput ψ)) = cleanInput ψ :=
  Encoded.unprepare_exact k (controlledPhaseRows (k+1)) ψ

theorem amplitude_shift_all (k : ℕ) (lo : 3 ≤ k+1) :
    ShiftEigen (codedAmplitude k (normalization k)) :=
  codedAmplitude_shift k (normalization k) lo

theorem amplitude_shift (k : ℕ) (lo : 3 ≤ k+1) (_hi : k+1 ≤ 10) :
    ShiftEigen (codedAmplitude k (normalization k)) :=
  amplitude_shift_all k lo

end DepthReduction.Efficient.Factory.Coded
