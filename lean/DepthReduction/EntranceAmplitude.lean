module

public import DepthReduction.EntranceOrder
public import DepthReduction.PhysicalPairing

/-! # Coefficients of the native pairing entrance

The ordered Pauli word is the entire dependence of each summand on the old
data, including any retained spectator qubits. -/

@[expose] public section
namespace DepthReduction.Pairing.RoundEntrance.Placed
open Circuit Bank Circuit.ExtractionClifford NativeBank

noncomputable section
variable {A O : Type} [DecidableEq A] [DecidableEq O] (ps : List (Poly A)) (cut : ℕ → A → Bool)
variable (loc : RoundLayout.Axis ps → O)

private theorem interaction_sum {D R : Type} [DecidableEq D] [DecidableEq R] [Fintype R]
    (us : List (ExtractionClifford.Axis D R)) (ψ : Ket D) (η : Ket R) :
    run (interactions us) (tensor ψ η) =
      ∑ t : R → Bool, η t • tensor (word us t ψ) (basis t) := by
  classical
  funext z
  let t := z ∘ Sum.inr
  let y := z ∘ Sum.inl
  have recover : Sum.elim y t = z := by funext w; cases w <;> rfl
  have simple : slice (tensor ψ η) t = η t • ψ := by
    funext x; change ψ x * η t = η t * ψ x; ring
  have lhs := congrFun (forward us t (tensor ψ η)) y
  change run _ _ (Sum.elim y t) = _ at lhs
  rw [recover,simple,word_scale] at lhs
  rw [lhs]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,basis]
  rw [Finset.sum_eq_single t]
  · simp [y,t]
  · intro a _ ne
    simp [show z ∘ Sum.inr ≠ a from Ne.symm ne]
  · simp

/-- Each summand contains one coherently ordered data word. The other factor
is a native fresh-register column, independent of the input data. -/
theorem tensor_expansion (ψ : Ket O) (η : Ket (RoundLayout.Fresh ps cut)) :
    run (initial ps cut loc) (tensor ψ η) =
      ∑ t, run (frontProbe ps cut) η t •
        tensor (word (axes ps cut loc) t ψ) (run (backProbe ps cut) (basis t)) := by
  classical
  rw [order,parallel_run,run_nil,interaction_sum,← linearRun_apply,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul,linearRun_apply,parallel_run,run_nil]

end
end DepthReduction.Pairing.RoundEntrance.Placed

namespace DepthReduction.Paper.Composition.RoundState
open Circuit ExtractionClifford Pairing NativeBank
noncomputable section
variable (s : RoundState)

def inputAxes := RoundEntrance.Placed.axes s.chain.banks s.chain.cut s.entranceData

def initialWeight : Ket s.fresh.Wire :=
  run (RoundEntrance.Placed.frontProbe s.chain.banks s.chain.cut) (run s.prepareRound (basis fun _ => false))

def freshColumn (t : s.fresh.Wire → Bool) : Ket s.fresh.Wire :=
  run (RoundEntrance.Placed.backProbe s.chain.banks s.chain.cut) (basis t)

theorem preparedEntry_sum (x : s.old.Wire → Bool) :
    s.preparedEntry x = ∑ t, s.initialWeight t • tensor (word s.inputAxes t (basis x)) (s.freshColumn t) :=
  RoundEntrance.Placed.tensor_expansion _ _ _ _ _

theorem preparedEntry_amplitude (x y : s.old.Wire → Bool) (r : s.fresh.Wire → Bool) :
    s.preparedEntry x (Sum.elim y r) =
      ∑ t, (s.initialWeight t * s.freshColumn t r) * word s.inputAxes t (basis x) y := by
  rw [s.preparedEntry_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor]
  exact Finset.sum_congr rfl fun t _ => by change s.initialWeight t * (word s.inputAxes t (basis x) y * s.freshColumn t r) = _; ring

end
end DepthReduction.Paper.Composition.RoundState
