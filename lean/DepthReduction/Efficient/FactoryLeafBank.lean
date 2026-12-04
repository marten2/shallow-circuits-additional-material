module

public import DepthReduction.Efficient.FactoryLeafFusion
public import DepthReduction.Efficient.FactoryRows

/-! # Complete the parallel row bank after two setup clocks -/

@[expose] public section
namespace DepthReduction.Efficient.Factory.Schedule.LeafFusion

open Circuit TemporaryAnd FamilyPreparation

noncomputable section

variable {A : Type}

def completeForest (ts : Trees A) : Program (Forest ts) :=
  runTogether Tree.Wires complete ts

def completeBank (ws : List (Trees A)) : Program (Work [] ws) :=
  parallel ([] : Program (PhaseBank ([] : Trees A)))
    (runTogether WriteWire (fun ts => withData (completeForest ts)) ws)

private theorem row_take_two (x : A → Bool) (ts : Trees A) :
    run ((setupWithPointer (forestSetup ts)).take 2)
      (barePort (forestRaw x ts) emptyKet false) =
      localLoaded (product Tree.Wires
        (fun t => run ((TreeSetup.setup t).take 2) (TreeSetup.raw x t)) ts) emptyKet false := by
  unfold setupWithPointer
  rw [take_parallel, take_parallel]
  change run (setupWithPointer ((forestSetup ts).take 2))
    (barePort (forestRaw x ts) emptyKet false) = _
  rw [setup_with_pointer_exact, forestSetup, take_together, forestRaw, runTogether_exact]

private theorem complete_row_exact (x : A → Bool) (ts : Trees A) :
    run (withData (completeForest ts))
      (run ((setupWithPointer (forestSetup ts)).take 2)
        (barePort (forestRaw x ts) emptyKet false)) =
      localLoaded (forestOutput x ts) emptyKet false := by
  rw [row_take_two, withData_loaded, completeForest, runTogether_exact]
  simp only [complete_exact, forestOutput]

theorem complete_bank_exact (x : A → Bool) (ws : List (Trees A)) :
    run (completeBank ws) (run ((setup [] ws).take 2) (rawState x [] ws)) =
      middleInput x [] ws := by
  rw [completeBank, setup, take_parallel, take_together, take_together, rawState,
    parallel_run, parallel_run, run_nil]
  simp only [runTogether_exact, complete_row_exact, middleInput]
  rfl

theorem complete_bank_run (x : A → Bool) (ws : List (Trees A)) :
    run ((setup [] ws).take 2 ++ completeBank ws) (rawState x [] ws) =
      run (setup [] ws ++ up [] ws) (rawState x [] ws) := by
  rw [run_append, run_append, complete_bank_exact, initialize_exact, up_exact]

theorem complete_bank_depth (ws : List (Trees A)) (levels : ℕ) (positive : 1 ≤ levels)
    (height : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ levels) :
    depth (completeBank ws) ≤ 3*levels := by
  rw [completeBank, parallel_depth, show depth ([] : Program (PhaseBank ([] : Trees A))) = 0 from rfl,
    Nat.zero_max]
  apply runTogether_depth
  intro ts hts
  rw [withData_depth, completeForest]
  apply runTogether_depth
  intro t ht
  exact (complete_depth t).trans (max_le (by omega) (Nat.mul_le_mul_left 3 (height ts hts t ht)))

end
end DepthReduction.Efficient.Factory.Schedule.LeafFusion
