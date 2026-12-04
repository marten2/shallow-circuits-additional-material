module

public import DepthReduction.Efficient.FiveLevelProbePlacement
public import DepthReduction.Efficient.FiveLevelRelayCleanup

/-! # Place the relay-ready cleanup at the numbered detector addresses -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank Pairing RoundLayout
open OccurrenceGraph (Site term)
open Efficient.Factory.Schedule.TreeClock

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

theorem reflected_relay_factory_exit_clocks (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    ExitClocks (reflectedBody ps cut (fiveLevelRelay.placedInverseSuffix ps cut)) := by
  unfold reflectedBody
  exact ((five_level_placed_exit_clocks ps cut h).parallel ExitClocks.nil).rename _

theorem reflected_relay_factory_depth (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    depth (reflectedBody ps cut (fiveLevelRelay.placedInverseSuffix ps cut)) ≤ 35 := by
  rw [reflected_body_depth]
  exact fiveLevelRelay.placed_suffix_depth ps cut h

theorem reflected_relay_factory_clear :
    run (reflectedBody ps cut (fiveLevelReflected.placedInverseExterior ps cut) ++
      reflectedBody ps cut (fiveLevelRelay.placedInverseSuffix ps cut))
      (reflectedState ps cut (tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false))) =
      basis fun _ => false := by
  have vacuum := reflected_factory_clear ps cut
  rw [run_append, reflected_body_run, reflected_body_run, ← run_append, fiveLevelReflected.placed_clear]
    at vacuum
  rw [run_append, reflected_body_run, reflected_body_run, ← run_append,
    show fiveLevelReflected.placedInverseExterior ps cut = fiveLevelRelay.placedInverseExterior ps cut from rfl,
    fiveLevelRelay.placed_clear]
  exact vacuum

end
end DepthReduction.Efficient.ProbeSix.Placement
