module

public import DepthReduction.Efficient.FiveLevelReflectedFactory
public import DepthReduction.Efficient.RelayRailTree

/-! # Aligning the cleanup clocks of the pairing resource sites -/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout

open Circuit NativeBank FamilyPreparation OccurrenceGraph Catalyst SignResource
open Efficient.Factory Schedule.TreeClock
open Schedule.Rows.CodedPlacement (Seed DecoderWork)
open Schedule.Rows (codedWrites)
open Schedule.Rows.CodedPlacement.WithPhases
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail (negativePrefix)
open PreparationUndo (reverse reverse_depth)

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance relaySeedEq (n : ℕ) : DecidableEq (Seed n) := FastDecoder.seedEq n
local instance relayChoiEq (k : ℕ) : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k

/-- Short sites start one clock later to leave the first cleanup clock
for the T pointers of the longest sites. -/
def delaySite : ℕ → Prop
  | 0 | 1 | 2 => True
  | k+3 => (Schedule.down [] (negativePhases (k+3) ++ codedWrites (k+3))).length < 13

def relaySiteEnding (n : ℕ) : Program (SitePart n ⊕ ConjugateExtra n) := by
  classical
  exact if delaySite n then idle :: siteEnding n else siteEnding n

theorem relay_site_ending_run (n : ℕ) (ψ : Ket (SitePart n ⊕ ConjugateExtra n)) :
    run (relaySiteEnding n) ψ = run (siteEnding n) ψ := by
  unfold relaySiteEnding
  split <;> simp [run_cons, idle]

private theorem small_site_depth (k : ℕ) (hk : k ≤ 1) : depth (smallEnding k) ≤ 24 := by
  unfold smallEnding smallPlace
  simpa only [depth, List.length_map] using SmallPaper.placed_inverse_suffix_depth (smallInto k) hk

private theorem short_negative_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (short : (Schedule.down [] (negativePhases k ++ codedWrites k)).length < 13) :
    depth (negativePrefix k) ≤ 34 := by
  rw [negativePrefix, place_depth]
  let ps := negativePhases k
  let ws := codedWrites k
  change (Schedule.down [] (ps ++ ws)).length < 13 at short
  have climb := Schedule.LeafFusion.complete_bank_depth (ps ++ ws) 5 (by decide)
    (negative_height k lo hi)
  have phase := Schedule.Rows.center_depth ps ws
  change depth (Schedule.LeafFusion.leadingWithCenter SignedCube.uniformLayer ps ws
    (Schedule.Rows.center ps ws)) ≤ 34
  unfold Schedule.LeafFusion.leadingWithCenter
  have app (p q : Program (Seed k ⊕ Schedule.Rows.Work ps ws)) :
      depth (p ++ q) = depth p + depth q := List.length_append
  rw [app, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

theorem relay_site_ending_depth (n : ℕ) (hn : n ≤ 10) : depth (relaySiteEnding n) ≤ 35 := by
  classical
  by_cases short : delaySite n
  · rw [relaySiteEnding, ite_eq_left short]
    change depth (siteEnding n) + 1 ≤ 35
    match n with
    | 0 => decide
    | 1 => exact (Nat.add_le_add_right (small_site_depth 0 (by decide)) 1).trans (by decide)
    | 2 => exact (Nat.add_le_add_right (small_site_depth 1 (by decide)) 1).trans (by decide)
    | k+3 =>
      rw [siteEnding, ite_eq_left hn, reverse_depth, five_level_place_depth]
      exact Nat.add_le_add_right (short_negative_depth _ (by omega) hn short) 1
  · rw [relaySiteEnding, ite_eq_right short]
    exact fiveLevelReflected.suffixDepth n hn

private theorem long_negative_exit (k : ℕ)
    (enough : 13 ≤ (Schedule.down [] (negativePhases k ++ codedWrites k)).length) :
    ExitClocks (reverse (negativePrefix k)) := by
  let ps := negativePhases k
  let ws := codedWrites k
  let initial := (Schedule.LeafFusion.initializeWith SignedCube.uniformLayer (ps ++ ws)).take 2
  let middle := Schedule.LeafFusion.completeBank (ps ++ ws) ++ Schedule.Rows.center ps ws
  have localClocks : ExitClocks (reverse (Schedule.LeafFusion.leadingWithCenter
      SignedCube.uniformLayer ps ws (Schedule.Rows.center ps ws))) := by
    simpa only [Schedule.LeafFusion.leadingWithCenter, initial, middle, List.append_assoc] using
      exit_clocks_reversed_prefix [] (ps ++ ws) initial middle enough
  exact (localClocks.reverseParallelLeft (B := DecoderWork k)).reverseRename (rowLayout k ps).toEmbedding

private theorem long_site_exit (k : ℕ)
    (enough : 13 ≤ (Schedule.down [] (negativePhases (k+3) ++ codedWrites (k+3))).length) :
    ExitClocks (reverse (fiveLevelPlace k (negativePrefix (k+3)))) := by
  unfold fiveLevelPlace Placement.program
  exact ((long_negative_exit (k+3) enough).reverseParallelLeft.reverseRename
    (Placement.layout (negativeInto k)).toEmbedding).reverseRename (moveConjugate k).toEmbedding

theorem relay_site_ending_exit (n : ℕ) (hn : n ≤ 10) : ExitClocks (relaySiteEnding n) := by
  classical
  by_cases short : delaySite n
  · rw [relaySiteEnding, ite_eq_left short]
    exact ExitClocks.frontIdle _
  · rw [relaySiteEnding, ite_eq_right short]
    match n with
    | 0 | 1 | 2 => exact (short trivial).elim
    | k+3 =>
      rw [siteEnding, ite_eq_left hn]
      exact long_site_exit k (Nat.le_of_not_gt short)

/-- Bring short cleanup components into the common output relay window. -/
def fiveLevelRelay : FactorySplit ConjugateExtra codedFactoryAmplitude 35 where
  __ := fiveLevelReflected
  inverseSuffix := relaySiteEnding
  clears n := by
    rw [run_append, relay_site_ending_run, ← run_append]
    exact fiveLevelReflected.clears n
  suffixDepth := relay_site_ending_depth

theorem five_level_placed_exit_clocks {A : Type} [DecidableEq A] (ps : List (Bank.Poly A))
    (cut : ℕ → A → Bool) (arity : ∀ v : Site ps, (term ps v).length ≤ 10) :
    ExitClocks (fiveLevelRelay.placedInverseSuffix ps cut) := by
  classical
  unfold FactorySplit.placedInverseSuffix factoryStage FamilyPreparation.program
  exact ((ExitClocks.together (FactorySite ps ConjugateExtra) (fun v => relaySiteEnding (term ps v).length)
    (siteIndices ps) (fun v _ => relay_site_ending_exit _ (arity v))).parallel ExitClocks.nil).rename _

end
end DepthReduction.Pairing.RoundLayout
