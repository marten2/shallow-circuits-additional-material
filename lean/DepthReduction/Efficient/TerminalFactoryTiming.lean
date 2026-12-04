module

public import DepthReduction.Efficient.NamedFactoryStages

/-! # Short endpoint schedules for terminal catalyst banks of arity eight -/

@[expose] public section
namespace DepthReduction.Efficient

open Circuit Factory Factory.Schedule Factory.Schedule.Rows Factory.Schedule.Rows.CodedPlacement
open Pairing.PreparationUndo (reverse_depth)

noncomputable section
set_option synthInstance.maxSize 4096

private theorem lookup_order_eight (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) : lookupOrder k ≤ 4 := by
  let j : Fin 6 := ⟨k-3, by omega⟩
  have eq : j.val+3 = k := by dsimp [j]; omega
  rw [← eq]
  exact (show ∀ j : Fin 6, lookupOrder (j.val+3) ≤ 4 by decide) j

private theorem controlled_phase_degree_eight (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8)
    (i : ControlledPhaseIndex k) : Bank.degreeLE (controlledPhaseRows k i) 16 := by
  rcases i with i | i
  · apply phaseRows_degree _ _ _ (codeLiteralRows_linear k)
    intro t ht
    have h := phaseTerms_degree_bound (codeWeights k) (lookupOrder k)
      (codeWeights_bound k lo (hi.trans (by decide))) t ht
    exact h.trans (by have := lookup_order_eight k lo hi; omega)
  · exact Bank.degree_mono (bellOrRows_degree k) (hi.trans (by decide))

private theorem coded_height_eight (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    ∀ ts ∈ codedPhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 4 := by
  intro ts hts
  rcases List.mem_append.mp hts with hp|hw
  · apply phasePolys_height _ _ _ _ hp
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact Bank.degree_mono (controlled_phase_degree_eight k lo hi i) (by decide)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply ofPoly_height
    exact Bank.degree_mono (CodeSeed.controlledEncodeRows_degree k i) (max_le (hi.trans (by decide)) (by decide))

private theorem negative_height_eight (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    ∀ ts ∈ WithPhases.negativePhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 4 := by
  intro ts ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨rs,hrs,ht⟩ := List.mem_flatMap.mp h
    obtain rfl := List.eq_of_mem_replicate ht
    exact coded_height_eight k lo hi ts (List.mem_append_left _ hrs)
  · exact coded_height_eight k lo hi ts (List.mem_append_right _ h)

/-- The published split reserves thirteen reverse layers. With height-four
forests the entire reverse forest is at most twelve layers. -/
private theorem leading_height_four {X : Type} [DecidableEq X] [Fintype X]
    (seed : Layer X) (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 4) :
    depth (SeedClock.leadingWith seed ps ws) ≤ 32 := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
  have hu := up_depth [] (ps ++ ws) (by simp) h
  have hm := Rows.center_depth ps ws
  have hd := down_depth [] (ps ++ ws) (by simp) h
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
      depth (mergeHead l p cross) = max 1 (depth p) := by
    cases p <;> simp [mergeHead, depth]
  unfold SeedClock.leadingWith
  simp only [show ∀ (l : Layer (X ⊕ Rows.Work ps ws)) p q, depth ((l :: p) ++ q) =
    depth p + 1 + depth q from fun l p q => by simp [depth, Nat.add_assoc, Nat.add_comm]]
  rw [merge, parallel_depth]
  have hdrop : depth ((parallel ([] : Program X) (setup [] (ps ++ ws))).drop 1) ≤ 2 := by
    have h := parallel_depth ([] : Program X) (setup [] (ps ++ ws))
    simp only [depth, List.length_drop, List.length_nil, Nat.zero_max] at *
    omega
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

namespace TerminalBellBank

open Factory.Schedule.Rows.CodedPlacement.Terminal

private theorem hot_prefix_depth_eight (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 8) :
    depth (hotPrefix k) ≤ 32 := by
  simp only [hotPrefix, terminalPrefix, depth, List.length_map]
  change depth (placeRows _ _) ≤ 32
  rw [place_depth]
  exact leading_height_four _ _ _ (coded_height_eight _ lo hi)

private theorem hot_suffix_depth_eight (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 8) :
    depth (reverseHotSuffix k) ≤ 32 := by
  rw [reverseHotSuffix, reverse_depth]
  simp only [negativeHotPrefix, prefixWith, depth, List.length_map]
  change depth (WithPhases.placeRows _ _ _) ≤ 32
  rw [WithPhases.place_depth]
  exact leading_height_four _ _ _ (negative_height_eight _ lo hi)

private theorem local_placed_depth (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra k)) :
    depth (localFactoryPlace k p) = depth p := by
  simp only [localFactoryPlace, depth, List.length_map]
  change depth (parallel p ([] : Program (Catalyst.SignResource.Rows k ⊕ Scratch k))) = depth p
  rw [parallel_depth, show depth ([] : Program (Catalyst.SignResource.Rows k ⊕ Scratch k)) = 0 from rfl, Nat.max_zero]

private theorem local_prefix_depth_eight {A : Type} (t : Monomial A) (lo : 3 ≤ t.2.length+1)
    (hi : t.2.length+1 ≤ 8) : depth (localPrefix t) ≤ 32 := by
  rw [localPrefix, local_placed_depth, placedHotPrefix, place_hot_depth]
  exact hot_prefix_depth_eight _ lo hi

private theorem local_suffix_depth_eight {A : Type} (t : Monomial A) (lo : 3 ≤ t.2.length+1)
    (hi : t.2.length+1 ≤ 8) : depth (localInverseSuffix t) ≤ 32 := by
  rw [localInverseSuffix, local_placed_depth, placedHotInverseSuffix, place_hot_depth]
  exact hot_suffix_depth_eight _ lo hi

variable {A : Type} [DecidableEq A] [Fintype A]

omit [DecidableEq A] [Fintype A] in
/-- This is the same terminal factory with a sharper length bound. -/
theorem stage_prefix_depth_eight (p : Bank.Poly A) (h : Bank.degreeLE p 8) : depth (stagePrefix p) ≤ 32 := by
  rw [stagePrefix, parallel_depth, show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl, Nat.max_zero]
  exact batch_factory_depth p localPrefix _ (fun t ht =>
    local_prefix_depth_eight t (split_high_arity p t ht) (split_high_degree p h t ht))

omit [DecidableEq A] [Fintype A] in
theorem stage_suffix_depth_eight (p : Bank.Poly A) (h : Bank.degreeLE p 8) : depth (stageInverseSuffix p) ≤ 32 := by
  rw [stageInverseSuffix, parallel_depth, show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl,
    Nat.max_zero]
  exact batch_factory_depth p localInverseSuffix _ (fun t ht =>
    local_suffix_depth_eight t (split_high_arity p t ht) (split_high_degree p h t ht))

end TerminalBellBank

namespace Pivots

variable {A : Type} [DecidableEq A] [Fintype A]

theorem terminal_bank_timing_eight (p : Bank.Poly A) (arity : Bank.degreeLE p 10)
    (h : Bank.degreeLE p 8) :
    depth (terminalBankStage p arity).prep ≤ 32 ∧ depth (terminalBankStage p arity).suffix ≤ 32 :=
  ⟨TerminalBellBank.stage_prefix_depth_eight p h, TerminalBellBank.stage_suffix_depth_eight p h⟩

end Pivots
end
end DepthReduction.Efficient
