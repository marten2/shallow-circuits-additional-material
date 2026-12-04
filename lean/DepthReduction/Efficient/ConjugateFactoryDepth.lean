module

public import DepthReduction.Efficient.ConjugateFactory
public import DepthReduction.Efficient.FastRowFactoryDepth

/-! # Same-depth conjugate preparation through arity twelve -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit CodeSeed
open Pairing.PreparationUndo

noncomputable section

local instance conjugateDepthSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance conjugateDepthSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

theorem subset_height (k d : ℕ)
    (h : ∀ ts ∈ codedPhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ d) :
    ∀ ts ∈ negativePhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ d := by
  intro ts ht
  rcases List.mem_append.mp ht with hp|hw
  · obtain ⟨rs,hrs,hr⟩ := List.mem_flatMap.mp hp
    have he := List.eq_of_mem_replicate hr
    rw [he]
    exact h rs (List.mem_append_left _ hrs)
  · exact h ts (List.mem_append_right _ hw)

theorem leading_bound {X : Type} [Fintype X] [DecidableEq X] (seed : Layer X) (ps ws : Polys X) :
    depth (SeedClock.leadingWith seed ps ws) ≤ 3 + depth (up [] (ps ++ ws)) + depth (Rows.center ps ws) +
      depth ((down [] (ps ++ ws)).take 13) := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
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
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append] at *
  omega

private theorem finish_bound {X : Type} [Fintype X] [DecidableEq X] (ps ws : Polys X) :
    depth (finish ps ws) ≤ depth ((down [] (ps ++ ws)).drop 13) + 4 := by
  have h := cleanup_depth ps ws
  simp only [finish, depth, List.length_append] at ⊢
  change depth (Rows.tail ps ws) + depth (cleanup ps ws) ≤ _
  rw [Rows.tail, copiedTail, parallel_depth]
  simp only [depth, List.length_nil, Nat.zero_max, Schedule.tail] at *
  omega

theorem prepare_depth_for (k d : ℕ) (ps : Polys (Seed k))
    (h : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ d) : depth (prepare k ps) ≤ 6*d+21 := by
  rw [prepare_split]
  have hu := up_depth [] (ps ++ codedWrites k) (by simp) h
  have hd := down_depth [] (ps ++ codedWrites k) (by simp) h
  have hc := Rows.center_depth ps (codedWrites k)
  have hpre := leading_bound (X := Seed k) SignedCube.uniformLayer ps (codedWrites k)
  have ho := finish_bound ps (codedWrites k)
  have hx := correct_depth k ps
  have he := erase_depth k ps
  have hs : depth ((down [] (ps ++ codedWrites k)).take 13) +
      depth ((down [] (ps ++ codedWrites k)).drop 13) = depth (down [] (ps ++ codedWrites k)) := by
    simpa only [depth, List.length_append] using
      congrArg List.length (List.take_append_drop 13 (down [] (ps ++ codedWrites k)))
  simp only [phasePrefix, exterior, depth, List.length_append] at ⊢
  change depth (placeRows k ps (SeedClock.leadingWith SignedCube.uniformLayer ps (codedWrites k))) +
      (depth (placeRows k ps (finish ps (codedWrites k))) + (depth (correct k ps) + depth (erase k ps))) ≤ _
  rw [place_depth, place_depth]
  omega

theorem reverse_negative_depth_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) :
    depth (reverse (negative k)) ≤ 63 := by
  rw [reverse_depth, negative]
  exact prepare_depth_for k 7 _ (subset_height k 7 (coded_height_twelve k lo hi))

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
