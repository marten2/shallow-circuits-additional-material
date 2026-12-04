module

public import DepthReduction.Efficient.FastRowFactory

/-! # Depth of the coded row factory through arity twelve -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit CodeSeed

noncomputable section

local instance depthSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance depthSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

theorem coded_height_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) :
    ∀ ts ∈ codedPhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 7 := by
  intro ts hts
  rcases List.mem_append.mp hts with hp|hw
  · apply phasePolys_height _ _ _ _ hp
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact Bank.degree_mono (controlledPhaseRows_degree_twelve k lo hi i) (by decide)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply ofPoly_height
    exact Bank.degree_mono (controlledEncodeRows_degree k i) (max_le (hi.trans (by decide)) (by decide))

private theorem leading_seven {X : Type} [Fintype X] [DecidableEq X] (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 7) : depth (Rows.leading ps ws) ≤ 42 := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
  have hu := up_depth [] (ps ++ ws) (by simp) h
  have hm := Rows.center_depth ps ws
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
      depth (mergeHead l p cross) = max 1 (depth p) := by
    cases p <;> simp [mergeHead, depth]
  simp only [Rows.leading, show ∀ (p q : Program (X ⊕ Rows.Work ps ws)),
    depth (p ++ q) = depth p + depth q from fun _ _ => List.length_append]
  rw [merge, parallel_depth, parallel_depth]
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

private theorem finish_seven {X : Type} [Fintype X] [DecidableEq X] (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 7) : depth (finish ps ws) ≤ 12 := by
  have hd := down_depth [] (ps ++ ws) (by simp) h
  have hc := cleanup_depth ps ws
  have ht : depth (Rows.tail ps ws) ≤ 8 := by
    rw [Rows.tail, copiedTail, parallel_depth]
    apply max_le (Nat.zero_le _)
    simp only [Schedule.tail, depth, List.length_drop] at *
    omega
  simp only [finish, depth, List.length_append] at *
  omega

theorem prepare_depth_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) : depth (prepare k) ≤ 64 := by
  have hl := leading_seven _ _ (coded_height_twelve k lo hi)
  have hf := finish_seven _ _ (coded_height_twelve k lo hi)
  have hc := correct_depth k
  have he := erase_depth k
  have hu : depth (uniform k) = 1 := rfl
  simp only [prepare, depth, List.length_append] at ⊢
  change depth (placeRows k (rowProgram k)) + (depth (correct k) + depth (erase k)) ≤ _
  rw [place_depth]
  simp only [rowProgram, depth, List.length_append] at *
  omega

theorem unprepare_depth_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) : depth (unprepare k) ≤ 256 := by
  rw [unprepare, Inverse.depth_program]
  exact Nat.mul_le_mul_left 4 (prepare_depth_twelve k lo hi)

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
