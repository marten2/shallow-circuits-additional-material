module

public import DepthReduction.FrameBackend

/-! # Incidence from the terminal frame writes in each emitted bank -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler Junction

theorem marked_empty (w : Wire) (p : Poly Wire) (h : ∀ t ∈ p, w ∉ t) : marked w p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t ht hw
  exact h _ ht (by simpa using hw)

/-- Multiplication by a fresh terminal target preserves the number of marked terms. -/
theorem marked_write (p : Poly Wire) (w : Wire) (cut : ℕ) (hw : nextCut cut w)
    (s : SiteId) (i : ℕ) :
    (marked w (mul p (lit (.terminal s i)))).length = (marked w p).length := by
  have ne : w ≠ Wire.terminal s i := by rintro rfl; simp [nextCut] at hw
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change (marked w ((t ++ [.terminal s i]) :: mul ts (lit (.terminal s i)))).length =
      (marked w (t :: ts)).length
    by_cases h : w ∈ t <;> simpa [marked,h,ne] using ih

/-- Sum over a list of distinct site addresses. A mark that decodes to a
specified site contributes on at most one site, with at most d axes there. -/
theorem pinned_axes (ss : List (OldSite α)) (id : SiteId)
    (f : (s : OldSite α) → Fin s.axes.length → Poly Wire)
    (d k : ℕ) (nd : (ss.map OldSite.id).Nodup) (arity : ∀ s ∈ ss, s.axes.length ≤ d)
    (size : ∀ s ∈ ss, ∀ i, (f s i).length ≤ k)
    (off : ∀ s ∈ ss, s.id ≠ id → ∀ i, f s i = []) :
    (ss.flatMap fun s => (List.finRange s.axes.length).flatMap (f s)).length ≤ d*k := by
  apply (sparse_flatMap ss _ (fun s => s.id == id) (d*k) ?_ ?_).trans
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d*k) (unique_filter ss nd id)
  · intro s hs
    apply (flatten_bound _ _ k (fun i _ => size s hs i)).trans
    exact Nat.mul_le_mul_right _ (by simpa only [List.length_finRange] using arity s hs)
  · intro s hs none
    apply List.flatMap_eq_nil_iff.mpr
    exact fun i _ => off s hs (by simpa using none) i

variable [DecidableEq α] {outer cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

/-- The entire write contribution to the next bank, including the final
write-only bank, has linear multiplicity for every wire crossing its cut. -/
theorem FrameBackend.marked_writes (B : FrameBackend α) (I : Interface cut ls rs d a) (prev : Frames α)
    (w : Wire) (boundary : ℕ) (hw : nextCut boundary w) :
    (marked w (writes (B.block outer cut ls rs prev).outputs)).length ≤
      d*(leftBudget d + markedFrameConstant d*(a+1)) := by
  let L (s : OldSite α) (i : Fin s.axes.length) :=
    marked w (mul ((left s none).frame i).expand (lit (.terminal s.id i)))
  let R (s : OldSite α) (i : Fin s.axes.length) :=
    marked w (mul (B.read cut ls s i).expand (lit (.terminal s.id i)))
  have l := pinned_axes ls (owner w) L d (leftBudget d) I.leftUnique I.leftArity (by
    intro s hs i
    dsimp only [L]; rw [marked_write _ _ _ hw]
    apply (List.length_filter_le ..).trans ((left_frame_size (left s none) i).trans ?_)
    have := I.leftArity s hs
    unfold leftBudget; gcongr) (by
    intro s _ off i
    apply List.length_eq_zero_iff.mp
    rw [show (L s i).length = _ from marked_write _ _ _ hw _ _]
    change (marked w ((left s none).corrected i)).length = 0
    rw [marked_empty _ _ (fun t ht h => off ((left_local_origin s i t ht).2 w h).symm)]; rfl)
  let id := (frameReceiver w).getD (owner w)
  have r := pinned_axes rs id R d (markedFrameConstant d*(a+1)) I.rightUnique I.rightArity (by
    intro s hs i
    dsimp only [R]; rw [marked_write _ _ _ hw]; exact B.marked_read I s hs i w) (by
    intro s _ off i
    apply List.length_eq_zero_iff.mp
    rw [show (R s i).length = _ from marked_write _ _ _ hw _ _]
    rw [marked_empty _ _ (fun t ht h => off (by simp [id,B.receiver cut ls s i ht h boundary hw]))]; rfl)
  have split : marked w (writes (B.block outer cut ls rs prev).outputs) =
      (ls.flatMap fun s => (List.finRange s.axes.length).flatMap (L s)) ++
      (rs.flatMap fun s => (List.finRange s.axes.length).flatMap (R s)) := by
    simp [writes,FrameBackend.block,assembleBlock,L,R,marked,sum,List.flatMap_def,List.map_flatten,
      List.filter_flatten,List.map_map,List.flatten_flatten,Function.comp_def]
  rw [split,List.length_append,Nat.mul_add]
  exact Nat.add_le_add l r

theorem Interface.marked_writes (I : Interface cut ls rs d a) (prev : Frames α)
    (w : Wire) (boundary : ℕ) (hw : nextCut boundary w) :
    (marked w (writes (makeBlock outer cut ls rs prev).outputs)).length ≤
      d*(leftBudget d + markedFrameConstant d*(a+1)) :=
  paperFrames.marked_writes I prev w boundary hw

end DepthReduction.Pairing
