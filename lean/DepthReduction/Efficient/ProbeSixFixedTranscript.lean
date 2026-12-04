module

public import DepthReduction.Efficient.ProbeSixWriteKernel
public import DepthReduction.BlockExternal

/-! # Evaluate the optimized junctions against a fixed output record -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.WriteKernel

open Bank Junction Pairing RoundWriteKernel

variable {A : Type} [DecidableEq A]

/-- Unchanged, nonterminal wires retain their input value at every cut. -/
def Stationary (base out : Basis) : Prop :=
  ∀ w, TerminalWrites.nonterminal w → ¬ nextCut ((owner w).bank/2+1) w → base w = out w

theorem visible_read {base out : Basis} (same : Stationary base out) (k : ℕ) (w : Wire)
    (read : Visible k w) : mixed k base out w = out w := by
  by_cases cut : nextCut ((owner w).bank/2+1) w
  · have atCut := read.2 _ cut
    subst k
    simp [mixed, cut]
  · have off := Bool.eq_false_iff.mpr cut
    simpa [mixed, off] using same w read.1 cut

theorem label_record (cut : ℕ → A → Bool) (ps : List (Poly A)) {base out : Basis}
    (same : Stationary base out) (i : Clock (stages cut ps)) (r : Row Wire)
    (hr : r ∈ ((stages cut ps).get i).rows) :
    eval r.label (mixed i.val base out) = eval r.label out := by
  apply TerminalWrites.eval_eq
  intro t ht w hw
  exact visible_read same i.val w (((stage_certified cut ps i).reads.labels r hr t ht).2 w hw)

theorem terminal_record (cut : ℕ → A → Bool) (ps : List (Poly A)) {base out : Basis}
    (same : Stationary base out) (i : Clock (stages cut ps)) (z : FrameTerm Wire × Wire)
    (hz : z ∈ ((stages cut ps).get i).outputs) :
    eval z.1.expand (mixed i.val base out) = eval z.1.expand out := by
  apply TerminalWrites.eval_eq
  intro t ht w hw
  exact visible_read same i.val w (((stage_certified cut ps i).reads.frames z hz t ht).2 w hw)

theorem graph_record (cut : ℕ → A → Bool) (ps : List (Poly A)) {base out : Basis}
    (same : Stationary base out) (i : Clock (stages cut ps)) :
    Junction.Fourier.graph ((stages cut ps).get i).rows (mixed i.val base out) =
      Preparation.External.weightedGraph ((stages cut ps).get i).rows out base := by
  apply congrArg parity
  apply List.map_congr_left
  intro r hr
  rw [label_record cut ps same i r hr]
  apply congrArg (_ && ·)
  apply TerminalWrites.eval_eq
  intro m hm w hw
  have atBlock := (((stage_certified cut ps i).reads.graph r hr m hm).2 w hw).2
  simp [mixed, atBlock]

theorem record_support_iff (cut : ℕ → A → Bool) (ps : List (Poly A)) {base out : Basis}
    (same : Stationary base out) (i : Clock (stages cut ps)) :
    Supported ((stages cut ps).get i) (mixed i.val base out) out ↔
      Supported ((stages cut ps).get i) out out := by
  constructor
  · rintro ⟨rows,frames⟩
    exact ⟨fun r h w t => (rows r h w t).trans (label_record cut ps same i r h),
      fun z h => (frames z h).trans (terminal_record cut ps same i z h)⟩
  · rintro ⟨rows,frames⟩
    exact ⟨fun r h w t => (rows r h w t).trans (label_record cut ps same i r h).symm,
      fun z h => (frames z h).trans (terminal_record cut ps same i z h).symm⟩

open scoped Classical in
/-- After summing the write variables, the support uses only the final
transcript. The surviving phases use that transcript for the row labels
and the original computational word for the graph edges. -/
theorem fixed_transcript (cut : ℕ → A → Bool) (ps : List (Poly A)) {base out : Basis}
    (same : Stationary base out) :
    let bs := stages cut ps
    (∑ a : (i : Clock bs) → Choices (bs.get i),
      ∏ i : Clock bs, writeWeight (bs.get i) out (a i) *
        Slots.phase (eval (bs.get i).bank (mixed i.val (input bs a base) out))) =
    if ∀ i : Clock bs, Supported (bs.get i) out out then
      ∏ i : Clock bs, Slots.phase (Preparation.External.weightedGraph (bs.get i).rows out base)
    else 0 := by
  classical
  dsimp only
  rw [contracted cut ps base out]
  have support := forall_congr' (record_support_iff cut ps same)
  by_cases good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out
  · rw [ite_eq_left (support.mpr good), ite_eq_left good]
    exact Finset.prod_congr rfl fun i _ => congrArg Slots.phase (graph_record cut ps same i)
  · rw [ite_eq_right (mt support.mp good), ite_eq_right good]

end DepthReduction.Efficient.ProbeSix.WriteKernel
