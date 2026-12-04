module

public import DepthReduction.PhaseIncidence

/-! # Charging marked phase terms to the owner of a slot or station selector -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank Junction SiteCompiler

private theorem two_pins (ss : List (OldSite α)) (p q : SiteId) (nd : (ss.map OldSite.id).Nodup)
    (f : (s : OldSite α) → Fin s.axes.length → Poly Wire) (d B : ℕ)
    (arity : ∀ s ∈ ss, s.axes.length ≤ d)
    (bound : ∀ s ∈ ss, ∀ i, (f s i).length ≤ if s.id = p ∨ s.id = q then B else 0) :
    (ss.flatMap fun s => (List.finRange s.axes.length).flatMap (f s)).length ≤ 2*(d*B) := by
  let test (s : OldSite α) := s.id == p || s.id == q
  have either : (ss.filter test).length ≤ (ss.filter (fun s => s.id == p)).length +
      (ss.filter (fun s => s.id == q)).length := filter_union ss _ _
  apply (sparse_flatMap ss _ test (d*B) ?_ ?_).trans
  · exact Nat.mul_le_mul_right _ (either.trans (Nat.add_le_add (unique_filter ss nd p) (unique_filter ss nd q)))
  · intro s hs
    apply (flatten_bound _ _ B ?_).trans
    · apply Nat.mul_le_mul_right; simpa using arity s hs
    · intro i _
      apply (bound s hs i).trans
      split <;> omega
  · intro s hs off
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    apply List.length_eq_zero_iff.mp
    have h := bound s hs i
    have no : ¬ (s.id = p ∨ s.id = q) := by simpa [test] using off
    simpa [no] using h

def labelConstant (d : ℕ) := 1+d*frameConstant d
def beforeConstant (d : ℕ) := 6*d*(labelConstant d*(phaseMarkConstant d+stationConstant d+1))

variable [DecidableEq α] {outer inner : α → Bool} {ls rs : List (OldSite α)} {prev : Frames α} {d a : ℕ}

theorem SwitchBackend.phased_bound (B : SwitchBackend α) (P : Interface outer (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a)
    (I : Interface inner ls rs d a) (w : Wire) :
    (sum ((B.block outer inner ls rs prev).rows.map (phased w))).length ≤ beforeConstant d*(a+1)^4 := by
  let all := B.switches inner ls rs
  obtain ⟨id,pin⟩ := B.pin I w
  let L (s : OldSite α) (i : Fin s.axes.length) :=
    leftRow s (destinations inner s rs) all i (incoming outer prev s.axes[i])
  let R (s : OldSite α) (i : Fin s.axes.length) := rightRow s all i
  let N (s : OldSite α) (i : Fin s.axes.length) := nativeRow s all i
  let X := labelConstant d*(a+1)^3
  let Y := (phaseMarkConstant d+stationConstant d+1)*(a+1)
  have xl (s : OldSite α) (hs : s ∈ ls) i : (L s i).label.length ≤ X := by
    change (lit _ ++ sum ((incoming outer prev s.axes[i]).map FrameTerm.expand)).length ≤ _
    rw [List.length_append]
    apply (Nat.add_le_add_left (P.incoming_size fit s hs i) 1).trans
    dsimp only [X,labelConstant]; ring_nf; omega
  have x1 : 1 ≤ X := Nat.mul_pos (by dsimp [labelConstant]; omega) (by positivity)
  have scaled (s : OldSite α) (r : Row Wire) (labelSize : r.label.length ≤ X) {y : ℕ}
      (h : (marked w (rowBody r)).length ≤ if s.id = owner w ∨ s.id = id then y else 0) (hy : y ≤ Y) :
      (phased w r).length ≤ if s.id = owner w ∨ s.id = id then X*Y else 0 := by
    rw [phased,length_mul]
    by_cases e : s.id = owner w ∨ s.id = id
    · simp only [e,ite_true] at h ⊢
      exact Nat.mul_le_mul labelSize (h.trans hy)
    · simp [e] at h ⊢; simp [h]
  let total (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → Row Wire) :=
    ss.flatMap fun s => (List.finRange s.axes.length).flatMap fun i => phased w (f s i)
  have short : stationConstant d+1 ≤ Y := by dsimp only [Y]; ring_nf; omega
  have left : (total ls L).length ≤ 2*(d*(X*Y)) := by
    apply two_pins ls (owner w) id I.leftUnique _ _ _ I.leftArity
    intro s hs i
    exact scaled s _ (xl s hs i) (B.marked_left_body I s hs i _ w id pin) (by dsimp only [Y]; gcongr; omega)
  have right : (total rs R).length ≤ 2*(d*(X*Y)) := by
    apply two_pins rs (owner w) id I.rightUnique _ _ _ I.rightArity
    intro s _ i; exact scaled s _ x1 (B.marked_right_body I s i w id pin) short
  have native : (total ls N).length ≤ 2*(d*(X*Y)) := by
    apply two_pins ls (owner w) id I.leftUnique _ _ _ I.leftArity
    intro s _ i; exact scaled s _ x1 (B.marked_native_body I s i w id pin) short
  have eq : sum ((B.block outer inner ls rs prev).rows.map (phased w)) =
      total ls L ++ total rs R ++ total ls N := by
    simp [FrameBackend.block,assembleBlock,total,L,R,N,sum,all,List.flatMap_def,
      List.map_flatten,List.map_map,Function.comp_def,List.flatten_flatten]
  rw [eq,List.length_append,List.length_append]
  exact (Nat.add_le_add (Nat.add_le_add left right) native).trans (by dsimp only [X,Y,beforeConstant]; ring_nf; omega)

theorem phased_bound (P : Interface outer (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a)
    (I : Interface inner ls rs d a) (w : Wire) :
    (sum ((makeBlock outer inner ls rs prev).rows.map (phased w))).length ≤ beforeConstant d*(a+1)^4 :=
  paperSwitches.phased_bound P fit I w

private theorem sum_length_add (xs : List β) (f g : β → Poly Wire) :
    (sum (xs.map fun x => f x ++ g x)).length = (sum (xs.map f)).length + (sum (xs.map g)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sum,List.map_cons,List.flatten_cons,List.length_append] at ih ⊢
    omega

/-- Uniform marked incidence for an emitted junction. This estimate applies
on both sides of a cut. The source and native Z labels never change basis. -/
theorem SwitchBackend.marked_junction (B : SwitchBackend α) {prevCut : α → Bool} {ps oldR : List (OldSite α)}
    (prior : Interface prevCut ps oldR d a) (cross : Interface outer oldR ls d a)
    (current : Interface inner ls rs d a) (w : Wire) (b : ℕ) (hw : nextCut b w) :
    let prev := B.frames prevCut ps oldR
    (marked w (Junction.compile (B.block outer inner ls rs prev).rows)).length ≤
      (postConstant d+beforeConstant d)*(a+1)^4 := by
  let prev := B.frames prevCut ps oldR
  let rows := (B.block outer inner ls rs prev).rows
  have pre : Interface outer (prev.map Sigma.fst) ls d a := by simpa [prev,FrameBackend.frames,List.map_map,Function.comp_def] using cross
  have fit : FramesFit prev d a := by
    intro z hz i; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact B.full prior r hr i
  have hn (r : Row Wire) (hr : r ∈ rows) : w ≠ r.native := by
    intro eq
    simp only [rows,FrameBackend.block,assembleBlock,List.mem_append] at hr
    rcases hr with (h|h)|h
    all_goals obtain ⟨s,_,hh⟩ := List.mem_flatMap.mp h
    all_goals obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    all_goals simp [eq,leftRow,rightRow,nativeRow,nextCut] at hw
  change (marked w (sum (rows.map Row.compile))).length ≤ _
  rw [marked_sum,Nat.add_mul]
  apply (sum_length_mono rows _ (fun r => carried w r ++ phased w r) ?_).trans
  · rw [sum_length_add]
    exact Nat.add_le_add (B.carried_bound prior cross current w b hw) (B.phased_bound pre fit current w)
  · intro row h
    rw [List.length_append,carried,phased,length_mul,length_mul]
    have src : marked w (lit row.native) = [] := by simp [marked,lit,hn row h]
    have hp := marked_product w row.label (rowBody row)
    change (marked w (mul row.label (rowBody row))).length ≤ _
    simpa only [Row.label,marked_append,src,List.nil_append] using hp

theorem marked_junction {prevCut : α → Bool} {ps oldR : List (OldSite α)}
    (prior : Interface prevCut ps oldR d a) (cross : Interface outer oldR ls d a)
    (current : Interface inner ls rs d a) (w : Wire) (b : ℕ) (hw : nextCut b w) :
    let prev := rightFrames prevCut ps oldR
    (marked w (Junction.compile (makeBlock outer inner ls rs prev).rows)).length ≤
      (postConstant d+beforeConstant d)*(a+1)^4 :=
  paperSwitches.marked_junction prior cross current w b hw

end DepthReduction.Pairing
