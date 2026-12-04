module

public import DepthReduction.Efficient.ProbeSixNumberedColumn

/-! # Six-qubit record support for the outgoing mask contraction -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit NativeBank
open Pairing RoundLayout ProbeProgram SiteCompiler

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private def nonMask : Wire → Prop
  | .lateBell .. => False
  | _ => True

private def supported (p : Poly Wire) : Prop := ∀ t ∈ p, ∀ w ∈ t, nonMask w

private theorem support_lit {w : Wire} (h : nonMask w) : supported (lit w) := by
  simpa [supported, lit] using h

private theorem support_add {p q : Poly Wire} (hp : supported p) (hq : supported q) :
    supported (p ++ q) := by
  intro t ht w hw
  rcases List.mem_append.mp ht with h | h
  · exact hp t h w hw
  · exact hq t h w hw

private theorem support_mul {p q : Poly Wire} (hp : supported p) (hq : supported q) :
    supported (mul p q) := by
  intro t ht w hw
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,inB,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hw with inA | inBTerm
  · exact hp a ha w inA
  · exact hq b inB w inBTerm

private theorem support_sum {ps : List (Poly Wire)} (h : ∀ p ∈ ps, supported p) : supported (sum ps) := by
  intro t ht w hw
  obtain ⟨p,hp,ht⟩ := List.mem_flatten.mp ht
  exact h p hp t ht w hw

private theorem support_graph {edges : List (ℕ × ℕ)} {name : ℕ → Wire} (h : ∀ i, nonMask (name i)) :
    supported (graphPhase edges name) := by
  unfold graphPhase quadratic
  apply support_sum
  intro p hp
  simp only [List.map_map, Function.comp_def] at hp
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact support_mul (support_lit (h a)) (support_lit (h b))

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

omit [DecidableEq A] in
private theorem support_left (s : OldSite A) (dest : Option SiteId) (i : Fin s.axes.length) :
    supported ((left s dest).corrected i) := by
  unfold Left.corrected
  refine support_add (support_add (support_lit trivial) (support_lit trivial)) ?_
  apply support_sum
  intro p hp
  obtain ⟨sub,_,rfl⟩ := List.mem_map.mp hp
  unfold Left.singlet select
  refine support_add (support_graph (fun _ => trivial)) (support_mul ?_
    (support_add (support_graph (fun _ => trivial)) (support_graph (fun _ => trivial))))
  apply support_sum
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  exact support_lit trivial

private theorem support_inherited (cut : A → Bool) (ls : List (OldSite A)) (s : OldSite A) (i : Fin s.axes.length) :
    supported (inherited cut ls s i) := by
  unfold inherited
  refine support_add (support_lit (w := .write s.id i none) trivial) ?_
  apply support_sum
  intro p hp
  obtain ⟨⟨t,j⟩,_,rfl⟩ := List.mem_map.mp hp
  exact support_left t (some s.id) j

private theorem selector_nonmask (j : RoundJob ps cut) (p : Control ps cut j) :
    nonMask ((selectors ps cut j).get p) := by
  let s := (rightSites ps j.1).get j.2.1
  let l := leftSites ps j.1
  let k := innerCut ps cut j.1
  let t := selectors ps cut j
  have ht : t ∈ ((right k l s).terms j.2.2.1.val) := List.get_mem ..
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact support_inherited k l s i t hi (t.get p) (List.get_mem ..)

/-- Two computational assignments which differ only on numbered mask data. -/
@[expose] def SameOutsideMasks (x y : Physical ps cut → Bool) : Prop :=
  ∀ w, w ∉ Set.range (maskPort ps cut) → x w = y w

private theorem detector_outside_masks (j : RoundJob ps cut) (p : Local ps cut j) :
    embed ps cut ⟨j,p⟩ ∉ Set.range (maskPort ps cut) := by
  rintro ⟨q,eq⟩
  exact maskPort_outside_detector ps cut q ⟨⟨j,p⟩,eq.symm⟩

private theorem value_at_nonmask (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    {w : Wire} (h : nonMask w) : value ps cut x w = value ps cut y w := by
  unfold value
  split
  · apply same
    rintro ⟨q,eq⟩
    obtain ⟨n,placed,named⟩ := maskPort_named ps cut q
    rw [placed] at eq
    have nameEq : n.val = w := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    rw [← nameEq,named] at h
    exact h
  · rfl

/-- Changing only mask data preserves coherent selector agreement. -/
theorem mask_values_keep_selectors (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (h : SelectorsAgree ps cut x) : SelectorsAgree ps cut y := by
  intro j p
  rw [← same _ (detector_outside_masks ps cut j (.inl (.inl p))),
    ← value_at_nonmask ps cut x y same (selector_nonmask ps cut j p)]
  exact h j p

/-- Changing only mask data keeps detector scratch clean. -/
theorem mask_values_keep_scratch (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (h : ScratchZero ps cut x) : ScratchZero ps cut y := by
  intro j p
  rw [← same _ (detector_outside_masks ps cut j (.inr p))]
  exact h j p

private theorem job_weight_fixed (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (j : RoundJob ps cut) (a b : Bool) :
    localWeight ps cut j (value ps cut x) a b = localWeight ps cut j (value ps cut y) a b := by
  let k := innerCut ps cut j.1
  let ls := leftSites ps j.1
  let rs := rightSites ps j.1
  let t := jobSelectors k ls rs j.2
  have selectors_fixed : value ps cut x ∘ t.get = value ps cut y ∘ t.get := by
    funext p
    exact value_at_nonmask ps cut x y same (selector_nonmask ps cut j p)
  have records_fixed : jobWord k ls rs j.2 (value ps cut x) = jobWord k ls rs j.2 (value ps cut y) := by
    funext p
    exact value_at_nonmask ps cut x y same (w := jobAddress k ls rs j.2 p) trivial
  change jobWeight k ls rs j.2 (value ps cut x) a b = jobWeight k ls rs j.2 (value ps cut y) a b
  simp only [jobWeight, records_fixed]
  rw [selectors_fixed]

private theorem group_row_fixed (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (m : NumberedMask ps) (sw : Links.Swaps (maskSite ps m) m.2.2) :
    groupRow (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 sw (value ps cut x) =
      groupRow (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 sw (value ps cut y) := by
  funext z
  unfold groupRow
  refine congrArg List.prod ?_
  apply List.map_congr_left
  intro p _
  exact job_weight_fixed ps cut x y same ⟨m.1,m.2.1,m.2.2,sw,p⟩ (z (p,false)) (z (p,true))

/-- The detector matrix depends on selector and probe records outside the
mask data. The intermediate mask word may vary during the outgoing sum. -/
theorem mask_matrix_fixed_records (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (m : NumberedMask ps) (q : ZMod (2^(maskSite ps m).axes.length)) (z : MaskData ps m → Bool) :
    ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
      m.2.1 m.2.2 (value ps cut x) q z =
    ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
      m.2.1 m.2.2 (value ps cut y) q z := by
  unfold ProbeSix.maskMatrix
  refine congrArg (fun t : ℂ => t * (∏ p : RightReadout.Idle m.2.2.val,
    RightReadout.delta (RightReadout.hot q p.val) (z p.val))) ?_
  apply Finset.prod_congr rfl
  intro e _
  simp only [ProbeSix.maskPair, group_row_fixed ps cut x y same m
    (ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e)]

/-- The exact intermediate column at arbitrary mask bits, with the output
records fixed independently of those mask bits. -/
theorem numbered_matrix_on_slice (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x y : Physical ps cut → Bool) (same : SameOutsideMasks ps cut x y)
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (numberedMaskInput ps cut q φ)) y =
    (∏ m : NumberedMask ps, ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 (value ps cut x) (q m) (fun p => y (maskPort ps cut ⟨m,p⟩))) *
      φ (fun w => x w.val.val) := by
  rw [coherent_loaded_native_numbered_matrix ps cut y q φ (mask_values_keep_selectors ps cut x y same sel)
    (mask_values_keep_scratch ps cut x y same zero)]
  have spectator : (fun w : OutsideMasks ps cut => y w.val.val) = fun w => x w.val.val :=
    funext fun w => (same w.val.val w.property).symm
  simp only [← mask_matrix_fixed_records ps cut x y same, spectator]

end
end DepthReduction.Efficient.ProbeSix.Placement
