module

public import DepthReduction.JunctionFourier

/-! # Private writes in an actual emitted pairing bank

Fourier variables are the distinct physical addresses in the generated rows.
Switch endpoints have station or early-slot addresses; only the previous
block can contribute a changing coordinate to a fresh row label.
-/

@[expose] public section
namespace DepthReduction.Pairing.Fourier
open Bank Junction Slots

variable {A : Type*} [DecidableEq A]

def targetNames (rows : List (Row Wire)) := (rows.flatMap Row.targets).toFinset
abbrev Target (rows : List (Row Wire)) := ↥(targetNames rows)

def vary (rows : List (Row Wire)) (v : Wire → Bool) (t : Target rows → Bool) (w : Wire) :=
  if h : w ∈ targetNames rows then t ⟨w,h⟩ else v w

def fixed : Wire → Prop
  | .write .. | .terminal .. => False
  | _ => True

theorem target_origin (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    {w : Wire} (hw : w ∈ targetNames (makeBlock outer inner ls rs prev).rows) :
    ∃ s ∈ ls ++ rs, ∃ i dest, w = .write s.id i dest := by
  obtain ⟨row,hr,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  simp only [makeBlock,assembleBlock,List.mem_append] at hr
  rcases hr with (h|h)|h
  · obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    obtain ⟨dst,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨s,List.mem_append_left _ hs,i,dst,rfl⟩
  · obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact ⟨s,List.mem_append_right _ hs,i,none,List.mem_singleton.mp ht⟩
  · obtain ⟨s,_,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    contradiction

private theorem switch_fixed (cut : A → Bool) (ls rs : List (OldSite A)) {test : Wire → Bool} {a : Wire × Wire}
    (h : a ∈ selected (blockSwitches cut ls rs) test) : fixed a.1 ∧ fixed a.2 := by
  obtain ⟨sw,hs,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hs).1
  obtain ⟨sub,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨j,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp hs
  obtain ⟨⟨w,k⟩,_,eq⟩ := List.mem_map.mp hh
  cases eq
  obtain ⟨rail,_,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨trivial,trivial⟩

theorem row_fixed (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (row : Row Wire) (hr : row ∈ (makeBlock outer cut ls rs prev).rows) :
    fixed row.native ∧ From fixed row.graphPhase := by
  let all := blockSwitches cut ls rs
  have taps (test : Wire → Bool) (e : Endpoint Wire × Endpoint Wire)
      (he : e ∈ (selected all test).map fun (u,v) => (literal u,literal v)) :
      From fixed e.1.expand ∧ From fixed e.2.expand := by
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp he
    have h := switch_fixed cut ls rs hm
    exact ⟨from_literal _ h.1,from_literal _ h.2⟩
  simp only [makeBlock,assembleBlock,List.mem_append] at hr
  rcases hr with (h|h)|h
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have early (sub j) : From fixed (earlyEndpoint s all (destinations cut s rs) sub j).expand := by
      apply from_endpoint
      · intro w hw; obtain ⟨dst,_,rfl⟩ := List.mem_map.mp hw; trivial
      · intro e he; simp only [earlyEndpoint,all] at he; exact switch_fixed cut ls rs he
    refine ⟨trivial,from_phasePairs _ _ ?_⟩
    intro e he; rcases List.mem_append.mp he with h|h
    · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
      exact ⟨early _ _,early _ _⟩
    · exact taps _ e h
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨trivial,from_phasePairs _ _ (taps _)⟩
  · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨trivial,from_phasePairs _ _ (taps _)⟩

theorem eval_fixed {P : Wire → Prop} {p : Poly Wire} (h : From P p)
    (v u : Wire → Bool) (agree : ∀ w, P w → u w = v w) : eval p u = eval p v := by
  induction p with
  | nil => rfl
  | cons word ps ih =>
    have eq : word.all u = word.all v := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact forall_congr' fun w => forall_congr' fun hw => by rw [agree w ((h word (List.mem_cons_self ..)).2 w hw)]
    change xor (word.all u) (eval ps u) = xor (word.all v) (eval ps v)
    rw [eq,ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- This contracts the whole bank emitted at the input of a pair, including
the previous block's terminal writes. The hypothesis on the previous block
is preserved by `Pairing.block_at`. -/
theorem emitted_bank (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Block A)
    (j : ℕ) (old : PrevAt j prev) (owners : ∀ s ∈ ls ++ rs, s.id.bank / 2 = j) (v : Wire → Bool)
    (out : Target (makeBlock outer cut ls rs prev.outgoing).rows → Bool) :
    let rows := (makeBlock outer cut ls rs prev.outgoing).rows
    let addr : Target rows ↪ Wire := Function.Embedding.subtype _
    (∑ t : Target rows → Bool, Junction.Fourier.kernel out t *
      phase (eval (Junction.compile rows ++ writes prev.outputs) (vary rows v t))) =
      if out = Junction.Fourier.labels addr rows v then
        phase (xor (Junction.Fourier.graph rows v) (eval (writes prev.outputs) v)) else 0 := by
  classical
  dsimp only
  let rows := (makeBlock outer cut ls rs prev.outgoing).rows
  let addr : Target rows ↪ Wire := Function.Embedding.subtype _
  have exterior (w : Wire) (hw : fixed w) : w ∉ targetNames rows := by
    intro hit; obtain ⟨s,_,i,dst,rfl⟩ := target_origin outer cut ls rs prev.outgoing hit; exact hw
  have outside (w : Wire) (hw : ∀ k, nextCut k w → k = j) : w ∉ targetNames rows := by
    intro hit; obtain ⟨s,hs,i,dst,rfl⟩ := target_origin outer cut ls rs prev.outgoing hit
    have hk := hw (s.id.bank / 2 + 1) (by simp [nextCut])
    rw [owners s hs] at hk; omega
  have fresh : Junction.Fourier.Independent rows v (vary rows v) := by
    intro r hr t
    obtain ⟨native,graph⟩ := row_fixed outer cut ls rs prev.outgoing r hr
    refine ⟨?_,eval_fixed graph v _ (fun w hw => by simp [vary,exterior w hw])⟩
    have frames (f : FrameTerm Wire) (hf : f ∈ r.incoming) :
        From (fun w => ∀ k, nextCut k w → k = j) f.expand := by
      simp only [rows,makeBlock,assembleBlock,List.mem_append] at hr
      rcases hr with (h|h)|h
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
        exact old.1 z hz k
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        contradiction
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        contradiction
    simp only [Row.label,eval_add,eval_lit]
    rw [show vary rows v t r.native = v r.native by simp [vary,exterior _ native]]
    rw [eval_fixed (from_rows _ _ frames) v _ (fun w hw => by simp [vary,outside w hw])]
  have oldval (t : Target rows → Bool) := eval_fixed old.2 v (vary rows v t)
    (fun w hw => by simp [vary,outside w hw])
  have bank := Junction.Fourier.compiled_write addr rows v (vary rows v) (fun t b => by simp [vary,addr,b.property])
    (fun r hr w hw => ⟨⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩)⟩,rfl⟩) fresh out
  have sx (a b : Bool) : phase (xor a b) = phase a * phase b := by cases a <;> cases b <;> norm_num [phase]
  change (∑ t, Junction.Fourier.kernel out t * phase (eval (Junction.compile rows ++ writes prev.outputs) (vary rows v t))) = _
  simp only [eval_add,sx,oldval,← mul_assoc,← Finset.sum_mul]
  split <;> simp_all [addr,rows]

end DepthReduction.Pairing.Fourier
