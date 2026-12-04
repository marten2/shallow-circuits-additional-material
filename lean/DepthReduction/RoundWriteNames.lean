module

public import DepthReduction.RoundWriteKernel
public import DepthReduction.RoundWriteClocks

/-! # Fourier writer addresses in the physical round register -/

@[expose] public section
namespace DepthReduction.Pairing.RoundWriteKernel
open Bank Junction JointWrites TerminalWrites RoundLayout
variable {A : Type} [DecidableEq A]

private theorem monomial_private (b : JunctionBank) (w : Wire) (hw : w ∈ Fourier.targetNames b.rows) :
    ∃ t ∈ b.bank, w ∈ t := by
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  have term : [r.native,w] ∈ r.compile := List.mem_flatMap.mpr
    ⟨[r.native],List.mem_append_left _ (List.mem_singleton_self _),List.mem_map.mpr
      ⟨[w], List.mem_append_right _ (List.mem_flatten.mpr ⟨lit w,List.mem_map.mpr ⟨w,ht,rfl⟩,List.mem_singleton_self _⟩),rfl⟩⟩
  exact ⟨_,List.mem_append_left _ (List.mem_flatten.mpr ⟨r.compile,List.mem_map.mpr ⟨r,hr,rfl⟩,term⟩),by simp⟩

private theorem monomial_terminal (b : JunctionBank) (z : FrameTerm Wire × Wire) (hz : z ∈ b.outputs)
    (nonempty : z.1.expand ≠ []) : ∃ t ∈ b.bank, z.2 ∈ t := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ nonempty
  have term : t ++ [z.2] ∈ mul z.1.expand (lit z.2) := List.mem_flatMap.mpr
    ⟨t,ht,List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩⟩
  exact ⟨_,List.mem_append_right _ (List.mem_flatten.mpr
    ⟨mul z.1.expand (lit z.2),List.mem_map.mpr ⟨z,hz,rfl⟩,term⟩),by simp⟩

private theorem populated (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    : ∀ z ∈ (makeBlock outer inner ls rs prev).outputs, z.1.expand ≠ [] := by
  intro z hz
  rw [block_outputs] at hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    simp [SiteCompiler.Left.frame,SiteCompiler.Left.corrected,lit]
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    simp [SiteCompiler.Right.frame,SiteCompiler.Right.corrected,lit]

private theorem all_populated (cut : ℕ → A → Bool) (j : ℕ) (prev : Block A)
    (ps : List (Poly A)) (start : ∀ z ∈ prev.outputs, z.1.expand ≠ []) :
    ∀ b ∈ layout cut j prev ps, ∀ z ∈ b.outputs, z.1.expand ≠ [] := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil => simpa [layout] using start
  | singleton l =>
    intro b hb; simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact start
    · exact populated (cut j) (cut (j+1)) (number j l) [] prev.outgoing
  | cons_cons l r ps ih =>
    intro b hb; rcases List.mem_cons.mp hb with rfl|hb
    · exact start
    · exact ih (j+2) _ (populated (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing) b hb

theorem name_in_names (ps : List (Poly A)) (cut : ℕ → A → Bool) (a : Variables (stages cut ps)) :
    name (stages cut ps) a ∈ names ps cut := by
  rcases a with ⟨i,p|q⟩
  · let b := (stages cut ps).get i
    have hb : b ∈ stages cut ps := List.get_mem _ _
    let z := b.outputs.get p
    have hz : z ∈ b.outputs := List.get_mem _ _
    obtain ⟨t,ht,hw⟩ := monomial_terminal b z hz (all_populated cut 0 _ ps (by simp) b hb z hz)
    have activeBank : b.bank ∈ rewrite cut ps := by
      rw [← (rewrite_writes cut ps).1]; exact List.mem_map.mpr ⟨b,hb,rfl⟩
    exact (RoundLayout.active ps cut activeBank ht hw).property
  · let b := (stages cut ps).get i
    have hb : b ∈ stages cut ps := List.get_mem _ _
    obtain ⟨t,ht,hw⟩ := monomial_private b q q.property
    have activeBank : b.bank ∈ rewrite cut ps := by
      rw [← (rewrite_writes cut ps).1]; exact List.mem_map.mpr ⟨b,hb,rfl⟩
    exact (RoundLayout.active ps cut activeBank ht hw).property

def allocated (bs : Stages) (w : Wire) : Prop :=
  ∃ b ∈ bs, w ∈ Fourier.targetNames b.rows ∨ w ∈ b.outputs.map Prod.snd

theorem allocated_iff (bs : Stages) (w : Wire) : allocated bs w ↔ ∃ a : Variables bs, name bs a = w := by
  constructor
  · rintro ⟨b,hb,h|h⟩
    · obtain ⟨i,rfl⟩ := List.get_of_mem hb
      exact ⟨⟨i,.inr ⟨_,h⟩⟩,rfl⟩
    · obtain ⟨i,he⟩ := List.get_of_mem hb
      subst b
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,rfl⟩ := List.get_of_mem hz
      exact ⟨⟨i,.inl j⟩,rfl⟩
  · rintro ⟨⟨i,q|t⟩,rfl⟩
    · exact ⟨_,List.get_mem bs i,Or.inr (List.mem_map.mpr ⟨_,List.get_mem _ q,rfl⟩)⟩
    · exact ⟨_,List.get_mem bs i,Or.inl t.property⟩

private theorem allocated_cons {bs : Stages} {w : Wire} (h : allocated bs w) (b : JunctionBank) :
    allocated (b::bs) w := by
  obtain ⟨q,hq,h⟩ := h; exact ⟨q,List.mem_cons_of_mem _ hq,h⟩

omit [DecidableEq A] in
private theorem own_output (s : OldSite A) (ss : List (OldSite A)) (hs : s ∈ ss)
    (f : (s : OldSite A) → Fin s.axes.length → FrameTerm Wire) (i : Fin s.axes.length) :
    Wire.terminal s.id i ∈ (recordList ss f).map Prod.snd := by
  rw [record_ports]
  exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩

private theorem delayed (cut : ℕ → A → Bool) (j : ℕ) (p : Block A) (ps : List (Poly A)) {w : Wire}
    (hw : w ∈ p.outputs.map Prod.snd) : allocated (layout cut j p ps) w := by
  cases ps with
  | nil => exact ⟨_,List.mem_cons_self ..,Or.inr hw⟩
  | cons a ps => cases ps <;> exact ⟨_,List.mem_cons_self ..,Or.inr hw⟩

private def siteTargets (inner : A → Bool) (rightSites : List (OldSite A))
    (s : OldSite A) (i : Fin s.axes.length) (left : Bool) :=
  Wire.terminal s.id i :: (if left then destinations inner s rightSites else [none]).map (Wire.write s.id i)

private theorem pair_available (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Block A)
    (tail : Stages) (next : ∀ w ∈ (makeBlock outer inner ls rs prev.outgoing).outputs.map Prod.snd, allocated tail w)
    (side : Bool) (s : OldSite A) (hs : s ∈ if side then ls else rs) (i : Fin s.axes.length)
    (w : Wire) (hw : w ∈ siteTargets inner rs s i side) :
    allocated (⟨(makeBlock outer inner ls rs prev.outgoing).rows,prev.outputs⟩ :: tail) w := by
  let b := makeBlock outer inner ls rs prev.outgoing
  rcases List.mem_cons.mp hw with rfl|h
  · apply allocated_cons
    apply next
    rw [block_outputs,List.map_append]
    cases side with
    | false => exact List.mem_append_right _ (own_output s rs hs _ i)
    | true => exact List.mem_append_left _ (own_output s ls hs _ i)
  · refine ⟨_,List.mem_cons_self ..,Or.inl (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))⟩
    let st := blockSwitches inner ls rs
    cases side with
    | false =>
      exact ⟨rightRow s st i,List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)),h⟩
    | true =>
      exact ⟨leftRow s (destinations inner s rs) st i (incoming outer prev.outgoing s.axes[i]),
        List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)),h⟩

private theorem allocated_at (cut : ℕ → A → Bool) (ps : List (Poly A)) (k n : ℕ) (prev : Block A)
    (lt : n < ps.length) (s : OldSite A) (hs : s ∈ number (2*k+n) (bankAt ps n))
    (i : Fin s.axes.length) (w : Wire)
    (hw : w ∈ siteTargets (cut (2*k+n+1)) (number (2*k+n+1) (bankAt ps (n+1))) s i (n%2 == 0)) :
    allocated (layout cut (2*k) prev ps) w := by
  induction ps using List.twoStepInduction generalizing k n prev with
  | nil => simp at lt
  | singleton l =>
    have e : n = 0 := by simpa using lt
    subst n
    simp [bankAt] at hs
    simp [bankAt,number] at hw
    exact pair_available (cut (2*k)) (cut (2*k+1)) (number (2*k) l) [] prev [_]
      (fun w h => ⟨_,List.mem_cons_self ..,Or.inr h⟩) true s hs i w hw
  | cons_cons l r tail ih =>
    let cur := makeBlock (cut (2*k)) (cut (2*k+1)) (number (2*k) l) (number (2*k+1) r) prev.outgoing
    let after := layout cut (2*k+2) cur tail
    have step := pair_available (cut (2*k)) (cut (2*k+1)) (number (2*k) l) (number (2*k+1) r) prev after
      (fun w h => delayed cut (2*k+2) cur tail h)
    cases n with
    | zero =>
      apply step true s (by simpa [bankAt] using hs) i w
      simpa [bankAt] using hw
    | succ n =>
      cases n with
      | zero =>
        apply step false s (by simpa [bankAt] using hs) i w
        simpa [siteTargets] using hw
      | succ n =>
        have le : n < tail.length := by simpa using lt
        have bank : 2*(k+1)+n = 2*k+(n+2) := by omega
        apply allocated_cons
        change allocated (layout cut (2*k+2) cur tail) w
        rw [show 2*k+2=2*(k+1) by omega]
        apply ih (k+1) n cur le (by simpa [bank,bankAt,List.getElem?_cons_succ] using hs)
        simpa only [bank,bankAt,List.getElem?_cons_succ,show (n+1+1)%2=n%2 by omega] using hw

theorem axis_allocated (ps : List (Poly A)) (cut : ℕ → A → Bool) (a : Axis ps) (w : Wire)
    (h : w ∈ axisNames ps cut a) (starts : RoundWriteClocks.startBit w) : allocated (stages cut ps) w := by
  obtain ⟨v,i⟩ := a
  let s := oldSite ps v
  have hs : s ∈ sitesAt ps v.1.val := by
    unfold sitesAt; rw [show bankAt ps v.1.val = ps.get v.1 by simp [bankAt,v.1.isLt,List.get_eq_getElem]]
    exact List.mem_map.mpr ⟨⟨(ps.get v.1).get v.2,v.2.val⟩,
      List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.get_eq_getElem]),rfl⟩
  apply allocated_at cut ps 0 v.1.val _ v.1.isLt s (by simpa only [Nat.mul_zero,Nat.zero_add,sitesAt] using hs) i
  rcases List.mem_append.mp h with base|rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl|rfl <;> first | contradiction | exact List.mem_cons_self ..
  · apply List.mem_cons_of_mem
    by_cases even : v.1.val % 2 = 0 <;> simpa [s,siteId,oldSite,sitesAt,even] using rest

end DepthReduction.Pairing.RoundWriteKernel
