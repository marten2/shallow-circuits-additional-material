module

public import DepthReduction.RoundWriteNames
public import DepthReduction.AdaptiveBlock

/-! # Coverage of Fourier variables on the physical pairing register

Changing labels in an inherited frame have exact source axes and receiving
addresses. Tracking them through one pair shows that every private write in
an active bank was allocated by the same pair or by its predecessor.
-/

@[expose] public section
namespace DepthReduction.Pairing.RoundWriteKernel
open Bank Junction JointWrites TerminalWrites RoundLayout SiteCompiler
variable {A : Type} [DecidableEq A]

private def Track (P : Wire → Prop) (w : Wire) := privateTime w ≠ none → P w

private def history (P : Wire → Prop) (b : Block A) :=
  (∀ z ∈ b.outgoing, ∀ i, From (Track P) (z.2 i).expand) ∧
  From (Track P) (writes b.outputs)

private theorem convert {P Q : Wire → Prop} {p : Poly Wire} (h : From P p) (sub : ∀ x, P x → Q x) :
    From Q p := fun t ht => ⟨(h t ht).1, fun w hw => sub w ((h t ht).2 w hw)⟩

private theorem block_history (P : Wire → Prop) (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (targets : ∀ w ∈ Fourier.targetNames (makeBlock outer inner ls rs prev).rows, P w) :
    history P (makeBlock outer inner ls rs prev) := by
  let st := blockSwitches inner ls rs
  let rows := (makeBlock outer inner ls rs prev).rows
  have writeL (s : OldSite A) (hs : s ∈ ls) (i : Fin s.axes.length) (d : Option SiteId) (hd : d ∈ destinations inner s rs) :
      Track P (.write s.id i d) := fun _ => targets _ <| List.mem_toFinset.mpr <| List.mem_flatMap.mpr
    ⟨leftRow s (destinations inner s rs) st i (incoming outer prev s.axes[i]),List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)),List.mem_map.mpr ⟨d,hd,rfl⟩⟩
  have writeR (s : OldSite A) (hs : s ∈ rs) (i : Fin s.axes.length) : Track P (.write s.id i none) :=
    fun _ => targets _ <| List.mem_toFinset.mpr <| List.mem_flatMap.mpr
      ⟨rightRow s st i,List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)),List.mem_singleton_self _⟩
  have leftFrame (s : OldSite A) (hs : s ∈ ls) (d : Option SiteId) (hd : d ∈ destinations inner s rs) (i : Fin s.axes.length) :
      From (Track P) ((left s d).corrected i) := by
    apply from_left _ _ _ (by simp [Track,left,privateTime]) (by simp [Track,left,privateTime])
      (fun j => writeL s hs j d hd) (by simp [Track,left,privateTime])
  have rightFrame (r : OldSite A) (hr : r ∈ rs) (i : Fin r.axes.length) : From (Track P) ((right inner ls r).frame i).expand := by
    let R := right inner ls r
    have pred (a : Fin r.axes.length) : From (Track P) (inherited inner ls r a) := by
      apply from_add (from_lit (writeR r hr a)) (from_rows _ _ ?_)
      rintro ⟨s,j⟩ h
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp hm
      cases eq
      obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hk).2
      apply leftFrame s hu (some r.id) ?_ j
      apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,List.any_eq_true.mpr ?_⟩,rfl⟩
      refine ⟨r.axes[a],List.getElem_mem a.isLt,Bool.and_eq_true_iff.mpr ⟨hc,?_⟩⟩
      apply List.contains_iff_mem.mpr
      exact (of_decide_eq_true he).symm ▸ (List.getElem_mem (l := s.axes) j.isLt)
    have route sub j (k : Fin (R.terms sub).length) (rail : Bool) :
        From (Track P) ((R.route sub j k).compile rail) := by
      apply route_from inner ls r sub j k rail
      · intro w hw
        obtain ⟨a,_,ht⟩ := List.mem_flatMap.mp (List.get_mem (R.terms sub) k)
        exact ((pred a _ ht).2 w hw)
      · simp [Track,privateTime]
      · simp [Track,privateTime]
    have err sub b j : From (Track P) (R.errorAt sub b j) := by
      intro t ht
      obtain ⟨q,hq,ht⟩ := List.mem_flatten.mp ht
      obtain ⟨⟨u,_⟩,_,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact route sub u p b t ht
    have shifted sub b e o : From (Track P) (R.shifted sub b e o) :=
      from_add (from_add (from_lit (by simp [Track,R,right,privateTime])) (err sub b e)) (err sub b o)
    apply from_add (from_add (from_lit (by simp [Track,right,privateTime])) (from_lit (by simp [Track,right,privateTime])))
    apply from_rows; intro sub _
    unfold Right.singlet quadratic
    rw [List.map_map]
    apply from_rows; rintro ⟨e,o⟩ _
    exact from_mul (shifted sub true e o) (shifted sub false e o)
  constructor
  · intro z hz i; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact rightFrame r hr i
  · apply from_rows
    rintro ⟨f,w⟩ h; rw [block_outputs] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,eq⟩ := List.mem_map.mp h; cases eq
      exact from_mul (leftFrame s hs none (List.mem_cons_self ..) i) (from_lit (by simp [Track,privateTime]))
    · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,eq⟩ := List.mem_map.mp h; cases eq
      exact from_mul (rightFrame r hr i) (from_lit (by simp [Track,privateTime]))

private theorem current (P : Wire → Prop) (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Block A)
    (old : history P prev) (targets : ∀ w ∈ Fourier.targetNames (makeBlock outer inner ls rs prev.outgoing).rows, P w) :
    From (Track P) ((Junction.compile (makeBlock outer inner ls rs prev.outgoing).rows) ++ writes prev.outputs) := by
  apply from_add _ old.2
  apply from_rows; intro r hr
  obtain ⟨rn,rg⟩ := Fourier.row_fixed outer inner ls rs prev.outgoing r hr
  have fixed (w : Wire) (h : Fourier.fixed w) : Track P w := by cases w <;> simp_all [Fourier.fixed,Track,privateTime]
  apply from_mul (from_add (from_lit (fixed _ rn)) (from_rows _ _ ?_)) (from_add (convert rg fixed) (from_rows _ _ ?_))
  · intro f hf
    simp only [makeBlock,assembleBlock,List.mem_append] at hr
    rcases hr with (h|h)|h
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨z,hz,t⟩ := List.mem_flatMap.mp hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
      exact old.1 z hz i
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; contradiction
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; contradiction
  · intro w hw
    apply from_lit; intro _
    exact targets _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩))

private theorem closure (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (prev : Block A)
    (P : Wire → Prop) (old : history P prev) (all : ∀ b ∈ layout cut j prev ps, ∀ w ∈ Fourier.targetNames b.rows, P w) :
    ∀ b ∈ layout cut j prev ps, From (Track P) b.bank := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil => intro b hb; obtain rfl := List.mem_singleton.mp hb; exact old.2
  | singleton l =>
    let ls := number j l
    let b := makeBlock (cut j) (cut (j+1)) ls [] prev.outgoing
    have first := all ⟨b.rows,prev.outputs⟩ (List.mem_cons_self ..)
    intro q h; simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact current P _ _ _ _ prev old first
    · exact (block_history P (cut j) (cut (j+1)) ls [] prev.outgoing first).2
  | cons_cons l r ps ih =>
    let b := makeBlock (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    have first := all ⟨b.rows,prev.outputs⟩ (List.mem_cons_self ..)
    intro q h; rcases List.mem_cons.mp h with rfl|h
    · exact current P _ _ _ _ prev old first
    · exact ih (j+2) b (block_history P (cut j) (cut (j+1)) _ _ prev.outgoing first)
        (fun z h => all z (List.mem_cons_of_mem _ h)) q h

theorem active_allocated (ps : List (Poly A)) (cut : ℕ → A → Bool) (w : Wire)
    (hw : w ∈ (rewrite cut ps).flatten.flatten) (starts : RoundWriteClocks.startBit w) : allocated (stages cut ps) w := by
  obtain ⟨t,ht,hw⟩ := List.mem_flatten.mp hw
  obtain ⟨p,hp,ht⟩ := List.mem_flatten.mp ht
  rw [←(rewrite_writes cut ps).1] at hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  have priv (h : privateTime w ≠ none) : allocated (stages cut ps) w := by
    let P := allocated (stages cut ps)
    have ok : history P (⟨[],[],[]⟩ : Block A) := by simp [history,From,writes,sum]
    have all := closure cut ps 0 _ P ok (fun q hq a ha => ⟨q,hq,Or.inl ha⟩) b hb
    exact (all _ ht).2 w hw h
  have term (h : terminalTime w ≠ none) : allocated (stages cut ps) w := by
    obtain ⟨i,hi⟩ := List.get_of_mem hb
    exact ⟨b,hb,Or.inr (hi ▸ (address_scope cut ps i).2.2.2 t (hi ▸ ht) w hw h)⟩
  cases w <;> simp_all [RoundWriteClocks.startBit,privateTime,terminalTime]

private theorem choi_fixed (id : SiteId) (n : ℕ) (q : ChoiBits n) :
    RoundWriteClocks.startBit (choiName id n q) = false := by
  cases n with
  | zero => exact nomatch q
  | succ k =>
    rcases q with (i|i)|⟨m,j⟩ <;> by_cases h : id.bank % 2 = 0 <;> simp [choiName,signName,RoundWriteClocks.startBit,h]

/-- The actual plus-preparation addresses in the named round register are
precisely the Fourier variables counted by the emitted bank contraction. -/
theorem start_named_iff (ps : List (Poly A)) (cut : ℕ → A → Bool) (w : Wire)
    (starts : RoundWriteClocks.startBit w) :
    w ∈ names ps cut ↔ ∃ a : Variables (stages cut ps), name (stages cut ps) a = w := by
  classical
  constructor
  · intro h; apply (allocated_iff _ _).1
    simp only [names,Finset.mem_union,List.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_image] at h
    rcases h with (h|⟨q,h⟩)|⟨b,rfl⟩|⟨c,rfl⟩
    · exact active_allocated ps cut w h starts
    · exact axis_allocated ps cut q w h starts
    · have h := Preparation.Adaptive.named_read (innerCut ps cut b.1) (leftSites ps b.1) (rightSites ps b.1) b.2
      change Preparation.Adaptive.readWire (blockName ps cut b) at h
      generalize blockName ps cut b = z at h starts
      cases z <;> simp_all [RoundWriteClocks.startBit,Preparation.Adaptive.readWire]
    · rw [choiWire,choi_fixed] at starts; contradiction
  · rintro ⟨a,rfl⟩; exact name_in_names ps cut a

end DepthReduction.Pairing.RoundWriteKernel
