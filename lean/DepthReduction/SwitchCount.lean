module

public import DepthReduction.FrameSize

/-! # Counting selected switch differences at one old site

The global switch list is scanned for each selector. Only predicates supplied
by that selector's owner contribute. The estimate counts occurrences before
any cancellations in the polynomial representation.
-/

@[expose] public section

namespace DepthReduction.Pairing

open Bank SiteCompiler

theorem sparse_flatMap (xs : List α) (f : α → List β) (active : α → Bool) (k : ℕ)
    (bound : ∀ x ∈ xs, (f x).length ≤ k)
    (absent : ∀ x ∈ xs, active x = false → f x = []) :
    (xs.flatMap f).length ≤ (xs.filter active).length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun a h => bound a (List.mem_cons_of_mem _ h))
      (fun a h => absent a (List.mem_cons_of_mem _ h))
    cases hx : active x
    · simpa [List.flatMap_cons,hx,absent x (by simp) hx] using tail
    · simpa [List.flatMap_cons,hx,Nat.add_mul,Nat.add_comm] using Nat.add_le_add (bound x (by simp)) tail

theorem number_unique (j : ℕ) (p : Poly α) : ((number j p).map OldSite.id).Nodup := by
  have h := List.zipIdx_map_snd 0 p
  have nd : (p.zipIdx.map Prod.snd).Nodup := by rw [h]; exact List.nodup_range' _
  simpa only [number,List.map_map,Function.comp_def] using
    nd.map (f := fun i => SiteId.mk j i) (by intro a b e; exact congrArg SiteId.occurrence e)

def owns (id : SiteId) (t : List Wire) := t.any fun w => owner w == id

theorem unique_filter (xs : List (OldSite α)) (nd : (xs.map OldSite.id).Nodup) (id : SiteId) :
    (xs.filter (fun s => s.id == id)).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp nd id
  simpa only [List.count_eq_countP,List.countP_map,Function.comp_def,List.countP_eq_length_filter,List.filter_map,List.length_map,Function.comp_apply] using h

variable [DecidableEq α]

private theorem fixed_inherited (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) (id : SiteId) (d : ℕ) (hd : ∀ s ∈ ls, s.axes.length ≤ d)
    (nd : (ls.map OldSite.id).Nodup) :
    ((inherited cut ls r i).filter (owns id)).length ≤ 1+d*leftBudget d := by
  let part (s : OldSite α) :=
    ((List.finRange s.axes.length).filter (fun j => cut r.axes[i] && decide (s.axes[j] = r.axes[i]))).flatMap
      (fun j => ((left s (some r.id)).corrected j).filter (owns id))
  have size (s : OldSite α) (hs : s ∈ ls) : (part s).length ≤ d*leftBudget d := by
    have h := hd s hs
    apply (flatten_bound _ _ (leftBudget d) ?_).trans
    · apply Nat.mul_le_mul_right
      exact (List.length_filter_le ..).trans (by simpa using h)
    · intro j _
      apply (List.length_filter_le ..).trans ((left_frame_size ..).trans ?_)
      unfold leftBudget; gcongr
  have off (s : OldSite α) (_ : s ∈ ls) (h : (s.id == id) = false) : part s = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    apply List.filter_eq_nil_iff.mpr
    intro t ht has
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp has
    simp [left_owner s r.id j ht hw,h] at he
  have count := (sparse_flatMap ls part _ _ size off).trans
    (Nat.mul_le_mul_right _ (unique_filter ls nd id))
  have expand : ((sum ((predecessors cut ls r.axes[i]).map
      fun ⟨s,j⟩ => (left s (some r.id)).corrected j)).filter (owns id)) = ls.flatMap part := by
    simp [sum,predecessors,List.flatMap_def,part,List.map_flatten,List.filter_flatten,List.map_map,
      Function.comp_def,List.flatten_flatten]
  rw [inherited,List.filter_append,List.length_append,expand]
  exact Nat.add_le_add (List.length_filter_le ..) (by simpa using count)

theorem term_filter (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (sub : List (Fin r.axes.length)) (id : SiteId) (d : ℕ) (hsub : sub.length ≤ d)
    (hd : ∀ s ∈ ls, s.axes.length ≤ d) (nd : (ls.map OldSite.id).Nodup) :
    (((right cut ls r).terms sub).filter (owns id)).length ≤ d*(1+d*leftBudget d) := by
  unfold Right.terms
  rw [List.filter_flatMap]
  exact (flatten_bound sub _ _ (fun j _ => fixed_inherited cut ls r j id d hd nd)).trans
    (Nat.mul_le_mul_right _ hsub)

omit [DecidableEq α] in
theorem select_flatMap (xs : List α) (f : α → List Switch) (test : Wire → Bool) :
    selected (xs.flatMap f) test = xs.flatMap (fun x => selected (f x) test) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [selected,List.flatMap_cons,List.filter_append,List.flatMap_append,
      List.append_cancel_left_eq] using ih

theorem route_edges (r : ProbeProgram.Route Wire) (test : Wire → Bool) :
    (selected (routeSwitches r) test).length ≤ 48 := by
  apply (flatten_bound _ _ 16 ?_).trans
  · have h := (List.length_filter_le (fun sw : Switch => test sw.control) (routeSwitches r)).trans
      (by simpa [routeSwitches] using r.small : (routeSwitches r).length ≤ 3)
    exact Nat.mul_le_mul_right 16 h
  · intro sw hs
    obtain ⟨⟨w,hop⟩,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
    dsimp only
    apply flatten_bound _ _ 8
    intro rail _
    apply (flatten_bound _ _ 2 (fun _ _ => le_rfl)).trans
    simp only [List.length_range]
    have := r.small
    omega

/-- Maximum total length of selected differences at a single right site
attributable to a fixed old owner. -/
def switchConstant (d : ℕ) := 2^d * (2^d * ((d*(1+d*leftBudget d))*48))

theorem receiver_switches (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (id : SiteId) (test : Wire → Bool) (key : ∀ w, test w → owner w = id)
    (d : ℕ) (hl : ∀ s ∈ ls, s.axes.length ≤ d) (hr : r.axes.length ≤ d)
    (nd : (ls.map OldSite.id).Nodup) :
    (selected (switches (right cut ls r)) test).length ≤ switchConstant d := by
  let R := right cut ls r
  have n : 2^r.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) hr
  unfold switches switchConstant
  rw [select_flatMap]
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans n))
  intro sub hs
  rw [select_flatMap]
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((swaps_size ..).trans n))
  rintro ⟨j,_⟩ _
  rw [select_flatMap]
  let ts := R.terms sub
  let active (i : Fin ts.length) := owns id (ts.get i)
  have count : ((List.finRange ts.length).filter active).length ≤ d*(1+d*leftBudget d) := by
    have h := term_filter cut ls r sub id d ((subset_size hs).trans hr) hl nd
    have e := congrArg (fun l => (l.filter (owns id)).length) (List.map_get_finRange ts)
    change ((List.finRange ts.length).filter (owns id ∘ ts.get)).length ≤ _
    simpa only [List.filter_map,List.length_map] using e.le.trans h
  apply (sparse_flatMap _ _ active 48 (fun i _ => route_edges _ _) ?_).trans (Nat.mul_le_mul_right _ count)
  intro i _ hi
  suffices h : ((routeSwitches (R.route sub j i)).filter (fun sw => test sw.control)) = [] by
    change List.flatMap Switch.difference _ = []
    rw [h]; rfl
  apply List.filter_eq_nil_iff.mpr
  intro sw hsw htest
  obtain ⟨⟨w,hop⟩,hw,rfl⟩ := List.mem_map.mp hsw
  obtain ⟨⟨a,h⟩,ha,e⟩ := List.mem_map.mp hw
  cases e
  have mem := List.mem_zipIdx ha
  have hm : w ∈ ts.get i := mem.2.2 ▸ List.getElem_mem _
  have yes : active i = true := List.any_eq_true.mpr ⟨w,hm,by simpa using key w htest⟩
  simp_all

/-- A real inter-site edge crosses the current cut at a common literal. -/
def touches (cut : α → Bool) (l r : OldSite α) : Bool :=
  r.axes.any fun w => cut w && l.axes.contains w

theorem touches_iff (cut : α → Bool) (l r : OldSite α) :
    touches cut l r ↔ ∃ w ∈ r.axes, cut w = true ∧ w ∈ l.axes := by simp [touches]

omit [DecidableEq α] in
theorem same_id {xs : List (OldSite α)} (nd : (xs.map OldSite.id).Nodup)
    {s t : OldSite α} (hs : s ∈ xs) (ht : t ∈ xs) (eq : s.id = t.id) : s = t := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hs with es | ms <;> rcases List.mem_cons.mp ht with et | mt
    · exact es.trans et.symm
    · exact False.elim (off (List.mem_map.mpr ⟨_,mt,eq.symm.trans (congrArg OldSite.id es)⟩))
    · exact False.elim (off (List.mem_map.mpr ⟨_,ms,eq.trans (congrArg OldSite.id et)⟩))
    · exact ih tail ms mt

/-- Selected controls at a receiver have either its own name or the name of
one incident left site. This also holds for the read-only native Z label. -/
theorem switch_edge (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    {sw : Switch} (h : sw ∈ switches (right cut ls r)) :
    owner sw.control = r.id ∨ OldEdge cut ls r (owner sw.control) := by
  obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨j,_⟩,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨w,hop⟩,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨name,pos⟩,hm,eq⟩ := List.mem_map.mp hw
  cases eq
  have mem := List.mem_zipIdx hm
  have hw : w ∈ ((right cut ls r).terms s).get i := mem.2.2 ▸ List.getElem_mem _
  obtain ⟨_,owners,fromSite⟩ := predicate_origin cut ls r s i
  change owner w = r.id ∨ OldEdge cut ls r (owner w)
  rwa [owners _ hw]

def blockSwitches (cut : α → Bool) (ls rs : List (OldSite α)) :=
  rs.flatMap fun r => switches (right cut ls r)

/-- Local data needed on two banks by the block constructor. The graph
instantiation counts distinct monomial positions on the opposite side. -/
structure Interface (cut : α → Bool) (ls rs : List (OldSite α)) (d a : ℕ) : Prop where
  leftArity : ∀ s ∈ ls, s.axes.length ≤ d
  rightArity : ∀ r ∈ rs, r.axes.length ≤ d
  leftUnique : (ls.map OldSite.id).Nodup
  rightUnique : (rs.map OldSite.id).Nodup
  separate : ∀ s ∈ ls, ∀ r ∈ rs, s.id ≠ r.id
  forward : ∀ s ∈ ls, (rs.filter (touches cut s)).length ≤ a
  backward : ∀ r ∈ rs, (ls.filter (fun s => touches cut s r)).length ≤ a

theorem Interface.selected_left {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (s : OldSite α) (hs : s ∈ ls)
    (test : Wire → Bool) (key : ∀ w, test w → owner w = s.id) :
    (selected (blockSwitches cut ls rs) test).length ≤ a*switchConstant d := by
  unfold blockSwitches
  rw [select_flatMap]
  apply (sparse_flatMap rs _ (touches cut s) _ (fun r hr =>
    receiver_switches cut ls r s.id test key d I.leftArity (I.rightArity r hr) I.leftUnique) ?_).trans
    (Nat.mul_le_mul_right _ (I.forward s hs))
  intro r hr off
  unfold selected
  suffices ((switches (right cut ls r)).filter (fun sw => test sw.control)) = [] by rw [this]; rfl
  apply List.filter_eq_nil_iff.mpr
  intro sw hsw sel
  have h := switch_edge cut ls r hsw
  rw [key _ sel] at h
  rcases h with eq | ⟨t,ht,eq,w,hw,hcut,hw'⟩
  · exact I.separate s hs r hr eq
  · have same := same_id I.leftUnique ht hs eq
    subst t
    have on := (touches_iff cut s r).mpr ⟨w,hw,hcut,hw'⟩
    simp_all

theorem Interface.selected_right {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (s : OldSite α) (hs : s ∈ rs)
    (test : Wire → Bool) (key : ∀ w, test w → owner w = s.id) :
    (selected (blockSwitches cut ls rs) test).length ≤ switchConstant d := by
  unfold blockSwitches
  rw [select_flatMap]
  apply (sparse_flatMap rs _ (fun r => r.id == s.id) _ (fun r hr =>
    receiver_switches cut ls r s.id test key d I.leftArity (I.rightArity r hr) I.leftUnique) ?_).trans
    ((Nat.mul_le_mul_right _ (unique_filter rs I.rightUnique s.id)).trans (by simp))
  intro r _ off
  unfold selected
  suffices ((switches (right cut ls r)).filter (fun sw => test sw.control)) = [] by rw [this]; rfl
  apply List.filter_eq_nil_iff.mpr
  intro sw hsw sel
  have h := switch_edge cut ls r hsw
  rw [key _ sel] at h
  rcases h with eq | ⟨t,ht,eq,_⟩
  · simp [eq] at off
  · exact I.separate t ht s hs eq

end DepthReduction.Pairing
