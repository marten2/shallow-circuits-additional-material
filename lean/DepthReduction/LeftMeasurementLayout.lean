module

public import DepthReduction.SiteMeasurementPorts

/-! # Exhaustive port layout at a left sign site

Every left-owned raw entry is either a physical data exit or a one-hot
endpoint. In particular a switched early endpoint extracted from a
polynomial has an actual emitted nonempty mask and an in-range position.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout
open Bank Circuit Junction SiteCompiler Shear
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

def Known (ls rs : List (OldSite A)) (w : Wire) :=
  (∃ i : Fin ls.length, ∃ x, signWire (ls.get i) true x = w) ∨ (∃ s ∈ rs, owner w = s.id)

omit [DecidableEq A] in
private theorem readExit (s : OldSite A) (hs : s ∈ ls) (i : Fin s.axes.length) :
    Known ls rs (.dataExit s.id i none) := by
  obtain ⟨j,rfl⟩ := List.get_of_mem hs
  exact Or.inl ⟨j,.inl i,rfl⟩

omit [DecidableEq A] in
private theorem readHot (s : OldSite A) (hs : s ∈ ls) (sub : List (Fin s.axes.length))
    (used : sub ∈ subsets s.axes.length) (j : ℕ) (bound : j < 2^s.axes.length) :
    Known ls rs (.early s.id (sub.map Fin.val) j none) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hs
  let eq := emittedMaskEquiv (ls.get i).axes.length
  obtain ⟨m,h⟩ := eq.surjective ⟨sub,used⟩
  have same : maskPositions _ m.val = sub := congrArg Subtype.val h
  refine Or.inl ⟨i,.inr (m,⟨j,bound⟩),?_⟩
  change Wire.early _ ((maskPositions _ m.val).map Fin.val) _ _ = _
  rw [same]

private theorem bounds (n : ℕ) (hn : 0 < n) (odd fire : Bool) {e : ℕ × ℕ}
    (h : e ∈ matching n odd fire) : e.1 < n ∧ e.2 < n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  refine ⟨?_,?_⟩
  · have := List.mem_range.mp hi; change 2*i < n; omega
  · cases fire <;> exact Nat.mod_lt _ hn

private theorem read_early (e : Early (blockSwitches cut ls rs)) : Known ls rs e.val := by
  let P := fun w : Wire => ∀ z, tap w = some z → Known ls rs z
  obtain ⟨sw,hs,hTap⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
  obtain ⟨r,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨sub,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨ij,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨idx,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨w,hop⟩,hm,rfl⟩ := List.mem_map.mp hs
  obtain ⟨⟨u,k⟩,hu,eq⟩ := List.mem_map.mp hm; cases eq
  have lit := List.fst_mem_of_mem_zipIdx hu
  let R := right cut ls r
  let term := (R.terms sub).get idx
  change w ∈ term at lit
  have h : term ∈ R.terms sub := List.get_mem ..
  obtain ⟨axis,_,ct⟩ := List.mem_flatMap.mp h
  have clear (w : Wire) (h : tap w = none) : P w := by intro z e; rw [h] at e; cases e
  have valid : From P (inherited cut ls r axis) := by
    apply from_add (from_lit (clear _ rfl))
    apply from_rows; intro pp hp
    obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    apply from_add (from_add (from_lit (clear _ rfl)) (from_lit ?_))
    · apply from_rows; intro mask hmask
      have emitted := (List.mem_filter.mp hmask).1
      have graph (fire : Bool) : From P (graphPhase (matching (2^s.axes.length) (mask.length%2==1) fire)
          ((left s (some r.id)).bell mask)) := by
        simp only [graphPhase,quadratic,List.map_map]
        apply from_rows; intro e he
        have bound := bounds _ (by positivity) _ _ he
        have ok (j : ℕ) (hj : j < 2^s.axes.length) : P ((left s (some r.id)).bell mask j) := by
          intro z h
          exact Option.some.inj h ▸ readHot ls rs s hs mask emitted j hj
        exact from_mul (from_lit (ok _ bound.1)) (from_lit (ok _ bound.2))
      apply from_add (graph false) (from_mul _ (from_add (graph false) (graph true)))
      apply from_rows; intro j _; exact from_lit (clear _ rfl)
    · intro z h; exact Option.some.inj h ▸ readExit ls rs s hs i
  exact (valid term ct).2 w lit _ hTap

private theorem readouts_ok (w : Wire) (h : w ∈ readouts cut ls rs) : Known ls rs w := by
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with data|routes
  · rcases List.mem_append.mp data with l|r
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
      rcases List.mem_append.mp h with axis|hot
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp axis
        obtain ⟨t,_,hit⟩ := List.mem_flatMap.mp hi
        obtain rfl := List.mem_singleton.mp hit
        exact readExit ls rs s hs t
      · obtain ⟨sub,used,h⟩ := List.mem_flatMap.mp hot
        obtain ⟨j,hi,rfl⟩ := List.mem_map.mp h
        exact readHot ls rs s hs sub used j (List.mem_range.mp hi)
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨s,hs,rfl⟩
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp routes
    obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨sub,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨ij,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨rail,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨s,hs,rfl⟩

private theorem default_ok (w : Wire) (h : w ∈ PreparationGraph.names (defaultEdges cut ls rs)) : Known ls rs w := by
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases List.mem_append.mp he with l|r
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
    obtain ⟨sub,used,h⟩ := List.mem_flatMap.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have bound := bounds _ (by positivity) _ _ hp
    rcases hw with rfl|rfl
    · exact readHot ls rs s hs sub used _ bound.1
    · exact readHot ls rs s hs sub used _ bound.2
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r
    have two : owner e.1 = s.id ∧ owner e.2 = s.id := by
      rcases List.mem_append.mp h with hot|route
      · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp hot
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp h; exact ⟨rfl,rfl⟩
      obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp route
      obtain ⟨sub,_,hh⟩ := List.mem_flatMap.mp hr
      obtain ⟨ij,_,hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
      rcases List.mem_append.mp he with h|ex
      · obtain ⟨⟨v,k⟩,hh,h⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hh; cases eq
        obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact ⟨rfl,rfl⟩
      · obtain rfl := List.mem_singleton.mp ex; exact ⟨rfl,rfl⟩
    exact Or.inr ⟨s,hs,hw.elim (fun h => h ▸ two.1) (fun h => h ▸ two.2)⟩

theorem known_raw (q : PaperRaw cut ls rs) : Known ls rs (paperName cut ls rs q) := by
  rcases q with (l|z)|e
  · exact Or.inr (late_origin cut ls rs l).2
  · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp z.property).1 with h|h
    · exact default_ok cut ls rs _ h
    · exact readouts_ok cut ls rs _ h
  · exact read_early cut ls rs e

/-- There are no additional hidden coordinates inside a left site's physical
readout. The wire map for its exit axes and all live masks is bijective. -/
noncomputable def leftLayout (unique : ((ls++rs).map OldSite.id).Nodup) (i : Fin ls.length) :
    SignPorts (ls.get i).axes.length ≃ Fiber cut ls rs (.inl i) := by
  apply Equiv.ofBijective (signPorts cut ls rs (.inl i))
  refine ⟨(signPorts cut ls rs (.inl i)).injective,?_⟩
  intro q
  have own : ∀ (s : OldSite A) (x : SignPorts s.axes.length), owner (signWire s true x) = s.id := by
    rintro s (j|⟨m,p⟩) <;> rfl
  rcases known_raw cut ls rs q.val with ⟨j,x,h⟩|⟨s,hs,h⟩
  · have ji : (Sum.inl j : Index ls rs) = .inl i :=
      site_unique ls rs unique ((own _ x).symm.trans ((congrArg owner h).trans q.property))
    cases Sum.inl.inj ji
    exact ⟨x,Subtype.ext (raw_injective cut ls rs ((signPorts_name cut ls rs (.inl i) x).trans h))⟩
  · obtain ⟨j,rfl⟩ := List.get_of_mem hs
    have bad : (Sum.inl i : Index ls rs) = .inr j := site_unique ls rs unique (q.property.symm.trans h)
    cases bad

end DepthReduction.Pairing.Preparation.SiteReadout
