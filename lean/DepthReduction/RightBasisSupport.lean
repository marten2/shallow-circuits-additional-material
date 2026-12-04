module

public import DepthReduction.RightSignReadout
public import DepthReduction.SiteProbeProduct

/-! # Support of the right-site one-sided Bell basis layer

Every selected bit on a right fiber is a registered odd one-hot endpoint.
This includes the register complement left over after all explicit probe
ports have been embedded into the physical site.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Bank Circuit SiteCompiler Shear ProbeProgram
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

private def Class (w : Wire) := (∃ s ∈ ls, owner w = s.id) ∨ BlockBasis.select false w = false ∨
    ∃ i : Fin rs.length, ∃ t, signWire (rs.get i) false t = w

private theorem early (e : Early (blockSwitches cut ls rs)) : Class ls rs e.val := by
  obtain ⟨sw,hs,hTap⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
  obtain ⟨r,_,hh⟩ := List.mem_flatMap.mp hs
  obtain ⟨sub,_,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨sw,_,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨idx,_,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨⟨w,hop⟩,hz,rfl⟩ := List.mem_map.mp hh
  obtain ⟨⟨u,k⟩,hu,eq⟩ := List.mem_map.mp hz; cases eq
  have lit := List.fst_mem_of_mem_zipIdx hu
  let R := right cut ls r
  let term := (R.terms sub).get idx
  change w ∈ term at lit
  have present : term ∈ R.terms sub := List.get_mem ..
  obtain ⟨axis,_,ct⟩ := List.mem_flatMap.mp present
  rcases inherited_origin cut ls r axis term ct with own|⟨⟨s,hs,key,_⟩,_,whereFrom⟩
  · rw [own] at lit; obtain rfl := List.mem_singleton.mp lit; cases hTap
  · have p := whereFrom w lit
    have src := p.owner_eq
    have ownerTap {a z : Wire} (hh : tap a = some z) : owner z = owner a := by
      cases a <;> simp [tap] at hh <;> subst z <;> rfl
    exact Or.inl ⟨s,hs,(ownerTap hTap).trans (src.trans key.symm)⟩

private theorem passive (id : Links.Id) (k : ℕ) (p : Links.Space k) :
    BlockBasis.select false (Links.name id k p) = false := by
  have h := Links.owner_name id k p
  generalize Links.name id k p = w at h ⊢
  cases w <;> simp_all [Links.owner,BlockBasis.select]
  rename_i incoming rail path; cases incoming <;> rfl

private theorem late (q : Late (blockSwitches cut ls rs)) : Class ls rs q.val := by
  obtain ⟨sw,hs,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp q.property)
  obtain ⟨ab,he,hw⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,_,hsw⟩ := List.mem_flatMap.mp hs
  obtain ⟨sub,_,hsub⟩ := List.mem_flatMap.mp hsw
  obtain ⟨ij,_,hij⟩ := List.mem_flatMap.mp hsub
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hij
  obtain ⟨⟨v,hop⟩,hh,rfl⟩ := List.mem_map.mp hi
  obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hh; cases eq
  obtain ⟨rail,_,pair⟩ := List.mem_flatMap.mp he
  obtain ⟨p,_,eq⟩ := List.mem_flatMap.mp pair
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq hw
  rcases eq with rfl|rfl <;> rcases hw with hw|hw <;> rw [hw] <;> exact Or.inr (Or.inl rfl)

private theorem readout (w : Wire) (hw : w ∈ readouts cut ls rs) : Class ls rs w := by
  rcases List.mem_append.mp (List.mem_toFinset.mp hw) with localNames|routes
  · rcases List.mem_append.mp localNames with left|right
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp left
      rcases List.mem_append.mp h with exit|hot
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp exit; exact Or.inl ⟨s,hs,rfl⟩
      · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp hot
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨s,hs,rfl⟩
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp right
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact Or.inr (Or.inl rfl)
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp routes
    obtain ⟨s,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨sub,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨ij,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨rail,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact Or.inr (Or.inl rfl)

private theorem standard (w : Wire) (hw : w ∈ PreparationGraph.names (defaultEdges cut ls rs)) : Class ls rs w := by
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases List.mem_append.mp he with l|r
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
    obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    rcases hw with rfl|rfl <;> exact Or.inl ⟨s,hs,rfl⟩
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    rcases List.mem_append.mp h with h|h
    · obtain ⟨sub,used,h⟩ := List.mem_flatMap.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      let s := rs.get i
      have lo : 2*u < 2^s.axes.length := by have h : u < (2^s.axes.length)/2 := List.mem_range.mp hu; omega
      have hi : SiteCompiler.B (2^s.axes.length) (2*u) < 2^s.axes.length := Nat.mod_lt _ (by positivity)
      obtain ⟨m,em⟩ := (emittedMaskEquiv s.axes.length).surjective ⟨sub,used⟩
      have mm := congrArg Subtype.val em
      change maskPositions s.axes.length m.val = sub at mm
      rcases hw with rfl|rfl
      · exact Or.inr (Or.inr ⟨i,.inr (m,⟨2*u,lo⟩),by change Wire.lateBell _ ((maskPositions _ m.val).map _) _ = _; rw [mm]; rfl⟩)
      · exact Or.inr (Or.inr ⟨i,.inr (m,⟨_,hi⟩),by change Wire.lateBell _ ((maskPositions _ m.val).map _) _ = _; rw [mm]; rfl⟩)
    · obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp h
      obtain ⟨sub,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨ij,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have named := RoutePath.route_edges_named cut ls (rs.get i) sub ij.1 t (fun _ => false) e he
      rcases hw with rfl|rfl
      · obtain ⟨q,hm⟩ := named.1; rw [←hm]; exact Or.inr (Or.inl (passive ..))
      · obtain ⟨q,hm⟩ := named.2; rw [←hm]; exact Or.inr (Or.inl (passive ..))

private theorem classify (q : PaperRaw cut ls rs) : Class ls rs (paperName cut ls rs q) := by
  rcases q with (l|z)|e
  · exact late cut ls rs l
  · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp z.property).1 with h|h
    · exact standard cut ls rs _ h
    · exact readout cut ls rs _ h
  · exact early cut ls rs e

/-- Every Hadamard of the post-copy basis change on this fiber belongs to
its sign-sector embedding. In particular all route ports and all unlisted
spectators are fixed by that layer. -/
theorem basis_selected (uniq : ((ls++rs).map OldSite.id).Nodup) (i : Fin rs.length) (q : Ports cut ls rs i)
    (on : q.val ∈ BlockBasis.ports cut ls rs false) : q ∈ Set.range (signPorts cut ls rs (.inr i)) := by
  have hit := (BlockBasis.mem_ports cut ls rs false q.val).1 on
  rcases classify cut ls rs q.val with ⟨s,hs,h⟩|off|⟨j,t,eq⟩
  · obtain ⟨j,rfl⟩ := List.get_of_mem hs
    have contra : (.inr i : Index ls rs) = .inl j := site_unique ls rs uniq (q.property.symm.trans h)
    cases contra
  · rw [off] at hit; exact Bool.noConfusion hit
  · have own : owner (signWire (rs.get j) false t) = (rs.get j).id := by rcases t with d|⟨m,p⟩ <;> rfl
    have same : (.inr j : Index ls rs) = .inr i := site_unique ls rs uniq (own.symm.trans ((congrArg owner eq).trans q.property))
    cases Sum.inr.inj same
    exact ⟨t,Subtype.ext (raw_injective cut ls rs ((signPorts_name cut ls rs (.inr i) t).trans eq))⟩

end DepthReduction.Pairing.Preparation.SiteReadout.Right
