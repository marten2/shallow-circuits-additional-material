module

public import DepthReduction.Efficient.MatchingGraphPhase
public import DepthReduction.NativeBlockBasis
public import DepthReduction.ProbeFamily

/-! # Distinct destinations in the physical default matching -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation

open Circuit Bank SiteCompiler PreparationGraph ProbeProgram
open OccurrenceGraph

variable {A : Type} [DecidableEq A]

private theorem tagged_nodup {I W K : Type*} (is : List I) (f : I → List W)
    (key : I → K) (tag : W → K) (keys : (is.map key).Nodup)
    (localNodup : ∀ i ∈ is, (f i).Nodup) (tagged : ∀ i ∈ is, ∀ w ∈ f i, tag w = key i) :
    (is.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨localNodup, ?_⟩
  rw [List.Nodup, List.pairwise_map] at keys
  apply List.Pairwise.imp_of_mem _ keys
  intro i j hi hj ne w hw hw'
  exact ne ((tagged i hi w hw).symm.trans (tagged j hj w hw'))

private theorem subset_keys (k : ℕ) : ((subsets k).map (List.map Fin.val)).Nodup :=
  ((List.nodup_finRange k).sublists.filter _).map (List.map_injective_iff.mpr Fin.val_injective)

private theorem bell_right_numbers (k : ℕ) (odd : Bool) :
    ((matching (2^k) odd false).map Prod.snd).Nodup := by
  cases k with
  | zero => simp [matching]
  | succ k =>
    rw [pow_succ', ← NativeBellMatching.generated_pairs, List.map_map]
    exact (List.nodup_finRange _).map (fun i j eq => congrArg Prod.fst
      ((NativeBellMatching.siteMatching (2^k) odd false).injective (Fin.ext eq)))

private def subsetTag : Wire → List ℕ
  | .early _ sub _ _ | .lateBell _ sub _ | .station _ sub .. | .probeExit _ sub .. => sub
  | _ => []

private def endpointTag : Wire → ℕ
  | .early _ _ j _ | .lateBell _ _ j => j
  | _ => 0

private theorem bell_destinations {k : ℕ} (bell : List (Fin k) → ℕ → Wire)
    (hsub : ∀ sub j, subsetTag (bell sub j) = sub.map Fin.val)
    (hend : ∀ sub j, endpointTag (bell sub j) = j) :
    ((bellEdges k bell).map Prod.snd).Nodup := by
  rw [bellEdges, List.map_flatMap]
  refine tagged_nodup _ _ (List.map Fin.val) subsetTag (subset_keys k) ?_ ?_
  · intro sub hs
    simp only [List.map_map, Function.comp_def]
    have eq : ((matching (2^k) (sub.length%2 == 1) false).map (fun a => bell sub a.2)) =
        (((matching (2^k) (sub.length%2 == 1) false).map Prod.snd).map (bell sub)) := by
      rw [List.map_map]; rfl
    rw [eq]
    exact (bell_right_numbers k _).map (fun _ _ h => by simpa only [hend] using congrArg endpointTag h)
  · intro sub _ w hw
    rw [List.map_map] at hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    exact hsub sub p.2

private def routeMarks (s : SiteId) (sub : List ℕ) (sw pred hops : ℕ) : List Wire :=
  (List.range hops).flatMap (fun h =>
    [false, true].flatMap (fun rail =>
      (List.range (hops+1)).map (fun path => Wire.station s sub sw pred h false rail path))) ++
  [Wire.probeExit s sub sw pred true hops]

private theorem route_destinations_eq (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) (p : Fin ((right c ls s).terms sub).length) :
    (routeDefault ((right c ls s).route sub sw p)).map Prod.snd =
      routeMarks s.id (sub.map Fin.val) sw p ((right c ls s).terms sub)[p].length := by
  unfold routeDefault Right.route routeMarks
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    List.length_map, List.length_zipIdx, List.flatMap_map]
  let l := ((right c ls s).terms sub)[p]
  let f := fun h => (hopEdges ((right c ls s).station sub sw p h) (l.length+1) false).map Prod.snd
  have eq : l.zipIdx.flatMap (fun a => f a.2) = (List.range l.length).flatMap f := by
    rw [← List.flatMap_map Prod.snd f l.zipIdx, List.zipIdx_map_snd, List.range_eq_range']
  change l.zipIdx.flatMap (fun a => f a.2) ++ _ = _
  rw [eq]
  simp [f, l, hopEdges, right, List.map_map, Function.comp_def]
  rfl

private theorem route_marks_owner (s : SiteId) (m : List ℕ) (sw pred hops : ℕ)
    {w : Wire} (h : w ∈ routeMarks s m sw pred hops) :
    Links.owner w = some ⟨s,m,sw,pred⟩ := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    rfl
  · have eq : w = Wire.probeExit s m sw pred true hops := List.mem_singleton.mp h
    subst w
    rfl

private def hopTag : Wire → Option ℕ
  | .station _ _ _ _ h .. => some h
  | _ => none

private theorem route_marks_nodup (s : SiteId) (m : List ℕ) (sw pred hops : ℕ) :
    (routeMarks s m sw pred hops).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨?_, by simp, ?_⟩
  · refine tagged_nodup _ _ some hopTag ((show (List.range hops).Nodup from List.nodup_range).map (Option.some_injective ℕ)) ?_ ?_
    · intro h hh
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro b hb
        exact (show (List.range (hops+1)).Nodup from List.nodup_range).map (fun _ _ eq => (Wire.station.inj eq).2.2.2.2.2.2.2)
      · refine List.pairwise_cons.mpr ⟨?_, by simp⟩
        intro r hr w hfalse htrue
        obtain rfl := List.mem_singleton.mp hr
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hfalse
        obtain ⟨j,_,h⟩ := List.mem_map.mp htrue
        cases h
    · intro h _ w hw
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hw
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
      rfl
  · intro w hw htail
    obtain ⟨h,_,hh⟩ := List.mem_flatMap.mp hw
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hh
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    have eq := List.mem_singleton.mp htail
    cases eq

private def destinations (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) :
    List Wire :=
  (List.finRange ((right c ls s).terms sub).length).flatMap fun (p : Fin ((right c ls s).terms sub).length) =>
    routeMarks s.id (sub.map Fin.val) sw p ((right c ls s).terms sub)[p].length

private theorem destinations_owner (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) {w : Wire} (h : w ∈ destinations c ls s sub sw) :
    ∃ p, Links.owner w = some ⟨s.id,sub.map Fin.val,sw,p⟩ := by
  obtain ⟨p, _, hw⟩ := List.mem_flatMap.mp h
  exact ⟨p, route_marks_owner _ _ _ _ _ hw⟩

private theorem destinations_nodup (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) :
    (destinations c ls s sub sw).Nodup := by
  refine tagged_nodup _ _ (fun p => some p.val) (fun w => (Links.owner w).map Links.Id.predicate)
    ((List.nodup_finRange _).map ((Option.some_injective ℕ).comp Fin.val_injective)) ?_ ?_
  · exact fun p _ => route_marks_nodup _ _ _ _ _
  · intro p _ w hw
    rw [route_marks_owner _ _ _ _ _ hw]
    rfl

private def probeDestinations (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A) : List Wire :=
  (subsets s.axes.length).flatMap fun sub =>
    (transpositions (2^s.axes.length) (sub.length%2 == 1)).flatMap fun sw =>
      destinations c ls s sub sw.1

private theorem probeDestinations_eq (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A) :
    (((routes (right c ls s)).flatMap routeDefault).map Prod.snd) = probeDestinations c ls s := by
  simp only [routes, probeDestinations, destinations, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap, route_destinations_eq]

private theorem probe_destinations_owner (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    {w : Wire} (h : w ∈ probeDestinations c ls s) :
    ∃ m a p, Links.owner w = some ⟨s.id,m,a,p⟩ := by
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨sw,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨p,h⟩ := destinations_owner c ls s sub sw.1 h
  exact ⟨sub.map Fin.val, sw.1, p, h⟩

private theorem transposition_keys (n : ℕ) (b : Bool) : ((transpositions n b).map Prod.fst).Nodup := by
  simpa only [transpositions, List.map_map, Function.comp_def, List.map_id'] using
    (show (List.range n).Nodup from List.nodup_range).filter (fun j => decide (j < SiteCompiler.A n b j))

private theorem probe_destinations_nodup (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A) :
    (probeDestinations c ls s).Nodup := by
  refine tagged_nodup _ _ (fun m => some (m.map Fin.val)) (fun w => (Links.owner w).map Links.Id.subset)
    (by simpa only [List.map_map, Function.comp_def] using (subset_keys s.axes.length).map (Option.some_injective (List ℕ))) ?_ ?_
  · intro sub _
    refine tagged_nodup _ _ (fun sw => some sw.1) (fun w => (Links.owner w).map Links.Id.swap)
      (by simpa only [List.map_map, Function.comp_def] using (transposition_keys (2^s.axes.length) (sub.length%2 == 1)).map (Option.some_injective ℕ)) ?_ ?_
    · exact fun p _ => destinations_nodup c ls s sub p.1
    · intro p _ w hw
      obtain ⟨_,e⟩ := destinations_owner c ls s sub p.1 hw
      rw [e]
      rfl
  · intro sub _ w hw
    obtain ⟨sw,_,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,e⟩ := destinations_owner c ls s sub sw.1 hw
    rw [e]
    rfl

private theorem right_bell_wire (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    {w : Wire} (h : w ∈ (bellEdges s.axes.length (right c ls s).bell).map Prod.snd) :
    ∃ m j, w = Wire.lateBell s.id m j := by
  rw [bellEdges, List.map_flatMap] at h
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp h
  rw [List.map_map] at h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact ⟨m.map Fin.val,e.2,rfl⟩

omit [DecidableEq A] in
private theorem left_bell_wire (s : OldSite A)
    {w : Wire} (h : w ∈ (bellEdges s.axes.length (left s none).bell).map Prod.snd) :
    ∃ m j, w = Wire.early s.id m j none := by
  rw [bellEdges, List.map_flatMap] at h
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp h
  rw [List.map_map] at h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact ⟨m.map Fin.val,e.2,rfl⟩

private def rightDestinations (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A) : List Wire :=
  (bellEdges s.axes.length (right c ls s).bell).map Prod.snd ++ probeDestinations c ls s

private theorem right_destinations_nodup (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A) :
    (rightDestinations c ls s).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨bell_destinations _ (fun _ _ => rfl) (fun _ _ => rfl), probe_destinations_nodup _ _ _, ?_⟩
  intro w hw hp
  obtain ⟨m,j,rfl⟩ := right_bell_wire c ls s hw
  obtain ⟨q,a,p,eq⟩ := probe_destinations_owner c ls s hp
  cases eq

private theorem right_destination_site (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    {w : Wire} (h : w ∈ rightDestinations c ls s) :
    owner w = s.id := by
  rcases List.mem_append.mp h with hb | hp
  · obtain ⟨m,j,rfl⟩ := right_bell_wire c ls s hb
    rfl
  · obtain ⟨m,sw,p,eq⟩ := probe_destinations_owner c ls s hp
    cases w <;> simp_all [Links.owner, owner]

/-- Each second matching endpoint is used once, even when paths share
literal values or have the same control word. -/
theorem default_second_nodup (c : A → Bool) (ls rs : List (OldSite A))
    (hl : (ls.map OldSite.id).Nodup) (hr : (rs.map OldSite.id).Nodup) :
    ((defaultEdges c ls rs).map Prod.snd).Nodup := by
  have rightEq (s : OldSite A) :
      (bellEdges s.axes.length (right c ls s).bell ++ (routes (right c ls s)).flatMap routeDefault).map Prod.snd =
        rightDestinations c ls s := by rw [List.map_append, probeDestinations_eq, rightDestinations]
  simp only [defaultEdges, List.map_append, List.map_flatMap, rightEq]
  apply List.nodup_append'.mpr
  refine ⟨?_, ?_, ?_⟩
  · refine tagged_nodup _ _ OldSite.id owner hl ?_ ?_
    · exact fun _ _ => bell_destinations _ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro s _ w hw
      obtain ⟨m,j,rfl⟩ := left_bell_wire s hw
      rfl
  · exact tagged_nodup _ (rightDestinations c ls) OldSite.id owner hr
      (fun s _ => right_destinations_nodup c ls s)
      (fun s _ _ h => right_destination_site c ls s h)
  · intro w hw hw'
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨m,j,rfl⟩ := left_bell_wire s h
    obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hw'
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,k,eq⟩ := right_bell_wire c ls r h
      cases eq
    · obtain ⟨a,b,d,eq⟩ := probe_destinations_owner c ls r h
      cases eq

private def firstSide : Wire → Bool
  | .early _ _ j _ | .lateBell _ _ j => !(j % 2 == 1)
  | .station _ _ _ _ _ b _ _ => b
  | .probeExit _ _ _ _ b _ => !b
  | _ => false

private theorem bell_sides {k : ℕ} (bell : List (Fin k) → ℕ → Wire)
    (side : ∀ sub j, firstSide (bell sub j) = !(j % 2 == 1))
    {e : Wire × Wire} (h : e ∈ bellEdges k bell) :
    firstSide e.1 = true ∧ firstSide e.2 = false := by
  obtain ⟨sub,hsub,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨edge,hm,rfl⟩ := List.mem_map.mp hs
  cases k with
  | zero => simp [subsets] at hsub
  | succ k =>
    rw [pow_succ'] at hm
    have sides := BlockBasis.matched_ports hm
    simp [side, sides.1, sides.2]

private theorem route_sides (c : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) (p : Fin ((right c ls s).terms sub).length)
    {e : Wire × Wire} (h : e ∈ routeDefault ((right c ls s).route sub sw p)) :
    firstSide e.1 = true ∧ firstSide e.2 = false := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨hop, hh, eh⟩ := List.mem_flatMap.mp h
    obtain ⟨loc,_,rfl⟩ := List.mem_map.mp hh
    obtain ⟨rail, _, eh⟩ := List.mem_flatMap.mp eh
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp eh
    exact ⟨rfl,rfl⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,rfl⟩

private theorem default_edge_sides (c : A → Bool) (ls rs : List (OldSite A))
    {e : Wire × Wire} (h : e ∈ defaultEdges c ls rs) :
    firstSide e.1 = true ∧ firstSide e.2 = false := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    exact bell_sides _ (fun _ _ => rfl) hs
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hs with hs | hs
    · exact bell_sides _ (fun _ _ => rfl) hs
    · obtain ⟨route,hr,he⟩ := List.mem_flatMap.mp hs
      obtain ⟨sub,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨sw,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
      exact route_sides c ls s sub sw.1 p he

theorem default_first_ne_second (c : A → Bool) (ls rs : List (OldSite A))
    (i j : Fin (defaultEdges c ls rs).length) :
    first (blockSwitches c ls rs) (defaultEdges c ls rs) (readouts c ls rs) i ≠
      second (blockSwitches c ls rs) (defaultEdges c ls rs) (readouts c ls rs) j := by
  intro eq
  have shape := congrArg (fun w => firstSide (paperName c ls rs w)) eq
  change firstSide (name _ _ _ (place _ _ _ (PreparationGraph.first _ i))) =
    firstSide (name _ _ _ (place _ _ _ (PreparationGraph.second _ j))) at shape
  rw [name_place, name_place] at shape
  have lhs := (default_edge_sides c ls rs ((defaultEdges c ls rs).get_mem i)).1
  have rhs := (default_edge_sides c ls rs ((defaultEdges c ls rs).get_mem j)).2
  exact Bool.noConfusion (lhs.symm.trans (shape.trans rhs))

theorem default_second_injective (c : A → Bool) (ls rs : List (OldSite A))
    (hl : (ls.map OldSite.id).Nodup) (hr : (rs.map OldSite.id).Nodup) :
    Function.Injective (second (blockSwitches c ls rs) (defaultEdges c ls rs) (readouts c ls rs)) := by
  intro i j eq
  have shape := congrArg (paperName c ls rs) eq
  change name _ _ _ (place _ _ _ (PreparationGraph.second _ i)) =
    name _ _ _ (place _ _ _ (PreparationGraph.second _ j)) at shape
  rw [name_place, name_place] at shape
  have inj := List.nodup_iff_injective_get.mp (default_second_nodup c ls rs hl hr)
  let cast : Fin (defaultEdges c ls rs).length → Fin ((defaultEdges c ls rs).map Prod.snd).length :=
    fun k => ⟨k.val, by simpa only [List.length_map] using k.isLt⟩
  have h : ((defaultEdges c ls rs).map Prod.snd).get (cast i) =
      ((defaultEdges c ls rs).map Prod.snd).get (cast j) := by
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map]
    exact shape
  exact Fin.ext (congrArg (fun k : Fin ((defaultEdges c ls rs).map Prod.snd).length => k.val) (inj h))

end DepthReduction.Pairing.Preparation
