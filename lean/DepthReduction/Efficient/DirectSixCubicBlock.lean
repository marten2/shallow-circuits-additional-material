module

public import DepthReduction.Efficient.DirectCubicPlacement
public import DepthReduction.Efficient.PreparationGraph

/-! # Cubic write on the optimized six-qubit matching graph -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Pairing Pairing.Preparation Pairing.Shear Pivots SiteCompiler ProbeProgram

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- Use exactly the controlled edges emitted by the optimized rewrite. -/
def sixSwitches := rs.flatMap fun r => switchedEdges (probeEdges r (right cut ls r))

/-- A job contributes both rails at each of its three readout positions,
including ports with no incident fixed edge and no present selector. -/
def sixProbeRecords : List Wire :=
  rs.flatMap fun r =>
    (subsets r.axes.length).flatMap fun sub =>
      (transpositions (2^r.axes.length) (sub.length % 2 == 1)).flatMap fun sw =>
        (List.finRange ((right cut ls r).terms sub).length).flatMap fun (j : Fin ((right cut ls r).terms sub).length) =>
          let p := path r.id (sub.map Fin.val) sw.1 j
          [p.e false, p.e true, p.f false, p.f true, p.s false, p.s true]

def sixReadouts : Finset Wire := readouts cut ls rs ∪ (sixProbeRecords cut ls rs).toFinset

abbrev SixRaw := Raw (sixSwitches cut ls rs) (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)

abbrev sixName := name (sixSwitches cut ls rs) (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)

/-- Route the same names to their receivers as the numbered pairing
compiler, now using the six-qubit raw register. -/
abbrev SixPort := (q : SixRaw cut ls rs) × Fin (recipients cut ls rs (sixName cut ls rs q)).length

def sixPortName (p : SixPort cut ls rs) : Wire :=
  toDestination (sixName cut ls rs p.1) ((recipients cut ls rs (sixName cut ls rs p.1)).get p.2)

abbrev SixWork := Work (sixSwitches cut ls rs) (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)

abbrev SixBlockWire := (SixRaw cut ls rs ⊕ SixPort cut ls rs) ⊕ SixWork cut ls rs

private def ProbeExit (w : Wire) : Prop := match w with
  | .probeExit .. => True
  | _ => False

private theorem exit_destination {w : Wire} (h : ProbeExit w) : destination w = none := by
  cases w <;> simp_all [ProbeExit, destination]

private theorem generated_edge_shape (r : OldSite A) {c : Option Wire} {e : Wire × Wire}
    (he : (c,e) ∈ probeEdges r (right cut ls r)) :
    (∀ w ∈ [e.1,e.2], ProbeExit w ∧ owner w = r.id) ∧
      ∀ w, c = some w → ∃ s ∈ ls ++ [r], owner w = s.id := by
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨sw,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  let t := ((right cut ls r).terms sub).get j
  let p := path r.id (sub.map Fin.val) sw.1 j
  have source (w : Wire) (hw : w ∈ t) : ∃ s ∈ ls ++ [r], owner w = s.id := by
    obtain ⟨_,owners,side⟩ := predicate_origin cut ls r sub j
    rcases side with yes | ⟨s,hs,hs',_⟩
    · exact ⟨r,List.mem_append_right _ (List.mem_singleton_self _),(owners _ hw).trans yes⟩
    · exact ⟨s,List.mem_append_left _ hs,(owners _ hw).trans hs'.symm⟩
  change (c,e) ∈ p.edges t at h
  simp only [Probe.edges, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h <;> cases h
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | (intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw;
       rcases hw with rfl|rfl <;> exact ⟨trivial,rfl⟩)
    | (intro w eq; exact source w (List.mem_of_getElem? eq))
    | (intro w eq; cases eq)

private theorem six_switch_shape {s : Switch} (h : s ∈ sixSwitches cut ls rs) :
    (∀ e ∈ s.difference, ∀ w ∈ [e.1,e.2], ProbeExit w ∧ ∃ r ∈ rs, owner w = r.id) ∧
      ∃ r ∈ ls ++ rs, owner s.control = r.id := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨c,e⟩,he,eq⟩ := List.mem_filterMap.mp hs
  cases c with
  | none => cases eq
  | some c =>
    have shape := generated_edge_shape cut ls r he
    obtain rfl : (⟨c,[e]⟩ : Switch) = s := Option.some.inj eq
    refine ⟨?_, ?_⟩
    · intro f hf w hw
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨(shape.1 w hw).1,r,hr,(shape.1 w hw).2⟩
    · obtain ⟨s,hs,hs'⟩ := shape.2 c rfl
      rcases List.mem_append.mp hs with ht | ht
      · exact ⟨s,List.mem_append_left _ ht,hs'⟩
      · have hit := List.mem_singleton.mp ht
        subst s
        exact ⟨r,List.mem_append_right _ hr,hs'⟩

private theorem six_late_shape (w : Late (sixSwitches cut ls rs)) :
    ProbeExit w.val ∧ ∃ r ∈ rs, owner w.val = r.id := by
  obtain ⟨s,hs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp hw
  exact (six_switch_shape cut ls rs hs).1 e he w.val hw

private theorem six_early_shape (w : Early (sixSwitches cut ls rs)) :
    ¬ ProbeExit w.val ∧ destination w.val = none ∧ ∃ r ∈ ls ++ rs, owner w.val = r.id := by
  obtain ⟨s,hs,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp w.property)
  obtain ⟨r,hr,e⟩ := (six_switch_shape cut ls rs hs).2
  generalize s.control = v at eq e
  cases v <;> simp [tap] at eq
  all_goals rw [← eq]; exact ⟨by simp [ProbeExit],rfl,r,hr,e⟩

private theorem six_ambient_shape {w : Wire} (h : w ∈ sixReadouts cut ls rs) :
    destination w = none ∧ ∃ r ∈ ls ++ rs, owner w = r.id := by
  rcases Finset.mem_union.mp h with paper|six
  · obtain ⟨q,hq⟩ := has_readout cut ls rs paper
    rw [← hq]
    exact ⟨raw_local cut ls rs q, name_owner cut ls rs (.inl q)⟩
  · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp six)
    obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨sw,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,r,List.mem_append_right _ hr,rfl⟩

private theorem six_fixed_shape {w : Wire} (h : w ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs)) :
    destination w = none ∧ ∃ r ∈ ls ++ rs, owner w = r.id := by
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  rcases List.mem_append.mp he with left|rightEdge
  · obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp left
    obtain ⟨sub,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    rcases List.mem_pair.mp hw with rfl | rfl <;> exact ⟨rfl,r,List.mem_append_left _ hr,rfl⟩
  · obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp rightEdge
    rcases List.mem_append.mp he with bell|graph
    · obtain ⟨sub,_,he⟩ := List.mem_flatMap.mp bell
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      rcases List.mem_pair.mp hw with rfl | rfl <;> exact ⟨rfl,r,List.mem_append_right _ hr,rfl⟩
    · obtain ⟨⟨c,edge⟩,hm,eq⟩ := List.mem_filterMap.mp graph
      cases c with
      | none =>
        obtain rfl := Option.some.inj eq
        have z := (generated_edge_shape cut ls r hm).1 w hw
        exact ⟨exit_destination z.1,r,List.mem_append_right _ hr,z.2⟩
      | some c => cases eq

/-- The optimized raw register uses only the two old banks' canonical names. -/
theorem six_raw_local (q : SixRaw cut ls rs) :
    destination (sixName cut ls rs q) = none ∧ ∃ r ∈ ls ++ rs, owner (sixName cut ls rs q) = r.id := by
  rcases q with (l|z)|e
  · have ⟨probe,r,hr,eq⟩ := six_late_shape cut ls rs l
    exact ⟨exit_destination probe,r,List.mem_append_right _ hr,eq⟩
  · have h := (Finset.mem_sdiff.mp z.property).1
    exact (Finset.mem_union.mp h).elim (six_fixed_shape cut ls rs) (six_ambient_shape cut ls rs)
  · exact (six_early_shape cut ls rs e).2

theorem six_raw_injective : Function.Injective (sixName cut ls rs) := by
  have le (l : Late (sixSwitches cut ls rs)) (e : Early (sixSwitches cut ls rs)) : l.val ≠ e.val := by
    intro eq
    exact (six_early_shape cut ls rs e).1 (eq ▸ (six_late_shape cut ls rs l).1)
  have ez (e : Early (sixSwitches cut ls rs)) (z : Extra (sixSwitches cut ls rs)
      (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)) : e.val ≠ z.val := by
    intro eq
    exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_union_left _ (eq ▸ e.property))
  have lz (l : Late (sixSwitches cut ls rs)) (z : Extra (sixSwitches cut ls rs)
      (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)) : l.val ≠ z.val := by
    intro eq
    exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_union_right _ (eq ▸ l.property))
  rintro ((l|z)|e) ((l'|z')|e') h
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
  · exact (lz l z' h).elim
  · exact (le l e' h).elim
  · exact (lz l' z h.symm).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
  · exact (ez e' z h.symm).elim
  · exact (le l' e h.symm).elim
  · exact (ez e z' h).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem six_recipients_nodup (hl : (ls.map OldSite.id).Nodup) (hr : (rs.map OldSite.id).Nodup)
    (w : Wire) : (recipients cut ls rs w).Nodup := by
  have nd (s : OldSite A) : (slotReceivers cut s rs).Nodup :=
    hr.sublist (List.filter_sublist.map _)
  have single (id : SiteId) :
      ((ls.filter fun s => s.id == id).flatMap fun s => slotReceivers cut s rs).Nodup := by
    have size := unique_filter ls hl id
    generalize (ls.filter fun s => s.id == id) = xs at size ⊢
    cases xs with
    | nil => simp
    | cons s xs =>
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using size)
      simpa [empty] using nd s
  cases w <;> simp only [recipients,List.nodup_nil]
  all_goals rename_i dst; cases dst <;> first | exact single _ | exact List.nodup_nil

/-- Genuine six-qubit readout names and receiving Fourier copies are distinct. -/
theorem six_names_injective (hl : (ls.map OldSite.id).Nodup) (hr : (rs.map OldSite.id).Nodup) :
    Function.Injective (Sum.elim (sixName cut ls rs) (sixPortName cut ls rs)) := by
  have apart (q : SixRaw cut ls rs) (p : SixPort cut ls rs) : sixName cut ls rs q ≠ sixPortName cut ls rs p := by
    intro eq
    have h := congrArg destination eq
    rw [(six_raw_local cut ls rs q).1] at h
    unfold sixPortName at h
    rw [(port_specs cut ls rs (sixName cut ls rs p.1) p.2).2] at h
    cases h
  rintro (q|p) (q'|p') h
  · exact congrArg Sum.inl (six_raw_injective cut ls rs h)
  · exact (apart q p' h).elim
  · exact (apart q' p h.symm).elim
  · obtain ⟨p,i⟩ := p
    obtain ⟨q,j⟩ := p'
    let nm := sixName cut ls rs
    have hi := port_specs cut ls rs (nm p) i
    have hj := port_specs cut ls rs (nm q) j
    obtain rfl : p = q := six_raw_injective cut ls rs (Option.some.inj
      (hi.1.symm.trans ((congrArg tap h).trans hj.1)))
    have eq := Option.some.inj (hi.2.symm.trans ((congrArg destination h).trans hj.2))
    have same := (List.nodup_iff_injective_get.mp (six_recipients_nodup cut ls rs hl hr (nm p))) eq
    cases same
    rfl

theorem six_names_owner (q : SixRaw cut ls rs ⊕ SixPort cut ls rs) :
    ∃ r ∈ ls ++ rs, owner (Sum.elim (sixName cut ls rs) (sixPortName cut ls rs) q) = r.id := by
  cases q with
  | inl q => exact (six_raw_local cut ls rs q).2
  | inr p =>
    obtain ⟨r,hr,h⟩ := (six_raw_local cut ls rs p.1).2
    have same (w : Wire) (j : SiteId) : owner (toDestination w j) = owner w := by cases w <;> rfl
    exact ⟨r,hr,(same _ _).trans h⟩

private theorem probe_edge_records (r : OldSite A) (hr : r ∈ rs) {c : Option Wire} {e : Wire × Wire}
    (he : (c,e) ∈ probeEdges r (right cut ls r)) {w : Wire} (hw : w ∈ [e.1,e.2]) :
    w ∈ sixProbeRecords cut ls rs := by
  obtain ⟨sub,hs,h⟩ := List.mem_flatMap.mp he
  obtain ⟨sw,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_flatMap.mpr ⟨sub,hs,List.mem_flatMap.mpr ⟨sw,hm,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩⟩⟩
  simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> cases h <;>
    rcases List.mem_pair.mp hw with rfl|rfl <;> simp

/-- Every new switch uses a literal occurrence also present in the routed
compiler's switch family. The optimized and routed shear thus use the
same canonical control names, although their graph edges differ. -/
theorem six_switch_control_origin {s : Switch} (h : s ∈ sixSwitches cut ls rs) :
    ∃ t ∈ blockSwitches cut ls rs, t.control = s.control := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨c,e⟩,he,eq⟩ := List.mem_filterMap.mp hs
  cases c with
  | none => cases eq
  | some c =>
    obtain ⟨sub,hsub,he⟩ := List.mem_flatMap.mp he
    obtain ⟨sw,hsw,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    let site := right cut ls r
    let t := (site.terms sub).get j
    have occurrence : c ∈ t := by
      change (some c,e) ∈ (path r.id (sub.map Fin.val) sw.1 j).edges t at he
      simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
      rcases he with h|h|h|h|h
      · exact List.mem_of_getElem? h.1.symm
      · cases h.1
      · exact List.mem_of_getElem? h.1.symm
      · cases h.1
      · exact List.mem_of_getElem? h.1.symm
    have search : ∃ n, (c,n) ∈ t.zipIdx := by
      obtain ⟨n,hn⟩ := List.get_of_mem occurrence
      refine ⟨n.val,List.mem_zipIdx_iff_getElem?.mpr ?_⟩
      rw [List.getElem?_eq_getElem n.isLt]
      exact congrArg some hn
    obtain ⟨n,hn⟩ := search
    let route := site.route sub sw.1 j
    have pair : (c,site.station sub sw.1 j n) ∈ route.program :=
      List.mem_map.mpr ⟨(c,n),hn,rfl⟩
    let old : Switch := ⟨c,[false,true].flatMap fun rail =>
      (List.range (route.program.length + 1)).flatMap fun p =>
        [((site.station sub sw.1 j n).incoming rail p, (site.station sub sw.1 j n).outgoing rail p),
         ((site.station sub sw.1 j n).incoming rail p, (site.station sub sw.1 j n).outgoing rail
            ((p+1) % (route.program.length + 1)))]⟩
    refine ⟨old,List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr
      ⟨sub,hsub,List.mem_flatMap.mpr ⟨sw,hsw,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩⟩⟩,?_⟩
    · exact List.mem_map.mpr ⟨_,pair,rfl⟩
    · obtain rfl : (⟨c,[e]⟩ : Switch) = s := Option.some.inj eq
      rfl

private theorem fixed_name_cover {w : Wire} (h : w ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs)) :
    w ∈ PreparationGraph.names (Pairing.defaultEdges cut ls rs) ∨ w ∈ sixProbeRecords cut ls rs := by
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  rcases List.mem_append.mp he with left|rightEdge
  · exact Or.inl (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,List.mem_append_left _ left,hw⟩))
  · obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp rightEdge
    rcases List.mem_append.mp he with bell|graph
    · exact Or.inl (List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨e,List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,List.mem_append_left _ bell⟩),hw⟩))
    · obtain ⟨⟨c,edge⟩,hm,eq⟩ := List.mem_filterMap.mp graph
      cases c with
      | none =>
        obtain rfl := Option.some.inj eq
        exact Or.inr (probe_edge_records cut ls rs s hs hm hw)
      | some c => cases eq

/-- A local readout is either already named in the paper block or is a
registered port of an actual six-qubit detector occurrence. -/
theorem six_raw_cover (q : SixRaw cut ls rs) :
    (∃ p : PaperRaw cut ls rs, paperName cut ls rs p = sixName cut ls rs q) ∨
      sixName cut ls rs q ∈ sixProbeRecords cut ls rs := by
  rcases q with (l|z)|e
  · apply Or.inr
    obtain ⟨sw,hs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp l.property)
    obtain ⟨edge,he,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨c,f⟩,hf,eq⟩ := List.mem_filterMap.mp hs
    cases c with
    | none => cases eq
    | some c =>
      obtain rfl : (⟨c,[f]⟩ : Switch) = sw := Option.some.inj eq
      obtain rfl := List.mem_singleton.mp he
      exact probe_edge_records cut ls rs r hr hf hw
  · have h := (Finset.mem_sdiff.mp z.property).1
    rcases Finset.mem_union.mp h with hg | hr
    · rcases fixed_name_cover cut ls rs hg with old | new
      · exact Or.inl ⟨place _ _ _ ⟨z.val,old⟩, name_place ..⟩
      · exact Or.inr new
    · exact (Finset.mem_union.mp hr).elim (fun old => Or.inl (has_readout cut ls rs old))
        (fun new => Or.inr (List.mem_toFinset.mp new))
  · apply Or.inl
    obtain ⟨sw,hs,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
    obtain ⟨old,hold,same⟩ := six_switch_control_origin cut ls rs hs
    have mem : e.val ∈ earlyNames (blockSwitches cut ls rs) := List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨old,hold,by rw [same,he]⟩)
    exact ⟨.inr ⟨e.val,mem⟩,rfl⟩

/-- A receiving Fourier copy uses the same wire name in the optimized and
routed layouts. New detector ports do not have receiving copies. -/
theorem six_port_cover (p : SixPort cut ls rs) :
    ∃ q : Port cut ls rs, portName cut ls rs q = sixPortName cut ls rs p := by
  obtain ⟨q,j⟩ := p
  rcases six_raw_cover cut ls rs q with ⟨a,eq⟩ | fresh
  · let k : Fin (recipients cut ls rs (paperName cut ls rs a)).length := ⟨j.val, by rw [eq]; exact j.isLt⟩
    have tick : (recipients cut ls rs (paperName cut ls rs a)).get k =
        (recipients cut ls rs (sixName cut ls rs q)).get j := by
      simp only [List.get_eq_getElem]
      exact getElem_congr_coll (congrArg (recipients cut ls rs) eq)
    exact ⟨⟨a,k⟩,congrArg₂ toDestination eq tick⟩
  · obtain ⟨r,_,hh⟩ := List.mem_flatMap.mp fresh
    obtain ⟨sub,_,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨sw,_,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    have empty : recipients cut ls rs (sixName cut ls rs q) = [] := by
      rcases hh with e|e|e|e|e|e <;> rw [e] <;> rfl
    exact (by simpa [empty] using j.isLt : False).elim

/-- Unlike the paper-shaped compatibility adapter, this uses the fixed
and switched edges of the actual six-qubit graph. -/
def sixBlockClocks (undo : Bool) : NamedClocks (SixBlockWire cut ls rs) 1 :=
  slotClocks undo (fun p : SixPort cut ls rs => p.1)
    (bareClocks (sixSwitches cut ls rs) (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs) undo)

/-- A local physical operation equivalent to the quadratic graph and
triangular shear of the six-qubit rewrite, with the original slot copies. -/
theorem six_block_clock_exact (ψ : Ket (SixRaw cut ls rs)) :
    let ss := sixSwitches cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let ambient := sixReadouts cut ls rs
    run (sixBlockClocks cut ls rs false).program (cleanInput (cleanInput ψ)) =
      cleanInput (encoded (fun p : SixPort cut ls rs => p.1) (fun x =>
        GraphPhase.phase (first ss es ambient) (second ss es ambient) (moved ss es ambient x) *
          ψ (moved ss es ambient x))) := by
  dsimp only
  rw [sixBlockClocks, slot_clocks_forward, bare_forward_schedule]
  exact withSlots_exact _ _ _ (exact_action _ _ _) ψ

theorem six_block_clock_undo_clean (ψ : Ket (SixRaw cut ls rs)) :
    run (sixBlockClocks cut ls rs true).program
      (run (sixBlockClocks cut ls rs false).program (cleanInput (cleanInput ψ))) =
    cleanInput (cleanInput ψ) := by
  rw [sixBlockClocks, sixBlockClocks, slot_clocks_forward, slot_clocks_reverse,
    bare_forward_schedule, bare_reverse_schedule]
  exact slotted_cancels_clean _ _ _ ψ (unprogram_undo_clean _ _ _ ψ)

end
end DepthReduction.Efficient.CubicPreparation
