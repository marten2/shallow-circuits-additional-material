module

public import DepthReduction.Efficient.ProbeSixFourierPartition

/-! # Unused legacy addresses in the optimized Fourier register -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Pairing Pairing.Preparation SiteReadout ProbeProgram.Links
open CubicPreparation SlotSupport Slots SiteCompiler Shear

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

def finalRouteAddress (j : Jobs cut ls rs) (rail : Bool) : Wire :=
  let key := jobKey cut ls rs j
  .probeExit key.site key.subset key.swap key.predicate rail 3

private abbrev Covered (w : Wire) : Prop :=
  ∃ p : LeftFourier cut ls rs ⊕ RightFourier cut ls rs,
    sixName cut ls rs (sixFourierPorts cut ls rs unique p) = w

private theorem left_sign (i : Fin ls.length) (p : SignPorts (ls.get i).axes.length) :
    Covered cut ls rs unique (signWire (ls.get i) true p) := by
  refine ⟨.inl ⟨i,signPorts cut ls rs (.inl i) p⟩,?_⟩
  change sixName cut ls rs (sixLeftRaw cut ls rs unique i (signPorts cut ls rs (.inl i) p)) = _
  rw [six_left_raw_name]
  exact signPorts_name cut ls rs (.inl i) p

private theorem right_sign (i : Fin rs.length) (p : SignPorts (rs.get i).axes.length) :
    Covered cut ls rs unique (signWire (rs.get i) false p) := by
  exact ⟨.inr (.inl ⟨i,p⟩),right_fourier_port_name cut ls rs (right_unique ls rs unique) _⟩

private theorem detector (j : Jobs cut ls rs) (rail : Bool) (p : Fin 3) :
    Covered cut ls rs unique (let key := jobKey cut ls rs j
      Wire.probeExit key.site key.subset key.swap key.predicate rail p) := by
  refine ⟨.inr (.inr (j,portIndex.symm (rail,p))),?_⟩
  exact (right_fourier_port_name cut ls rs (right_unique ls rs unique) (.inr _)).trans
    (job_address_port cut ls rs j rail p)

private theorem six_record_covered {w : Wire} (h : w ∈ sixProbeRecords cut ls rs) :
    Covered cut ls rs unique w := by
  obtain ⟨_,hs,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,rfl⟩ := List.get_of_mem hs
  obtain ⟨sub,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨sw,ht,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  let j : Jobs cut ls rs := ⟨i,⟨sub,List.mem_toFinset.mpr hu⟩,
    ⟨sw.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw,ht,rfl⟩)⟩,k⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact detector cut ls rs unique j false 0
  · exact detector cut ls rs unique j true 0
  · exact detector cut ls rs unique j false 1
  · exact detector cut ls rs unique j true 1
  · exact detector cut ls rs unique j false 2
  · exact detector cut ls rs unique j true 2

private theorem detector_edge_covered (s : OldSite A) (hs : s ∈ rs)
    {c : Option Wire} {e : Wire × Wire} (member : (c,e) ∈ probeEdges s (right cut ls s))
    {w : Wire} (hw : w ∈ [e.1,e.2]) : Covered cut ls rs unique w := by
  apply six_record_covered cut ls rs unique
  obtain ⟨sub,hsu,h⟩ := List.mem_flatMap.mp member
  obtain ⟨sw,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨sub,hsu,List.mem_flatMap.mpr
    ⟨sw,hm,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩⟩⟩
  simp only [Probe.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> cases h <;>
    rcases List.mem_pair.mp hw with rfl|rfl <;> simp

private theorem left_bell (i : Fin ls.length) (m : List (Fin (ls.get i).axes.length))
    (hm : m ∈ subsets (ls.get i).axes.length) (j : Fin (2^(ls.get i).axes.length)) :
    Covered cut ls rs unique ((left (ls.get i) none).bell m j) := by
  obtain ⟨a,eq⟩ := (emittedMaskEquiv (ls.get i).axes.length).surjective ⟨m,hm⟩
  have same : maskPositions (ls.get i).axes.length a.val = m := congrArg Subtype.val eq
  rw [← same]
  exact left_sign cut ls rs unique i (.inr (a,j))

private theorem right_bell (i : Fin rs.length) (m : List (Fin (rs.get i).axes.length))
    (hm : m ∈ subsets (rs.get i).axes.length) (j : Fin (2^(rs.get i).axes.length)) :
    Covered cut ls rs unique ((right cut ls (rs.get i)).bell m j) := by
  obtain ⟨a,eq⟩ := (emittedMaskEquiv (rs.get i).axes.length).surjective ⟨m,hm⟩
  have same : maskPositions (rs.get i).axes.length a.val = m := congrArg Subtype.val eq
  rw [← same]
  exact right_sign cut ls rs unique i (.inr (a,j))

private theorem bell_edge (k : ℕ) (nm : List (Fin k) → ℕ → Wire)
    {e : Wire × Wire} (he : e ∈ bellEdges k nm) {w : Wire} (hw : w ∈ [e.1,e.2]) :
    ∃ m ∈ subsets k, ∃ j : Fin (2^k), w = nm m j := by
  obtain ⟨sub,hs,edge⟩ := List.mem_flatMap.mp he
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp edge
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have first : 2*i < 2^k := by
    have bound := List.mem_range.mp hi
    omega
  rcases List.mem_pair.mp hw with rfl|rfl
  · exact ⟨sub,hs,⟨_,first⟩,rfl⟩
  · exact ⟨sub,hs,⟨_,Nat.mod_lt _ (by positivity)⟩,rfl⟩

private theorem fixed_covered {w : Wire} (h : w ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs)) :
    Covered cut ls rs unique w := by
  obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  rcases List.mem_append.mp he with l|r
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    obtain ⟨m,hm,j,rfl⟩ := bell_edge _ _ h hw
    exact left_bell cut ls rs unique i m hm j
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r
    rcases List.mem_append.mp h with bell|probe
    · obtain ⟨i,rfl⟩ := List.get_of_mem hs
      obtain ⟨m,hm,j,rfl⟩ := bell_edge _ _ bell hw
      exact right_bell cut ls rs unique i m hm j
    · obtain ⟨⟨c,p⟩,hm,eq⟩ := List.mem_filterMap.mp probe
      cases c with
      | none =>
        have same : p = e := Option.some.inj eq
        exact detector_edge_covered cut ls rs unique s hs hm (same.symm ▸ hw)
      | some c => cases eq

private theorem late_covered (q : Late (sixSwitches cut ls rs)) : Covered cut ls rs unique q.val := by
  obtain ⟨sw,hs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp q.property)
  obtain ⟨edge,he,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨s,siteMem,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨c,e⟩,hm,eq⟩ := List.mem_filterMap.mp hf
  cases c with
  | none => cases eq
  | some c =>
    obtain rfl : (⟨c,[e]⟩ : Switch) = sw := Option.some.inj eq
    obtain rfl := List.mem_singleton.mp he
    exact detector_edge_covered cut ls rs unique s siteMem hm hw

private theorem early_covered (q : Early (sixSwitches cut ls rs)) : Covered cut ls rs unique q.val := by
  obtain ⟨sw,hsw,tapped⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp q.property)
  obtain ⟨old,hold,control⟩ := six_switch_control_origin cut ls rs hsw
  let n : Early (blockSwitches cut ls rs) := ⟨q.val,
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨old,hold,(congrArg tap control).trans tapped⟩)⟩
  obtain ⟨rec,_,h⟩ := List.mem_flatMap.mp hold
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨tr,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨w,hop⟩,hw,he⟩ := List.mem_map.mp h
  have same : sw.control = w := control.symm.trans (congrArg Switch.control he.symm)
  rw [same] at tapped
  obtain ⟨⟨a,k⟩,ha,eq⟩ := List.mem_map.mp hw
  cases eq
  let t := ((right cut ls rec).terms sub).get j
  have literal : w ∈ t := List.fst_mem_of_mem_zipIdx ha
  have ht : t ∈ (right cut ls rec).terms sub := List.get_mem ..
  obtain ⟨axis,_,ht⟩ := List.mem_flatMap.mp ht
  rcases inherited_origin cut ls rec axis t ht with direct|⟨edge,_,source⟩
  · have hw' : w = Wire.write rec.id axis none := List.mem_singleton.mp (direct ▸ literal)
    rw [hw'] at tapped
    cases tapped
  · obtain ⟨s,hs,owns,_⟩ := edge
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    have before : Pairing.owner w = (ls.get i).id := (source _ literal).owner_eq.trans owns.symm
    have after : Pairing.owner q.val = (ls.get i).id := by
      cases w <;> simp [tap] at tapped
      all_goals rw [← tapped]; exact before
    refine ⟨.inl ⟨i,⟨.inr n,after⟩⟩,?_⟩
    exact six_left_raw_name cut ls rs unique i ⟨.inr n,after⟩

private theorem readout_covered {w : Wire} (h : w ∈ readouts cut ls rs) :
    Covered cut ls rs unique w ∨
      ∃ j : Jobs cut ls rs, ∃ rail, w = finalRouteAddress cut ls rs j rail := by
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with data|routes
  · apply Or.inl
    rcases List.mem_append.mp data with l|r
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
      obtain ⟨i,rfl⟩ := List.get_of_mem hs
      rcases List.mem_append.mp h with exit|bell
      · unfold exitNames at exit
        obtain ⟨axis,hAxis,named⟩ := List.mem_map.mp exit
        change axis ∈ (List.finRange (ls.get i).axes.length).flatMap (fun d => [d.val]) at hAxis
        obtain ⟨d,_,h⟩ := List.mem_flatMap.mp hAxis
        rw [← named,List.mem_singleton.mp h]
        exact left_sign cut ls rs unique i (.inl d)
      · obtain ⟨sub,hm,h⟩ := List.mem_flatMap.mp bell
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact left_bell cut ls rs unique i sub hm ⟨j,List.mem_range.mp hj⟩
    · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r
      obtain ⟨i,rfl⟩ := List.get_of_mem hs
      unfold exitNames at h
      obtain ⟨axis,hAxis,named⟩ := List.mem_map.mp h
      change axis ∈ (List.finRange (rs.get i).axes.length).flatMap (fun d => [d.val]) at hAxis
      obtain ⟨d,_,h⟩ := List.mem_flatMap.mp hAxis
      rw [← named,List.mem_singleton.mp h]
      exact right_sign cut ls rs unique i (.inl d)
  · obtain ⟨route,hp,reads⟩ := List.mem_flatMap.mp routes
    obtain ⟨s,hs,routeMem⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    obtain ⟨m,hm,maskRoutes⟩ := List.mem_flatMap.mp routeMem
    obtain ⟨sw,hsw,swapRoutes⟩ := List.mem_flatMap.mp maskRoutes
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp swapRoutes
    obtain ⟨rail,_,railReads⟩ := List.mem_flatMap.mp reads
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp railReads
    let j : Jobs cut ls rs := ⟨i,⟨m,List.mem_toFinset.mpr hm⟩,
      ⟨sw.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw,hsw,rfl⟩)⟩,p⟩
    by_cases small : k < 3
    · exact Or.inl (detector cut ls rs unique j rail ⟨k,small⟩)
    · have bound := List.mem_range.mp hk
      have arity := ((right cut ls (rs.get i)).route m sw.1 p).small
      have last : k = 3 := by omega
      subst k
      exact Or.inr ⟨j,rail,rfl⟩

/-- The only raw Fourier coordinates outside the three actual component
families are level-three exits inherited from an original routed probe. -/
theorem six_spare_port (p : SixFourierOther cut ls rs unique) :
    ∃ j : Jobs cut ls rs, ∃ rail, sixName cut ls rs p.val = finalRouteAddress cut ls rs j rail := by
  have excluded : ¬ Covered cut ls rs unique (sixName cut ls rs p.val) := by
    rintro ⟨w,name⟩
    exact p.property ⟨w,six_raw_injective cut ls rs name⟩
  apply Or.resolve_left _ excluded
  rcases p.val with (q|q)|q
  · exact Or.inl (late_covered cut ls rs unique q)
  · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp q.property).1 with fixed|read
    · exact Or.inl (fixed_covered cut ls rs unique fixed)
    · rcases Finset.mem_union.mp read with old|actual
      · exact readout_covered cut ls rs unique old
      · exact Or.inl (six_record_covered cut ls rs unique (List.mem_toFinset.mp actual))
  · exact Or.inl (early_covered cut ls rs unique q)


/-- The inactive historical exit is never copied by the Fourier slot encoder. -/
theorem six_spare_recipients (p : SixFourierOther cut ls rs unique) :
    recipients cut ls rs (sixName cut ls rs p.val) = [] := by
  obtain ⟨j,b,eq⟩ := six_spare_port cut ls rs unique p
  rw [eq]
  rfl

/-- The shear only touches tapped controls. A legacy probe exit is not a tap. -/
theorem six_spare_move (x : SixRaw cut ls rs → Bool) (p : SixFourierOther cut ls rs unique) :
    sixMove cut ls rs x p.val = x p.val := by
  rcases p with ⟨q|e,spare⟩
  · rfl
  · obtain ⟨q,name⟩ := early_covered cut ls rs unique e
    exact False.elim (spare ⟨q,six_raw_injective cut ls rs name⟩)

/-- A spare bit is unchanged by either part of the physical coordinate
change, including as a graph variable at the measured input. -/
theorem six_spare_merged (v : Wire → Bool) (p : SixFourierOther cut ls rs unique) :
    sixMergedWord cut ls rs v (sixName cut ls rs p.val) = v (sixName cut ls rs p.val) := by
  unfold sixMergedWord
  have atName := congrFun (six_physical_named cut ls rs
    (sixMove cut ls rs (sixMerge cut ls rs (v ∘ sixSlotName cut ls rs)))) p.val
  change sixPhysicalWord cut ls rs (sixMove cut ls rs (sixMerge cut ls rs (v ∘ sixSlotName cut ls rs)))
    (sixName cut ls rs p.val) = _ at atName
  rw [atName, six_spare_move cut ls rs unique]
  have raw := six_merge_named cut ls rs v p.val
  dsimp only at raw
  rw [raw, six_spare_recipients cut ls rs unique p]
  simp [Junction.parity]

/-- The actual initial Bell-basis H layer leaves all spare raw bits alone. -/
theorem six_spare_no_initial_h (ps : List (Bank.Poly A)) (cuts : ℕ → A → Bool)
    (b : RoundLayout.PairIndex ps)
    (p : SixFourierOther (RoundLayout.innerCut ps cuts b)
      (RoundLayout.leftSites ps b) (RoundLayout.rightSites ps b) (RoundLayout.bothUnique ps cuts b)) :
    oneHotBellMask ps cuts (.inl (.inl (sixRoundNamed ps cuts ⟨b,.inl p.val⟩))) = false := by
  have h := six_spare_port (RoundLayout.innerCut ps cuts b)
    (RoundLayout.leftSites ps b) (RoundLayout.rightSites ps b) (RoundLayout.bothUnique ps cuts b) p
  obtain ⟨j,rail,eq⟩ := h
  change BlockBasis.select false (sixName _ _ _ p.val) = false
  rw [eq]
  rfl

/-- Starting each spare bit in zero gives a normalized uniform readout
independent of its observed value. -/
theorem six_spare_fourier (x : SixRaw cut ls rs → Bool) (out : Wire → Bool)
    (blank : ∀ p : SixFourierOther cut ls rs unique, x p.val = false) :
    coefficient (fun p : SixFourierOther cut ls rs unique => x p.val) (fun p => out (sixName cut ls rs p.val)) =
      scale ^ Fintype.card (SixFourierOther cut ls rs unique) := by
  rw [coefficient]
  have zero : phase false = 1 := rfl
  simp only [blank, Bool.false_and, zero, mul_one, Finset.prod_const, Finset.card_univ]

end

end DepthReduction.Efficient.ProbeSix
