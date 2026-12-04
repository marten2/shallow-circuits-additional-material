module

public import DepthReduction.Efficient.DirectSixFactorySplit
public import DepthReduction.Efficient.HadamardFusion
public import DepthReduction.OwnerKernels

/-! # Matrix factorization of the detector route by numbered blocks -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation Pairing RoundLayout CubicPreparation
open Circuit.OwnerKernels (Kernel convolve restrict)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- Physical address of an unslotted input of a numbered cubic block. -/
def routeRawAddress : ((b : PairIndex ps) × SixRoundRaw ps cut b) ↪ Physical ps cut where
  toFun z := .inl (.inl (sixRoundNamed ps cut ⟨z.1,.inl z.2⟩))
  inj' := by
    rintro ⟨b,p⟩ ⟨c,q⟩ h
    have same := (sixRoundNamed ps cut).injective (Sum.inl.inj (Sum.inl.inj h))
    have pair : b = c := congrArg Sigma.fst same
    subst c
    exact congrArg (Sigma.mk b) (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp same).2))

private theorem raw_at_name (b : PairIndex ps) {w : Wire}
    (mem : w ∈ PreparationGraph.names (Efficient.defaultEdges (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) ∪
      sixReadouts (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) :
    ∃ q : SixRoundRaw ps cut b, sixRoundName ps cut b (.inl q) = w := by
  let ss := sixSwitches (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
  by_cases early : w ∈ Shear.earlyNames ss
  · exact ⟨.inr ⟨w,early⟩,rfl⟩
  by_cases late : w ∈ Shear.lateNames ss
  · exact ⟨.inl (.inl ⟨w,late⟩),rfl⟩
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr ⟨mem,fun h => (Finset.mem_union.mp h).elim early late⟩⟩),rfl⟩

open SiteCompiler in
private theorem right_bell_in_graph (b : PairIndex ps) (r : OldSite A) (member : r ∈ rightSites ps b)
    (m : ProbeProgram.Links.Masks r) (p : Fin (2^r.axes.length)) :
    Wire.lateBell r.id (m.val.map Fin.val) p.val ∈
      PreparationGraph.names (Efficient.defaultEdges (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) := by
  let sub := m.val
  have used := List.mem_toFinset.mp m.property
  have nonempty : sub ≠ [] := by simpa [sub] using (List.mem_filter.mp used).2
  obtain ⟨j,_⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨k,shape⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have size : 2^r.axes.length = 2*2^k := by rw [shape,pow_succ']
  let odd := sub.length % 2 == 1
  let π := NativeBellMatching.siteMatching (2^k) odd false
  let f := (right (innerCut ps cut b) (leftSites ps b) r).bell sub
  obtain ⟨⟨a,side⟩,pre⟩ := (π.trans (finCongr size.symm)).surjective p
  have index : (π (a,side)).val = p.val := congrArg Fin.val pre
  let e : ℕ × ℕ := ((π (a,false)).val,(π (a,true)).val)
  have matched : e ∈ matching (2^r.axes.length) odd false := by
    rw [size,← NativeBellMatching.generated_pairs]
    exact List.mem_map.mpr ⟨a,by simp,rfl⟩
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨(f e.1,f e.2),List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,member,?_⟩),?_⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sub,used,List.mem_map.mpr ⟨e,matched,rfl⟩⟩)
  · change f p.val ∈ [f e.1,f e.2]
    rw [← index]
    cases side <;> simp [e]

private theorem detector_readout_live (j : RoundJob ps cut) (p : Ports) :
    name ps cut j p ∈ sixProbeRecords (innerCut ps cut j.1) (leftSites ps j.1) (rightSites ps j.1) := by
  rcases j with ⟨b,i,m,sw,k⟩
  obtain ⟨⟨a,z⟩,swap,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  apply List.mem_flatMap.mpr
  refine ⟨(rightSites ps b).get i,List.get_mem _ i,List.mem_flatMap.mpr
    ⟨m.val,List.mem_toFinset.mp m.property,List.mem_flatMap.mpr
      ⟨(a,z),swap,List.mem_flatMap.mpr ⟨k,by simp,?_⟩⟩⟩⟩
  change a = sw.val at eq
  rw [eq]
  fin_cases p <;> simp [name, jobAddress, ProbeProgram.Links.jobKey, ProbeProgram.Links.header,
    address, portIndex, Efficient.path]

/-- Every detector port is one of the physical pre-cubic raw addresses. -/
theorem detector_port_raw (j : RoundJob ps cut) (p : Ports) :
    ∃ q : SixRoundRaw ps cut j.1, routeRawAddress ps cut ⟨j.1,q⟩ = embed ps cut ⟨j,.inl (.inr p)⟩ := by
  obtain ⟨q,eq⟩ := raw_at_name ps cut j.1 (Finset.mem_union_right _ (Finset.mem_union_right _
    (List.mem_toFinset.mpr (detector_readout_live ps cut j p))))
  refine ⟨q,?_⟩
  rw [embed_port]
  exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext eq)

/-- Both eigenbit controls and every destination of a loader lie in the
same actual raw register of its numbered pairing block. -/
theorem load_port_raw (g : RoundGroup ps) (p : LoadArea ps cut g) :
    ∃ q : SixRoundRaw ps cut g.1, routeRawAddress ps cut ⟨g.1,q⟩ = loadPort ps cut g p := by
  rcases p with b|⟨p,b⟩
  · let r := (rightSites ps g.1).get g.2.1
    let j := ProbeProgram.Load.position r g.2.2.1 g.2.2.2 b
    have live := right_bell_in_graph ps cut g.1 r (List.get_mem _ g.2.1) g.2.2.1
      ⟨j,(ProbeProgram.Load.position_bounds r g.2.2.1 g.2.2.2).2 b⟩
    obtain ⟨q,eq⟩ := raw_at_name ps cut g.1 (Finset.mem_union_left _ live)
    refine ⟨q,?_⟩
    apply congrArg (Sum.inl ∘ Sum.inl)
    apply Subtype.ext
    change sixRoundName ps cut g.1 (.inl q) = blockName ps cut (dataBlock ps cut g b)
    rw [show blockName ps cut (dataBlock ps cut g b) =
      ProbeProgram.Load.dataName r g.2.2.1 g.2.2.2 b from ProbeProgram.Load.placement_name ..]
    exact eq
  · exact detector_port_raw ps cut (groupJobs ps cut ⟨g,p⟩) (eigenPort b)

open Circuit.OverlappingPrograms Circuit.HadamardFusion in
private theorem warmup_pure : PureFirst (warmup ps cut) := by
  have empty {W : Type} [DecidableEq W] : PureFirst ([] : Program W) := fun _ h => by cases h
  have ports : PureFirst portWarmup := by
    apply PureFirst.cons
    intro g hg
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨q,rfl⟩
  have localPure (j : RoundJob ps cut) : PureFirst (localWarmup ps cut j) :=
    pure_first_parallel _ _ (pure_first_parallel _ _ empty ports) empty
  have placed (ids : List (RoundJob ps cut)) :
      PureFirst (runTogether (Local ps cut) (localWarmup ps cut) ids) := by
    induction ids with
    | nil => exact empty
    | cons j ids ih => exact pure_first_parallel _ _ (localPure j) ih
  unfold warmup FamilyPreparation.program
  exact (pure_first_parallel _ _ (placed _) empty).map _ (fun _ h => h.rename _)

open Circuit.OverlappingPrograms in
private theorem warmup_aux_support :
    Uses (warmup ps cut) (fun w => ∃ (j : RoundJob ps cut) (p : Ports),
      innerPorts p = true ∧ w = embed ps cut ⟨j,.inl (.inr p)⟩) := by
  apply Uses.family
  intro j _
  have empty {W : Type} [DecidableEq W] : Uses ([] : Program W) (fun _ => False) := fun _ h => by cases h
  have ports : Uses portWarmup (fun p => innerPorts p = true) := by
    intro l hl g hg p hp
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    obtain rfl := Finset.mem_singleton.mp hp
    exact (List.mem_filter.mp hq).2
  unfold localWarmup
  exact ((empty.parallel ports).parallel empty).mono (fun q h => by
    rcases q with (q|p)|q
    · exact h.elim
    · exact ⟨j,p,h,rfl⟩
    · exact h.elim)

private theorem empty_entries {W : Type} [Fintype W] [DecidableEq W] (x y : W → Bool) :
    CutKernel.entries ∅ x y = basis x y := by
  classical
  simp [CutKernel.entries, basis, Finset.prod_ite_zero, funext_iff]

open Circuit.HadamardFusion in
private theorem pure_single_clock {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (small : depth p ≤ 1) (pure : PureFirst p) (x y : W → Bool) :
    run p (basis x) y = CutKernel.entries (wires (p.flatMap Layer.gates)).toFinset x y := by
  cases p with
  | nil => exact (empty_entries x y).symm
  | cons l p =>
    cases p with
    | cons r p => simp [depth] at small
    | nil =>
      have all := pure l rfl
      have shape (gs : List (Gate W)) (h : ∀ g ∈ gs, ∃ q, g = Gate.H q) :
          (wires gs).map Gate.H = gs := by
        induction gs with
        | nil => rfl
        | cons g gs ih =>
          obtain ⟨q,rfl⟩ := h g List.mem_cons_self
          exact congrArg (Gate.H q :: ·) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
      have h := shape l.gates all
      have dis := l.disjoint
      rw [← h, List.pairwise_map] at dis
      have nd : (wires l.gates).Nodup := dis.imp (by intro a b; simp [Gate.support])
      rw [run_singleton, ← h]
      have exactH := congrFun (CutKernel.on_cuts ∅ (wires l.gates) nd (by simp) (fun _ => 1) x) y
      simpa only [empty_entries, one_mul, Finset.empty_union, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using exactH

/-- The warmup uses exactly the Hadamards selected by this set. -/
def warmupMask : Finset (Physical ps cut) :=
  (HadamardFusion.wires ((warmup ps cut).flatMap Layer.gates)).toFinset

theorem warmup_column (x y : Physical ps cut → Bool) :
    run (warmup ps cut) (basis x) y = CutKernel.entries (warmupMask ps cut) x y :=
  pure_single_clock _ (warmup_depth ps cut) (warmup_pure ps cut) x y

theorem warmup_mask_aux {w : Physical ps cut} (mem : w ∈ warmupMask ps cut) :
    ∃ (j : RoundJob ps cut) (p : Ports), innerPorts p = true ∧ w = embed ps cut ⟨j,.inl (.inr p)⟩ := by
  have flat := List.mem_toFinset.mp mem
  obtain ⟨g,hg,h⟩ := List.mem_filterMap.mp flat
  cases g with
  | H q =>
    have same : q = w := Option.some.inj h
    subst q
    obtain ⟨l,hl,hg⟩ := List.mem_flatMap.mp hg
    exact warmup_aux_support ps cut l hl _ hg w (Finset.mem_singleton.mpr rfl)
  | _ => cases h

theorem warmup_mask_raw {w : Physical ps cut} (mem : w ∈ warmupMask ps cut) :
    w ∈ Set.range (routeRawAddress ps cut) := by
  obtain ⟨j,p,_,rfl⟩ := warmup_mask_aux ps cut mem
  obtain ⟨q,e⟩ := detector_port_raw ps cut j p
  exact ⟨⟨j.1,q⟩,e⟩

private theorem first_H_left {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) (w : U) (l : Layer U) (hl : p.head? = some l)
    (hit : Gate.H w ∈ l.gates) :
    ∃ r, (parallel p q).head? = some r ∧ Gate.H (.inl w) ∈ r.gates := by
  cases p with
  | nil => cases hl
  | cons a p =>
    obtain rfl : a = l := Option.some.inj hl
    cases q with
    | nil => exact ⟨parallelLayer a idle,rfl,List.mem_append_left _ (List.mem_map.mpr ⟨_,hit,rfl⟩)⟩
    | cons b q => exact ⟨parallelLayer a b,rfl,List.mem_append_left _ (List.mem_map.mpr ⟨_,hit,rfl⟩)⟩

private theorem first_H_right {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) (w : V) (l : Layer V) (hl : q.head? = some l)
    (hit : Gate.H w ∈ l.gates) :
    ∃ r, (parallel p q).head? = some r ∧ Gate.H (.inr w) ∈ r.gates := by
  cases q with
  | nil => cases hl
  | cons b q =>
    obtain rfl : b = l := Option.some.inj hl
    cases p with
    | nil => exact ⟨parallelLayer idle b,rfl,List.mem_append_right _ (List.mem_map.mpr ⟨_,hit,rfl⟩)⟩
    | cons a p => exact ⟨parallelLayer a b,rfl,List.mem_append_right _ (List.mem_map.mpr ⟨_,hit,rfl⟩)⟩

private theorem first_H_together (js : List (RoundJob ps cut)) (j : RoundJob ps cut) (member : j ∈ js)
    (w : Local ps cut j) (hit : ∃ l, (localWarmup ps cut j).head? = some l ∧ Gate.H w ∈ l.gates) :
    ∃ (u : Bundle (Local ps cut) js) (l : Layer (Bundle (Local ps cut) js)),
      index (Local ps cut) js u = ⟨j,w⟩ ∧
      (runTogether (Local ps cut) (localWarmup ps cut) js).head? = some l ∧ Gate.H u ∈ l.gates := by
  induction js with
  | nil => cases member
  | cons k js ih =>
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨l,hl,hg⟩ := hit
      obtain ⟨r,hr,h⟩ := first_H_left (localWarmup ps cut j)
        (runTogether (Local ps cut) (localWarmup ps cut) js) w l hl hg
      exact ⟨.inl w,r,rfl,hr,h⟩
    · obtain ⟨u,l,hu,hl,hg⟩ := ih member
      obtain ⟨r,hr,h⟩ := first_H_right (localWarmup ps cut k)
        (runTogether (Local ps cut) (localWarmup ps cut) js) u l hl hg
      exact ⟨.inr u,r,hu,hr,h⟩

theorem aux_mem_warmup_mask (j : RoundJob ps cut) (p : Ports) (active : innerPorts p = true) :
    embed ps cut ⟨j,.inl (.inr p)⟩ ∈ warmupMask ps cut := by
  let l := NativePauli.gates .H innerPorts
  have hit : Gate.H p ∈ l.gates := List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨by simp,active⟩,rfl⟩
  obtain ⟨r,hr,used⟩ := first_H_right ([] : Program (Control ps cut j)) portWarmup p l rfl hit
  obtain ⟨g,hg,localHit⟩ := first_H_left
    (parallel ([] : Program (Control ps cut j)) portWarmup) ([] : Program (Work ps cut j)) (.inr p) r hr used
  obtain ⟨u,v,hu,hv,packed⟩ := first_H_together ps cut (jobs ps cut) j
    (Finset.mem_toList.mpr (Finset.mem_univ _)) (.inl (.inr p)) ⟨g,hg,localHit⟩
  obtain ⟨t,ht,gate⟩ := first_H_left (runTogether (Local ps cut) (localWarmup ps cut) (jobs ps cut))
    ([] : Program (Unused ps cut)) u v hv packed
  let e := (layout ps cut).toEmbedding
  have key : e (.inl u) = embed ps cut ⟨j,.inl (.inr p)⟩ := by
    change embed ps cut (index (Local ps cut) (jobs ps cut) u) = _
    rw [hu]
  have contains : Gate.H (embed ps cut ⟨j,.inl (.inr p)⟩) ∈ (t.rename e).gates := by
    rw [← key]
    exact List.mem_map.mpr ⟨_,gate,rfl⟩
  apply List.mem_toFinset.mpr
  apply List.mem_filterMap.mpr
  refine ⟨_,List.mem_flatMap.mpr ⟨t.rename e,?_,contains⟩,rfl⟩
  unfold warmup FamilyPreparation.program
  exact List.mem_map.mpr ⟨t,List.mem_of_head? ht,rfl⟩

/-- A detector record receives the warmup Hadamard exactly on its four
auxiliary ports. -/
theorem detector_port_mem_warmup (j : RoundJob ps cut) (p : Ports) :
    embed ps cut ⟨j,.inl (.inr p)⟩ ∈ warmupMask ps cut ↔ 2 ≤ p.val := by
  constructor
  · intro h
    obtain ⟨k,q,active,eq⟩ := warmup_mask_aux ps cut h
    have same := (embed ps cut).injective eq
    have kj : j = k := congrArg Sigma.fst same
    subst k
    have pq : p = q := Sum.inr.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp same).2))
    simpa only [← pq,innerPorts,decide_eq_true_eq] using active
  · intro h
    exact aux_mem_warmup_mask ps cut j p (decide_eq_true h)

abbrev RawOutside := {w : Physical ps cut // w ∉ Set.range (routeRawAddress ps cut)}

def RawFiber : Option (PairIndex ps) → Type
  | some b => SixRoundRaw ps cut b
  | none => RawOutside ps cut

instance (b : Option (PairIndex ps)) : Fintype (RawFiber ps cut b) := by cases b <;> unfold RawFiber <;> infer_instance

instance (b : Option (PairIndex ps)) : DecidableEq (RawFiber ps cut b) := Classical.decEq _

def rawFiberLayout : ((b : Option (PairIndex ps)) × RawFiber ps cut b) ≃ Physical ps cut :=
  let split : ((b : Option (PairIndex ps)) × RawFiber ps cut b) ≃
      ((b : PairIndex ps) × SixRoundRaw ps cut b) ⊕ RawOutside ps cut :=
    ⟨fun | ⟨none,q⟩ => .inr q | ⟨some b,q⟩ => .inl ⟨b,q⟩,
      fun | .inl ⟨b,q⟩ => ⟨some b,q⟩ | .inr q => ⟨none,q⟩,
      by rintro ⟨b,q⟩; cases b <;> rfl, by rintro (⟨b,q⟩|q) <;> rfl⟩
  split.trans ((Equiv.sumCongr (Equiv.ofInjective _ (routeRawAddress ps cut).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (routeRawAddress ps cut))))

def rawCut (sel : Finset (Physical ps cut)) (b : Option (PairIndex ps)) : Finset (RawFiber ps cut b) :=
  Finset.univ.filter fun q => rawFiberLayout ps cut ⟨b,q⟩ ∈ sel

def rawEntries (sel : Finset (Physical ps cut)) (b : Option (PairIndex ps)) : Kernel (RawFiber ps cut b) :=
  CutKernel.entries (rawCut ps cut sel b)

private theorem raw_entries_factor (sel : Finset (Physical ps cut)) :
    OwnerKernels.factors (RawFiber ps cut) (rawFiberLayout ps cut) (CutKernel.entries sel) (rawEntries ps cut sel) := by
  intro x y
  let f (p : Physical ps cut) := if p ∈ sel then Slots.scale * Slots.phase (x p && y p)
    else if y p = x p then 1 else 0
  change (∏ p, f p) = _
  rw [← (rawFiberLayout ps cut).prod_comp f, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro b _
  unfold rawEntries CutKernel.entries
  apply Finset.prod_congr rfl
  intro q _
  simp only [f,rawCut,Finset.mem_filter,Finset.mem_univ,true_and,restrict]

def oddBellCut : Finset (Physical ps cut) := Finset.univ.filter fun q => oneHotBellMask ps cut q = true

private theorem odd_bell_column (x y : Physical ps cut → Bool) :
    run [TerminalChain.boundary (oneHotBellMask ps cut)] (basis x) y = CutKernel.entries (oddBellCut ps cut) x y := by
  have chosen : (fun q => decide (q ∈ oddBellCut ps cut)) = oneHotBellMask ps cut := by
    funext q
    have test : q ∈ oddBellCut ps cut ↔ oneHotBellMask ps cut q = true :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => test.mp (of_decide_eq_true h),fun h => decide_eq_true (test.mpr h)⟩
  rw [← chosen]
  exact RoundWriteClocks.clock_entry _ _ _

private theorem load_exact_home (g : RoundGroup ps) (p : LoadArea ps cut g) :
    ((rawFiberLayout ps cut).symm (loaderEmbedding ps cut ⟨g,p⟩)).1 = some g.1 := by
  obtain ⟨q,e⟩ := load_port_raw ps cut g p
  change ((rawFiberLayout ps cut).symm (loadPort ps cut g p)).1 = _
  rw [← e]
  change ((rawFiberLayout ps cut).symm (rawFiberLayout ps cut ⟨some g.1,q⟩)).1 = _
  rw [Equiv.symm_apply_apply]

def loadRawKernel := OwnerKernels.piece (RawFiber ps cut) (rawFiberLayout ps cut) (LoadArea ps cut)
  (loaderEmbedding ps cut) (groups ps) (groups_nodup ps) (localLoader ps cut) (fun g => some g.1)

open scoped Classical in
/-- The loader kernel of a block is the product of its actual numbered
loader entries and a basis delta on every other raw coordinate. -/
theorem load_raw_kernel_product (b : PairIndex ps) (x y : SixRoundRaw ps cut b → Bool) :
    loadRawKernel ps cut (some b) x y =
      (∏ g ∈ Finset.univ.filter (fun g : RoundGroup ps => g.1 = b),
        OwnerKernels.member (LoadArea ps cut) (loaderEmbedding ps cut) (localLoader ps cut) g
          (OwnerKernels.extend (RawFiber ps cut) (rawFiberLayout ps cut) (some b) x)
          (OwnerKernels.extend (RawFiber ps cut) (rawFiberLayout ps cut) (some b) y)) *
      ∏ q : SixRoundRaw ps cut b,
        if routeRawAddress ps cut ⟨b,q⟩ ∈ Set.range
          (FamilyPreparation.embedding (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps))
        then 1 else if y q = x q then 1 else 0 := by
  classical
  unfold loadRawKernel OwnerKernels.piece
  congr 1
  rw [groups, Finset.prod_filter, ← Finset.prod_map_toList]
  simp only [Option.some.injEq]

theorem load_raw_entry_at (g : RoundGroup ps) (p : LoadArea ps cut g) (q : SixRoundRaw ps cut g.1)
    (h : routeRawAddress ps cut ⟨g.1,q⟩ = loadPort ps cut g p) (x : SixRoundRaw ps cut g.1 → Bool) :
    OwnerKernels.extend (RawFiber ps cut) (rawFiberLayout ps cut) (some g.1) x (loadPort ps cut g p) = x q := by
  rw [← h]
  change OwnerKernels.extend (RawFiber ps cut) (rawFiberLayout ps cut) (some g.1) x
    ((rawFiberLayout ps cut) ⟨some g.1,q⟩) = x q
  unfold OwnerKernels.extend
  have tag := (rawFiberLayout ps cut).symm_apply_apply (⟨some g.1,q⟩ : (b : Option (PairIndex ps)) × RawFiber ps cut b)
  generalize (rawFiberLayout ps cut).symm ((rawFiberLayout ps cut) ⟨some g.1,q⟩) = v at tag ⊢
  subst v
  simp only [dite_true]

def exactRawKernel (b : Option (PairIndex ps)) : Kernel (RawFiber ps cut b) :=
  convolve (convolve (loadRawKernel ps cut b) (rawEntries ps cut (warmupMask ps cut) b))
    (rawEntries ps cut (oddBellCut ps cut) b)

private theorem detector_name_level (j : RoundJob ps cut) (p : Ports) {s : SiteId} {m : List ℕ}
    {a k : ℕ} {rail : Bool} {level : ℕ} (eq : name ps cut j p = .probeExit s m a k rail level) :
    level < 3 := by
  let v := portIndex p
  have back : portIndex.symm v = p := portIndex.symm_apply_apply p
  rw [← back] at eq
  change jobAddress (innerCut ps cut j.1) (leftSites ps j.1) (rightSites ps j.1) j.2
    (portIndex.symm (v.1,v.2)) = _ at eq
  rw [job_address_port] at eq
  have same : v.2.val = level := (Wire.probeExit.inj eq).2.2.2.2.2
  exact same ▸ v.2.isLt

private theorem spare_away_load (b : PairIndex ps) (q : SixRoundRaw ps cut b)
    {s : SiteId} {m : List ℕ} {a k : ℕ} {rail : Bool}
    (spare : sixRoundName ps cut b (.inl q) = .probeExit s m a k rail 3) :
    routeRawAddress ps cut ⟨b,q⟩ ∉ Set.range (FamilyPreparation.embedding (LoadArea ps cut)
      (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)) := by
  rintro ⟨u,eq⟩
  let v := index (LoadArea ps cut) (groups ps) u
  change loadPort ps cut v.1 v.2 = routeRawAddress ps cut ⟨b,q⟩ at eq
  generalize hv : v = w at eq
  rcases w with ⟨g,z|⟨p,z⟩⟩
  · have names := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    change blockName ps cut (dataBlock ps cut g z) = sixRoundName ps cut b (.inl q) at names
    rw [show blockName ps cut (dataBlock ps cut g z) = ProbeProgram.Load.dataName
      ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 z from ProbeProgram.Load.placement_name .., spare] at names
    cases names
  · rw [loadPort, embed_port] at eq
    have names := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    change name ps cut (groupJobs ps cut ⟨g,p⟩) (eigenPort z) = sixRoundName ps cut b (.inl q) at names
    rw [spare] at names
    exact (Nat.lt_irrefl 3) (detector_name_level ps cut _ _ names)

theorem spare_mask_absent (b : PairIndex ps) (q : SixRoundRaw ps cut b)
    {s : SiteId} {m : List ℕ} {a k : ℕ} {rail : Bool}
    (spare : sixRoundName ps cut b (.inl q) = .probeExit s m a k rail 3) :
    routeRawAddress ps cut ⟨b,q⟩ ∉ warmupMask ps cut ∧ routeRawAddress ps cut ⟨b,q⟩ ∉ oddBellCut ps cut := by
  constructor
  · intro h
    obtain ⟨j,p,_,eq⟩ := warmup_mask_aux ps cut h
    rw [embed_port] at eq
    have names := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    change sixRoundName ps cut b (.inl q) = name ps cut j p at names
    exact (Nat.lt_irrefl 3) (detector_name_level ps cut j p (names.symm.trans spare))
  · intro h
    have selected := (Finset.mem_filter.mp h).2
    change BlockBasis.select false (sixRoundName ps cut b (.inl q)) = true at selected
    rw [spare] at selected
    cases selected

private theorem convolution_preserves {W : Type} [Fintype W] [DecidableEq W] (q : W) {f g : Kernel W}
    (left : ∀ x y, x q ≠ y q → f x y = 0) (right : ∀ x y, x q ≠ y q → g x y = 0)
    (x y : W → Bool) (different : x q ≠ y q) : convolve f g x y = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases eq : x q = z q
  · rw [right z y (fun h => different (eq.trans h)),mul_zero]
  · rw [left x z eq,zero_mul]

private theorem raw_entries_preserves (b : PairIndex ps) (q : SixRoundRaw ps cut b)
    (sel : Finset (Physical ps cut)) (off : routeRawAddress ps cut ⟨b,q⟩ ∉ sel)
    (x y : SixRoundRaw ps cut b → Bool) (different : x q ≠ y q) : rawEntries ps cut sel (some b) x y = 0 := by
  have absent : q ∉ rawCut ps cut sel (some b) := fun mem => off (Finset.mem_filter.mp mem).2
  unfold rawEntries CutKernel.entries
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp only [ite_eq_right absent,ite_eq_right (Ne.symm different)])

private theorem load_kernel_preserves (b : PairIndex ps) (q : SixRoundRaw ps cut b)
    (away : routeRawAddress ps cut ⟨b,q⟩ ∉ Set.range (FamilyPreparation.embedding (LoadArea ps cut)
      (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)))
    (x y : SixRoundRaw ps cut b → Bool) (different : x q ≠ y q) :
    loadRawKernel ps cut (some b) x y = 0 := by
  classical
  let factor (j : SixRoundRaw ps cut b) : ℂ := if routeRawAddress ps cut ⟨b,j⟩ ∈ Set.range
      (FamilyPreparation.embedding (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)) then
      1 else if y j = x j then 1 else 0
  have zero : ∏ j, factor j = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    dsimp only [factor]
    rw [ite_eq_right away,ite_eq_right (Ne.symm different)]
  rw [load_raw_kernel_product]
  exact mul_eq_zero_of_right _ zero

/-- The old routed exits at level three are spectator bits in the
optimized input column. All active six-qubit ports are below level three. -/
theorem exact_raw_preserves_spare (b : PairIndex ps) (q : SixRoundRaw ps cut b)
    {s : SiteId} {m : List ℕ} {a k : ℕ} {rail : Bool}
    (spare : sixRoundName ps cut b (.inl q) = .probeExit s m a k rail 3)
    (x y : SixRoundRaw ps cut b → Bool) (different : x q ≠ y q) :
    exactRawKernel ps cut (some b) x y = 0 := by
  have offLoad := spare_away_load ps cut b q spare
  have off := spare_mask_absent ps cut b q spare
  let f := loadRawKernel ps cut (some b)
  let g := rawEntries ps cut (warmupMask ps cut) (some b)
  let h := rawEntries ps cut (oddBellCut ps cut) (some b)
  unfold exactRawKernel
  have first := convolution_preserves (W := RawFiber ps cut (some b)) (f := f) (g := g) q
    (load_kernel_preserves ps cut b q offLoad) (raw_entries_preserves ps cut b q (warmupMask ps cut) off.1)
  exact convolution_preserves (W := RawFiber ps cut (some b)) (f := convolve f g) (g := h) q
    first (raw_entries_preserves ps cut b q (oddBellCut ps cut) off.2) x y different

private theorem exact_raw_factors :
    OwnerKernels.factors (RawFiber ps cut) (rawFiberLayout ps cut)
      (fun x y => run (sixCliffordRoute ps cut) (basis x) y) (exactRawKernel ps cut) := by
  have loaders_factor := OwnerKernels.family (RawFiber ps cut) (rawFiberLayout ps cut) (LoadArea ps cut)
    (loaderEmbedding ps cut) (groups ps) (groups_nodup ps) (localLoader ps cut) (fun g => some g.1)
    (load_exact_home ps cut)
  intro x y
  change run ((loaders ps cut ++ warmup ps cut) ++
    [TerminalChain.boundary (oneHotBellMask ps cut)]) (basis x) y = _
  rw [OwnerKernels.program_comp]
  have load_warm (a b : Physical ps cut → Bool) := OwnerKernels.program_comp (loaders ps cut) (warmup ps cut) a b
  simp_rw [load_warm, warmup_column, odd_bell_column]
  exact OwnerKernels.compose (RawFiber ps cut) (rawFiberLayout ps cut)
    (OwnerKernels.compose (RawFiber ps cut) (rawFiberLayout ps cut) loaders_factor
      (raw_entries_factor ps cut (warmupMask ps cut))) (raw_entries_factor ps cut (oddBellCut ps cut)) x y

theorem exact_raw_outside : exactRawKernel ps cut none = rawEntries ps cut (oddBellCut ps cut) none := by
  have load : loadRawKernel ps cut none = fun x y => basis x y := by
    funext x y
    exact OwnerKernels.empty_piece (RawFiber ps cut) (rawFiberLayout ps cut) (LoadArea ps cut)
      (loaderEmbedding ps cut) (groups ps) (groups_nodup ps) (localLoader ps cut) (fun g => some g.1)
      (load_exact_home ps cut) none (by intro j; simp) x y
  have empty : rawCut ps cut (warmupMask ps cut) none = ∅ := by
    ext q
    simp only [rawCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    intro h
    exact q.property (warmup_mask_raw ps cut h)
  have warm : rawEntries ps cut (warmupMask ps cut) none = fun x y => basis x y := by
    funext x y
    rw [rawEntries,empty,empty_entries]
  rw [exactRawKernel,load,warm,OwnerKernels.convolve_id,OwnerKernels.convolve_id]

/-- The detector route on the exact cubic data coordinates, with an
independent exterior Fourier entry for the same physical odd-Bell mask. -/
theorem exact_route_column (x y : Physical ps cut → Bool) :
    run (sixCliffordRoute ps cut) (basis x) y =
      (∏ b : PairIndex ps, exactRawKernel ps cut (some b)
        (fun q => x (routeRawAddress ps cut ⟨b,q⟩)) (fun q => y (routeRawAddress ps cut ⟨b,q⟩))) *
      rawEntries ps cut (oddBellCut ps cut) none (x ∘ Subtype.val) (y ∘ Subtype.val) := by
  have f := exact_raw_factors ps cut x y
  change run (sixCliffordRoute ps cut) (basis x) y = _ at f
  rw [f,Fintype.prod_option,exact_raw_outside,mul_comm]
  rfl

def routeInto : Physical ps cut ↪ DirectFactoryReg ps cut :=
  Function.Embedding.inl.trans (factoryInto ps cut)

theorem route_raw_address_on_factory (b : PairIndex ps) (q : SixRoundRaw ps cut b) :
    routeInto ps cut (routeRawAddress ps cut ⟨b,q⟩) =
      .inl (sixRoundAddresses ps cut ⟨b,.inl (.inl q)⟩) := rfl

/-- The output columns of the actual padded route split on exactly the
raw input addresses of the numbered cubic family. -/
theorem placed_exact_route_column (x y : DirectFactoryReg ps cut → Bool) :
    run (placedSixRoute ps cut) (basis x) y =
      ((∏ b : PairIndex ps, exactRawKernel ps cut (some b)
        (fun q => x (.inl (sixRoundAddresses ps cut ⟨b,.inl (.inl q)⟩)))
        (fun q => y (.inl (sixRoundAddresses ps cut ⟨b,.inl (.inl q)⟩)))) *
      rawEntries ps cut (oddBellCut ps cut) none
        (x ∘ routeInto ps cut ∘ Subtype.val) (y ∘ routeInto ps cut ∘ Subtype.val)) *
      basis (x ∘ factoryInto ps cut ∘ Sum.inr) (y ∘ factoryInto ps cut ∘ Sum.inr) *
      basis (fun w : FactoryPadding ps cut => x w.val) (fun w => y w.val) := by
  classical
  let e := factoryPadLayout ps cut
  let v := x ∘ routeInto ps cut
  let w := x ∘ factoryInto ps cut ∘ Sum.inr
  let z := fun p : FactoryPadding ps cut => x p.val
  have word : Sum.elim (Sum.elim v w) z = x ∘ e := by
    funext p
    rcases p with (p|p)|p <;> rfl
  have input : relabel e (tensor (tensor (basis v) (basis w)) (basis z)) = basis x := by
    rw [← tensor_basis, ← tensor_basis, word]
    funext t
    have same : t ∘ e = x ∘ e ↔ t = x :=
      ⟨fun h => funext fun p => by simpa [Function.comp_def] using congrFun h (e.symm p),
        fun h => h ▸ rfl⟩
    simp [relabel, basis, same]
  rw [placedSixRoute, liftFactory, ← input, rename_run, parallel_run, run_nil, parallel_run, run_nil]
  change run (sixCliffordRoute ps cut) (basis v) (y ∘ routeInto ps cut) *
    basis w (y ∘ factoryInto ps cut ∘ Sum.inr) * basis z (fun p => y p.val) = _
  rw [exact_route_column]
  rfl

end
end DepthReduction.Efficient.ProbeSix.Placement
