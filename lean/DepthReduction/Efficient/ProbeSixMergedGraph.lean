module

public import DepthReduction.Efficient.ProbeSixJunctionRecords

/-! # Merged physical graph coordinates of the six-qubit round -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Junction PreparationGraph Pairing Pairing.Preparation
open Pairing.Preparation.External Pairing.Preparation.SlotSupport
open Pairing.Shear CubicPreparation SiteCompiler

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev sixSlotName := Sum.elim (sixName cut ls rs) (sixPortName cut ls rs)

abbrev sixMerge :=
  merge (fun p : SixPort cut ls rs => p.1)

abbrev sixMove :=
  moved (sixSwitches cut ls rs) (Efficient.defaultEdges cut ls rs) (sixReadouts cut ls rs)

/-- Extend a physical raw assignment to the names used by the graph bank. -/
def sixPhysicalWord (x : SixRaw cut ls rs → Bool) : Wire → Bool :=
  Function.extend (sixName cut ls rs) x (fun _ => false)

theorem six_physical_named (x : SixRaw cut ls rs → Bool) :
    sixPhysicalWord cut ls rs x ∘ sixName cut ls rs = x :=
  funext (fun q => (six_raw_injective cut ls rs).extend_apply x (fun _ => false) q)

/-- The graph word reached by undoing the triangular shear on the merged
computational-basis slot input. The shear is its own inverse. -/
def sixMergedWord (v : Wire → Bool) : Wire → Bool :=
  sixPhysicalWord cut ls rs (sixMove cut ls rs (sixMerge cut ls rs (v ∘ sixSlotName cut ls rs)))

private theorem parity_perm {bs cs : List Bool} (p : bs.Perm cs) : parity bs = parity cs :=
  p.foldr_eq' (f := xor) (fun x _ y _ z => Bool.xor_left_comm y x z) false

/-- Numbered optimized slots merge in the declared recipient order. -/
theorem six_merge_named (v : Wire → Bool) (q : SixRaw cut ls rs) :
    let key := sixName cut ls rs q
    sixMerge cut ls rs (v ∘ sixSlotName cut ls rs) q =
      xor (v key) (parity ((recipients cut ls rs key).map (fun d => v (toDestination key d)))) := by
  intro key
  let ds := recipients cut ls rs key
  let ports := (Finset.univ.filter fun p : SixPort cut ls rs => p.1 = q).toList
  let tag (i : Fin ds.length) : SixPort cut ls rs := ⟨q,i⟩
  have tag_inj : Function.Injective tag := by intro i j e; exact (Sigma.mk.inj_iff.mp e).2.eq
  have perm : ports.Perm ((List.finRange ds.length).map tag) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((List.nodup_finRange _).map tag_inj)).mpr
    rintro ⟨z,i⟩
    constructor
    · intro hi
      obtain rfl : z = q := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · intro hi
      obtain ⟨j,_,eq⟩ := List.mem_map.mp hi
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Sigma.fst eq).symm⟩)
  change xor (v key) (parity (ports.map (fun p => v (sixPortName cut ls rs p)))) = _
  apply congrArg (xor (v key))
  rw [parity_perm (perm.map (fun p => v (sixPortName cut ls rs p))), List.map_map]
  change parity ((List.finRange ds.length).map (fun i => v (toDestination key (ds.get i)))) = _
  exact congrArg parity (by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map (fun d => v (toDestination key d))) (List.map_get_finRange ds))

private theorem six_late_recipients (q : Late (sixSwitches cut ls rs)) :
    recipients cut ls rs q.val = [] := by
  obtain ⟨sw,hs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp q.property)
  obtain ⟨edge,he,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨r,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨c,f⟩,hf,eq⟩ := List.mem_filterMap.mp hs
  cases c with
  | none => cases eq
  | some c =>
    obtain rfl : (⟨c,[f]⟩ : Switch) = sw := Option.some.inj eq
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨sub,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨swap,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
    let p := path r.id (sub.map Fin.val) swap.1 j
    change _ ∈ p.edges (((right cut ls r).terms sub).get j) at hf
    simp only [Probe.edges, List.mem_cons, List.not_mem_nil, or_false] at hf
    change q.val ∈ [edge.1, edge.2] at hw
    rcases hf with h|h|h|h|h <;>
      have endpoints := congrArg Prod.snd h <;>
      dsimp only at endpoints <;>
      rw [endpoints] at hw <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with hw|hw <;> rw [hw] <;> rfl

private theorem six_late_merge (v : Wire → Bool) (q : Late (sixSwitches cut ls rs)) :
    sixMerge cut ls rs (v ∘ sixSlotName cut ls rs) (.inl (.inl q)) = v q.val := by
  have eq := six_merge_named cut ls rs v (.inl (.inl q))
  change _ = xor (v q.val) (parity ((recipients cut ls rs q.val).map _)) at eq
  simpa [six_late_recipients cut ls rs q, parity] using eq

/-- A station endpoint has no recipient copy and is untouched by the shear. -/
theorem six_merged_station (v : Wire → Bool) (w : Wire) (hw : w ∈ lateNames (sixSwitches cut ls rs)) :
    sixMergedWord cut ls rs v w = v w := by
  let q : Late (sixSwitches cut ls rs) := ⟨w,hw⟩
  exact (congrFun (six_physical_named cut ls rs _) (.inl (.inl q))).trans
    (six_late_merge cut ls rs v q)

private theorem six_has_readout {w : Wire} (hw : w ∈ readouts cut ls rs) :
    ∃ q, sixName cut ls rs q = w := by
  let ss := sixSwitches cut ls rs
  by_cases e : w ∈ earlyNames ss
  · exact ⟨.inr ⟨w,e⟩,rfl⟩
  by_cases l : w ∈ lateNames ss
  · exact ⟨.inl (.inl ⟨w,l⟩),rfl⟩
  have live : w ∈ sixReadouts cut ls rs := Finset.mem_union_left _ hw
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ live,fun h => (Finset.mem_union.mp h).elim e l⟩⟩),rfl⟩

omit [DecidableEq A] in
private theorem select_self (ss : List (OldSite A)) (nd : (ss.map OldSite.id).Nodup)
    (s : OldSite A) (hs : s ∈ ss) : (ss.filter (fun r => r.id == s.id)) = [s] := by
  have lens := unique_filter ss nd s.id
  have hit : s ∈ (ss.filter fun r => r.id == s.id) := List.mem_filter.mpr ⟨hs,by simp⟩
  generalize ss.filter (fun r => r.id == s.id) = xs at lens hit ⊢
  cases xs with
  | nil => contradiction
  | cons q qs =>
    obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero (by simpa using lens)
    rw [List.mem_singleton] at hit
    rw [hit]

/-- The generated early endpoint is the actual optimized slot parity
with the triangular shear evaluated on the untouched station bits. -/
theorem six_merged_early (v : Wire → Bool) (s : OldSite A) (hs : s ∈ ls)
    (nd : (ls.map OldSite.id).Nodup)
    (sub : List (Fin s.axes.length)) (hsub : sub ∈ subsets s.axes.length)
    (j : Fin (2^s.axes.length)) :
    sixMergedWord cut ls rs v (.early s.id (sub.map Fin.val) j none) =
      measuredEndpoint (sixSwitches cut ls rs) s.id (slotReceivers cut s rs) (sub.map Fin.val) j v := by
  let st := sixSwitches cut ls rs
  let key := Wire.early s.id (sub.map Fin.val) j none
  let base := sixMerge cut ls rs (v ∘ sixSlotName cut ls rs)
  have live : key ∈ readouts cut ls rs := List.mem_toFinset.mpr <|
    List.mem_append_left _ <| List.mem_append_left _ <| List.mem_flatMap.mpr
      ⟨s,hs,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨sub,hsub,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩)⟩
  obtain ⟨q,hq⟩ := six_has_readout cut ls rs live
  have named := congrFun (six_physical_named cut ls rs (sixMove cut ls rs base)) q
  change sixMergedWord cut ls rs v (sixName cut ls rs q) = sixMove cut ls rs base q at named
  rw [hq] at named
  change sixMergedWord cut ls rs v key = _
  rw [named, measuredEndpoint]
  rw [show (fun i => v (.early s.id (sub.map Fin.val) j
      (slotAddress (slotReceivers cut s rs) i))) =
      (fun d => v (.early s.id (sub.map Fin.val) j d)) ∘
        slotAddress (slotReceivers cut s rs) by rfl, slot_parity]
  have baseAt := six_merge_named cut ls rs v q
  change base q = xor (v (sixName cut ls rs q)) _ at baseAt
  rw [hq] at baseAt
  have parityAt : base q =
      parity ((none :: (slotReceivers cut s rs).map some).map
        (fun d => v (.early s.id (sub.map Fin.val) j d))) := by
    simpa only [key, recipients, select_self ls nd s hs, List.flatMap_singleton,
      List.map_cons, List.map_map, Function.comp_def, toDestination, parity, List.foldr_cons] using baseAt
  change sixMove cut ls rs base q =
    xor (parity ((none :: (slotReceivers cut s rs).map some).map
      (fun d => v (.early s.id (sub.map Fin.val) j d))))
      (bit (selected st (fun w => decide (tap w = some key))) v)
  rw [← parityAt]
  by_cases he : key ∈ earlyNames st
  · let e : Early st := ⟨key,he⟩
    have same : q = .inr e := six_raw_injective cut ls rs hq
    subst q
    change xor (base (.inr e)) (eval (rows st e) (fun l => base (.inl (.inl l)))) =
      xor (base (.inr e)) _
    apply congrArg (xor _)
    have late : (fun l : Late st => base (.inl (.inl l))) = v ∘ Subtype.val :=
      funext (six_late_merge cut ls rs v)
    rw [late]
    exact selected_value st e v
  · have none : selected st (fun w => decide (tap w = some key)) = [] := by
      unfold selected
      rw [List.filter_eq_nil_iff.mpr ?_]; rfl
      intro sw hw on
      exact he (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨sw,hw,of_decide_eq_true on⟩))
    have stable : sixMove cut ls rs base q = base q := by
      cases q with
      | inl p => rfl
      | inr e =>
        change e.val = key at hq
        exact False.elim (he (hq ▸ e.property))
    rw [stable,none]
    simp [bit,parity]

private theorem bit_congr {T : Type*} (edges : PreparationGraph.Edges T) (x y : T → Bool)
    (agree : ∀ p ∈ edges, x p.1 = y p.1 ∧ x p.2 = y p.2) : bit edges x = bit edges y := by
  unfold bit
  apply congrArg parity
  apply List.map_congr_left
  intro p hp
  rw [(agree p hp).1, (agree p hp).2]

private theorem matching_bound (n : ℕ) (positive : 0 < n) (odd flip : Bool) {e : ℕ × ℕ}
    (h : e ∈ matching n odd flip) : e.1 < n ∧ e.2 < n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have hi := List.mem_range.mp hj
  constructor
  · change 2*j < n; omega
  · cases flip <;> exact Nat.mod_lt _ positive

/-- The left matching choice uses the pre-shear Bell coordinates. The right
switches use their unchanged station coordinates on the same raw word. -/
theorem six_weighted_physical_graph (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (record v : Wire → Bool) :
    let ss := sixSwitches cut ls rs
    let z := sixMergedWord cut ls rs v
    weightedGraph (Efficient.block outer cut ls rs prev).rows record v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i record)
        (fun s sub i => z (.early s.id (sub.map Fin.val) i none)))
        (bit (selected ss (controls outer ls rs prev record)) z) := by
  intro ss z
  rw [six_weighted_regroup]
  apply congrArg₂ xor
  · unfold leftChoices total
    apply congrArg parity
    apply List.map_congr_left; intro s hs
    apply congrArg parity
    apply List.map_congr_left; intro sub hsub
    apply congrArg (subsetFlip s _ sub && ·)
    unfold subsetDifference
    apply bit_congr
    intro e he
    have bound := (List.mem_append.mp he).elim
      (matching_bound _ (by positivity) _ _) (matching_bound _ (by positivity) _ _)
    have same (i : ℕ) (hi : i < 2^s.axes.length) :
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) i v =
          z (.early s.id (sub.map Fin.val) i none) :=
      (six_merged_early cut ls rs v s hs leftUnique sub hsub ⟨i,hi⟩).symm
    exact ⟨same _ bound.1, same _ bound.2⟩
  · apply bit_congr
    intro e he
    obtain ⟨sw,hs,he⟩ := List.mem_flatMap.mp he
    have mem := (List.mem_filter.mp hs).1
    have inL (w : Wire) (hw : w ∈ [e.1,e.2]) : w ∈ lateNames ss :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨sw,mem,List.mem_flatMap.mpr ⟨e,he,hw⟩⟩)
    exact ⟨(six_merged_station cut ls rs v _ (inL _ (by simp))).symm,
      (six_merged_station cut ls rs v _ (inL _ (by simp))).symm⟩

/-- The fixed graph implemented on optimized raw qubits is the parity of the
emitted fixed-edge list on their named assignment. -/
theorem six_fixed_graph_phase (x : SixRaw cut ls rs → Bool) :
    let ss := sixSwitches cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let ambient := sixReadouts cut ls rs
    GraphPhase.phase (Preparation.first ss es ambient) (Preparation.second ss es ambient) x =
      Slots.phase (bit es (sixPhysicalWord cut ls rs x)) := by
  intro ss es ambient
  have h := graph_value ss es ambient (sixPhysicalWord cut ls rs x)
  change GraphPhase.phase _ _ (sixPhysicalWord cut ls rs x ∘ sixName cut ls rs) = _ at h
  rwa [six_physical_named] at h

private theorem phase_add (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

/-- The fixed native phase and the arity-ten row phase combine on the actual
numbered pre-shear graph word, before applying the readout Hadamards. -/
theorem six_merged_graph_factor (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (record v : Wire → Bool) :
    let ss := sixSwitches cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let ambient := sixReadouts cut ls rs
    let z := sixMergedWord cut ls rs v
    let chosen := selected ss (controls outer ls rs prev record)
    let leftBit := leftChoices ls (fun s i => leftLabel outer prev s i record)
      (fun s sub i => z (.early s.id (sub.map Fin.val) i none))
    GraphPhase.phase (Preparation.first ss es ambient) (Preparation.second ss es ambient)
        (sixMove cut ls rs (sixMerge cut ls rs (v ∘ sixSlotName cut ls rs))) *
      Slots.phase (weightedGraph (Efficient.block outer cut ls rs prev).rows record v) =
        Slots.phase (bit (es ++ chosen) z) * Slots.phase leftBit := by
  dsimp only
  rw [six_fixed_graph_phase, six_weighted_physical_graph cut ls rs outer prev leftUnique,
    PreparationGraph.bit_append]
  simp only [sixMergedWord, phase_add]
  ac_rfl


/-- Name an arbitrary physical slot assignment, with zero outside the block. -/
def sixSlotWord (x : SixRaw cut ls rs ⊕ SixPort cut ls rs → Bool) : Wire → Bool :=
  Function.extend (sixSlotName cut ls rs) x (fun _ => false)

theorem six_slot_word_named (leftUnique : (ls.map OldSite.id).Nodup) (rightUnique : (rs.map OldSite.id).Nodup)
    (x : SixRaw cut ls rs ⊕ SixPort cut ls rs → Bool) :
    sixSlotWord cut ls rs x ∘ sixSlotName cut ls rs = x :=
  funext (fun q => (six_names_injective cut ls rs leftUnique rightUnique).extend_apply x (fun _ => false) q)

/-- The row phase depends only on the physical raw and recipient slots. -/
theorem six_weighted_congr (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (record v w : Wire → Bool)
    (same : v ∘ sixSlotName cut ls rs = w ∘ sixSlotName cut ls rs) :
    weightedGraph (Efficient.block outer cut ls rs prev).rows record v =
      weightedGraph (Efficient.block outer cut ls rs prev).rows record w := by
  simp only [six_weighted_physical_graph cut ls rs outer prev leftUnique, sixMergedWord, same]

/-- The native Junction weight on the six-qubit physical block after its
forward cubic clock, evaluated before the final Hadamards. -/
def sixWeightedState (outer : A → Bool) (prev : Frames A) (record : Wire → Bool)
    (ψ : Ket (SixRaw cut ls rs)) : Ket (SixBlockWire cut ls rs) :=
  fun w => Slots.phase (weightedGraph (Efficient.block outer cut ls rs prev).rows record
    (sixSlotWord cut ls rs (w ∘ Sum.inl))) *
      run (sixBlockClocks cut ls rs false).program (cleanInput (cleanInput ψ)) w

abbrev sixLeftBit (outer : A → Bool) (ls : List (OldSite A)) (prev : Frames A) (record x : Wire → Bool) :=
  leftChoices ls (fun s i => leftLabel outer prev s i record)
    (fun s sub i => x (.early s.id (sub.map Fin.val) i none))

/-- Before readout the native cubic and Junction phases can be placed
together inside the slot encoder. Both phases act on pre-shear coordinates. -/
theorem six_weighted_state_encoded (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (rightUnique : (rs.map OldSite.id).Nodup)
    (record : Wire → Bool) (ψ : Ket (SixRaw cut ls rs)) :
    let es := Efficient.defaultEdges cut ls rs
    let chosen := selected (sixSwitches cut ls rs) (controls outer ls rs prev record)
    sixWeightedState cut ls rs outer prev record ψ =
      cleanInput (encoded (fun p : SixPort cut ls rs => p.1) (fun x =>
        let y := sixMove cut ls rs x
        let z := sixPhysicalWord cut ls rs y
        Slots.phase (bit (es ++ chosen) z) * Slots.phase (sixLeftBit outer ls prev record z) * ψ y)) := by
  dsimp only
  unfold sixWeightedState
  rw [six_block_clock_exact]
  funext w
  unfold cleanInput
  split
  · let v := sixSlotWord cut ls rs (w ∘ Sum.inl)
    have equal := six_merged_graph_factor cut ls rs outer prev leftUnique record v
    have named := six_slot_word_named cut ls rs leftUnique rightUnique (w ∘ Sum.inl)
    unfold sixMergedWord at equal
    change v ∘ sixSlotName cut ls rs = w ∘ Sum.inl at named
    rw [named] at equal
    rw [encoded_value, encoded_value]
    rw [← equal]
    ring
  · simp

/-- The exact native slot Hadamards give zero when any receiving bit disagrees
with its original raw site. On support, the normalized coefficient uses the
full switched probe graph and the left Bell matching on the pre-shear word. -/
theorem six_slotted_contraction (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (rightUnique : (rs.map OldSite.id).Nodup)
    (record out native : Wire → Bool) (ψ : Ket (SixRaw cut ls rs))
    (switches : ∀ sw ∈ sixSwitches cut ls rs,
      nativeSwitch native sw.control = controls outer ls rs prev record sw.control) :
    let src := fun p : SixPort cut ls rs => p.1
    let obs := out ∘ sixSlotName cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let full := selected (sixSwitches cut ls rs) (splitControl out native)
    run (parallel [SignedCube.uniformLayer] []) (sixWeightedState cut ls rs outer prev record ψ)
      (Sum.elim obs (fun _ => false)) =
      if agrees src obs then
        ∑ x : SixRaw cut ls rs → Bool,
          let z := sixPhysicalWord cut ls rs x
          Slots.phase (bit (es ++ full) z) * Slots.phase (sixLeftBit outer ls prev record z) *
            ψ x * coefficient x (out ∘ sixName cut ls rs)
      else 0 := by
  dsimp only
  rw [six_weighted_state_encoded cut ls rs outer prev leftUnique rightUnique, logical_action]
  let ss := sixSwitches cut ls rs
  let es := Efficient.defaultEdges cut ls rs
  let ambient := sixReadouts cut ls rs
  let src := fun p : SixPort cut ls rs => p.1
  let obs := out ∘ sixSlotName cut ls rs
  let nm := sixName cut ls rs
  let ext := sixPhysicalWord cut ls rs
  let move := sixMove cut ls rs
  let perm := (moved_involution ss es ambient).toPerm _
  let f (x : SixRaw cut ls rs → Bool) :=
    Slots.phase (bit (es ++ selected ss (controls outer ls rs prev record)) (ext x)) *
      Slots.phase (sixLeftBit outer ls prev record (ext x)) * ψ x
  change cleanInput (run [SignedCube.uniformLayer] (encoded src (f ∘ move)))
      (Sum.elim obs (fun _ : SixWork cut ls rs => false)) = _
  rw [show cleanInput (run [SignedCube.uniformLayer] (encoded src (f ∘ move)))
      (Sum.elim obs (fun _ : SixWork cut ls rs => false)) = transform (encoded src (f ∘ move)) obs by
    simp only [cleanInput, Sum.elim_inr, implies_true, ite_true]
    rfl]
  rw [show transform (encoded src (f ∘ move)) = repeated src (transform (f ∘ move)) from
    transform_twice _]
  unfold repeated
  change (if agrees src obs then transform (f ∘ move) (out ∘ nm) else 0) = _
  split
  next support =>
    have taps : TapAgreement ss out := six_tap_agreement cut ls rs out support
    have chosen : selected ss (nativeSwitch native) = selected ss (controls outer ls rs prev record) := by
      unfold selected
      rw [List.filter_congr switches]
    rw [transform_sum]
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp perm (fun w => f (move w) * coefficient w (out ∘ nm))]
    apply Finset.sum_congr rfl
    intro x _
    have inverse : move (perm x) = x := moved_involution ss es ambient x
    change f (move (perm x)) * coefficient (move x) (out ∘ nm) = _
    rw [inverse]
    have phase := split_shear_edge_transfer ss es ambient out native (ext x) taps
    change Slots.phase _ * coefficient (ext x ∘ nm) (out ∘ nm) =
      Slots.phase _ * coefficient (move (ext x ∘ nm)) (out ∘ nm) * Slots.phase _ at phase
    have named : ext x ∘ nm = x := six_physical_named cut ls rs x
    rw [named, chosen] at phase
    unfold f
    rw [bit_append, phase_add]
    calc
      _ = (Slots.phase (bit es (ext x)) * coefficient (move x) (out ∘ nm) *
          Slots.phase (bit (selected ss (controls outer ls rs prev record)) (ext x))) *
          (Slots.phase (sixLeftBit outer ls prev record (ext x)) * ψ x) := by ring
      _ = _ := by rw [← phase]; ring
  · rfl


/-- A mismatched slot is impossible, independently of the native selector
values and the support of the private Fourier targets. -/
theorem six_slot_cut_zero (outer : A → Bool) (prev : Frames A)
    (leftUnique : (ls.map OldSite.id).Nodup) (rightUnique : (rs.map OldSite.id).Nodup)
    (record out : Wire → Bool) (ψ : Ket (SixRaw cut ls rs))
    (mismatch : ¬ agrees (fun p : SixPort cut ls rs => p.1) (out ∘ sixSlotName cut ls rs)) :
    run (parallel [SignedCube.uniformLayer] []) (sixWeightedState cut ls rs outer prev record ψ)
      (Sum.elim (out ∘ sixSlotName cut ls rs) (fun _ => false)) = 0 := by
  rw [six_weighted_state_encoded cut ls rs outer prev leftUnique rightUnique, logical_action]
  let src := fun p : SixPort cut ls rs => p.1
  have cut_twice (f : Ket (SixRaw cut ls rs)) : run [SignedCube.uniformLayer] (encoded src f) =
      repeated src (transform f) := transform_twice _
  rw [cut_twice]
  have no : ¬ agrees src (out ∘ sixSlotName cut ls rs) := mismatch
  simp [cleanInput, repeated, no]

/-- On the actual optimized Fourier writes, all noncanonical native selector
values in the Fourier-contracted graph come from the adaptive record. -/
theorem six_recorded_contraction (outer : A → Bool) (prev : Frames A)
    (unique : ((ls ++ rs).map OldSite.id).Nodup) (record out : Wire → Bool) (ψ : Ket (SixRaw cut ls rs))
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
       (· ∈ Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows))
       (Efficient.block outer cut ls rs prev).rows record) :
    let src := fun p : SixPort cut ls rs => p.1
    let obs := out ∘ sixSlotName cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let full := selected (sixSwitches cut ls rs) (Adaptive.record record out)
    run (parallel [SignedCube.uniformLayer] []) (sixWeightedState cut ls rs outer prev record ψ)
      (Sum.elim obs (fun _ => false)) =
      if agrees src obs then
        ∑ x : SixRaw cut ls rs → Bool,
          let z := sixPhysicalWord cut ls rs x
          Slots.phase (bit (es ++ full) z) * Slots.phase (sixLeftBit outer ls prev record z) *
            ψ x * coefficient x (out ∘ sixName cut ls rs)
      else 0 := by
  have nd : (ls.map OldSite.id ++ rs.map OldSite.id).Nodup := by simpa only [List.map_append] using unique
  have switches := six_native_row_agreement outer cut ls rs prev record out unique writes
  have controls : splitControl out (Adaptive.record record out) = Adaptive.record record out := by
    funext w
    cases w <;> rfl
  simpa only [controls] using six_slotted_contraction cut ls rs outer prev
    nd.of_append_left nd.of_append_right record out (Adaptive.record record out) ψ switches

end

end DepthReduction.Efficient.ProbeSix
