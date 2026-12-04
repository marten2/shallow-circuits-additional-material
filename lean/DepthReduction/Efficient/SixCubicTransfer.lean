module

public import DepthReduction.Efficient.DirectSixCubicBlock
public import DepthReduction.BlockContraction

/-! # Transfer switched detector edges through the cubic shear -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Pairing Pairing.Preparation Pairing.Shear Pairing.Preparation.SlotSupport
open PreparationGraph Junction SiteCompiler

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Native write and Z labels remain in the sign bank. The other selectors
are absorbed by the Fourier-conjugated write. -/
def nativeSwitch (r : Wire → Bool) (w : Wire) : Bool := (tap w).isNone && r w

/-- The physical selector values must agree with the canonical early wire
whenever the selector denotes a receiving copy. -/
def TapAgreement (ss : List Switch) (r : Wire → Bool) : Prop :=
  ∀ sw ∈ ss, ∀ q, tap sw.control = some q → r sw.control = r q

/-- Selectors and graph coordinates can be supplied on different branches
of the Fourier sum. This version retains both assignments explicitly. -/
theorem fixed_and_switched (es : List (Option Wire × (Wire × Wire))) (r x : Wire → Bool) :
    bit (fixedEdges es ++ selected (switchedEdges es) r) x =
      parity (es.map fun (c,a,b) => ((c.map r).getD true) && x a && x b) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨_|c,a,b⟩
    · simpa [fixedEdges,switchedEdges,selected,bit,parity,Bool.and_assoc] using
        congrArg (xor (x a && x b)) ih
    · cases hc : r c
      · simpa [fixedEdges,switchedEdges,selected,parity,hc] using ih
      · have fixed : fixedEdges ((some c,(a,b)) :: es) = fixedEdges es := by simp [fixedEdges]
        have active : selected (switchedEdges ((some c,(a,b)) :: es)) r =
            (a,b) :: selected (switchedEdges es) r := by simp [switchedEdges, selected, hc]
        have head : bit ((a,b) :: selected (switchedEdges es) r) x =
            xor (x a && x b) (bit (selected (switchedEdges es) r) x) := rfl
        rw [fixed, active, bit_append, head, Bool.xor_left_comm, ← bit_append, ih]
        simp [parity,hc]

theorem selected_tap_partition (ss : List Switch) (r x : Wire → Bool)
    (agrees : TapAgreement ss r) :
    bit (selected ss r) x = xor (bit (selected ss (tappedSwitch r)) x)
      (bit (selected ss (nativeSwitch r)) x) := by
  induction ss with
  | nil => rfl
  | cons sw ss ih =>
    have tail := ih fun s hs => agrees s (List.mem_cons_of_mem _ hs)
    cases ht : tap sw.control with
    | none =>
      cases hc : r sw.control
      · simpa [selected,tappedSwitch,nativeSwitch,ht,hc] using tail
      · simpa [selected,tappedSwitch,nativeSwitch,ht,hc,bit_append,
          Bool.xor_assoc,Bool.xor_left_comm] using congrArg (xor (bit sw.difference x)) tail
    | some q =>
      have equal := agrees sw (List.mem_cons_self ..) q ht
      cases hc : r q
      · simpa [selected,tappedSwitch,nativeSwitch,ht,hc,equal] using tail
      · simpa [selected,tappedSwitch,nativeSwitch,ht,hc,equal,bit_append,
          Bool.xor_assoc] using congrArg (xor (bit sw.difference x)) tail

private theorem phase_xor (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

/-- The fully controlled edge sign equals the fixed graph and the native
selector rows after the triangular write changes the Fourier coefficient.
No separate controlled-edge detector program is needed for this kernel. -/
theorem shear_edge_transfer (ss : List Switch) (es : Edges Wire) (ambient : Finset Wire)
    (r x : Wire → Bool) (agree : TapAgreement ss r) :
    let nm := name ss es ambient
    Slots.phase (bit (es ++ selected ss r) x) * coefficient (x ∘ nm) (r ∘ nm) =
      Slots.phase (bit es x) * coefficient (moved ss es ambient (x ∘ nm)) (r ∘ nm) *
        Slots.phase (bit (selected ss (nativeSwitch r)) x) := by
  dsimp only
  rw [bit_append, selected_tap_partition ss r x agree, phase_xor, phase_xor,
    shear_coefficient ss es ambient]
  ring

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- The graph selector's addressed receiving copy agrees with its early
coordinate on every supported Fourier record. -/
theorem six_tap_agreement (r : Wire → Bool)
    (copies : ∀ p : SixPort cut ls rs, r (sixPortName cut ls rs p) = r (sixName cut ls rs p.1)) :
    TapAgreement (sixSwitches cut ls rs) r := by
  intro sw hsw loc tapped
  obtain ⟨old,hold,control⟩ := six_switch_control_origin cut ls rs hsw
  obtain ⟨rec,hrec,h⟩ := List.mem_flatMap.mp hold
  obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨trans,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨w,hop⟩,hw,he⟩ := List.mem_map.mp h
  have same : sw.control = w := control.symm.trans (congrArg Switch.control he.symm)
  rw [same] at tapped ⊢
  obtain ⟨⟨a,k⟩,ha,eq⟩ := List.mem_map.mp hw
  cases eq
  let site := right cut ls rec
  let t := (site.terms sub).get j
  have literal : w ∈ t := List.fst_mem_of_mem_zipIdx ha
  have ht : t ∈ site.terms sub := List.get_mem ..
  obtain ⟨axis,_,ht⟩ := List.mem_flatMap.mp ht
  rcases inherited_origin cut ls rec axis t ht with direct | ⟨edge,ne,source⟩
  · have isWrite : w = Wire.write rec.id axis none := List.mem_singleton.mp (direct ▸ literal)
    rw [isWrite] at tapped
    cases tapped
  · obtain ⟨sender,hsender,owns,contact⟩ := edge
    have side : AtReceiver sender.id rec.id w := owns.symm ▸ source _ literal
    have receives : rec.id ∈ slotReceivers cut sender rs := by
      apply List.mem_map.mpr
      exact ⟨rec,List.mem_filter.mpr ⟨hrec,(touches_iff cut sender rec).mpr contact⟩,rfl⟩
    have address : rec.id ∈ recipients cut ls rs loc ∧ toDestination loc rec.id = w := by
      cases w with
      | early id sub index dst =>
        obtain ⟨rfl,rfl⟩ : id = sender.id ∧ dst = some rec.id := side
        obtain rfl : Wire.early sender.id sub index none = loc := Option.some.inj tapped
        exact ⟨List.mem_flatMap.mpr ⟨sender,List.mem_filter.mpr ⟨hsender,by simp⟩,receives⟩,rfl⟩
      | dataExit id index dst =>
        obtain ⟨rfl,rfl⟩ : id = sender.id ∧ dst = some rec.id := side
        obtain rfl : Wire.dataExit sender.id index none = loc := Option.some.inj tapped
        exact ⟨List.mem_flatMap.mpr ⟨sender,List.mem_filter.mpr ⟨hsender,by simp⟩,receives⟩,rfl⟩
      | _ => simp [tap] at tapped
    have early : loc ∈ earlyNames (sixSwitches cut ls rs) := List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨sw,hsw,same.symm ▸ tapped⟩)
    let q : SixRaw cut ls rs := .inr ⟨loc,early⟩
    obtain ⟨idx,stamp⟩ := List.get_of_mem address.1
    let p : SixPort cut ls rs := ⟨q,idx⟩
    have key : sixPortName cut ls rs p = w := (congrArg (toDestination loc) stamp).trans address.2
    exact (congrArg r key.symm).trans (copies p)

/-- The required copy agreement follows from the support of the physical
Fourier slot encoder, even when another operation weights its raw outcomes. -/
theorem six_supported_taps (r : Wire → Bool) (f weight : Ket (SixRaw cut ls rs))
    (nz : transform (fun w => weight (merge (fun p : SixPort cut ls rs => p.1) w) *
      encoded (fun p : SixPort cut ls rs => p.1) f w)
      (r ∘ Sum.elim (sixName cut ls rs) (sixPortName cut ls rs)) ≠ 0) :
    TapAgreement (sixSwitches cut ls rs) r := by
  rw [encoded_cut] at nz
  apply six_tap_agreement cut ls rs r
  by_contra absent
  exact nz (ite_eq_right (show ¬ agrees (fun p : SixPort cut ls rs => p.1)
    (r ∘ Sum.elim (sixName cut ls rs) (sixPortName cut ls rs)) from absent))

/-- This is the switched-edge transfer for the exact switch list and fixed
matching graph emitted by the six-qubit compiler. -/
theorem six_shear_edge_transfer (r x : Wire → Bool) (agree : TapAgreement (sixSwitches cut ls rs) r) :
    let ss := sixSwitches cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let ambient := sixReadouts cut ls rs
    let nm := sixName cut ls rs
    Slots.phase (bit (es ++ selected ss r) x) * coefficient (x ∘ nm) (r ∘ nm) =
      Slots.phase (bit es x) * coefficient (moved ss es ambient (x ∘ nm)) (r ∘ nm) *
        Slots.phase (bit (selected ss (nativeSwitch r)) x) :=
  shear_edge_transfer _ _ _ r x agree

/-- The independent native selector values can be supplied without changing
the canonical output argument of the Fourier coefficient. -/
def splitControl (out native : Wire → Bool) (w : Wire) : Bool :=
  if (tap w).isNone then native w else out w

private theorem split_tapped (out native : Wire → Bool) :
    tappedSwitch (splitControl out native) = tappedSwitch out := by
  funext w
  cases w <;> rfl

private theorem split_native (out native : Wire → Bool) :
    nativeSwitch (splitControl out native) = nativeSwitch native := by
  funext w
  cases w <;> rfl

private theorem split_agreement (ss : List Switch) (out native : Wire → Bool)
    (h : TapAgreement ss out) : TapAgreement ss (splitControl out native) := by
  intro sw hw q tapOn
  have back : tap q = some q := by
    generalize sw.control = w at tapOn
    cases w <;> simp [tap] at tapOn
    all_goals rw [← tapOn]; rfl
  simpa [splitControl,tapOn,back] using h sw hw q tapOn

/-- This form distinguishes native data values from X-readout records.
The untapped native sign is the only switched-edge phase still owed by
the active bank after the cubic write. -/
theorem split_shear_edge_transfer (ss : List Switch) (es : Edges Wire) (ambient : Finset Wire)
    (out native x : Wire → Bool) (agree : TapAgreement ss out) :
    let nm := name ss es ambient
    Slots.phase (bit (es ++ selected ss (splitControl out native)) x) * coefficient (x ∘ nm) (out ∘ nm) =
      Slots.phase (bit es x) * coefficient (moved ss es ambient (x ∘ nm)) (out ∘ nm) *
        Slots.phase (bit (selected ss (nativeSwitch native)) x) := by
  dsimp only
  have split := selected_tap_partition ss (splitControl out native) x (split_agreement ss out native agree)
  rw [split_tapped,split_native] at split
  rw [bit_append,split,phase_xor,phase_xor,shear_coefficient ss es ambient]
  ring


end
end DepthReduction.Efficient.CubicPreparation
