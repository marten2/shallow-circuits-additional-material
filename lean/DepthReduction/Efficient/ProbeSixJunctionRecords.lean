module

public import DepthReduction.Efficient.ProbeSixJunction
public import DepthReduction.AdaptiveSelectors

/-! # Native selector records of the six-qubit Junction -/

public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Junction Pairing Preparation External Shear SlotSupport

variable {A : Type} [DecidableEq A]

private theorem row_targets_labels (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) :
    (Efficient.block outer cut ls rs prev).rows.map (fun r => (r.label,r.targets)) =
      (makeBlock outer cut ls rs prev).rows.map (fun r => (r.label,r.targets)) := by
  simp only [Efficient.block, makeBlock, assembleBlock, List.map_append, List.map_flatMap, List.map_map,
    Function.comp_def]
  rfl

theorem six_target_names (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A) :
    Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows =
      Pairing.Fourier.targetNames (makeBlock outer cut ls rs prev).rows := by
  simpa only [Pairing.Fourier.targetNames, List.flatMap_map, Function.comp_def] using
    congrArg (fun rows => (rows.flatMap Prod.snd).toFinset) (row_targets_labels outer cut ls rs prev)

/-- Moving from the routed graph to the six-qubit graph preserves the actual
Fourier writes of the Junction. -/
theorem six_fourier_labels {B : Type} (wire : B → Wire) (outer cut : A → Bool)
    (ls rs : List (OldSite A)) (prev : Frames A) (record : Wire → Bool) :
    Junction.Fourier.labels wire (Efficient.block outer cut ls rs prev).rows record =
      Junction.Fourier.labels wire (makeBlock outer cut ls rs prev).rows record := by
  funext w
  simpa only [Junction.Fourier.labels, List.map_map, Function.comp_def] using
    congrArg (fun rows => parity (rows.map fun (p,t) => eval p record && Junction.Fourier.mask wire t w))
      (row_targets_labels outer cut ls rs prev)

private def collapsed (out : Wire → Bool) (w : Wire) : Bool := out ((tap w).getD w)

private theorem collapsed_destination (out : Wire → Bool) (w : Wire) (dst : SiteId) :
    collapsed out (toDestination w dst) = collapsed out w := by
  cases w <;> rfl

private theorem record_collapsed_none (v out : Wire → Bool) (w : Wire) (ht : tap w = none) :
    Adaptive.record v (collapsed out) w = Adaptive.record v out w := by
  cases w <;> first | rfl | cases ht

private theorem record_collapsed_some (v out : Wire → Bool) (w loc : Wire) (ht : tap w = some loc) :
    Adaptive.record v (collapsed out) w = collapsed out loc := by
  cases w <;> cases ht <;> rfl

/-- On the actual Fourier write support, the untapped native switches are
exactly the emitted Junction row controls. The tapped controls have their
separate agreement condition on the six-qubit slot support. -/
theorem six_native_row_agreement (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v out : Wire → Bool) (unique : ((ls ++ rs).map OldSite.id).Nodup)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows))
      (Efficient.block outer cut ls rs prev).rows v) :
    ∀ s ∈ CubicPreparation.sixSwitches cut ls rs,
      CubicPreparation.nativeSwitch (Adaptive.record v out) s.control = controls outer ls rs prev v s.control := by
  intro s member
  obtain ⟨old,hOld,stamp⟩ := CubicPreparation.six_switch_control_origin cut ls rs member
  have slots : agrees (fun p : Port cut ls rs => p.1) (collapsed out ∘ names cut ls rs) := by
    intro p
    change collapsed out (portName cut ls rs p) = collapsed out (paperName cut ls rs p.1)
    let w := paperName cut ls rs p.1
    let dst := (recipients cut ls rs w).get p.2
    exact collapsed_destination out w dst
  have old_writes : collapsed out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames (makeBlock outer cut ls rs prev).rows)) (makeBlock outer cut ls rs prev).rows v := by
    funext w
    have hSix : w.val ∈ Pairing.Fourier.targetNames (Efficient.block outer cut ls rs prev).rows :=
      (six_target_names outer cut ls rs prev).symm ▸ w.property
    have known := congrFun writes (⟨w.val,hSix⟩ : Pairing.Fourier.Target (Efficient.block outer cut ls rs prev).rows)
    have same : collapsed out w.val = out w.val := by
      obtain ⟨site,_,i,dest,h⟩ := Pairing.Fourier.target_origin outer cut ls rs prev w.property
      rw [h]
      rfl
    change collapsed out w.val = Junction.Fourier.labels Subtype.val (makeBlock outer cut ls rs prev).rows v w
    rw [same, ← six_fourier_labels
      (fun q : Pairing.Fourier.Target (makeBlock outer cut ls rs prev).rows => q.val) outer cut ls rs prev v]
    exact known
  have recorded := Adaptive.switch_record outer cut ls rs prev v (collapsed out) unique slots old_writes old hOld
  rw [stamp] at recorded
  cases tap_on : tap s.control with
  | none =>
    rw [record_collapsed_none v out s.control tap_on] at recorded
    simpa [CubicPreparation.nativeSwitch, tappedSwitch, tap_on] using recorded.symm
  | some loc =>
    rw [record_collapsed_some v out s.control loc tap_on] at recorded
    have h : xor (controls outer ls rs prev v s.control) (collapsed out loc) = collapsed out loc := by
      simpa [tappedSwitch,tap_on] using recorded
    have cancellation (a b : Bool) (e : xor a b = b) : a = false := by cases a <;> cases b <;> simp_all
    simp [CubicPreparation.nativeSwitch, tap_on, cancellation _ _ h]

end DepthReduction.Efficient.ProbeSix
