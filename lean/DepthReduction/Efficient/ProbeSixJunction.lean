module

public import DepthReduction.Efficient.ProbeSixJobs
public import DepthReduction.Efficient.SixCubicTransfer
public import DepthReduction.BlockExternal

/-! # The six-qubit graph factors in the emitted junction bank -/

public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Junction PreparationGraph Pairing Preparation External
open ProbeProgram.Links
open Pairing.Shear Slots Pairing.Preparation.SlotSupport

variable {A : Type} [DecidableEq A]

/-- The physically placed CZ and controlled-CZ phases use the same five
ordered edges as the resource preparation and the symbolic switch rows.
Selector and computational graph words may vary independently. -/
theorem native_job_graph_bits (cut : A → Bool) (ls rs : List (OldSite A))
    (j : Jobs cut ls rs) (r x : Wire → Bool) :
    let t := jobSelectors cut ls rs j
    let edges := (jobProbe cut ls rs j).edges t
    eval (signs (List.finRange t.length)) (Sum.elim (r ∘ t.get) (jobWord cut ls rs j x)) =
      bit (fixedEdges edges ++ selected (switchedEdges edges) r) x := by
  dsimp only
  rw [signs_graph, CubicPreparation.fixed_and_switched]
  let t := jobSelectors cut ls rs j
  let probe := jobProbe cut ls rs j
  have e₀ : probe.e false = jobAddress cut ls rs j 0 := rfl
  have e₁ : probe.e true = jobAddress cut ls rs j 1 := rfl
  have f₀ : probe.f false = jobAddress cut ls rs j 2 := rfl
  have f₁ : probe.f true = jobAddress cut ls rs j 3 := rfl
  have s₀ : probe.s false = jobAddress cut ls rs j 4 := rfl
  have s₁ : probe.s true = jobAddress cut ls rs j 5 := rfl
  change Probe.graphBit addresses ((List.finRange t.length).map Sum.inl) (Sum.elim (r ∘ t.get) (jobWord cut ls rs j x)) =
    parity ((probe.edges t).map fun (c,a,b) => ((c.map r).getD true) && x a && x b)
  simp [Probe.graphBit, Probe.edges, addresses, e₀, e₁, f₀, f₁, s₀, s₁, jobWord,
    List.getElem?_map, Option.map_map, Function.comp_def]
  have copy (i : ℕ) : (((List.finRange t.length)[i]?).map (fun p => r t[p.val])).getD true =
      ((t[i]?).map r).getD true := selector_copy t r i
  rw [copy 0, copy 1, copy 2]

/-- The external detector switches and the left matching choice are exactly
what the emitted arity-ten Junction rows evaluate. -/
theorem six_weighted_regroup (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (record v : Wire → Bool) :
    let ss := CubicPreparation.sixSwitches cut ls rs
    weightedGraph (Efficient.block outer cut ls rs prev).rows record v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i record) (fun s sub j =>
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j v))
        (bit (selected ss (controls outer ls rs prev record)) v) :=
  weighted_regroup_for outer cut ls rs prev (CubicPreparation.sixSwitches cut ls rs)
    (fun s => frame s (right cut ls s)) record v

/-- Transfer the tapped switches into the cubic preparation and the remaining
switches into the emitted Junction graph. The left matching correction is
kept explicit. The two hypotheses describe compatibility of the physical
selector word with the tapped copies and the emitted row labels. -/
theorem six_graph_into_junction (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (r record x : Wire → Bool)
    (tapAgree : CubicPreparation.TapAgreement (CubicPreparation.sixSwitches cut ls rs) r)
    (rowAgree : ∀ s ∈ CubicPreparation.sixSwitches cut ls rs,
      CubicPreparation.nativeSwitch r s.control = controls outer ls rs prev record s.control) :
    let ss := CubicPreparation.sixSwitches cut ls rs
    let es := Efficient.defaultEdges cut ls rs
    let ambient := CubicPreparation.sixReadouts cut ls rs
    let nm := CubicPreparation.sixName cut ls rs
    let leftBit := leftChoices ls (fun s i => leftLabel outer prev s i record)
      (fun s sub j => measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j x)
    phase (bit (es ++ selected ss r) x) * coefficient (x ∘ nm) (r ∘ nm) =
      phase (bit es x) * coefficient (moved ss es ambient (x ∘ nm)) (r ∘ nm) *
        (phase leftBit * phase (weightedGraph (Efficient.block outer cut ls rs prev).rows record x)) := by
  dsimp only
  rw [CubicPreparation.six_shear_edge_transfer cut ls rs r x tapAgree, six_weighted_regroup]
  have same : selected (CubicPreparation.sixSwitches cut ls rs) (CubicPreparation.nativeSwitch r) =
      selected (CubicPreparation.sixSwitches cut ls rs) (controls outer ls rs prev record) := by
    unfold selected
    rw [List.filter_congr rowAgree]
  rw [same]
  have cancel (a b : Bool) : phase b = phase a * phase (xor a b) := by
    cases a <;> cases b <;> norm_num [phase]
  rw [← cancel]

end DepthReduction.Efficient.ProbeSix
