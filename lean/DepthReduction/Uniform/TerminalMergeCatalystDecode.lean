module

public import DepthReduction.Uniform.TerminalMergeCatalystLoad

/-! # Decoding simultaneous source-numbered catalyst template rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- The placed template row on one physical catalyst site. -/
def placedCanonicalTemplateLayer (a : CatalystSite s.chain) (clock : ℕ) : Layer (Fin (CanonicalMergeWidth s)) :=
  (canonicalTemplateLayer (catalystSiteArity a-1) clock).rename (canonicalNumberedSitePlace s h rows order old inj a)

private theorem templateCodes_decodeGates (a : CatalystSite s.chain) (clock : ℕ) :
    (placedCanonicalTemplateCodes s h rows order old inj a clock).mapM (GateCode.decode (CanonicalMergeWidth s)) =
      some (placedCanonicalTemplateLayer s h rows order old inj a clock).gates := by
  let e := canonicalNumberedSitePlace s h rows order old inj a
  let f := fun v => if hit : v < CatalystTemplateWidth (catalystSiteArity a-1) then (e ⟨v,hit⟩).val else 0
  have atWire (i : Fin (CatalystTemplateWidth (catalystSiteArity a-1))) : f i.val = (e i).val := by
    change (if hit : i.val < _ then (e ⟨i.val,hit⟩).val else 0) = _
    rw [dite_eq_left i.isLt]
  change (((canonicalTemplateLayer (catalystSiteArity a-1) clock).gates.map GateCode.encode).map
    (GateCode.mapWires f)).mapM _ = some ((canonicalTemplateLayer (catalystSiteArity a-1) clock).gates.map (Gate.rename e))
  generalize (canonicalTemplateLayer (catalystSiteArity a-1) clock).gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.map_cons,List.mapM_cons,GateCode.decode_mapWires_encode f e atWire,ih]
    rfl

private theorem templateLayer_support (a : CatalystSite s.chain) (clock : ℕ)
    (g : Gate (Fin (CanonicalMergeWidth s))) (hg : g ∈ (placedCanonicalTemplateLayer s h rows order old inj a clock).gates)
    {w : Fin (CanonicalMergeWidth s)} (hw : w ∈ g.support) :
    ∃ u : CanonicalSiteWires a, canonicalSiteFamilyPlace s h rows order old inj ⟨a,u⟩ = w := by
  change g ∈ (canonicalTemplateLayer _ _).gates.map (Gate.rename (canonicalNumberedSitePlace s h rows order old inj a)) at hg
  obtain ⟨g₀,_,rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hw
  obtain ⟨v,_,hit⟩ := Finset.mem_map.mp hw
  exact ⟨(Fintype.equivFin _).symm v,hit⟩

private theorem templateLayers_disjoint (a b : CatalystSite s.chain) (apart : a ≠ b) (clock : ℕ)
    (g : Gate (Fin (CanonicalMergeWidth s))) (hg : g ∈ (placedCanonicalTemplateLayer s h rows order old inj a clock).gates)
    (f : Gate (Fin (CanonicalMergeWidth s))) (hf : f ∈ (placedCanonicalTemplateLayer s h rows order old inj b clock).gates) :
    Disjoint g.support f.support := by
  apply Finset.disjoint_left.mpr
  intro w wg wf
  obtain ⟨u,hu⟩ := templateLayer_support s h rows order old inj a clock g hg wg
  obtain ⟨v,hv⟩ := templateLayer_support s h rows order old inj b clock f hf wf
  exact apart (congrArg Sigma.fst ((canonicalSiteFamilyPlace s h rows order old inj).injective (hu.trans hv.symm)))

/-- The simultaneous template row has disjoint supports over the whole roster. -/
def combinedCanonicalTemplateLayer (sites : List (CatalystSite s.chain)) (nd : sites.Nodup) (clock : ℕ) :
    Layer (Fin (CanonicalMergeWidth s)) :=
  ⟨sites.flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a clock).gates), by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => (placedCanonicalTemplateLayer s h rows order old inj a clock).disjoint,?_⟩
    exact nd.imp (fun apart _ hg _ hf => templateLayers_disjoint s h rows order old inj _ _ apart clock _ hg _ hf)⟩

/-- The source emitter's full template clock decodes to the simultaneous row. -/
theorem combinedCanonicalTemplateLayer_decode (sites : List (CatalystSite s.chain)) (nd : sites.Nodup) (clock : ℕ) :
    decodeClock (CanonicalMergeWidth s) (sites.flatMap (fun a => placedCanonicalTemplateCodes s h rows order old inj a clock)) =
    some (combinedCanonicalTemplateLayer s h rows order old inj sites nd clock) := by
  have gates : (sites.flatMap (fun a => placedCanonicalTemplateCodes s h rows order old inj a clock)).mapM
      (GateCode.decode (CanonicalMergeWidth s)) =
      some (sites.flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a clock).gates)) := by
    clear nd
    induction sites with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,templateCodes_decodeGates,ih]
      rfl
  unfold decodeClock
  rw [gates]
  have disjoint : (sites.flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a clock).gates)).Pairwise
      (fun g f => Disjoint g.support f.support) := (combinedCanonicalTemplateLayer s h rows order old inj sites nd clock).disjoint
  change (if x : (sites.flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a clock).gates)).Pairwise
    (fun g f => Disjoint g.support f.support) then some (⟨_,x⟩ : Layer (Fin (CanonicalMergeWidth s))) else none) = _
  rw [dite_eq_left disjoint]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
