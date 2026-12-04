module

public import DepthReduction.Efficient.ProbeSixLeftCut
public import DepthReduction.Efficient.ProbeSixFourierPorts

/-! # Occupied tuple support at the physical source and raw Bell addresses -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing RoundLayout CubicPreparation OccurrenceGraph
open Pairing.Preparation.SiteReadout
open Pairing.RoundEntrance.Placed (sourcePort)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- A receiving-site sign port has its original reflected sample bit on
the optimized raw layout. In particular this includes every exit bit. -/
theorem placed_right_sign (t : SignTuples ps) (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (unique : ((rightSites ps b).map OldSite.id).Nodup)
    (p : SignPorts ((rightSites ps b).get i).axes.length) :
    let k := innerCut ps cut b
    let ls := leftSites ps b
    let rs := rightSites ps b
    let raw := rightFourierPorts k ls rs unique (.inl ⟨i,p⟩)
    placedSampleWord ps cut t (.inl (.inl (sixRoundNamed ps cut ⟨b,.inl raw⟩))) =
      tupleInput (localTuple ps t ⟨b,.inr i⟩) p := by
  intro k ls rs raw
  let q : BlockSite ps := ⟨b,.inr i⟩
  have address :
      (Sum.inl (Sum.inl (sixRoundNamed ps cut ⟨b,.inl raw⟩)) : Physical ps cut) =
        oldWire ps cut (siteRaw ps cut q (signAt ps cut q p)) := by
    apply congrArg (Sum.inl ∘ Sum.inl)
    apply Subtype.ext
    exact (right_fourier_port_name k ls rs unique (.inl ⟨i,p⟩)).trans
      (signPorts_name k ls rs (.inr i) p).symm
  rw [address, placedSampleWord, (oldWire ps cut).injective.extend_apply]
  exact port_sample ps cut t q p

/-- The extraction exit of a receiving site is a spectator of the
initial odd-side Bell Hadamard. -/
theorem right_exit_no_hot (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (unique : ((rightSites ps b).map OldSite.id).Nodup)
    (d : Fin ((rightSites ps b).get i).axes.length) :
    let k := innerCut ps cut b
    let ls := leftSites ps b
    let rs := rightSites ps b
    let raw := rightFourierPorts k ls rs unique (.inl ⟨i,.inl d⟩)
    oneHotBellMask ps cut (.inl (.inl (sixRoundNamed ps cut ⟨b,.inl raw⟩))) = false := by
  intro k ls rs raw
  change BlockBasis.select false (sixName k ls rs raw) = false
  rw [right_fourier_port_name]
  rfl

/-- None of the native loader ports is a receiving site's extraction exit. -/
theorem right_exit_no_load (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (unique : ((rightSites ps b).map OldSite.id).Nodup)
    (d : Fin ((rightSites ps b).get i).axes.length) (g : RoundGroup ps) (p : LoadArea ps cut g) :
    let k := innerCut ps cut b
    let ls := leftSites ps b
    let rs := rightSites ps b
    let raw := rightFourierPorts k ls rs unique (.inl ⟨i,.inl d⟩)
    loadPort ps cut g p ≠ .inl (.inl (sixRoundNamed ps cut ⟨b,.inl raw⟩)) := by
  intro k ls rs raw eq
  have recorded : sixName k ls rs raw = .dataExit (rs.get i).id d none :=
    right_fourier_port_name k ls rs unique (.inl ⟨i,.inl d⟩)
  rcases p with side | ⟨p,side⟩
  · have same := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    change blockName ps cut (dataBlock ps cut g side) = sixName k ls rs raw at same
    rw [recorded, show blockName ps cut (dataBlock ps cut g side) =
      ProbeProgram.Load.dataName ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 side from
      ProbeProgram.Load.placement_name ..] at same
    cases same
  · rw [loadPort, embed_port] at eq
    have same := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
    change name ps cut (groupJobs ps cut ⟨g,p⟩) (eigenPort side) = sixName k ls rs raw at same
    rw [recorded] at same
    cases same

/-- Detector exits, including the spare legacy levels, begin in vacuum
in the actual sampled computational input. -/
theorem placed_sample_probe_exit_zero (t : SignTuples ps) (w : Named ps cut)
    {site : SiteId} {mask : List ℕ} {swap predicate : ℕ} {rail : Bool} {path : ℕ}
    (named : w.val = .probeExit site mask swap predicate rail path) :
    placedSampleWord ps cut t (.inl (.inl w)) = false := by
  unfold placedSampleWord
  by_cases old : (Sum.inl (Sum.inl w) : Physical ps cut) ∈ Set.range (oldWire ps cut)
  · obtain ⟨v|v,e⟩ := old
    · rw [← e, (oldWire ps cut).injective.extend_apply]
      apply sample_else
      rintro ⟨⟨o,c⟩,hit⟩
      have val : v.val = w.val := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj e))
      have same : choiName (siteId ps o) _ c = .probeExit site mask swap predicate rail path :=
        (congrArg Subtype.val (Sum.inl.inj hit)).trans (val.trans named)
      clear hit
      generalize (term ps o).length = n at c same
      cases n with
      | zero => exact nomatch c
      | succ n =>
        rcases c with (src|ex)|⟨m,j⟩
        · cases same
        · cases same
        · by_cases left : (siteId ps o).bank % 2 = 0 <;> simp [choiName,signName,left] at same
    · cases e
  · exact Function.extend_apply' _ _ _ old

/-- The physical sample can vary only on the entrance source wires and the
raw inputs of the cubic blocks. -/
theorem placed_sample_support (t : SignTuples ps) (w : Physical ps cut)
    (source : ∀ a : Axis ps, oldWire ps cut (sourcePort ps cut a) ≠ w)
    (raw : ∀ (b : PairIndex ps) (q : SixRoundRaw ps cut b),
      Sum.inl (Sum.inl (sixRoundNamed ps cut ⟨b,.inl q⟩)) ≠ w) :
    placedSampleWord ps cut t w = false := by
  unfold placedSampleWord
  by_cases h : w ∈ Set.range (oldWire ps cut)
  · obtain ⟨v,rfl⟩ := h
    rw [(oldWire ps cut).injective.extend_apply]
    apply sample_else
    rintro ⟨u,rfl⟩
    rcases choi_cases ps cut u with ⟨a,e⟩|⟨⟨b,i|i⟩,p,e⟩
    · exact source a (congrArg (oldWire ps cut) e.symm)
    · let k := innerCut ps cut b
      let ls := leftSites ps b
      let rs := rightSites ps b
      let q := sixLeftRaw k ls rs (bothUnique ps cut b) i (leftLayout k ls rs (bothUnique ps cut b) i p)
      apply raw b q
      rw [show choiAddress ps cut u = _ from e]
      apply congrArg (Sum.inl ∘ Sum.inl)
      apply Subtype.ext
      exact six_left_raw_name k ls rs _ i _
    · let k := innerCut ps cut b
      let ls := leftSites ps b
      let rs := rightSites ps b
      let unique : (rs.map OldSite.id).Nodup := (bothUnique ps cut b).sublist
        (by rw [List.map_append]; exact List.sublist_append_right _ _)
      let q := rightFourierPorts k ls rs unique (.inl ⟨i,p⟩)
      apply raw b q
      rw [show choiAddress ps cut u = _ from e]
      apply congrArg (Sum.inl ∘ Sum.inl)
      apply Subtype.ext
      change sixName k ls rs q = Preparation.paperName k ls rs (signAt ps cut ⟨b,.inr i⟩ p).val
      exact (right_fourier_port_name k ls rs unique (.inl ⟨i,p⟩)).trans
        (signPorts_name k ls rs (.inr i) p).symm
  · exact Function.extend_apply' _ _ _ h

/-- The sampled source basis padded with the right-hand factory vacuum. -/
def liftedSampleWord (t : SignTuples ps) : DirectFactoryReg ps cut → Bool :=
  (Sum.elim (Sum.elim (placedSampleWord ps cut t) (fun _ => false)) (fun _ => false)) ∘
    (factoryPadLayout ps cut).symm

theorem lifted_sample_basis (t : SignTuples ps) :
    liftFactoryState ps cut (reflectedState ps cut
      (tensor (NativeBank.basis (sampleWord ps cut (tupleSamples ps t))) (NativeBank.basis fun _ => false))) =
      NativeBank.basis (liftedSampleWord ps cut t) := by
  rw [reflected_sample_basis, liftFactoryState, Relay.vacuum, ← NativeBank.tensor_basis]
  funext x
  let e := factoryPadLayout ps cut
  have eq (y : FactoryProbe ps cut ⊕ FactoryPadding ps cut → Bool) :
      x ∘ e = y ↔ x = y ∘ e.symm := by
    constructor
    · intro h
      funext w
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm w)
    · intro h
      funext w
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e w)
  simp only [relabel, NativeBank.basis, liftedSampleWord]
  rw [eq]

theorem lifted_sample_at_physical (t : SignTuples ps) (w : Physical ps cut) :
    liftedSampleWord ps cut t (factoryInto ps cut (.inl w)) = placedSampleWord ps cut t w := by
  change Sum.elim _ _ ((factoryPadLayout ps cut).symm (factoryPadLayout ps cut (.inl (.inl w)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem lifted_sample_outside_factory (t : SignTuples ps) (w : FactoryPadding ps cut) :
    liftedSampleWord ps cut t w.val = false := by
  change Sum.elim _ _ ((factoryPadLayout ps cut).symm (factoryPadLayout ps cut (.inr w))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem lifted_sample_at_extra (t : SignTuples ps) (w : FactoryExtra ps ConjugateExtra) :
    liftedSampleWord ps cut t (.inr w) = false := by
  change Sum.elim _ _ ((factoryPadLayout ps cut).symm (factoryPadLayout ps cut (.inl (.inr w)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end
end DepthReduction.Efficient.ProbeSix.Placement
