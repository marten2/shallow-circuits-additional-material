module

public import DepthReduction.Uniform.TerminalMergeCatalystPlacement
public import DepthReduction.FamilyPreparation

/-! # Exact clean action and uniform resources for the placed catalyst family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def catalystFamilyLocal {c : ActiveChain} (a : CatalystSite c) : Program (CanonicalSiteWires a) :=
  canonicalKappaProgram (catalystSiteArity a-1)

/-- The placed family runs the existing bounded templates in parallel. -/
def canonicalCatalystFamilyProgram (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) : Program (Fin (CanonicalMergeWidth s)) :=
  FamilyPreparation.program CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
    (catalystSiteRoster old cap) (catalystSiteRoster_nodup old inj cap) catalystFamilyLocal

def catalystZeroPad {L A : Type} (φ : Ket L) : Ket (L ⊕ A) := by
  classical
  exact fun x => if ∀ a, x (.inr a) = false then φ (x ∘ Sum.inl) else 0

theorem cleanInput_catalystZeroPad {L A : Type} [Fintype A] (φ : Ket L) :
    cleanInput (A := A) φ = catalystZeroPad (A := A) φ := by
  funext x
  by_cases zero : ∀ a : A, x (.inr a) = false <;> simp [cleanInput,catalystZeroPad,zero]

def canonicalCatalystFamilyInput {c : ActiveChain} (a : CatalystSite c) : Ket (CanonicalSiteWires a) :=
  catalystZeroPad (NativeBank.basis fun _ => false)

def canonicalCatalystFamilyOutput {c : ActiveChain} (a : CatalystSite c) : Ket (CanonicalSiteWires a) :=
  catalystZeroPad (kappa (catalystSiteArity a-1+1))

private theorem catalystFamilyLocal_exact {c : ActiveChain} (a : CatalystSite c) :
    run (catalystFamilyLocal a) (canonicalCatalystFamilyInput a) = canonicalCatalystFamilyOutput a := by
  unfold catalystFamilyLocal canonicalCatalystFamilyInput canonicalCatalystFamilyOutput
  have localExact := canonicalKappaProgram_exact (catalystSiteArity a-1)
  simp only [cleanInput_catalystZeroPad] at localExact
  exact localExact

/-- The placed canonical templates preserve an arbitrary spectator ket and
return each local seed and lookup register exactly to zero. -/
theorem canonicalCatalystFamilyProgram_exact (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ)
    (φ : Ket (FamilyPreparation.Unused CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
      (catalystSiteRoster old cap) (catalystSiteRoster_nodup old inj cap))) :
    let sites := catalystSiteRoster old cap
    let place := canonicalSiteFamilyPlace s h rows order old inj
    let nd := catalystSiteRoster_nodup old inj cap
    let layout := FamilyPreparation.layout CanonicalSiteWires place sites nd
    run (canonicalCatalystFamilyProgram s h rows order old inj cap)
      (relabel layout (tensor (FamilyPreparation.product CanonicalSiteWires canonicalCatalystFamilyInput sites) φ)) =
      relabel layout (tensor (FamilyPreparation.product CanonicalSiteWires canonicalCatalystFamilyOutput sites) φ) := by
  let sites := catalystSiteRoster old cap
  let place := canonicalSiteFamilyPlace s h rows order old inj
  let nd := catalystSiteRoster_nodup old inj cap
  have result := FamilyPreparation.program_exact CanonicalSiteWires place sites nd catalystFamilyLocal
    canonicalCatalystFamilyInput φ
  exact result.trans (congrArg (fun ψ => relabel (FamilyPreparation.layout CanonicalSiteWires place sites nd)
    (tensor (FamilyPreparation.product CanonicalSiteWires ψ sites) φ))
      (funext catalystFamilyLocal_exact))

theorem canonicalCatalystFamilyProgram_depth (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap bound : ℕ) (bounded : DegreeLE s.chain bound) :
    depth (canonicalCatalystFamilyProgram s h rows order old inj cap) ≤ catDepth (max bound 5) := by
  let sites := catalystSiteRoster old cap
  let place := canonicalSiteFamilyPlace s h rows order old inj
  let nd := catalystSiteRoster_nodup old inj cap
  change depth (FamilyPreparation.program CanonicalSiteWires place sites nd catalystFamilyLocal) ≤ catDepth (max bound 5)
  apply FamilyPreparation.program_depth CanonicalSiteWires place sites nd catalystFamilyLocal
  intro a _
  have le : catalystSiteArity a-1+1 ≤ max bound 5 :=
    (Nat.sub_add_cancel (catalystSiteArity_pos a)).le.trans (catalystSiteArity_le a bounded)
  exact (canonicalKappaProgram_resources _).1.trans (catDepth_mono le)

/-- Maximum appended seed and work for any one template admitted at the
fixed merge arity bound. This is a fixed finite-template constant. -/
def canonicalCatalystPrivateWidthBound (bound : ℕ) : ℕ :=
  (Finset.range (max bound 5+1)).sup (fun a => canonicalSeedWidth a + canonicalWorkWidth a)

theorem canonicalCatalystFamilyWidth (s : RoundState) (bound : ℕ) (bounded : DegreeLE s.chain bound) :
    CanonicalMergeWidth s ≤ CanonicalMergeOldWidth s +
      Fintype.card (CatalystSite s.chain) * canonicalCatalystPrivateWidthBound bound := by
  change CanonicalMergeOldWidth s + (catalystTotalWidth s.chain canonicalSeedWidth + catalystTotalWidth s.chain canonicalWorkWidth) ≤ _
  apply Nat.add_le_add_left
  unfold catalystTotalWidth
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : CatalystSite s.chain, canonicalCatalystPrivateWidthBound bound := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.le_sup (f := fun a => canonicalSeedWidth a + canonicalWorkWidth a)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (catalystSiteArity_le a bounded)))
    _ = _ := by simp

theorem canonicalCatalystSites_count_le (c : ActiveChain) : Fintype.card (CatalystSite c) ≤ Fintype.card (Res c) := by
  apply Fintype.card_le_of_injective (fun a : CatalystSite c => graphPortRes (catalystSiteEdge a))
  exact (graphPortRes_injective c).comp (Function.LeftInverse.injective graphCatalystSite_roundtrip)

end

end DepthReduction.Uniform.TerminalMergeReceiver
