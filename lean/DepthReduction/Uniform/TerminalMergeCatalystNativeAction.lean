module

public import DepthReduction.Uniform.TerminalMergeCatalystRead
public import DepthReduction.Uniform.TerminalMergeCatalystFamily
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # Exact arbitrary-ket action of the source-numbered catalyst preparation -/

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

private theorem templateLayer_gates (a : CatalystSite s.chain) (clock : ℕ) :
    (placedCanonicalTemplateLayer s h rows order old inj a clock).gates =
      (copyClockGates (canonicalKappaProgram (catalystSiteArity a-1)) clock).map
        (Gate.rename (canonicalSitePlace s h rows order old inj a)) := by
  simp only [placedCanonicalTemplateLayer,canonicalTemplateLayer,copyClockGates,Layer.rename,List.map_map,
    Function.comp_def,Pair.gate_rename_rename]
  have exactAddr : (Fintype.equivFin (CatalystTemplateWires (catalystSiteArity a-1))).toEmbedding.trans
      (canonicalNumberedSitePlace s h rows order old inj a) = canonicalSitePlace s h rows order old inj a := by
    apply Function.Embedding.ext
    intro x
    exact congrArg (canonicalSitePlace s h rows order old inj a) ((Fintype.equivFin _).symm_apply_apply x)
  rw [exactAddr]

private theorem familyClock (cap j : ℕ) :
    copyClockGates (canonicalCatalystFamilyProgram s h rows order old inj cap) j =
      (combinedCanonicalTemplateLayer s h rows order old inj (catalystSiteRoster old cap)
        (catalystSiteRoster_nodup old inj cap) j).gates := by
  rw [canonicalCatalystFamilyProgram,copyClockGates_placedFamily]
  change _ = (catalystSiteRoster old cap).flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a j).gates)
  apply List.flatMap_congr
  intro a _
  exact (templateLayer_gates s h rows order old inj a j).symm

private theorem familySign (cap : ℕ) (j : Fin 2) :
    (canonicalSignLayer s old inj cap).gates =
      copyClockGates (canonicalCatalystFamilyProgram s h rows order old inj cap) (j.val+1) := by
  rw [familyClock]
  let sign := fun a => Gate.S (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inl (canonicalSignSlot a))))
  change (catalystSiteRoster old cap).map sign = (catalystSiteRoster old cap).flatMap
    (fun a => (placedCanonicalTemplateLayer s h rows order old inj a (j.val+1)).gates)
  rw [← List.flatMap_singleton' ((catalystSiteRoster old cap).map sign),List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  rw [templateLayer_gates,show copyClockGates (canonicalKappaProgram (catalystSiteArity a-1)) (j.val+1) = _
    from canonicalKappaProgram_sign _ j]
  rfl

private theorem familySeed (cap : ℕ) (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap) :
    (canonicalSeedHLayer s.chain (CanonicalMergeOldWidth s)).gates.Perm
      (copyClockGates (canonicalCatalystFamilyProgram s h rows order old inj cap) 0) := by
  rw [familyClock]
  let seed := canonicalSeedHLayer s.chain (CanonicalMergeOldWidth s)
  let par := combinedCanonicalTemplateLayer s h rows order old inj (catalystSiteRoster old cap)
    (catalystSiteRoster_nodup old inj cap) 0
  have siteMember (a : CatalystSite s.chain) (g : Gate (Fin (CanonicalMergeWidth s))) :
      g ∈ (placedCanonicalTemplateLayer s h rows order old inj a 0).gates ↔
        ∃ q : PrepInput (catalystSiteArity a-1), g = Gate.H
          (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inl ⟨a,q⟩))) := by
    have first := canonicalKappaProgram_first (catalystSiteArity a-1)
    change copyClockGates (canonicalKappaProgram (catalystSiteArity a-1)) 0 = _ at first
    rw [templateLayer_gates,first,List.map_map]
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,Function.comp_apply,Gate.rename,
      canonicalSitePlace_seed]
    exact exists_congr (fun _ => eq_comm)
  have isH (g : Gate (Fin (CanonicalMergeWidth s))) :
      g ∈ par.gates ↔ ∃ q : CanonicalSeedSlots s.chain,
        g = Gate.H (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inl q))) := by
    change g ∈ (catalystSiteRoster old cap).flatMap (fun a => (placedCanonicalTemplateLayer s h rows order old inj a 0).gates) ↔ _
    constructor
    · intro hg
      obtain ⟨a,_,ga⟩ := List.mem_flatMap.mp hg
      obtain ⟨q,got⟩ := (siteMember a g).mp ga
      exact ⟨⟨a,q⟩,got⟩
    · rintro ⟨⟨a,q⟩,got⟩
      exact List.mem_flatMap.mpr ⟨a,covers a,(siteMember a g).mpr ⟨q,got⟩⟩
  have nd (l : Layer (Fin (CanonicalMergeWidth s))) : l.gates.Nodup := by
    refine l.disjoint.imp ?_
    intro g f apart eq
    subst f
    have no := Finset.disjoint_left.mp apart
    cases g with
    | H w => exact no (a := w) (by simp [Gate.support]) (by simp [Gate.support])
    | S w => exact no (a := w) (by simp [Gate.support]) (by simp [Gate.support])
    | T w => exact no (a := w) (by simp [Gate.support]) (by simp [Gate.support])
    | cnot c w distinct => exact no (a := c) (by simp [Gate.support]) (by simp [Gate.support])
    | fanout c w separate => exact no (a := c) (by simp [Gate.support]) (by simp [Gate.support])
  apply (List.perm_ext_iff_of_nodup (nd seed) (nd par)).mpr
  intro g
  constructor
  · intro hg
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨q,same⟩ := (canonicalSeedHLayer_mem old inj (CanonicalMergeOldWidth s) _).mp hg
    exact (isH _).mpr ⟨q,congrArg Gate.H same.symm⟩
  · intro hg
    obtain ⟨q,rfl⟩ := (isH _).mp hg
    exact (canonicalSeedHLayer_mem old inj (CanonicalMergeOldWidth s) _).mpr ⟨q,rfl⟩

theorem canonicalCatalystNativeProgram_action (bound cap : ℕ) (bounded : DegreeLE s.chain bound)
    (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap) (ψ : Ket (Fin (CanonicalMergeWidth s))) :
    run (canonicalCatalystNativeProgram bound s h rows order old inj cap) ψ =
      run (canonicalCatalystFamilyProgram s h rows order old inj cap) ψ := by
  let p := canonicalCatalystNativeProgram bound s h rows order old inj cap
  let q := canonicalCatalystFamilyProgram s h rows order old inj cap
  have boundP : p.length = catDepth (max bound 5) := canonicalCatalystNativeProgram_depth bound s h rows order old inj cap
  have fits : q.length ≤ p.length := by
    rw [boundP]
    exact canonicalCatalystFamilyProgram_depth s h rows order old inj cap bound bounded
  apply copyClockGates_run p q fits _ ψ
  intro i
  have row : p[i.val].gates = copyClockGates p i.val := by simp [copyClockGates]
  rw [row]
  rcases i with ⟨i,fit⟩
  rcases i with _|i
  · exact familySeed s h rows order old inj cap covers
  rcases i with _|i
  · exact List.Perm.of_eq (familySign s h rows order old inj cap (0 : Fin 2))
  rcases i with _|i
  · exact List.Perm.of_eq (familySign s h rows order old inj cap (1 : Fin 2))
  have tailFit : i < catDepth (max bound 5)-3 := by
    rw [boundP] at fit
    omega
  apply List.Perm.of_eq
  rw [familyClock]
  change (((((List.range (catDepth (max bound 5)-3)).map _)[i]?).getD idle).gates) = _
  rw [List.getElem?_map,List.getElem?_range tailFit]
  have same : 3+i = i.succ.succ.succ := by omega
  simp only [Option.map_some,Option.getD_some,same]

end

end DepthReduction.Uniform.TerminalMergeReceiver
