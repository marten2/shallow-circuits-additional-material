module

public import DepthReduction.Uniform.TerminalMergePrepTelPhysical
public import DepthReduction.Manuscript.MergePassAuxInit

/-! # The joined numbered preparation makes the manuscript pair state from zero -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace TelFamily

/-- Products of basis-zero states impose exactly the zero conditions on the
occupied wire range, including the empty-roster case. -/
theorem amps_basis_zero {I B : Type} (W : I → Type)
    (place : ((i : I) × W i) ↪ B) (is : List I) (x : B → Bool) :
    amps W place is (fun _ => NativeBank.basis fun _ => false) x =
      (by classical exact if ∀ b, uses W place is b → x b = false then 1 else 0) := by
  classical
  by_cases zero : ∀ b, uses W place is b → x b = false
  · rw [ite_eq_left zero]
    unfold amps
    apply List.prod_eq_one
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have localZero : (fun q : W i => x (place ⟨i,q⟩)) = (fun _ => false) :=
      funext fun q => zero _ ⟨i,hi,q,rfl⟩
    simp [NativeBank.basis,localZero]
  · rw [ite_eq_right zero]
    push Not at zero
    obtain ⟨b,⟨i,hi,q,rfl⟩,hne⟩ := zero
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    refine ⟨i,hi,?_⟩
    have localDirty : (fun w : W i => x (place ⟨i,w⟩)) ≠ (fun _ => false) :=
      fun e => hne (congrFun e q)
    simp [NativeBank.basis,localDirty]

end TelFamily

abbrev TelTail (c : ActiveChain) := CanonicalSeedSlots c ⊕ CanonicalWorkSlots c

/-- The allocated finite ranges are exhaustive as well as disjoint. -/
def canonicalTelAllocation {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) (w : ℕ) :
    Fin w ⊕ TelTail c ≃ Fin (w + (catalystTotalWidth c canonicalSeedWidth + catalystTotalWidth c canonicalWorkWidth)) := by
  let e := canonicalCatalystAllocation old inj w
  refine Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,?_⟩)
  simp only [CanonicalSeedSlots,CanonicalWorkSlots,catalystTotalWidth,canonicalSeedWidth,canonicalWorkWidth,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- The enlarged chart before the initial swap and graph-scatter stages. -/
def canonicalTelAmbient : ((s.old.sum (Merge.mergeEmitter.fresh s)).Wire ⊕ TelTail s.chain) ≃
    Fin (CanonicalMergeWidth s) :=
  (Equiv.sumCongr (alignedPrepAmbient s h rows order old inj) (Equiv.refl _)).trans
    (canonicalTelAllocation old inj (CanonicalMergeOldWidth s))

@[simp] theorem canonicalTelAmbient_old (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire) :
    canonicalTelAmbient s h rows order old inj (.inl w) =
      telPrefixEmbedding s (alignedPrepAmbient s h rows order old inj w) :=
  (telPrefixEmbedding_allocation s old inj _).symm

theorem canonicalTelAmbient_port (i : PortLabelIndex s.chain) (q : PortLabelW i) :
    telPortPlace s h rows order old inj ⟨i,q⟩ = canonicalTelAmbient s h rows order old inj
      (.inl (.inr (portLabelNamedPlace s.chain ⟨i,q⟩))) := by
  rw [canonicalTelAmbient_old]
  rfl

theorem canonicalTelAmbient_data (a : CatalystSite s.chain) (q : Reg (catalystSiteArity a-1+1)) :
    canonicalSiteFamilyPlace s h rows order old inj ⟨a,.inl q⟩ = canonicalTelAmbient s h rows order old inj
      (.inl (.inr (.inl ⟨a.1,(pairData s.chain a.1).catRes a.2 (canonicalSiteReg a q)⟩))) := rfl


end

end DepthReduction.Uniform.TerminalMergeReceiver
