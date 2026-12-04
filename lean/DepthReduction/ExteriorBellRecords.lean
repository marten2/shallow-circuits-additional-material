module

public import DepthReduction.BareFamilyBlocks
public import DepthReduction.BellExteriorWeights

/-! # Reading entrance Bell measurements from a nonzero physical transcript -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed NamedWriteMatrix RoundWriteClocks
noncomputable section
variable (s : RoundState)

theorem sign_source_record (f : Exterior s → Bool) (a : s.fresh.Wire → Bool) (v : Axis s.chain.banks)
    (nz : spareWeight s f a ≠ 0) :
    external s f (sourcePort s.chain.banks s.chain.cut v) = a (sourcePort s.chain.banks s.chain.cut v) := by
  let q := sourcePort s.chain.banks s.chain.cut v
  have notblock : q ∉ Set.range (blockRegisters s.chain.banks s.chain.cut) := by
    rintro ⟨⟨b,w|t⟩,eq⟩
    · exact outsideBell s q (by simp [q,EntranceBell.Pair.ports,pair] : q ∈ (pair _ _ v).ports) ⟨⟨b,w⟩,eq⟩
    · have h : (Sum.inr _ : Fresh s.chain.banks s.chain.cut) = Sum.inl _ := eq
      cases h
  have notProbe : q ∉ probePorts s.chain.banks s.chain.cut := by
    rintro hit
    obtain ⟨v',_,eq⟩ := List.mem_map.mp hit
    exact probe_ne_input (O := s.old.Wire) _ _ v' v (congrArg Sum.inr eq)
  have idle := (mul_ne_zero_iff.mp nz).2
  let ps := s.chain.banks
  let cut := s.chain.cut
  let ids := List.finRange ((ps.length+1)/2)
  let u : FamilyPreparation.Unused (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _) :=
    ⟨q,by rwa [FamilyPreparation.complete_range _ _ ids _ (fun i => List.mem_finRange i)]⟩
  unfold FamilyPreparation.idleEntry basis at idle
  split at idle
  · rename_i eq
    have result := congrFun eq u
    change clearProbes ps cut (external s f) q = a q at result
    change (if q ∈ probePorts s.chain.banks s.chain.cut then false else external s f q) = a q at result
    rw [ite_eq_right notProbe] at result
    exact result
  · contradiction

end
end DepthReduction.Pairing.BlockResidual
