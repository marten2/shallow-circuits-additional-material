module

public import DepthReduction.BlockResidual
public import DepthReduction.ProbePlus

/-! # The Bell entrance and ordered data word outside the block registers -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed ExtractionClifford
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

def zeroFields : Fields s := fun _ _ => false
def external (e : Exterior s → Bool) := assemble s e (zeroFields s)

theorem outsideBell {a : RoundLayout.Axis s.chain.banks} (w : s.fresh.Wire) (hw : w ∈ (pair s.chain.banks s.chain.cut a).ports) :
    w ∉ Set.range (place s) := by
  rintro ⟨⟨b,q⟩,rfl⟩
  have h := Preparation.Adaptive.named_read (innerCut _ _ b) (leftSites _ b) (rightSites _ b) q
  rcases (show place s ⟨b,q⟩ = RoundEntrance.probePort _ _ a ∨ place s ⟨b,q⟩ = sourcePort _ _ a from
    by simpa only [EntranceBell.Pair.ports,Finset.mem_insert,Finset.mem_singleton,pair] using hw) with eq|eq <;>
    have names := congrArg Subtype.val (Sum.inl.inj eq)
  · change blockName _ _ ⟨b,q⟩ = .pauliZ _ _ at names
    change Preparation.Adaptive.readWire (blockName _ _ ⟨b,q⟩) at h
    rw [names] at h; exact h
  · change blockName _ _ ⟨b,q⟩ = .source _ _ at names
    change Preparation.Adaptive.readWire (blockName _ _ ⟨b,q⟩) at h
    rw [names] at h; exact h

theorem assemble_found (e : Exterior s → Bool) (xs : Fields s) {w : s.fresh.Wire} (h : w ∉ Set.range (place s)) :
    assemble s e xs w = external s e w :=
  (assemble_ext s _ _ ⟨w,h⟩).trans (assemble_ext s _ _ ⟨w,h⟩).symm

theorem probe_ext (e : Exterior s → Bool) (xs : Fields s) (a : RoundLayout.Axis s.chain.banks) :
    assemble s e xs (RoundEntrance.probePort s.chain.banks s.chain.cut a) =
      external s e (RoundEntrance.probePort s.chain.banks s.chain.cut a) :=
  assemble_found s _ _ (outsideBell s _ (Finset.mem_insert_self _ _ : (pair _ _ a).probe ∈ (pair _ _ a).ports))

theorem source_ext (e : Exterior s → Bool) (xs : Fields s) (a : RoundLayout.Axis s.chain.banks) :
    assemble s e xs (sourcePort s.chain.banks s.chain.cut a) = external s e (sourcePort s.chain.banks s.chain.cut a) :=
  assemble_found s _ _ (outsideBell s _ (by simp [EntranceBell.Pair.ports] : (pair _ _ a).source ∈ (pair _ _ a).ports))

end
end DepthReduction.Pairing.BlockResidual
