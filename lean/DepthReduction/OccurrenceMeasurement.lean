module

public import DepthReduction.RightTupleFactor
public import DepthReduction.PairBellCharacters

/-! # The recorded block readout on the actual independent Choi samples -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Circuit NativeBank OrderedData OccurrenceGraph Paper.Composition RoundLayout Preparation SiteReadout
noncomputable section
set_option synthInstance.maxSize 4096
variable (s : RoundState)
local notation "P" => s.chain.banks

private theorem apply_transported {A : Type} {x y : OldSite A} (e : x = y)
    (M : Left.Matrix y.axes.length) (t : SignTuple x.axes.length) :
    transportedColumn e M t.1 t.2 = M (dataTuple e t).1 (dataTuple e t).2 := by cases e; rfl

theorem site_occurrence_factor (r : s.fresh.Wire → Bool) (t : SignTuples P) (b : Pair s) (i : Sites s b) :
    let v := occurrenceOf P ⟨b,i⟩
    siteFactor s b r i (signSites s (tupleWord s t) b i) = occurrenceColumn s r v (t v).1 (t v).2 := by
  let q : BlockSite P := ⟨b,i⟩
  intro v
  rw [occurrenceColumn_forward]
  exact (tuple_factor s b r t i).trans
    (apply_transported (occurrence_old P q) (recordColumn s r q) (t v)).symm

theorem product_occurrence_columns (r : s.fresh.Wire → Bool) (t : SignTuples P) :
    readSites s r (tupleWord s t) = ∏ v : Site P, occurrenceColumn s r v (t v).1 (t v).2 := by
  unfold readSites
  apply Eq.trans _ (prod_occurrences P (fun v => occurrenceColumn s r v (t v).1 (t v).2))
  apply Finset.prod_congr rfl; intro b _
  apply Finset.prod_congr rfl; intro i _
  exact site_occurrence_factor s r t b i

theorem source_outcome_eq (r : s.fresh.Wire → Bool) (v : Site P) :
    RoundEntrance.Placed.sourceBits P s.chain.cut v r = sourceOutcome s r v := by
  funext i
  let a : Axis P := ⟨v,i⟩
  have hw := (axis P s.chain.cut a (w := .source (siteId P v) i) (by simp [a,axisNames])).property
  change _ = NamedWriteMatrix.raw s (NamedWriteMatrix.into s r) (.source (siteId P v) i)
  unfold NamedWriteMatrix.raw; split <;> first | rfl | contradiction

theorem probe_outcome_eq (r : s.fresh.Wire → Bool) (v : Site P) :
    RoundEntrance.Placed.probeBits P s.chain.cut v r = probeOutcome s r v := by
  funext i
  let a : Axis P := ⟨v,i⟩
  have hw := (axis P s.chain.cut a (w := .pauliZ (siteId P v) i) (by simp [a,axisNames])).property
  change _ = NamedWriteMatrix.raw s (NamedWriteMatrix.into s r) (.pauliZ (siteId P v) i)
  unfold NamedWriteMatrix.raw; split <;> first | rfl | contradiction

end
end DepthReduction.Pairing.BlockResidual
