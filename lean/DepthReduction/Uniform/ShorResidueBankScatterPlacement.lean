module

public import DepthReduction.Uniform.ShorResidueBankScatter
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Decode the physical all-site weighted scatter -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorUniform ShorWeightedCopy ShorCountTree Exact.ShorModExp
open ShorIntervalSource ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def copyChart (src : Source) :
    Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src) := finSumFinEquiv

/-- This embeds precisely the input and target wires of the old
standalone scatter into the shared residue-bank address space. -/
@[no_expose] noncomputable def bankScatterPlace (src : Source) (i : SiteIndex src) :
    Fin (copyWidth src) ↪ Fin (residueNumberedWidth src) :=
  ((copyChart src).symm.toEmbedding.trans (siteScatterPorts src)).trans
    ((Function.Embedding.sigmaMk i).trans
      ((bankPlace src).trans (residueBankNumbering src).toEmbedding))

theorem bankScatterPlace_eq (src : Source) (i : SiteIndex src) :
    bankScatterPlace src i = ((finSumFinEquiv : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃
        Fin (copyWidth src)).symm.toEmbedding.trans (siteScatterPorts src)).trans
      ((Function.Embedding.sigmaMk i).trans ((bankPlace src).trans (residueBankNumbering src).toEmbedding)) := by
  rw [bankScatterPlace]
  rfl

def localScatterAddress (src : Source) (wire : ℕ) : ℕ :=
  if wire < src.exponentWidth then wire else
    src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) (wire-src.exponentWidth)

theorem bankScatterPlace_number (src : Source) (i : SiteIndex src) (q : Fin (copyWidth src)) :
    (bankScatterPlace src i q).val =
      siteBankAddress src i.val (localScatterAddress src q.val) := by
  obtain ⟨q,rfl⟩ := (copyChart src).surjective q
  change (residueBankNumbering src (bankPlace src ⟨i,
    siteScatterPorts src ((copyChart src).symm (copyChart src q))⟩)).val = _
  rw [Equiv.symm_apply_apply,siteBankAddress_number]
  rcases q with q|q
  · have number : (copyChart src (.inl q)).val = q.val := rfl
    rw [number,siteScatterPorts_numberedSource]
    simp [localScatterAddress,q.isLt]
  · have number : (copyChart src (.inr q)).val = src.exponentWidth+q.val := rfl
    rw [number,siteScatterPorts_numberedLeaf]
    simp [localScatterAddress,show ¬ src.exponentWidth+q.val < src.exponentWidth by omega]

/-- Every checked local clock is decoded on its exact globally
numbered ports even when its fanout target list is noncanonical. -/
theorem encodedSiteScatter_decodes (src : Source) (i : SiteIndex src) :
    let localRow := (rowRecords (occurrenceBlock src)
      (fun q : Fin src.exponentWidth => sourceWeight src i.val q.val)).map WeightRecord.gate
    let address := siteBankAddress src i.val ∘ localScatterAddress src
    decodeClock (residueNumberedWidth src) (localRow.map (GateCode.mapWires address)) =
      some ((siteScatterClock src i).rename (bankScatterPlace src i)) := by
  dsimp only
  let c := layerCode (copyWidth src) (rowRecords (occurrenceBlock src)
    (fun q : Fin src.exponentWidth => sourceWeight src i.val q.val))
  have decode := (Classical.choose_spec (emitSourceScatter_roundtrip src i)).2.1
  change c.decode = some [siteScatterClock src i] at decode
  have act := clocks_decode_rename (bankScatterPlace src i) (siteBankAddress src i.val ∘ localScatterAddress src)
    (fun q => (bankScatterPlace_number src i q).symm) c.clocks _ decode
  change List.mapM (decodeClock (residueNumberedWidth src)) _ = _ at act
  simp only [c,layerCode,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil] at act
  let raw := (c.clocks.headD []).map (GateCode.mapWires (siteBankAddress src i.val ∘ localScatterAddress src))
  change (decodeClock (residueNumberedWidth src) raw).bind (fun l => some [l]) =
    some [Layer.rename (bankScatterPlace src i) (siteScatterClock src i)] at act
  change decodeClock (residueNumberedWidth src) raw = _
  cases h : decodeClock (residueNumberedWidth src) raw with
  | none => rw [h] at act; contradiction
  | some l =>
    rw [h] at act
    exact congrArg some (List.cons.inj (Option.some.inj act)).1

private theorem range_blocks (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

private theorem cast_gate (src : Source) (i : SiteIndex src) (q : Fin src.exponentWidth) :
    scatterGateSpec src (i.val*src.exponentWidth+q.val) =
      (gateCode q.val (src.exponentWidth+q.val*occurrenceBlock src)
        (sourceWeight src i.val q.val)).mapWires (siteBankAddress src i.val ∘ localScatterAddress src) := by
  have pos : 0 < src.exponentWidth := by have := q.isLt; omega
  have quot : (i.val*src.exponentWidth+q.val)/src.exponentWidth = i.val := by
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt q.isLt,Nat.zero_add]
  have rem : (i.val*src.exponentWidth+q.val)%src.exponentWidth = q.val := by
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.isLt]
  rw [scatterGateSpec,quot,rem]
  simp only [gateCode,GateCode.mapWires,Function.comp_apply,localScatterAddress,ite_eq_left q.isLt]
  congr 1
  rw [List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro j hj
  simp [Function.comp_def,localScatterAddress,
    show ¬ (src.exponentWidth+q.val*occurrenceBlock src)+j < src.exponentWidth by omega,
    show src.exponentWidth+q.val*occurrenceBlock src+j-src.exponentWidth =
      q.val*occurrenceBlock src+j by omega]

theorem scatterRowSpec_placed (src : Source) :
    scatterRowSpec src = (List.finRange (oddBankSize src.crtBound)).flatMap (fun i =>
      ((rowRecords (occurrenceBlock src)
        (fun q : Fin src.exponentWidth => sourceWeight src i.val q.val)).map WeightRecord.gate).map
          (GateCode.mapWires (siteBankAddress src i.val ∘ localScatterAddress src))) := by
  rw [scatterRowSpec,range_blocks,List.map_flatMap,
    ← List.map_coe_finRange_eq_range (n := oddBankSize src.crtBound),List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [rowRecords,List.map_map,List.map_map,List.map_map,← List.map_coe_finRange_eq_range (n := src.exponentWidth)]
  rw [List.map_map]
  exact List.map_congr_left (fun q _ => cast_gate src i q)

private def sitePlacedLayer (src : Source) (i : SiteIndex src) :
    Layer (Fin (residueNumberedWidth src)) :=
  (siteScatterClock src i).rename (bankScatterPlace src i)

private def sitePlacedRaw (src : Source) (i : SiteIndex src) : List GateCode :=
  ((rowRecords (occurrenceBlock src)
    (fun q : Fin src.exponentWidth => sourceWeight src i.val q.val)).map WeightRecord.gate).map
      (GateCode.mapWires (siteBankAddress src i.val ∘ localScatterAddress src))

private theorem siteRawGates (src : Source) (i : SiteIndex src) :
    (sitePlacedRaw src i).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (sitePlacedLayer src i).gates := by
  have act : decodeClock (residueNumberedWidth src) (sitePlacedRaw src i) =
      some (sitePlacedLayer src i) := encodedSiteScatter_decodes src i
  cases h : (sitePlacedRaw src i).mapM (GateCode.decode (residueNumberedWidth src)) with
  | none => simp [decodeClock,h] at act
  | some gates =>
    simp only [decodeClock,h] at act
    change (if h : gates.Pairwise (fun g z => Disjoint g.support z.support)
      then some (⟨gates,h⟩ : Layer (Fin (residueNumberedWidth src))) else none) = _ at act
    split at act
    · exact congrArg (fun l : Layer _ => some l.gates) (Option.some.inj act)
    · contradiction

private theorem placedRange_disjoint (src : Source) (i j : SiteIndex src) (apart : i ≠ j) :
    ∀ a ∈ (sitePlacedLayer src i).gates, ∀ b ∈ (sitePlacedLayer src j).gates, Disjoint a.support b.support := by
  intro a ha b hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
  simp only [Gate.support_rename,Finset.disjoint_left,Finset.mem_map]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
  apply apart
  have equal := (residueBankNumbering src).injective eq
  have pair := (bankPlace src).injective equal
  exact (congrArg Sigma.fst pair).symm

/-- All CRT sites are placed in one disjoint native clock, in the same
site order used by the streaming serializer. -/
@[no_expose] noncomputable def bankScatterLayer (src : Source) : Layer (Fin (residueNumberedWidth src)) :=
  ⟨(List.finRange _).flatMap (fun i => (sitePlacedLayer src i).gates),by
    apply List.pairwise_flatMap.mpr
    exact ⟨fun i _ => (sitePlacedLayer src i).disjoint,
      (List.nodup_finRange _).imp (fun {i j} h => placedRange_disjoint src i j h)⟩⟩

/-- The expected order is the list of placed, decoded clocks in site order. -/
theorem bankScatterLayer_gates (src : Source) :
    (bankScatterLayer src).gates = (List.finRange _).flatMap (fun i =>
      ((siteScatterClock src i).rename (bankScatterPlace src i)).gates) := by
  rw [bankScatterLayer]
  rfl

theorem emitBankScatter_decode (src : Source) :
    read (emitBankScatter.output src.tape).toList =
      some ⟨residueNumberedWidth src,[bankScatterLayer src]⟩ := by
  have merge (sites : List (SiteIndex src)) :
      (sites.flatMap (sitePlacedRaw src)).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (sites.flatMap (fun i => (sitePlacedLayer src i).gates)) := by
    induction sites with
    | nil => rfl
    | cons i sites ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,siteRawGates,ih]
      rfl
  change _ = some _
  rw [emitBankScatter_output,Input.toList_ofList,read_bits]
  have gates : (scatterRowSpec src).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (bankScatterLayer src).gates := by
    rw [scatterRowSpec_placed]
    exact merge _
  have decode : decodeClock (residueNumberedWidth src) (scatterRowSpec src) = some (bankScatterLayer src) := by
    unfold decodeClock
    rw [gates]
    change (if h : (bankScatterLayer src).gates.Pairwise (fun g z => Disjoint g.support z.support)
      then some (⟨_,h⟩ : Layer (Fin (residueNumberedWidth src))) else none) = _
    rw [dite_eq_left (bankScatterLayer src).disjoint]
  simp [CircuitCode.decode,decode]

end

end DepthReduction.Uniform.ShorResidueSource
