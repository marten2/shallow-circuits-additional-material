module

public import DepthReduction.Uniform.TerminalMergeOuterGraphTally
public import DepthReduction.Uniform.TerminalMergeInnerGraphRaw
public import DepthReduction.Uniform.TerminalMergeExteriorOffsets
public import DepthReduction.Uniform.TerminalMergeCutHeadStability

/-! # Exact raw-input physical addresses of graph scratch wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalInput TerminalNameFlatten
  ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The order on all graph scratch wires is the arithmetic source-key order.
This query scans the left, right, and inner graph edges of the original frame. -/
@[no_expose] def rawGraphPortRank (bound : ℕ) (target : Query) : Query :=
  .addLengths (rawOuterGraphCountBefore false bound target)
    (.addLengths (rawOuterGraphCountBefore true bound target) (rawInnerGraphCountBefore bound target))

theorem rawGraphPortRank_eval (bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    let t := mergeTape cuts (encodedBanks c name)
    (rawGraphPortRank bound target).eval t 0 =
      (Finset.univ.filter fun p : GraphPort c => graphPortKey (fun a : c.Register => name a.val) p < target.eval t 0).card := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let weight (p : GraphPort c) := if graphPortKey old p < target.eval t 0 then 1 else 0
  change (rawOuterGraphCountBefore false bound target).eval t 0 +
    ((rawOuterGraphCountBefore true bound target).eval t 0 + (rawInnerGraphCountBefore bound target).eval t 0) = _
  rw [rawOuterGraphCountBefore_left bound target c name cuts hd hro bounded,
    rawOuterGraphCountBefore_right bound target c name cuts hd hro bounded,
    rawInnerGraphCountBefore_eval bound target c name inj cuts table hd hro bounded,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.card_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro J _
  let P := pairData c J
  let score (ρ : P.CatIdx) :=
    ∑ e : Σ S : CatalystSplitting.Subsets (P.catArity ρ), GraphEdges (P.catArity_pos ρ) S, weight ⟨J,⟨ρ,e.1,e.2⟩⟩
  have split : (∑ e : P.QEdge, weight ⟨J,e⟩) = ∑ ρ : P.CatIdx, score ρ := by
    change (∑ e : Σ ρ : P.CatIdx, Σ S : CatalystSplitting.Subsets (P.catArity ρ), GraphEdges (P.catArity_pos ρ) S,
      weight ⟨J,e⟩) = _
    rw [Fintype.sum_sigma]
  simp only [innerGraphCountSpec, Finset.card_filter]
  change (∑ m : P.T1, score (.inl m)) + ((∑ m : P.T2, score (.inr (.inl m))) +
    (∑ x : P.InnerIdx, score (.inr (.inr x)))) = ∑ e : P.QEdge, weight ⟨J,e⟩
  rw [split]
  change _ = ∑ ρ : P.T1 ⊕ (P.T2 ⊕ P.InnerIdx), score ρ
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]

@[no_expose] def rawGraphPortPosition (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  .addLengths (.addLengths (exteriorRetireTailQuery banks oldWidth retiredWidth) (inactiveEndpointCountQuery banks))
    (rawGraphPortRank bound target)

/-- The output is the precise physical address of the requested graph
port on the common chart used by the output Hadamard and Bell stages. -/
theorem rawGraphPortPosition_eval (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (p : GraphPort s.chain)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      graphPortKey (fun a : s.chain.Register => name a.val) p) :
    (rawGraphPortPosition bound banks oldWidth retiredWidth target).eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (cutHeadAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
          (.inr (graphPortRes p))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
  rw [cutHeadAmbient_graphPort]
  change (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0 + (inactiveEndpointCountQuery banks).eval t 0 +
    (rawGraphPortRank bound target).eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (graphFreshNumbering h rows old oldInj (graphPortRes p)).val
  rw [exteriorRetireTailQuery_eval rows old oldInj banks oldWidth retiredWidth t bankExact retExact,
    inactiveEndpointCountQuery_eval banks s.chain name inj cuts table h rows bankExact,
    rawGraphPortRank_eval bound target s.chain name inj cuts table hd hro bounded,code,oldExact,
    graphFreshNumbering_port_eq h rows order old oldInj p,endpointTail]
  simp only [Nat.add_assoc,old]

theorem rawGraphPortPosition_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query) :
    ∃ C, ∀ n, (rawGraphPortPosition bound banks oldWidth retiredWidth target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphPortPosition bound banks oldWidth retiredWidth target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
