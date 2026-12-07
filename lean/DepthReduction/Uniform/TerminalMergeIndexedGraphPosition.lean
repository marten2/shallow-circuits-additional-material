module

public import DepthReduction.Uniform.TerminalMergeIndexedOuterGraphRank
public import DepthReduction.Uniform.TerminalMergeIndexedInnerGraphRank
public import DepthReduction.Uniform.TerminalMergeExteriorOffsets
public import DepthReduction.Uniform.TerminalMergePrepGraphLayout

/-! # Exact raw-input physical addresses of graph scratch wires at a packed request -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalInput TerminalNameFlatten
  ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The order on all graph scratch wires for a packed record is the arithmetic source-key order.
This query scans the left, right, and inner graph edges of the original frame. -/
@[no_expose] def indexedGraphPortRank (k bound : ℕ) (target : Query) : Query :=
  .arithAt .add (indexedOuterGraphCountBefore false k bound target)
    (.arithAt .add (indexedOuterGraphCountBefore true k bound target) (indexedInnerGraphCountBefore k bound target))

theorem indexedGraphPortRank_eval (k bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    (indexedGraphPortRank k bound target).eval t r =
      (Finset.univ.filter fun p : GraphPort c => graphPortKey (fun a : c.Register => name a.val) p < target.eval t r).card := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let weight (p : GraphPort c) := if graphPortKey old p < target.eval t r then 1 else 0
  change (indexedOuterGraphCountBefore false k bound target).eval t r +
    ((indexedOuterGraphCountBefore true k bound target).eval t r + (indexedInnerGraphCountBefore k bound target).eval t r) = _
  rw [indexedOuterGraphCountBefore_left k bound target c name cuts hd hro bounded r room,
    indexedOuterGraphCountBefore_right k bound target c name cuts hd hro bounded r room,
    indexedInnerGraphCountBefore_eval k bound target c name inj cuts table hd hro bounded r room,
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

@[no_expose] def indexedGraphPortPosition (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  .arithAt .add (.reindex (.addLengths (exteriorRetireTailQuery banks oldWidth retiredWidth)
    (inactiveEndpointCountQuery banks)) (smallQuery 0)) (indexedGraphPortRank k bound target)

/-- The output is the precise physical address of the requested graph
port on the common chart used by the output Hadamard and Bell stages. -/
theorem indexedGraphPortPosition_eval (k bound : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query)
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
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (p : GraphPort s.chain)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      graphPortKey (fun a : s.chain.Register => name a.val) p) :
    (indexedGraphPortPosition k bound banks oldWidth retiredWidth target).eval (mergeTape cuts (encodedBanks s.chain name)) r =
      (alignedPrepAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
          (.inr (graphPortRes p))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
  rw [alignedPrepAmbient_graphPort,cutHeadAmbient_graphPort]
  let start := Query.addLengths (exteriorRetireTailQuery banks oldWidth retiredWidth) (inactiveEndpointCountQuery banks)
  change start.eval t ((smallQuery 0).eval t r) +
    (indexedGraphPortRank k bound target).eval t r = (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (graphFreshNumbering h rows old oldInj (graphPortRes p)).val
  rw [smallQuery_eval]
  change (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0 + (inactiveEndpointCountQuery banks).eval t 0 +
    (indexedGraphPortRank k bound target).eval t r = _
  rw [exteriorRetireTailQuery_eval rows old oldInj banks oldWidth retiredWidth t bankExact retExact,
    inactiveEndpointCountQuery_eval banks s.chain name inj cuts table h rows bankExact,
    indexedGraphPortRank_eval k bound target s.chain name inj cuts table hd hro bounded r room,code,oldExact,
    graphFreshNumbering_port_eq h rows order old oldInj p,endpointTail]
  simp only [Nat.add_assoc,old]

theorem indexedGraphPortPosition_workspace (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) :
    ∃ C, ∀ n, (indexedGraphPortPosition k bound banks oldWidth retiredWidth target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(indexedGraphPortPosition k bound banks oldWidth retiredWidth target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
