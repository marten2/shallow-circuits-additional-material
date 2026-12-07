module

public import DepthReduction.Uniform.TerminalMergePairAllocation

/-! # Exact phase-edge workspace from the merge source

Every nonempty catalyst subset contributes the matching edges of B.
The endpoints are counted with their actual catalyst occurrences.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  CircuitCode SerializedSeedNames ShorProductCoefficientStream

set_option maxHeartbeats 450000

private def edgeWeight (k : ℕ) : ℕ := (2^k-1)*(2^k/2)

private theorem pairQEdgeSize (P : PairData) :
    Fintype.card P.QEdge = ∑ ρ : P.CatIdx, edgeWeight (P.catArity ρ) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Fintype.card_sigma]
  let k := P.catArity ρ
  have size (S : CatalystSplitting.Subsets k) :
      Fintype.card {e : ZMod (2^k) × ZMod (2^k) //
        e ∈ (Popout.catReg (P.catArity_pos ρ) S).matchEdges (Popout.catReg (P.catArity_pos ρ) S).B} = 2^k/2 := by
    have length := (bEdges_perm (P.catArity_pos ρ) S).length_eq
    simp only [bEdges,evenCoords,List.length_map,List.length_range,Finset.length_toList] at length
    rw [Fintype.card_subtype]
    simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using length.symm
  rw [Finset.sum_const_nat (fun S _ => size S), Finset.card_univ]
  have num : Fintype.card (CatalystSplitting.Subsets k) = 2^k-1 := by
    convert CatalystSplitting.card_subsets k using 2
  change Fintype.card (CatalystSplitting.Subsets k) * (2^k/2) = edgeWeight k
  rw [num,edgeWeight]

@[no_expose] def catalystPhaseEdgeWeight (bound : ℕ) (arity : Query) : Query :=
  let N := modulusQuery bound arity
  .arithAt .mul (.arithAt .sub N (smallQuery 1)) (.arithAt .div N (smallQuery 2))

private theorem catalystPhaseEdgeWeight_eval (bound : ℕ) (arity : Query) (t : Input) (i : ℕ)
    (fit : arity.eval t i ≤ bound) :
    (catalystPhaseEdgeWeight bound arity).eval t i = edgeWeight (arity.eval t i) := by
  change ((modulusQuery bound arity).eval t i - (smallQuery 1).eval t i) *
    ((modulusQuery bound arity).eval t i / (smallQuery 2).eval t i) = _
  rw [modulusQuery_eval bound arity t i fit,smallQuery_eval,smallQuery_eval,edgeWeight]

/-- Source count of the actual graph-phase edge work positions. -/
@[no_expose] def catalystPhaseEdgeCount (bound : ℕ) : Query :=
  .addLengths (outerCatalystAllocation bound (catalystPhaseEdgeWeight bound))
    (rawInnerCatalystAllocation bound (catalystPhaseEdgeWeight 5))

theorem catalystPhaseEdgeCount_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (catalystPhaseEdgeCount bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).QEdge := by
  let t := mergeTape cuts (encodedBanks c name)
  change (outerCatalystAllocation bound (catalystPhaseEdgeWeight bound)).eval t 0 +
    (rawInnerCatalystAllocation bound (catalystPhaseEdgeWeight 5)).eval t 0 = _
  rw [outerCatalystAllocation_eval bound _ edgeWeight (by decide) (catalystPhaseEdgeWeight_eval bound) c name cuts hd hro bounded,
    rawInnerCatalystAllocation_eval bound _ edgeWeight (catalystPhaseEdgeWeight_eval 5) c name inj cuts table hd hro bounded,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  rw [pairQEdgeSize]
  simp only [PairData.CatIdx,Fintype.sum_sum_type,PairData.catArity,Nat.add_assoc]

@[no_expose] def ordinaryCatalystPhaseEdgeCount : Query :=
  queryThrough (catalystPhaseEdgeCount 4) ordinaryEliminatedRaw

theorem ordinaryCatalystPhaseEdgeCount_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryCatalystPhaseEdgeCount.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).QEdge := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (catalystPhaseEdgeCount 4).eval raw 0 = _
  rw [tap]
  exact catalystPhaseEdgeCount_eval 4 c name ij cuts (emittedEliminatedCuts_valid p ordinary) hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryCatalystPhaseEdgeCount_workspace :
    ∃ C, ∀ n, ordinaryCatalystPhaseEdgeCount.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryCatalystPhaseEdgeCount.workspaceBits_le⟩


end DepthReduction.Uniform.TerminalMergeReceiver
