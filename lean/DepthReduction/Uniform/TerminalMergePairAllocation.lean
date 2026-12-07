module

public import DepthReduction.Uniform.TerminalMergeInnerWidth
public import DepthReduction.Uniform.TerminalMergeEndpointWidth

/-! # Exact pair and catalyst-preparation allocation from the source

The summed endpoint counts and the outer and inner catalyst counts
determine the full pair resource size and its catalyst-preparation ancillas.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  CircuitCode SerializedSeedNames ShorProductCoefficientStream

set_option maxHeartbeats 450000

/-- Source allocation counts for the complete native pair resource.
The dependent inner contribution is enumerated from actual source masks,
factors, and swaps. -/
@[no_expose] def pairResWidthQuery (bound : ℕ) : Query :=
  .addLengths endpointWidthQuery
    (.addLengths (outerCatalystAllocation bound (catalystWireWeight bound))
      (rawInnerCatalystAllocation bound (catalystWireWeight 5)))

private theorem pairResourceSize (P : PairData) :
    pairEndpointWidth P + (((∑ i : P.T1, Fintype.card (CatalystSplitting.Reg (P.k1 i))) +
      (∑ i : P.T2, Fintype.card (CatalystSplitting.Reg (P.k2 i)))) +
      ∑ i : P.InnerIdx, Fintype.card (CatalystSplitting.Reg (P.tOf i+2))) = Fintype.card P.Res := by
  rw [pairResWidth_eq]
  simp only [PairData.CatIdx, Fintype.sum_sum_type,PairData.catArity,pairEndpointWidth,two_mul]
  simp only [Nat.add_assoc]
  -- Each sum has the same index and value types. The cardinality
  -- instances inherited from the dependent catalyst index can differ.
  congr 12 <;> funext i <;> first | exact Subsingleton.elim _ _ | congr 1
  all_goals exact Subsingleton.elim _ _

theorem pairResWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (pairResWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 = Fintype.card (PairRes c) := by
  let t := mergeTape cuts (encodedBanks c name)
  change endpointWidthQuery.eval t 0 +
    ((outerCatalystAllocation bound (catalystWireWeight bound)).eval t 0 +
      (rawInnerCatalystAllocation bound (catalystWireWeight 5)).eval t 0) = _
  rw [endpointWidthQuery_eval c name inj cuts table,rawOuterCatalystWireWidth_eval bound c name cuts hd hro bounded,
    rawInnerCatalystAllocation_eval bound _ (fun k => Fintype.card (CatalystSplitting.Reg k))
      (catalystWireWeight_eval 5) c name inj cuts table hd hro bounded,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro J _
  exact pairResourceSize (pairData c J)

@[no_expose] def ordinaryPairResWidthQuery : Query := queryThrough (pairResWidthQuery 4) ordinaryEliminatedRaw

theorem ordinaryPairResWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryPairResWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (PairRes (Elim.elimChain (orderedRelayChain p))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (pairResWidthQuery 4).eval raw 0 = Fintype.card (PairRes c)
  rw [tap]
  exact pairResWidthQuery_eval 4 c name ij cuts (emittedEliminatedCuts_valid p ordinary) hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryPairResWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryPairResWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryPairResWidthQuery.workspaceBits_le⟩

/-- Sum the actual selected preparation's ancillary widths for every
outer and inner catalyst. -/
@[no_expose] noncomputable def catalystPrepAncWidthQuery (bound : ℕ) : Query :=
  .addLengths (outerCatalystAllocation bound (fun arity => catalystAncWidthQuery arity bound))
    (rawInnerCatalystAllocation bound (fun arity => catalystAncWidthQuery arity 5))

theorem catalystPrepAncWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound) :
    (catalystPrepAncWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).KappaAnc := by
  let t := mergeTape cuts (encodedBanks c name)
  change (outerCatalystAllocation bound (fun arity => catalystAncWidthQuery arity bound)).eval t 0 +
    (rawInnerCatalystAllocation bound (fun arity => catalystAncWidthQuery arity 5)).eval t 0 = _
  rw [rawOuterCatalystAncWidth_eval bound c name cuts hd hro bounded,
    rawInnerCatalystAllocation_eval bound _ chosenCatalystAncWidth
      (fun arity t i fit => catalystAncWidthQuery_eval arity 5 t i fit) c name inj cuts table hd hro bounded,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  let P := pairData c J
  have size : Fintype.card P.KappaAnc = ∑ ρ : P.CatIdx, chosenCatalystAncWidth (P.catArity ρ) := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun ρ _ => (chosenCatalystAncWidth_exact (P.catArity_pos ρ)).symm)
  rw [size]
  simp only [PairData.CatIdx,Fintype.sum_sum_type,PairData.catArity,Nat.add_assoc]
  rfl

@[no_expose] noncomputable def ordinaryCatalystPrepAncWidthQuery : Query :=
  queryThrough (catalystPrepAncWidthQuery 4) ordinaryEliminatedRaw

theorem ordinaryCatalystPrepAncWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryCatalystPrepAncWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).KappaAnc := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let cuts := emittedEliminatedCuts p
  have tap : raw = mergeTape cuts (encodedBanks c name) := ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name := eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  change (catalystPrepAncWidthQuery 4).eval raw 0 = _
  rw [tap]
  exact catalystPrepAncWidthQuery_eval 4 c name ij cuts (emittedEliminatedCuts_valid p ordinary) hd hro
    (ordinaryEliminated_degree p ordinary)

theorem ordinaryCatalystPrepAncWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryCatalystPrepAncWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryCatalystPrepAncWidthQuery.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeReceiver
