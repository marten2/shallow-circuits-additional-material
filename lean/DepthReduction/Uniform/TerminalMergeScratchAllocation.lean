module

public import DepthReduction.Uniform.TerminalMergeSwapAllocation
public import DepthReduction.Uniform.TerminalMergeWriteAllocation
public import DepthReduction.Uniform.TerminalMergeRetiredWidth
public import DepthReduction.Uniform.TerminalMergeFactorAllocation

/-! # Exact source allocation of all private merge preparation scratch -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  Circuit CircuitCode SerializedSeedNames ShorProductCoefficientStream Efficient Bank TerminalNameFlatten

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Read the actual catalyst preparation, two controlled swaps, coherent write,
and graph phase scratch counts from the original ordinary circuit. -/
@[no_expose] noncomputable def ordinaryPassScratchWidthQuery : Query :=
  .addLengths ordinaryCatalystPrepAncWidthQuery (.addLengths ordinaryOuterSwapWidthQuery
    (.addLengths ordinaryInnerSwapWidthQuery (.addLengths ordinaryWriteWidthQuery
      ordinaryCatalystPhaseEdgeCount)))

private theorem scratchCard (P : PairData) : Fintype.card P.Scratch =
    Fintype.card P.KappaAnc + (Fintype.card P.OuterWork +
      (Fintype.card P.InnerWork + (Fintype.card P.WriteWork + Fintype.card P.QEdge))) := by
  change Fintype.card (P.KappaAnc ⊕ P.OuterWork ⊕ P.InnerWork ⊕ P.WriteWork ⊕ P.QEdge) = _
  rw [Fintype.card_sum (α := P.KappaAnc), Fintype.card_sum (α := P.OuterWork),
    Fintype.card_sum (α := P.InnerWork), Fintype.card_sum (α := P.WriteWork)]

private theorem scratchParts (c : ActiveChain) :
    (∑ J : Fin (nPairs c), Fintype.card (pairData c J).KappaAnc) +
      ((∑ J : Fin (nPairs c), Fintype.card (pairData c J).OuterWork) +
        ((∑ J : Fin (nPairs c), Fintype.card (pairData c J).InnerWork) +
          ((∑ J : Fin (nPairs c), Fintype.card (pairData c J).WriteWork) +
            (∑ J : Fin (nPairs c), Fintype.card (pairData c J).QEdge)))) =
    Fintype.card (Merge.PassScratch c) := by
  let F : Fin (nPairs c) → Type := fun J => (pairData c J).Scratch
  let rf : ∀ J, Fintype (F J) := fun J => inferInstanceAs (Fintype (pairData c J).Scratch)
  let si := @Sigma.instFintype (Fin (nPairs c)) F rf (inferInstance : Fintype (Fin (nPairs c)))
  have split := @Fintype.card_sigma (Fin (nPairs c)) F (inferInstance : Fintype (Fin (nPairs c))) rf
  have same := @Fintype.card_congr (Merge.PassScratch c) (Σ J, F J) (finPassScratch c) si (Equiv.refl _)
  apply Eq.trans ?_ (split.symm.trans same.symm)
  change _ = ∑ J : Fin (nPairs c), Fintype.card (pairData c J).Scratch
  simp only [scratchCard,Finset.sum_add_distrib]


/-- The same scratch allocation computed directly from a serialized raw
operand, including operands produced by a previous pass. -/
@[no_expose] noncomputable def rawPassScratchWidthQuery (bound : ℕ) : Query :=
  .addLengths (catalystPrepAncWidthQuery bound) (.addLengths (outerSwapWidthQuery bound)
    (.addLengths (innerSwapWidthQuery bound) (.addLengths (writeWidthQuery bound)
      (catalystPhaseEdgeCount bound))))

theorem rawPassScratchWidthQuery_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c bound) :
    (rawPassScratchWidthQuery bound).eval (mergeTape cuts (encodedBanks c name)) 0 =
      Fintype.card (Merge.PassScratch c) := by
  let t := mergeTape cuts (encodedBanks c name)
  change (catalystPrepAncWidthQuery bound).eval t 0 + ((outerSwapWidthQuery bound).eval t 0 +
    ((innerSwapWidthQuery bound).eval t 0 + ((writeWidthQuery bound).eval t 0 +
      (catalystPhaseEdgeCount bound).eval t 0))) = Fintype.card (Merge.PassScratch c)
  rw [catalystPrepAncWidthQuery_eval bound c name inj cuts table hd hro degree,
    outerSwapWidthQuery_eval bound c name cuts hd hro degree,
    innerSwapWidthQuery_eval bound c name inj cuts table hd hro degree,
    writeWidthQuery_eval bound c name inj cuts table hd hro degree,
    catalystPhaseEdgeCount_eval bound c name inj cuts table hd hro degree]
  exact scratchParts c

theorem ordinaryPassScratchWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryPassScratchWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.PassScratch c) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let t := Input.ofList (encode p).bits
  change ordinaryCatalystPrepAncWidthQuery.eval t 0 + (ordinaryOuterSwapWidthQuery.eval t 0 +
    (ordinaryInnerSwapWidthQuery.eval t 0 + (ordinaryWriteWidthQuery.eval t 0 +
      ordinaryCatalystPhaseEdgeCount.eval t 0))) = Fintype.card (Merge.PassScratch c)
  rw [ordinaryCatalystPrepAncWidthQuery_eval p ordinary, ordinaryOuterSwapWidthQuery_eval p ordinary,
    ordinaryInnerSwapWidthQuery_eval p ordinary, ordinaryWriteWidthQuery_eval p ordinary,
    ordinaryCatalystPhaseEdgeCount_eval p ordinary]
  exact scratchParts c

theorem ordinaryPassScratchWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryPassScratchWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryPassScratchWidthQuery.workspaceBits_le⟩

/-- Complete fresh width from the original ordinary circuit and its substituted bank stream. -/
@[no_expose] noncomputable def ordinaryFreshWidthQuery (banks : Transducer) : Query :=
  sourceFreshWidthQuery banks ordinaryPairResWidthQuery ordinaryRetiredWidthQuery ordinaryPassScratchWidthQuery

theorem ordinaryFreshWidthQuery_components (banks : Transducer) (t : Input) :
    (ordinaryFreshWidthQuery banks).eval t 0 =
      ordinaryPairResWidthQuery.eval t 0 + ((mergeTagCount false 2 banks).eval t 0 +
        (ordinaryRetiredWidthQuery.eval t 0 + ordinaryPassScratchWidthQuery.eval t 0)) := by
  simp only [ordinaryFreshWidthQuery,sourceFreshWidthQuery,Query.eval]

theorem ordinaryFreshWidthQuery_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    {bs : List (Poly (Merge.Sym (Elim.elimChain (orderedRelayChain p))))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks (Elim.elimChain (orderedRelayChain p))))
    (old : (Elim.elimChain (orderedRelayChain p)).Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer)
    (bankExact : banks.output (Input.ofList (encode p).bits) =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly old))) :
    (ordinaryFreshWidthQuery banks).eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.Res (Elim.elimChain (orderedRelayChain p))) :=
  sourceFreshWidthQuery_eval h old inj banks _ bankExact ordinaryPairResWidthQuery ordinaryRetiredWidthQuery
    ordinaryPassScratchWidthQuery (ordinaryPairResWidthQuery_eval p ordinary)
    (ordinaryRetiredWidthQuery_eval p ordinary) (ordinaryPassScratchWidthQuery_eval p ordinary)

theorem ordinaryFreshWidthQuery_factor_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    {bs : List (Poly (Merge.Sym (Elim.elimChain (orderedRelayChain p))))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks (Elim.elimChain (orderedRelayChain p))))
    (old : (Elim.elimChain (orderedRelayChain p)).Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer)
    (bankExact : banks.output (Input.ofList (encode p).bits) =
      nestedNameTape (factorEncodedBanks h old)) :
    (ordinaryFreshWidthQuery banks).eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.Res (Elim.elimChain (orderedRelayChain p))) :=
  sourceFreshWidthQuery_factor_eval h old inj banks _ bankExact ordinaryPairResWidthQuery ordinaryRetiredWidthQuery
    ordinaryPassScratchWidthQuery (ordinaryPairResWidthQuery_eval p ordinary)
    (ordinaryRetiredWidthQuery_eval p ordinary) (ordinaryPassScratchWidthQuery_eval p ordinary)

theorem ordinaryFreshWidthQuery_workspace (banks : Transducer) :
    ∃ C, ∀ n, (ordinaryFreshWidthQuery banks).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(ordinaryFreshWidthQuery banks).workspaceBits_le⟩


end DepthReduction.Uniform.TerminalMergeReceiver
