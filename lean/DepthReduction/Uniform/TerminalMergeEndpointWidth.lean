module

public import DepthReduction.Uniform.TerminalMergeRetiredWidth
public import DepthReduction.Uniform.TerminalMergeFreshWidth

/-! # Exact port, work, pre and label counts from a source frame -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalMergeRecords TerminalNamedCut
  TerminalOrdinaryElimination TerminalNameFlatten SerializedSeedNames
  Manuscript Merge Manuscript.Pair PairData

set_option maxHeartbeats 320000

def pairEndpointWidth (P : PairData) : ℕ :=
  2*Fintype.card P.Y + Fintype.card {a : P.Y // P.side a = .y1} +
    Fintype.card {a : P.Y // P.side a = .y0}

/-- Two wires for each active input, a pre wire on the middle side,
and a label wire on the left side. -/
@[no_expose] def endpointWidthQuery : Query :=
  .addLengths (.arithAt .mul (numeral 2) (countRawPairField inPairQuery))
    (.addLengths (countRawPairField (retiredPairField .w1Z))
      (countRawPairField (retiredPairField .w0Z)))

private def chosenSide (pre : Bool) : Side :=
  if pre then .y1 else .y0

private def countSide (pre : Bool) : Ret :=
  if pre then .w1Z else .w0Z

private theorem sideAt (c : ActiveChain) (J : Fin (nPairs c)) (pre : Bool) (a : c.Register)
    (inside : inPair c J.val a.val = true) :
    retiredAt c J (countSide pre) a =
      decide (ySide c J.val ⟨a,inside⟩ = chosenSide pre) := by
  rw [retiredAt,dite_eq_left inside]
  cases pre <;> rfl

private def endpointSideChart (c : ActiveChain) (J : Fin (nPairs c)) (pre : Bool) :
    {a : c.Register // retiredAt c J (countSide pre) a = true} ≃
      {a : (pairData c J).Y // (pairData c J).side a = chosenSide pre} where
  toFun x := by
    have inside : inPair c J.val x.val.val = true := by
      by_contra outside
      simpa only [retiredAt,dite_eq_right outside,Bool.false_eq_true] using x.property
    have side := x.property
    rw [sideAt _ _ _ _ inside,decide_eq_true_eq] at side
    exact ⟨⟨x.val,inside⟩,by simpa only [pairData_side] using side⟩
  invFun x := by
    let a : ActiveY c J.val := x.val
    refine ⟨a.val,?_⟩
    rw [sideAt _ _ _ _ a.property,decide_eq_true_eq]
    simpa only [pairData_side] using x.property
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

theorem endpointWidthQuery_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) :
    endpointWidthQuery.eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), pairEndpointWidth (pairData c J) := by
  let t := mergeTape cuts (encodedBanks c name)
  have both : (countRawPairField inPairQuery).eval t 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).Y := by
    rw [countRawPairField_eval c name inj _ _ (fun J a => inPair c J.val a.val)
      (inPairQuery_encoded c name inj cuts table),Fintype.card_sigma]
  have side (pre : Bool) : (countRawPairField (retiredPairField (countSide pre))).eval t 0 =
      ∑ J : Fin (nPairs c), Fintype.card {a : (pairData c J).Y // (pairData c J).side a = chosenSide pre} := by
    have count := countRawPairField_eval c name inj cuts (retiredPairField (countSide pre))
      (fun J a => retiredAt c J (countSide pre) a) (by
        dsimp only
        intro J a
        have guard := inPairQuery_encoded c name inj cuts table J a
        by_cases inside : inPair c J.val a.val = true
        · have value := retiredFieldQuery_encoded c name inj cuts table J ⟨a,inside⟩ (countSide pre)
          have ready := andQuery_eval guard value
          rw [inside,Bool.true_and] at ready
          rw [retiredAt,dite_eq_left inside]
          exact ready
        · have none : inPair c J.val a.val = false := Bool.eq_false_iff.mpr inside
          simp [retiredPairField,andQuery,Query.eval,Arith.eval,guard,none,retiredAt])
    rw [count,Fintype.card_sigma]
    exact Finset.sum_congr rfl fun J _ => Fintype.card_congr (endpointSideChart c J pre)
  change (numeral 2).eval t 0 * (countRawPairField inPairQuery).eval t 0 +
    ((countRawPairField (retiredPairField .w1Z)).eval t 0 +
      (countRawPairField (retiredPairField .w0Z)).eval t 0) = _
  rw [numeral_eval,both,show Ret.w1Z = countSide true from rfl,side,
    show Ret.w0Z = countSide false from rfl,side,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun J _ => by simp [pairEndpointWidth,chosenSide,Nat.add_assoc])

@[no_expose] def ordinaryEndpointWidthQuery : Query :=
  queryThrough endpointWidthQuery ordinaryEliminatedRaw

theorem ordinaryEndpointWidthQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ordinaryEndpointWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      ∑ J : Fin (nPairs c), pairEndpointWidth (pairData c J) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have tap : raw = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name :=
    eliminatedName_injective (c := orderedRelayChain p) (wireName (n := n)) wireName_injective
  have cuts : CutTable c name (emittedEliminatedCuts p) := emittedEliminatedCuts_valid p ordinary
  change endpointWidthQuery.eval raw 0 = ∑ J : Fin (nPairs c), pairEndpointWidth (pairData c J)
  rw [tap]
  exact endpointWidthQuery_eval c name ij _ cuts

theorem ordinaryEndpointWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryEndpointWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryEndpointWidthQuery.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeReceiver
