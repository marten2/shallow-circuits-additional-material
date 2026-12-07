module

public import DepthReduction.Uniform.TerminalOrdinaryMergeFrame
public import DepthReduction.Uniform.TerminalMergeRetiredWidth

/-! # Reuse the bank merge on a certified raw operand

The raw input graph is expressed by an exact cut table and its ordered
banks. All queries are on the original tape of this pass, so moving
from the ordinary initialization to a child does not change the
monomial and routing algorithms.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten ShorProductExtensionPacking

noncomputable section

def rawMergedBanks (bound : ℕ) : Transducer :=
  let k := (mergedCount mergePairCount).outputDegree
  mergedBankTape mergePairCount (combinedPairEmitter k bound (positionQuery k))
    (indexedFullRetirementBank bound k)

theorem rawMergedBanks_output (bound : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) :
    ∃ banks : List (Poly (Sym c)), List.Forall₂ List.Perm banks (symBanks c) ∧
      (rawMergedBanks bound).output (mergeTape cuts (encodedBanks c name)) =
        nestedNameTape (banks.map (List.map (List.map
          (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let k := (mergedCount mergePairCount).outputDegree
  let combined := combinedPairEmitter k bound (positionQuery k)
  let retirement := indexedFullRetirementBank bound k
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have count : mergePairCount.eval t 0 = nPairs c := by
    rw [show t = mergeTape cuts (encodedBanks c name) from rfl,mergePairCount_eval,encodedBanks,List.length_map]
    rfl
  have room (J : Fin (nPairs c)) : J.val < (t.length+2)^k := by
    have dom := (mergedCount mergePairCount).eval_lt t 0
    have header : (mergedCount mergePairCount).eval t 0 = nPairs c+1 := by
      simp only [mergedCount,Query.eval,Arith.eval,smallQuery_eval,count]
    change J.val < (t.length+2)^(mergedCount mergePairCount).outputDegree
    rw [header] at dom
    exact (J.isLt.trans (Nat.lt_succ_self _)).trans dom
  have left (J : Fin (nPairs c)) (m : (pairData c J).T1) : (pairData c J).k1 m ≤ bound := by
    let b := (pairData c J).D1.get m.val
    have mem : b.map (fun a : ActiveY c J => a.val.val) ∈ bankAt c (2*J.val) := by
      rw [← pairData_D1 hd hro J]
      exact List.mem_map_of_mem (List.get_mem _ _)
    have length := degree _ (bankAt_mem mem) _ mem
    change b.length ≤ bound
    simpa only [List.length_map] using length
  have right (J : Fin (nPairs c)) (m : (pairData c J).T2) : (pairData c J).k2 m ≤ bound := by
    let b := (pairData c J).D2.get m.val
    have mem : b.map (fun a : ActiveY c J => a.val.val) ∈ bankAt c (2*J.val+1) := by
      rw [← pairData_D2 hd hro J]
      exact List.mem_map_of_mem (List.get_mem _ _)
    have length := degree _ (bankAt_mem mem) _ mem
    change b.length ≤ bound
    simpa only [List.length_map] using length
  have comb (J : Fin (nPairs c)) :
      ∃ rows : Poly (Sym c), rows.Perm (dCombSym c J) ∧ indexedOutput k combined t J.val =
        Input.ofList (putBank (rows.map (List.map names))) :=
    combinedPairEmitter_output k bound (positionQuery k) c name inj cuts table hd hro J t J.val
      rfl (room J) left right (positionQuery_eval _ _ _ (room J))
  have retire (J : Fin (nPairs c)) :
      ∃ rows : Poly (Sym c), rows.Perm (retWriter c J) ∧ indexedOutput k retirement t J.val =
        Input.ofList (putBank (rows.map (List.map names))) :=
    indexedFullRetirementBank_writer bound k c name inj cuts table hd hro J t rfl (room J) (left J) (right J)
  exact mergedBankTape_names mergePairCount combined retirement t c count
    (fun J => Classical.choose (comb J)) (fun J => Classical.choose (retire J)) names
    (fun J => (Classical.choose_spec (comb J)).2) (fun J => (Classical.choose_spec (retire J)).2)
    (fun J => (Classical.choose_spec (comb J)).1) (fun J => (Classical.choose_spec (retire J)).1)

def rawMergeChildTape (bound : ℕ) : Transducer :=
  (numericMergeBody true factorPhysicalBanks).comp (rawMergedBanks bound)

theorem rawMergeChildTape_output (bound : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) :
    let old : c.Register → ℕ := fun a => name a.val
    ∃ banks : List (Poly (Sym c)), ∃ h : List.Forall₂ List.Perm banks (symBanks c),
      let d := factorChildChain (factorExpandedBanks h)
      let names := factorPositionCode old
      let nextCuts := encodedCuts d names
      (rawMergeChildTape bound).output (mergeTape cuts (encodedBanks c name)) =
        mergeTape nextCuts (encodedBanks d names) ∧
      CutTable d names nextCuts ∧ IsHD d ∧ DegreeLE d 10 ∧
      List.Forall₂ List.Perm d.banks ((mergeBanks c).map (rename (receiverRelabel h))) := by
  let old : c.Register → ℕ := fun a => name a.val
  obtain ⟨rows,h,emit⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  refine ⟨rows,h,?_⟩
  rw [rawMergeChildTape,Transducer.comp_output,emit]
  exact factorPhysicalChild_output old (fun _ _ eq => Subtype.ext (inj eq)) h

theorem rawMergeChildTape_workspace (bound : ℕ) :
    ∃ C, ∀ n, (rawMergeChildTape bound).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawMergeChildTape bound).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
