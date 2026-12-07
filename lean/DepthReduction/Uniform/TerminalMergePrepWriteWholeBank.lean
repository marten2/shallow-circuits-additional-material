module

public import DepthReduction.Uniform.TerminalMergePrepWriteKappaScan
public import DepthReduction.Uniform.TerminalOrdinaryRetirementBanks
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Join the raw shared-port and κ₁ coherent write banks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut TerminalOrdinaryElimination
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- All κ₁ rows in raw source pair order. -/
@[no_expose] def prepWriteKappaBankEmitter (bound : ℕ) : Transducer :=
  let k := mergePairCount.outputDegree
  phiFlatten 0 mergePairCount (prepWriteKappaPairEmitter k bound (packedOffset 0 k))

def prepWriteKappaBank (c : ActiveChain) : Poly (Pos c) :=
  (List.finRange (nPairs c)).flatMap (prepWriteKappaPair c)

set_option maxHeartbeats 550000 in
theorem prepWriteKappaBankEmitter_output (bound : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) :
    let old := fun a : c.Register => name a.val
    ∃ cubic : Poly (Pos c), cubic.Perm (prepWriteKappaBank c) ∧
      (prepWriteKappaBankEmitter bound).output (mergeTape cuts (encodedBanks c name)) =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let n := nPairs c
  let k := mergePairCount.outputDegree
  let old : c.Register → ℕ := fun a => name a.val
  let pair := packedOffset 0 k
  have size : mergePairCount.eval t 0 = n := by
    change mergePairCount.eval (mergeTape cuts (encodedBanks c name)) 0 = _
    rw [mergePairCount_eval]
    simp only [encodedBanks,List.length_map,nPairs,n]
  have atPair (J : Fin n) : ∃ cubic : Poly (Pos c), cubic.Perm (prepWriteKappaPair c J) ∧
      indexedOutput k (prepWriteKappaPairEmitter k bound pair) t (addressOf t k 0 J.val) =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
    have cap : mergePairCount.eval t 0 < (t.length+2)^k := mergePairCount.eval_lt t 0
    rw [size] at cap
    have fit := J.isLt.trans cap
    have room : addressOf t k 0 J.val < (t.length+2)^k := by
      simpa only [addressOf,Nat.zero_mul,Nat.zero_add] using fit
    have offset := (packedSplit_eval 0 k t 0 J.val (by simp) fit).2
    exact prepWriteKappaPairEmitter_output k bound pair c name inj cuts table hd hro degree J t _
      rfl room offset
  let built := fun J => Classical.choose (atPair J)
  let poly := (List.finRange n).flatMap built
  have exact : indexedOutput 0 (prepWriteKappaBankEmitter bound) t 0 =
      Input.ofList (putBank ((List.finRange n).flatMap (fun j => (built j).map (List.map (factorPositionCode old))))) :=
    phiFlatten_output _ _ _ _ _ _ (by simp) size _ (fun j => by
      simpa only [Nat.zero_add] using (Classical.choose_spec (atPair j)).2)
  refine ⟨poly,?_,?_⟩
  · exact (List.Perm.refl (List.finRange n)).flatMap (fun J _ => (Classical.choose_spec (atPair J)).1)
  · change (prepWriteKappaBankEmitter bound).output t =
      Input.ofList (putBank (poly.map (List.map (factorPositionCode old))))
    rw [indexedOutput_zero] at exact
    rw [exact,show poly = _ from rfl,List.map_flatMap]

def prepWriteWholeBank (c : ActiveChain) : Poly (Pos c) :=
  prepWritePreBank c ++ prepWriteKappaBank c

/-- Concatenate the two generated sources under one bank header. -/
@[no_expose] def prepWriteWholeBankEmitter (bound : ℕ) : Transducer :=
  indexedTermAppend 0 (prepWritePreBankEmitter bound) (prepWriteKappaBankEmitter bound)

theorem prepWriteWholeBankEmitter_output (bound : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) :
    let old := fun a : c.Register => name a.val
    ∃ cubic : Poly (Pos c), cubic.Perm (prepWriteWholeBank c) ∧
      (prepWriteWholeBankEmitter bound).output (mergeTape cuts (encodedBanks c name)) =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  obtain ⟨pre,hpre,preOut⟩ := prepWritePreBankEmitter_output bound c name inj cuts table hd hro degree
  obtain ⟨kap,hkap,kapOut⟩ := prepWriteKappaBankEmitter_output bound c name inj cuts table hd hro degree
  refine ⟨pre++kap,hpre.append hkap,?_⟩
  have stream := indexedBankAppend_output 0 (prepWritePreBankEmitter bound) (prepWriteKappaBankEmitter bound)
    t 0 (by simp) (pre.map (List.map (factorPositionCode old))) (kap.map (List.map (factorPositionCode old)))
    (by simpa only [indexedOutput_zero] using preOut) (by simpa only [indexedOutput_zero] using kapOut)
  simpa only [indexedOutput_zero,List.map_append,prepWriteWholeBankEmitter] using stream

end

end DepthReduction.Uniform.TerminalMergeReceiver
