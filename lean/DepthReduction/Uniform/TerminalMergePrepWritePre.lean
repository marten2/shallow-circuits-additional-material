module

public import DepthReduction.Uniform.TerminalMergePrepWriteBank
public import DepthReduction.Uniform.TerminalMergeExteriorPair
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # The source-emitted shared-port part of the coherent write polynomial -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false

def prepWritePreTarget (pair wire : Query) : Query :=
  pairQuery pair (pairQuery (smallQuery 3) wire)

theorem prepWritePreTarget_eval (pair wire : Query) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (shared : ySide c J a = .y1) (t : Input) (i : ℕ)
    (pVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (prepWritePreTarget pair wire).eval t i =
      factorPairName old ⟨J,(pairData c J).uFEa (.inr (.inl ⟨a,shared⟩))⟩ := by
  simp only [prepWritePreTarget,pairQuery_eval,smallQuery_eval,pVal,wVal]
  rfl

private def prepWritePreSiteEmitter (bound : ℕ) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := packedOffset 0 k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let live := andQuery (exteriorPairAdmitted pair wire) (sharedPortPrepQuery pair wire)
  indexedVariableChoice k live (prepWriteRowEmitter k bound pair (prepWritePreTarget pair wire))
    (indexedUnaryValue k (smallQuery 0))

/-- Enumerate every pre-hop target directly from the cut and bank tape.
One row is emitted per shared port, even when its shift is empty. -/
@[no_expose] def prepWritePreBankEmitter (bound : ℕ) : Transducer :=
  phiFlatten 0 exteriorPairCount (prepWritePreSiteEmitter bound)

def prepWriteTargetPosition (c : ActiveChain) (J : Fin (nPairs c))
    (w : (pairData c J).KinW ⊕ (pairData c J).RecT) : Pos c :=
  headPos ⟨J,(pairData c J).uFEa w⟩

def prepWritePreSite (c : ActiveChain)
    (j : Fin (nPairs c * (activeNames c).length)) : Poly (Pos c) :=
  let J := (finProdFinEquiv.symm j).1
  let a := (activeDepthLayout c).symm (finProdFinEquiv.symm j).2
  if live : inPair c J.val a.val = true then
    let b : ActiveY c J := ⟨a,live⟩
    if shared : ySide c J b = .y1 then
      let f : (pairData c J).RecT := .inl ⟨b,shared⟩
      rename (prepWriteTargetPosition c J) (CoherentWrite.row ((pairData c J).uFRows f) f)
    else []
  else []

/-- A fixed order of the actual coherent-write occurrences addressing
the shared ports. The κ₁ rows are a separate part of the polynomial. -/
def prepWritePreBank (c : ActiveChain) : Poly (Pos c) :=
  (List.finRange _).flatMap (prepWritePreSite c)

set_option maxHeartbeats 850000 in
theorem prepWritePreBankEmitter_output (bound : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) :
    let old := fun a : c.Register => name a.val
    ∃ cubic : Poly (Pos c), cubic.Perm (prepWritePreBank c) ∧
      (prepWritePreBankEmitter bound).output (mergeTape cuts (encodedBanks c name)) =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let n := nPairs c * (activeNames c).length
  let k := exteriorPairCount.outputDegree
  let slot := packedOffset 0 k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let live := andQuery (exteriorPairAdmitted pair wire) (sharedPortPrepQuery pair wire)
  let empty := indexedUnaryValue k (smallQuery 0)
  let emit := prepWriteRowEmitter k bound pair (prepWritePreTarget pair wire)
  let old : c.Register → ℕ := fun a => name a.val
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have one (j : Fin n) : ∃ out : Poly (Pos c), out.Perm (prepWritePreSite c j) ∧
      indexedOutput k (prepWritePreSiteEmitter bound) t (addressOf t k 0 j.val) =
        Input.ofList (putBank (out.map (List.map (factorPositionCode old)))) := by
    let r := addressOf t k 0 j.val
    let J := (E.symm j).1
    let rank := (E.symm j).2
    let a := (activeDepthLayout c).symm rank
    have fit : j.val < (t.length+2)^k := by
      have lim : exteriorPairCount.eval t 0 < (t.length+2)^k := exteriorPairCount.eval_lt t 0
      rw [size] at lim
      exact j.isLt.trans lim
    have room : r < (t.length+2)^k := by
      simpa only [r,addressOf,Nat.zero_mul,Nat.zero_add] using fit
    have offset := (packedSplit_eval 0 k t 0 j.val (by simp) fit).2
    have split := congrArg Fin.val (E.apply_symm_apply j)
    change rank.val + (activeNames c).length * J.val = j.val at split
    have addr : slot.eval t r = J.val*(activeNames c).length+rank.val := by
      rw [show slot.eval t r = j.val from offset]
      simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
    obtain ⟨pVal,_,wVal⟩ := exteriorSlot_eval k slot c name inj cuts r room J rank addr
    have keep := exteriorPairAdmitted_eval pair wire c name inj cuts table J a r pVal wVal
    change (exteriorPairAdmitted pair wire).eval t r = _ at keep
    have branch : indexedOutput k (prepWritePreSiteEmitter bound) t r =
        indexedOutput k (indexedVariableChoice k live emit empty) t r := rfl
    have offCase (off : live.eval t r = false.toNat) (nil : prepWritePreSite c j = []) :
        ∃ out : Poly (Pos c), out.Perm (prepWritePreSite c j) ∧
          indexedOutput k (prepWritePreSiteEmitter bound) t r =
            Input.ofList (putBank (out.map (List.map (factorPositionCode old)))) := by
      refine ⟨[],by rw [nil],?_⟩
      rw [branch,indexedVariableChoice_output _ _ _ _ _ _ room false off,ite_eq_right (by decide),
        indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
      rfl
    by_cases active : inPair c J.val a.val = true
    · let b : ActiveY c J := ⟨a,active⟩
      have ready := sharedPortPrepQuery_eval pair wire c name cuts table J b r pVal wVal
      change (sharedPortPrepQuery pair wire).eval t r = (decide (ySide c J b = .y1)).toNat at ready
      have flag : live.eval t r = (decide (ySide c J b = .y1)).toNat := by
        change (exteriorPairAdmitted pair wire).eval t r * (sharedPortPrepQuery pair wire).eval t r = _
        rw [keep,active,Bool.toNat_true,Nat.one_mul,ready]
      by_cases sh : ySide c J b = .y1
      · let f : (pairData c J).RecT := .inl ⟨b,sh⟩
        have target := prepWritePreTarget_eval pair wire c old J b sh t r pVal wVal
        obtain ⟨cubic,perm,bytes⟩ := prepWriteRowEmitter_output k bound pair (prepWritePreTarget pair wire)
          c name inj cuts table hd hro J f t r rfl room (Width.k1_le degree J) (Width.k2_le degree J)
          pVal target
        refine ⟨rename (prepWriteTargetPosition c J) cubic,?_,?_⟩
        · unfold prepWritePreSite
          rw [dite_eq_left active,dite_eq_left sh]
          exact perm.map _
        · rw [branch,indexedVariableChoice_output _ _ _ _ _ _ room true (by rw [flag,decide_eq_true sh]),
            ite_eq_left rfl,show indexedOutput k emit t r = _ from bytes]
          simp only [rename,List.map_map,Function.comp_def,prepWriteTargetPosition,old]
          rfl
      · apply offCase (by rw [flag,decide_eq_false sh])
        unfold prepWritePreSite
        rw [dite_eq_left active,dite_eq_right sh]
    · have off := Bool.eq_false_iff.mpr active
      apply offCase
      · change (exteriorPairAdmitted pair wire).eval t r * _ = _
        rw [keep,off,Bool.toNat_false,Nat.zero_mul]
      · unfold prepWritePreSite
        exact dite_eq_right active
  let built := fun j => Classical.choose (one j)
  let poly := (List.finRange n).flatMap built
  have center : indexedOutput 0 (prepWritePreBankEmitter bound) t 0 =
      Input.ofList (putBank ((List.finRange n).flatMap (fun j => (built j).map (List.map (factorPositionCode old))))) :=
    phiFlatten_output _ _ _ _ _ _ (by simp) size _ (fun j => by simpa only [Nat.zero_add] using (Classical.choose_spec (one j)).2)
  refine ⟨poly,?_,?_⟩
  · change ((List.finRange n).flatMap built).Perm ((List.finRange n).flatMap (prepWritePreSite c))
    exact List.Perm.flatMap (List.Perm.refl _) (fun j _ => (Classical.choose_spec (one j)).1)
  · change (prepWritePreBankEmitter bound).output t =
      Input.ofList (putBank (poly.map (List.map (factorPositionCode old))))
    rw [indexedOutput_zero] at center
    rw [center,show poly = _ from rfl,List.map_flatMap]

end

end DepthReduction.Uniform.TerminalMergeReceiver
