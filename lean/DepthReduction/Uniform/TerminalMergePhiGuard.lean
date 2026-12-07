module

public import DepthReduction.Uniform.TerminalMergePhiSlot
public import DepthReduction.Uniform.TerminalMergeSecondFlatten

/-! # Address and filter the inner quadratic shifts for a record target -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords
  TerminalMergeReceiver TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

/-- Only copy-resources selected by the catalyst subset write into the
substituted kernel. A matching resource name is tested on the source. -/
def phiRecordGuard (bound degree : ℕ) (f : InnerBaseFields) (slot target : Query) : Query :=
  andQuery (maskBitQuery 5 f.innerSubset (.arithAt .add slot (smallQuery 2)))
    (andQuery (innerRecordSlotQuery f.factor slot)
      (eqQuery (innerRecordResourceQuery bound degree f.pair f.monomial f.factor slot) target))

def phiRecordEmitter (bound degree : ℕ) (f : InnerBaseFields) (slot target : Query) : Transducer :=
  indexedVariableChoice degree (phiRecordGuard bound degree f slot target)
    (phiSlotEmitter degree f) (indexedUnaryValue degree (smallQuery 0))

theorem phiRecordGuard_eval (bound degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2)) (p : Fin ((pairData c J).tOf x))
    (w : (pairData c J).Res) (f : InnerBaseFields) (slot target : Query)
    (t : Input) (b : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : b < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t b = subsetName S) (pVal : slot.eval t b = p.val)
    (wVal : target.eval t b = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    (phiRecordGuard bound degree f slot target).eval t b =
      (decide (p.succ.succ ∈ S.val ∧ (((pairData c J).litOf x).slots p).recWire = some w.val)).toNat := by
  let P := pairData c J
  let coord := Query.arithAt .add slot (smallQuery 2)
  have cc : coord.eval t b = p.succ.succ.val := by
    simp [coord,Query.eval,Arith.eval,pVal,Fin.val_succ]
  have atBit := maskBitQuery_subset_eval 5 f.innerSubset coord t b S p.succ.succ iVal cc
    (p.succ.succ.isLt.trans_le (innerArity_le_five x)).le
  have atRec := innerRecordSlotQuery_eval (fun a : ActiveY c J => name a.val.val)
    (P.litOf x) p f.factor slot t b rVal pVal
  let source := innerRecordResourceQuery bound degree f.pair f.monomial f.factor slot
  have code := eqQuery_eval source target t b
  change (maskBitQuery 5 f.innerSubset coord).eval t b *
    ((innerRecordSlotQuery f.factor slot).eval t b * (eqQuery source target).eval t b) = _
  rw [atBit,atRec,code]
  cases rec : ((P.litOf x).slots p).recWire with
  | none => simp
  | some v =>
    have vd : v.isData = false := (innerRecordSlot_copied (P.litOf x) p v rec).2.1
    let u : P.Res := ⟨v,vd⟩
    have resource := innerRecordResourceQuery_eval bound degree f.pair f.monomial f.factor slot
      c name inj cuts table hd hro J x.1 (P.litOf x) p t b raw room left jVal mVal rVal pVal u rec
    have names : Function.Injective (factorPairName (fun a : c.Register => name a.val)) :=
      factorPairName_injective (fun a : c.Register => name a.val)
        (fun a b eq => Subtype.ext (inj eq))
    rw [show source.eval t b = _ from resource,wVal]
    by_cases selected : p.succ.succ ∈ S.val <;> by_cases same : v = w.val
    · have eq : u = w := Subtype.ext same
      simp [selected,same,eq]
    · have ne : (⟨J,u⟩ : PairRes c) ≠ ⟨J,w⟩ := by
        intro eq
        exact same (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp eq).2))
      have unequal := fun e => ne (names e)
      simpa [selected,same] using unequal
    · simp [selected]
    · simp [selected]

set_option maxHeartbeats 600000 in
theorem phiRecordEmitter_output (bound degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2)) (p : Fin ((pairData c J).tOf x))
    (w : (pairData c J).Res) (f : InnerBaseFields) (slot target : Query)
    (t : Input) (b : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : b < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (sVal : f.outerSubset.eval t b = subsetName x.2.1)
    (tVal : f.swap.eval t b = x.2.2.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t b = subsetName S) (pVal : slot.eval t b = p.val)
    (nVal : f.modulus.eval t b = 2^((pairData c J).tOf x+2))
    (wVal : target.eval t b = factorPairName (fun a : c.Register => name a.val) ⟨J,w⟩) :
    ∃ rows : List (List (Sym c)),
      rows.Perm (if p.succ.succ ∈ S.val ∧ (((pairData c J).litOf x).slots p).recWire = some w.val
        then rename (ownSym c J) (dqR ((pairData c J).catIn x S) ((pairData c J).kinCoord x S)) else []) ∧
      indexedOutput degree (phiRecordEmitter bound degree f slot target) t b =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let selected := p.succ.succ ∈ S.val ∧ (((pairData c J).litOf x).slots p).recWire = some w.val
  have guard := phiRecordGuard_eval bound degree c name inj cuts table hd hro J x S p w f slot target t b
    raw room left jVal mVal rVal iVal pVal wVal
  change (phiRecordGuard bound degree f slot target).eval t b = (decide selected).toNat at guard
  unfold phiRecordEmitter
  rw [indexedVariableChoice_output _ _ _ _ _ _ room _ guard]
  change ∃ rows : List (List (Sym c)),
    rows.Perm (if selected then _ else []) ∧
    (if decide selected then indexedOutput degree (phiSlotEmitter degree f) t b
      else indexedOutput degree (indexedUnaryValue degree (smallQuery 0)) t b) =
      Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val)))))
  by_cases h : selected
  · simp only [h,decide_true,ite_true]
    exact phiSlotEmitter_output degree c (fun a => name a.val) J x S f t b room
      jVal mVal sVal tVal rVal iVal nVal
  · refine ⟨[],by simp [h],?_⟩
    rw [decide_eq_false h]
    simp only [Bool.false_eq_true,ite_false,List.map_nil]
    rw [indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
    rfl

end

end DepthReduction.Uniform.TerminalMergeSchedule
