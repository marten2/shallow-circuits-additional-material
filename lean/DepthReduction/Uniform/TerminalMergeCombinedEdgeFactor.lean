module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeDeltaTape
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeLabel
public import DepthReduction.Uniform.TerminalMergeCombinedInnerSpec

/-! # Exact nonlinear edge contribution of an indexed inner factor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream PairingQueries

noncomputable section

open scoped Classical

def edgeFactorLabelMono (factor : Query) : Query := firstAt (secondAt factor)

def edgeFactorLabelLiteral (factor : Query) : Query :=
  secondAt (secondAt (secondAt (secondAt (secondAt factor))))

@[no_expose] def edgeFactorTape (bound k : ℕ) (f : InnerBaseFields) : Transducer :=
  indexedBankProduct k
    (labelSymTape bound k f.pair (edgeFactorLabelMono f.factor) (edgeFactorLabelLiteral f.factor))
    (edgeDeltaTape k f)

/-- The edge polynomial is the label at its original left occurrence times all
its inner switched pairs. Non-edge factors contribute no rows. -/
def edgeFactorRows (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) : Poly (Sym c) :=
  match (pairData c J).litOf x with
  | .edge m _ _ _ p => mul (labelSym c J m p) (edgeDeltaRows c J x)
  | _ => []

set_option maxHeartbeats 550000 in
theorem edgeFactorTape_output (bound k : ℕ) (f : InnerBaseFields)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (leftArity : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (rightArity : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (m : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (u v : ZMod (2^((pairData c J).k1 m))) (p : Fin ((pairData c J).k1 m))
    (shape : (pairData c J).litOf x = .edge m T u v p)
    (t : Input) (b : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : b < (t.length+2)^k)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (sVal : f.outerSubset.eval t b = subsetName x.2.1)
    (tVal : f.swap.eval t b = x.2.2.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun w : ActiveY c J => name w.val.val) ((pairData c J).litOf x))
    (nVal : f.modulus.eval t b = 2^((pairData c J).tOf x+2)) :
    ∃ rows : Poly (Sym c), rows.Perm (edgeFactorRows c J x) ∧
      indexedOutput k (edgeFactorTape bound k f) t b =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let old : c.Register → ℕ := fun a => name a.val
  let names := factorSymbolicName old
  have width : (pairData c J).tOf x = 3 := by rw [tOf,shape]; rfl
  have leftVal : (edgeFactorLabelMono f.factor).eval t b = m.val.val := by
    simp [edgeFactorLabelMono,firstAt_eval,secondAt_eval,rVal,shape,factorName]
  have literalVal : (edgeFactorLabelLiteral f.factor).eval t b = p.val := by
    simp [edgeFactorLabelLiteral,secondAt_eval,rVal,shape,factorName]
  obtain ⟨ls,lp,lo⟩ := labelSymTape_output bound k f.pair (edgeFactorLabelMono f.factor)
    (edgeFactorLabelLiteral f.factor) c name inj cuts table hd hro leftArity rightArity
    J m p t b raw room jVal leftVal literalVal
  obtain ⟨rs,rp,ro⟩ := edgeDeltaTape_output k c old J x width f t b room jVal mVal sVal tVal rVal nVal
  refine ⟨mul ls rs,?_,?_⟩
  · rw [edgeFactorRows,shape]
    exact labelProduct_perm lp rp
  · rw [edgeFactorTape,indexedBankProduct_output k _ _ t b room _ _ lo ro]
    exact congrArg (Input.ofList ∘ putBank) (labelProduct_map names ls rs).symm

def edgeFactorSelected (factor : Query) : Query := eqQuery (firstAt factor) (smallQuery 4)

@[no_expose] def edgeFactorSlotTape (bound k : ℕ) (f : InnerBaseFields) : Transducer :=
  indexedVariableChoice k (edgeFactorSelected f.factor) (edgeFactorTape bound k f)
    (indexedUnaryValue k (smallQuery 0))

private theorem edgeFactorSelected_eval {P : PairData} (old : P.Y → ℕ) (f : Lit P)
    (q : Query) (t : Input) (b : ℕ) (value : q.eval t b = factorName old f) :
    (edgeFactorSelected q).eval t b = (match f with | .edge .. => true | _ => false).toNat := by
  cases f <;> simp [edgeFactorSelected,eqQuery_eval,firstAt_eval,smallQuery_eval,value,factorName]

set_option maxHeartbeats 480000 in
theorem edgeFactorSlotTape_output (bound k : ℕ) (f : InnerBaseFields)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (leftArity : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (rightArity : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (t : Input) (b : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : b < (t.length+2)^k)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (sVal : f.outerSubset.eval t b = subsetName x.2.1)
    (tVal : f.swap.eval t b = x.2.2.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun w : ActiveY c J => name w.val.val) ((pairData c J).litOf x))
    (nVal : f.modulus.eval t b = 2^((pairData c J).tOf x+2)) :
    ∃ rows : Poly (Sym c), rows.Perm (edgeFactorRows c J x) ∧
      indexedOutput k (edgeFactorSlotTape bound k f) t b =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  have guard := edgeFactorSelected_eval _ _ f.factor t b rVal
  have off (inactive : (edgeFactorSelected f.factor).eval t b = false.toNat)
      (empty : edgeFactorRows c J x = []) :
      ∃ rows : Poly (Sym c), rows.Perm (edgeFactorRows c J x) ∧
        indexedOutput k (edgeFactorSlotTape bound k f) t b =
          Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
    refine ⟨[],empty ▸ List.Perm.refl [],?_⟩
    rw [edgeFactorSlotTape,indexedVariableChoice_output _ _ _ _ _ _ room false inactive,
      ite_eq_right (by decide),indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
    rfl
  cases shape : (pairData c J).litOf x with
  | edge m T u v p =>
    rw [shape] at guard
    rw [edgeFactorSlotTape,indexedVariableChoice_output _ _ _ _ _ _ room true guard,ite_eq_left rfl]
    exact edgeFactorTape_output bound k f c name inj cuts table hd hro leftArity rightArity
      J x m T u v p shape t b raw room jVal mVal sVal tVal rVal nVal
  | _ => exact off (by rw [shape] at guard; exact guard) (by unfold edgeFactorRows; rw [shape])

end

end DepthReduction.Uniform.TerminalMergeSchedule
