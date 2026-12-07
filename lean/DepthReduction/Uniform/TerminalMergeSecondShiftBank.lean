module

public import DepthReduction.Uniform.TerminalMergeSecondInnerRectangle
public import DepthReduction.Uniform.TerminalMergeBankIndexed
public import DepthReduction.Uniform.TerminalMergeSecondFactorCount

/-! # Serialize the packed inner candidates of a selected κ₂ shift -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking TerminalNameFlatten

def shiftOuterModulus (degree bound : ℕ) (pair mono : Query) : Query :=
  modulusQuery bound (secondArityQuery degree pair mono)

def innerShiftCount (degree bound : ℕ) (pair mono subset outer : Query) : Query :=
  let modulus := shiftOuterModulus degree bound pair mono
  let swap := swapPresentQuery modulus (maskCardQuery bound subset) outer
  andQuery swap (.arithAt .mul (rightFactorCount degree bound pair mono subset) (smallQuery innerRecordRadix))

theorem shiftSwapQueries_eval (degree bound : ℕ) (pair mono subset outer : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (uVal : outer.eval t r = u.val) :
    let mod := shiftOuterModulus degree bound pair mono
    let card := maskCardQuery bound subset
    let option := swapAt (pairData c J) m S u
    (swapFirstQuery mod card outer).eval t r = (option.map (fun τ => τ.val.val)).getD u.val ∧
      (swapPresentQuery mod card outer).eval t r = option.isSome.toNat := by
  let mod := shiftOuterModulus degree bound pair mono
  have a := secondArityQuery_source degree pair mono c name cuts hd hro J m t r raw room jVal mVal
  have n : mod.eval t r = 2^((pairData c J).k2 m) := by
    unfold mod shiftOuterModulus
    rw [modulusQuery_eval _ _ _ _ (a.symm ▸ arity),a]
  exact swapQueries_swapAt _ m S u mod (maskCardQuery bound subset) outer t r n
    (maskCardQuery_subset_eval _ _ _ _ _ arity sVal) uVal

theorem innerShiftCount_eval (degree bound : ℕ) (pair mono subset outer : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (uVal : outer.eval t r = u.val) :
    (innerShiftCount degree bound pair mono subset outer).eval t r =
      if (swapAt (pairData c J) m S u).isSome then (orderedFactors (pairData c J) m S bound).length*innerRecordRadix
      else 0 := by
  have swap := (shiftSwapQueries_eval degree bound pair mono subset outer c name cuts hd hro J m S
    u t r raw room arity jVal mVal sVal uVal).2
  have count := rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro
    J m S t r raw room arity jVal mVal sVal
  unfold innerShiftCount
  simp only [andQuery,Query.eval,Arith.eval,swap,count,smallQuery_eval]
  cases (swapAt (pairData c J) m S u).isSome <;> simp

def packInnerFields (degree bound : ℕ) (pair mono subset outer : Query) : InnerBaseFields × Query :=
  let d := (innerShiftCount degree bound pair mono subset outer).outputDegree
  let r := packedRequest degree d
  let s := packedOffset degree d
  let f := Query.arithAt .div s (smallQuery innerRecordRadix)
  let localIdx := Query.arithAt .mod s (smallQuery innerRecordRadix)
  let k := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let field := Query.reindex (rightFactorRead degree bound k pair mono subset) (packAddress k r f)
  let mod := shiftOuterModulus degree bound pair mono
  let swap := Query.reindex (swapFirstQuery mod (maskCardQuery bound subset) outer) r
  let inner := Query.arithAt .div localIdx (smallQuery (16*7))
  let half := Query.arithAt .mod (.arithAt .div localIdx (smallQuery 7)) (smallQuery 16)
  let coordinate := Query.arithAt .mul (smallQuery 2) half
  let arm := Query.arithAt .mod localIdx (smallQuery 7)
  (⟨.reindex pair r,.reindex mono r,.reindex subset r,swap,field,inner,innerModulusQuery field,coordinate⟩,arm)

def padInnerQuery (q : BoundedTermQuery 3) : TermQuery :=
  ⟨q.arity,fun p => if h : p.val < 3 then q.literal ⟨p.val,h⟩ else smallQuery 0⟩

theorem padInnerQuery_matches {α : Type} (q : BoundedTermQuery 3) (t : Input) (pos : ℕ)
    (name : α → ℕ) (row : Option (List α)) (h : q.Matches t pos name row) :
    (padInnerQuery q).Matches t pos name row := by
  cases row with
  | none => exact h
  | some xs =>
    obtain ⟨positive,cap,width,fields⟩ := h
    refine ⟨positive,cap.trans (by decide),width,?_⟩
    intro i x found
    have fit : i.val < 3 := (List.getElem?_eq_some_iff.mp found).1.trans_le cap
    change (if h : i.val < 3 then q.literal ⟨i.val,h⟩ else smallQuery 0).eval t pos = name x
    rw [dite_eq_left fit]
    exact fields ⟨i.val,fit⟩ x found

def innerShiftBankTerm (z : Bool) (degree bound : ℕ) (pair mono subset outer : Query) : TermQuery :=
  let fields := packInnerFields degree bound pair mono subset outer
  let d := (innerShiftCount degree bound pair mono subset outer).outputDegree
  padInnerQuery (innerRecordQuery z bound (degree+d) fields.1 fields.2)

@[no_expose] def innerShiftBankSerializer (z : Bool) (degree bound : ℕ) (pair mono subset outer : Query) : Transducer :=
  indexedCandidateBank degree (innerShiftCount degree bound pair mono subset outer)
    (innerShiftBankTerm z degree bound pair mono subset outer)

noncomputable def innerShiftCandidate (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (τ : (pairData c J).Tau m S)
    (bound : ℕ) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) (slot : ℕ) :
    Option (List (Sym c)) :=
  let i := slot/innerRecordRadix
  let j := slot%innerRecordRadix
  if h : i < (orderedFactors (pairData c J) m S bound).length then
    let factor := Classical.choose (orderedFactor_litOf c J m S τ bound leftArity ⟨i,h⟩)
    innerRecordOption z c J ⟨m,S,τ,factor⟩ (j/(16*7)) (j/7%16) (j%7)
  else none

theorem innerShiftSlot_matches (z : Bool) (degree bound : ℕ) (pair mono subset outer : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (t : Input) (r slot : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (uVal : outer.eval t r = u.val)
    (swapped : swapAt (pairData c J) m S u = some τ)
    (live : slot < (orderedFactors (pairData c J) m S bound).length*innerRecordRadix) :
    let d := (innerShiftCount degree bound pair mono subset outer).outputDegree
    (innerShiftBankTerm z degree bound pair mono subset outer).Matches
      t (addressOf t d r slot) (factorSymbolicName (fun a : c.Register => name a.val))
        (innerShiftCandidate z c J m S τ bound leftArity slot) := by
  let P := pairData c J
  let count := innerShiftCount degree bound pair mono subset outer
  let d := count.outputDegree
  let pos := addressOf t d r slot
  let request := packedRequest degree d
  let offset := packedOffset degree d
  let component := packInnerFields degree bound pair mono subset outer
  let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let localIdx := slot%innerRecordRadix
  let ordinal := slot/innerRecordRadix
  have capacity : count.eval t r = (orderedFactors P m S bound).length*innerRecordRadix := by
    rw [show count = innerShiftCount degree bound pair mono subset outer from rfl,
      innerShiftCount_eval degree bound pair mono subset outer c name inj cuts table hd hro J m S
        u t r raw room arity jVal mVal sVal uVal,swapped]
    rfl
  have sFit : slot < (t.length+2)^d := live.trans (capacity ▸ count.eval_lt t r)
  have posFit : pos < (t.length+2)^(degree+d) := by
    have h := Query.requestAddress_lt (degree := degree) (request := r) sFit
    rwa [Query.requestAddress,Nat.mod_eq_of_lt room] at h
  obtain ⟨rq,off⟩ := packedSplit_eval degree d t r slot room sFit
  have hit : ordinal < (orderedFactors P m S bound).length :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < innerRecordRadix)).mpr live
  let i : Fin (orderedFactors P m S bound).length := ⟨ordinal,hit⟩
  let factor := Classical.choose (orderedFactor_litOf c J m S τ bound leftArity i)
  let x : P.InnerIdx := ⟨m,S,τ,factor⟩
  have rank := Classical.choose_spec (orderedFactor_litOf c J m S τ bound leftArity i)
  have iFit : i.val < (t.length+2)^stride := i.isLt.trans
    (rightFactorOrdinal_lt degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room
      arity jVal mVal sVal)
  have jPos : component.1.pair.eval t pos = J.val := by
    change pair.eval t (request.eval t pos) = _
    rw [rq,jVal]
  have mPos : component.1.monomial.eval t pos = m.val.val := by
    change mono.eval t (request.eval t pos) = _
    rw [rq,mVal]
  have sPos : component.1.outerSubset.eval t pos = subsetName S := by
    change subset.eval t (request.eval t pos) = _
    rw [rq,sVal]
  have swapPos : component.1.swap.eval t pos = τ.val.val := by
    change (swapFirstQuery (shiftOuterModulus degree bound pair mono) (maskCardQuery bound subset) outer).eval t
      (request.eval t pos) = _
    rw [rq,(shiftSwapQueries_eval degree bound pair mono subset outer c name cuts hd hro J m S u
      t r raw room arity jVal mVal sVal uVal).1,swapped]
    rfl
  let index := Query.arithAt .div offset (smallQuery innerRecordRadix)
  have indexEq : index.eval t pos = ordinal := by
    change offset.eval t pos / (smallQuery innerRecordRadix).eval t pos = _
    rw [off,smallQuery_eval]
  have factorPos : component.1.factor.eval t pos =
      factorName (fun a : ActiveY c J => name a.val.val) (P.litOf x) := by
    change (rightFactorRead degree bound stride pair mono subset).eval t ((packAddress stride request index).eval t pos) = _
    rw [packAddress_eval,rq,indexEq]
    have value := rightFactorRead_eval degree bound stride pair mono subset c name inj cuts table hd hro
      J m S t r i raw room iFit arity jVal mVal sVal
    dsimp only at value
    exact value.trans (congrArg (factorName (fun a : ActiveY c J => name a.val.val)) rank.symm)
  have modulusPos : component.1.modulus.eval t pos = 2^(P.tOf x+2) :=
    innerModulusQuery_eval _ _ _ _ _ factorPos
  let localQ := Query.arithAt .mod offset (smallQuery innerRecordRadix)
  have localEq : localQ.eval t pos = localIdx := by
    change offset.eval t pos % (smallQuery innerRecordRadix).eval t pos = _
    rw [off,smallQuery_eval]
  have innerPos : component.1.innerSubset.eval t pos = localIdx/(16*7) := by
    change localQ.eval t pos / (smallQuery (16*7)).eval t pos = _
    rw [localEq,smallQuery_eval]
  have endpointPos : component.1.endpoint.eval t pos = 2*(localIdx/7%16) := by
    change (smallQuery 2).eval t pos * ((localQ.eval t pos/(smallQuery 7).eval t pos) % (smallQuery 16).eval t pos) = _
    rw [localEq,smallQuery_eval,smallQuery_eval,smallQuery_eval]
  have armPos : component.2.eval t pos = localIdx%7 := by
    change localQ.eval t pos % (smallQuery 7).eval t pos = _
    rw [localEq,smallQuery_eval]
  change (padInnerQuery (innerRecordQuery z bound (degree+d) component.1 component.2)).Matches
    t pos (factorSymbolicName (fun a : c.Register => name a.val)) _
  apply padInnerQuery_matches
  rw [innerShiftCandidate,dite_eq_left hit]
  exact innerRecordQuery_matches z bound (degree+d) c name inj cuts table hd hro J x component.1 component.2
    t pos (localIdx/(16*7)) (localIdx/7%16) (localIdx%7) raw posFit leftArity
    jPos mPos sPos swapPos factorPos innerPos modulusPos endpointPos armPos

theorem innerShiftBankSerializer_output (z : Bool) (degree bound : ℕ) (pair mono subset outer : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (uVal : outer.eval t r = u.val) :
    let names := factorSymbolicName (fun a : c.Register => name a.val)
    let rows := match swapAt (pairData c J) m S u with
      | none => []
      | some τ => (List.range ((orderedFactors (pairData c J) m S bound).length*innerRecordRadix)).filterMap
          (innerShiftCandidate z c J m S τ bound leftArity)
    indexedOutput degree (innerShiftBankSerializer z degree bound pair mono subset outer) t r =
      Input.ofList (putBank (rows.map (List.map names))) := by
  have size := innerShiftCount_eval degree bound pair mono subset outer c name inj cuts table hd hro J m S
    u t r raw room arity jVal mVal sVal uVal
  unfold innerShiftBankSerializer
  cases swapped : swapAt (pairData c J) m S u with
  | none =>
    rw [swapped] at size
    exact indexedCandidateBank_output _ _ _ _ _ 0 room (fun _ => none) _ size (fun _ h => (Nat.not_lt_zero _ h).elim)
  | some τ =>
    rw [swapped] at size
    exact indexedCandidateBank_output _ _ _ _ _ _ room (innerShiftCandidate z c J m S τ bound leftArity) _ size
      (fun slot live => innerShiftSlot_matches z degree bound pair mono subset outer c name inj cuts table hd hro J m S
        u τ t r slot raw room arity leftArity jVal mVal sVal uVal swapped live)

end DepthReduction.Uniform.TerminalMergeSchedule
