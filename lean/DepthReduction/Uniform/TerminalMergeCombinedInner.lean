module

public import DepthReduction.Uniform.TerminalMergeCombinedInnerSpec
public import DepthReduction.Uniform.TerminalMergeSecondSwitchTerm

/-! # Native inner-switch terms in the combined bank

For a native beta or alpha factor the literal's symbolic read agrees
with the combined bank's singleton label. The same checked inner
matching coordinates can therefore be used in the combined bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize PairingQueries

noncomputable section

def nativeInnerLabelQuery (factor : Query) : Query :=
  let tag := firstAt factor
  orQuery (eqQuery tag (smallQuery 0)) (eqQuery tag (smallQuery 2))

theorem nativeInnerLabelQuery_eval {P : PairData} (wire : P.Y → ℕ) (f : Lit P)
    (factor : Query) (t : Input) (i : ℕ) (h : factor.eval t i = factorName wire f) :
    (nativeInnerLabelQuery factor).eval t i = (nativeInnerLabel f).toNat := by
  cases f <;>
    simp [nativeInnerLabelQuery,orQuery,eqQuery_eval,firstAt_eval,Query.eval,Arith.eval,
      numeral_eval,factorName,h,nativeInnerLabel]

def nativeInnerRead (conj : Bool) (bound degree : ℕ) (f : InnerBaseFields) (slot : Query) :
    BoundedTermQuery 3 :=
  let enable := andQuery (nativeInnerLabelQuery f.factor)
    (andQuery (maskBitQuery 5 f.innerSubset (.arithAt .add slot (smallQuery 2)))
      (switchActiveQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint))
  (innerSwitchRead conj bound degree f slot).guard enable

def nativeInnerReadSpec (conj : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2))) :
    Option (List (Sym c)) := by
  classical
  exact if nativeInnerSelected c J ⟨x,S,p⟩ ∧
      ((pairData c J).catIn x S).B u ≠
        (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u
    then some (innerSwitchReadTerm conj c J x S p u) else none

theorem nativeInnerRead_matches (conj : Bool) (bound degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2))) (f : InnerBaseFields) (slot : Query)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1) (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t i = subsetName S) (nVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2))
    (uVal : f.endpoint.eval t i = u.val) (pVal : slot.eval t i = p.val) :
    (nativeInnerRead conj bound degree f slot).Matches t i (factorSymbolicName (fun a => name a.val))
      (nativeInnerReadSpec conj c J x S p u) := by
  classical
  let P := pairData c J
  let K := P.catIn x S
  have rawTerm := innerSwitchRead_matches conj bound degree c name inj cuts table hd hro J x S p u f slot
    t i raw room leftArity jVal mVal sVal tVal rVal iVal nVal uVal pVal
  have card := maskCardQuery_subset_eval 5 f.innerSubset t i S (innerArity_le_five x) iVal
  have active := switchActiveQuery_eval (Kernels.inner_hk _) S u f.modulus
    (maskCardQuery 5 f.innerSubset) f.endpoint t i nVal card uVal
  have kind := nativeInnerLabelQuery_eval (fun a : ActiveY c J => name a.val.val) (P.litOf x) f.factor t i rVal
  have index : (Query.arithAt .add slot (smallQuery 2)).eval t i = p.succ.succ.val := by
    change slot.eval t i + (smallQuery 2).eval t i = p.val+1+1
    rw [pVal,smallQuery_eval]
  have fitInner : p.succ.succ.val ≤ 5 := by
    have b := innerArity_le_five x
    exact p.succ.succ.isLt.le.trans b
  have bit := maskBitQuery_subset_eval 5 f.innerSubset (.arithAt .add slot (smallQuery 2)) t i S
    p.succ.succ iVal index fitInner
  unfold nativeInnerRead
  let enable := andQuery (nativeInnerLabelQuery f.factor)
    (andQuery (maskBitQuery 5 f.innerSubset (.arithAt .add slot (smallQuery 2)))
      (switchActiveQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint))
  change (switchActiveQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint).eval t i =
    (decide (K.B u ≠ (K.A*K.B*K.A) u)).toNat at active
  have flag := andQuery_eval kind (andQuery_eval bit active)
  change enable.eval t i = _ at flag
  let good := nativeInnerSelected c J ⟨x,S,p⟩ ∧ K.B u ≠ (K.A*K.B*K.A) u
  have onOff : enable.eval t i = (decide good).toNat := by
    rw [flag]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change nativeInnerLabel (P.litOf x) = true ∧ p.succ.succ ∈ S.val ∧
      K.B u ≠ (K.A*K.B*K.A) u ↔
      (p.succ.succ ∈ S.val ∧ nativeInnerLabel (P.litOf x) = true) ∧ K.B u ≠ (K.A*K.B*K.A) u
    tauto
  change (innerSwitchRead conj bound degree f slot).guard enable |>.Matches t i _ _
  change (innerSwitchRead conj bound degree f slot).guard enable |>.Matches t i _
    (if good then some (innerSwitchReadTerm conj c J x S p u) else none)
  by_cases h : good
  · rw [ite_eq_left h]
    exact BoundedTermQuery.guard_matches _ _ _ _ _ true _ (by simp [onOff,h]) rawTerm
  · rw [ite_eq_right h]
    exact BoundedTermQuery.guard_matches _ _ _ _ _ false _ (by simp [onOff,h]) rawTerm


end

end DepthReduction.Uniform.TerminalMergeSchedule
