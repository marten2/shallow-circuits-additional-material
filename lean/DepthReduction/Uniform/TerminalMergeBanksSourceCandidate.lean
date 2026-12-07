module

public import DepthReduction.Uniform.TerminalMergeBanksLookup
public import DepthReduction.Uniform.TerminalMergeBanksCandidate

/-! # Connect a retirement candidate to its original sender literal

The source query selects the actual monomial and literal from the old
bank. Equal numeric names are compared with the target only after this
lookup. The catalyst coordinates and subset bits remain request fields.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalNameFlatten ShorProductExtensionPacking CircuitCode

theorem mergeLiteralQuery_firstSource_eval (degree : ℕ) (pair mono literal : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (p : Fin ((pairData c J).k1 m))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (mVal : mono.eval t idx = m.val.val) (pVal : literal.eval t idx = p.val) :
    (mergeLiteralQuery degree pair mono literal).eval t idx = name ((pairData c J).wire1 m p).val.val := by
  let banks := encodedBanks c name
  have term := firstSourceTerm_eq c hd hro name J.val m
  have hi : 2*J.val < banks.length := by
    by_contra h
    have out : banks[2*J.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [banks] at out
    simp [out] at term
  rw [show (encodedBanks c name)[2*J.val]?.getD [] = banks[2*J.val] by
    exact congrArg (·.getD []) (List.getElem?_eq_getElem hi)] at term
  have hm : m.val.val < banks[2*J.val].length := (List.getElem?_eq_some_iff.mp term).1
  rw [List.getElem?_eq_getElem hm,Option.some.injEq] at term
  have hp : p.val < banks[2*J.val][m.val.val].length := by
    rw [term,List.length_map]
    exact p.isLt
  rw [mergeLiteralQuery_eval degree pair mono literal cuts banks idx J.val m.val.val p.val
    t raw fits jVal mVal pVal hi hm hp]
  have result := firstSourceLiteral_eq c hd hro name J.val m p
  rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem?_eq_getElem hm,Option.getD_some,
    List.getElem?_eq_getElem hp,Option.some.injEq] at result
  exact result

/-- The candidate's selected occurrence is now read from the raw tape. -/
def FirstCandidate.readOccurrence (degree : ℕ) (p : Query) (f : FirstCandidate) : FirstCandidate :=
  { f with occurrence := mergeLiteralQuery degree f.pair f.monomial p }

theorem firstSourceBaseSerializer_output (degree : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (p : Fin ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (t : Input) (idx : ℕ) (f : FirstCandidate) (litIdx : Query)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree)
    (pairVal : f.pair.eval t idx = J.val) (targetVal : f.target.eval t idx = name a.val.val)
    (monoVal : f.monomial.eval t idx = m.val.val) (setVal : f.subset.eval t idx = subsetName S)
    (modVal : f.modulus.eval t idx = 2^((pairData c J).k1 m)) (coordVal : f.coord.eval t idx = u.val)
    (memberVal : f.inSubset.eval t idx = (decide (p ∈ S.val)).toNat)
    (literalVal : litIdx.eval t idx = p.val) :
    indexedOutput degree (firstBaseSerializer degree r (f.readOccurrence degree litIdx)) t idx =
      Input.ofList (((firstBaseTerm c J r a m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  apply firstBaseSerializer_output degree c name injective cuts table J r a m S p u t idx
    (f.readOccurrence degree litIdx) raw ?_ fits
  refine ⟨pairVal,targetVal,monoVal,setVal,modVal,coordVal,?_,memberVal⟩
  exact mergeLiteralQuery_firstSource_eval degree _ _ _ c name cuts hd hro J m p t idx raw
    fits pairVal monoVal literalVal

end DepthReduction.Uniform.TerminalMergeBanks
