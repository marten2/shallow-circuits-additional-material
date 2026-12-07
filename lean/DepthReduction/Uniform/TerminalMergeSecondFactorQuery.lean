module

public import DepthReduction.Uniform.TerminalMergeSecondFactorOrder
public import DepthReduction.Uniform.TerminalMergeSecondCross

/-! # Source-driven presence queries for all five inner factor tags -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalSeedSerialize

def oddQuery (q : Query) : Query := .arithAt .mod q (smallQuery 2)

theorem oddQuery_eval (q : Query) (t : Input) (i : ℕ) :
    (oddQuery q).eval t i = (decide (Odd (q.eval t i))).toNat := by
  change q.eval t i % (smallQuery 2).eval t i = _
  rw [smallQuery_eval]
  have h := Nat.mod_lt (q.eval t i) (by decide : 0 < 2)
  have casesBit : q.eval t i % 2 = 0 ∨ q.eval t i % 2 = 1 := by omega
  rcases casesBit with h|h <;> simp [Nat.odd_iff,h]

def betaFactorPresent (bound degree : ℕ) (pair mono subset target : Query) : Query :=
  andQuery (secondSideQuery false pair target)
    (oddQuery (nativeMultiplicityQuery false bound degree pair mono subset target))

def eraseFactorPresent (bound degree : ℕ) (pair mono subset target : Query) : Query :=
  oddQuery (nativeMultiplicityQuery false bound degree pair mono subset target)

def alphaFactorPresent (bound degree : ℕ) (pair mono subset target : Query) : Query :=
  oddQuery (nativeMultiplicityQuery true bound degree pair mono subset target)

private theorem nativeFactorOdd (y2 : Bool) (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val) :
    (oddQuery (nativeMultiplicityQuery y2 bound degree pair mono subset target)).eval t i =
      (decide (Odd (if y2 then (pairData c J).s2 m S a else (pairData c J).s1 m S a))).toNat := by
  rw [oddQuery_eval,nativeMultiplicityQuery_eval y2 bound degree pair mono subset target c name inj
    cuts table hd hro J m S a t i raw room boundArity jVal mVal sVal aVal]

theorem betaFactorPresent_eval (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val) :
    (betaFactorPresent bound degree pair mono subset target).eval t i =
      (decide (Lit.beta1 a ∈ (pairData c J).hPrime m S)).toNat := by
  have side := secondSideQuery_eval false c name cuts table J a pair target i t raw jVal aVal
  have parity := nativeFactorOdd false bound degree pair mono subset target c name inj
    cuts table hd hro J m S a t i raw room boundArity jVal mVal sVal aVal
  rw [betaFactorPresent,andQuery_eval side parity]
  simp only [Bool.false_eq_true,ite_false,beta1_mem_hPrime,Bool.decide_and]

theorem eraseFactorPresent_eval (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : {a : ActiveY c J // (pairData c J).side a = .y1})
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val.val) :
    (eraseFactorPresent bound degree pair mono subset target).eval t i =
      (decide (Lit.erase a ∈ (pairData c J).hPrime m S)).toNat := by
  change (oddQuery (nativeMultiplicityQuery false bound degree pair mono subset target)).eval t i = _
  rw [nativeFactorOdd false bound degree pair mono subset target c name inj cuts table hd hro
    J m S a.val t i raw room boundArity jVal mVal sVal aVal]
  simp only [Bool.false_eq_true,ite_false,erase_mem_hPrime]

theorem alphaFactorPresent_eval (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val) :
    (alphaFactorPresent bound degree pair mono subset target).eval t i =
      (decide (Lit.alpha2 a ∈ (pairData c J).hPrime m S)).toNat := by
  change (oddQuery (nativeMultiplicityQuery true bound degree pair mono subset target)).eval t i = _
  rw [nativeFactorOdd true bound degree pair mono subset target c name inj cuts table hd hro
    J m S a t i raw room boundArity jVal mVal sVal aVal]
  simp only [ite_true,alpha2_mem_hPrime]

private def evenEndpoint (q : Query) : Query := notQuery (oddQuery q)

private theorem evenEndpoint_eval {k : ℕ} (hk : 1 ≤ k) (u : ZMod (2^k))
    (q : Query) (t : Input) (i : ℕ) (value : q.eval t i = u.val) :
    (evenEndpoint q).eval t i = (decide (Popout.oddBit hk u = false)).toNat := by
  have h := oddQuery_eval q t i
  rw [value] at h
  rw [evenEndpoint,notQuery_eval h,oddBit_eq]
  simp only [Nat.odd_iff]
  have bound := Nat.mod_lt u.val (by decide : 0 < 2)
  have alternatives : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
  rcases alternatives with h|h <;> simp [h]

@[no_expose] def pairFactorPresent (bound degree : ℕ) (pair left leftSubset right rightSubset endpoint : Query) : Query :=
  andQuery (oddQuery (crossMultiplicityQuery bound degree pair left leftSubset right rightSubset))
    (evenEndpoint endpoint)

theorem pairFactorPresent_eval (bound degree : ℕ) (pair left leftSubset right rightSubset endpoint : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u : ZMod (2^((pairData c J).k1 a))) (t : Input) (i : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (boundRight : (pairData c J).k2 m ≤ bound) (boundLeft : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (rVal : right.eval t i = m.val.val)
    (sVal : rightSubset.eval t i = subsetName S) (lVal : left.eval t i = a.val.val)
    (tVal : leftSubset.eval t i = subsetName T) (uVal : endpoint.eval t i = u.val) :
    (pairFactorPresent bound degree pair left leftSubset right rightSubset endpoint).eval t i =
      (decide (Lit.pair a T u ∈ (pairData c J).hPrime m S)).toNat := by
  have parity := oddQuery_eval (crossMultiplicityQuery bound degree pair left leftSubset right rightSubset) t i
  rw [crossMultiplicityQuery_eval bound degree pair left leftSubset right rightSubset
    c name inj cuts table hd hro J m S a T t i raw room boundRight boundLeft
    jVal rVal sVal lVal tVal] at parity
  rw [pairFactorPresent,andQuery_eval parity (evenEndpoint_eval ((pairData c J).k1_pos a) u _ _ _ uVal)]
  simp only [pair_mem_hPrime,Bool.decide_and]

def edgeFactorPresent (bound degree : ℕ)
    (pair left leftSubset right rightSubset endpoint partner literal : Query) : Query :=
  let modulus := modulusQuery bound (arityQuery degree pair left)
  let card := maskCardQuery bound leftSubset
  andQuery (pairFactorPresent bound degree pair left leftSubset right rightSubset endpoint)
    (andQuery (switchActiveQuery modulus card endpoint)
      (andQuery (orQuery (eqQuery partner (bEndpointQuery modulus endpoint))
        (eqQuery partner (abaEndpointQuery modulus card endpoint)))
        (maskBitQuery bound leftSubset literal)))

theorem edgeFactorPresent_eval (bound degree : ℕ)
    (pair left leftSubset right rightSubset endpoint partner literal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u v : ZMod (2^((pairData c J).k1 a))) (p : Fin ((pairData c J).k1 a))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree)
    (boundRight : (pairData c J).k2 m ≤ bound) (boundLeft : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (rVal : right.eval t i = m.val.val)
    (sVal : rightSubset.eval t i = subsetName S) (lVal : left.eval t i = a.val.val)
    (tVal : leftSubset.eval t i = subsetName T) (uVal : endpoint.eval t i = u.val)
    (vVal : partner.eval t i = v.val) (pVal : literal.eval t i = p.val) :
    (edgeFactorPresent bound degree pair left leftSubset right rightSubset endpoint partner literal).eval t i =
      (decide (Lit.edge a T u v p ∈ (pairData c J).hPrime m S)).toNat := by
  let P := pairData c J
  let K := P.catK1 a T
  let modulus := modulusQuery bound (arityQuery degree pair left)
  let card := maskCardQuery bound leftSubset
  have parity := pairFactorPresent_eval bound degree pair left leftSubset right rightSubset endpoint
    c name inj cuts table hd hro J m S a T u t i raw room boundRight boundLeft jVal rVal sVal lVal tVal uVal
  have arity := arityQuery_firstSource degree pair left c name cuts hd hro J a t i raw room jVal lVal
  have modVal : modulus.eval t i = 2^P.k1 a := by
    rw [show modulus = modulusQuery bound (arityQuery degree pair left) from rfl,
      modulusQuery_eval _ _ _ _ (arity.symm ▸ boundLeft),arity]
  have cardVal : card.eval t i = T.val.card :=
    maskCardQuery_subset_eval bound leftSubset t i T boundLeft tVal
  have active : (switchActiveQuery modulus card endpoint).eval t i =
      (decide (K.B u ≠ (K.A*K.B*K.A) u)).toNat :=
    switchActiveQuery_eval (P.k1_pos a) T u _ _ _ t i modVal cardVal uVal
  have b : (eqQuery partner (bEndpointQuery modulus endpoint)).eval t i = (decide (v = K.B u)).toNat := by
    rw [eqQuery_eval,vVal,bEndpointQuery_eval,modVal,uVal,← catalystB_val (P.k1_pos a) T u]
    simp only [(ZMod.val_injective (2^P.k1 a)).eq_iff]
    rfl
  have aba : (eqQuery partner (abaEndpointQuery modulus card endpoint)).eval t i =
      (decide (v = (K.A*K.B*K.A) u)).toNat := by
    rw [eqQuery_eval,vVal,abaEndpointQuery_eval,modVal,cardVal,uVal,← catalystABA_val (P.k1_pos a) T u]
    simp only [(ZMod.val_injective (2^P.k1 a)).eq_iff]
    rfl
  have slot := maskBitQuery_subset_eval bound leftSubset literal t i T p tVal pVal
    (p.isLt.le.trans boundLeft)
  rw [edgeFactorPresent,andQuery_eval parity (andQuery_eval active (andQuery_eval (orQuery_eval b aba) slot))]
  simp only [edge_mem_hPrime,pair_mem_hPrime,switchEdges_iff,Bool.decide_and,Bool.decide_or,Bool.and_assoc]
  rfl

end DepthReduction.Uniform.TerminalMergeSchedule
