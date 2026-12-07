module

public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Uniform.TerminalMergeSecondModulus
public import DepthReduction.Uniform.TerminalMergeSecondFactorCount
public import DepthReduction.Uniform.TerminalMergeSecondSwap

/-! # Exact inner catalyst allocation on a selected source piece

Factor rank is read from the complete six-lane descriptor stream.
An additive resource cost can therefore be counted without materializing
either the factor sequence or a table of allocation sizes.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule
  TerminalMergeBanks TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking

set_option maxHeartbeats 300000

/-- Fold the occurrences of the emitted factor bank using their serialized descriptors. -/
@[no_expose] def mappedInnerFactorAllocation (degree bound : ℕ) (pair mono subset : Query)
    (weight : Query → Query) : Query :=
  let count := rightFactorCount degree bound pair mono subset
  let factor := rightFactorRead degree bound count.outputDegree pair mono subset
  indexedAllocationSum degree count (weight factor)

@[no_expose] def innerFactorAllocation (degree bound : ℕ) (pair mono subset : Query)
    (weight : Query → Query) : Query :=
  mappedInnerFactorAllocation degree bound pair mono subset
    (fun factor => weight (.arithAt .add (factorArityQuery factor) (smallQuery 2)))

private theorem list_index_sum {A : Type} (ls : List A) (f : A → ℕ) :
    (∑ i : Fin ls.length, f (ls.get i)) = (ls.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (by rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get])

theorem mappedInnerFactorAllocation_eval (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (left : ∀ i : (pairData c J).T1, (pairData c J).k1 i ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (W : Lit (pairData c J) → ℕ)
    (weightEval : ∀ (f : Lit (pairData c J)) a i,
      a.eval t i = factorName (fun y : ActiveY c J => name y.val.val) f →
        (weight a).eval t i = W f) :
    (mappedInnerFactorAllocation degree bound pair mono subset weight).eval t r =
      ∑ i : Fin ((pairData c J).hPrime m S).length, W (((pairData c J).hPrime m S).get i) := by
  let P := pairData c J
  let count := rightFactorCount degree bound pair mono subset
  let factor := rightFactorRead degree bound count.outputDegree pair mono subset
  let fs := orderedFactors P m S bound
  have countVal : count.eval t r = fs.length :=
    rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro J m S
      t r raw room arity jVal mVal sVal
  change (indexedAllocationSum degree count (weight factor)).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,countVal,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin fs.length, W (fs.get i) := by
      apply Finset.sum_congr rfl
      intro i _
      let a := addressOf t count.outputDegree r i.val
      have fits := i.isLt.trans (countVal ▸ count.eval_lt t r)
      have read := rightFactorRead_eval degree bound count.outputDegree pair mono subset c name inj
        cuts table hd hro J m S t r i raw room fits arity jVal mVal sVal
      exact weightEval (fs.get i) factor a (by simpa only [List.get_eq_getElem] using read)
    _ = _ := by
      change _ = ∑ i : Fin (P.hPrime m S).length, W ((P.hPrime m S).get i)
      rw [list_index_sum fs W,list_index_sum (P.hPrime m S) W]
      exact ((orderedFactors_perm c J m S bound left).map W).sum_eq

theorem innerFactorAllocation_eval (degree bound : ℕ) (pair mono subset : Query) (weight : Query → Query)
    (W : ℕ → ℕ) (weightEval : ∀ a t i, a.eval t i ≤ 5 → (weight a).eval t i = W (a.eval t i))
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m ≤ bound)
    (left : ∀ i : (pairData c J).T1, (pairData c J).k1 i ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S) :
    (innerFactorAllocation degree bound pair mono subset weight).eval t r =
      ∑ i : Fin ((pairData c J).hPrime m S).length, W (((pairData c J).hPrime m S).get i).t.succ.succ := by
  apply mappedInnerFactorAllocation_eval degree bound pair mono subset _ c name inj cuts table hd hro
    J m S t r raw room arity left jVal mVal sVal (fun f => W (f.t+2))
  intro f a i h
  have arityVal : (Query.arithAt .add (factorArityQuery a) (smallQuery 2)).eval t i = f.t+2 := by
    change (factorArityQuery a).eval t i + (smallQuery 2).eval t i = _
    rw [factorArityQuery_eval _ _ _ _ _ h,smallQuery_eval]
  have upper : f.t+2 ≤ 5 := by cases f <;> norm_num [Lit.t]
  rw [weightEval _ _ _ (arityVal ▸ upper),arityVal]

/-- Count each chosen outer swap once using its smaller endpoint. -/
@[no_expose] def selectedSwapCount (degree : ℕ) (modulus maskCard : Query) : Query :=
  let d := modulus.outputDegree
  let idx := packedOffset degree d
  let request := packedRequest degree d
  let n := Query.reindex modulus request
  let card := Query.reindex maskCard request
  indexedAllocationSum degree modulus (lessQuery idx (aEndpointQuery n card idx))

private def zModChart (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv i := Fin.ext ((ZMod.val_natCast n i.val).trans (Nat.mod_eq_of_lt i.isLt))
  right_inv := ZMod.natCast_zmod_val

theorem selectedSwapCount_eval (degree : ℕ) (modulus maskCard : Query) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^degree) (modulusVal : modulus.eval t r = 2^P.k2 m)
    (cardVal : maskCard.eval t r = S.val.card) :
    (selectedSwapCount degree modulus maskCard).eval t r = Fintype.card (P.Tau m S) := by
  let d := modulus.outputDegree
  let N := 2^P.k2 m
  let idx := packedOffset degree d
  let request := packedRequest degree d
  let n := Query.reindex modulus request
  let card := Query.reindex maskCard request
  let field := lessQuery idx (aEndpointQuery n card idx)
  let e := zModChart N
  let live := fun x : ZMod N => x.val < (CatalystSplitting.A_S S.val x).val
  change (indexedAllocationSum degree modulus field).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,modulusVal,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin N, field.eval t (addressOf t d r i.val)) = _
  calc
    _ = ∑ x : ZMod N, if live x then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro i
      let a := addressOf t d r i.val
      have lengthFit : N < (t.length+2)^d := by
        change 2^P.k2 m < (t.length+2)^modulus.outputDegree
        rw [← modulusVal]
        exact modulus.eval_lt t r
      have fit : i.val < (t.length+2)^d := i.isLt.trans lengthFit
      obtain ⟨req,off⟩ := packedSplit_eval degree d t r i.val room fit
      have iVal : idx.eval t a = i.val := off
      have ev : (e i).val = i.val := (ZMod.val_natCast N i.val).trans (Nat.mod_eq_of_lt i.isLt)
      have b : n.eval t a = 2^P.k2 m := by
        change modulus.eval t (request.eval t a) = _
        rw [req,modulusVal]
      have cVal : card.eval t a = S.val.card := by
        change maskCard.eval t (request.eval t a) = _
        rw [req,cardVal]
      have partner := aEndpointQuery_eval S.val (e i) n card idx t a b cVal (off.trans ev.symm)
      change (lessQuery idx (aEndpointQuery n card idx)).eval t a = _
      rw [lessQuery_eval,off,partner,← ev]
      by_cases good : live (e i)
      · simp [live] at good
        simp [live,good]
      · have bad : ¬ (e i).val < (CatalystSplitting.A_S S.val (e i)).val := good
        simp [live,bad]
    _ = _ := by
      symm
      exact (Fintype.card_subtype live).trans (Finset.card_filter live _)

theorem selectedPieceAllocation_eq (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (W : ℕ → ℕ) :
    Fintype.card (P.Tau m S) * (∑ i : Fin (P.hPrime m S).length, W ((P.hPrime m S).get i).t.succ.succ) =
      ∑ x : (Σ _ : P.Tau m S, Fin (P.hPrime m S).length), W (P.tOf ⟨m,S,x⟩+2) := by
  rw [Fintype.sum_sigma]
  simp [PairData.tOf,PairData.litOf,Nat.succ_eq_add_one,Nat.add_assoc,Nat.mul_comm]

end DepthReduction.Uniform.TerminalMergeReceiver
