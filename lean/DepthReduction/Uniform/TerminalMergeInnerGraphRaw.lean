module

public import DepthReduction.Uniform.TerminalMergeInnerGraphTally
public import DepthReduction.Uniform.TerminalMergeCombinedPairPermutation

/-! # Exact raw-input inner graph key counts across all merge pairs -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def innerOuterGraphCount (degree bound : ℕ) (pair target : Query) : Query :=
  let d := (nativeOuterCount degree bound pair).outputDegree
  let q := nativePairFields degree bound pair
  let k := degree+d
  chooseQuery (nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2)
    (innerSwapGraphCountBefore k bound q.1 q.2.1 q.2.2.1 q.2.2.2 (.reindex target (packedRequest degree d)))
    (smallQuery 0)

/-- Skip empty rectangle cells and sum the lower-edge counts for each
valid source swap, with exactly the original occurrence multiplicity. -/
@[no_expose] def innerPairGraphCountBefore (degree bound : ℕ) (pair target : Query) : Query :=
  indexedAllocationSum degree (nativeOuterCount degree bound pair) (innerOuterGraphCount degree bound pair target)

theorem innerPairGraphCountBefore_eval (degree bound : ℕ) (pair target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) :
    (innerPairGraphCountBefore degree bound pair target).eval t r =
      ∑ x : (pairData c J).InnerIdx, innerGraphCountSpec c (fun a : c.Register => name a.val) J x (target.eval t r) := by
  let P := pairData c J
  let old := fun a : c.Register => name a.val
  let count := nativeOuterCount degree bound pair
  let d := count.outputDegree
  let k := degree+d
  let n := P.D2.length*((2^bound)^2)
  let q := nativePairFields degree bound pair
  let req := packedRequest degree d
  let test := nativeOuterGuard k bound q.1 q.2.1 q.2.2.1 q.2.2.2
  let emit := innerOuterGraphCount degree bound pair target
  let score := fun z : P.TauIdx => ∑ i : Fin (P.hPrime z.1 z.2.1).length,
    innerGraphCountSpec c old J ⟨z.1,z.2.1,z.2.2,i⟩ (target.eval t r)
  let sol := fun i => ((outerFromSlot P bound i).map score).getD 0
  have size : count.eval t r = n := by
    change (nativeRightBankSize degree pair).eval t r * (smallQuery ((2^bound)^2)).eval t r = _
    rw [nativeRightBankSize_eval _ _ c name cuts hd hro J t r raw room jVal,smallQuery_eval]
  have selected (i : Fin n) : emit.eval t (addressOf t d r i.val) = sol i.val := by
    let b := addressOf t d r i.val
    have fit : i.val < (t.length+2)^d := i.isLt.trans (size ▸ count.eval_lt t r)
    have idx : b < (t.length+2)^k := by
      simpa only [b,k,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) fit
    obtain ⟨hJ,hm,hS,hτ⟩ := nativePairFields_eval degree bound pair t r i.val room fit
    have jCode : q.1.eval t b = J.val := hJ.trans jVal
    have guard := nativeOuterGuard_eval k bound q.1 q.2.1 q.2.2.1 q.2.2.2
      c name cuts hd hro J right t b raw idx jCode
    have tested : test.eval t b = (outerFromSlot P bound i.val).isSome.toNat := by
      rw [show test.eval t b = _ from guard,hm,hS,hτ]
      rfl
    change (chooseQuery test _ (smallQuery 0)).eval t b = _
    rw [chooseQuery_eval _ _ _ _ _ (by rw [tested]; exact Bool.toNat_le _),tested]
    cases h : outerFromSlot P bound i.val with
    | none => simp [sol,h,smallQuery_eval]
    | some z =>
      simp only [Option.isSome_some,ite_true,sol,h,Option.map_some,Option.getD_some]
      obtain ⟨im,iS,iτ⟩ := nativeOuterAddress_decode P _ _ _ z h
      rw [innerSwapGraphCountBefore_eval k bound q.1 q.2.1 q.2.2.1 q.2.2.2 _ c name inj cuts table hd hro
        J z.1 z.2.1 z.2.2 t b raw idx (right z.1) left jCode (hm.trans im.symm)
        (hS.trans iS.symm) (hτ.trans iτ.symm)]
      have atReq : req.eval t b = r := (packedSplit_eval degree d t r i.val room fit).1
      dsimp only [score,old,Query.eval]
      rw [show (packedRequest degree (nativeOuterCount degree bound pair).outputDegree).eval t b = r from atReq]
      rfl
  change (indexedAllocationSum degree count emit).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl (fun i _ => selected i),Fin.sum_univ_eq_sum_range]
  have values : ((List.range n).map sol).sum = (((List.range n).filterMap (outerFromSlot P bound)).map score).sum := by
    generalize List.range n = xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases h : outerFromSlot P bound a <;> simp [h,sol,ih]
  have rhs : ((Finset.univ : Finset P.TauIdx).toList.map score).sum = ∑ z, score z := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  calc
    (∑ i ∈ Finset.range n, sol i) = ((List.range n).map sol).sum := by
      rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    _ = _ := values
    _ = _ := ((outerSlots_perm P bound right).map score).sum_eq
    _ = _ := rhs
    _ = _ := by
      let E : (Σ z : P.TauIdx, Fin (P.hPrime z.1 z.2.1).length) ≃ P.InnerIdx :=
        { toFun := fun ⟨⟨m,S,w⟩,i⟩ => ⟨m,S,w,i⟩
          invFun := fun ⟨m,S,w,i⟩ => ⟨⟨m,S,w⟩,i⟩
          left_inv := by rintro ⟨⟨m,S,w⟩,i⟩; rfl
          right_inv := by rintro ⟨m,S,w,i⟩; rfl }
      have unpack := E.sum_comp (fun i => innerGraphCountSpec c old J i (target.eval t r))
      rw [Fintype.sum_sigma] at unpack
      exact unpack

@[no_expose] def rawInnerGraphCountBefore (bound : ℕ) (target : Query) : Query :=
  allocationSum mergePairCount (innerPairGraphCountBefore 4 bound positionValue (.reindex target (smallQuery 0)))

theorem rawInnerGraphCountBefore_eval (bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    (rawInnerGraphCountBefore bound target).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ x : (pairData c J).InnerIdx,
        innerGraphCountSpec c (fun a : c.Register => name a.val) J x (target.eval (mergeTape cuts (encodedBanks c name)) 0) := by
  let t := mergeTape cuts (encodedBanks c name)
  rw [rawInnerGraphCountBefore,allocationSum_eval,mergePairCount_eval]
  have n : ((encodedBanks c name).length+1)/2 = nPairs c := by simp [encodedBanks,nPairs]
  rw [n,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro J _
  have below : J.val ≤ t.length := encodedPairIndex_fits c name cuts J
  have poly : t.length+2 ≤ (t.length+2)^4 :=
    by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ 4)
  have room : J.val < (t.length+2)^4 := (show J.val < t.length+2 by omega).trans_le poly
  have pairPos : positionValue.eval t J.val = J.val := Nat.mod_eq_of_lt room
  rw [innerPairGraphCountBefore_eval 4 bound positionValue _ c name inj cuts table hd hro J t J.val rfl room
    (Width.k1_le bounded J.val) (Width.k2_le bounded J.val) pairPos]
  simp only [Query.eval,smallQuery_eval]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
