module

public import DepthReduction.Uniform.TerminalMergeSecondSwitchSource

/-! # Inner candidate coordinates and guards for the κ₂ shift stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalSeedSerialize
  TerminalMergeRecords

private theorem chooseTerm_matches {α : Type} (q : Query) (a b : BoundedTermQuery 3)
    (enabled : Bool) (t : Input) (i : ℕ) (name : α → ℕ) (row : Option (List α))
    (flag : q.eval t i = enabled.toNat)
    (matchesField : (if enabled then a else b).Matches t i name row) :
    (⟨chooseQuery q a.arity b.arity, fun p => chooseQuery q (a.literal p) (b.literal p)⟩ :
      BoundedTermQuery 3).Matches t i name row := by
  have bitBound : q.eval t i ≤ 1 := flag ▸ Bool.toNat_le _
  cases enabled <;> cases row <;>
    simp_all only [BoundedTermQuery.Matches,chooseQuery_eval _ _ _ _ _ bitBound,
      Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, Nat.zero_ne_one,ite_true,ite_false,true_and]
  all_goals exact matchesField.2.2.2

/-- Seven arms per inner mask and even endpoint: base, three B partners,
then three ABA partners. Illegal literal positions and cancelled pairs
are filtered before their term can be written. -/
def innerRecordRadix : ℕ := 32*16*7

def innerArmSlot (arm : Query) : Query :=
  .arithAt .mod (.arithAt .sub arm (smallQuery 1)) (smallQuery 3)

def innerSwitchEnabled (f : InnerBaseFields) (slot : Query) : Query :=
  andQuery (lessQuery slot (factorArityQuery f.factor))
    (andQuery (maskBitQuery 5 f.innerSubset (.arithAt .add slot (smallQuery 2)))
      (switchActiveQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint))

def innerCoordinateEnabled (z : Bool) (f : InnerBaseFields) : Query :=
  andQuery (andQuery (lessQuery (smallQuery 0) f.innerSubset) (lessQuery f.innerSubset f.modulus))
    (andQuery (lessQuery f.endpoint f.modulus) (maskBitQuery 5 f.innerSubset (smallQuery (if z then 1 else 0))))

def chooseRectangleTerm (test : Query) (a b : BoundedTermQuery 3) : BoundedTermQuery 3 :=
  ⟨chooseQuery test a.arity b.arity,fun p => chooseQuery test (a.literal p) (b.literal p)⟩

def innerRecordQuery (z : Bool) (bound degree : ℕ) (f : InnerBaseFields) (arm : Query) : BoundedTermQuery 3 :=
  let slot := innerArmSlot arm
  let switched := chooseRectangleTerm (lessQuery arm (smallQuery 4))
    (innerSwitchRead false bound degree f slot) (innerSwitchRead true bound degree f slot)
  (chooseRectangleTerm (eqQuery arm (smallQuery 0)) (innerBaseRead f)
    (switched.guard (innerSwitchEnabled f slot))).guard (innerCoordinateEnabled z f)

noncomputable def innerSwitchOption (conjugated : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (slot : ℕ) : Option (List (Sym c)) :=
  if h : slot < (pairData c J).tOf x then
    if (⟨slot,h⟩ : Fin ((pairData c J).tOf x)).succ.succ ∈ S.val ∧ ((pairData c J).catIn x S).B u ≠
      (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u then
      some (innerSwitchReadTerm conjugated c J x S ⟨slot,h⟩ u)
    else none
  else none

noncomputable def innerRecordOption (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (subset half arm : ℕ) : Option (List (Sym c)) :=
  let k := (pairData c J).tOf x+2
  if positive : 0 < subset then
    if fit : subset < 2^k then
      if 2*half < 2^k then
        let S := subsetFromName k subset positive fit
        let u : ZMod (2^k) := (2*half : ℕ)
        if (if z then 1 else 0) ∈ S.val then
          if arm = 0 then some (innerBaseReadTerm c J x S u)
          else innerSwitchOption (decide (4 ≤ arm)) c J x S u ((arm-1)%3)
        else none
      else none
    else none
  else none

private theorem guardOff {α : Type} (q : BoundedTermQuery 3) (enable : Query)
    (t : Input) (i : ℕ) (name : α → ℕ) (h : enable.eval t i = 0) :
    (q.guard enable).Matches t i name none := by
  simp only [BoundedTermQuery.guard,BoundedTermQuery.Matches,Query.eval,Arith.eval,h,Nat.zero_mul]

theorem innerRecordQuery_matches (z : Bool) (bound degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (f : InnerBaseFields) (arm : Query)
    (t : Input) (i subset half a : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ w : (pairData c J).T1, (pairData c J).k1 w ≤ bound)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1) (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun w : ActiveY c J => name w.val.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t i = subset) (nVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2))
    (uVal : f.endpoint.eval t i = 2*half) (aVal : arm.eval t i = a) :
    (innerRecordQuery z bound degree f arm).Matches t i (factorSymbolicName (fun w : c.Register => name w.val))
      (innerRecordOption z c J x subset half a) := by
  let P := pairData c J
  let old : c.Register → ℕ := fun w => name w.val
  let k := P.tOf x+2
  let slot := innerArmSlot arm
  let sw := chooseRectangleTerm (lessQuery arm (smallQuery 4))
    (innerSwitchRead false bound degree f slot) (innerSwitchRead true bound degree f slot)
  let main := chooseRectangleTerm (eqQuery arm (smallQuery 0)) (innerBaseRead f)
    (sw.guard (innerSwitchEnabled f slot))
  have low : (lessQuery (smallQuery 0) f.innerSubset).eval t i = (decide (0 < subset)).toNat := by
    rw [lessQuery_eval,smallQuery_eval,iVal]
  have high : (lessQuery f.innerSubset f.modulus).eval t i = (decide (subset < 2^k)).toNat := by
    rw [lessQuery_eval,iVal,nVal]
  have endpointFit : (lessQuery f.endpoint f.modulus).eval t i = (decide (2*half < 2^k)).toNat := by
    rw [lessQuery_eval,uVal,nVal]
  have enabled : (innerCoordinateEnabled z f).eval t i =
      (decide (0 < subset ∧ subset < 2^k ∧ 2*half < 2^k)).toNat *
        (maskBitQuery 5 f.innerSubset (smallQuery (if z then 1 else 0))).eval t i := by
    change ((andQuery (lessQuery (smallQuery 0) f.innerSubset) (lessQuery f.innerSubset f.modulus)).eval t i) *
      ((lessQuery f.endpoint f.modulus).eval t i *
      (maskBitQuery 5 f.innerSubset (smallQuery (if z then 1 else 0))).eval t i) = _
    rw [andQuery_eval low high,endpointFit]
    by_cases l : 0 < subset <;> by_cases h : subset < 2^k <;> by_cases e : 2*half < 2^k <;> simp [l,h,e]
  change (main.guard (innerCoordinateEnabled z f)).Matches t i (factorSymbolicName old) _
  by_cases lo : 0 < subset
  · by_cases hi : subset < 2^k
    · by_cases eh : 2*half < 2^k
      · let S := subsetFromName k subset lo hi
        let u : ZMod (2^k) := (2*half : ℕ)
        have sCode : f.innerSubset.eval t i = subsetName S := iVal.trans (subsetFromName_spec _ _ _ _).symm
        have uCode : f.endpoint.eval t i = u.val := uVal.trans
          ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt eh)).symm
        let pos : Fin k := if z then 1 else 0
        have posCode : (smallQuery (if z then 1 else 0)).eval t i = pos.val := by
          have large : 1 < k := by dsimp [k]; omega
          cases z <;> simp [pos,Nat.mod_eq_of_lt large]
        have includesBit := maskBitQuery_subset_eval 5 f.innerSubset (smallQuery (if z then 1 else 0)) t i
          S pos sCode posCode (pos.isLt.trans_le (innerArity_le_five x)).le
        rw [includesBit] at enabled
        have clean : (innerCoordinateEnabled z f).eval t i = (decide (pos ∈ S.val)).toNat := by
          simpa only [lo,hi,eh,and_self,decide_true,Bool.toNat_true,Nat.one_mul] using enabled
        unfold innerRecordOption
        rw [dite_eq_left lo,dite_eq_left hi,ite_eq_left eh]
        change (main.guard (innerCoordinateEnabled z f)).Matches t i (factorSymbolicName old)
          (if pos ∈ S.val then (if a = 0 then some (innerBaseReadTerm c J x S u)
             else innerSwitchOption (decide (4 ≤ a)) c J x S u ((a-1)%3)) else none)
        by_cases selected : pos ∈ S.val
        · rw [ite_eq_left selected]
          have on : (innerCoordinateEnabled z f).eval t i = true.toNat := clean.trans (congrArg Bool.toNat (decide_eq_true selected))
          have values : main.Matches t i (factorSymbolicName old)
              (if a = 0 then some (innerBaseReadTerm c J x S u)
                else innerSwitchOption (decide (4 ≤ a)) c J x S u ((a-1)%3)) := by
            have base : (eqQuery arm (smallQuery 0)).eval t i = (decide (a = 0)).toNat := by
              rw [eqQuery_eval,aVal,smallQuery_eval]
            by_cases zero : a = 0
            · rw [ite_eq_left zero]
              apply chooseTerm_matches _ _ _ true _ _ _ _ (base.trans (congrArg Bool.toNat (decide_eq_true zero)))
              exact innerBaseRead_matches c old J x S u f t i jVal mVal sVal tVal rVal sCode nVal uCode
            · rw [ite_eq_right zero]
              apply chooseTerm_matches _ _ _ false _ _ _ _ (base.trans (congrArg Bool.toNat (decide_eq_false zero)))
              let p := (a-1)%3
              have pCode : slot.eval t i = p := by
                change (arm.eval t i-(smallQuery 1).eval t i)%(smallQuery 3).eval t i = _
                rw [aVal,smallQuery_eval,smallQuery_eval]
              have width : (lessQuery slot (factorArityQuery f.factor)).eval t i =
                  (decide (p < P.tOf x)).toNat := by
                rw [lessQuery_eval,pCode,factorArityQuery_eval _ _ _ _ _ rVal]
                rfl
              unfold innerSwitchOption
              by_cases pFit : p < P.tOf x
              · rw [dite_eq_left pFit]
                let qp : Fin (P.tOf x) := ⟨p,pFit⟩
                let trig : Fin k := qp.succ.succ
                have trigCode : (Query.arithAt .add slot (smallQuery 2)).eval t i = trig.val := by
                  change slot.eval t i+(smallQuery 2).eval t i = _
                  rw [pCode,smallQuery_eval]
                  rfl
                have takeBit := maskBitQuery_subset_eval 5 f.innerSubset (.arithAt .add slot (smallQuery 2))
                  t i S trig sCode trigCode (trig.isLt.trans_le (innerArity_le_five x)).le
                have card := maskCardQuery_subset_eval 5 f.innerSubset t i S (innerArity_le_five x) sCode
                let K := P.catIn x S
                have active : (switchActiveQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint).eval t i =
                    (decide (K.B u ≠ (K.A*K.B*K.A) u)).toNat :=
                  switchActiveQuery_eval (Kernels.inner_hk _) S u f.modulus
                    (maskCardQuery 5 f.innerSubset) f.endpoint t i nVal card uCode
                let on := trig ∈ S.val ∧ K.B u ≠ (K.A*K.B*K.A) u
                have activeGuard : (innerSwitchEnabled f slot).eval t i = (decide on).toNat := by
                  unfold innerSwitchEnabled
                  rw [andQuery_eval width (andQuery_eval takeBit active)]
                  rw [decide_eq_true pFit,Bool.true_and]
                  change (_ && _).toNat = (decide (trig ∈ S.val ∧ K.B u ≠ (K.A*K.B*K.A) u)).toNat
                  rw [Bool.decide_and]
                have res := BoundedTermQuery.guard_matches t i (factorSymbolicName old) (innerSwitchEnabled f slot)
                  sw (decide on) (some (innerSwitchReadTerm (decide (4 ≤ a)) c J x S qp u)) activeGuard
                have armTag : (lessQuery arm (smallQuery 4)).eval t i = (decide (a < 4)).toNat := by
                  rw [lessQuery_eval,aVal,smallQuery_eval]
                have live : sw.Matches t i (factorSymbolicName old)
                    (some (innerSwitchReadTerm (decide (4 ≤ a)) c J x S qp u)) := by
                  apply chooseTerm_matches _ _ _ (decide (a < 4)) _ _ _ _ armTag
                  by_cases lt : a < 4
                  · have nle : ¬ 4 ≤ a := Nat.not_le_of_gt lt
                    simp only [lt,nle,decide_true,decide_false,ite_true]
                    exact innerSwitchRead_matches false bound degree c name inj cuts table hd hro J x S qp u f slot
                      t i raw room leftArity jVal mVal sVal tVal rVal sCode nVal uCode pCode
                  · have le : 4 ≤ a := Nat.le_of_not_gt lt
                    simp only [lt,le,decide_true,decide_false,Bool.false_eq_true,ite_false]
                    exact innerSwitchRead_matches true bound degree c name inj cuts table hd hro J x S qp u f slot
                      t i raw room leftArity jVal mVal sVal tVal rVal sCode nVal uCode pCode
                have applied := res live
                change (sw.guard (innerSwitchEnabled f slot)).Matches t i (factorSymbolicName old)
                  (if on then some (innerSwitchReadTerm (decide (4 ≤ a)) c J x S qp u) else none)
                by_cases ok : on <;> simpa [ok] using applied
              · rw [dite_eq_right pFit]
                apply guardOff
                change (lessQuery slot (factorArityQuery f.factor)).eval t i * _ = _
                rw [width,decide_eq_false pFit]
                simp
          exact BoundedTermQuery.guard_matches t i (factorSymbolicName old) (innerCoordinateEnabled z f) main
            true _ on values
        · rw [ite_eq_right selected]
          exact guardOff main _ _ _ _ (clean.trans (congrArg Bool.toNat (decide_eq_false selected)))
      · rw [innerRecordOption,dite_eq_left lo,dite_eq_left hi,ite_eq_right eh]
        exact guardOff main _ _ _ _ (by rw [enabled]; simp [eh])
    · rw [innerRecordOption,dite_eq_left lo,dite_eq_right hi]
      exact guardOff main _ _ _ _ (by rw [enabled]; simp [hi])
  · rw [innerRecordOption,dite_eq_right lo]
    exact guardOff main _ _ _ _ (by rw [enabled]; simp [lo])

end DepthReduction.Uniform.TerminalMergeSchedule
