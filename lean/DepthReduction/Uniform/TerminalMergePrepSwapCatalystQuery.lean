module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystScan

/-! # Read validity and polarity of a swap from the original merge tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalInput ShorWideStream PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

@[no_expose] def catalystSwapCount (bound : ℕ) : Query :=
  .arithAt .mul (graphKeyLimitQuery bound) (smallQuery ((catalystSwapRadix bound)^2))

theorem catalystSwapCount_eval (bound : ℕ) (t : Input) (i : ℕ) :
    (catalystSwapCount bound).eval t i =
      (graphKeyLimitQuery bound).eval t i * (catalystSwapRadix bound)^2 := by
  simp only [catalystSwapCount,Query.eval,Arith.eval,smallQuery_eval]

def catalystSwapFields (bound k : ℕ) : Query × Query × Query :=
  let n := positionQuery k
  let r := smallQuery (catalystSwapRadix bound)
  (.arithAt .div n (smallQuery ((catalystSwapRadix bound)^2)), .arithAt .mod (.arithAt .div n r) r,
    .arithAt .mod n r)

theorem catalystSwapFields_eval (bound k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    let q := catalystSwapFields bound k
    let r := catalystSwapRadix bound
    q.1.eval t i = i/r^2 ∧ q.2.1.eval t i = i/r%r ∧ q.2.2.eval t i = i%r := by
  simp only [catalystSwapFields,Query.eval,Arith.eval,smallQuery_eval,positionQuery_eval _ _ _ room,and_self]

private def catalystSwapTag (site : Query) : Query := firstAt (secondAt (secondAt (graphControlKey false site)))

private def catalystSwapSideQuery (inner : Bool) (site : Query) : Query :=
  eqQuery (eqQuery (catalystSwapTag site) (smallQuery 7)) (smallQuery inner.toNat)

private theorem catalystSwapSideQuery_eval (inner : Bool) (site : Query) {c : ActiveChain}
    (old : c.Register → ℕ) (a : CatalystSite c) (t : Input) (i : ℕ)
    (key : site.eval t i = catalystSiteKey old a) :
    (catalystSwapSideQuery inner site).eval t i = (decide (catalystSwapInner a = inner)).toNat := by
  have actual := graphControlKey_eval false site t i c old (catalystSiteEdge a) key
  rw [catalystSwapSideQuery,eqQuery_eval,eqQuery_eval,smallQuery_eval,smallQuery_eval,catalystSwapTag,
    firstAt_eval,secondAt_eval,secondAt_eval,actual]
  rcases a with ⟨J,m | m | z⟩ <;> cases inner <;>
    simp [catalystSiteEdge,graphControlHead,PairData.qU,PairData.catRes,PairData.catWire,PairData.kinWire,
      catalystSwapInner,factorPositionCode,factorPairName,factorWireName,pairWireName,catalystName]

@[no_expose] def catalystSwapPartner (k bound : ℕ) (site mask coord : Query) : Query :=
  aEndpointQuery (modulusQuery (max bound 5) (catalystSiteArityQuery k site)) (maskCardQuery (max bound 5) mask) coord

theorem catalystSwapPartner_eval (k bound : ℕ) (site mask coord : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (bounded : DegreeLE c bound)
    (a : CatalystSite c) (S : CatalystSplitting.Subsets (catalystSiteArity a)) (u : ZMod (2^catalystSiteArity a))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^k)
    (siteCode : site.eval t i = catalystSiteKey (fun w : c.Register => name w.val) a)
    (maskCode : mask.eval t i = subsetName S) (coordCode : coord.eval t i = u.val) :
    (catalystSwapPartner k bound site mask coord).eval t i =
      ((Popout.catReg (catalystSiteArity_pos a) S).A u).val := by
  have arity := catalystSiteArityQuery_eval k site c name cuts hd hro (catalystSiteEdge a) t i raw room siteCode
  rw [graphCatalystSite_roundtrip] at arity
  have modVal : (modulusQuery (max bound 5) (catalystSiteArityQuery k site)).eval t i = 2^catalystSiteArity a := by
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ catalystSiteArity_le a bounded),arity]
  exact aEndpointQuery_eval S.val u _ _ _ t i modVal
    (maskCardQuery_subset_eval (max bound 5) mask t i S (catalystSiteArity_le a bounded) maskCode) coordCode

private def catalystSwapSideValid (k bound : ℕ) (site mask coord : Query) : Query :=
  let n := modulusQuery (max bound 5) (catalystSiteArityQuery k site)
  andQuery (lessQuery (smallQuery 0) mask)
    (andQuery (lessQuery mask n) (andQuery (lessQuery coord n)
      (lessQuery coord (catalystSwapPartner k bound site mask coord))))

@[no_expose] def catalystSwapAdmitted (inner : Bool) (k bound : ℕ) (site mask coord : Query) : Query :=
  andQuery (catalystSiteAdmitted k bound site)
    (andQuery (catalystSwapSideQuery inner site) (catalystSwapSideValid k bound site mask coord))

theorem catalystSwapAdmitted_eval (inner : Bool) (k bound : ℕ) (site mask coord : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun w : c.Register => name w.val
    (catalystSwapAdmitted inner k bound site mask coord).eval t i =
      ((catalystSiteAtKey old (site.eval t i)).bind fun a =>
        if catalystSwapInner a = inner then catalystSwapAt a (mask.eval t i) (coord.eval t i) else none).isSome.toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun w : c.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let src := catalystSiteAtKey old (site.eval t i)
  have present : (catalystSiteAdmitted k bound site).eval t i = src.isSome.toNat := by
    rw [catalystSiteAdmitted_eval k bound site c name inj cuts table hd hro bounded i room]
    unfold src catalystSiteAtKey
    cases graphEdgeAtKey old (site.eval t i) with
    | none => rfl
    | some e => cases bit : catalystRepTest e <;> simp [bit]
  change (catalystSwapAdmitted inner k bound site mask coord).eval t i =
    (src.bind fun a => if catalystSwapInner a = inner then catalystSwapAt a (mask.eval t i) (coord.eval t i) else none).isSome.toNat
  cases hit : src with
  | none => simp [catalystSwapAdmitted,andQuery,Query.eval,Arith.eval,present,hit]
  | some a =>
    have key := ((catalystSiteAtKey_eq_some old oldInj (site.eval t i) a).mp hit).symm
    have side := catalystSwapSideQuery_eval inner site old a t i key
    unfold catalystSwapAdmitted
    simp only [andQuery,Query.eval,Arith.eval,present,hit,Option.isSome_some,Bool.toNat_true,
      Nat.one_mul,Option.bind_some,side]
    by_cases mode : catalystSwapInner a = inner
    · simp only [mode,decide_true,Bool.toNat_true,Nat.one_mul,ite_true]
      have arity := catalystSiteArityQuery_eval k site c name cuts hd hro (catalystSiteEdge a) t i rfl room key
      rw [graphCatalystSite_roundtrip] at arity
      have nVal : (modulusQuery (max bound 5) (catalystSiteArityQuery k site)).eval t i = 2^catalystSiteArity a := by
        rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ catalystSiteArity_le a bounded),arity]
      let m := mask.eval t i
      let x := coord.eval t i
      change (catalystSwapSideValid k bound site mask coord).eval t i = (catalystSwapAt a m x).isSome.toNat
      unfold catalystSwapSideValid catalystSwapAt
      simp only [andQuery,Query.eval,Arith.eval,lessQuery_eval,smallQuery_eval,nVal]
      change (decide (0 < m)).toNat * ((decide (m < 2^catalystSiteArity a)).toNat *
        ((decide (x < 2^catalystSiteArity a)).toNat *
          (decide (x < (catalystSwapPartner k bound site mask coord).eval t i)).toNat)) = _
      by_cases pos : 0 < m
      · rw [decide_eq_true pos,dite_eq_left pos]
        by_cases maskFit : m < 2^catalystSiteArity a
        · rw [decide_eq_true maskFit,dite_eq_left maskFit]
          by_cases coordFit : x < 2^catalystSiteArity a
          · rw [decide_eq_true coordFit,ite_eq_left coordFit]
            let S := subsetFromName (catalystSiteArity a) m pos maskFit
            let u : ZMod (2^catalystSiteArity a) := x
            have uVal : u.val = x := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt coordFit]
            have partner := catalystSwapPartner_eval k bound site mask coord c name cuts hd hro bounded a S u t i rfl room key
              (subsetFromName_spec ..).symm uVal.symm
            rw [partner]
            simp only [Bool.toNat_true,Nat.one_mul]
            change (decide (x < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val)).toNat =
              (if sw : u.val < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val
                then some (⟨a,S,⟨u,sw⟩⟩ : CatalystSwapSite c) else none).isSome.toNat
            by_cases allowed : u.val < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val
            · have admitted : x < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val := uVal ▸ allowed
              rw [decide_eq_true admitted,dite_eq_left allowed]
              rfl
            · have denied : ¬ x < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val := uVal ▸ allowed
              rw [decide_eq_false denied,dite_eq_right allowed]
              rfl
          · simp [coordFit]
        · simp [maskFit]
      · simp [pos]
    · simp [mode]

end

end DepthReduction.Uniform.TerminalMergeReceiver
