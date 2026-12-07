module

public import DepthReduction.Uniform.TerminalMergeCombinedNativeScan
public import DepthReduction.Uniform.TerminalMergeSecondSwap

/-! # Read the outer monomial, subset and swap domain from the source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize TerminalSerializedChain SerializedScan TerminalNamedCut
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

def nativeRightBankSize (degree : ℕ) (pair : Query) : Query :=
  let b := secondMergeBankTape degree pair
  .pullbackAt degree logicalWidthQuery b.lengthQuery b.bitQuery

theorem nativeRightBankSize_eval (degree : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : i < (t.length+2)^degree) (jVal : pair.eval t i = J.val) :
    (nativeRightBankSize degree pair).eval t i = (pairData c J).D2.length := by
  let banks := encodedBanks c name
  let P := pairData c J
  have shape := secondSourceBank_eq c hd hro name J.val
  change logicalWidthQuery.eval (indexedOutput degree (secondMergeBankTape degree pair) t i) 0 = _
  rw [secondMergeBankTape_output degree pair cuts banks i J.val t raw fits jVal]
  have result : logicalWidthQuery.eval (Input.ofList (((banks[2*J.val+1]?).map putBank).getD [])) 0 =
      ((banks[2*J.val+1]?).getD []).length := by
    cases banks[2*J.val+1]? with
    | none => rfl
    | some bank =>
      simp only [Option.map_some,Option.getD_some,putBank,putList]
      exact readFirstUnary bank.length (bank.flatMap putTerm)
  rw [result]
  change ((encodedBanks c name)[2*J.val+1]?.getD []).length = _
  rw [shape,List.length_map]

theorem nativeRightArity_eval (degree : ℕ) (pair mono : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (m : Fin (pairData c J).D2.length) (t : Input) (i : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : i < (t.length+2)^degree)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val) :
    (secondArityQuery degree pair mono).eval t i = ((pairData c J).D2.get m).length := by
  let banks := encodedBanks c name
  let P := pairData c J
  have shape := secondSourceBank_eq c hd hro name J.val
  have b : 2*J.val+1 < banks.length := by
    by_contra lacks
    have missed := List.getElem?_eq_none (l := banks) (Nat.le_of_not_gt lacks)
    change (encodedBanks c name)[2*J.val+1]? = none at missed
    rw [missed,Option.getD_none] at shape
    have size := congrArg List.length shape
    simp only [List.length_nil,List.length_map] at size
    exact Nat.not_lt_zero m.val (size.symm ▸ m.isLt)
  have sourceShape : banks[2*J.val+1] = P.D2.map (List.map fun a => name a.val.val) := by
    simpa only [banks,List.getElem?_eq_getElem b,Option.getD_some] using shape
  have h : m.val < banks[2*J.val+1].length := by rw [sourceShape,List.length_map]; exact m.isLt
  have get : banks[2*J.val+1][m.val] = ((P.D2.get m).map fun a => name a.val.val) := by
    have zipped := congrArg (fun bank : List (List ℕ) => bank[m.val]?) sourceShape
    rw [List.getElem?_eq_getElem h,List.getElem?_map,List.getElem?_eq_getElem m.isLt,Option.map_some,
      Option.some.injEq] at zipped
    exact zipped
  change logicalWidthQuery.eval (indexedOutput degree (secondMergeTermTape degree pair mono) t i) 0 = _
  rw [secondMergeTermTape_output _ _ _ _ _ _ _ _ _ raw fits jVal mVal b h,get]
  unfold putTerm putList
  rw [readFirstUnary,List.length_map]

/-- Decode the packed address of one genuine outer swap. The three
digits are the source's monomial index, subset name and first endpoint. -/
def nativeOuterAddress (P : PairData) (m mask endpoint : ℕ) : Option P.TauIdx :=
  if im : m < P.D2.length then
    if live : P.D2.get ⟨m,im⟩ ≠ [] then
      let i : P.T2 := ⟨⟨m,im⟩,live⟩
      if hm : 0 < mask then
        if hs : mask < 2^P.k2 i then
          let S := subsetFromName (P.k2 i) mask hm hs
          let u : ZMod (2^P.k2 i) := endpoint
          if endpoint < 2^P.k2 i then
            if he : u.val < (CatalystSplitting.A_S S.val u).val then
              some ⟨i,S,u,he⟩
            else none
          else none
        else none
      else none
    else none
  else none

theorem nativeOuterAddress_encode (P : PairData) (w : P.TauIdx) :
    nativeOuterAddress P w.1.val.val (subsetName w.2.1) w.2.2.val.val = some w := by
  rcases w with ⟨m,S,u⟩
  let mask := subsetName S
  let e := u.val.val
  unfold nativeOuterAddress
  rw [dite_eq_left m.val.isLt,dite_eq_left m.property]
  rw [dite_eq_left (subsetName_positive S),dite_eq_left (subsetName_lt S)]
  let recovered := subsetFromName (P.k2 m) mask (subsetName_positive S) (subsetName_lt S)
  have shape : recovered = S :=
    subsetName_injective (subsetFromName_spec _ mask _ _)
  have cast : (e : ZMod (2^P.k2 m)) = u.val := ZMod.natCast_zmod_val u.val
  change (if e < 2^P.k2 m then
      if h : (e : ZMod (2^P.k2 m)).val < (CatalystSplitting.A_S recovered.val (e : ZMod (2^P.k2 m))).val then
        some (⟨m,recovered,⟨(e : ZMod (2^P.k2 m)),h⟩⟩ : P.TauIdx)
      else none else none) = some ⟨m,S,u⟩
  rw [ite_eq_left u.val.val_lt,shape,cast,dite_eq_left u.property]

theorem nativeOuterAddress_decode (P : PairData) (m mask endpoint : ℕ) (w : P.TauIdx)
    (h : nativeOuterAddress P m mask endpoint = some w) :
    w.1.val.val = m ∧ subsetName w.2.1 = mask ∧ w.2.2.val.val = endpoint := by
  unfold nativeOuterAddress at h
  split at h
  · split at h
    · split at h
      · dsimp only at h
        split at h
        · split at h
          · rename_i room
            split at h
            · have eq := Option.some.inj h
              subst w
              simp only [subsetFromName_spec,ZMod.val_natCast,Nat.mod_eq_of_lt room,and_self]
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- An outer source address is live only at a genuine subset and the first
endpoint of its swap pair. All reads are total also at invalid addresses. -/
def nativeOuterGuard (degree bound : ℕ) (pair mono mask endpoint : Query) : Query :=
  let arity := secondArityQuery degree pair mono
  let size := nativeRightBankSize degree pair
  let n := modulusQuery bound arity
  andQuery (lessQuery mono size)
    (andQuery (lessQuery (smallQuery 0) arity)
      (andQuery (lessQuery (smallQuery 0) mask)
        (andQuery (lessQuery mask n)
          (andQuery (lessQuery endpoint n)
            (lessQuery endpoint (aEndpointQuery n (maskCardQuery bound mask) endpoint))))))

theorem nativeOuterGuard_eval (degree bound : ℕ) (pair mono mask endpoint : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (arity : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : i < (t.length+2)^degree) (jVal : pair.eval t i = J.val) :
    (nativeOuterGuard degree bound pair mono mask endpoint).eval t i =
      (nativeOuterAddress (pairData c J) (mono.eval t i) (mask.eval t i) (endpoint.eval t i)).isSome.toNat := by
  let P := pairData c J
  let n := modulusQuery bound (secondArityQuery degree pair mono)
  let m := mono.eval t i
  let s := mask.eval t i
  let e := endpoint.eval t i
  have count := nativeRightBankSize_eval degree pair c name cuts hd hro J t i raw fits jVal
  change _ = (nativeOuterAddress P m s e).isSome.toNat
  unfold nativeOuterGuard
  simp only [andQuery,Query.eval,Arith.eval,lessQuery_eval,smallQuery_eval]
  rw [count]
  change ((decide (m < P.D2.length)).toNat * _) = _
  unfold nativeOuterAddress
  split
  · rename_i hm
    have d := nativeRightArity_eval degree pair mono c name cuts hd hro J ⟨m,hm⟩ t i raw fits jVal rfl
    by_cases nonempty : P.D2.get ⟨m,hm⟩ ≠ []
    · let f : P.T2 := ⟨⟨m,hm⟩,nonempty⟩
      have sizeVal : (secondArityQuery degree pair mono).eval t i = P.k2 f := d
      have modVal : n.eval t i = 2^P.k2 f := by
        change (modulusQuery bound (secondArityQuery degree pair mono)).eval t i = _
        rw [modulusQuery_eval _ _ _ _ (sizeVal ▸ arity f),sizeVal]
      have pos := P.k2_pos f
      simp only [hm,sizeVal,show 0 < P.k2 f by omega,decide_true,Bool.toNat_true,
        one_mul,dite_eq_left nonempty]
      change (decide (0 < s)).toNat * ((decide (s < n.eval t i)).toNat *
        ((decide (e < n.eval t i)).toNat *
          (decide (e < (aEndpointQuery n (maskCardQuery bound mask) endpoint).eval t i)).toNat)) = _
      rw [modVal]
      by_cases sh : 0 < s
      · by_cases sFit : s < 2^P.k2 f
        · by_cases eFit : e < 2^P.k2 f
          · let S := subsetFromName (P.k2 f) s sh sFit
            let u : ZMod (2^P.k2 f) := e
            have uVal : u.val = e := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt eFit]
            have setVal : mask.eval t i = subsetName S := (subsetFromName_spec _ _ _ _).symm
            have cardVal := maskCardQuery_subset_eval bound mask t i S (arity f) setVal
            have partner := aEndpointQuery_eval S.val u n (maskCardQuery bound mask) endpoint t i
              modVal cardVal uVal.symm
            rw [partner]
            simp only [f] at sFit eFit ⊢
            simp only [sh,sFit,eFit,decide_true,Bool.toNat_true,one_mul,dite_true,ite_true]
            split
            · rename_i sw
              change u.val < (CatalystSplitting.A_S S.val u).val at sw
              have yes : e < (CatalystSplitting.A_S S.val u).val := uVal ▸ sw
              rw [decide_eq_true yes]
              rfl
            · rename_i sw
              change ¬ u.val < (CatalystSplitting.A_S S.val u).val at sw
              have no : ¬ e < (CatalystSplitting.A_S S.val u).val := uVal ▸ sw
              rw [decide_eq_false no]
              rfl
          · simp [sh,sFit,eFit,f] at *
        · simp [sh,sFit,f] at *
      · simp [sh]
    · have l : (P.D2.get ⟨m,hm⟩).length = 0 := by
        have h : P.D2.get ⟨m,hm⟩ = [] := by simpa using nonempty
        rw [h]; rfl
      rw [d,l,dite_eq_right nonempty]
      simp
  · rename_i miss
    simp [miss]

end

end DepthReduction.Uniform.TerminalMergeSchedule
