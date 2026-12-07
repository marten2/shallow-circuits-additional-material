module

public import DepthReduction.Uniform.TerminalMergeCatalystSign
public import DepthReduction.Uniform.TerminalMergeGraphUnusedPosition

/-! # Route a canonical template data wire through the actual catalyst family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def replaceCatalystSuffix : ℕ → Query → Query → Query
  | 0, _, replacement => replacement
  | d+1, current, replacement => pairQuery (firstAt current) (replaceCatalystSuffix d (secondAt current) replacement)

private def replaceCatalystSuffixValue : ℕ → ℕ → ℕ → ℕ
  | 0, _, replacement => replacement
  | d+1, current, replacement => Nat.pair (Nat.unpair current).1
      (replaceCatalystSuffixValue d (Nat.unpair current).2 replacement)

private theorem replaceCatalystSuffix_eval (d : ℕ) (current replacement : Query) (t : Input) (i : ℕ) :
    (replaceCatalystSuffix d current replacement).eval t i =
      replaceCatalystSuffixValue d (current.eval t i) (replacement.eval t i) := by
  induction d generalizing current with
  | zero => rfl
  | succ d ih => rw [replaceCatalystSuffix,pairQuery_eval,firstAt_eval,ih,secondAt_eval,replaceCatalystSuffixValue]

/-- Keep the site's source key and replace only its final mask and
coordinate. This works for outer monomials and inner literal records. -/
private def catalystCoordinateName (site mask coord : Query) : Query :=
  let first := graphControlKey false site
  let tag := firstAt (secondAt (secondAt first))
  let payload := pairQuery mask coord
  chooseQuery (eqQuery tag (smallQuery 7)) (replaceCatalystSuffix 7 first payload)
    (replaceCatalystSuffix 4 first payload)

private theorem catalystCoordinateName_eval (site mask coord : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (a : CatalystSite c) (S : CatalystSplitting.Subsets (catalystSiteArity a))
    (u : ZMod (2^catalystSiteArity a)) (t : Input) (i : ℕ)
    (siteCode : site.eval t i = catalystSiteKey old a) (maskCode : mask.eval t i = subsetName S)
    (coordCode : coord.eval t i = u.val) :
    (catalystCoordinateName site mask coord).eval t i =
      factorPositionCode old (.inr (.inl ⟨a.1,(pairData c a.1).catRes a.2 (S,u)⟩)) := by
  rcases a with ⟨J,ρ⟩
  let a : CatalystSite c := ⟨J,ρ⟩
  let P := pairData c J
  let first := graphControlKey false site
  let tag := firstAt (secondAt (secondAt first))
  let payload := pairQuery mask coord
  have actual : first.eval t i = factorPositionCode old (.inr (.inl ⟨J,P.catRes ρ (catalystSiteSubset a,0)⟩)) :=
    graphControlKey_eval false site t i c old (catalystSiteEdge a) siteCode
  have checked : (eqQuery tag (smallQuery 7)).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
  rw [catalystCoordinateName,chooseQuery_eval _ _ _ _ _ checked,eqQuery_eval,smallQuery_eval]
  change (if (decide (tag.eval t i = 7)).toNat = 1 then (replaceCatalystSuffix 7 first payload).eval t i
      else (replaceCatalystSuffix 4 first payload).eval t i) = _
  simp only [tag,firstAt_eval,secondAt_eval,actual,replaceCatalystSuffix_eval,payload,pairQuery_eval,maskCode,coordCode]
  rcases ρ with _ | _ | _ <;> simp [factorPositionCode,factorPairName,factorWireName,PairData.catRes,
    PairData.catWire,PairData.kinWire,pairWireName,catalystName,replaceCatalystSuffixValue]

private def catalystCoordOdd (u : Query) : Query := .arithAt .mod u (smallQuery 2)

/-- From a local template coordinate, recover the original graph edge
containing that coordinate. The B partner gives its even or odd mate. -/
private def catalystCoordEdge (k bound : ℕ) (site mask u : Query) : Query :=
  let n := modulusQuery (max bound 5) (catalystSiteArityQuery k site)
  let mate := bEndpointQuery n u
  let odd := catalystCoordOdd u
  let left := chooseQuery odd mate u
  let right := chooseQuery odd u mate
  pairQuery (catalystCoordinateName site mask left) (catalystCoordinateName site mask right)

private def catalystGraphEdgeFor {c : ActiveChain} (a : CatalystSite c)
    (S : CatalystSplitting.Subsets (catalystSiteArity a)) (u : ZMod (2^catalystSiteArity a)) : GraphPort c := by
  let K := Popout.catReg (catalystSiteArity_pos a) S
  let v := if K.odd u then K.B u else u
  have good : K.odd v = false := by
    change K.odd (if K.odd u then K.B u else u) = false
    split <;> rename_i bit
    · rw [K.B_odd,bit]; rfl
    · exact Bool.eq_false_iff.mpr bit
  exact ⟨a.1,⟨a.2,S,⟨(v,K.B v),Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩,rfl⟩⟩⟩⟩

private theorem catalystGraphEdgeFor_head {c : ActiveChain} (a : CatalystSite c)
    (S : CatalystSplitting.Subsets (catalystSiteArity a)) (u : ZMod (2^catalystSiteArity a)) :
    graphControlHead (Popout.oddBit (catalystSiteArity_pos a) u) (catalystGraphEdgeFor a S u) =
      ⟨a.1,(pairData c a.1).catRes a.2 (S,u)⟩ := by
  let K := Popout.catReg (catalystSiteArity_pos a) S
  by_cases bit : K.odd u = true
  · change graphControlHead (K.odd u) (catalystGraphEdgeFor a S u) = _
    rw [bit]
    change (⟨a.1,(pairData c a.1).catRes a.2 (S,K.B (if K.odd u then K.B u else u))⟩ : PairRes c) = _
    have pos : K.B (if K.odd u then K.B u else u) = u := by simp [bit,K.B_invol]
    exact congrArg (fun q : ZMod (2^catalystSiteArity a) =>
      (⟨a.1,(pairData c a.1).catRes a.2 (S,q)⟩ : PairRes c)) pos
  · change graphControlHead (K.odd u) (catalystGraphEdgeFor a S u) = _
    rw [Bool.eq_false_iff.mpr bit]
    change (⟨a.1,(pairData c a.1).catRes a.2 (S,(if K.odd u then K.B u else u))⟩ : PairRes c) = _
    rw [if_neg bit]

private theorem catalystCoordOdd_eval {c : ActiveChain} (a : CatalystSite c)
    (u : ZMod (2^catalystSiteArity a)) (coord : Query) (t : Input) (i : ℕ) (code : coord.eval t i = u.val) :
    (catalystCoordOdd coord).eval t i = (Popout.oddBit (catalystSiteArity_pos a) u).toNat := by
  change coord.eval t i % (smallQuery 2).eval t i = _
  rw [code,smallQuery_eval,oddBit_eq]
  have cap := Nat.mod_lt u.val (by decide : 0 < 2)
  rcases (show u.val % 2 = 0 ∨ u.val % 2 = 1 by omega) with z | o
  · simp [z]
  · simp [o]

private theorem catalystCoordEdge_eval (k bound : ℕ) (site mask coord : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (a : CatalystSite c) (S : CatalystSplitting.Subsets (catalystSiteArity a))
    (u : ZMod (2^catalystSiteArity a)) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^k) (siteCode : site.eval t i = catalystSiteKey (fun w : c.Register => name w.val) a)
    (maskCode : mask.eval t i = subsetName S) (coordCode : coord.eval t i = u.val) :
    (catalystCoordEdge k bound site mask coord).eval t i = graphPortKey (fun w : c.Register => name w.val) (catalystGraphEdgeFor a S u) := by
  let old := fun w : c.Register => name w.val
  let K := Popout.catReg (catalystSiteArity_pos a) S
  let P := pairData c a.1
  let n := modulusQuery (max bound 5) (catalystSiteArityQuery k site)
  let mate := bEndpointQuery n coord
  let odd := catalystCoordOdd coord
  let left := chooseQuery odd mate coord
  let right := chooseQuery odd coord mate
  have arity : (catalystSiteArityQuery k site).eval t i = catalystSiteArity a := by
    rw [catalystSiteArityQuery_eval k site c name cuts hd hro (catalystSiteEdge a) t i raw room siteCode,
      graphCatalystSite_roundtrip]
  have nVal : n.eval t i = 2^catalystSiteArity a := by
    change (modulusQuery _ _).eval t i = _
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ catalystSiteArity_le a bounded),arity]
  have mateVal : mate.eval t i = (K.B u).val := by
    change (bEndpointQuery n coord).eval t i = _
    rw [bEndpointQuery_eval,nVal,coordCode,catalystB_val]
  have bit : odd.eval t i = (K.odd u).toNat := catalystCoordOdd_eval a u coord t i coordCode
  let v := if K.odd u then K.B u else u
  have leftVal : left.eval t i = v.val := by
    change (chooseQuery odd mate coord).eval t i = _
    rw [chooseQuery_eval _ _ _ _ _ (bit ▸ Bool.toNat_le _),bit,mateVal,coordCode]
    unfold v
    cases K.odd u <;> rfl
  have rightVal : right.eval t i = (K.B v).val := by
    change (chooseQuery odd coord mate).eval t i = _
    rw [chooseQuery_eval _ _ _ _ _ (bit ▸ Bool.toNat_le _),bit,mateVal,coordCode]
    unfold v
    cases hv : K.odd u
    · rfl
    · simp [K.B_invol]
  change (pairQuery (catalystCoordinateName site mask left) (catalystCoordinateName site mask right)).eval t i = _
  rw [pairQuery_eval,catalystCoordinateName_eval site mask left old a S v t i siteCode maskCode leftVal,
    catalystCoordinateName_eval site mask right old a S (K.B v) t i siteCode maskCode rightVal]
  rfl

/-- Exact address of a register wire of the canonical template. The same
physical chart and the same live/inactive split as GraphPhase are used. -/
@[no_expose] def rawCanonicalDataAddress (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site mask coord : Query) : Query :=
  let edge := catalystCoordEdge k bound site mask coord
  chooseQuery (catalystCoordOdd coord) (rawGraphControlPositionQuery true k bound banks oldWidth retiredWidth edge)
    (rawGraphControlPositionQuery false k bound banks oldWidth retiredWidth edge)

theorem rawCanonicalDataAddress_eval (k bound : ℕ) (banks : Transducer) (oldWidth retiredWidth site mask coord : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (a : CatalystSite s.chain) (S : CatalystSplitting.Subsets (catalystSiteArity a)) (u : ZMod (2^catalystSiteArity a))
    (siteCode : site.eval (mergeTape cuts (encodedBanks s.chain name)) i = catalystSiteKey (fun w : s.chain.Register => name w.val) a)
    (maskCode : mask.eval (mergeTape cuts (encodedBanks s.chain name)) i = subsetName S)
    (coordCode : coord.eval (mergeTape cuts (encodedBanks s.chain name)) i = u.val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    (rawCanonicalDataAddress k bound banks oldWidth retiredWidth site mask coord).eval t i =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨a.1,(pairData s.chain a.1).catRes a.2 (S,u)⟩))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun w : s.chain.Register => name w.val
  let edge := catalystCoordEdge k bound site mask coord
  let p := catalystGraphEdgeFor a S u
  have edgeCode : edge.eval t i = graphPortKey old p :=
    catalystCoordEdge_eval k bound site mask coord s.chain name cuts hd hro bounded a S u t i rfl room siteCode maskCode coordCode
  have bit : (catalystCoordOdd coord).eval t i = (Popout.oddBit (catalystSiteArity_pos a) u).toNat :=
    catalystCoordOdd_eval a u coord t i coordCode
  have head : graphControlHead (Popout.oddBit (catalystSiteArity_pos a) u) p =
      ⟨a.1,(pairData s.chain a.1).catRes a.2 (S,u)⟩ := catalystGraphEdgeFor_head a S u
  dsimp only
  rw [rawCanonicalDataAddress,chooseQuery_eval _ _ _ _ _ (bit ▸ Bool.toNat_le _),bit,← head]
  have use (second : Bool) := rawGraphControlPositionQuery_eval second k bound banks oldWidth retiredWidth edge
    s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room p edgeCode
  cases Popout.oddBit (catalystSiteArity_pos a) u
  · exact use false
  · exact use true

end

end DepthReduction.Uniform.TerminalMergeReceiver
