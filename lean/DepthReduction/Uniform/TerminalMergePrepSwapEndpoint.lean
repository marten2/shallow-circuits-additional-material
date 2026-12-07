module

public import DepthReduction.Uniform.TerminalMergeCombinedPairPermutation
public import DepthReduction.Uniform.TerminalMergeGraphUnusedPosition

/-! # Resolve the original catalyst coordinates of the outer₂ Bell links -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Recover a right catalyst wire by reconstructing its original B edge.
Even wires use the first endpoint and odd wires use the second. -/
@[no_expose] def rawOuterTwoPosition (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair mono subset coord : Query) : Query :=
  let n := modulusQuery bound (allocationTermArity true k pair mono)
  let odd := eqQuery (.arithAt .mod coord (smallQuery 2)) (smallQuery 1)
  let even := chooseQuery odd (bEndpointQuery n coord) coord
  let edge := outerGraphPortKeyQuery true k bound pair mono subset even
  chooseQuery odd
    (rawGraphControlPositionQuery true k bound banks oldWidth retiredWidth edge)
    (rawGraphControlPositionQuery false k bound banks oldWidth retiredWidth edge)

theorem rawOuterTwoPosition_eval (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair mono subset coord : Query)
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
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (m : (pairData s.chain J).T2)
    (S : CatalystSplitting.Subsets ((pairData s.chain J).k2 m)) (u : ZMod (2^(pairData s.chain J).k2 m))
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) r = J.val)
    (mVal : mono.eval (mergeTape cuts (encodedBanks s.chain name)) r = m.val.val)
    (sVal : subset.eval (mergeTape cuts (encodedBanks s.chain name)) r = subsetName S)
    (uVal : coord.eval (mergeTape cuts (encodedBanks s.chain name)) r = u.val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    (rawOuterTwoPosition k bound banks oldWidth retiredWidth pair mono subset coord).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).catRes (.inr (.inl m)) (S,u)⟩))).val := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let P := pairData c J
  let K := Popout.catReg (P.k2_pos m) S
  let n := modulusQuery bound (allocationTermArity true k pair mono)
  let odd := eqQuery (.arithAt .mod coord (smallQuery 2)) (smallQuery 1)
  let even := chooseQuery odd (bEndpointQuery n coord) coord
  let edge := outerGraphPortKeyQuery true k bound pair mono subset even
  let old : c.Register → ℕ := fun x => name x.val
  have fit : P.k2 m ≤ bound := Width.k2_le bounded J.val m
  have arity : (allocationTermArity true k pair mono).eval t r = P.k2 m := by
    rw [allocationTermArity_eval true k pair mono c name cuts hd hro J.val t r m.val.val rfl room jVal mVal]
    change (P.D2[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  have nVal : n.eval t r = 2^(P.k2 m) := by
    unfold n
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
  have guard : odd.eval t r = (K.odd u).toNat := by
    change (eqQuery (.arithAt .mod coord (smallQuery 2)) (smallQuery 1)).eval t r = _
    rw [eqQuery_eval,show (.arithAt .mod coord (smallQuery 2) : Query).eval t r = u.val%2 from by
      change coord.eval t r % (smallQuery 2).eval t r = _
      rw [uVal,smallQuery_eval],smallQuery_eval]
    change _ = (Popout.oddBit (P.k2_pos m) u).toNat
    rw [oddBit_eq]
  have evenVal (z : ZMod (2^P.k2 m)) (which : even.eval t r = z.val) (hz : K.odd z = false) :
      ∃ (e : GraphEdges (P.k2_pos m) S), e.val = (z,K.B z) ∧
        edge.eval t r = graphPortKey old ⟨J,⟨.inr (.inl m),S,e⟩⟩ := by
    let e : GraphEdges (P.k2_pos m) S :=
      ⟨(z,K.B z),Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩⟩
    exact ⟨e,rfl,(outerGraphPortKeyQuery_right k bound pair mono subset even c name cuts hd hro J m S e
      t r rfl room fit jVal mVal sVal which).1⟩
  have choose := chooseQuery_eval t r odd (bEndpointQuery n coord) coord (guard ▸ Bool.toNat_le _)
  dsimp only
  change (chooseQuery odd (rawGraphControlPositionQuery true k bound banks oldWidth retiredWidth edge)
    (rawGraphControlPositionQuery false k bound banks oldWidth retiredWidth edge)).eval t r = _
  rw [chooseQuery_eval _ _ _ _ _ (guard ▸ Bool.toNat_le _),guard]
  cases parity : K.odd u with
  | false =>
    rw [Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    have selected : even.eval t r = u.val := by rw [show even.eval t r = _ from choose,guard,parity,uVal]; rfl
    obtain ⟨e,coordEq,code⟩ := evenVal u selected parity
    have result := rawGraphControlPositionQuery_eval false k bound banks oldWidth retiredWidth edge s name inj cuts table hd hro
      bounded h rows order bankExact oldExact retExact r room ⟨J,⟨.inr (.inl m),S,e⟩⟩ code
    rw [result]
    have first : e.val.1 = u := congrArg Prod.fst coordEq
    change _ = _
    simp only [graphControlHead,ite_false,Bool.false_eq_true,PairData.qU,first]
  | true =>
    rw [Bool.toNat_true,ite_eq_left rfl]
    have evenB : K.odd (K.B u) = false := by rw [K.B_odd,parity]; rfl
    have selected : even.eval t r = (K.B u).val := by
      rw [show even.eval t r = _ from choose,guard,parity,Bool.toNat_true,ite_eq_left rfl,bEndpointQuery_eval,nVal,uVal]
      exact (catalystB_val (P.k2_pos m) S u).symm
    obtain ⟨e,coordEq,code⟩ := evenVal (K.B u) selected evenB
    have result := rawGraphControlPositionQuery_eval true k bound banks oldWidth retiredWidth edge s name inj cuts table hd hro
      bounded h rows order bankExact oldExact retExact r room ⟨J,⟨.inr (.inl m),S,e⟩⟩ code
    rw [result]
    have last : e.val.2 = u := (congrArg Prod.snd coordEq).trans (K.B_invol u)
    simp only [graphControlHead,ite_true,PairData.qV,last]

/-- Boolean selects the original Bell pair's lower or upper A endpoint.
It is independent of the graph orientation used to number that wire. -/
@[no_expose] def prepBellPosition (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair mono subset lower : Query) : Query :=
  let n := modulusQuery bound (allocationTermArity true k pair mono)
  let upper := aEndpointQuery n (maskCardQuery bound subset) lower
  rawOuterTwoPosition k bound banks oldWidth retiredWidth pair mono subset (if second then upper else lower)

theorem prepBellPosition_eval (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair mono subset lower : Query)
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
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (τ : (pairData s.chain J).TauIdx)
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) r = J.val)
    (mVal : mono.eval (mergeTape cuts (encodedBanks s.chain name)) r = τ.1.val.val)
    (sVal : subset.eval (mergeTape cuts (encodedBanks s.chain name)) r = subsetName τ.2.1)
    (uVal : lower.eval (mergeTape cuts (encodedBanks s.chain name)) r = τ.2.2.val.val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    (prepBellPosition second k bound banks oldWidth retiredWidth pair mono subset lower).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).innerCtlRes (τ,second)⟩))).val := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let P := pairData c J
  let arity := allocationTermArity true k pair mono
  let n := modulusQuery bound arity
  let upper := aEndpointQuery n (maskCardQuery bound subset) lower
  let m := τ.1
  let S := τ.2.1
  let u := τ.2.2.val
  have fit : P.k2 m ≤ bound := Width.k2_le bounded J.val m
  have arityVal : arity.eval t r = P.k2 m := by
    change (allocationTermArity true k pair mono).eval t r = _
    rw [allocationTermArity_eval true k pair mono c name cuts hd hro J.val t r m.val.val rfl room jVal mVal]
    change (P.D2[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  have nVal : n.eval t r = 2^(P.k2 m) := by
    rw [show n = modulusQuery bound arity from rfl,modulusQuery_eval _ _ _ _ (arityVal.symm ▸ fit),arityVal]
  have card : (maskCardQuery bound subset).eval t r = S.val.card :=
    maskCardQuery_subset_eval bound subset _ _ S fit sVal
  have upperVal : upper.eval t r = (CatalystSplitting.A_S S.val u).val :=
    aEndpointQuery_eval S.val u _ _ _ t r nVal card uVal
  dsimp only
  cases second with
  | false =>
    change (rawOuterTwoPosition k bound banks oldWidth retiredWidth pair mono subset lower).eval t r = _
    exact rawOuterTwoPosition_eval k bound banks oldWidth retiredWidth pair mono subset lower
      s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact r room J m S u jVal mVal sVal uVal
  | true =>
    change (rawOuterTwoPosition k bound banks oldWidth retiredWidth pair mono subset upper).eval t r = _
    exact rawOuterTwoPosition_eval k bound banks oldWidth retiredWidth pair mono subset upper
      s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact r room J m S
      (CatalystSplitting.A_S S.val u) jVal mVal sVal upperVal

theorem prepBellPosition_workspace (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair mono subset lower : Query) :
    ∃ C, ∀ n, (prepBellPosition second k bound banks oldWidth retiredWidth pair mono subset lower).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(prepBellPosition second k bound banks oldWidth retiredWidth pair mono subset lower).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
