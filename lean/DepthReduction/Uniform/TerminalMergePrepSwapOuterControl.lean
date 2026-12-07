module

public import DepthReduction.Uniform.TerminalMergePrepSwapInnerControl
public import DepthReduction.Uniform.TerminalMergeSecondMultiplicity

/-! # Resolve an original outer-swap control from the raw source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Pair ordinal, source monomial ordinal and pair-wire tag in an outer
catalyst's distinguished original graph edge. -/
def outerSwapControlFields (site : Query) : Query × Query × Query :=
  let anchor := secondAt (graphControlKey false site)
  let wire := secondAt anchor
  (firstAt anchor,firstAt (secondAt wire),firstAt wire)

theorem outerSwapControlFields_left (site : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (t : Input) (i : ℕ)
    (key : site.eval t i = catalystSiteKey old ⟨J,.inl m⟩) :
    let q := outerSwapControlFields site
    q.1.eval t i = J.val ∧ q.2.1.eval t i = m.val.val ∧ q.2.2.eval t i = 5 := by
  have exactCode := graphControlKey_eval false site t i c old
    (catalystSiteEdge ⟨J,.inl m⟩) key
  simp [outerSwapControlFields,firstAt_eval,secondAt_eval,exactCode,catalystSiteEdge,graphControlHead,
    PairData.qU,PairData.catRes,PairData.catWire,factorPositionCode,factorPairName,factorWireName,pairWireName,catalystName]

theorem outerSwapControlFields_right (site : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (t : Input) (i : ℕ)
    (key : site.eval t i = catalystSiteKey old ⟨J,.inr (.inl m)⟩) :
    let q := outerSwapControlFields site
    q.1.eval t i = J.val ∧ q.2.1.eval t i = m.val.val ∧ q.2.2.eval t i = 6 := by
  have exactCode := graphControlKey_eval false site t i c old
    (catalystSiteEdge ⟨J,.inr (.inl m)⟩) key
  simp [outerSwapControlFields,firstAt_eval,secondAt_eval,exactCode,catalystSiteEdge,graphControlHead,
    PairData.qU,PairData.catRes,PairData.catWire,factorPositionCode,factorPairName,factorWireName,pairWireName,catalystName]

/-- Retrieve the selected left occurrence, whose shared wire reads the
pre-hop resource. All other left occurrences read ordinary work. -/
@[no_expose] def rawOuterLeftControl (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site literal : Query) : Query :=
  let q := outerSwapControlFields site
  let wire := mergeLiteralQuery k q.1 q.2.1 literal
  chooseQuery (secondSideQuery false q.1 wire)
    (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode q.1 wire))
    (exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode q.1 wire))

/-- All right occurrences read the corresponding post-hop work resource. -/
@[no_expose] def rawOuterRightControl (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site literal : Query) : Query :=
  let q := outerSwapControlFields site
  let wire := secondMergeLiteralQuery k q.1 q.2.1 literal
  exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode q.1 wire)

theorem rawOuterLeftControl_eval (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site literal : Query)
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
    (J : Fin (nPairs s.chain)) (m : (pairData s.chain J).T1) (p : Fin ((pairData s.chain J).k1 m))
    (key : site.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      catalystSiteKey (fun w : s.chain.Register => name w.val) ⟨J,.inl m⟩)
    (pos : literal.eval (mergeTape cuts (encodedBanks s.chain name)) r = p.val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    (rawOuterLeftControl k bound banks oldWidth retiredWidth site literal).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).outerCtlRes ((pairData s.chain J).ctl1 m p)⟩))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun w => name w.val
  let q := outerSwapControlFields site
  let w := mergeLiteralQuery k q.1 q.2.1 literal
  let a := (pairData s.chain J).wire1 m p
  let flag := secondSideQuery false q.1 w
  obtain ⟨pVal,mVal,_⟩ := outerSwapControlFields_left site old J m t r key
  have wVal : w.eval t r = old a.val :=
    mergeLiteralQuery_firstSource_eval k q.1 q.2.1 literal s.chain name cuts hd hro J m p t r rfl room pVal mVal pos
  have side : flag.eval t r = (decide (ySide s.chain J a = .y1)).toNat :=
    secondSideQuery_eval false s.chain name cuts table J a q.1 w r t rfl pVal wVal
  change (chooseQuery flag
      (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode q.1 w))
      (exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode q.1 w))).eval t r = _
  rw [chooseQuery_eval _ _ _ _ _ (side ▸ Bool.toNat_le _),side]
  by_cases shared : ySide s.chain J a = .y1
  · rw [decide_eq_true shared,Bool.toNat_true,ite_eq_left rfl]
    have place := rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth (exteriorPreCode q.1 w)
      s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact r room
      ⟨J,(pairData s.chain J).outerCtlRes (.inr ⟨a,shared⟩)⟩ (by rfl)
      (exteriorPreCode_eval q.1 w s.chain old J a shared t r pVal wVal)
    rw [place]
    have : (pairData s.chain J).ctl1 m p = .inr ⟨a,shared⟩ := by
      unfold ctl1
      split
      · rfl
      · rename_i different
        exact (different shared).elim
    rw [this]
  · rw [decide_eq_false shared,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    rw [exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth (exteriorWorkCode q.1 w)
      s name inj cuts table h rows bankExact oldExact retExact r room J a true
      (exteriorWorkCode_eval q.1 w s.chain old J a t r pVal wVal)]
    rw [← alignedPrepAmbient_endpoint s h rows order old (inj.comp Subtype.val_injective) J a true]
    have eq : (pairData s.chain J).ctl1 m p = .inl a := by
      unfold ctl1
      split
      · rename_i same
        exact (shared same).elim
      · rfl
    rw [eq]
    rfl

theorem rawOuterRightControl_eval (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site literal : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (m : (pairData s.chain J).T2) (p : Fin ((pairData s.chain J).k2 m))
    (key : site.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      catalystSiteKey (fun w : s.chain.Register => name w.val) ⟨J,.inr (.inl m)⟩)
    (pos : literal.eval (mergeTape cuts (encodedBanks s.chain name)) r = p.val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    (rawOuterRightControl k banks oldWidth retiredWidth site literal).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).outerCtlRes (.inl ((pairData s.chain J).wire2 m p))⟩))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun w => name w.val
  let q := outerSwapControlFields site
  let w := secondMergeLiteralQuery k q.1 q.2.1 literal
  let a := (pairData s.chain J).wire2 m p
  obtain ⟨pVal,mVal,_⟩ := outerSwapControlFields_right site old J m t r key
  have wVal : w.eval t r = old a.val :=
    secondMergeLiteralQuery_source k q.1 q.2.1 literal s.chain name cuts hd hro J m p t r rfl room pVal mVal pos
  change (exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode q.1 w)).eval t r = _
  rw [exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth (exteriorWorkCode q.1 w)
    s name inj cuts table h rows bankExact oldExact retExact r room J a true
    (exteriorWorkCode_eval q.1 w s.chain old J a t r pVal wVal)]
  rw [← alignedPrepAmbient_endpoint s h rows order old (inj.comp Subtype.val_injective) J a true]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
