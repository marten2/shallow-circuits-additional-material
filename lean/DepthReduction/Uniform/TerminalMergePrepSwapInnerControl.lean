module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystEmit

/-! # Resolve the original controls of an inner catalyst swap -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- An inner catalyst key records the outer₂ monomial, subset and swap pair
which produced its two Bell control bits. Read these fields from its anchor. -/
def innerSwapBellFields (site : Query) : Query × Query × Query × Query :=
  let anchor := graphControlKey false site
  let pair := firstAt (secondAt anchor)
  let tail := secondAt (secondAt (secondAt anchor))
  (pair,firstAt tail,firstAt (secondAt tail),firstAt (secondAt (secondAt tail)))

theorem innerSwapBellFields_eval (site : Query) {c : ActiveChain} (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (z : (pairData c J).InnerIdx) (t : Input) (i : ℕ)
    (key : site.eval t i = catalystSiteKey old ⟨J,.inr (.inr z)⟩) :
    let q := innerSwapBellFields site
    q.1.eval t i = J.val ∧ q.2.1.eval t i = z.1.val.val ∧
      q.2.2.1.eval t i = subsetName z.2.1 ∧ q.2.2.2.eval t i = z.2.2.1.val.val := by
  have exactCode := graphControlKey_eval false site t i c old
    (catalystSiteEdge ⟨J,.inr (.inr z)⟩) key
  simp only [innerSwapBellFields,firstAt_eval,secondAt_eval,exactCode]
  rcases z with ⟨m,S,u,j⟩
  simp [catalystSiteEdge,graphControlHead,PairData.qU,PairData.catRes,PairData.catWire,PairData.kinWire,
    factorPositionCode,factorPairName,factorWireName,catalystName]

@[no_expose] def rawInnerSwapBellControl (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site : Query) : Query :=
  let q := innerSwapBellFields site
  prepBellPosition second k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2.1 q.2.2.2

theorem rawInnerSwapBellControl_eval (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site : Query)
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
    (J : Fin (nPairs s.chain)) (z : (pairData s.chain J).InnerIdx)
    (key : site.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      catalystSiteKey (fun w : s.chain.Register => name w.val) ⟨J,.inr (.inr z)⟩) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    (rawInnerSwapBellControl second k bound banks oldWidth retiredWidth site).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).innerCtlRes ((pairData s.chain J).tauOf z,second)⟩))).val := by
  obtain ⟨pair,mono,mask,lower⟩ := innerSwapBellFields_eval site (fun w : s.chain.Register => name w.val) J z _ r key
  exact prepBellPosition_eval second k bound banks oldWidth retiredWidth
    (innerSwapBellFields site).1 (innerSwapBellFields site).2.1 (innerSwapBellFields site).2.2.1
    (innerSwapBellFields site).2.2.2 s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact
    r room J ((pairData s.chain J).tauOf z) pair mono mask lower

end

end DepthReduction.Uniform.TerminalMergeReceiver
