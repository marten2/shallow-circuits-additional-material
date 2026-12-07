module

public import DepthReduction.Uniform.TerminalMergeExtractionSites

/-! # Exact raw frame emission given the original copied-head receiver ranks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNameFlatten
  TerminalMergeBanks TerminalNamedCut SerializedScan ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Merge.decRes

private def extractionControlEnabled {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    ExtractionControl → Prop
  | .beta | .port => True
  | .preceding => isTwoSided c J.val a.val.val = true
  | .lab => ySide c J a = .y0
  | .pre => ySide c J a = .y1
  | .retired r => retActive c J.val r a = true

private theorem extractionControlEnabled_of_mem {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    ∀ x ∈ extractionFrameControls (decide (ySide c J a = .y0)) (decide (ySide c J a = .y1))
      (isTwoSided c J.val a.val.val) (retActive c J.val .w2X a), extractionControlEnabled J a x.1 := by
  cases side : ySide c J a <;> cases prev : isTwoSided c J.val a.val.val <;>
    cases ret : retActive c J.val .w2X a <;>
    simp [extractionFrameControls,extractionControlEnabled,side,prev,ret]
  all_goals simp [retActive,side]

private theorem sourceExtractionControlQuery_eval (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) (original : Bool → Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J)
    (pVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) i = name a.val.val)
    (σ : Equiv.Perm (Res s.chain))
    (endpointFix : ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool),
      σ (endpointRes s.chain J a work) = endpointRes s.chain J a work)
    (retFix : ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (r : Ret)
      (u : retActive s.chain J.val r a = true), σ (retRes J r a u) = retRes J r a u)
    (headExact : let t := mergeTape cuts (encodedBanks s.chain name)
      let e := (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective))
      ∀ pre : Bool, (if pre then ySide s.chain J a = .y1 else ySide s.chain J a = .y0) →
        (original pre).eval t i =
          (e (.inr (extractionFrameResource J a (if pre then .pre else .lab)))).val)
    (ctrl : ExtractionControl) (legal : extractionControlEnabled J a ctrl) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let e := (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective))
    (sourceExtractionControlQuery k banks oldWidth retiredWidth pair wire original ctrl).eval t i =
      (e (.inr (extractionFrameResource J a ctrl))).val := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e := (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order old oldInj)
  have endpoint (desc : Query) (K : Fin (nPairs c)) (b : ActiveY c K) (work : Bool)
      (code : desc.eval t i = factorPositionCode old (.inr (endpointRes c K b work))) :
      (exteriorEndpointPositionQuery k banks oldWidth retiredWidth desc).eval t i =
        (e (.inr (endpointRes c K b work))).val := by
    rw [exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth desc s name inj cuts table h rows
      bankExact oldExact retExact i room K b work code]
    change _ = (extractionAmbient s h rows order old oldInj (.inr (σ (endpointRes c K b work)))).val
    rw [endpointFix]
    exact congrArg Fin.val (extractionAmbient_endpoint s h rows order old oldInj K b work).symm
  cases ctrl <;> dsimp only [sourceExtractionControlQuery,extractionFrameResource]
  case beta =>
    obtain ⟨K,b,route,code⟩ := extractionBetaCode_eval pair wire c name inj cuts table J a i pVal wVal
    change (exteriorEndpointPositionQuery _ _ _ _ (extractionBetaCode pair wire)).eval t i =
      (e (.inr (betaRes J a))).val
    rw [route]
    exact endpoint _ K b true code
  case preceding =>
    obtain ⟨K,b,route,code⟩ := extractionPrecedingCode_eval pair wire c name cuts J a i pVal wVal legal
    change (exteriorEndpointPositionQuery _ _ _ _ (exteriorPortCode (extractionPreviousPair pair) wire)).eval t i =
      (e (.inr ((cInPorts J.val J.isLt a).headD (betaRes J a)))).val
    rw [route]
    exact endpoint _ K b false code
  case port =>
    exact endpoint _ J a false (exteriorPortCode_eval pair wire c old J a t i pVal wVal)
  case lab => simpa only [Bool.false_eq_true,ite_false,extractionFrameResource] using headExact false legal
  case pre => simpa only [ite_true,extractionFrameResource] using headExact true legal
  case retired r =>
    change retActive c J.val r a = true at legal
    change (extractionRetirePositionQuery k banks oldWidth (extractionRetireCode r pair wire)).eval t i =
      (e (.inr (if u : retActive c J.val r a = true then retRes J r a u else betaRes J a))).val
    rw [dite_eq_left legal]
    change _ = (extractionAmbient s h rows order old oldInj (.inr (σ (retRes J r a legal)))).val
    rw [retFix]
    exact extractionRetirePositionQuery_eval k banks oldWidth (extractionRetireCode r pair wire)
      s name inj cuts table h rows order bankExact oldExact i room J r a legal
      (extractionRetireCode_eval r pair wire t i old J a legal pVal wVal)


/-- Exact bytes on a chart that reorders receiver resources while fixing
the endpoints and retire wires. The two selected copy controls are
specified by their addresses on this chart. -/
theorem rawExtractionClockList_relabel_output (banks : Transducer) (oldWidth retiredWidth : Query)
    (originalHead : ℕ → Bool → Query → Query → Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (σ : Equiv.Perm (Res s.chain))
    (endpointFix : ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool),
      σ (endpointRes s.chain J a work) = endpointRes s.chain J a work)
    (retFix : ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (r : Ret)
      (u : retActive s.chain J.val r a = true), σ (retRes J r a u) = retRes J r a u)
    (headExact : let t := mergeTape cuts (encodedBanks s.chain name)
      let e := (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective))
      ∀ (k : ℕ) (pair wire : Query) (i : ℕ), i < (t.length+2)^k →
        ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J),
        pair.eval t i = J.val → wire.eval t i = name a.val.val →
        ∀ pre : Bool, (if pre then ySide s.chain J a = .y1 else ySide s.chain J a = .y0) →
          (originalHead k pre pair wire).eval t i =
            (e (.inr (extractionFrameResource J a (if pre then .pre else .lab)))).val) :
    (rawExtractionClockList banks oldWidth retiredWidth originalHead).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate)
        (numberedExtractionClocks
          (show Wl s.chain s.spectators.Wire ≃ _ from
            (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)))
          ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let target := exteriorSlotOld slot
  let wire := exteriorSlotWire k slot
  let first := firstLabelRouteQuery pair wire
  let shared := sharedPortPrepQuery pair wire
  let prev := extractionUsesPrevious pair wire
  let ret := firstRetiredRouteQuery .w2X pair wire
  let live := exteriorSwapAdmitted pair wire
  let orig := fun pre => originalHead k pre pair wire
  let resolve := sourceExtractionControlQuery k banks oldWidth retiredWidth pair wire orig
  let lengths := chooseQuery live (extractionSiteClockCount first shared prev ret) (smallQuery 0)
  let emit := extractionResolvedSiteRows k resolve target first shared prev ret
  let records := indexedVariableChoice k live emit extractionNoRows
  let old : c.Register → ℕ := fun x => name x.val
  let e : Wl c s.spectators.Wire ≃ _ := (Equiv.sumCongr (Equiv.refl _) σ).trans (extractionAmbient s h rows order old (inj.comp Subtype.val_injective))
  let n := nPairs c*(activeNames c).length
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let payload (j : Fin n) := numberedExtractionClocks e (extractionSiteAxes c s.spectators.Wire j)
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have room (j : Fin n) : j.val < (t.length+2)^k := j.isLt.trans (size ▸ exteriorPairCount.eval_lt t 0)
  have readSlot (j : Fin n) :
      pair.eval t j.val = (E.symm j).1.val ∧ target.eval t j.val = (E.symm j).2.val ∧
        wire.eval t j.val = name ((activeDepthLayout c).symm (E.symm j).2).val := by
    have split := congrArg Fin.val (E.apply_symm_apply j)
    change (E.symm j).2.val + (activeNames c).length * (E.symm j).1.val = j.val at split
    have addr : slot.eval t j.val = (E.symm j).1.val*(activeNames c).length+(E.symm j).2.val := by
      rw [positionQuery_eval _ _ _ (room j)]
      simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
    exact exteriorSlot_eval k slot c name inj cuts j.val (room j) (E.symm j).1 (E.symm j).2 addr
  have atSlot (j : Fin n) :
      lengths.eval t j.val = (payload j).length ∧
        indexedOutput k records t j.val = Input.ofList ((payload j).flatMap (putList putGate)) := by
    let J := (E.symm j).1
    let q := (E.symm j).2
    let a := (activeDepthLayout c).symm q
    obtain ⟨pVal,tVal,wVal⟩ := readSlot j
    have keep := exteriorSwapAdmitted_eval pair wire c name inj cuts table hd J a j.val pVal wVal
    have countLaw := chooseQuery_eval t j.val live (extractionSiteClockCount first shared prev ret)
      (smallQuery 0) (keep ▸ Bool.toNat_le _)
    change (chooseQuery live _ _).eval t j.val = _ ∧ indexedOutput k (indexedVariableChoice k live emit extractionNoRows)
      t j.val = _
    rw [countLaw,keep]
    cases hit : outAt c J a with
    | none =>
      have empty : payload j = [] := by
        change numberedExtractionClocks e ((outAt c J a).elim [] _) = []
        rw [hit]
        rfl
      simp only [empty,Option.isSome_none,Bool.toNat_false,Nat.zero_ne_one,ite_false,smallQuery_eval]
      have off : live.eval t j.val = false.toNat := by rw [keep,hit]; rfl
      rw [indexedVariableChoice_output _ _ _ _ _ _ (room j) false off]
      exact ⟨rfl,extractionNoRows_output k t j.val⟩
    | some b =>
      have aq : b.val = a := outAt_spec hit
      have place : (e (.inl (.inl b.val))).val = target.eval t j.val := by
        change (activeDepthLayout c b.val).val = _
        rw [aq,tVal]
        exact congrArg Fin.val ((activeDepthLayout c).apply_symm_apply q)
      have wireExact : wire.eval t j.val = name b.val.val := aq ▸ wVal
      let f := decide (ySide c J b = .y0)
      let u := decide (ySide c J b = .y1)
      let p := isTwoSided c J.val b.val.val
      let r := retActive c J.val .w2X b
      let controls := extractionFrameControls f u p r
      have fv : first.eval t j.val = f.toNat :=
        firstLabelRouteQuery_eval c name cuts table J b pair wire j.val t rfl pVal wireExact
      have uv : shared.eval t j.val = u.toNat :=
        sharedPortPrepQuery_eval pair wire c name cuts table J b j.val pVal wireExact
      have pv : prev.eval t j.val = p.toNat :=
        extractionUsesPrevious_eval pair wire c name inj cuts table J b j.val pVal wireExact
      have rv : ret.eval t j.val = r.toNat :=
        firstRetiredRouteQuery_eval c name inj cuts table J b .w2X pair wire j.val t rfl pVal wireExact
      have clks : payload j = controls.flatMap (fun x =>
          extractionAxisClocks x.2 ((resolve x.1).eval t j.val) (target.eval t j.val)) := by
        change numberedExtractionClocks e ((outAt c J a).elim [] (fun b => (axesOf _ a J b).reverse)) = _
        rw [hit,Option.elim_some,← aq,← extractionFrameControls_axes s.spectators.Wire J b]
        unfold numberedExtractionClocks
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro x hx
        have addr := sourceExtractionControlQuery_eval k banks oldWidth retiredWidth pair wire orig
          s name inj cuts table h rows order bankExact oldExact retExact j.val (room j) J b pVal wireExact σ endpointFix retFix
          (headExact k pair wire j.val (room j) J b pVal wireExact) x.1
          (extractionControlEnabled_of_mem J b x hx)
        dsimp only [Function.comp_def]
        rw [addr,place]
      simp only [clks,Option.isSome_some,Bool.toNat_true,ite_true]
      have on : live.eval t j.val = true.toNat := by rw [keep,hit]; rfl
      rw [indexedVariableChoice_output _ _ _ _ _ _ (room j) true on]
      exact ⟨extractionSiteClockCount_eval first shared prev ret t j.val f u p r fv uv pv rv
          (fun q => (resolve q).eval t j.val) (target.eval t j.val),
        extractionResolvedSiteRows_output k resolve target first shared prev ret t j.val (room j)
          f u p r fv uv pv rv⟩
  have out := extractionClockList_output exteriorPairCount lengths records t
    (fun j => payload (Fin.cast size j))
    (fun j => (atSlot (Fin.cast size j)).1)
    (fun j => (atSlot (Fin.cast size j)).2)
  unfold rawExtractionClockList
  change (extractionClockList exteriorPairCount lengths records).output t = _
  rw [out]
  congr 2
  have cast (a b : ℕ) (p : a = b) (f : Fin b → List (List GateCode)) :
      ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
    subst b
    rfl
  rw [cast _ _ size payload]
  unfold payload numberedExtractionClocks
  rw [List.flatMap_assoc]


/-- The original physical chart, specialized to a resolver for the
manuscript receiver heads. The selected-receiver compiler uses
`rawExtractionClockList_relabel_output` on its own chart. -/
theorem rawExtractionClockList_output (banks : Transducer) (oldWidth retiredWidth : Query)
    (originalHead : ℕ → Bool → Query → Query → Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (headExact : let t := mergeTape cuts (encodedBanks s.chain name)
      let e := extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
      ∀ (k : ℕ) (pair wire : Query) (i : ℕ), i < (t.length+2)^k →
        ∀ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J),
        pair.eval t i = J.val → wire.eval t i = name a.val.val →
        ∀ pre : Bool, (if pre then ySide s.chain J a = .y1 else ySide s.chain J a = .y0) →
          (originalHead k pre pair wire).eval t i =
            (e (.inr (extractionFrameResource J a (if pre then .pre else .lab)))).val) :
    (rawExtractionClockList banks oldWidth retiredWidth originalHead).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate)
        (numberedExtractionClocks
          (show Wl s.chain s.spectators.Wire ≃ _ from
            extractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective))
          ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))) := by
  exact rawExtractionClockList_relabel_output banks oldWidth retiredWidth originalHead s name inj cuts table hd h
    rows order bankExact oldExact retExact (Equiv.refl _) (by intros; rfl) (by intros; rfl) headExact

/-- The slot named by the original head is the emitted rank of the first
receiver in the manuscript literal order. The first element of the
emitted list generally gives a different specification. -/
theorem originalExtractionHead_transportedCode {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (old : c.Register → ℕ)
    (w : PairRes c) (nonempty : 0 < (receivers c w).length) :
    factorPositionCode old (receiverRelabel h (headPos w)) =
      copyName (factorPairName old w) (orderedReceivers bs w).length
        ((orderedReceivers bs w).idxOf (receivers c w)[0]) := by
  let d := (receivers c w)[0]
  have present : d ∈ receivers c w := List.getElem_mem nonempty
  have rank : (receivers c w).idxOf d = 0 := (receivers_nodup w).idxOf_getElem 0 nonempty
  have head : copyPos w d = headPos w := by simp [copyPos,rank]
  rw [← head]
  exact receiverRelabel_factorCopyName h old present

end

end DepthReduction.Uniform.TerminalMergeReceiver
