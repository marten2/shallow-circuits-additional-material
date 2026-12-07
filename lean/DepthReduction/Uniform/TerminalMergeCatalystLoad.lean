module

public import DepthReduction.Uniform.TerminalMergeCatalystTemplate

/-! # Emit every bounded catalyst template clock from the original tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def catalystEmptyRows : Transducer := ⟨smallQuery 0,smallQuery 0⟩

private theorem catalystEmptyRows_output (k : ℕ) (t : Input) (i : ℕ) :
    indexedOutput k catalystEmptyRows t i = Input.ofList [] := by
  have empty : (indexedOutput k catalystEmptyRows t i).length = 0 := smallQuery_eval _ _ _
  apply Input.eq_of_read (show (indexedOutput k catalystEmptyRows t i).length = (Input.ofList []).length from empty)
  intro j
  rw [Input.read,dite_eq_right (by rw [empty]; omega)]
  rfl

private def catalystTemplateDispatch (k : ℕ) (arity : Query) (payload : ℕ → Transducer) : ℕ → Transducer
  | 0 => catalystEmptyRows
  | n+1 => indexedVariableChoice k (eqQuery arity (smallQuery (n+1))) (payload n) (catalystTemplateDispatch k arity payload n)

private theorem catalystTemplateDispatch_eval (k : ℕ) (arity : Query) (payload : ℕ → Transducer)
    (bound : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (lo : 1 ≤ arity.eval t i) (hi : arity.eval t i ≤ bound) :
    indexedOutput k (catalystTemplateDispatch k arity payload bound) t i =
      indexedOutput k (payload (arity.eval t i-1)) t i := by
  induction bound with
  | zero => omega
  | succ n ih =>
    have test : (eqQuery arity (smallQuery (n+1))).eval t i = (decide (arity.eval t i = n+1)).toNat := by
      rw [eqQuery_eval,smallQuery_eval]
    rw [catalystTemplateDispatch,indexedVariableChoice_output _ _ _ _ _ _ room _ test]
    by_cases hit : arity.eval t i = n+1
    · rw [hit]; simp
    · simp [hit,ih (by omega)]

private def catalystCandidatePayload (k bound clock : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) : Transducer :=
  indexedVariableChoice k (catalystSiteAdmitted k bound site)
    (catalystTemplateDispatch k (catalystSiteArityQuery k site)
      (fun m => rawCanonicalTemplatePayload k bound banks oldWidth retiredWidth ambient site m clock) (max bound 5))
    catalystEmptyRows

private def catalystCandidateCount (k bound clock : ℕ) (site : Query) : Query :=
  chooseQuery (catalystSiteAdmitted k bound site)
    (catalystSizeQuery (catalystSiteArityQuery k site) (fun n => (canonicalTemplateCodes (n-1) clock).length) (max bound 5))
    (smallQuery 0)

/-- The gate count is summed over real catalyst sites. The body streams
their finite routed templates in the same source-key order. There is
no bound on the number of input sites other than the original tape. -/
@[no_expose] def rawCanonicalCatalystClock (bound clock : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient : Query) : Transducer :=
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let site := positionQuery k
  let row := catalystCandidatePayload k bound clock banks oldWidth retiredWidth ambient site
  let count := allocationSum limit (catalystCandidateCount k bound clock site)
  (unaryStream count).append ((suffixSerializer (unary 0 1)).comp (indexedRecordList limit row))

def placedCanonicalTemplateCodes (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain) (clock : ℕ) : List GateCode :=
  let place := canonicalNumberedSitePlace s h rows order old inj a
  (canonicalTemplateCodes (catalystSiteArity a-1) clock).map fun g =>
    g.mapWires fun v => if hit : v < CatalystTemplateWidth (catalystSiteArity a-1) then (place ⟨v,hit⟩).val else 0

private theorem catalystSitesFilterMap {c : ActiveChain} (old : c.Register → ℕ) (n : ℕ) :
    (List.range n).filterMap (catalystSiteAtKey old) = catalystSiteRoster old n := by
  unfold catalystSiteRoster graphEdgesInKeyOrder
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons]
    cases found : graphEdgeAtKey old i with
    | none => simpa only [catalystSiteAtKey,found,Option.filter_none,Option.map_none] using ih
    | some p =>
      by_cases good : catalystRepTest p = true
      · simp only [catalystSiteAtKey,found,Option.filter_some,good,ite_true,Option.map_some,List.filter_cons,
          eq_self,List.map_cons]
        exact congrArg (graphCatalystSite p :: ·) ih
      · have bad := Bool.eq_false_iff.mpr good
        simpa only [catalystSiteAtKey,found,Option.filter_some,bad,Bool.false_eq_true,ite_false,
          Option.map_none,List.filter_cons] using ih

/-- The source-emitted clock is exactly the concatenation of all
individually instantiated native template rows. This covers the complete
load and erase, including empty site rows at late clocks. -/
theorem rawCanonicalCatalystClock_output (bound clock : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient : Query)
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
    (base : ambient.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = CanonicalMergeOldWidth s) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun v => v ∈ s.chain.wires))
    let sites := catalystSiteRoster old ((graphKeyLimitQuery bound).eval t 0)
    (rawCanonicalCatalystClock bound clock banks oldWidth retiredWidth ambient).output t = Input.ofList (putList putGate
      (sites.flatMap (fun a => placedCanonicalTemplateCodes s h rows order old oldInj a clock))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let site := positionQuery k
  let cap := limit.eval t 0
  let arity := catalystSiteArityQuery k site
  let flag := catalystSiteAdmitted k bound site
  let payload m := rawCanonicalTemplatePayload k bound banks oldWidth retiredWidth ambient site m clock
  let count := catalystCandidateCount k bound clock site
  let emit := catalystCandidatePayload k bound clock banks oldWidth retiredWidth ambient site
  let code := fun a => placedCanonicalTemplateCodes s h rows order old oldInj a clock
  let codes := fun i => ((catalystSiteAtKey old i).map code).getD []
  have exactAt (i : ℕ) (live : i < cap) :
      indexedOutput k emit t i = Input.ofList ((codes i).flatMap putGate) ∧ count.eval t i = (codes i).length := by
    have room := live.trans (limit.eval_lt t 0)
    have pos : site.eval t i = i := positionQuery_eval _ _ _ room
    have active : flag.eval t i = (((graphEdgeAtKey old i).map catalystRepTest).getD false).toNat := by
      change (catalystSiteAdmitted k bound site).eval t i = _
      rw [catalystSiteAdmitted_eval k bound site s.chain name inj cuts table hd hro bounded i room,pos]
    have active' : flag.eval t i = (catalystSiteAtKey old i).isSome.toNat := by
      rw [active,catalystSiteAtKey]
      cases graphEdgeAtKey old i with
      | none => rfl
      | some p => cases hit : catalystRepTest p <;> simp only [hit,Option.filter_some,Bool.false_eq_true,ite_false,ite_true,
          Option.map_none,Option.map_some,Option.getD_some,Option.isSome_none,Option.isSome_some]
    have flagSmall : flag.eval t i ≤ 1 := active' ▸ Bool.toNat_le _
    have emitSpec : indexedOutput k emit t i =
        if flag.eval t i = 1 then indexedOutput k (catalystTemplateDispatch k arity payload (max bound 5)) t i
        else indexedOutput k catalystEmptyRows t i := by
      change indexedOutput k
        (indexedVariableChoice k flag (catalystTemplateDispatch k arity payload (max bound 5)) catalystEmptyRows) t i = _
      rw [indexedVariableChoice_output k flag _ _ t i room (decide (flag.eval t i = 1)) (by
        cases h' : (catalystSiteAtKey old i).isSome <;> rw [active',h'] <;> decide)]
      simp only [decide_eq_true_eq]
    have countSpec : count.eval t i =
        if flag.eval t i = 1 then (catalystSizeQuery arity (fun n => (canonicalTemplateCodes (n-1) clock).length) (max bound 5)).eval t i
        else (smallQuery 0).eval t i := by
      exact chooseQuery_eval _ _ _ _ _ flagSmall
    cases hit : catalystSiteAtKey old i with
    | none =>
      rw [hit] at active'
      rw [emitSpec,countSpec,active',catalystEmptyRows_output,smallQuery_eval]
      simp [codes,hit]
    | some a =>
      have sourceKey := (catalystSiteAtKey_eq_some old oldInj i a).mp hit
      have given : site.eval t i = catalystSiteKey old a := pos.trans sourceKey.symm
      have ar : arity.eval t i = catalystSiteArity a := by
        change (catalystSiteArityQuery k site).eval t i = _
        rw [catalystSiteArityQuery_eval k site s.chain name cuts hd hro (catalystSiteEdge a) t i rfl room given,
          graphCatalystSite_roundtrip]
      have arLo : 1 ≤ arity.eval t i := ar.symm ▸ catalystSiteArity_pos a
      have arHi : arity.eval t i ≤ max bound 5 := ar.symm ▸ catalystSiteArity_le a bounded
      have template : indexedOutput k (payload (catalystSiteArity a-1)) t i = Input.ofList ((code a).flatMap putGate) := by
        change indexedOutput k (rawCanonicalTemplatePayload k bound banks oldWidth retiredWidth ambient site _ clock) t i = _
        rw [rawCanonicalTemplatePayload_output _ _ _ _ _ _ _ _ _ _ _ room]
        have affine (v : ℕ) : (rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site (catalystSiteArity a-1) v).eval t i =
            if fit : v < CatalystTemplateWidth (catalystSiteArity a-1) then
              (canonicalNumberedSitePlace s h rows order old oldInj a ⟨v,fit⟩).val else 0 := by
          by_cases fit : v < CatalystTemplateWidth (catalystSiteArity a-1)
          · rw [dite_eq_left fit]
            exact rawCanonicalTemplateWire_eval k bound banks oldWidth retiredWidth ambient site s name inj cuts table
              hd hro bounded h rows order bankExact oldExact retExact base i room a given ⟨v,fit⟩
          · rw [dite_eq_right fit]
            exact rawCanonicalTemplateWire_outside k bound banks oldWidth retiredWidth ambient site _ _ t i fit
        have mapEq := funext affine
        simp only [code,placedCanonicalTemplateCodes]
        rw [show (fun v => (rawCanonicalTemplateWire limit.outputDegree bound banks oldWidth retiredWidth ambient site
          (catalystSiteArity a-1) v).eval t i) = _ from mapEq]
      rw [hit] at active'
      rw [emitSpec,countSpec,active']
      simp only [Option.isSome_some,Bool.toNat_true,ite_true,codes,hit,Option.map_some,Option.getD_some]
      rw [catalystTemplateDispatch_eval _ _ _ _ _ _ room arLo arHi,catalystSizeQuery_eval _ _ _ _ _ arHi,ar,template]
      simp only [code,placedCanonicalTemplateCodes,List.length_map,and_self]
  have outputBytes : (indexedRecordList limit emit).output t =
      Input.ofList (putNat cap ++ (List.range cap).flatMap (fun i => (codes i).flatMap putGate)) := by
    rw [indexedRecordList_output]
    exact congrArg (fun body => Input.ofList (putNat cap ++ body)) (List.flatMap_congr (fun i hi => by
      rw [(exactAt i (List.mem_range.mp hi)).1,Input.toList_ofList]))
  have recordCount : (allocationSum limit count).eval t 0 = ((List.range cap).flatMap codes).length := by
    rw [allocationSum_eval]
    change (∑ i ∈ Finset.range cap, count.eval t i) = _
    rw [Finset.sum_congr rfl (fun i hi => (exactAt i (Finset.mem_range.mp hi)).2),List.length_flatMap,
      ← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  have actualSites : (List.range cap).flatMap codes = (catalystSiteRoster old cap).flatMap code := by
    rw [← catalystSitesFilterMap,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    cases found : catalystSiteAtKey old i <;> simp [codes,found]
  change ((unaryStream _).append ((suffixSerializer (unary 0 1)).comp (indexedRecordList limit emit))).output t = _
  rw [Transducer.append_output,unaryStream_output,recordCount,Transducer.comp_output,outputBytes,stripUnary_output,
    Input.append_ofList,← List.flatMap_assoc,actualSites]
  rfl

theorem rawCanonicalCatalystClock_workspace (bound clock : ℕ) (banks : Transducer) (oldWidth retiredWidth ambient : Query) :
    ∃ C, ∀ n, (rawCanonicalCatalystClock bound clock banks oldWidth retiredWidth ambient).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCanonicalCatalystClock bound clock banks oldWidth retiredWidth ambient).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
