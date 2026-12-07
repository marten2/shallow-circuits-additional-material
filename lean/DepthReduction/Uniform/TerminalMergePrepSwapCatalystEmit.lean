module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystQuery
public import DepthReduction.Uniform.TerminalMergeCatalystData

/-! # Emit the simultaneous boundary links for either controlled-swap stage -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def catalystSwapCnot (k : ℕ) (hi lo : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 3))
    (indexedJoin k (indexedUnaryValue k hi) (indexedUnaryValue k lo))

private theorem catalystSwapCnot_output (k : ℕ) (hi lo : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (catalystSwapCnot k hi lo) t i =
      Input.ofList (putGate (.cnot (hi.eval t i) (lo.eval t i))) := by
  simp only [catalystSwapCnot,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putGate,List.append_assoc]

/-- Every surviving source slot emits a high-to-low CNOT. The same row occurs
on both sides of the actual controlled-swap write. -/
@[no_expose] def catalystSwapLinkRowSerializer (inner : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let count := catalystSwapCount bound
  let k := count.outputDegree
  let q := catalystSwapFields bound k
  let flag := catalystSwapAdmitted inner k bound q.1 q.2.1 q.2.2
  let hi := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1
    (catalystSwapPartner k bound q.1 q.2.1 q.2.2)
  let lo := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
  selectedGateRowSerializer count flag (catalystSwapCnot k hi lo)

theorem catalystSwapLinkRowSerializer_output (inner : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
    let l := physicalCatalystSwapLinks place old oldInj bound ((graphKeyLimitQuery bound).eval t 0) inner
    (catalystSwapLinkRowSerializer inner bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate (l.gates.map GateCode.encode)) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let count := catalystSwapCount bound
  let k := count.outputDegree
  let q := catalystSwapFields bound k
  let flag := catalystSwapAdmitted inner k bound q.1 q.2.1 q.2.2
  let partner := catalystSwapPartner k bound q.1 q.2.1 q.2.2
  let hi := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1 partner
  let lo := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
  let gate (p : CatalystSwapSite c) := GateCode.encode (catalystSwapLink place p)
  let site := catalystSwapAtKey old bound inner
  let codes (i : Fin (count.eval t 0)) := ((site i.val).map gate).toList
  have room (i : Fin (count.eval t 0)) : i.val < (t.length+2)^k := i.isLt.trans (count.eval_lt t 0)
  have pick (i : Fin (count.eval t 0)) : flag.eval t i.val = (decide (codes i ≠ [])).toNat := by
    obtain ⟨e,m,u⟩ := catalystSwapFields_eval bound k t i.val (room i)
    change (catalystSwapAdmitted inner k bound q.1 q.2.1 q.2.2).eval t i.val = _
    rw [catalystSwapAdmitted_eval inner k bound q.1 q.2.1 q.2.2 c name inj cuts table hd hro bounded i.val (room i),
      e,m,u]
    change (site i.val).isSome.toNat = _
    unfold codes
    cases site i.val <;> rfl
  have one (i : Fin (count.eval t 0)) : (codes i).length ≤ 1 := by unfold codes; cases site i.val <;> simp
  have exactAt (i : Fin (count.eval t 0)) (nonempty : codes i ≠ []) :
      indexedOutput k (catalystSwapCnot k hi lo) t i.val = Input.ofList ((codes i).flatMap putGate) := by
    cases hit : site i.val with
    | none => exact (nonempty (by simp [codes,hit])).elim
    | some p =>
      have chosen : ((catalystSiteAtKey old (i.val/(catalystSwapRadix bound)^2)).bind fun a =>
        if catalystSwapInner a = inner then
          catalystSwapAt a (i.val/catalystSwapRadix bound%catalystSwapRadix bound) (i.val%catalystSwapRadix bound)
          else none) = some p := hit
      obtain ⟨a,atKey,atSwap⟩ := Option.bind_eq_some_iff.mp chosen
      split at atSwap <;> try contradiction
      obtain ⟨loc,mask,lower⟩ := catalystSwapAt_decode a _ _ p atSwap
      obtain ⟨ei,mi,ui⟩ := catalystSwapFields_eval bound k t i.val (room i)
      have key : q.1.eval t i.val = catalystSiteKey old p.1 := by
        rw [ei,loc]
        exact ((catalystSiteAtKey_eq_some old oldInj _ a).mp atKey).symm
      have maskCode : q.2.1.eval t i.val = subsetName p.2.1 := mi.trans mask.symm
      have lowCode : q.2.2.eval t i.val = p.2.2.val.val := ui.trans lower.symm
      let S := p.2.1
      let u := p.2.2.val
      let K := Popout.catReg (catalystSiteArity_pos p.1) S
      have highCode : partner.eval t i.val = (K.A u).val :=
        catalystSwapPartner_eval k bound q.1 q.2.1 q.2.2 c name cuts hd hro bounded p.1 S u
          t i.val rfl (room i) key maskCode lowCode
      have aLo : lo.eval t i.val = (place (catalystSwapRes p false)).val :=
        rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact
          i.val (room i) p.1 S u key maskCode lowCode
      have aHi : hi.eval t i.val = (place (catalystSwapRes p true)).val :=
        rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 partner
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact
          i.val (room i) p.1 S (K.A u) key maskCode highCode
      rw [catalystSwapCnot_output _ _ _ _ _ (room i),aLo,aHi]
      simp only [codes,hit,Option.map_some,Option.toList_some,List.flatMap_singleton,gate,catalystSwapLink,GateCode.encode]
  change (selectedGateRowSerializer count flag (catalystSwapCnot k hi lo)).output t = _
  rw [selectedGateRowSerializer_output count flag (catalystSwapCnot k hi lo) t codes pick one exactAt]
  congr 2
  let cap := (graphKeyLimitQuery bound).eval t 0
  have size : count.eval t 0 = cap*(catalystSwapRadix bound)^2 := catalystSwapCount_eval bound t 0
  have indices : (List.finRange (count.eval t 0)).map Fin.val = List.range (count.eval t 0) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast]
  let piece (i : ℕ) := ((site i).map gate).toList
  have reindex : ((List.finRange (count.eval t 0)).flatMap fun i => piece i.val) =
      (((List.finRange (count.eval t 0)).map Fin.val).flatMap piece) := by
    rw [List.flatMap_map]
  change ((List.finRange (count.eval t 0)).flatMap fun i => piece i.val) =
    ((catalystSwapRoster old bound cap inner).map (catalystSwapLink place)).map GateCode.encode
  rw [reindex,indices,size,List.map_map,catalystSwapRoster,List.map_filterMap,List.filterMap_eq_flatMap_toList]
  rfl

theorem catalystSwapLinkRowSerializer_workspace (inner : Bool) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (catalystSwapLinkRowSerializer inner bound banks oldWidth retiredWidth).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(catalystSwapLinkRowSerializer inner bound banks oldWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
