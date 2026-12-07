module

public import DepthReduction.Uniform.TerminalMergePrepSwapInnerControl
public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystAction
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleBank

/-! # Emit the cubic monomial of each selected inner-swap control -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries
  Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def innerControlBit (n : ℕ) (second : Bool) : Fin (n+2) :=
  ⟨second.toNat,(Bool.toNat_le second).trans_lt (by omega)⟩

/-- Keep each control occurrence even when the same control appears at
other swap sites. The link-first difference bit is the low endpoint. -/
def innerSwapTerm {c : ActiveChain} (p : CatalystSwapSite c) (second : Bool) : Option (List (Res c)) :=
  match p with
  | ⟨⟨J,.inr (.inr z)⟩,S,u⟩ =>
    let P := pairData c J.val
    if innerControlBit (P.tOf z) second ∈ S.val then
      some [catalystSwapRes ⟨⟨J,.inr (.inr z)⟩,S,u⟩ false,
        .inl ⟨J,P.innerCtlRes (P.tauOf z,second)⟩,catalystSwapRes ⟨⟨J,.inr (.inr z)⟩,S,u⟩ true]
    else none
  | _ => none

def innerSwapTerms {c : ActiveChain} (p : CatalystSwapSite c) : Poly (Res c) :=
  ([false,true] : List Bool).filterMap (innerSwapTerm p)

def manuscriptInnerSwapBank (c : ActiveChain) : Poly (Res c) :=
  (List.finRange (nPairs c)).flatMap fun J : Fin (nPairs c) =>
    let P := pairData c J.val
    ((Finset.univ : Finset P.InnerPair).toList).flatMap fun d =>
      (P.innerControls d).map (fun q =>
        [.inl ⟨J,P.innerLo d⟩,.inl ⟨J,P.innerCtlRes q⟩,.inl ⟨J,P.innerHi d⟩])

theorem innerSwapTerms_manuscript {c : ActiveChain} (J : Fin (nPairs c)) (d : (pairData c J).InnerPair) :
    innerSwapTerms (innerCatalystSwap J d) =
      ((pairData c J).innerControls d).map (fun q =>
        [.inl ⟨J,(pairData c J).innerLo d⟩,.inl ⟨J,(pairData c J).innerCtlRes q⟩,.inl ⟨J,(pairData c J).innerHi d⟩]) := by
  rcases d with ⟨z,S,u⟩
  have b0 : innerControlBit ((pairData c J).tOf z) false = (0 : Fin ((pairData c J).tOf z+2)) := rfl
  have b1 : innerControlBit ((pairData c J).tOf z) true = (1 : Fin ((pairData c J).tOf z+2)) := rfl
  by_cases a : (0 : Fin ((pairData c J).tOf z+2)) ∈ S.val <;>
    by_cases b : (1 : Fin ((pairData c J).tOf z+2)) ∈ S.val <;>
    simp [innerSwapTerms,innerSwapTerm,innerCatalystSwap,innerControls,b0,b1,a,b] <;> exact ⟨rfl,rfl⟩

theorem innerSwapRosterTerms_perm {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (bounded : DegreeLE c bound) (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) :
    ((catalystSwapRoster old bound cap true).flatMap innerSwapTerms).Perm (manuscriptInnerSwapBank c) := by
  apply ((catalystSwapRoster_perm old inj bound cap bounded true covers).flatMap (fun x _ => List.Perm.refl _)).trans
  apply List.Perm.of_eq
  unfold manuscriptSwapSites manuscriptInnerSwapBank
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro J _
  rw [manuscriptSwapSitesAt,ite_eq_left rfl,List.flatMap_map]
  apply List.flatMap_congr
  intro d _
  exact innerSwapTerms_manuscript J d

def innerSwapWriteCount (bound : ℕ) : Query := .arithAt .mul (catalystSwapCount bound) (smallQuery 2)

private def innerSwapAddress (k : ℕ) : Query := .arithAt .div (positionQuery k) (smallQuery 2)
private def innerSwapBit (k : ℕ) : Query := .arithAt .mod (positionQuery k) (smallQuery 2)

private def innerSwapWriteFields (bound k : ℕ) : Query × Query × Query :=
  let q := catalystSwapFields bound k
  let i := innerSwapAddress k
  (.reindex q.1 i,.reindex q.2.1 i,.reindex q.2.2 i)

private theorem innerSwapWriteFields_eval (bound k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    let q := innerSwapWriteFields bound k
    let r := catalystSwapRadix bound
    let j := i/2
    q.1.eval t i = j/r^2 ∧ q.2.1.eval t i = j/r%r ∧ q.2.2.eval t i = j%r := by
  have addr : (innerSwapAddress k).eval t i = i/2 := by
    simp only [innerSwapAddress,Query.eval,Arith.eval,positionQuery_eval _ _ _ room,smallQuery_eval]
  have fit : i/2 < (t.length+2)^k := (Nat.div_le_self i 2).trans_lt room
  simpa only [innerSwapWriteFields,Query.eval,addr] using catalystSwapFields_eval bound k t (i/2) fit

private theorem innerSwapBit_eval (k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    (innerSwapBit k).eval t i = i%2 := by
  simp only [innerSwapBit,Query.eval,Arith.eval,positionQuery_eval _ _ _ room,smallQuery_eval]

/-- Three numbered literals per source control occurrence. Inactive slots
have arity zero and the existing candidate serializer omits them. -/
private def innerSwapWriteCandidate (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : TermQuery :=
  let k := (innerSwapWriteCount bound).outputDegree
  let q := innerSwapWriteFields bound k
  let bit := innerSwapBit k
  let flag := andQuery (catalystSwapAdmitted true k bound q.1 q.2.1 q.2.2) (maskBitQuery 1 q.2.1 bit)
  let lo := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
  let hi := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1
    (catalystSwapPartner k bound q.1 q.2.1 q.2.2)
  let ctl := chooseQuery bit (rawInnerSwapBellControl true k bound banks oldWidth retiredWidth q.1)
    (rawInnerSwapBellControl false k bound banks oldWidth retiredWidth q.1)
  ⟨chooseQuery flag (smallQuery 3) (smallQuery 0),fun i =>
    if i.val = 0 then lo else if i.val = 1 then ctl else hi⟩

@[no_expose] def innerSwapWriteBankEmitter (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  candidateBankSerializer (innerSwapWriteCount bound) (innerSwapWriteCandidate bound banks oldWidth retiredWidth)

def innerSwapWriteSpec {c : ActiveChain} (old : c.Register → ℕ) (bound i : ℕ) : Option (List (Res c)) :=
  (catalystSwapAtKey old bound true (i/2)).bind fun p => innerSwapTerm p (decide (i%2 = 1))

private theorem innerSwapWriteCandidate_matches (bound : ℕ) (banks : Transducer)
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
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^(innerSwapWriteCount bound).outputDegree) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)).toEmbedding
    (innerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
      (innerSwapWriteSpec old bound i) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun w => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let k := (innerSwapWriteCount bound).outputDegree
  let q := innerSwapWriteFields bound k
  let bit := innerSwapBit k
  let flag := andQuery (catalystSwapAdmitted true k bound q.1 q.2.1 q.2.2) (maskBitQuery 1 q.2.1 bit)
  let second : Bool := decide (i%2 = 1)
  have bitVal : bit.eval t i = second.toNat := by
    rw [innerSwapBit_eval k t i room]
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with z | o
    · simp [second,z]
    · simp [second,o]
  obtain ⟨eqSite,eqMask,eqCoord⟩ := innerSwapWriteFields_eval bound k t i room
  have admitted : (catalystSwapAdmitted true k bound q.1 q.2.1 q.2.2).eval t i =
      (catalystSwapAtKey old bound true (i/2)).isSome.toNat := by
    rw [catalystSwapAdmitted_eval true k bound q.1 q.2.1 q.2.2 c name inj cuts table hd hro bounded i room,
      eqSite,eqMask,eqCoord]
    rfl
  change (innerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
    ((catalystSwapAtKey old bound true (i/2)).bind fun p => innerSwapTerm p second)
  cases selected : catalystSwapAtKey old bound true (i/2) with
  | none =>
    have zero : flag.eval t i = false.toNat := by simp [flag,andQuery,Query.eval,Arith.eval,admitted,selected]
    change (chooseQuery flag (smallQuery 3) (smallQuery 0)).eval t i = 0
    rw [chooseQuery_eval _ _ _ _ _ (zero ▸ Bool.toNat_le _),zero]
    exact smallQuery_eval _ _ _
  | some p =>
    let r := catalystSwapRadix bound
    let j := i/2
    have read : ((catalystSiteAtKey old (j/r^2)).bind fun a =>
        if catalystSwapInner a = true then catalystSwapAt a (j/r%r) (j%r) else none) = some p := selected
    obtain ⟨a,found,swap⟩ := Option.bind_eq_some_iff.mp read
    split at swap <;> try contradiction
    rename_i side
    obtain ⟨loc,mask,lower⟩ := catalystSwapAt_decode a _ _ p swap
    have mode : catalystSwapInner p.1 = true := loc ▸ side
    have key : q.1.eval t i = catalystSiteKey old p.1 := by
      rw [eqSite,loc]
      exact ((catalystSiteAtKey_eq_some old oldInj (j/r^2) a).mp found).symm
    have maskCode : q.2.1.eval t i = subsetName p.2.1 := eqMask.trans mask.symm
    have lowCode : q.2.2.eval t i = p.2.2.val.val := eqCoord.trans lower.symm
    rcases p with ⟨⟨J,m | m | z⟩,S,u⟩ <;> try contradiction
    let P := pairData c J.val
    let K := Popout.catReg (P.catArity_pos (.inr (.inr z))) S
    let w : CatalystSwapSite c := ⟨⟨J,.inr (.inr z)⟩,S,u⟩
    let pbit := innerControlBit (P.tOf z) second
    have bitMatch : (maskBitQuery 1 q.2.1 bit).eval t i = (decide (pbit ∈ S.val)).toNat :=
      maskBitQuery_subset_eval 1 q.2.1 bit t i S pbit maskCode bitVal (Bool.toNat_le second)
    have flagValue : flag.eval t i = (decide (pbit ∈ S.val)).toNat := by
      have yes : (catalystSwapAdmitted true k bound q.1 q.2.1 q.2.2).eval t i = true.toNat := by
        rw [admitted,selected]; rfl
      rw [show flag.eval t i = _ from andQuery_eval yes bitMatch]
      rfl
    have nValue := chooseQuery_eval t i flag (smallQuery 3) (smallQuery 0) (flagValue ▸ Bool.toNat_le _)
    change (innerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
      (innerSwapTerm w second)
    by_cases active : pbit ∈ S.val
    · have yes : innerSwapTerm w second = some
          [catalystSwapRes w false,.inl ⟨J,P.innerCtlRes (P.tauOf z,second)⟩,catalystSwapRes w true] := by
        unfold innerSwapTerm
        exact ite_eq_left active
      rw [yes]
      refine ⟨by simp,by simp,?_,?_⟩
      · change (chooseQuery flag (smallQuery 3) (smallQuery 0)).eval t i = 3
        rw [nValue,flagValue,decide_eq_true active]
        exact smallQuery_eval _ _ _
      · intro col x ht
        have lo := rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room w.1 S u.val
          key maskCode lowCode
        let partner := catalystSwapPartner k bound q.1 q.2.1 q.2.2
        have highCode : partner.eval t i = (K.A u.val).val :=
          catalystSwapPartner_eval k bound q.1 q.2.1 q.2.2 c name cuts hd hro bounded w.1 S u.val
            t i rfl room key maskCode lowCode
        have hi := rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 partner
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room w.1 S
          (K.A u.val) key maskCode highCode
        have ctl (b : Bool) := rawInnerSwapBellControl_eval b k bound banks oldWidth retiredWidth q.1
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room J z key
        fin_cases col <;> simp at ht
        · rw [← ht]
          exact lo
        · rw [← ht]
          change (chooseQuery bit (rawInnerSwapBellControl true k bound banks oldWidth retiredWidth q.1)
            (rawInnerSwapBellControl false k bound banks oldWidth retiredWidth q.1)).eval t i = _
          rw [chooseQuery_eval _ _ _ _ _ (bitVal ▸ Bool.toNat_le _),bitVal]
          cases second
          · exact ctl false
          · exact ctl true
        · rw [← ht]
          exact hi
    · have no : innerSwapTerm w second = none := by unfold innerSwapTerm; exact ite_eq_right active
      rw [no]
      change (chooseQuery flag (smallQuery 3) (smallQuery 0)).eval t i = 0
      rw [nValue,flagValue,decide_eq_false active]
      exact smallQuery_eval _ _ _

private theorem innerSwapRange (n : ℕ) :
    List.range (n*2) = (List.range n).flatMap (fun j => [j*2,j*2+1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]
    rfl

private theorem innerSwapWriteSpec_bank {c : ActiveChain} (old : c.Register → ℕ) (bound cap : ℕ) :
    ((List.range ((cap*(catalystSwapRadix bound)^2)*2)).filterMap (innerSwapWriteSpec old bound)) =
      (catalystSwapRoster old bound cap true).flatMap innerSwapTerms := by
  rw [innerSwapRange,List.filterMap_flatMap,catalystSwapRoster,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  have div0 : j*2/2 = j := by omega
  have div1 : (j*2+1)/2 = j := by omega
  have mod0 : j*2%2 = 0 := by omega
  have mod1 : (j*2+1)%2 = 1 := by omega
  simp only [innerSwapWriteSpec,List.filterMap_cons,div0,div1,mod0,mod1,decide_true,show decide ((0 : ℕ) = 1) = false from rfl]
  cases catalystSwapAtKey old bound true j with
  | none => rfl
  | some p => rw [Option.toList_some,List.flatMap_singleton]; rfl

/-- The raw tape emits exactly the cubic bank of the manuscript's inner
controlled write, with one occurrence for each selected Bell control. -/
theorem innerSwapWriteBankEmitter_output (bound : ℕ) (banks : Transducer)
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
    let old := fun w : s.chain.Register => name w.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)).toEmbedding
    ∃ cubic : Poly (Res s.chain), cubic.Perm (manuscriptInnerSwapBank s.chain) ∧
      (innerSwapWriteBankEmitter bound banks oldWidth retiredWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ place)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun w => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let cap := (graphKeyLimitQuery bound).eval t 0
  let n := (cap*(catalystSwapRadix bound)^2)*2
  have size : (innerSwapWriteCount bound).eval t 0 = n := by
    change (catalystSwapCount bound).eval t 0 * (smallQuery 2).eval t 0 = _
    rw [catalystSwapCount_eval,smallQuery_eval]
  let cubic := (catalystSwapRoster old bound cap true).flatMap innerSwapTerms
  refine ⟨cubic,innerSwapRosterTerms_perm old oldInj bound cap bounded (fun a =>
    graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a)),?_⟩
  have out := candidateBankSerializer_output (innerSwapWriteCount bound)
    (innerSwapWriteCandidate bound banks oldWidth retiredWidth) t n
      (innerSwapWriteSpec old bound) (Fin.val ∘ place) size
      (fun i hi => innerSwapWriteCandidate_matches bound banks oldWidth retiredWidth s name inj cuts table hd hro
        bounded h rows order bankExact oldExact retExact i ((size ▸ hi).trans ((innerSwapWriteCount bound).eval_lt t 0)))
  rw [show (List.range n).filterMap (innerSwapWriteSpec old bound) = cubic from innerSwapWriteSpec_bank old bound cap] at out
  exact out

theorem innerSwapWriteBankEmitter_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (innerSwapWriteBankEmitter bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(innerSwapWriteBankEmitter bound banks oldWidth retiredWidth).workspaceBits_le⟩

/-- Use the checked factor-bank machine on the same input tape. No supplied
bank or position table is part of this emitter. -/
@[no_expose] def rawInnerSwapWriteBankEmitter (bound : ℕ) (oldWidth : Query) : Transducer :=
  innerSwapWriteBankEmitter bound (rawExteriorBanks bound) oldWidth retiredWidthQuery

theorem rawInnerSwapWriteBankEmitter_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun w : s.chain.Register => name w.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h)
      old (inj.comp Subtype.val_injective)).toEmbedding
    ∃ cubic : Poly (Res s.chain), cubic.Perm (manuscriptInnerSwapBank s.chain) ∧
      (rawInnerSwapWriteBankEmitter bound oldWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ place)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let old : c.Register → ℕ := fun w => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  exact innerSwapWriteBankEmitter_output bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro bounded
    h rows (factorExpandedBanks_perm h) bankExact oldExact (retiredWidthQuery_eval c name inj cuts table)

theorem rawInnerSwapWriteBankEmitter_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawInnerSwapWriteBankEmitter bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawInnerSwapWriteBankEmitter bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
