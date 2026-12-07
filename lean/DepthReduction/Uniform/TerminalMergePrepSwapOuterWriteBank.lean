module

public import DepthReduction.Uniform.TerminalMergePrepSwapOuterControl
public import DepthReduction.Uniform.TerminalMergePrepSwapOuterWriteTerms

/-! # Emit the cubic monomial of each selected outer-swap control -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries
  Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def outerSwapWriteCount (bound : ℕ) : Query := .arithAt .mul (catalystSwapCount bound) (smallQuery (max bound 5))

private def outerSwapAddress (bound k : ℕ) : Query := .arithAt .div (positionQuery k) (smallQuery (max bound 5))
private def outerSwapBit (bound k : ℕ) : Query := .arithAt .mod (positionQuery k) (smallQuery (max bound 5))

private def outerSwapWriteFields (bound k : ℕ) : Query × Query × Query :=
  let q := catalystSwapFields bound k
  let i := outerSwapAddress bound k
  (.reindex q.1 i,.reindex q.2.1 i,.reindex q.2.2 i)

private theorem outerSwapWriteFields_eval (bound k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    let q := outerSwapWriteFields bound k
    let r := catalystSwapRadix bound
    let j := i/max bound 5
    q.1.eval t i = j/r^2 ∧ q.2.1.eval t i = j/r%r ∧ q.2.2.eval t i = j%r := by
  have addr : (outerSwapAddress bound k).eval t i = i/max bound 5 := by
    simp only [outerSwapAddress,Query.eval,Arith.eval,positionQuery_eval _ _ _ room,smallQuery_eval]
  have fit : i/max bound 5 < (t.length+2)^k := (Nat.div_le_self i (max bound 5)).trans_lt room
  simpa only [outerSwapWriteFields,Query.eval,addr] using catalystSwapFields_eval bound k t (i/max bound 5) fit

private theorem outerSwapBit_eval (bound k : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    (outerSwapBit bound k).eval t i = i%max bound 5 := by
  simp only [outerSwapBit,Query.eval,Arith.eval,positionQuery_eval _ _ _ room,smallQuery_eval]

private def outerSwapControlQuery (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site bit : Query) : Query :=
  chooseQuery (eqQuery (outerSwapControlFields site).2.2 (smallQuery 6))
    (rawOuterRightControl k banks oldWidth retiredWidth site bit)
    (rawOuterLeftControl k bound banks oldWidth retiredWidth site bit)

/-- Three numbered literals per source control occurrence. Inactive slots
have arity zero and the existing candidate serializer omits them. -/
private def outerSwapWriteCandidate (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : TermQuery :=
  let k := (outerSwapWriteCount bound).outputDegree
  let q := outerSwapWriteFields bound k
  let bit := outerSwapBit bound k
  let flag := andQuery (catalystSwapAdmitted false k bound q.1 q.2.1 q.2.2) (maskBitQuery (max bound 5) q.2.1 bit)
  let lo := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
  let hi := rawCanonicalDataAddress k bound banks oldWidth retiredWidth q.1 q.2.1
    (catalystSwapPartner k bound q.1 q.2.1 q.2.2)
  let ctl := outerSwapControlQuery k bound banks oldWidth retiredWidth q.1 bit
  ⟨chooseQuery flag (smallQuery 3) (smallQuery 0),fun i =>
    if i.val = 0 then lo else if i.val = 1 then ctl else hi⟩

@[no_expose] def outerSwapWriteBankEmitter (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  candidateBankSerializer (outerSwapWriteCount bound) (outerSwapWriteCandidate bound banks oldWidth retiredWidth)

def outerSwapWriteSpec {c : ActiveChain} (old : c.Register → ℕ) (bound i : ℕ) : Option (List (Res c)) :=
  (catalystSwapAtKey old bound false (i/max bound 5)).bind fun p => outerSwapTerm p (i%max bound 5)

private theorem outerSwapControlQuery_eval (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth site bit : Query)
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
    (a : CatalystSite s.chain) (p : Fin (catalystSiteArity a))
    (key : site.eval (mergeTape cuts (encodedBanks s.chain name)) i =
      catalystSiteKey (fun w : s.chain.Register => name w.val) a)
    (bitVal : bit.eval (mergeTape cuts (encodedBanks s.chain name)) i = p.val)
    (outer : catalystSwapInner a = false) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old
      (inj.comp Subtype.val_injective)).toEmbedding
    ∃ ctl, outerSwapControl a p = some ctl ∧
      (outerSwapControlQuery k bound banks oldWidth retiredWidth site bit).eval t i = (place ctl).val := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun w => name w.val
  let flag := eqQuery (outerSwapControlFields site).2.2 (smallQuery 6)
  have pick (b : Bool) (value : flag.eval t i = b.toNat) :
      (outerSwapControlQuery k bound banks oldWidth retiredWidth site bit).eval t i =
        if b then (rawOuterRightControl k banks oldWidth retiredWidth site bit).eval t i
        else (rawOuterLeftControl k bound banks oldWidth retiredWidth site bit).eval t i := by
    unfold outerSwapControlQuery
    change (chooseQuery flag _ _).eval t i = _
    rw [chooseQuery_eval _ _ _ _ _ (value ▸ Bool.toNat_le _),value]
    cases b <;> rfl
  rcases a with ⟨J,m | m | z⟩
  · have zero : flag.eval t i = false.toNat := by
      rw [show flag.eval t i = (decide ((outerSwapControlFields site).2.2.eval t i = 6)).toNat from
        by rw [eqQuery_eval,smallQuery_eval]]
      rw [(outerSwapControlFields_left site old J m t i key).2.2]
      rfl
    refine ⟨_,rfl,?_⟩
    rw [pick false zero]
    exact rawOuterLeftControl_eval k bound banks oldWidth retiredWidth site bit s name inj cuts table hd hro
      bounded h rows order bankExact oldExact retExact i room J m p key bitVal
  · have one : flag.eval t i = true.toNat := by
      rw [show flag.eval t i = (decide ((outerSwapControlFields site).2.2.eval t i = 6)).toNat from
        by rw [eqQuery_eval,smallQuery_eval]]
      rw [(outerSwapControlFields_right site old J m t i key).2.2]
      rfl
    refine ⟨_,rfl,?_⟩
    rw [pick true one]
    exact rawOuterRightControl_eval k banks oldWidth retiredWidth site bit s name inj cuts table hd hro
      h rows order bankExact oldExact retExact i room J m p key bitVal
  · contradiction

private theorem outerSwapWriteCandidate_matches (bound : ℕ) (banks : Transducer)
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
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^(outerSwapWriteCount bound).outputDegree) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)).toEmbedding
    (outerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
      (outerSwapWriteSpec old bound i) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun w => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let k := (outerSwapWriteCount bound).outputDegree
  let q := outerSwapWriteFields bound k
  let bit := outerSwapBit bound k
  let flag := andQuery (catalystSwapAdmitted false k bound q.1 q.2.1 q.2.2)
    (maskBitQuery (max bound 5) q.2.1 bit)
  let j := i/max bound 5
  let b := i%max bound 5
  have bitVal : bit.eval t i = b := outerSwapBit_eval bound k t i room
  have fit : b < max bound 5 := Nat.mod_lt _ (by omega)
  obtain ⟨eqSite,eqMask,eqCoord⟩ := outerSwapWriteFields_eval bound k t i room
  have admitted : (catalystSwapAdmitted false k bound q.1 q.2.1 q.2.2).eval t i =
      (catalystSwapAtKey old bound false j).isSome.toNat := by
    rw [catalystSwapAdmitted_eval false k bound q.1 q.2.1 q.2.2 c name inj cuts table hd hro bounded i room,
      eqSite,eqMask,eqCoord]
    rfl
  have empty (zero : flag.eval t i = 0) :
      (outerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place) none := by
    change (chooseQuery flag (smallQuery 3) (smallQuery 0)).eval t i = 0
    rw [chooseQuery_eval _ _ _ _ _ (zero ▸ by decide),zero]
    exact smallQuery_eval _ _ _
  change (outerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
    ((catalystSwapAtKey old bound false j).bind fun p => outerSwapTerm p b)
  cases selected : catalystSwapAtKey old bound false j with
  | none => exact empty (by simp [flag,andQuery,Query.eval,Arith.eval,admitted,selected])
  | some w =>
    let r := catalystSwapRadix bound
    have read : ((catalystSiteAtKey old (j/r^2)).bind fun a =>
        if catalystSwapInner a = false then catalystSwapAt a (j/r%r) (j%r) else none) = some w := selected
    obtain ⟨a,found,swap⟩ := Option.bind_eq_some_iff.mp read
    split at swap <;> try contradiction
    rename_i side
    obtain ⟨loc,mask,lower⟩ := catalystSwapAt_decode a _ _ w swap
    have mode : catalystSwapInner w.1 = false := loc ▸ side
    have key : q.1.eval t i = catalystSiteKey old w.1 := by
      rw [eqSite,loc]
      exact ((catalystSiteAtKey_eq_some old oldInj (j/r^2) a).mp found).symm
    have maskCode : q.2.1.eval t i = subsetName w.2.1 := eqMask.trans mask.symm
    have lowCode : q.2.2.eval t i = w.2.2.val.val := eqCoord.trans lower.symm
    have yes : (catalystSwapAdmitted false k bound q.1 q.2.1 q.2.2).eval t i = true.toNat := by
      rw [admitted,selected]; rfl
    let S := w.2.1
    let u := w.2.2
    change (outerSwapWriteCandidate bound banks oldWidth retiredWidth).Matches t i (Fin.val ∘ place)
      (outerSwapTerm w b)
    by_cases inside : b < catalystSiteArity w.1
    · let pos : Fin (catalystSiteArity w.1) := ⟨b,inside⟩
      have bitMatch : (maskBitQuery (max bound 5) q.2.1 bit).eval t i = (decide (pos ∈ S.val)).toNat :=
        maskBitQuery_subset_eval (max bound 5) q.2.1 bit t i S pos maskCode bitVal fit.le
      have flagValue : flag.eval t i = (decide (pos ∈ S.val)).toNat := by
        rw [show flag.eval t i = _ from andQuery_eval yes bitMatch]
        rfl
      by_cases active : pos ∈ S.val
      · obtain ⟨ctl,ctlSome,ctlVal⟩ := outerSwapControlQuery_eval k bound banks oldWidth retiredWidth q.1 bit
          s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room w.1 pos
          key bitVal mode
        have selectPos : selectedOuterBit S b = some pos := (selectedOuterBit_eq_some S b pos).mpr ⟨rfl,active⟩
        have value : outerSwapTerm w b = some [catalystSwapRes w false,ctl,catalystSwapRes w true] := by
          unfold outerSwapTerm
          rw [show selectedOuterBit w.2.1 b = some pos from selectPos]
          change Option.map _ (outerSwapControl w.1 pos) = _
          rw [ctlSome]; rfl
        rw [value]
        refine ⟨by simp,by simp,?_,?_⟩
        · change (chooseQuery flag (smallQuery 3) (smallQuery 0)).eval t i = 3
          rw [chooseQuery_eval _ _ _ _ _ (flagValue ▸ Bool.toNat_le _),flagValue,decide_eq_true active]
          exact smallQuery_eval _ _ _
        · intro col x ht
          have lo := rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 q.2.2
            s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room w.1 S u.val
            key maskCode lowCode
          let partner := catalystSwapPartner k bound q.1 q.2.1 q.2.2
          have highCode : partner.eval t i = ((Popout.catReg (catalystSiteArity_pos w.1) S).A u.val).val :=
            catalystSwapPartner_eval k bound q.1 q.2.1 q.2.2 c name cuts hd hro bounded w.1 S u.val
              t i rfl room key maskCode lowCode
          have hi := rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth q.1 q.2.1 partner
            s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact i room w.1 S
            ((Popout.catReg (catalystSiteArity_pos w.1) S).A u.val) key maskCode highCode
          fin_cases col <;> simp at ht
          · rw [← ht]; exact lo
          · rw [← ht]; exact ctlVal
          · rw [← ht]; exact hi
      · have no : outerSwapTerm w b = none := by
          unfold outerSwapTerm
          change (selectedOuterBit S b).bind _ = none
          rw [selectedOuterBit,dite_eq_left inside,ite_eq_right active]
          rfl
        rw [no]
        exact empty (by rw [flagValue,decide_eq_false active]; rfl)
    · have off : (subsetName S).testBit b = false := Nat.testBit_lt_two_pow
        ((subsetName_lt S).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
      have bitMatch : (maskBitQuery (max bound 5) q.2.1 bit).eval t i = false.toNat := by
        rw [maskBitQuery_eval _ _ _ _ _ (bitVal.symm ▸ fit.le),maskCode,bitVal,off]
      have no : outerSwapTerm w b = none := by
        unfold outerSwapTerm
        change (selectedOuterBit S b).bind _ = none
        rw [selectedOuterBit,dite_eq_right inside]
        rfl
      rw [no]
      exact empty (andQuery_eval yes bitMatch)

private theorem outerSwapRange (n m : ℕ) :
    List.range (n*m) = (List.range n).flatMap (fun j => (List.range m).map fun b => j*m+b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]

private theorem outerSwapWriteSpec_bank {c : ActiveChain} (old : c.Register → ℕ) (bound cap : ℕ) :
    ((List.range ((cap*(catalystSwapRadix bound)^2)*max bound 5)).filterMap (outerSwapWriteSpec old bound)) =
      (catalystSwapRoster old bound cap false).flatMap (outerSwapTerms bound) := by
  rw [outerSwapRange,List.filterMap_flatMap,catalystSwapRoster,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  rw [List.filterMap_map]
  let m := max bound 5
  have pos : 0 < m := by omega
  have per (b : ℕ) (hb : b ∈ List.range m) :
      outerSwapWriteSpec old bound (j*m+b) =
        (catalystSwapAtKey old bound false j).bind (fun p => outerSwapTerm p b) := by
    have lt := List.mem_range.mp hb
    have div : (j*m+b)/m = j := by
      rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
    have mod : (j*m+b)%m = b := by
      rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
    unfold outerSwapWriteSpec
    change (catalystSwapAtKey old bound false ((j*m+b)/m)).bind _ = _
    rw [div,mod]
  change (List.range m).filterMap (fun b => outerSwapWriteSpec old bound (j*m+b)) = _
  rw [List.filterMap_congr per]
  cases catalystSwapAtKey old bound false j with
  | none => simp
  | some p => rw [Option.toList_some,List.flatMap_singleton]; rfl

/-- The raw tape emits exactly the cubic bank of the manuscript's outer
controlled write, with one occurrence for each selected occurrence. -/
theorem outerSwapWriteBankEmitter_output (bound : ℕ) (banks : Transducer)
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
    ∃ cubic : Poly (Res s.chain), cubic.Perm (manuscriptOuterSwapBank s.chain) ∧
      (outerSwapWriteBankEmitter bound banks oldWidth retiredWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ place)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun w => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let cap := (graphKeyLimitQuery bound).eval t 0
  let n := (cap*(catalystSwapRadix bound)^2)*max bound 5
  have size : (outerSwapWriteCount bound).eval t 0 = n := by
    change (catalystSwapCount bound).eval t 0 * (smallQuery (max bound 5)).eval t 0 = _
    rw [catalystSwapCount_eval,smallQuery_eval]
  let cubic := (catalystSwapRoster old bound cap false).flatMap (outerSwapTerms bound)
  refine ⟨cubic,outerSwapRosterTerms_perm old oldInj bound cap bounded (fun a =>
    graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a)),?_⟩
  have out := candidateBankSerializer_output (outerSwapWriteCount bound)
    (outerSwapWriteCandidate bound banks oldWidth retiredWidth) t n
      (outerSwapWriteSpec old bound) (Fin.val ∘ place) size
      (fun i hi => outerSwapWriteCandidate_matches bound banks oldWidth retiredWidth s name inj cuts table hd hro
        bounded h rows order bankExact oldExact retExact i ((size ▸ hi).trans ((outerSwapWriteCount bound).eval_lt t 0)))
  rw [show (List.range n).filterMap (outerSwapWriteSpec old bound) = cubic from outerSwapWriteSpec_bank old bound cap] at out
  exact out

theorem outerSwapWriteBankEmitter_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (outerSwapWriteBankEmitter bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(outerSwapWriteBankEmitter bound banks oldWidth retiredWidth).workspaceBits_le⟩

/-- Use the checked factor-bank machine on the same input tape. No supplied
bank or position table is part of this emitter. -/
@[no_expose] def rawOuterSwapWriteBankEmitter (bound : ℕ) (oldWidth : Query) : Transducer :=
  outerSwapWriteBankEmitter bound (rawExteriorBanks bound) oldWidth retiredWidthQuery

theorem rawOuterSwapWriteBankEmitter_output (bound : ℕ) (oldWidth : Query)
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
    ∃ cubic : Poly (Res s.chain), cubic.Perm (manuscriptOuterSwapBank s.chain) ∧
      (rawOuterSwapWriteBankEmitter bound oldWidth).output t =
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
  exact outerSwapWriteBankEmitter_output bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro bounded
    h rows (factorExpandedBanks_perm h) bankExact oldExact (retiredWidthQuery_eval c name inj cuts table)

theorem rawOuterSwapWriteBankEmitter_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawOuterSwapWriteBankEmitter bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawOuterSwapWriteBankEmitter bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
