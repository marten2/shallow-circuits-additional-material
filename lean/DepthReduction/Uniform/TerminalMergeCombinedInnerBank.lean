module

public import DepthReduction.Uniform.TerminalMergeCombinedInnerSource
public import DepthReduction.Uniform.TerminalMergeBankIndexed

/-! # The finite native inner-switch bank for one source factor

A native factor has one literal and thus three inner coordinates.
The selected masks are four through seven. The four even endpoints
and the two competing matchings give exactly 32 candidate slots.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

def chooseInnerTerm (flag : Query) (conj straight : BoundedTermQuery 3) : TermQuery :=
  ⟨chooseQuery flag conj.arity straight.arity,fun i =>
    if h : i.val < 3 then chooseQuery flag (conj.literal ⟨i.val,h⟩) (straight.literal ⟨i.val,h⟩)
    else smallQuery 0⟩

private theorem chooseInnerTerm_matches {α : Type} (flag : Query) (conj straight : BoundedTermQuery 3)
    (t : Input) (i : ℕ) (sym : α → ℕ) (conjugated : Bool) (record : Option (List α))
    (val : flag.eval t i = conjugated.toNat)
    (matchTerm : (if conjugated then conj else straight).Matches t i sym record) :
    (chooseInnerTerm flag conj straight).Matches t i sym record := by
  have fits : flag.eval t i ≤ 1 := val ▸ Bool.toNat_le _
  have evalField (a b : Query) : (chooseQuery flag a b).eval t i =
      (if conjugated then a else b).eval t i := by
    rw [chooseQuery_eval _ _ _ _ _ fits,val]
    cases conjugated <;> rfl
  have evalArity : (chooseInnerTerm flag conj straight).arity.eval t i =
      (if conjugated then conj else straight).arity.eval t i := by
    rw [chooseInnerTerm,evalField]
    cases conjugated <;> rfl
  cases record with
  | none =>
    change (chooseInnerTerm flag conj straight).arity.eval t i = 0
    exact evalArity.trans matchTerm
  | some xs =>
    obtain ⟨pos,cap,size,fields⟩ := matchTerm
    refine ⟨pos,cap.trans (by decide),evalArity.trans size,?_⟩
    intro ord x valAt
    have hit := (List.getElem?_eq_some_iff.mp valAt).1.trans_le cap
    change (if h : ord.val < 3 then chooseQuery flag (conj.literal ⟨ord.val,h⟩)
      (straight.literal ⟨ord.val,h⟩) else smallQuery 0).eval t i = _
    rw [dite_eq_left hit,evalField]
    cases conjugated <;> exact fields ⟨ord.val,hit⟩ x valAt

def nativeInnerBankCount : Query := smallQuery 32

def nativeInnerBankCandidate (degree bound ordinalDegree : ℕ)
    (pair mono outerSubset tau : Query) : TermQuery :=
  let bankDegree := degree+ordinalDegree
  let d := nativeInnerBankCount.outputDegree
  let req := packedRequest bankDegree d
  let s := packedOffset bankDegree d
  let mask := Query.arithAt .add (smallQuery 4) (.arithAt .div s (smallQuery 8))
  let u := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div s (smallQuery 2)) (smallQuery 4))
  let src := nativeInnerSourceFields degree bound ordinalDegree pair mono outerSubset tau (smallQuery 0) (smallQuery 0)
  let q := fun x : Query => Query.reindex x req
  let f : InnerBaseFields := ⟨q src.pair,q src.monomial,q src.outerSubset,q src.swap,q src.factor,
    mask,q src.modulus,u⟩
  let flag := Query.arithAt .mod s (smallQuery 2)
  chooseInnerTerm flag (nativeInnerRead true bound (bankDegree+d) f (smallQuery 0))
    (nativeInnerRead false bound (bankDegree+d) f (smallQuery 0))

def nativeInnerBankSerializer (degree bound ordinalDegree : ℕ)
    (pair mono outerSubset tau : Query) : Transducer :=
  indexedCandidateBank (degree+ordinalDegree) nativeInnerBankCount
    (nativeInnerBankCandidate degree bound ordinalDegree pair mono outerSubset tau)

theorem nativeFactor_arity {P : PairData} (x : P.InnerIdx) (h : nativeInnerLabel (P.litOf x) = true) :
    P.tOf x = 1 := by
  unfold tOf
  cases f : P.litOf x <;> simp [f,nativeInnerLabel,Lit.t] at h ⊢

def nativeGridSubset (P : PairData) (x : P.InnerIdx) (native : nativeInnerLabel (P.litOf x) = true)
    (s : Fin 32) : CatalystSplitting.Subsets (P.tOf x+2) :=
  subsetFromName _ (4+s.val/8) (by omega) (by
    rw [nativeFactor_arity x native]
    have := s.isLt
    norm_num
    omega)

def nativeGridEndpoint (P : PairData) (x : P.InnerIdx) (s : Fin 32) : ZMod (2^(P.tOf x+2)) :=
  ((2*(s.val/2%4)):ℕ)

def nativeGridSpec (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) (s : ℕ) : Option (List (Sym c)) :=
  if fit : s < 32 then
    have arity := nativeFactor_arity x native
    nativeInnerReadSpec (decide (s%2 = 1)) c J x
      (nativeGridSubset (pairData c J) x native ⟨s,fit⟩) ⟨0,by omega⟩
      (nativeGridEndpoint (pairData c J) x ⟨s,fit⟩)
  else none

set_option maxHeartbeats 900000 in
theorem nativeInnerBankSerializer_source (degree bound ordinalDegree : ℕ) (pair mono outerSubset tau : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true)
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) x.1 x.2.1 bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (fits : i.val < (t.length+2)^ordinalDegree)
    (rightArity : (pairData c J).k2 x.1 ≤ bound)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rank : (pairData c J).litOf x = (orderedFactors (pairData c J) x.1 x.2.1 bound)[i.val])
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (sVal : outerSubset.eval t r = subsetName x.2.1) (tVal : tau.eval t r = x.2.2.1.val.val) :
    indexedOutput (degree+ordinalDegree) (nativeInnerBankSerializer degree bound ordinalDegree pair mono outerSubset tau)
      t (addressOf t ordinalDegree r i.val) =
      Input.ofList (putBank (((List.range 32).filterMap (nativeGridSpec c J x native)).map
        (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let pos := addressOf t ordinalDegree r i.val
  let bankDegree := degree+ordinalDegree
  let d := nativeInnerBankCount.outputDegree
  let src := nativeInnerSourceFields degree bound ordinalDegree pair mono outerSubset tau (smallQuery 0) (smallQuery 0)
  let factor := rightFactorRead degree bound ordinalDegree pair mono outerSubset
  have atPos : pos < (t.length+2)^bankDegree := by
    simpa only [pos,bankDegree,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := degree) (request := r) fits
  have req : (packedRequest degree ordinalDegree).eval t pos = r :=
    (packedSplit_eval _ _ _ _ _ room fits).1
  have factorVal := rightFactorRead_eval degree bound ordinalDegree pair mono outerSubset c name inj cuts table hd hro
    J x.1 x.2.1 t r i raw room fits rightArity jVal mVal sVal
  dsimp only at factorVal
  rw [← rank] at factorVal
  have modVal : src.modulus.eval t pos = 2^((pairData c J).tOf x+2) :=
    innerModulusQuery_eval _ _ _ _ _ factorVal
  change indexedOutput bankDegree (indexedCandidateBank bankDegree nativeInnerBankCount
    (nativeInnerBankCandidate degree bound ordinalDegree pair mono outerSubset tau)) t pos = _
  apply indexedCandidateBank_output _ _ _ _ _ 32 atPos _ _ (smallQuery_eval 32 t pos)
  intro s sFit
  let ij := addressOf t d pos s
  have ss : s < (t.length+2)^d := sFit.trans
    (smallQuery_eval 32 t pos ▸ nativeInnerBankCount.eval_lt t pos)
  have addr : ij < (t.length+2)^(bankDegree+d) := by
    simpa only [ij,addressOf,Query.requestAddress,Nat.mod_eq_of_lt atPos] using
      Query.requestAddress_lt (degree := bankDegree) (request := pos) ss
  let rq := packedRequest bankDegree d
  let offset := packedOffset bankDegree d
  obtain ⟨rqVal,offVal⟩ := packedSplit_eval bankDegree d t pos s atPos ss
  let mask := Query.arithAt .add (smallQuery 4) (.arithAt .div offset (smallQuery 8))
  let eq := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div offset (smallQuery 2)) (smallQuery 4))
  let flag := Query.arithAt .mod offset (smallQuery 2)
  let q := fun x : Query => Query.reindex x rq
  let f : InnerBaseFields := ⟨q src.pair,q src.monomial,q src.outerSubset,q src.swap,q src.factor,
    mask,q src.modulus,eq⟩
  let S := nativeGridSubset (pairData c J) x native ⟨s,sFit⟩
  let u := nativeGridEndpoint (pairData c J) x ⟨s,sFit⟩
  have arity := nativeFactor_arity x native
  have pFit : 0 < (pairData c J).tOf x := by omega
  let p : Fin ((pairData c J).tOf x) := ⟨0,pFit⟩
  let conj := decide (s%2 = 1)
  have fVal : flag.eval t ij = conj.toNat := by
    change offset.eval t ij % (smallQuery 2).eval t ij = _
    rw [offVal,smallQuery_eval]
    by_cases bit : s%2 = 1
    · simp [conj,bit]
    · have z : s%2 = 0 := by omega
      simp [conj,z]
  have sel : f.innerSubset.eval t ij = subsetName S := by
    change (smallQuery 4).eval t ij + offset.eval t ij / (smallQuery 8).eval t ij =
      subsetName (subsetFromName _ (4+s/8) _ _)
    rw [smallQuery_eval,smallQuery_eval,offVal,subsetFromName_spec]
  have coord : f.endpoint.eval t ij = u.val := by
    change (smallQuery 2).eval t ij * (offset.eval t ij / (smallQuery 2).eval t ij % (smallQuery 4).eval t ij) =
      (((2*(s/2%4)):ℕ) : ZMod (2^((pairData c J).tOf x+2))).val
    simp only [smallQuery_eval,ZMod.val_natCast,arity]
    rw [show offset.eval t ij = s from offVal]
    change 2*(s/2%4) = (2*(s/2%4)) % 8
    exact (Nat.mod_eq_of_lt (by omega : 2*(s/2%4) < 8)).symm
  have qVal (x : Query) : (q x).eval t ij = x.eval t pos := by
    change x.eval t (rq.eval t ij) = _
    rw [rqVal]
  have srcVal (x : Query) : (Query.reindex x (packedRequest degree ordinalDegree)).eval t pos = x.eval t r := by
    change x.eval t ((packedRequest degree ordinalDegree).eval t pos) = _
    rw [req]
  have matchOne (a : Bool) := nativeInnerRead_matches a bound (bankDegree+d) c name inj cuts table hd hro
    J x S p u f (smallQuery 0) t ij raw addr leftArity
    ((qVal _).trans ((srcVal _).trans jVal)) ((qVal _).trans ((srcVal _).trans mVal))
    ((qVal _).trans ((srcVal _).trans sVal)) ((qVal _).trans ((srcVal _).trans tVal))
    ((qVal _).trans factorVal) sel ((qVal _).trans modVal) coord (smallQuery_eval 0 t ij)
  have cert : (if conj then nativeInnerRead true bound (bankDegree+d) f (smallQuery 0)
      else nativeInnerRead false bound (bankDegree+d) f (smallQuery 0)).Matches t ij
      (factorSymbolicName (fun a => name a.val)) (nativeGridSpec c J x native s) := by
    have spec : nativeGridSpec c J x native s = nativeInnerReadSpec conj c J x S p u := by
      rw [nativeGridSpec,dite_eq_left sFit]
    rw [spec]
    cases conj <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact matchOne _
  exact chooseInnerTerm_matches flag _ _ t ij _ conj _ fVal cert

abbrev NativeGridDescriptor (P : PairData) (x : P.InnerIdx) :=
  CatalystSplitting.Subsets (P.tOf x+2) × ZMod (2^(P.tOf x+2)) × Bool

def nativeGridDescriptor (P : PairData) (x : P.InnerIdx) (native : nativeInnerLabel (P.litOf x) = true)
    (i : Fin 32) : NativeGridDescriptor P x :=
  ⟨nativeGridSubset P x native i,nativeGridEndpoint P x i,decide (i.val%2 = 1)⟩

def nativeGridIndex {P : PairData} {x : P.InnerIdx} (a : NativeGridDescriptor P x) : ℕ :=
  (subsetName a.1-4)*8+(a.2.1.val/2)*2+a.2.2.toNat

private theorem nativeGridSubset_name (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (i : Fin 32) :
    subsetName (nativeGridSubset P x native i) = 4+i.val/8 :=
  subsetFromName_spec _ _ _ _

private theorem nativeGridEndpoint_val (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (i : Fin 32) :
    (nativeGridEndpoint P x i).val = 2*(i.val/2%4) := by
  rw [nativeGridEndpoint,ZMod.val_natCast,nativeFactor_arity x native]
  exact Nat.mod_eq_of_lt (by omega)

theorem nativeGridIndex_decode (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (i : Fin 32) :
    nativeGridIndex (P := P) (x := x) (nativeGridDescriptor P x native i) = i.val := by
  have bit : (decide (i.val%2 = 1)).toNat = i.val%2 := by
    by_cases h : i.val%2 = 1
    · simp [h]
    · have zero : i.val%2 = 0 := by omega
      simp [zero]
  change (subsetName (nativeGridSubset P x native i)-4)*8+
    ((nativeGridEndpoint P x i).val/2)*2+(decide (i.val%2 = 1)).toNat = i.val
  rw [nativeGridSubset_name,nativeGridEndpoint_val _ _ native,bit]
  omega

def nativeGridAdmitted {P : PairData} {x : P.InnerIdx} (p : Fin (P.tOf x))
    (a : NativeGridDescriptor P x) : Prop :=
  p.succ.succ ∈ a.1.val ∧ Popout.oddBit (Kernels.inner_hk _) a.2.1 = false

theorem nativeGridDescriptor_admitted (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (p : Fin (P.tOf x)) (i : Fin 32) :
    nativeGridAdmitted (P := P) (x := x) p (nativeGridDescriptor P x native i) := by
  have dp := nativeFactor_arity x native
  have p0 : p.val = 0 := by have := p.isLt; omega
  have maskBit : (4+i.val/8).testBit 2 = true := by
    have hi : i.val/8 < 4 := by have := i.isLt; omega
    interval_cases h : i.val/8 <;> decide
  have picked := testBit_subsetName (nativeGridSubset P x native i) p.succ.succ
  rw [nativeGridSubset_name,show p.succ.succ.val = 2 by simp [p0],maskBit] at picked
  have even : Popout.oddBit (Kernels.inner_hk _) (nativeGridEndpoint P x i) = false := by
    rw [oddBit_eq,nativeGridEndpoint_val _ _ native]
    simp
  exact ⟨of_decide_eq_true picked.symm,even⟩

theorem nativeGridDescriptor_complete (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (p : Fin (P.tOf x))
    (a : NativeGridDescriptor P x) (live : nativeGridAdmitted (P := P) (x := x) p a) :
    ∃ i : Fin 32, nativeGridDescriptor P x native i = a := by
  have deg := nativeFactor_arity x native
  have p0 : p.val = 0 := by have := p.isLt; omega
  have w1 : 4 ≤ subsetName a.1 := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (2^j.val)) live.1
    simpa only [subsetName,show p.succ.succ.val = 2 by simp [p0],show (2:ℕ)^2 = 4 by decide] using h
  have radix : 2^(P.tOf x+2) = 8 := by rw [deg]; rfl
  have w2 : subsetName a.1 < 8 := lt_of_lt_of_eq (subsetName_lt a.1) radix
  have u1 : a.2.1.val < 8 := lt_of_lt_of_eq a.2.1.val_lt radix
  have even := live.2
  rw [oddBit_eq,decide_eq_false_iff_not] at even
  have bit := Bool.toNat_le a.2.2
  let i : Fin 32 := ⟨nativeGridIndex (P := P) (x := x) a,by unfold nativeGridIndex; omega⟩
  refine ⟨i,?_⟩
  have nameS : subsetName (nativeGridSubset P x native i) = subsetName a.1 := by
    rw [nativeGridSubset_name]
    change 4+((subsetName a.1-4)*8+(a.2.1.val/2)*2+a.2.2.toNat)/8 = subsetName a.1
    omega
  have nameU : (nativeGridEndpoint P x i).val = a.2.1.val := by
    rw [nativeGridEndpoint_val _ _ native]
    change 2*(((subsetName a.1-4)*8+(a.2.1.val/2)*2+a.2.2.toNat)/2%4) = a.2.1.val
    omega
  have code : i.val%2 = a.2.2.toNat := by change ((subsetName a.1-4)*8+(a.2.1.val/2)*2+a.2.2.toNat)%2 = _; omega
  have flag : decide (i.val%2 = 1) = a.2.2 := by rw [code]; cases a.2.2 <;> rfl
  exact Prod.ext (subsetName_injective nameS) (Prod.ext (ZMod.val_injective _ nameU) flag)

theorem nativeGridDescriptors_perm (P : PairData) (x : P.InnerIdx)
    (native : nativeInnerLabel (P.litOf x) = true) (p : Fin (P.tOf x)) :
    ((List.finRange 32).map (nativeGridDescriptor P x native)).Perm
      ((Finset.univ : Finset (NativeGridDescriptor P x)).filter (nativeGridAdmitted (P := P) (x := x) p)).toList := by
  classical
  have inj : Function.Injective (nativeGridDescriptor P x native) := by
    intro i j eq
    apply Fin.ext
    have h := congrArg (nativeGridIndex (P := P) (x := x)) eq
    simpa only [nativeGridIndex_decode] using h
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 32).map inj) (Finset.nodup_toList _)).mpr
  intro a
  simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨i,rfl⟩
    exact nativeGridDescriptor_admitted P x native p i
  · exact nativeGridDescriptor_complete P x native p a

def nativeFactorReference (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) : List (List (Sym c)) :=
  let p : Fin ((pairData c J).tOf x) := ⟨0,by have := nativeFactor_arity x native; omega⟩
  ((Finset.univ : Finset (NativeGridDescriptor (pairData c J) x)).filter
    (nativeGridAdmitted (P := pairData c J) (x := x) p)).toList.filterMap fun a =>
      nativeInnerReadSpec a.2.2 c J x a.1 p a.2.1

theorem nativeGridSpec_perm_reference (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) :
    ((List.range 32).filterMap (nativeGridSpec c J x native)).Perm (nativeFactorReference c J x native) := by
  let P := pairData c J
  let p : Fin (P.tOf x) := ⟨0,by rw [nativeFactor_arity (P := P) x native]; decide⟩
  let write := fun a : NativeGridDescriptor P x => nativeInnerReadSpec a.2.2 c J x a.1 p a.2.1
  have chart := (nativeGridDescriptors_perm P x native p).filterMap write
  rw [List.filterMap_map] at chart
  have packed : (List.finRange 32).map Fin.val = List.range 32 := by
    apply List.ext_getElem (by simp)
    intro i a b
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast]
  have eq : nativeGridSpec c J x native ∘ (Fin.val : Fin 32 → ℕ) =
      write ∘ nativeGridDescriptor P x native := by
    funext i
    simp only [Function.comp_apply,nativeGridSpec,dite_eq_left i.isLt,write,nativeGridDescriptor]
    rfl
  rw [← packed,List.filterMap_map,eq]
  exact chart

end

end DepthReduction.Uniform.TerminalMergeSchedule
