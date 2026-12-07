module

public import DepthReduction.Uniform.TerminalMergeEndpointLayout
public import DepthReduction.Uniform.TerminalMergeNameMembership
public import DepthReduction.Uniform.TerminalMergeRetiredWidth

/-! # Scan the actual input frame for Bell endpoint descriptors -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeBanks
  TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalMergeSchedule TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def rawEndpointSlots : Query := .arithAt .mul (smallQuery 2) rawPairSlots

private def endpointScanRaw (scan : Query) : Query := .arithAt .div scan (smallQuery 2)
private def endpointScanKind (scan : Query) : Query := .arithAt .mod scan (smallQuery 2)

private def endpointScanCode (scan : Query) : Query :=
  let raw := endpointScanRaw scan
  pairQuery (smallQuery 1) (pairQuery (.reindex pairIndexValue raw)
    (pairQuery (.arithAt .add (smallQuery 1) (endpointScanKind scan)) (.reindex pairNameValue raw)))

private def endpointScanValid (scan : Query) : Query :=
  let raw := endpointScanRaw scan
  andQuery (.reindex probeRegister raw) (.reindex inPairQuery raw)

private def lowerInactiveEndpoint (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let d := rawEndpointSlots.outputDegree
  let scan := packedOffset k d
  let key := endpointScanCode scan
  let absent := notQuery (mergeNameOccursQuery (k+d) banks key)
  let lower := lessQuery key (.reindex target (packedRequest k d))
  andQuery (endpointScanValid scan) (andQuery absent lower)

/-- The suffix rank counts valid port/work descriptors below the requested
key which have no read in the emitted child bank. -/
@[no_expose] def inactiveEndpointRankQuery (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  indexedAllocationSum k rawEndpointSlots (lowerInactiveEndpoint k banks target)

private theorem rawEndpointSlots_eval (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (r : ℕ) :
    let t := mergeTape cuts (encodedBanks c name)
    rawEndpointSlots.eval t r = 2 * (nPairs c * (t.length+1)) := by
  change (smallQuery 2).eval _ r * (mergePairCount.eval _ r * strideValue.eval _ r) = _
  have ignores : rawPairSlots.eval (mergeTape cuts (encodedBanks c name)) r =
      rawPairSlots.eval (mergeTape cuts (encodedBanks c name)) 0 := rfl
  rw [smallQuery_eval]
  rw [show mergePairCount.eval _ r * strideValue.eval _ r = rawPairSlots.eval
    (mergeTape cuts (encodedBanks c name)) r from rfl,ignores,rawPairSlots_eval]

private def scanIndex {c : ActiveChain} (name : c.Name → ℕ) (t : Input)
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) : ℕ :=
  2 * mergePosition t J.val (name a.val.val) + work.toNat

private theorem scanIndex_raw {c : ActiveChain} (name : c.Name → ℕ) (t : Input)
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    scanIndex name t J a work / 2 = mergePosition t J.val (name a.val.val) := by
  have b := Bool.toNat_le work
  unfold scanIndex
  omega

private theorem scanIndex_kind {c : ActiveChain} (name : c.Name → ℕ) (t : Input)
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    scanIndex name t J a work % 2 = work.toNat := by
  have b := Bool.toNat_le work
  unfold scanIndex
  omega

private theorem scanIndex_lt (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (r : ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    let t := mergeTape cuts (encodedBanks c name)
    scanIndex name t J a work < rawEndpointSlots.eval t r := by
  let t := mergeTape cuts (encodedBanks c name)
  have w : name a.val.val < t.length+1 := encodedName_fits c name cuts a.val
  have inside : mergePosition t J.val (name a.val.val) < nPairs c*(t.length+1) :=
    calc _ < (J.val+1)*(t.length+1) := by
           rw [mergePosition,Nat.add_mul,Nat.one_mul]
           omega
       _ ≤ _ := Nat.mul_le_mul_right _ J.isLt
  have b := Bool.toNat_le work
  change scanIndex name t J a work < rawEndpointSlots.eval t r
  rw [show rawEndpointSlots.eval t r = 2 * (nPairs c * (t.length+1)) from rawEndpointSlots_eval c name cuts r]
  unfold scanIndex
  omega

private theorem endpointRes_spec {c : ActiveChain} (r : Res c) (ok : isEndpointRes c r = true) :
    ∃ (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool), endpointRes c J a work = r := by
  rcases r with ⟨J,⟨w,hw⟩⟩ | b | x | z
  · cases w <;> simp only [isEndpointRes,Bool.false_eq_true] at ok
    case port a => exact ⟨J,a,false,rfl⟩
    case work a => exact ⟨J,a,true,rfl⟩
  all_goals contradiction

theorem endpointBank_mem {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    factorPositionCode old (.inr (endpointRes c J a work)) ∈
      flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old)) ↔
      endpointRes c J a work ∈ retireRoster rows := by
  let w := endpointRes c J a work
  let exactNames := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have tag : hasMergeTag true 0 (factorPositionCode old (.inr w)) = true := by
    rw [endpointRes_code]
    simp [hasMergeTag]
  have seen : factorPositionCode old (.inr w) ∈ flatNames exactNames ↔
      factorPositionCode old (.inr w) ∈ ((flatNames exactNames).filter (hasMergeTag true 0)).dedup := by
    simp only [List.mem_dedup,List.mem_filter,tag,and_true]
  rw [seen,retireRoster_codes rows old inj]
  exact List.mem_map_of_injective ((factorPositionCode_injective old inj).comp Sum.inr_injective)

private theorem scanIndex_decodes (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    let t := mergeTape cuts (encodedBanks c name)
    let raw := scanIndex name t J a work / 2
    raw / (t.length+1) = J.val ∧ raw % (t.length+1) = name a.val.val := by
  dsimp only
  rw [scanIndex_raw]
  have w := encodedName_fits c name cuts a.val
  unfold mergePosition
  constructor
  · rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt w,Nat.zero_add]
  · rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w]

private theorem scanAddress_lt (t : Input) (k d r i : ℕ)
    (hr : r < (t.length+2)^k) (hi : i < (t.length+2)^d) :
    addressOf t d r i < (t.length+2)^(k+d) := by
  rw [addressOf,Nat.pow_add]
  calc _ < (r+1)*(t.length+2)^d := by
         rw [Nat.add_mul,Nat.one_mul]
         exact Nat.add_lt_add_left hi _
     _ ≤ _ := Nat.mul_le_mul_right _ hr

private theorem endpointContribution_eval (k : ℕ) (banks : Transducer) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (actual : NamedBanks) (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) = nestedNameTape actual)
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (i : ℕ) (inside : i < rawEndpointSlots.eval (mergeTape cuts (encodedBanks c name)) r) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun w : c.Register => name w.val
    (lowerInactiveEndpoint k banks target).eval t (addressOf t rawEndpointSlots.outputDegree r i) =
      (decide (∃ (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool),
        scanIndex name t J a work = i ∧
          factorPositionCode old (.inr (endpointRes c J a work)) ∉ flatNames actual ∧
          factorPositionCode old (.inr (endpointRes c J a work)) < target.eval t r)).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun w : c.Register => name w.val
  let d := rawEndpointSlots.outputDegree
  let here := addressOf t d r i
  let scan := packedOffset k d
  let raw := i/2
  let nm := raw%(t.length+1)
  let j := raw/(t.length+1)
  let code := Nat.pair 1 (Nat.pair j (Nat.pair (1+i%2) nm))
  have fits := inside.trans (rawEndpointSlots.eval_lt t r)
  have posRoom : here < (t.length+2)^(k+d) := scanAddress_lt t k d r i room fits
  have split := packedSplit_eval k d t r i room fits
  have rawVal : (endpointScanRaw scan).eval t here = raw := by
    change scan.eval t here / (smallQuery 2).eval t here = _
    rw [split.2,smallQuery_eval]
  have kindVal : (endpointScanKind scan).eval t here = i%2 := by
    change scan.eval t here % (smallQuery 2).eval t here = _
    rw [split.2,smallQuery_eval]
  have jbound : j < nPairs c := by
    have slots := rawEndpointSlots_eval c name cuts r
    change i < rawEndpointSlots.eval t r at inside
    have rawBound : raw < nPairs c * (t.length+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      rw [Nat.mul_comm]
      exact inside.trans_eq slots
    dsimp only [j]
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    simpa [Nat.mul_comm] using rawBound
  let J : Fin (nPairs c) := ⟨j,jbound⟩
  have jj : j ≤ t.length := encodedPairIndex_fits c name cuts J
  have nn : nm < t.length+1 := Nat.mod_lt _ (by omega)
  have decoded : mergePosition t j nm = raw := by
    unfold mergePosition
    simpa only [j,nm,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div raw (t.length+1)
  have props := pairKey_eval t j nm jj nn
  rw [decoded] at props
  have codeVal : (endpointScanCode scan).eval t here = code := by
    rw [endpointScanCode,pairQuery_eval,pairQuery_eval,pairQuery_eval]
    change Nat.pair ((smallQuery 1).eval t here) (Nat.pair (pairIndexValue.eval t ((endpointScanRaw scan).eval t here))
      (Nat.pair ((smallQuery 1).eval t here + (endpointScanKind scan).eval t here)
        (pairNameValue.eval t ((endpointScanRaw scan).eval t here)))) = _
    rw [rawVal,kindVal,smallQuery_eval,props.1,props.2]
  have reg := probeRegister_eval cuts (encodedBanks c name) j nm nn (mergePosition_bound t j nm (by omega) nn)
  rw [decoded] at reg
  have pair := (pairFieldQueries_eval cuts (encodedBanks c name) j nm jj nn).1
  rw [decoded] at pair
  have isValid : (endpointScanValid scan).eval t here =
      (((encodedBanks c name).any (usesBank nm)) && rawInPair cuts (encodedBanks c name) j nm).toNat := by
    unfold endpointScanValid
    apply andQuery_eval
    · change probeRegister.eval t ((endpointScanRaw scan).eval t here) = _
      rw [rawVal,reg]
    · change inPairQuery.eval t ((endpointScanRaw scan).eval t here) = _
      rw [rawVal,pair]
  have seen := mergeNameOccursQuery_eval (k+d) banks (endpointScanCode scan) t actual bankExact here posRoom
  rw [codeVal] at seen
  have absent : (notQuery (mergeNameOccursQuery (k+d) banks (endpointScanCode scan))).eval t here =
      (decide (code ∉ flatNames actual)).toNat := by
    rw [notQuery_eval seen]
    by_cases h : code ∈ flatNames actual <;> simp [h]
  have lower : (lessQuery (endpointScanCode scan) (.reindex target (packedRequest k d))).eval t here =
      (decide (code < target.eval t r)).toNat := by
    rw [lessQuery_eval,codeVal]
    change (decide (code < target.eval t ((packedRequest k d).eval t here))).toNat = _
    rw [split.1]
  change (andQuery (endpointScanValid scan) (andQuery
    (notQuery (mergeNameOccursQuery (k+d) banks (endpointScanCode scan)))
    (lessQuery (endpointScanCode scan) (.reindex target (packedRequest k d))))).eval t here = _
  rw [andQuery_eval isValid (andQuery_eval absent lower)]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨registered,inPairRaw⟩,notIn,smaller⟩
    obtain ⟨a,aname⟩ := (register_name_iff c name nm).mp registered
    have ina : inPair c J.val a.val = true := by
      have law := inPairQuery_encoded c name inj cuts table J a
      change inPairQuery.eval t (mergePosition t j (name a.val)) = _ at law
      rw [aname,decoded,pair,inPairRaw] at law
      cases hv : inPair c J.val a.val <;> simp [hv] at law ⊢
    let work := decide (i%2 = 1)
    have bit : work.toNat = i%2 := by
      have fit := Nat.mod_lt i (by decide : 0 < 2)
      by_cases h : i%2 = 1 <;> simp [work,h] <;> omega
    have enc : scanIndex name t J ⟨a,ina⟩ work = i := by
      change 2*mergePosition t j (name a.val) + work.toNat = i
      rw [aname,decoded,bit]
      dsimp only [raw]
      simpa only [Nat.add_comm] using Nat.mod_add_div i 2
    have key : factorPositionCode old (.inr (endpointRes c J ⟨a,ina⟩ work)) = code := by
      rw [endpointRes_code]
      change Nat.pair 1 (Nat.pair j (Nat.pair (if work then 2 else 1) (name a.val))) = code
      have tag : (if work then 2 else 1) = 1 + work.toNat := by cases work <;> rfl
      rw [tag,bit,aname]
    exact ⟨J,⟨a,ina⟩,work,enc,key.symm ▸ notIn,key.symm ▸ smaller⟩
  · rintro ⟨P,a,work,encoded,notIn,smaller⟩
    change scanIndex name t P a work = i at encoded
    have rawEq := scanIndex_raw name t P a work
    have bit := scanIndex_kind name t P a work
    rw [encoded] at rawEq bit
    have law := scanIndex_decodes c name cuts P a work
    change (scanIndex name t P a work/2)/(t.length+1) = P.val ∧
      (scanIndex name t P a work/2)%(t.length+1) = name a.val.val at law
    rw [encoded] at law
    have tag : (if work then 2 else 1) = 1 + work.toNat := by cases work <;> rfl
    have key : factorPositionCode old (.inr (endpointRes c P a work)) = code := by
      rw [endpointRes_code,tag,← bit]
      have both : (P.val,name a.val.val) = (j,nm) := Prod.ext law.1.symm law.2.symm
      exact congrArg (fun (v : ℕ × ℕ) => Nat.pair 1 (Nat.pair v.1 (Nat.pair (1+i%2) v.2))) both
    refine ⟨⟨(register_name_iff c name _).mpr ⟨a.val,law.2.symm⟩,?_⟩,key ▸ notIn,key ▸ smaller⟩
    have same := inPairQuery_encoded c name inj cuts table P a.val
    change inPairQuery.eval t (mergePosition t P.val (name a.val.val)) = _ at same
    rw [← rawEq,pair,a.property] at same
    cases h : rawInPair cuts (encodedBanks c name) j nm <;> simp [h] at same ⊢


private theorem scanIndex_code {c : ActiveChain} (name : c.Name → ℕ) (cuts : List (List ℕ))
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    let t := mergeTape cuts (encodedBanks c name)
    let i := scanIndex name t J a work
    let old := fun w : c.Register => name w.val
    factorPositionCode old (.inr (endpointRes c J a work)) =
      Nat.pair 1 (Nat.pair ((i/2)/(t.length+1)) (Nat.pair (1+i%2) ((i/2)%(t.length+1)))) := by
  have both := scanIndex_decodes c name cuts J a work
  dsimp only at both ⊢
  rw [endpointRes_code,both.1,both.2,scanIndex_kind]
  cases work <;> rfl

private theorem scanIndex_of_endpointRes_eq {c : ActiveChain} (name : c.Name → ℕ) (t : Input)
    (J P : Fin (nPairs c)) (a : ActiveY c J) (b : ActiveY c P) (work work' : Bool)
    (eq : endpointRes c J a work = endpointRes c P b work') :
    scanIndex name t J a work = scanIndex name t P b work' := by
  have codes := congrArg (fun w => factorPositionCode (fun x : c.Register => name x.val) (.inr w)) eq
  rw [endpointRes_code,endpointRes_code] at codes
  simp only [Nat.pair_eq_pair,true_and] at codes
  have bits : work.toNat = work'.toNat := by cases work <;> cases work' <;> simp_all
  have fields : (J.val,name a.val.val,work.toNat) = (P.val,name b.val.val,work'.toNat) :=
    Prod.ext codes.1 (Prod.ext codes.2.2 bits)
  exact congrArg (fun (v : ℕ × ℕ × ℕ) => 2*(v.1*(t.length+1)+v.2.1)+v.2.2) fields

/-- The scan counts the smaller endpoints in the actual unused suffix of
this physical chart. `bankExact` ties the read mask to the emitted rows. -/
theorem inactiveEndpointRankQuery_eval (k : ℕ) (banks : Transducer) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (inactiveEndpointRankQuery k banks target).eval t r =
      (Finset.univ.filter fun q : InactiveEndpoint h rows => endpointDescriptor old q < target.eval t r).card := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let key := target.eval t r
  let X := {q : InactiveEndpoint h rows // endpointDescriptor old q < key}
  let repr (q : X) := endpointRes_spec q.val.val.val q.val.property
  let pair (q : X) := (repr q).choose
  let wire (q : X) := (repr q).choose_spec.choose
  let work (q : X) := (repr q).choose_spec.choose_spec.choose
  let packed (q : X) := scanIndex name t (pair q) (wire q) (work q)
  have exact (q : X) : endpointRes c (pair q) (wire q) (work q) = q.val.val.val :=
    (repr q).choose_spec.choose_spec.choose_spec
  have faithful : Function.Injective packed := by
    intro q q' same
    have init := scanIndex_code name cuts (pair q) (wire q) (work q)
    have other := scanIndex_code name cuts (pair q') (wire q') (work q')
    change factorPositionCode old (.inr (endpointRes c (pair q) (wire q) (work q))) =
      Nat.pair 1 (Nat.pair ((packed q/2)/(t.length+1)) (Nat.pair (1+packed q%2) ((packed q/2)%(t.length+1)))) at init
    change factorPositionCode old (.inr (endpointRes c (pair q') (wire q') (work q'))) =
      Nat.pair 1 (Nat.pair ((packed q'/2)/(t.length+1)) (Nat.pair (1+packed q'%2) ((packed q'/2)%(t.length+1)))) at other
    rw [same,exact q] at init
    rw [exact q'] at other
    have code := (factorPositionCode_injective old (fun a b eq => Subtype.ext (inj eq))) (init.trans other.symm)
    exact Subtype.ext (Subtype.ext (Subtype.ext (Sum.inr_injective code)))
  let support := (Finset.univ : Finset X).image packed
  have bound (q : X) : packed q < rawEndpointSlots.eval t r :=
    scanIndex_lt c name cuts r (pair q) (wire q) (work q)
  have yes (i : ℕ) : i ∈ support ↔
      ∃ (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool),
        scanIndex name t J a work = i ∧
          factorPositionCode old (.inr (endpointRes c J a work)) ∉ flatNames actual ∧
          factorPositionCode old (.inr (endpointRes c J a work)) < key := by
    simp only [support,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨q,eq⟩
      refine ⟨pair q,wire q,work q,eq,?_,?_⟩
      · rw [endpointBank_mem rows old (fun a b eq => Subtype.ext (inj eq)), ← inactiveEndpoint_iff h rows]
        exact exact q ▸ q.val.val.property
      · rw [exact q]
        exact q.property
    · rintro ⟨J,a,b,eq,off,lt⟩
      have absent : endpointRes c J a b ∉ retireRoster rows :=
        fun live => off ((endpointBank_mem rows old (fun a b eq => Subtype.ext (inj eq)) J a b).2 live)
      let q : X := ⟨⟨⟨endpointRes c J a b,(inactiveEndpoint_iff h rows J a b).2 absent⟩,
        endpointRes_isEndpoint c J a b⟩,lt⟩
      refine ⟨q,?_⟩
      exact (scanIndex_of_endpointRes_eq name t (pair q) J (wire q) a (work q) b (exact q)).trans eq
  have chart : (Finset.range (rawEndpointSlots.eval t r)).filter (· ∈ support) = support := by
    rw [Finset.filter_mem_eq_inter]
    apply Finset.inter_eq_right.mpr
    intro i hi
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (bound q)
  change (indexedAllocationSum k rawEndpointSlots _).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room]
  calc
    _ = ∑ i ∈ Finset.range (rawEndpointSlots.eval t r), if i ∈ support then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [endpointContribution_eval k banks target c name inj cuts table actual bankExact r room i (Finset.mem_range.mp hi)]
      by_cases hit : i ∈ support
      · rw [ite_eq_left hit,decide_eq_true ((yes i).mp hit)]
        rfl
      · rw [ite_eq_right hit,decide_eq_false (fun witnessed => hit ((yes i).mpr witnessed))]
        rfl
    _ = support.card := by rw [← Finset.card_filter,chart]
    _ = _ := by
      rw [Finset.card_image_of_injective _ faithful,Finset.card_univ]
      exact Fintype.card_subtype _


end

end DepthReduction.Uniform.TerminalMergeReceiver
