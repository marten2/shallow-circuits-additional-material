module

public import DepthReduction.Uniform.TerminalMergePrepHeadLayout
public import DepthReduction.Uniform.TerminalMergeIndexedPairScan
public import DepthReduction.Uniform.TerminalMergeExteriorOffsets

/-! # Source-derived ranks for the inactive simple preparation heads -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalMergeSchedule TerminalSerializedChain ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

noncomputable section

def labelHeadRes (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (label : ySide c J a = .y0) : Res c :=
  .inl ⟨J,⟨.lab ⟨a,label⟩,rfl⟩⟩

private abbrev hasSimplePrepHead (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) :=
  ySide c J a = .y0 ∨ ySide c J a = .y1

private def simplePrepHead (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (use : hasSimplePrepHead c J a) : Res c :=
  if shared : ySide c J a = .y1 then sharedPortPreRes c J a shared
  else labelHeadRes c J a (use.resolve_right shared)

private theorem simplePrepHead_isSimple (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (use : hasSimplePrepHead c J a) : isSimplePrepHead (simplePrepHead c J a use) = true := by
  unfold simplePrepHead
  split <;> rfl

private theorem simplePrepHead_spec {c : ActiveChain} (r : Res c) (ok : isSimplePrepHead r = true) :
    ∃ (J : Fin (nPairs c)) (a : ActiveY c J) (h : hasSimplePrepHead c J a), simplePrepHead c J a h = r := by
  rcases r with ⟨J,⟨w,physical⟩⟩ | b | x | z
  · cases w <;> simp only [isSimplePrepHead,Bool.false_eq_true] at ok
    case pre a =>
      refine ⟨J,a.val,Or.inr a.property,?_⟩
      simp only [simplePrepHead,dite_eq_left a.property]
      rfl
    case lab a =>
      refine ⟨J,a.val,Or.inl a.property,?_⟩
      have label : ySide c J a.val = .y0 := a.property
      rw [simplePrepHead,dite_eq_right (by rw [label]; decide)]
      rfl
  all_goals contradiction

private theorem simplePrepHead_code (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (use : hasSimplePrepHead c J a) :
    factorPositionCode old (.inr (simplePrepHead c J a use)) =
      Nat.pair 1 (Nat.pair J.val (Nat.pair (if c.cut (2*J.val) a.val.val then 4 else 3) (old a.val))) := by
  by_cases shared : ySide c J a = .y1
  · rw [simplePrepHead,dite_eq_left shared,(ySide_y1.mp shared).1]
    rfl
  · rw [simplePrepHead,dite_eq_right shared,ySide_y0.mp (use.resolve_right shared)]
    rfl

theorem prepHeadBank_mem {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (w : Res c) :
    factorPositionCode old (.inr w) ∈ flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old)) ↔
      w ∈ retireRoster rows := by
  let exactNames := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have tag : hasMergeTag true 0 (factorPositionCode old (.inr w)) = true := by
    rcases w with r | b | x | z <;> simp [factorPositionCode,hasMergeTag]
  have seen : factorPositionCode old (.inr w) ∈ flatNames exactNames ↔
      factorPositionCode old (.inr w) ∈ ((flatNames exactNames).filter (hasMergeTag true 0)).dedup := by
    simp only [List.mem_dedup,List.mem_filter,tag,and_true]
  rw [seen,retireRoster_codes rows old inj]
  exact List.mem_map_of_injective ((factorPositionCode_injective old inj).comp Sum.inr_injective)

private def eligiblePrepSite : Query :=
  andQuery inPairQuery (orQuery (atPairRow true false 0) (atPairRow true false 1))

private def prepSiteCode (scan : Query) : Query :=
  let first := .reindex (atPairRow true false 0) scan
  pairQuery (smallQuery 1) (pairQuery (.reindex pairIndexValue scan)
    (pairQuery (chooseQuery first (smallQuery 4) (smallQuery 3)) (.reindex pairNameValue scan)))

private def prepSiteLower (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let d := rawPairSlots.outputDegree
  let scan := packedOffset k d
  let code := prepSiteCode scan
  andQuery (.reindex eligiblePrepSite scan)
    (andQuery (notQuery (mergeNameOccursQuery (k+d) banks code))
      (lessQuery code (.reindex target (packedRequest k d))))

/-- Count actual lower unused pre and label heads in the emitted name chart. -/
@[no_expose] def inactivePrepHeadRankQuery (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  indexedRawPairCount k (prepSiteLower k banks target)

private def prepPred (c : ActiveChain) (rows : List (Poly (Pos c))) (old : c.Register → ℕ) (key : ℕ)
    (J : Fin (nPairs c)) (a : c.Register) : Bool :=
  if live : inPair c J.val a.val = true then
    if use : hasSimplePrepHead c J ⟨a,live⟩ then
      let w := simplePrepHead c J ⟨a,live⟩ use
      decide (w ∉ retireRoster rows ∧ factorPositionCode old (.inr w) < key)
    else false
  else false

private theorem prepSiteLower_eval (k : ℕ) (banks : Transducer) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (J : Fin (nPairs c)) (a : c.Register) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun w : c.Register => name w.val
    (prepSiteLower k banks target).eval t
      (addressOf t rawPairSlots.outputDegree r (mergePosition t J.val (name a.val))) =
      (prepPred c rows old (target.eval t r) J a).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun w : c.Register => name w.val
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let d := rawPairSlots.outputDegree
  let raw := mergePosition t J.val (name a.val)
  let here := addressOf t d r raw
  let scan := packedOffset k d
  let code := prepSiteCode scan
  let first := c.cut (2*J.val) a.val
  let middle := c.cut (2*J.val+1) a.val
  let admitted := inPair c J.val a.val
  have jfit := encodedPairIndex_fits c name cuts J
  have afit : name a.val < t.length+1 := encodedName_fits c name cuts a
  have cap : raw < rawPairSlots.eval t 0 := by
    rw [rawPairSlots_eval c name cuts]
    change J.val*(t.length+1)+name a.val < nPairs c*(t.length+1)
    calc
      _ < (J.val+1)*(t.length+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ J.isLt
  have rawRoom : raw < (t.length+2)^d := cap.trans (rawPairSlots.eval_lt t 0)
  have hereRoom : here < (t.length+2)^(k+d) := by
    change addressOf t d r raw < _
    rw [addressOf,Nat.pow_add]
    calc
      _ < (r+1)*(t.length+2)^d := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left rawRoom _
      _ ≤ _ := Nat.mul_le_mul_right _ room
  have split := packedSplit_eval k d t r raw room rawRoom
  have firstAt : (atPairRow true false 0).eval t raw = first.toNat := by
    have q := atPairRow_eval cuts (encodedBanks c name) true false 0 J.val (name a.val) jfit afit (by decide)
    simpa [t,raw,first,pairRowIndex,table _ a] using q
  have middleAt : (atPairRow true false 1).eval t raw = middle.toNat := by
    have q := atPairRow_eval cuts (encodedBanks c name) true false 1 J.val (name a.val) jfit afit (by decide)
    simpa [t,raw,middle,pairRowIndex,table _ a] using q
  have good : (Query.reindex eligiblePrepSite scan).eval t here = (admitted && (first || middle)).toNat := by
    change eligiblePrepSite.eval t (scan.eval t here) = _
    rw [split.2,eligiblePrepSite,andQuery_eval (inPairQuery_encoded c name inj cuts table J a)
      (orQuery_eval firstAt middleAt)]
  have address : code.eval t here =
      Nat.pair 1 (Nat.pair J.val (Nat.pair (if first then 4 else 3) (name a.val))) := by
    let choice := Query.reindex (atPairRow true false 0) scan
    have bit : choice.eval t here = first.toNat := by
      change (atPairRow true false 0).eval t (scan.eval t here) = _
      rw [split.2,firstAt]
    have ch := chooseQuery_eval t here choice (smallQuery 4) (smallQuery 3) (bit ▸ Bool.toNat_le first)
    have pos := pairKey_eval t J.val (name a.val) jfit afit
    change (prepSiteCode scan).eval t here = _
    rw [prepSiteCode,pairQuery_eval,pairQuery_eval,pairQuery_eval,smallQuery_eval]
    change Nat.pair 1 (Nat.pair (pairIndexValue.eval t (scan.eval t here))
      (Nat.pair ((chooseQuery choice (smallQuery 4) (smallQuery 3)).eval t here)
        (pairNameValue.eval t (scan.eval t here)))) = _
    rw [split.2,pos.1,pos.2,ch,bit]
    cases first <;> simp [smallQuery_eval]
  change (andQuery (.reindex eligiblePrepSite scan)
    (andQuery (notQuery (mergeNameOccursQuery (k+d) banks code))
      (lessQuery code (.reindex target (packedRequest k d))))).eval t here =
    (prepPred c rows old (target.eval t r) J a).toNat
  by_cases before : inPair c J.val a.val = true
  · let a' : ActiveY c J := ⟨a,before⟩
    by_cases use : hasSimplePrepHead c J a'
    · let w := simplePrepHead c J a' use
      have good' : (Query.reindex eligiblePrepSite scan).eval t here = Bool.true.toNat := by
        rw [good]
        have v : (first || middle) = true := by
          rcases use with cut | cut
          · rw [show first = true from ySide_y0.mp cut]; rfl
          · rw [show first = false from (ySide_y1.mp cut).1,show middle = true from (ySide_y1.mp cut).2]; rfl
        rw [show admitted = true from before,v]
        rfl
      have key := address.trans (simplePrepHead_code c old J a' use).symm
      have seen := mergeNameOccursQuery_eval (k+d) banks code t actual bankExact here hereRoom
      have seen' : (mergeNameOccursQuery (k+d) banks code).eval t here =
          (decide (w ∈ retireRoster rows)).toNat := by
        rw [seen,key,decide_eq_decide.mpr (prepHeadBank_mem rows old (fun a b eq => Subtype.ext (inj eq)) w)]
      have absent : (notQuery (mergeNameOccursQuery (k+d) banks code)).eval t here =
          (decide (w ∉ retireRoster rows)).toNat := by
        rw [notQuery_eval seen']
        by_cases present : w ∈ retireRoster rows <;> simp [present]
      have smaller : (lessQuery code (.reindex target (packedRequest k d))).eval t here =
          (decide (factorPositionCode old (.inr w) < target.eval t r)).toNat := by
        rw [lessQuery_eval,key]
        change (decide (factorPositionCode old (.inr w) < target.eval t ((packedRequest k d).eval t here))).toNat = _
        rw [split.1]
      rw [andQuery_eval good' (andQuery_eval absent smaller),prepPred,dite_eq_left before,dite_eq_left use]
      simp only [Bool.true_and,Bool.decide_and,w,a']
    · have off : ySide c J a' = .y2 := by
        cases v : ySide c J a'
        · exact (use (Or.inl v)).elim
        · exact (use (Or.inr v)).elim
        · rfl
      have mask : (.reindex eligiblePrepSite scan : Query).eval t here = 0 := by
        rw [good,show first = false from (ySide_y2.mp off).1,
          show middle = false from (ySide_y2.mp off).2,Bool.false_or,Bool.and_false]
        rfl
      rw [andQuery,Query.eval,Arith.eval,mask,Nat.zero_mul,prepPred,dite_eq_left before,dite_eq_right use]
      rfl
  · have mask : (.reindex eligiblePrepSite scan : Query).eval t here = 0 := by
      rw [good,show admitted = false from Bool.eq_false_iff.mpr before]
      rfl
    rw [andQuery,Query.eval,Arith.eval,mask,Nat.zero_mul,prepPred,dite_eq_right before]
    rfl

private theorem prepPred_card (c : ActiveChain) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (key : ℕ) :
    Fintype.card (Σ J : Fin (nPairs c), {a : c.Register // prepPred c rows old key J a = true}) =
      (Finset.univ.filter fun q : InactivePrepHead rows => prepHeadDescriptor old q < key).card := by
  classical
  let σ := Σ J : Fin (nPairs c), {a : c.Register // prepPred c rows old key J a = true}
  let Site := {q : InactivePrepHead rows // prepHeadDescriptor old q < key}
  let map (q : σ) : Site := by
    have ok := q.2.property
    unfold prepPred at ok
    split at ok
    next found =>
      split at ok
      next use =>
        rw [decide_eq_true_eq] at ok
        let w := simplePrepHead c q.1 ⟨q.2.val,found⟩ use
        have simple := simplePrepHead_isSimple c q.1 ⟨q.2.val,found⟩ use
        exact ⟨⟨⟨w,isCutPairHead_of_simple simple,ok.1⟩,simple⟩,ok.2⟩
      next _ => contradiction
    next _ => contradiction
  have repr (q : σ) :
      ∃ (h : inPair c q.1.val q.2.val.val = true) (use : hasSimplePrepHead c q.1 ⟨q.2.val,h⟩),
        (map q).val.val.val = simplePrepHead c q.1 ⟨q.2.val,h⟩ use := by
    unfold map
    split
    next h =>
      split
      next use => exact ⟨h,use,rfl⟩
      next h' =>
        have bad := q.2.property
        rw [prepPred,dite_eq_left h,dite_eq_right h'] at bad
        contradiction
    next h =>
      have bad := q.2.property
      rw [prepPred,dite_eq_right h] at bad
      contradiction
  have faithful : Function.Injective map := by
    intro q q' same
    obtain ⟨h,use,eq⟩ := repr q
    obtain ⟨h',use',eq'⟩ := repr q'
    have keyEq := congrArg (fun q' => factorPositionCode old (.inr (q'.val.val.val))) same
    rw [eq,eq',simplePrepHead_code,simplePrepHead_code] at keyEq
    simp only [Nat.pair_eq_pair,true_and] at keyEq
    have J : q.1 = q'.1 := Fin.ext keyEq.1
    have a : q.2.val = q'.2.val := inj keyEq.2.2
    rcases q with ⟨j,b⟩
    rcases q' with ⟨j',b'⟩
    change j = j' at J
    subst j'
    exact congrArg (Sigma.mk j) (Subtype.ext a)
  have covers : Function.Surjective map := by
    intro y
    obtain ⟨J,a,use,eq⟩ := simplePrepHead_spec y.val.val.val y.val.property
    have guard : prepPred c rows old key J a.val = true := by
      rw [prepPred,dite_eq_left a.property,dite_eq_left use,decide_eq_true_eq,eq]
      exact ⟨y.val.val.property.2,y.property⟩
    let q : σ := ⟨J,⟨a.val,guard⟩⟩
    obtain ⟨h,use',eq'⟩ := repr q
    exact ⟨q,Subtype.ext (Subtype.ext (Subtype.ext (eq'.trans eq)))⟩
  exact (Fintype.card_congr (Equiv.ofBijective map ⟨faithful,covers⟩)).trans (Fintype.card_subtype _)

theorem inactivePrepHeadRankQuery_eval (k : ℕ) (banks : Transducer) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (inactivePrepHeadRankQuery k banks target).eval t r =
      (Finset.univ.filter fun q : InactivePrepHead rows => prepHeadDescriptor old q < target.eval t r).card := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  dsimp only
  rw [inactivePrepHeadRankQuery,indexedRawPairCount_eval k _ c name inj cuts r room
    (prepPred c rows old (target.eval t r))
    (prepSiteLower_eval k banks target c name inj cuts table rows bankExact r room)]
  exact prepPred_card c rows old (inj.comp Subtype.val_injective) (target.eval t r)

end

end DepthReduction.Uniform.TerminalMergeReceiver
