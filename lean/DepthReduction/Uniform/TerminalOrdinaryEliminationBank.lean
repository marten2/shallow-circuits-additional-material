module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationOrder

/-! # Serialize an eliminated bank on the original input

Each actual monomial retains its place in the ordered bank, with its
arity even when it is empty. The removed wires are replaced only in
literal fields. No virtual bank or candidate grid is stored.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalSourceOrdinaryFrame TerminalSourceNamedFrame
  TerminalSeedSerialize TerminalSerializedChain SerializedSeedNames ShorProductExtensionPacking
  ShorProductCoefficientStream

def fieldCount (k : ℕ) : Query :=
  let count := bankSizeQuery k (positionQuery k)
  .arithAt .add (smallQuery 1) (.arithAt .mul count (smallQuery 13))

def eliminatedField (k : ℕ) (keep : Bool) : Query :=
  let d := (fieldCount k).outputDegree
  let bank := packedRequest k d
  let offset := packedOffset k d
  let tail := Query.arithAt .sub offset (smallQuery 1)
  let mono := Query.arithAt .div tail (smallQuery 13)
  let field := Query.arithAt .mod tail (smallQuery 13)
  let literal := Query.arithAt .sub field (smallQuery 1)
  let arity := arityQuery (k+d) bank mono
  let header := if keep then smallQuery 1 else bankSizeQuery (k+d) bank
  let row := if keep then lessQuery field (.arithAt .add arity (smallQuery 1)) else
    chooseQuery (eqQuery field (smallQuery 0)) arity
      (eliminatedLiteralQuery (sourceLiteralQuery (k+d) bank mono literal) bank mono)
  chooseQuery (eqQuery offset (smallQuery 0)) header row

def bankFieldSpec (bank : List (List ℕ)) (s : ℕ) : Option ℕ :=
  if s = 0 then some bank.length else
    (bank[(s-1)/13]?).bind fun xs => (xs.length :: xs)[(s-1)%13]?

def bankStride (k : ℕ) : Query :=
  packAddress (eliminatedField k false).outputDegree (smallQuery 1) (smallQuery 0)

def eliminatedBankSerializer (k : ℕ) : Transducer :=
  maskedUnaryBank k (fieldCount k) (bankStride k) (eliminatedField k true) (eliminatedField k false)

private theorem bankFields_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin (tapeRelayBanks p).length) (s : ℕ)
    (room : b.val < ((encode p).bits.length+2)^k)
    (fits : s < 1+((tapeRelayBanks p).get b).length*13) :
    let t := Input.ofList (encode p).bits
    let z := addressOf t (fieldCount k).outputDegree b.val s
    let bank := (orderedEliminatedBanks p)[b.val]'(by
      rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact b.isLt)
    (eliminatedField k true).eval t z = (bankFieldSpec bank s).isSome.toNat ∧
      ∀ v, bankFieldSpec bank s = some v → (eliminatedField k false).eval t z = v := by
  let t := Input.ofList (encode p).bits
  let d := (fieldCount k).outputDegree
  let z := addressOf t d b.val s
  let banks := numericSeedBanks (tapeRelayBanks p)
  have inBanks : b.val < banks.length := by simpa only [banks,numericSeedBanks,List.length_map] using b.isLt
  let bank := (orderedEliminatedBanks p)[b.val]'(by
    rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact b.isLt)
  have bankLen : bank.length = ((tapeRelayBanks p).get b).length := eliminatedBank_length p b
  have baseLen : banks[b.val].length = bank.length := by
    rw [bankLen]
    simp only [banks,numericSeedBanks,List.getElem_map,List.length_map,List.get_eq_getElem]
  change (eliminatedField k true).eval t z = (bankFieldSpec bank s).isSome.toNat ∧
    ∀ v, bankFieldSpec bank s = some v → (eliminatedField k false).eval t z = v
  have count : (fieldCount k).eval t b.val = 1+bank.length*13 := by
    have h : (bankSizeQuery k (positionQuery k)).eval t b.val = banks[b.val].length :=
      bankSizeQuery_eval p ordinary k (positionQuery k) b.val b.val room
        (positionQuery_eval _ _ _ room) inBanks
    change (smallQuery 1).eval t b.val + (bankSizeQuery k (positionQuery k)).eval t b.val *
      (smallQuery 13).eval t b.val = _
    rw [smallQuery_eval,smallQuery_eval,h,baseLen]
  have slotFits : s < (t.length+2)^d := by
    rw [← bankLen,← count] at fits
    exact fits.trans ((fieldCount k).eval_lt t b.val)
  have full : z < (t.length+2)^(k+d) := by
    have q := @Query.requestAddress_lt k d t.length b.val s slotFits
    have roomT : b.val < (t.length+2)^k := room
    simpa only [Query.requestAddress,Nat.mod_eq_of_lt roomT,addressOf,z] using q
  let bankQ := packedRequest k d
  let off := packedOffset k d
  let tail := Query.arithAt .sub off (smallQuery 1)
  let mono := Query.arithAt .div tail (smallQuery 13)
  let localField := Query.arithAt .mod tail (smallQuery 13)
  let literal := Query.arithAt .sub localField (smallQuery 1)
  let arity := arityQuery (k+d) bankQ mono
  have bVal : bankQ.eval t z = b.val := (packedSplit_eval k d t b.val s room slotFits).1
  have sVal : off.eval t z = s := (packedSplit_eval k d t b.val s room slotFits).2
  have mVal : mono.eval t z = (s-1)/13 := by
    simp only [mono,tail,Query.eval,Arith.eval,smallQuery_eval,sVal]
  have localVal : localField.eval t z = (s-1)%13 := by
    simp only [localField,tail,Query.eval,Arith.eval,smallQuery_eval,sVal]
  have litVal : literal.eval t z = (s-1)%13-1 := by
    change localField.eval t z - (smallQuery 1).eval t z = _
    rw [localVal,smallQuery_eval]
  have headerTest : (eqQuery off (smallQuery 0)).eval t z = (decide (s = 0)).toNat := by
    rw [eqQuery_eval,sVal,smallQuery_eval]
  have choose (keep : Bool) :
      (eliminatedField k keep).eval t z =
        if s = 0 then (if keep then smallQuery 1 else bankSizeQuery (k+d) bankQ).eval t z else
          (if keep then lessQuery localField (.arithAt .add arity (smallQuery 1)) else
            chooseQuery (eqQuery localField (smallQuery 0)) arity
              (eliminatedLiteralQuery (sourceLiteralQuery (k+d) bankQ mono literal) bankQ mono)).eval t z := by
    unfold eliminatedField
    rw [chooseQuery_eval _ _ _ _ _ (by rw [headerTest]; exact Bool.toNat_le _),headerTest]
    cases keep <;> by_cases h : s = 0 <;> simp only [h,ite_true,ite_false,decide_true,decide_false,
      Bool.false_eq_true,Bool.toNat_false,Bool.toNat_true,Nat.zero_ne_one] <;> rfl
  by_cases h : s = 0
  · rw [choose true,choose false,ite_eq_left h,ite_eq_left h]
    have length : (bankSizeQuery (k+d) bankQ).eval t z = bank.length :=
      (bankSizeQuery_eval p ordinary (k+d) bankQ z b.val full bVal inBanks).trans baseLen
    simp [bankFieldSpec,h,length]
  · have mFits : (s-1)/13 < bank.length := by
      rw [← bankLen] at fits
      omega
    have sourceFit : (s-1)/13 < banks[b.val].length := baseLen.symm ▸ mFits
    have mFitsRaw : (s-1)/13 < ((tapeRelayBanks p).get b).length := bankLen ▸ mFits
    let v : OccurrenceGraph.Site (orderedRelayChain p).banks := ⟨b,⟨(s-1)/13,mFitsRaw⟩⟩
    let term := bank[(s-1)/13]
    let old : List (Seed.Wire n) := OccurrenceGraph.term (orderedRelayChain p).banks v
    have relation : term = (Elim.newTerm (orderedRelayChain p) v).map (eliminatedName wireName) :=
      orderedEliminatedBanks_at p v
    have base : banks[b.val][(s-1)/13] = old.map wireName := bankCoordinate_equality p v
    have termLen : term.length = old.length := by
      rw [relation]
      simp only [Elim.newTerm,List.length_map,List.length_attach,old]
    have arityVal : arity.eval t z = term.length := by
      rw [show arity = arityQuery (k+d) bankQ mono from rfl,
        arityQuery_eval p ordinary (k+d) bankQ mono z b.val ((s-1)/13) full bVal mVal inBanks sourceFit,
        base,List.length_map,termLen]
    have spec : bankFieldSpec bank s = (term.length :: term)[(s-1)%13]? := by
      simp only [bankFieldSpec,h,ite_false,List.getElem?_eq_getElem mFits,Option.bind_some,term]
    rw [spec,choose true,choose false,ite_eq_right h,ite_eq_right h]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    have rowKeep : (lessQuery localField (.arithAt .add arity (smallQuery 1))).eval t z =
        (decide ((s-1)%13 < term.length+1)).toNat := by
      rw [lessQuery_eval,localVal,show (Query.arithAt .add arity (smallQuery 1)).eval t z =
        term.length+1 by simp only [Query.eval,Arith.eval,arityVal,smallQuery_eval]]
    refine ⟨?_,?_⟩
    · rw [rowKeep]
      by_cases hit : (s-1)%13 < term.length+1
      · rw [List.getElem?_eq_getElem (by simpa only [List.length_cons] using hit)]
        simp [hit]
      · rw [List.getElem?_eq_none (by simpa only [List.length_cons] using Nat.le_of_not_gt hit)]
        simp [hit]
    · intro x hx
      have which : (eqQuery localField (smallQuery 0)).eval t z =
          (decide ((s-1)%13 = 0)).toNat := by rw [eqQuery_eval,localVal,smallQuery_eval]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [which]; exact Bool.toNat_le _),which]
      by_cases zero : (s-1)%13 = 0
      · simpa [zero,arityVal] using hx
      · have iFit : (s-1)%13-1 < term.length := by
          have a := (List.getElem?_eq_some_iff.mp hx).1
          simp only [List.length_cons] at a
          omega
        let a : Fin old.length := ⟨(s-1)%13-1,termLen ▸ iFit⟩
        let lit : {a // a ∈ old} := ⟨old.get a,List.get_mem ..⟩
        have xVal : term[a.val]'iFit = x := by
          have offset : (s-1)%13 = a.val+1 := by dsimp [a]; omega
          rw [offset,List.getElem?_cons_succ,List.getElem?_eq_getElem iFit,Option.some.injEq] at hx
          exact hx
        have oldFit : (s-1)%13-1 < (banks[b.val][(s-1)/13] : List ℕ).length := by
          rw [base,List.length_map,← termLen]
          exact iFit
        have oldVal := sourceLiteralQuery_eval p ordinary (k+d) bankQ mono literal z b.val
          ((s-1)/13) ((s-1)%13-1) full bVal mVal litVal inBanks sourceFit oldFit
        have wVal : (sourceLiteralQuery (k+d) bankQ mono literal).eval t z = wireName lit.val := by
          rw [oldVal]
          have entry := List.getElem_of_eq base oldFit
          exact entry.trans (by simp only [List.getElem_map]; rfl)
        have renamed := eliminatedLiteralQuery_ordered p ordinary v lit
          (sourceLiteralQuery (k+d) bankQ mono literal) bankQ mono z wVal bVal mVal
        simp only [zero,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false]
        rw [renamed,← xVal]
        have entry := List.getElem_of_eq relation iFit
        rw [entry]
        simp only [Elim.newTerm,List.getElem_map,List.getElem_attach,lit,List.get_eq_getElem]
        rfl


private theorem optionalBytes {α : Type} (f : α → Option ℕ) (xs : List α) :
    xs.flatMap (fun i => ((f i).map putNat).getD []) = (xs.filterMap f).flatMap putNat := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

private theorem bankFieldBytes (bank : List (List ℕ)) (bound : ∀ term ∈ bank, term.length ≤ 12) :
    (List.range (1+bank.length*13)).flatMap (fun i => ((bankFieldSpec bank i).map putNat).getD []) =
      putBank bank := by
  rw [optionalBytes, Nat.add_comm 1, List.range_succ_eq_map]
  simp only [List.filterMap_cons,bankFieldSpec,ite_true,List.filterMap_map,Function.comp_def,
    Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.flatMap_cons,putBank,putList]
  congr 1
  rw [filterMap_grouped bank.length 13 (by decide) (fun k i =>
    bank[k]?.bind fun xs => (xs.length :: xs)[i]?)]
  have group (is : List ℕ) :
      ∀ (admissible : ∀ i ∈ is, i < bank.length),
      (is.flatMap (fun j => (List.range 13).filterMap (fun i =>
        bank[j]?.bind fun xs => (xs.length :: xs)[i]?))).flatMap putNat =
      (is.flatMap (fun j => ((bank[j]?).map putTerm).getD [])) := by
    induction is with
    | nil => simp
    | cons j is ih =>
      intro admitted
      have hj : j < bank.length := admitted j (by simp)
      have bd : (bank[j].length :: bank[j]).length ≤ 13 := by
        simpa only [List.length_cons] using Nat.succ_le_succ (bound bank[j] (List.getElem_mem hj))
      simp only [List.flatMap_cons,List.flatMap_append,List.getElem?_eq_getElem hj,Option.bind_some,
        filterMap_range_getElem _ _ bd,Option.map_some,Option.getD_some,ih (fun j h => admitted _ (by simp [h])),
        putTerm,putList]
  rw [group _ (fun i mi => List.mem_range.mp mi)]
  have raw : (List.range bank.length).flatMap (fun j => ((bank[j]?).map putTerm).getD [])
      = ((List.range bank.length).filterMap (fun j => bank[j]?)).flatMap putTerm := by
    induction List.range bank.length with
    | nil => simp
    | cons j is ih => cases h : bank[j]? <;> simp [h,ih]
  rw [raw,filterMap_range_getElem _ _ le_rfl]

private theorem eliminatedBank_degree {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (b : Fin (tapeRelayBanks p).length)
    (banksFit : b.val < (orderedEliminatedBanks p).length) :
    ∀ x ∈ (orderedEliminatedBanks p)[b.val], (x : List ℕ).length ≤ 12 := by
  intro x mem
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp mem
  have hmono : m < ((tapeRelayBanks p).get b).length := (eliminatedBank_length p b) ▸ hm
  let v : OccurrenceGraph.Site (orderedRelayChain p).banks := ⟨b,⟨m,hmono⟩⟩
  have nfit : b.val < (numericSeedBanks (tapeRelayBanks p)).length := by
    simpa only [numericSeedBanks,List.length_map] using b.isLt
  have mfit : m < ((numericSeedBanks (tapeRelayBanks p))[b.val] : List (List ℕ)).length := by
    simpa only [numericSeedBanks,List.getElem_map,List.length_map,List.get_eq_getElem] using hmono
  have oldDeg := tapeRelayBanks_degree p ordinary _ (List.getElem_mem nfit) _ (List.getElem_mem mfit)
  rw [bankCoordinate_equality p v,List.length_map] at oldDeg
  rw [orderedEliminatedBanks_at p v]
  simpa only [Elim.newTerm,List.length_map,List.length_attach] using oldDeg

theorem eliminatedBankSerializer_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin (tapeRelayBanks p).length) (room : b.val < ((encode p).bits.length+2)^k) :
    indexedOutput k (eliminatedBankSerializer k) (Input.ofList (encode p).bits) b.val =
      Input.ofList (putBank ((orderedEliminatedBanks p)[b.val]'(by
        rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact b.isLt))) := by
  let t := Input.ofList (encode p).bits
  have hb : b.val < (orderedEliminatedBanks p).length := by
    rw [orderedEliminatedBanks_length,← tapeRelayBanks_length p]; exact b.isLt
  let bank := (orderedEliminatedBanks p)[b.val]
  have old : b.val < (numericSeedBanks (tapeRelayBanks p)).length := by
    simpa only [numericSeedBanks,List.length_map] using b.isLt
  have bankLen : ((tapeRelayBanks p).get b).length = bank.length := (eliminatedBank_length p b).symm
  have baseLen : ((numericSeedBanks (tapeRelayBanks p))[b.val] : List (List ℕ)).length = bank.length := by
    rw [← bankLen]
    simp only [numericSeedBanks,List.getElem_map,List.length_map,List.get_eq_getElem]
  have count : (fieldCount k).eval t b.val = 1+bank.length*13 := by
    have h : (bankSizeQuery k (positionQuery k)).eval t b.val =
        ((numericSeedBanks (tapeRelayBanks p))[b.val] : List (List ℕ)).length :=
      bankSizeQuery_eval p ordinary k (positionQuery k) b.val b.val room
        (positionQuery_eval _ _ _ room) old
    change (smallQuery 1).eval t b.val + (bankSizeQuery k (positionQuery k)).eval t b.val *
      (smallQuery 13).eval t b.val = _
    rw [smallQuery_eval,smallQuery_eval,h,baseLen]
  have stride : (bankStride k).eval t b.val = (t.length+2)^(eliminatedField k false).outputDegree := by
    simp [bankStride,packAddress_eval,addressOf]
  rw [eliminatedBankSerializer,maskedUnaryBank_output _ _ _ _ _ _ _ room
    (by rw [stride]; exact Nat.pow_pos (by omega))
    (fun i _ _ => by rw [stride]; exact (eliminatedField k false).eval_lt _ _),
    count,← bankFieldBytes bank (eliminatedBank_degree p ordinary b hb)]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro s hs
  have sFits := List.mem_range.mp hs
  rw [← bankLen] at sFits
  obtain ⟨keep,value⟩ := bankFields_eval p ordinary k b s room sFits
  rw [keep]
  cases h : bankFieldSpec bank s with
  | none => simp
  | some x => simp [value x h]

def ordinaryEliminatedBankCount : Query := .arithAt .add sourceDepthQuery (smallQuery 1)

def ordinaryEliminatedBanks : Transducer :=
  indexedRecordList ordinaryEliminatedBankCount
    (eliminatedBankSerializer ordinaryEliminatedBankCount.outputDegree)

theorem ordinaryEliminatedBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryEliminatedBanks.output (Input.ofList (encode p).bits) =
      nestedNameTape (orderedEliminatedBanks p) := by
  let count := ordinaryEliminatedBankCount
  let t := Input.ofList (encode p).bits
  let banks := orderedEliminatedBanks p
  have size : count.eval t 0 = banks.length := by
    have header : sourceDepthQuery.eval t 0 = p.length := by
      simpa only [t,encode,List.length_map] using (sourceHeader_eval (encode p) 0).2
    change sourceDepthQuery.eval t 0+(smallQuery 1).eval t 0 = _
    rw [header,smallQuery_eval,show banks.length = _ from orderedEliminatedBanks_length p]
  rw [ordinaryEliminatedBanks,indexedRecordList_output,size,nestedNameTape,putList]
  apply congrArg (fun xs => Input.ofList (putNat banks.length++xs))
  have rows : (List.range banks.length).map
      (fun j => (indexedOutput count.outputDegree (eliminatedBankSerializer count.outputDegree) t j).toList) =
      banks.map putBank := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    have hb : j < banks.length := by simpa only [List.length_map] using h₂
    have old : j < (tapeRelayBanks p).length := by
      simpa only [banks,orderedEliminatedBanks_length,tapeRelayBanks_length] using hb
    have fit : j < (t.length+2)^count.outputDegree := hb.trans (size ▸ count.eval_lt t 0)
    simp only [List.getElem_map,List.getElem_range]
    rw [eliminatedBankSerializer_output p ordinary count.outputDegree ⟨j,old⟩ fit,Input.toList_ofList]
  exact congrArg List.flatten rows

theorem ordinaryEliminatedBanks_workspace :
    ∃ C : ℕ, ∀ size, ordinaryEliminatedBanks.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,ordinaryEliminatedBanks.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalOrdinaryElimination
