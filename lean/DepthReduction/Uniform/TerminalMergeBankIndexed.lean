module

public import DepthReduction.Uniform.TerminalMergeCandidateSwitchGuard
public import DepthReduction.Uniform.TerminalOrdinaryEliminationFrame

/-! # Indexed compaction of candidate monomials

A bank request and a local candidate ordinal share a packed address.
The same candidate queries count the live monomials and emit their
fields in order. The serialized bank can be selected at runtime,
including when its source tape is itself the output of another pass.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open CircuitCode TerminalNameFlatten TerminalSeedSerialize TerminalSerializedChain
  TerminalOrdinaryElimination ShorProductCoefficientStream ShorProductExtensionPacking
  ShorCRTBankRank ShorWideStream

def indexedBankLive (k : ℕ) (count : Query) (candidate : TermQuery) : Query :=
  emittedRowsCount k count (lessQuery (smallQuery 0) candidate.arity)

def indexedBankFields (count : Query) : Query := .arithAt .mul count (smallQuery 5)

def indexedBankField (k : ℕ) (count : Query) (candidate : TermQuery) (keep : Bool) : Query :=
  let degree := (indexedBankFields count).outputDegree
  let code := packedOffset k degree
  let bank := packedRequest k degree
  let slot := Query.arithAt .div code (smallQuery 5)
  let field := Query.arithAt .mod code (smallQuery 5)
  let request := packAddress count.outputDegree bank slot
  let d := k+count.outputDegree
  let query := if keep then termFieldPresent d candidate else termFieldValue d candidate
  .reindex query (packAddress termFieldCount.outputDegree request field)

def indexedCandidateBank (k : ℕ) (count : Query) (candidate : TermQuery) : Transducer :=
  let value := indexedBankField k count candidate false
  indexedJoin k (indexedUnaryValue k (indexedBankLive k count candidate))
    (maskedUnaryBank k (indexedBankFields count)
      (packAddress value.outputDegree (smallQuery 1) (smallQuery 0))
      (indexedBankField k count candidate true) value)

private theorem fieldCount_eval (count : Query) (t : Input) (b : ℕ) :
    (indexedBankFields count).eval t b = count.eval t b * 5 := by
  simp only [indexedBankFields,Query.eval,Arith.eval,smallQuery_eval]

private theorem packedTerm_lt (k d : ℕ) (t : Input) (b j : ℕ)
    (hb : b < (t.length+2)^k) (hj : j < (t.length+2)^d) :
    addressOf t d b j < (t.length+2)^(k+d) := by
  simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt hb] using
    Query.requestAddress_lt (degree := k) (request := b) hj

private theorem indexedBankField_eval (k : ℕ) (count : Query) (candidate : TermQuery)
    (t : Input) (b f : ℕ) (hb : b < (t.length+2)^k) (hf : f < count.eval t b*5)
    (keep : Bool) :
    let d := k+count.outputDegree
    let idx := addressOf t count.outputDegree b (f/5)
    (indexedBankField k count candidate keep).eval t (addressOf t (indexedBankFields count).outputDegree b f) =
      (if keep then termFieldPresent d candidate else termFieldValue d candidate).eval t
        (addressOf t termFieldCount.outputDegree idx (f%5)) := by
  let d := (indexedBankFields count).outputDegree
  let pos := addressOf t d b f
  have hcap : f < (t.length+2)^d := hf.trans (fieldCount_eval count t b ▸ (indexedBankFields count).eval_lt t b)
  obtain ⟨request,offset⟩ := packedSplit_eval k d t b f hb hcap
  change (if keep then termFieldPresent _ candidate else termFieldValue _ candidate).eval t
    ((packAddress termFieldCount.outputDegree
      (packAddress count.outputDegree (packedRequest k d)
        (.arithAt .div (packedOffset k d) (smallQuery 5)))
      (.arithAt .mod (packedOffset k d) (smallQuery 5))).eval t pos) = _
  simp only [pos,packAddress_eval,request,offset,Query.eval,Arith.eval,smallQuery_eval]

private theorem liveCount_eval {α : Type} (k : ℕ) (count : Query) (candidate : TermQuery)
    (t : Input) (b slots : ℕ) (hb : b < (t.length+2)^k)
    (spec : ℕ → Option (List α)) (name : α → ℕ)
    (size : count.eval t b = slots)
    (matched : ∀ s < slots,
      candidate.Matches t (addressOf t count.outputDegree b s) name (spec s)) :
    (indexedBankLive k count candidate).eval t b = ((List.range slots).filterMap spec).length := by
  let q := lessQuery (smallQuery 0) candidate.arity
  let m := indexedOutput k ⟨count,q⟩ t b
  have len : m.length = slots := by
    change count.eval t (b % (t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt hb,size]
  change countOuter.eval m 0 = _
  rw [countOuter_eval,hits,len]
  have cards : (Finset.filter (fun i => m.read i = true) (Finset.range slots)).card =
      ((List.range slots).filter m.read).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter m.read)]
    congr 1
    ext i
    simp
  rw [cards]
  have flag (i : ℕ) (hi : i ∈ List.range slots) : m.read i = (spec i).isSome := by
    have inside := List.mem_range.mp hi
    rw [Input.read,dite_eq_left (len ▸ inside)]
    change (q.eval t (Query.requestAddress k count.outputDegree t.length b i)).testBit 0 = _
    rw [show Query.requestAddress k count.outputDegree t.length b i = addressOf t count.outputDegree b i by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt hb]]
    have check := matched i inside
    dsimp only [q]
    rw [lessQuery_eval,smallQuery_eval]
    cases h : spec i with
    | none =>
      simp only [h,TermQuery.Matches] at check
      simp [check]
    | some xs =>
      simp only [h,TermQuery.Matches] at check
      simp [check.1,check.2.2.1]
  rw [List.filter_congr flag]
  have tally := congrArg List.length
    (List.map_filterMap_some_eq_filter_map_isSome (f := spec) (l := List.range slots))
  simpa only [List.length_map,List.filter_map,Function.comp_def] using tally.symm

private theorem groupedFields {α : Type} (slots : ℕ) (spec : ℕ → Option (List α))
    (name : α → ℕ) (small : ∀ j < slots, ∀ xs, spec j = some xs → xs.length ≤ 4) :
    ((List.range (slots*5)).filterMap (fun f =>
      (spec (f/5)).bind (fun xs => (xs.length :: xs.map name)[f%5]?))).flatMap putNat =
      ((List.range slots).filterMap spec).flatMap (fun xs => putTerm (xs.map name)) := by
  rw [filterMap_grouped slots 5 (by decide) (fun s i =>
    (spec s).bind (fun xs => (xs.length :: xs.map name)[i]?))]
  have go (js : List ℕ) (all : ∀ j ∈ js, j < slots) :
      (js.flatMap (fun j => (List.range 5).filterMap (fun i =>
        (spec j).bind (fun xs => (xs.length :: xs.map name)[i]?)))).flatMap putNat =
      (js.filterMap spec).flatMap (fun xs => putTerm (xs.map name)) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have tail := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
      cases e : spec j with
      | none => simp [e,tail]
      | some xs =>
        have fit : (xs.length :: xs.map name).length ≤ 5 := by
          simpa only [List.length_cons,List.length_map] using Nat.succ_le_succ (small j (all j (by simp)) xs e)
        have row := filterMap_range_getElem (xs.length :: xs.map name) 5 fit
        simp [e,row,tail,putTerm,putList,List.flatMap_append,List.flatMap_map]
  exact go _ (fun _ => List.mem_range.mp)

set_option maxHeartbeats 600000 in
theorem indexedCandidateBank_output {α : Type} (k : ℕ) (count : Query) (candidate : TermQuery)
    (t : Input) (b slots : ℕ) (hb : b < (t.length+2)^k)
    (spec : ℕ → Option (List α)) (name : α → ℕ)
    (size : count.eval t b = slots)
    (matched : ∀ j < slots,
      candidate.Matches t (addressOf t count.outputDegree b j) name (spec j)) :
    indexedOutput k (indexedCandidateBank k count candidate) t b =
      Input.ofList (putBank (((List.range slots).filterMap spec).map (List.map name))) := by
  let countF := indexedBankFields count
  let keep := indexedBankField k count candidate true
  let value := indexedBankField k count candidate false
  let stride := packAddress value.outputDegree (smallQuery 1) (smallQuery 0)
  let d := count.outputDegree
  have strideEq : stride.eval t b = (t.length+2)^value.outputDegree := by simp [stride,packAddress_eval,addressOf]
  have fields : countF.eval t b = slots*5 := by dsimp only [countF]; rw [fieldCount_eval,size]
  change indexedOutput k (indexedJoin k (indexedUnaryValue k (indexedBankLive k count candidate))
    (maskedUnaryBank k countF stride keep value)) t b = _
  rw [indexedJoin_output _ _ _ _ _ hb,indexedUnaryValue_output _ _ _ _ hb,
    liveCount_eval k count candidate t b slots hb spec name size matched,
    maskedUnaryBank_output k countF stride keep value t b hb
      (by rw [strideEq]; exact Nat.pow_pos (by omega))
      (fun _ _ _ => by rw [strideEq]; exact value.eval_lt _ _),fields,Input.append_ofList]
  simp only [putBank,putList,List.length_map,List.flatMap_map]
  apply congrArg (fun bs => Input.ofList (putNat ((List.range slots).filterMap spec).length++bs))
  rw [← groupedFields slots spec name (fun j hj xs e => by
    have h := matched j hj
    rw [e] at h
    exact h.2.1)]
  let fieldSpec := fun f => (spec (f/5)).bind (fun xs => (xs.length :: xs.map name)[f%5]?)
  have emit (f : ℕ) (hf : f ∈ List.range (slots*5)) :
      (if 0 < keep.eval t (addressOf t countF.outputDegree b f) then
        putNat (value.eval t (addressOf t countF.outputDegree b f)) else []) =
        ((fieldSpec f).map putNat).getD [] := by
    have hmul := List.mem_range.mp hf
    have hterm : f/5 < slots := by omega
    have hcap : f/5 < (t.length+2)^d := hterm.trans (size ▸ count.eval_lt _ _)
    let idx := addressOf t d b (f/5)
    have fit := packedTerm_lt k d t b (f/5) hb hcap
    have fd : f%5 < 5 := by omega
    have hbig : f < count.eval t b*5 := by rwa [size]
    have row := matched (f/5) hterm
    have kp := indexedBankField_eval k count candidate t b f hb hbig true
    have vp := indexedBankField_eval k count candidate t b f hb hbig false
    change keep.eval t _ = (termFieldPresent (k+d) candidate).eval t
      (addressOf t termFieldCount.outputDegree idx (f%5)) at kp
    change value.eval t _ = (termFieldValue (k+d) candidate).eval t
      (addressOf t termFieldCount.outputDegree idx (f%5)) at vp
    rw [kp,vp,termFieldPresent_eval _ _ _ _ _ fit fd,termFieldValue_eval _ _ _ _ _ fit fd]
    cases h : spec (f/5) with
    | none =>
      simp only [h,TermQuery.Matches] at row
      simp [fieldSpec,h,show candidate.arity.eval t idx = 0 from row,idx,d]
    | some xs =>
      simp only [h,TermQuery.Matches] at row
      obtain ⟨positive,_,arity,literals⟩ := row
      rw [arity]
      let off := f%5
      change (if 0 < (decide (0 < xs.length) && decide (off < xs.length+1)).toNat then
        putNat (if off = 0 then xs.length else (candidate.literal ⟨off-1,by omega⟩).eval t idx) else []) =
        ((fieldSpec f).map putNat).getD []
      have offFit : off < 5 := fd
      by_cases hz : off = 0
      · simp [fieldSpec,h,show f%5 = 0 from hz,hz,positive]
      · let l := off-1
        have offEq : off = l+1 := by dsimp only [l]; omega
        have eq : f%5 = l+1 := offEq
        have jEq : (candidate.literal ⟨off-1,by omega⟩).eval t idx =
            (candidate.literal ⟨l,by omega⟩).eval t idx := rfl
        rw [ite_eq_right hz,jEq]
        by_cases inside : l < xs.length
        · have pass : off < xs.length+1 := by omega
          have hl : l < 4 := by omega
          have entry : (candidate.literal ⟨l,hl⟩).eval t idx = name xs[l] :=
            literals ⟨l,hl⟩ xs[l] (List.getElem?_eq_getElem inside)
          simp [fieldSpec,h,eq,positive,pass,entry,List.getElem?_eq_getElem inside]
        · have fail : ¬ off < xs.length+1 := by omega
          simp [fieldSpec,h,eq,positive,fail,List.getElem?_eq_none (Nat.le_of_not_gt inside)]
  rw [List.flatMap_congr emit]
  change (List.range (slots*5)).flatMap (fun f => ((fieldSpec f).map putNat).getD []) =
    ((List.range (slots*5)).filterMap fieldSpec).flatMap putNat
  induction List.range (slots*5) with
  | nil => rfl
  | cons f fs ih =>
    cases h : fieldSpec f <;> simp [h,ih]

end DepthReduction.Uniform.TerminalMergeSchedule
