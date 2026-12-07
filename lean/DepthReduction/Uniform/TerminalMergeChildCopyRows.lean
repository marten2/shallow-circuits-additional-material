module

public import DepthReduction.Uniform.TerminalMergeChildCopyAddress
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit read-only elimination fanout and Hadamard clocks

Each live control contributes a single native fanout with a variable-length
list of copy targets. The copy Hadamards use exactly those same addresses.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Paper.Composition TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalOrdinaryElimination TerminalMergeChildElimination ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

abbrev eliminationCopyOwner (key : ℕ) := (Nat.unpair (Nat.unpair key).2).1

@[simp] theorem eliminationCopyOwner_key {c : ActiveChain} (name : c.Name → ℕ) (x : Elim.roCopies c) :
    eliminationCopyOwner (eliminationCopyKey name x) = name x.val.1.val := by
  simp [eliminationCopyOwner,eliminatedName]

@[no_expose] def eliminationCopyOwnerAt (key : Query) : Query := firstAt (secondAt key)

theorem eliminationCopyOwnerAt_eval (key : Query) (t : Input) (i : ℕ) :
    (eliminationCopyOwnerAt key).eval t i = eliminationCopyOwner (key.eval t i) := by
  rw [eliminationCopyOwnerAt,firstAt_eval,secondAt_eval]

/-- The selected numeric keys for a particular old control. -/
def eliminationTargets (c : ActiveChain) (name : c.Name → ℕ) (limit control : ℕ) : List ℕ :=
  (eliminationCopyRoster c name limit).filter (fun x => eliminationCopyOwner x == control)

/-- Re-read the same eliminated cuts for each control, using the outer request
for the control key and the inner request for the candidate copy key. -/
@[no_expose] def eliminationTargetsAt (k : ℕ) (post : Transducer) (oldWidth control : Query) : Transducer :=
  let length := eliminationCopyLimit post
  let d := length.outputDegree
  let candidate := packedOffset k d
  let request := packedRequest k d
  let flag := andQuery (eliminationCopyFlag post candidate)
    (eqQuery (eliminationCopyOwnerAt candidate) (.reindex control request))
  let value := eliminationCopyAddress (k+d) post oldWidth candidate
  emittedRowsNames k length flag value

set_option maxHeartbeats 400000 in
theorem eliminationTargetsAt_output (k : ℕ) (post : Transducer) (oldWidth control : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name)) :
    let n := (post.output t).length+1
    let rank := (eliminationCopyRoster c name n).idxOf
    indexedOutput k (eliminationTargetsAt k post oldWidth control) t r =
      Input.ofList (putTerm ((eliminationTargets c name n (control.eval t r)).map
        (fun i => oldWidth.eval t 0 + rank i))) := by
  classical
  intro n rank
  let limit := eliminationCopyLimit post
  let d := limit.outputDegree
  let off := packedOffset k d
  let req := packedRequest k d
  let flag := andQuery (eliminationCopyFlag post off) (eqQuery (eliminationCopyOwnerAt off) (.reindex control req))
  let val := eliminationCopyAddress (k+d) post oldWidth off
  let chosen (i : ℕ) := decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = i) &&
    (eliminationCopyOwner i == control.eval t r)
  have cap : limit.eval t r = n := eliminationCopyLimit_eval ..
  have slot (i : ℕ) (hi : i < n) : i < (t.length+2)^d := hi.trans (cap ▸ limit.eval_lt t r)
  have select (i : ℕ) (hi : i < n) :
      flag.eval t (addressOf t d r i) = (chosen i).toNat := by
    obtain ⟨parent,slotEq⟩ := packedSplit_eval k d t r i room (slot i hi)
    have localFits : off.eval t (addressOf t d r i) < (post.output t).length+1 := by rw [slotEq]; exact hi
    have testCopy := eliminationCopyFlag_eval post off t (addressOf t d r i) c name inj hd postEq localFits
    rw [slotEq] at testCopy
    have testOwner : (eqQuery (eliminationCopyOwnerAt off) (.reindex control req)).eval t (addressOf t d r i) =
        (eliminationCopyOwner i == control.eval t r).toNat := by
      rw [eqQuery_eval,eliminationCopyOwnerAt_eval,slotEq]
      change (decide (eliminationCopyOwner i = control.eval t (req.eval t (addressOf t d r i)))).toNat = _
      rw [parent]
      apply congrArg Bool.toNat
      exact Bool.eq_iff_iff.mpr (by simp)
    exact andQuery_eval testCopy testOwner
  have maskIn (i : ℕ) (hi : i < limit.eval t r) : flag.eval t (addressOf t d r i) ≤ 1 := by
    rw [select i (cap ▸ hi)]
    exact Bool.toNat_le _
  have all := emittedRowsNames_output k limit flag val t r room maskIn
  let v := indexedOutput k ⟨limit,flag⟩ t r
  have lengthEq : v.length = n := by
    change limit.eval t (r % (t.length+2)^k) = n
    rw [Nat.mod_eq_of_lt room,cap]
  have read (i : ℕ) (hi : i ∈ List.range n) : v.read i = chosen i := by
    have fit : i < n := List.mem_range.mp hi
    rw [Input.read,dite_eq_left (lengthEq ▸ fit)]
    change (flag.eval t (Query.requestAddress k d t.length r i)).testBit 0 = _
    rw [show Query.requestAddress k d t.length r i = addressOf t d r i by
      simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt room],select i fit]
    cases chosen i <;> rfl
  have eqList : selected v v.length = eliminationTargets c name n (control.eval t r) := by
    unfold selected eliminationTargets eliminationCopyRoster
    rw [lengthEq,List.filter_congr read,List.filter_filter]
    apply List.filter_congr
    intro j _
    exact Bool.and_comm _ _
  change indexedOutput k (emittedRowsNames k limit flag val) t r = _
  rw [all,show selected v v.length = _ from eqList]
  apply congrArg (fun as => Input.ofList (putTerm as))
  apply List.map_congr_left
  intro i hi
  have inBank := (eliminationCopyRoster_mem name n i).mp (List.mem_filter.mp hi).1
  obtain ⟨fit,x,exactCopy⟩ := inBank
  let a := addressOf t d r i
  have packed : a < (t.length+2)^(k+d) := by
    simpa only [a,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := k) (request := r) (slot i fit)
  have reqCopy : off.eval t a = eliminationCopyKey name x :=
    (packedSplit_eval k d t r i room (slot i fit)).2.trans exactCopy.symm
  exact (eliminationCopyAddress_eval (k+d) post oldWidth off t a packed c name inj hd postEq x reqCopy).trans
    (congrArg (fun z => oldWidth.eval t 0 + rank z) exactCopy)

/-- A raw clock containing exactly the private copy Hadamards. -/
@[no_expose] def eliminationHadamardRow (post : Transducer) (oldWidth : Query) : Transducer :=
  let count := eliminationCopyLimit post
  let k := count.outputDegree
  let key := positionQuery k
  let dest := eliminationCopyAddress k post oldWidth key
  let payload := indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k dest)
  selectedGateRowSerializer count (eliminationCopyFlag post key) payload

theorem eliminationHadamardRow_output (post : Transducer) (oldWidth : Query) (t : Input)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name)) :
    let n := (post.output t).length+1
    let list := eliminationCopyRoster c name n
    (eliminationHadamardRow post oldWidth).output t = Input.ofList (putList putGate
      (list.map (fun i => GateCode.H (oldWidth.eval t 0 + list.idxOf i)))) := by
  classical
  intro n list
  let count := eliminationCopyLimit post
  let k := count.outputDegree
  let key := positionQuery k
  let dest := eliminationCopyAddress k post oldWidth key
  let payload := indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k dest)
  have exactCount : count.eval t 0 = n := eliminationCopyLimit_eval ..
  let codes (i : ℕ) := if ∃ x : Elim.roCopies c, eliminationCopyKey name x = i then
    [GateCode.H (oldWidth.eval t 0 + list.idxOf i)] else []
  have room (i : Fin (count.eval t 0)) : i.val < (t.length+2)^k := i.isLt.trans (count.eval_lt t 0)
  have selected (i : Fin (count.eval t 0)) :
      (eliminationCopyFlag post key).eval t i.val = (decide (codes i.val ≠ [])).toNat := by
    have inside : i.val < n := exactCount ▸ i.isLt
    have p := positionQuery_eval k t i.val (room i)
    have pk : key.eval t i.val < (post.output t).length+1 := by rw [p]; exact inside
    rw [eliminationCopyFlag_eval post key t i.val c name inj hd postEq pk,p]
    by_cases h : ∃ x : Elim.roCopies c, eliminationCopyKey name x = i.val <;> simp [codes,h]
  have atMost (i : Fin (count.eval t 0)) : (codes i.val).length ≤ 1 := by
    dsimp only [codes]
    split <;> simp
  have content (i : Fin (count.eval t 0)) (ne : codes i.val ≠ []) :
      indexedOutput k payload t i.val = Input.ofList ((codes i.val).flatMap putGate) := by
    have some : ∃ x : Elim.roCopies c, eliminationCopyKey name x = i.val := by
      by_contra absent
      exact ne (ite_eq_right absent)
    obtain ⟨x,seen⟩ := some
    have exactCopy : key.eval t i.val = eliminationCopyKey name x :=
      (positionQuery_eval k t i.val (room i)).trans seen.symm
    rw [show codes i.val = [_] by exact ite_eq_left ⟨x,seen⟩,List.flatMap_singleton]
    rw [show payload = _ from rfl,indexedJoin_output _ _ _ _ _ (room i),
      indexedUnaryValue_output _ _ _ _ (room i),indexedUnaryValue_output _ _ _ _ (room i),
      smallQuery_eval,eliminationCopyAddress_eval k post oldWidth key t i.val (room i) c name inj hd postEq x exactCopy,
      seen,Input.append_ofList]
    rfl
  rw [eliminationHadamardRow,selectedGateRowSerializer_output count _ payload t (fun i => codes i.val)
    selected atMost content]
  apply congrArg (fun xs => Input.ofList (putList putGate xs))
  rw [← List.flatMap_map,List.map_coe_finRange_eq_range,exactCount]
  change ((List.range n).flatMap codes) = _
  let gate (i : ℕ) := GateCode.H (oldWidth.eval t 0 + list.idxOf i)
  change (List.range n).flatMap codes = list.map gate
  have same (xs : List ℕ) : xs.flatMap codes =
      (xs.filter fun i => decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = i)).map gate := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      by_cases found : ∃ x : Elim.roCopies c, eliminationCopyKey name x = i <;>
        simp [codes,gate,found,ih]
  exact same (List.range n)

/-- The gate payload starts with one opcode and control address, then the
counted target list emitted by the nested scan. -/
@[no_expose] def eliminationFanoutAt (k : ℕ) (post : Transducer)
    (oldWidth control address : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 4)) <|
    indexedJoin k (indexedUnaryValue k address) <|
      eliminationTargetsAt k post oldWidth control

@[no_expose] def eliminationFanoutFlag (k : ℕ) (post : Transducer) (oldWidth control : Query) : Query :=
  let targets := eliminationTargetsAt k post oldWidth control
  lessQuery (smallQuery 0) (.pullbackAt k logicalWidthQuery targets.lengthQuery targets.bitQuery)

/-- Exactly one fanout per old wire with a nonempty target set. The control
address resolver receives the numeric source descriptor as a query. -/
@[no_expose] def eliminationFanoutRow (post : Transducer) (oldWidth : Query)
    (address : ℕ → Query → Query) : Transducer :=
  let count := eliminationCopyLimit post
  let k := count.outputDegree
  let control := positionQuery k
  selectedGateRowSerializer count (eliminationFanoutFlag k post oldWidth control)
    (eliminationFanoutAt k post oldWidth control (address k control))

-- Keeping the numerical list separate gives the decoder the exact copy target
-- sets, including the empty rows when all old sites are already cut.
def eliminationFanoutCodes (c : ActiveChain) (name : c.Name → ℕ) (limit oldWidth : ℕ)
    (controlPosition : ℕ → ℕ) : List GateCode :=
  (List.range limit).flatMap fun src =>
    let copies := eliminationTargets c name limit src
    if copies = [] then [] else
      [.fanout (controlPosition src) (copies.map (fun x => oldWidth + (eliminationCopyRoster c name limit).idxOf x))]

set_option maxHeartbeats 420000 in
theorem eliminationFanoutRow_output (post : Transducer) (oldWidth : Query) (address : ℕ → Query → Query)
    (t : Input) (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name)) :
    let n := (post.output t).length+1
    let k := (eliminationCopyLimit post).outputDegree
    let src := address k (positionQuery k)
    (eliminationFanoutRow post oldWidth address).output t = Input.ofList (putList putGate
      (eliminationFanoutCodes c name n (oldWidth.eval t 0) (src.eval t))) := by
  classical
  intro n k src
  let count := eliminationCopyLimit post
  let ctrl := positionQuery k
  let targets := eliminationTargetsAt k post oldWidth ctrl
  let flag := eliminationFanoutFlag k post oldWidth ctrl
  let payload := eliminationFanoutAt k post oldWidth ctrl src
  let codes (i : ℕ) : List GateCode :=
    let copies := eliminationTargets c name n i
    if copies = [] then [] else [.fanout (src.eval t i) (copies.map fun x =>
      oldWidth.eval t 0 + (eliminationCopyRoster c name n).idxOf x)]
  have exactCount : count.eval t 0 = n := eliminationCopyLimit_eval ..
  have room (i : Fin (count.eval t 0)) : i.val < (t.length+2)^k := i.isLt.trans (count.eval_lt t 0)
  have bytes (i : Fin (count.eval t 0)) : indexedOutput k targets t i.val =
      Input.ofList (putTerm ((eliminationTargets c name n i.val).map fun x =>
        oldWidth.eval t 0 + (eliminationCopyRoster c name n).idxOf x)) := by
    have out := eliminationTargetsAt_output k post oldWidth ctrl t i.val (room i) c name inj hd postEq
    rw [positionQuery_eval k t i.val (room i)] at out
    exact out
  have selected (i : Fin (count.eval t 0)) : flag.eval t i.val = (decide (codes i.val ≠ [])).toNat := by
    change (lessQuery (smallQuery 0) (.pullbackAt k logicalWidthQuery targets.lengthQuery targets.bitQuery)).eval t i.val = _
    rw [lessQuery_eval,smallQuery_eval]
    change (decide (0 < logicalWidthQuery.eval (indexedOutput k targets t i.val) 0)).toNat = _
    rw [bytes,putTerm,putList,unaryHeader_eval,List.length_map]
    rcases empty : eliminationTargets c name n i.val with _ | ⟨x,xs⟩ <;> simp [codes,empty]
  have atMost (i : Fin (count.eval t 0)) : (codes i.val).length ≤ 1 := by
    dsimp only [codes]
    split <;> simp
  have content (i : Fin (count.eval t 0)) (ne : codes i.val ≠ []) :
      indexedOutput k payload t i.val = Input.ofList ((codes i.val).flatMap putGate) := by
    have notEmpty : eliminationTargets c name n i.val ≠ [] := by
      intro empty
      exact ne (ite_eq_left empty)
    change indexedOutput k (eliminationFanoutAt k post oldWidth ctrl src) t i.val = _
    rw [eliminationFanoutAt,indexedJoin_output _ _ _ _ _ (room i),indexedJoin_output _ _ _ _ _ (room i),
      indexedUnaryValue_output _ _ _ _ (room i),indexedUnaryValue_output _ _ _ _ (room i),smallQuery_eval]
    rw [show indexedOutput k (eliminationTargetsAt k post oldWidth ctrl) t i.val = _ from bytes i,
      Input.append_ofList,Input.append_ofList]
    simp only [codes,ite_eq_right notEmpty,List.flatMap_singleton]
    rfl
  rw [eliminationFanoutRow,selectedGateRowSerializer_output count flag payload t (fun i => codes i.val)
    selected atMost content]
  apply congrArg (fun xs => Input.ofList (putList putGate xs))
  rw [← List.flatMap_map,List.map_coe_finRange_eq_range,exactCount]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
