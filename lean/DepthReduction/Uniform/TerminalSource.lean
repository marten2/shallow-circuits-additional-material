module

public import DepthReduction.Uniform.SerializedScan
public import DepthReduction.TerminalChain

/-! # Bounded queries for the terminal bank's scatter clocks

The read-only tape stores the number of logical wires and one source
entry per private wire. Zero means unused, and entry `i+1` means a
copy of wire `i`. The output fields are computed by grouping these
entries, with no encoded fanout gate on the input tape. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSource

open Circuit CircuitCode SerializedScan

/-- Number the logical wires first and then the private copies. -/
def originTape (n : ℕ) (records : List ℕ) : Input :=
  Input.ofList (putNat n ++ putList putNat records)

/-- The ascending targets of one control's load or unload fanout. -/
def targetsFrom (control : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | base, a :: records =>
    if a = control+1 then base :: targetsFrom control (base+1) records
    else targetsFrom control (base+1) records

/-- The ranks below the old count have already been handled.
Other ranks still refer to the ordered targets of this suffix. -/
def suffixResult (control rank base seen answer : ℕ) (records : List ℕ) : ℕ :=
  if seen ≤ rank then ((targetsFrom control base records)[rank-seen]?).getD answer else answer

/-- The query packs a control and a target rank in base input length
plus one. Register 4 holds the next private address, register 5 counts
matches, and register 6 remembers the target at the requested rank. -/
def controlKey : Expr 8 := .arith .add clockIndex (.const 1)

def selectRank : Code 8 :=
  .branch (.arith .less (.reg 5) slotIndex) .skip
    (.branch (.arith .less slotIndex (.reg 5)) .skip (.set 6 (.reg 4)))

def matchSource : Code 8 :=
  .branch (.arith .less (.reg 3) controlKey) .skip
    (.branch (.arith .less controlKey (.reg 3)) .skip (.seq selectRank (bump 5)))

def originStep : Code 8 :=
  .seq (unary 0 3) (.seq matchSource (bump 4))

def scanOrigins : Code 8 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq (.set 4 (.reg 1)) (.repeat (.reg 2) originStep)))

/-- A fixed bounded machine returning a requested field of the scan.
Fields 5 and 6 give the number of targets and the ranked target. -/
def scatterQuery (field : Fin 8) : Query :=
  .counter ⟨7, 2, .seq scanOrigins (.set 0 (.reg field))⟩

private theorem evalLess {cap : ℕ} (t : Input) (pos : ℕ)
    (hc : 1 < cap) (s : Fin 8 → Fin cap) (a b : Expr 8) :
    ((Expr.arith .less a b).eval (by omega : 0 < cap) t pos s).val =
      if (a.eval (by omega : 0 < cap) t pos s).val < (b.eval (by omega : 0 < cap) t pos s).val
      then 1 else 0 := by
  change (Arith.eval .less _ _) % cap = _
  simp only [Arith.eval]
  split <;> simp [Nat.mod_eq_of_lt hc]

private theorem bump_val {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (r : Fin 8) (room : (s r).val+1 < cap) :
    (bump r).run (by omega : 0 < cap) input pos s =
      Function.update s r ⟨(s r).val+1, room⟩ := by
  simp [bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt room]

private theorem selectRank_run {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (rank : ℕ)
    (idx : (slotIndex.eval (by omega : 0 < cap) input pos s).val = rank) :
    selectRank.run (by omega : 0 < cap) input pos s =
      if (s 5).val = rank then Function.update s 6 (s 4) else s := by
  simp only [selectRank, Code.run, evalLess input pos hc, idx]
  change (if (if (s 5).val < rank then 1 else 0) = 0 then
      if (if rank < (s 5).val then 1 else 0) = 0 then
        Function.update s 6 (s 4) else s
      else s) = _
  rcases lt_trichotomy (s 5).val rank with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne.symm, h.not_gt]

private theorem matchSource_run {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (control rank : ℕ) (room : (s 5).val+1 < cap)
    (key : (controlKey.eval (by omega : 0 < cap) input pos s).val = control+1)
    (idx : (slotIndex.eval (by omega : 0 < cap) input pos s).val = rank) :
    matchSource.run (by omega : 0 < cap) input pos s =
      if (s 3).val = control+1 then
        Function.update (if (s 5).val = rank then Function.update s 6 (s 4) else s) 5
          ⟨(s 5).val+1, room⟩ else s := by
  have advance :
      (bump 5).run (by omega : 0 < cap) input pos
        ((selectRank.run (by omega : 0 < cap) input pos s)) =
      Function.update (if (s 5).val = rank then Function.update s 6 (s 4) else s) 5
        ⟨(s 5).val+1, room⟩ := by
    rw [selectRank_run input pos hc s rank idx]
    split
    · rw [bump_val input pos hc _ 5 (by simpa using room)]
      simp
    · exact bump_val input pos hc s 5 room
  simp only [matchSource, Code.run, evalLess input pos hc, key]
  change (if (if (s 3).val < control+1 then 1 else 0) = 0 then
      if (if control+1 < (s 3).val then 1 else 0) = 0 then
        (bump 5).run (by omega : 0 < cap) input pos (selectRank.run (by omega : 0 < cap) input pos s)
      else s
    else s) = _
  rw [advance]
  rcases lt_trichotomy (s 3).val (control+1) with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne.symm, h.not_gt]

private theorem originStep_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (control rank a : ℕ) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putNat a ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (addressFit : (s 4).val+1 < cap) (countFit : (s 5).val+1 < cap)
    (key : ∀ u : Fin 8 → Fin cap, (controlKey.eval (by omega : 0 < cap) input pos u).val = control+1)
    (idx : ∀ u : Fin 8 → Fin cap, (slotIndex.eval (by omega : 0 < cap) input pos u).val = rank) :
    let t := originStep.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putNat a).length ∧
    (t 4).val = (s 4).val+1 ∧
    (t 5).val = (s 5).val + (if a = control+1 then 1 else 0) ∧
    (t 6).val = if a = control+1 ∧ (s 5).val = rank then (s 4).val else (s 6).val := by
  let u := (unary 0 3).run (by omega : 0 < cap) input pos s
  obtain ⟨cursor, record, frame⟩ := unary_correct input pos hc s 0 3 (by decide)
    front suffix a tape fits start
  have val4 : u 4 = s 4 := frame 4 (by decide) (by decide)
  have val5 : u 5 = s 5 := frame 5 (by decide) (by decide)
  have val6 : u 6 = s 6 := frame 6 (by decide) (by decide)
  have val0 : (u 0).val = front.length + (putNat a).length := cursor
  have val3 : (u 3).val = a := record
  let v := matchSource.run (by omega : 0 < cap) input pos u
  have state := matchSource_run input pos hc u control rank (by simpa [val5] using countFit)
    (key u) (idx u)
  have next : originStep.run (by omega : 0 < cap) input pos s =
      Function.update v 4 ⟨(s 4).val+1, addressFit⟩ := by
    change (bump 4).run (by omega : 0 < cap) input pos v = _
    have v4 : v 4 = s 4 := by
      change matchSource.run _ input pos u 4 = _
      rw [state]
      split <;> (try split) <;> simpa using val4
    rw [bump_val input pos hc v 4 (by simpa [v4] using addressFit)]
    simp [v4]
  rw [next, show v = _ from state]
  simp only [val3, val4, val5]
  by_cases h : a = control+1
  · by_cases e : (s 5).val = rank <;> simp [h, e, val0, val6]
  · simp [h, val0, val5, val6]

private theorem suffixResult_cons (control rank base seen answer a : ℕ) (records : List ℕ) :
    suffixResult control rank base seen answer (a :: records) =
      suffixResult control rank (base+1) (seen + if a = control+1 then 1 else 0)
        (if a = control+1 ∧ seen = rank then base else answer) records := by
  by_cases hit : a = control+1
  · rcases lt_trichotomy seen rank with h | h | h
    · have step : rank-seen = (rank-(seen+1))+1 := by omega
      simp [suffixResult, targetsFrom, hit, h.ne, h.le, Nat.succ_le_of_lt h, step]
    · subst rank
      simp [suffixResult, targetsFrom, hit]
    · simp [suffixResult, hit, h.ne.symm, h.not_ge, show ¬ seen+1 ≤ rank by omega]
  · simp [suffixResult, targetsFrom, hit]

private theorem originSteps_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (control rank : ℕ) (records : List ℕ) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ records.flatMap putNat ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (addressFit : (s 4).val+records.length < cap) (countFit : (s 5).val+records.length < cap)
    (key : ∀ u : Fin 8 → Fin cap, (controlKey.eval (by omega : 0 < cap) input pos u).val = control+1)
    (idx : ∀ u : Fin 8 → Fin cap, (slotIndex.eval (by omega : 0 < cap) input pos u).val = rank) :
    let t := (originStep.run (by omega : 0 < cap) input pos)^[records.length] s
    (t 0).val = front.length + (records.flatMap putNat).length ∧
    (t 4).val = (s 4).val+records.length ∧
    (t 5).val = (s 5).val + (targetsFrom control (s 4).val records).length ∧
    (t 6).val = suffixResult control rank (s 4).val (s 5).val (s 6).val records := by
  induction records generalizing front s with
  | nil => simp [start, targetsFrom, suffixResult]
  | cons a records ih =>
    let u := originStep.run (by omega : 0 < cap) input pos s
    have head : input = Input.ofList (front ++ putNat a ++ (records.flatMap putNat ++ suffix)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨cur, addr, count, out⟩ := originStep_correct input pos hc s control rank a front
      (records.flatMap putNat ++ suffix) head fits start
      (by simp only [List.length_cons] at addressFit; omega)
      (by simp only [List.length_cons] at countFit; omega) key idx
    have tail : input = Input.ofList ((front ++ putNat a) ++ records.flatMap putNat ++ suffix) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨tcur, taddr, tcount, tout⟩ := ih u (front ++ putNat a) tail
      (by simpa only [List.length_append] using cur)
      (by rw [addr]; simp only [List.length_cons] at addressFit; omega)
      (by
        rw [count]
        simp only [List.length_cons] at countFit
        split <;> omega) key idx
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    refine ⟨by simpa only [List.length_append, Nat.add_assoc] using tcur, ?_, ?_, ?_⟩
    · rw [taddr, addr]
      omega
    · rw [tcount, addr, count]
      by_cases h : a = control+1
      · simp [targetsFrom, h]; omega
      · simp [targetsFrom, h]
    · rw [tout, addr, count, out, suffixResult_cons]

theorem originTape_length (n : ℕ) (records : List ℕ) :
    n+records.length+2 ≤ (originTape n records).length := by
  simp [originTape, Input.ofList, putNat, putList]
  omega

/-- The query position for a control and a rank within that control's
target list. -/
def scatterPosition (n : ℕ) (records : List ℕ) (control rank : ℕ) : ℕ :=
  control*((originTape n records).length+1)+rank

/-- The scan returns the target count and the requested target in
ascending private-coordinate order. An out-of-range rank returns zero. -/
theorem scatterQuery_eval (n : ℕ) (records : List ℕ) (control rank : ℕ)
    (hc : control < n) (hr : rank < (originTape n records).length+1) :
    let input := originTape n records
    let pos := scatterPosition n records control rank
    (scatterQuery 5).eval input pos = (targetsFrom control n records).length ∧
    (scatterQuery 6).eval input pos = ((targetsFrom control n records)[rank]?).getD 0 := by
  let input := originTape n records
  let pos := scatterPosition n records control rank
  let cap := (input.length+2)^3
  have hlen := originTape_length n records
  have capacity : input.length+1 < cap := by
    have pow : input.length+2 ≤ (input.length+2)^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have capOne : 1 < cap := by omega
  have fit : input.length < cap := by omega
  have posFit : pos < cap := by
    have next : control+1 ≤ input.length+1 := by
      change n+records.length+2 ≤ input.length at hlen
      omega
    calc
      pos < (control+1)*(input.length+1) := by
        change control*(input.length+1)+rank < _
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hr _
      _ ≤ (input.length+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ next
      _ < cap := by
        exact (Nat.pow_lt_pow_left (by omega : input.length+1 < input.length+2) (by decide : 2 ≠ 0)).trans_le
          (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have fields (s : Fin 8 → Fin cap) :
      (clockIndex.eval (by omega : 0 < cap) input pos s).val = control ∧
      (slotIndex.eval (by omega : 0 < cap) input pos s).val = rank :=
    packedIndices input control rank (by omega : 0 < cap) s capacity hr posFit
  have key (s : Fin 8 → Fin cap) : (controlKey.eval (by omega : 0 < cap) input pos s).val = control+1 := by
    change (((clockIndex.eval _ input pos s).val + 1 % cap) % cap) = _
    rw [(fields s).1, Nat.mod_eq_of_lt capOne, Nat.mod_eq_of_lt]
    change n+records.length+2 ≤ input.length at hlen
    omega
  let init : Fin 8 → Fin cap := fun _ => ⟨0, by omega⟩
  let u := (unary 0 1).run (by omega : 0 < cap) input pos init
  let v := (unary 0 2).run (by omega : 0 < cap) input pos u
  let s := Function.update v 4 (v 1)
  obtain ⟨uc, un, uf⟩ := unary_correct input pos capOne init 0 1 (by decide) []
    (putList putNat records) n (by simp [input, originTape]) fit rfl
  have head : input = Input.ofList (putNat n ++ putNat records.length ++ records.flatMap putNat) := by
    simp [input, originTape, putList, List.append_assoc]
  obtain ⟨vc, vl, vf⟩ := unary_correct input pos capOne u 0 2 (by decide) (putNat n)
    (records.flatMap putNat) records.length head fit (by simpa using uc)
  have sc : (s 0).val = (putNat n ++ putNat records.length).length := by
    simpa only [s, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4), List.length_append] using vc
  have sb : (s 4).val = n := by
    change (v 1).val = n
    rw [show v 1 = u 1 from vf 1 (by decide) (by decide)]
    exact un
  have sn : (s 5).val = 0 := by
    change (v 5).val = 0
    rw [show v 5 = u 5 from vf 5 (by decide) (by decide),
      show u 5 = init 5 from uf 5 (by decide) (by decide)]
  have sa : (s 6).val = 0 := by
    change (v 6).val = 0
    rw [show v 6 = u 6 from vf 6 (by decide) (by decide),
      show u 6 = init 6 from uf 6 (by decide) (by decide)]
  have goodTape : input =
      Input.ofList ((putNat n ++ putNat records.length) ++ records.flatMap putNat ++ []) := by
    simpa only [List.append_nil] using head
  have ended := originSteps_correct input pos capOne s control rank records
    (putNat n ++ putNat records.length) [] goodTape fit sc
    (by rw [sb]; change n+records.length+2 ≤ input.length at hlen; omega)
    (by rw [sn]; change n+records.length+2 ≤ input.length at hlen; omega) key
    (fun u => (fields u).2)
  have execute : scanOrigins.run (by omega : 0 < cap) input pos init =
      (originStep.run (by omega : 0 < cap) input pos)^[records.length] s := by
    simp only [scanOrigins, Code.run, Expr.eval]
    change (originStep.run _ input pos)^[(s 2).val] s = _
    rw [show (s 2).val = records.length by simpa [s] using vl]
  change (scanOrigins.run (by omega : 0 < cap) input pos init 5).val = _ ∧
    (scanOrigins.run (by omega : 0 < cap) input pos init 6).val = _
  rw [execute]
  exact ⟨by simpa only [sn, sb, Nat.zero_add] using ended.2.2.1,
    by simpa [sn, sb, sa, suffixResult] using ended.2.2.2⟩

private theorem targetsFrom_length_le (control base : ℕ) (records : List ℕ) :
    (targetsFrom control base records).length ≤ records.length := by
  induction records generalizing base with
  | nil => rfl
  | cons a records ih =>
    have h := ih (base+1)
    simp only [targetsFrom, List.length_cons]
    split <;> simp <;> omega

private theorem mem_targetsFrom (control base v : ℕ) (records : List ℕ) :
    v ∈ targetsFrom control base records ↔
      ∃ j : Fin records.length, records[j.val] = control+1 ∧ v = base+j.val := by
  induction records generalizing base with
  | nil => simp [targetsFrom]
  | cons a records ih =>
    simp only [List.length_cons, Fin.exists_fin_succ, Fin.val_zero, List.getElem_cons_zero,
      Nat.add_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : a = control+1
    · simp [targetsFrom, h, ih, Nat.add_right_comm, Nat.add_assoc]
    · simp [targetsFrom, h, ih, Nat.add_right_comm, Nat.add_assoc]

/-- Reconstruct the fanout target list from the numerical gate-field
machine. The result itself is not part of the machine's input. -/
def emittedTargets (n : ℕ) (records : List ℕ) (control : ℕ) : List ℕ :=
  let input := originTape n records
  let count := (scatterQuery 5).eval input (scatterPosition n records control 0)
  List.ofFn fun r : Fin count => (scatterQuery 6).eval input (scatterPosition n records control r.val)

theorem emittedTargets_eq (n : ℕ) (records : List ℕ) (control : ℕ) (hc : control < n) :
    emittedTargets n records control = targetsFrom control n records := by
  have count := (scatterQuery_eval n records control 0 hc (by omega)).1
  have tmax := targetsFrom_length_le control n records
  have raw := originTape_length n records
  simp only [emittedTargets, count, Fin.val_cast]
  calc
    _ = List.ofFn (fun r : Fin (targetsFrom control n records).length =>
          (targetsFrom control n records).get r) := by
      apply congrArg List.ofFn
      funext r
      have bound : r.val < (originTape n records).length+1 := by
        have lt := r.isLt
        omega
      exact ((scatterQuery_eval n records control r.val hc bound).2).trans (by
        rw [List.getElem?_eq_getElem r.isLt]; rfl)
    _ = _ := List.ofFn_get _

/-- Encode the source of every numbered private wire. -/
def originRecords {n m : ℕ} (src : Fin m → Option (Fin n)) : List ℕ :=
  List.ofFn fun j => (src j).elim 0 (fun i => i.val+1)

private theorem source_eq {n : ℕ} (src : Option (Fin n)) (a : Fin n) :
    src.elim 0 (fun i => i.val+1) = a.val+1 ↔ src = some a := by
  cases src <;> simp [Fin.ext_iff]

theorem emittedTargets_spec {n m : ℕ} (src : Fin m → Option (Fin n))
    (a : Fin n) (v : ℕ) :
    v ∈ emittedTargets n (originRecords src) a.val ↔
      ∃ j : Fin m, src j = some a ∧ v = n+j.val := by
  rw [emittedTargets_eq _ _ _ a.isLt, mem_targetsFrom]
  have len : (originRecords src).length = m := by simp [originRecords]
  have lookup (j : Fin (originRecords src).length) :
      (originRecords src)[j.val] = (src (Fin.cast len j)).elim 0 (fun i => i.val+1) := by
    simp only [originRecords, List.getElem_ofFn]
    rfl
  constructor
  · rintro ⟨j, record, eq⟩
    let k : Fin m := Fin.cast len j
    refine ⟨k, ?_, eq⟩
    rw [lookup] at record
    exact (source_eq _ _).mp record
  · rintro ⟨j, match_, eq⟩
    let k := Fin.cast len.symm j
    refine ⟨k, ?_, eq⟩
    rw [lookup, source_eq]
    exact match_

/-- The grouped output fields give exactly the physical target set of
the scatter fanout after the numbered block layout. -/
theorem emittedTargets_physical {n m : ℕ} (src : Fin m → Option (Fin n)) (a : Fin n) :
    (emittedTargets n (originRecords src) a.val).toFinset =
      ((Scatter.targets src a).map
        (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).toEmbedding).image Fin.val := by
  ext v
  rw [List.mem_toFinset, emittedTargets_spec, Finset.mem_image]
  constructor
  · rintro ⟨j, match_, rfl⟩
    refine ⟨Fin.natAdd n j, Finset.mem_map.mpr ⟨.inr j, ?_, ?_⟩, rfl⟩
    · simpa [Scatter.targets] using match_
    · exact finSumFinEquiv_apply_right j
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
    rcases j with i | i
    · simp [Scatter.targets] at hj
    · refine ⟨i, by simpa [Scatter.targets] using hj, ?_⟩
      change (finSumFinEquiv (Sum.inr i) : Fin (n+m)).val = _
      rw [finSumFinEquiv_apply_right]
      rfl

/-- Interpret the generated numeric targets as private wires in the
physical split layout. -/
def generatedGate {n m : ℕ} (src : Fin m → Option (Fin n)) (a : Fin n) :
    Gate (Fin n ⊕ Fin m) :=
  .fanout (.inl a)
    ((Finset.univ.filter (fun j : Fin m =>
      n+j.val ∈ emittedTargets n (originRecords src) a.val)).map Function.Embedding.inr)
    (by simp)

theorem generatedGate_eq {n m : ℕ} (src : Fin m → Option (Fin n)) (a : Fin n) :
    generatedGate src a = Scatter.gate src a := by
  suffices members :
      (Finset.univ.filter (fun j : Fin m =>
        n+j.val ∈ emittedTargets n (originRecords src) a.val)).map Function.Embedding.inr =
      Scatter.targets src a by
    simp [generatedGate, Scatter.gate, members]
  ext j
  cases j with
  | inl j => simp [Scatter.targets]
  | inr j =>
    simp only [Scatter.targets, Finset.mem_map, Function.Embedding.inr_apply,
      Sum.inr.injEq, exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [emittedTargets_spec]
    constructor
    · rintro ⟨i, hi, eq⟩
      have e : j = i := Fin.ext (by omega)
      exact e.symm ▸ hi
    · exact fun hj => ⟨j, hj, rfl⟩

/-- A whole layer of generated scatter gates, in ascending control
order. Every control has a slot, including those with empty fanout. -/
def generatedLayer {n m : ℕ} (src : Fin m → Option (Fin n)) : Layer (Fin n ⊕ Fin m) :=
  ⟨(List.finRange n).map (generatedGate src), by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (by
      intro a b h
      rw [generatedGate_eq, generatedGate_eq]
      exact Finset.disjoint_left.mpr fun j ha hb =>
        h (Option.some.inj ((Scatter.covers src _ _ |>.mp ha).symm.trans
          ((Scatter.covers src _ _).mp hb))))⟩

/-- The numbering can change the order of the disjoint fanout gates.
Their full-ket action is still precisely the checked scatter. -/
theorem generatedLayer_action {n m : ℕ} (src : Fin m → Option (Fin n))
    (ψ : Ket (Fin n ⊕ Fin m)) : run [generatedLayer src] ψ = run [Scatter.layer src] ψ := by
  rw [run_singleton, run_singleton]
  funext x
  rw [Scatter.layer_act]
  have g : (generatedLayer src).gates = (List.finRange n).map (Scatter.gate src) := by
    change (List.finRange n).map (generatedGate src) = _
    exact List.map_congr_left (fun a _ => generatedGate_eq src a)
  rw [g, Scatter.sweep_copies src _ (List.nodup_finRange n)]
  apply congrArg ψ
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases h : src j <;> simp [Scatter.toggle, Scatter.copyWord, h, Option.filter]

/-- The queried scatter layout occurs unchanged at both boundaries
of the native terminal bank. -/
theorem nativeBank_scatter_boundaries {W : Type} [Fintype W] [DecidableEq W]
    (bank : Bank.Poly W) :
    NativeBank.compile bank =
      [Scatter.layer (NativeBank.origin bank)] ++
        parallel ([] : Program W) (NativeBank.privateProgram bank) ++
        [Scatter.layer (NativeBank.origin bank)] := rfl

/-- On any supplied numbering of the actual terminal wires, the
machine's emitted targets are exactly the private wires that carry
copies of the selected original wire. -/
theorem nativeBank_emittedTargets {W : Type} {n m : ℕ} (bank : Bank.Poly W)
    (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m) (a : W) (v : ℕ) :
    v ∈ emittedTargets n
      (originRecords fun j => (NativeBank.origin bank (work.symm j)).map logical)
      (logical a).val ↔
    ∃ j : NativeBank.Work bank, NativeBank.origin bank j = some a ∧ v = n+(work j).val := by
  rw [emittedTargets_spec]
  constructor
  · rintro ⟨i, match_, eq⟩
    refine ⟨work.symm i, ?_, by simpa using eq⟩
    have h := congrArg (Option.map logical.symm) match_
    simpa [Option.map_map] using h
  · rintro ⟨i, match_, eq⟩
    exact ⟨work i, by simp [match_], eq⟩

/-- Transport the generated fanouts to the two numbered wire blocks.
The proof applies to arbitrary ambient data and work amplitudes. -/
theorem generatedLayer_transport {W B : Type} [Fintype W] [Fintype B]
    [DecidableEq W] [DecidableEq B] {n m : ℕ}
    (source : B → Option W) (logical : W ≃ Fin n) (work : B ≃ Fin m) (ψ : Ket (W ⊕ B)) :
    run [generatedLayer (fun j => (source (work.symm j)).map logical)]
      (relabel (Equiv.sumCongr logical work) ψ) =
      relabel (Equiv.sumCongr logical work) (run [Scatter.layer source] ψ) := by
  rw [generatedLayer_action, run_singleton, run_singleton]
  funext x
  rw [Scatter.layer_act]
  change ψ ((Scatter.copyWord _ x) ∘ Equiv.sumCongr logical work) =
    sweep (Scatter.layer source).gates ψ (x ∘ Equiv.sumCongr logical work)
  rw [Scatter.layer_act]
  apply congrArg ψ
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases h : source j <;> simp [Scatter.copyWord, Function.comp_def, h]

/-- Replacing both scatter boundaries by the generated layers
preserves the exact terminal bank action on numbered wires. The
monomial evaluation clocks in between still come from the native
compiler. -/
theorem generatedBank_action {W : Type} [Fintype W] [DecidableEq W] {n m : ℕ}
    (bank : Bank.Poly W) (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m)
    (ψ : Ket (W ⊕ NativeBank.Work bank)) :
    let layout := Equiv.sumCongr logical work
    let fan := generatedLayer (fun j => (NativeBank.origin bank (work.symm j)).map logical)
    let inner := (parallel ([] : Program W) (NativeBank.privateProgram bank)).map
      (Layer.rename layout.toEmbedding)
    run ([fan] ++ inner ++ [fan]) (relabel layout ψ) =
      relabel layout (run (NativeBank.compile bank) ψ) := by
  dsimp only
  simp only [nativeBank_scatter_boundaries, run_append]
  rw [generatedLayer_transport, rename_run, generatedLayer_transport]

/-- This fixed emitter uses a logarithmic workspace bound on the
length of the supplied origin table. -/
theorem scatterQuery_workspace (field : Fin 8) :
    ∃ C : ℕ, ∀ size, (scatterQuery field).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, (scatterQuery field).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSource
