module

public import DepthReduction.Uniform.TerminalSeedSerializeDispatch
public import DepthReduction.Uniform.TerminalSeedSerializeRecord

/-! # An indexed ordinary seed bank

Number each source coordinate by its wire and two Pauli axes. Each
candidate slot queries the original circuit. The bank header counts
the live slots, while the payload includes only their queried unary
arity and wire names. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open Seed Bank Circuit CircuitCode SerializedSeedNames
  TerminalNameFlatten ShorProductCoefficientStream ShorProductExtensionPacking ShorCRTBankRank

@[no_expose] def candidateAt (clock slot : Query) : TermQuery :=
  addressedTermQuery clock (.arithAt .div slot (smallQuery 234)) (.arithAt .mod slot (smallQuery 234))

def candidateSpec {n : ℕ} (p : Program (Fin n)) (j s : ℕ) : Option (List (Seed.Wire n)) :=
  if h : s/234 < n then
    let i : Coord n := (⟨s/234,h⟩, axisFromTemplate ⟨s%234, by omega⟩)
    termSlot (ordinaryBlock p j) j i (ordinaryPrevious p j) (s%117)
  else none

theorem candidateAt_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (clock slot : Query)
    (pos s : ℕ) (bound : s < n*234)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (sx : slot.eval (Input.ofList (encode p).bits) pos = s)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (candidateAt clock slot).Matches (Input.ofList (encode p).bits) pos wireName
      (candidateSpec p j s) := by
  have w : s/234 < n := by omega
  rw [candidateSpec, dite_eq_left w]
  have h := addressedTermQuery_matches p j ⟨s/234,w⟩ clock
    (.arithAt .div slot (smallQuery 234)) (.arithAt .mod slot (smallQuery 234))
    pos ⟨s%234, by omega⟩ cx
    (by change slot.eval _ _ / (smallQuery 234).eval _ _ = _; rw [sx, smallQuery_eval])
    (by change slot.eval _ _ % (smallQuery 234).eval _ _ = _; rw [sx, smallQuery_eval]) ordinary
  simpa only [candidateAt, Nat.mod_mod_of_dvd _ (by decide : 117 ∣ 234)] using h

private theorem ordinaryTransfer_arity {n : ℕ} (p : Program (Fin n)) (j : ℕ) (i : Coord n)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ((ordinaryBlock p j).transfer i).length ≤ 2 := by
  by_cases h : j < p.length
  · simpa [ordinaryBlock, h] using Seed.ordinary_rows p[j] (ordinary _ (List.getElem_mem h)) i
  · simp [ordinaryBlock, h]

private theorem ordinaryFrame_count {n : ℕ} (p : Program (Fin n)) (j : ℕ) (i : Coord n) :
    (ordinaryPrevious p j i).length ≤ 6 := by
  obtain ⟨q,a⟩ := i
  by_cases h : j = 0
  · simp [ordinaryPrevious, h]
  · simp only [ordinaryPrevious, h, ite_false, SerializedSeedFrame.frame_length]
    split <;> try decide
    split <;> decide

theorem candidateSpec_bank {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (List.range (n*234)).filterMap (candidateSpec p j) =
      Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j) := by
  let l := ordinaryBlock p j
  let prev := ordinaryPrevious p j
  let each := fun (i : Coord n) => Bank.mul (lit (.source j i) ++ sum ((l.transfer i).map prev))
    (Seed.phase l j i)
  have dispatch (s : ℕ) :
      candidateSpec p j s =
        if h : s/234 < n then
          termSlot l j (⟨s/234,h⟩, axisFromTemplate ⟨s%234, by omega⟩) prev (s%234%117)
        else none := by
    simp only [candidateSpec, l, prev, Nat.mod_mod_of_dvd _ (by decide : 117 ∣ 234)]
  simp only [dispatch]
  have grouped := filterMap_grouped n 234 (by decide) (fun k r =>
    if h : k < n then termSlot l j (⟨k,h⟩, axisFromTemplate ⟨r%234, by omega⟩) prev (r%234%117)
    else none)
  simp only [Nat.mod_mod] at grouped
  rw [grouped]
  change _ = (Seed.coords n).flatMap each
  rw [Seed.coords, List.flatMap_assoc]
  have finRange : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.finRange]
  rw [← finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  have right : (fun r => (if h : q.val < n then termSlot l j (⟨q.val,h⟩,
        axisFromTemplate ⟨r%234, by omega⟩) prev (r%234%117) else none)) =
      (fun r => termSlot l j (q, axisFromTemplate ⟨r%234, by omega⟩) prev (r%117)) := by
    funext r
    simp only [dite_eq_left q.isLt, Fin.eta, Nat.mod_mod_of_dvd _ (by decide : 117 ∣ 234)]
  rw [right]
  have range : List.range 234 = List.range 117 ++ (List.range 117).map (117+·) := by
    rw [show 234 = 117+117 by decide, List.range_add]
  rw [range, List.filterMap_append, List.filterMap_map]
  have xs : (List.range 117).filterMap (fun r => termSlot l j
        (q, axisFromTemplate ⟨r%234, by omega⟩) prev (r%117)) =
      (List.range 117).filterMap (termSlot l j (q,.X) prev) := by
    apply List.filterMap_congr
    intro r hr
    have lt := List.mem_range.mp hr
    simp [axisFromTemplate, Nat.mod_eq_of_lt (show r < 234 by omega), Nat.mod_eq_of_lt lt, lt]
  have zs : (List.range 117).filterMap ((fun r => termSlot l j
        (q, axisFromTemplate ⟨r%234, by omega⟩) prev (r%117)) ∘ (117+·)) =
      (List.range 117).filterMap (termSlot l j (q,.Z) prev) := by
    apply List.filterMap_congr
    intro r hr
    have lt := List.mem_range.mp hr
    simp [axisFromTemplate, Nat.mod_eq_of_lt (show 117+r < 234 by omega),
      show ¬117+r < 117 by omega, show (117+r)%117 = r by omega]
  rw [xs, zs, termSlots_exact l j (q,.X) prev (ordinaryTransfer_arity _ _ _ ordinary)
    (ordinaryFrame_count _ _), termSlots_exact l j (q,.Z) prev
    (ordinaryTransfer_arity _ _ _ ordinary) (ordinaryFrame_count _ _)]
  simp [each]


def templateCountQuery : Query := .counter ⟨0, 7, .set 0 (.const 234)⟩

@[simp] theorem templateCountQuery_eval (t : Input) (pos : ℕ) :
    templateCountQuery.eval t pos = 234 := by
  change 234 % (t.length+2)^8 = 234
  exact Nat.mod_eq_of_lt ((show 234 < 2^8 by decide).trans_le (Nat.pow_le_pow_left (by omega) _))

@[no_expose] def bankCandidateWidth : Query := .arithAt .mul sourceWidthQuery templateCountQuery

@[no_expose] def bankOccupancy (degree : ℕ) : Query :=
  let req := packedRequest degree bankCandidateWidth.outputDegree
  let slot := packedOffset degree bankCandidateWidth.outputDegree
  lessQuery (smallQuery 0) (candidateAt req slot).arity

@[no_expose] def bankCountQuery (degree : ℕ) : Query :=
  .pullbackAt degree countOuter bankCandidateWidth (bankOccupancy degree)

private theorem bankCandidateWidth_eval {n : ℕ} (p : Program (Fin n)) (pos : ℕ) :
    bankCandidateWidth.eval (Input.ofList (encode p).bits) pos = n*234 := by
  have w : sourceWidthQuery.eval (Input.ofList (encode p).bits) pos = n := by
    simpa [encode] using (sourceHeader_eval (encode p) pos).1
  simp [bankCandidateWidth, Query.eval, Arith.eval, w]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem bankCountQuery_eval {n : ℕ} (p : Program (Fin n)) (j degree : ℕ)
    (bound : j < ((encode p).bits.length+2)^degree)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (bankCountQuery degree).eval (Input.ofList (encode p).bits) j =
      ((List.range (n*234)).filterMap (candidateSpec p j)).length := by
  let t := Input.ofList (encode p).bits
  let m := indexedOutput degree ⟨bankCandidateWidth, bankOccupancy degree⟩ t j
  have bound' : j < (t.length+2)^degree := bound
  have len : m.length = n*234 := by
    change bankCandidateWidth.eval t (j%(t.length+2)^degree) = _
    rw [Nat.mod_eq_of_lt bound']
    exact bankCandidateWidth_eval p j
  change countOuter.eval m 0 = _
  rw [countOuter_eval, hits, len]
  have filtered : ((Finset.range (n*234)).filter fun j => m.read j) =
      ((List.range (n*234)).filter m.read).toFinset := by
    ext s
    simp
  rw [filtered, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have mask (s : ℕ) (hs : s ∈ List.range (n*234)) : m.read s = (candidateSpec p j s).isSome := by
    have inside := List.mem_range.mp hs
    have cap : n*234 < (t.length+2)^bankCandidateWidth.outputDegree := calc
      _ = bankCandidateWidth.eval t j := (bankCandidateWidth_eval p j).symm
      _ < _ := bankCandidateWidth.eval_lt t j
    have pBound : s < (t.length+2)^bankCandidateWidth.outputDegree := inside.trans cap
    have inTape : s < m.length := len.symm ▸ inside
    have read : m.read s = (((bankOccupancy degree).eval t
        (Query.requestAddress degree bankCandidateWidth.outputDegree t.length j s)).testBit 0) := by
      rw [Input.read, dite_eq_left inTape]
      rfl
    rw [read]
    let d := bankCandidateWidth.outputDegree
    let index := addressOf t d j s
    have req : (packedRequest degree d).eval t index = j :=
      (packedSplit_eval degree d t j s bound pBound).1
    have slot : (packedOffset degree d).eval t index = s :=
      (packedSplit_eval degree d t j s bound pBound).2
    have term := candidateAt_matches p j (packedRequest degree d) (packedOffset degree d)
      index s inside req slot ordinary
    have addr : Query.requestAddress degree d t.length j s = index := by
      change (j % (t.length+2)^degree) * (t.length+2)^d + s = _
      rw [Nat.mod_eq_of_lt bound']
      rfl
    rw [show Query.requestAddress degree bankCandidateWidth.outputDegree t.length j s = index from addr]
    change ((lessQuery (smallQuery 0) (candidateAt (packedRequest degree d) (packedOffset degree d)).arity).eval
      t index).testBit 0 = _
    rw [lessQuery_eval, smallQuery_eval]
    cases h : candidateSpec p j s with
    | none =>
      simp only [h, TermQuery.Matches] at term
      change (candidateAt (packedRequest degree d) (packedOffset degree d)).arity.eval t index = 0 at term
      simp [term]
    | some xs =>
      simp only [h, TermQuery.Matches] at term
      obtain ⟨xp, _, arity, _⟩ := term
      change (candidateAt (packedRequest degree d) (packedOffset degree d)).arity.eval t index = xs.length at arity
      simp [arity, xp]
  rw [List.filter_congr mask]
  have length := congrArg List.length (List.map_filterMap_some_eq_filter_map_isSome
    (f := candidateSpec p j) (l := List.range (n*234)))
  simpa only [List.length_map, List.filter_map, Function.comp_def] using length.symm


@[no_expose] def bankFieldCount : Query :=
  .arithAt .add (smallQuery 1) (.arithAt .mul bankCandidateWidth (smallQuery 5))

def positionQuery (degree : ℕ) : Query := .counter ⟨0,degree,.set 0 .position⟩

theorem positionQuery_eval (degree : ℕ) (t : Input) (i : ℕ)
    (hi : i < (t.length+2)^degree) : (positionQuery degree).eval t i = i := by
  change i % (t.length+2)^(degree+1) = i
  exact Nat.mod_eq_of_lt (hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

@[no_expose] def bankFieldQuery (degree : ℕ) (presence : Bool) : Query :=
  let d := bankFieldCount.outputDegree
  let req := packedRequest degree d
  let slot := packedOffset degree d
  let body := .arithAt .sub slot (smallQuery 1)
  let candidate := candidateAt req (.arithAt .div body (smallQuery 5))
  let offset := .arithAt .mod body (smallQuery 5)
  let address := packAddress termFieldCount.outputDegree (positionQuery (degree+d)) offset
  let termField := if presence then termFieldPresent (degree+d) candidate
    else termFieldValue (degree+d) candidate
  let header := if presence then smallQuery 1 else .reindex (bankCountQuery degree) req
  chooseQuery (eqQuery slot (smallQuery 0)) header (.reindex termField address)

@[no_expose] def bankStrideQuery : Query :=
  .arithAt .add bankCandidateWidth (nameStrideQuery (positionQuery 3))

def bankFieldSpec {n : ℕ} (p : Program (Fin n)) (j s : ℕ) : Option ℕ :=
  if s = 0 then some (((List.range (n*234)).filterMap (candidateSpec p j)).length)
  else (candidateSpec p j ((s-1)/5)).bind fun xs => (xs.length :: xs.map wireName)[(s-1)%5]?

@[no_expose] def sourceBankSerializer (degree : ℕ) : Transducer :=
  maskedUnaryBank degree bankFieldCount bankStrideQuery (bankFieldQuery degree true)
    (bankFieldQuery degree false)

private theorem bankFieldCount_eval {n : ℕ} (p : Program (Fin n)) (pos : ℕ) :
    bankFieldCount.eval (Input.ofList (encode p).bits) pos = 1+n*234*5 := by
  simp [bankFieldCount, Query.eval, Arith.eval, bankCandidateWidth_eval p]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
private theorem bankFieldQuery_eval {n : ℕ} (p : Program (Fin n)) (j s degree : ℕ)
    (bound : j < ((encode p).bits.length+2)^degree) (small : s < 1+n*234*5)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let z := addressOf t bankFieldCount.outputDegree j s
    (bankFieldQuery degree true).eval t z = (bankFieldSpec p j s).isSome.toNat ∧
    ∀ v, bankFieldSpec p j s = some v → (bankFieldQuery degree false).eval t z = v := by
  let t := Input.ofList (encode p).bits
  let d := bankFieldCount.outputDegree
  let z := addressOf t d j s
  change (bankFieldQuery degree true).eval t z = _ ∧
    ∀ v, bankFieldSpec p j s = some v → (bankFieldQuery degree false).eval t z = v
  let req := packedRequest degree d
  let slot := packedOffset degree d
  let body := Query.arithAt .sub slot (smallQuery 1)
  let row := Query.arithAt .div body (smallQuery 5)
  let offset := Query.arithAt .mod body (smallQuery 5)
  let cand := candidateAt req row
  let address := packAddress termFieldCount.outputDegree (positionQuery (degree+d)) offset
  have cap : 1+n*234*5 < (t.length+2)^d := calc
    _ = bankFieldCount.eval t j := (bankFieldCount_eval p j).symm
    _ < _ := bankFieldCount.eval_lt t j
  have sh : s < (t.length+2)^d := small.trans cap
  have rBound : j < (t.length+2)^degree := bound
  have reqEq : (req : Query).eval t z = j := (packedSplit_eval degree d t j s rBound sh).1
  have slotEq : slot.eval t z = s := (packedSplit_eval degree d t j s rBound sh).2
  have inRange : z < (t.length+2)^(degree+d) := by
    have lt := @Query.requestAddress_lt degree d t.length j s sh
    change (j % (t.length+2)^degree)*(t.length+2)^d+s < _ at lt
    rw [Nat.mod_eq_of_lt rBound] at lt
    exact lt
  have rowEq : row.eval t z = (s-1)/5 := by
    change (slot.eval t z - (smallQuery 1).eval t z) / (smallQuery 5).eval t z = _
    rw [smallQuery_eval, smallQuery_eval, slotEq]
  have localEq : offset.eval t z = (s-1)%5 := by
    change (slot.eval t z - (smallQuery 1).eval t z) % (smallQuery 5).eval t z = _
    rw [smallQuery_eval, smallQuery_eval, slotEq]
  have addressEq : address.eval t z = addressOf t termFieldCount.outputDegree z ((s-1)%5) := by
    rw [packAddress_eval, positionQuery_eval _ _ _ inRange, localEq]
  have decision : (eqQuery slot (smallQuery 0)).eval t z = (decide (s = 0)).toNat := by
    rw [eqQuery_eval, smallQuery_eval, slotEq]
  have choice (presence : Bool) :
      (bankFieldQuery degree presence).eval t z =
        if s = 0 then (if presence then 1 else (bankCountQuery degree).eval t j)
        else ((if presence then termFieldPresent (degree+d) cand else termFieldValue (degree+d) cand)).eval
          t (addressOf t termFieldCount.outputDegree z ((s-1)%5)) := by
    rw [bankFieldQuery]
    change (chooseQuery (eqQuery slot (smallQuery 0))
      (if presence then smallQuery 1 else Query.reindex (bankCountQuery degree) req)
      (Query.reindex (if presence then termFieldPresent (degree+d) cand else termFieldValue (degree+d) cand)
        address)).eval t z = _
    rw [chooseQuery_eval _ _ _ _ _ (by rw [decision]; exact Bool.toNat_le _), decision]
    by_cases hz : s = 0 <;> cases presence <;> simp [hz, Query.eval, addressEq, reqEq]
  by_cases zero : s = 0
  · simp only [bankFieldSpec, zero, ite_true, Option.isSome_some, Bool.toNat_true, Option.some.injEq]
    refine ⟨?_, fun v hv => ?_⟩
    · simpa only [zero, ite_true] using choice true
    · rw [← hv]
      have all : (bankCountQuery degree).eval t j =
          ((List.range (n*234)).filterMap (candidateSpec p j)).length :=
        bankCountQuery_eval p j degree bound ordinary
      simpa only [zero, ite_true, Bool.false_eq_true, ite_false, all] using choice false
  · have liveSlot : (s-1)/5 < n*234 := by omega
    have matched := candidateAt_matches p j req row z ((s-1)/5) liveSlot reqEq rowEq ordinary
    let i := (s-1)%5
    have index : i < 5 := by omega
    simp only [bankFieldSpec, zero, ite_false]
    have pq := choice true
    have vq := choice false
    simp only [zero, ite_false, ite_true, Bool.false_eq_true] at pq vq
    rw [termFieldPresent_eval _ _ _ _ _ inRange index] at pq
    rw [termFieldValue_eval _ _ _ _ _ inRange index] at vq
    cases h : candidateSpec p j ((s-1)/5) with
    | none =>
      simp only [h, TermQuery.Matches] at matched
      change cand.arity.eval t z = 0 at matched
      simp [pq, matched]
    | some xs =>
      simp only [h, TermQuery.Matches] at matched
      obtain ⟨positive, size, arity, names⟩ := matched
      change cand.arity.eval t z = xs.length at arity
      rw [arity] at pq vq
      change (bankFieldQuery degree true).eval t z = ((xs.length :: xs.map wireName)[i]?).isSome.toNat ∧
        ∀ v, (xs.length :: xs.map wireName)[i]? = some v → (bankFieldQuery degree false).eval t z = v
      refine ⟨?_, ?_⟩
      · by_cases hit : i < xs.length+1
        · have inside : i < (xs.length :: xs.map wireName).length := by simpa using hit
          simpa [i, positive, show (s-1)%5 ≤ xs.length by omega, List.getElem?_eq_getElem inside] using pq
        · have outside : (xs.length :: xs.map wireName).length ≤ i := by
            simpa using Nat.le_of_not_gt hit
          simpa [i, positive, show ¬(s-1)%5 ≤ xs.length by omega, List.getElem?_eq_none outside] using pq
      · intro v hv
        by_cases head : i = 0
        · have first : (s-1)%5 = 0 := head
          have val : xs.length = v := by simpa [head] using hv
          rw [vq, ite_eq_left first, val]
        · have tail : (xs.map wireName)[i-1]? = some v := by
            calc
              _ = (xs.length :: xs.map wireName)[i-1+1]? := (List.getElem?_cons_succ ..).symm
              _ = _ := by rw [show i-1+1 = i by omega, hv]
          have inside : i-1 < xs.length := by
            simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp tail).1
          have val : wireName xs[i-1] = v := by
            simpa only [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some,
              Option.some.injEq] using tail
          have eq := names ⟨i-1, by omega⟩ xs[i-1] (List.getElem?_eq_getElem inside)
          change (cand.literal ⟨i-1, by omega⟩).eval t z = wireName xs[i-1] at eq
          rw [vq, ite_eq_right (show ¬(s-1)%5 = 0 from head)]
          exact eq.trans val

private theorem candidateSpec_size {n : ℕ} (p : Program (Fin n)) (j s : ℕ)
    (hs : s < n*234) (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ((candidateSpec p j s).getD []).length ≤ 4 := by
  have h := candidateAt_matches p j (smallQuery j) (smallQuery s) 0 s hs
    (by simp) (by simp) ordinary
  cases hs : candidateSpec p j s with
  | none => simp
  | some xs =>
    simp only [hs, TermQuery.Matches] at h
    exact h.2.1

private theorem candidateSpec_wireName {n : ℕ} (p : Program (Fin n)) (j s : ℕ) (w : Seed.Wire n)
    (mem : w ∈ (candidateSpec p j s).getD []) : wireName w < 5+2*(j+1)*stride n := by
  unfold candidateSpec at mem
  split at mem
  · exact termNameBound p j _ (s%117) w mem
  · simp at mem

private theorem emitOptions {α : Type} (f : α → Option ℕ) (as : List α) :
    as.flatMap (fun i => ((f i).map putNat).getD []) = (as.filterMap f).flatMap putNat := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : f a <;> simp [h, ih]

private theorem bankFieldSpec_bytes {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (List.range (1+n*234*5)).flatMap (fun s => ((bankFieldSpec p j s).map putNat).getD []) =
      putBank ((Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).map (List.map wireName)) := by
  let records := (List.range (n*234)).filterMap (candidateSpec p j)
  rw [emitOptions, ← candidateSpec_bank p j ordinary]
  change _ = putBank (records.map (List.map wireName))
  rw [Nat.add_comm 1, List.range_succ_eq_map]
  simp only [List.filterMap_cons, bankFieldSpec, ite_true, List.filterMap_map, Function.comp_def,
    Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, List.flatMap_cons, putBank, putList,
    List.length_map]
  congr 1
  have groups := filterMap_grouped (n*234) 5 (by decide) (fun k i =>
    (candidateSpec p j k).bind (fun xs => (xs.length :: xs.map wireName)[i]?))
  rw [groups]
  have joined (ks : List ℕ) (hn : ∀ k ∈ ks, k < n*234) :
      (ks.flatMap (fun s => (List.range 5).filterMap (fun i =>
        (candidateSpec p j s).bind (fun xs => (xs.length :: xs.map wireName)[i]?)))).flatMap putNat =
      ((ks.filterMap (candidateSpec p j)).map (List.map wireName)).flatMap putTerm := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have kt := hn k (by simp)
      have tail := ih (fun s hs => hn s (List.mem_cons_of_mem _ hs))
      cases hk : candidateSpec p j k with
      | none => simp [hk, tail]
      | some xs =>
        have size := candidateSpec_size p j k kt ordinary
        have fit : (xs.length :: xs.map wireName).length ≤ 5 := by simpa [hk] using Nat.succ_le_succ size
        have row := filterMap_range_getElem (xs.length :: xs.map wireName) 5 fit
        simpa [hk, row, List.flatMap_append, putTerm, putList, List.length_map] using tail
  exact joined _ (fun _ => List.mem_range.mp)

private theorem bankStrideQuery_eval {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (valid : j ≤ p.length) :
    bankStrideQuery.eval (Input.ofList (encode p).bits) j =
      n*234 + (5 + 2*(j+1)*stride n) := by
  let t := Input.ofList (encode p).bits
  have hlen : p.length ≤ t.length := by simp [t, Input.ofList, encode, bits, putList, putNat]; omega
  have grow : t.length+2 ≤ (t.length+2)^3 := by
    simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (3:ℕ))
  have inside : j < (t.length+2)^3 := by omega
  have width : sourceWidthQuery.eval t j = n := by
    simpa [t, encode] using (sourceHeader_eval (encode p) j).1
  change bankCandidateWidth.eval t j + (nameStrideQuery (positionQuery 3)).eval t j = _
  rw [bankCandidateWidth_eval p j, nameStrideQuery_eval, positionQuery_eval _ _ _ inside, width]

/-- Emit one entire named bank from its ordinary source tape and bounded
clock request, including the valid final write-only bank. The length
header is counted from the actual source candidate arities. -/
theorem sourceBankSerializer_output {n : ℕ} (p : Program (Fin n)) (j degree : ℕ)
    (valid : j ≤ p.length) (bound : j < ((encode p).bits.length+2)^degree)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    indexedOutput degree (sourceBankSerializer degree) (Input.ofList (encode p).bits) j =
      Input.ofList (putBank ((Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).map
        (List.map wireName))) := by
  let t := Input.ofList (encode p).bits
  have count := bankFieldCount_eval p j
  have strideEq := bankStrideQuery_eval p j valid
  have cell (s : ℕ) (hs : s < bankFieldCount.eval t j)
      (here : 0 < (bankFieldQuery degree true).eval t (addressOf t bankFieldCount.outputDegree j s)) :
      (bankFieldQuery degree false).eval t (addressOf t bankFieldCount.outputDegree j s) <
        bankStrideQuery.eval t j := by
    have hs' : s < 1+n*234*5 := by rwa [show bankFieldCount.eval t j = _ from count] at hs
    obtain ⟨present, value⟩ := bankFieldQuery_eval p j s degree bound hs' ordinary
    have data : (bankFieldSpec p j s).isSome = true := by
      change 0 < (bankFieldQuery degree true).eval (Input.ofList (encode p).bits) _ at here
      rw [present] at here
      cases h : bankFieldSpec p j s <;> simp_all only [Option.isSome_none, Option.isSome_some,
        Bool.toNat_false, Nat.lt_irrefl]
    obtain ⟨v, hv⟩ : ∃ v, bankFieldSpec p j s = some v := Option.isSome_iff_exists.mp data
    have val : (bankFieldQuery degree false).eval t (addressOf t bankFieldCount.outputDegree j s) =
        (bankFieldSpec p j s).getD 0 := by
      rw [hv]
      exact value v hv
    rw [val, show bankStrideQuery.eval t j = _ from strideEq]
    by_cases z : s = 0
    · simp only [bankFieldSpec, z, ite_true, Option.getD_some]
      have capped := List.length_filterMap_le (f := candidateSpec p j) (l := List.range (n*234))
      simp only [List.length_range] at capped
      omega
    · have slot : (s-1)/5 < n*234 := by omega
      simp only [bankFieldSpec, z, ite_false] at data ⊢
      cases h : candidateSpec p j ((s-1)/5) with
      | none => simp [h] at data
      | some xs =>
        have size := candidateSpec_size p j ((s-1)/5) slot ordinary
        rw [h] at size
        simp only [Option.getD_some] at size
        let i := (s-1)%5
        have available : ((xs.length :: xs.map wireName)[i]?).isSome = true := by
          simpa [h, i] using data
        change ((xs.length :: xs.map wireName)[i]?).getD 0 < _
        cases ki : i with
        | zero => simp; omega
        | succ k =>
          have inside : k < xs.length := by
            rw [ki, List.getElem?_cons_succ] at available
            obtain ⟨x, value⟩ := Option.isSome_iff_exists.mp available
            simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp value).1
          have nm := candidateSpec_wireName p j ((s-1)/5) xs[k]
            (by simpa only [h, Option.getD_some] using List.getElem_mem inside)
          rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem inside,
            Option.map_some, Option.getD_some]
          omega
  rw [sourceBankSerializer, maskedUnaryBank_output _ _ _ _ _ _ _ bound
    (by rw [strideEq]; omega) cell, count, ← bankFieldSpec_bytes p j ordinary]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro s hs
  have hi := List.mem_range.mp hs
  obtain ⟨present, value⟩ := bankFieldQuery_eval p j s degree bound hi ordinary
  rw [present]
  cases h : bankFieldSpec p j s with
  | none => simp
  | some v =>
    rw [value v h]
    simp

theorem sourceBankSerializer_workspace (degree : ℕ) :
    ∃ C : ℕ, ∀ size, (sourceBankSerializer degree).workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, (sourceBankSerializer degree).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSeedSerialize
