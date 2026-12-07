module

public import DepthReduction.Uniform.TerminalSeedSerializeTerm

/-! # Source tape to seed term queries

Every lookup of a previous frame starts at the actual transfer row of
the selected source clock. The final write-only block uses the identity
row. A selected transfer coordinate is decoded by division and parity,
then the previous rotation is reread directly from the original tape. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open Seed Bank Circuit CircuitCode SerializedScan SerializedFlagRotation
  TerminalSeedBank

def sourceWidthQuery : Query := .counter ⟨1,1,.seq (unary 0 1) (.set 0 (.reg 1))⟩

def sourceDepthQuery : Query := .counter ⟨2,1,
  .seq (unary 0 1) (.seq (unary 0 2) (.set 0 (.reg 2)))⟩

theorem sourceHeader_eval (c : CircuitCode) (pos : ℕ) :
    let t := Input.ofList c.bits
    sourceWidthQuery.eval t pos = c.width ∧ sourceDepthQuery.eval t pos = c.clocks.length := by
  let t := Input.ofList c.bits
  let cap := (t.length+2)^2
  have fits : t.length < cap := by dsimp [cap]; nlinarith
  have hp : 1 < cap := by dsimp [cap]; nlinarith
  have head : t = Input.ofList ([] ++ putNat c.width ++ putList (putList putGate) c.clocks) := by
    simp [t, bits]
  have tail : t = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by simp [t, bits, putList, List.append_assoc]
  constructor
  · let s : Fin 2 → Fin cap := fun _ => ⟨0, by omega⟩
    have h := unary_correct t pos hp s 0 1 (by decide) [] (putList (putList putGate) c.clocks)
      c.width head fits rfl
    change (((unary 0 1).run (by omega) t pos s) 1).val = _
    exact h.2.1
  · let s : Fin 3 → Fin cap := fun _ => ⟨0, by omega⟩
    let a := (unary 0 1).run (by omega : 0 < cap) t pos s
    have h := unary_correct t pos hp s 0 1 (by decide) [] (putList (putList putGate) c.clocks)
      c.width head fits rfl
    have h' := unary_correct t pos hp a 0 2 (by decide) (putNat c.width)
      (c.clocks.flatMap (putList putGate)) c.clocks.length tail fits (by simpa using h.1)
    change (((unary 0 2).run (by omega) t pos a) 2).val = _
    exact h'.2.1

@[no_expose] def clockWireAddress (clock wire : Query) : Query :=
  let stride := Query.counter ⟨0,1,.set 0 (.arith .add .length (.const 1))⟩
  .arithAt .add (.arithAt .mul clock stride) wire

theorem clockWireAddress_eval (clock wire : Query) (t : Input) (i : ℕ) :
    (clockWireAddress clock wire).eval t i =
      TerminalSeedBank.position t (clock.eval t i) (wire.eval t i) := by
  have h : t.length+1 < (t.length+2)^2 := by nlinarith
  have h' : 1 < (t.length+2)^2 := by omega
  simp [clockWireAddress, TerminalSeedBank.position, Query.eval, Arith.eval, Code.run,
    CounterMachine.eval, CounterMachine.capacity, Expr.eval,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (show t.length < (t.length+2)^2 by omega)]

@[no_expose] def sourceRotationQuery (clock wire : Query) : Query :=
  .reindex tBitQuery (clockWireAddress clock wire)

theorem sourceRotationQuery_eval {n : ℕ} (p : Program (Fin n)) (j : Fin p.length)
    (q : Fin n) (clock wire : Query) (pos : ℕ)
    (clockVal : clock.eval (Input.ofList (encode p).bits) pos = j.val)
    (portVal : wire.eval (Input.ofList (encode p).bits) pos = q.val) :
    (sourceRotationQuery clock wire).eval (Input.ofList (encode p).bits) pos =
      rotationCode ((Seed.ofPhysical p[j.val]).rotation q) := by
  rw [sourceRotationQuery, Query.eval, clockWireAddress_eval, clockVal, portVal]
  have stage : (Manuscript.ofOrdinary p).stage
      ⟨j.val, by simp [Manuscript.ofOrdinary_tDepth]⟩ = Manuscript.ordinaryStage p[j.val] := by
    change (p.map Manuscript.ordinaryStage)[j.val] = _
    exact List.getElem_map _
  have h := tBitQuery_ordinarySource p j q
  rw [stage] at h
  change tBitQuery.eval (Input.ofList (encode p).bits) (gatePosition (encode p) j.val q.val) = _
  rw [h]
  change (decide ((Seed.ofPhysical p[j.val]).rotation q = .T)).toNat =
    rotationCode ((Seed.ofPhysical p[j.val]).rotation q)
  simp only [Seed.ofPhysical]
  split <;> simp [rotationCode]

open TerminalSeedTransfer in
@[no_expose] def sourceTransferQuery (clock wire : Query) (axis : Axis) (field : Field) : Query :=
  .reindex (transferQuery axis field) (clockWireAddress clock wire)

open TerminalSeedTransfer in
theorem sourceTransferQuery_row {n : ℕ} (p : Program (Fin n)) (j : Fin p.length)
    (q : Fin n) (axis : Axis) (clock wire : Query) (pos : ℕ)
    (clockVal : clock.eval (Input.ofList (encode p).bits) pos = j.val)
    (portVal : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ g ∈ p[j.val].gates, Seed.ordinary g) :
    let get := fun f => (sourceTransferQuery clock wire axis f).eval (Input.ofList (encode p).bits) pos
    (Fields.mk (get .first) (get .second) (get .count)).row =
      ((Seed.ofPhysical p[j.val]).transfer (q,axis)).map coordCode := by
  dsimp only
  simp only [sourceTransferQuery, Query.eval, clockWireAddress_eval, clockVal, portVal]
  exact transferQuery_ofPhysical p j (q,axis) ordinary

open TerminalSeedTransfer in
private theorem rowFields_count (q a : ℕ) (gs : List GateCode) :
    (rowFields q a gs).count = 1 ∨ (rowFields q a gs).count = 2 := by
  have updateCount (g : GateCode) (s : Fields) (h : s.count = 1 ∨ s.count = 2) :
      (update q a g s).count = 1 ∨ (update q a g s).count = 2 := by
    cases g <;> simp only [update]
    all_goals first | exact h | (repeat' split <;> first | exact h | simp [initial, added])
  have folds (gs : List GateCode) (s : Fields) (h : s.count = 1 ∨ s.count = 2) :
      (gs.foldl (fun r g => update q a g r) s).count = 1 ∨
        (gs.foldl (fun r g => update q a g r) s).count = 2 := by
    induction gs generalizing s with
    | nil => exact h
    | cons g gs ih => exact ih _ (updateCount g s h)
  exact folds gs (initial q a) (Or.inl rfl)

set_option maxHeartbeats 750000 in
open TerminalSeedTransfer in
theorem sourceTransferQuery_count {n : ℕ} (p : Program (Fin n)) (j : Fin p.length)
    (q : Fin n) (axis : Axis) (clock wire : Query) (pos : ℕ)
    (clockVal : clock.eval (Input.ofList (encode p).bits) pos = j.val)
    (portVal : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ g ∈ p[j.val].gates, Seed.ordinary g) :
    (sourceTransferQuery clock wire axis .count).eval (Input.ofList (encode p).bits) pos =
      ((Seed.ofPhysical p[j.val]).transfer (q,axis)).length := by
  let t := Input.ofList (encode p).bits
  let get := fun f => (sourceTransferQuery clock wire axis f).eval t pos
  have row := sourceTransferQuery_row p j q axis clock wire pos clockVal portVal ordinary
  change (Fields.mk (get .first) (get .second) (get .count)).row =
    (((Seed.ofPhysical p[j.val]).transfer (q,axis)).map coordCode) at row
  have sizes := congrArg List.length row
  rw [List.length_map] at sizes
  have count : get .count = 1 ∨ get .count = 2 := by
    have w : n ≤ (encode p).bits.length := by simp [encode, bits, putNat]
    have cj : j.val < (encode p).clocks.length := by simp [encode]
    have h := transferQuery_eval (encode p) ⟨j.val,cj⟩ q.val (q.isLt.le.trans w) axis .count
    have countValue : get .count = (rowFields q.val (axisBit axis) (encode p).clocks[j.val]).count := by
      change (sourceTransferQuery clock wire axis .count).eval t pos = _
      rw [sourceTransferQuery, Query.eval, clockWireAddress_eval, clockVal, portVal]
      exact h
    rw [countValue]
    exact rowFields_count _ _ _
  change get .count = _
  rw [← sizes]
  rcases count with h | h <;> simp [Fields.row, h]

open TerminalSeedTransfer in
theorem sourceTransferQuery_port {n : ℕ} (p : Program (Fin n)) (j : Fin p.length)
    (q : Fin n) (axis : Axis) (clock wire : Query) (pos : ℕ)
    (clockVal : clock.eval (Input.ofList (encode p).bits) pos = j.val)
    (portVal : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ g ∈ p[j.val].gates, Seed.ordinary g) (slot : Fin 2) (i : Coord n)
    (occurs : ((Seed.ofPhysical p[j.val]).transfer (q,axis))[slot.val]? = some i) :
    (sourceTransferQuery clock wire axis (if slot.val = 0 then .first else .second)).eval
        (Input.ofList (encode p).bits) pos = coordCode i := by
  let t := Input.ofList (encode p).bits
  let get := fun f => (sourceTransferQuery clock wire axis f).eval t pos
  have h := sourceTransferQuery_row p j q axis clock wire pos clockVal portVal ordinary
  change (Fields.mk (get .first) (get .second) (get .count)).row = _ at h
  have eq := congrArg (fun r : List ℕ => r[slot.val]?) h
  rw [List.getElem?_map, occurs, Option.map_some] at eq
  fin_cases slot
  · by_cases one : get .count = 2 <;> simpa [Fields.row, one] using eq
  · by_cases two : get .count = 2
    · simpa [Fields.row, two] using eq
    · simp [Fields.row, two] at eq


def TermQuery.select (test : Query) (a b : TermQuery) : TermQuery :=
  ⟨chooseQuery test a.arity b.arity, fun k => chooseQuery test (a.literal k) (b.literal k)⟩

theorem TermQuery.select_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (test : Query) (b : Bool) (ht : test.eval t pos = b.toNat)
    (a₁ a₂ : TermQuery) (x₁ x₂ : Option (List α))
    (h₁ : a₁.Matches t pos name x₁) (h₂ : a₂.Matches t pos name x₂) :
    (TermQuery.select test a₁ a₂).Matches t pos name (if b then x₁ else x₂) := by
  have hBound : test.eval t pos ≤ 1 := ht ▸ Bool.toNat_le _
  cases b <;> cases x₁ <;> cases x₂ <;>
    simp_all [TermQuery.select, TermQuery.Matches, chooseQuery_eval _ _ _ _ _ hBound]

def ordinaryBlock {n : ℕ} (p : Program (Fin n)) (j : ℕ) : Seed.Layer n :=
  if h : j < p.length then Seed.ofPhysical p[j] else
    ⟨fun _ => .identity, fun i => [i]⟩

def ordinaryPrevious {n : ℕ} (p : Program (Fin n)) (j : ℕ) :
    Coord n → Poly (Wire n) :=
  if j = 0 then fun _ => [] else Seed.frame (ordinaryBlock p (j-1)) (j-1)

@[no_expose] def blockRotationQuery (clock wire : Query) : Query :=
  chooseQuery (lessQuery clock sourceDepthQuery) (sourceRotationQuery clock wire) (smallQuery 0)

theorem blockRotationQuery_eval {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (clock wire : Query) (pos : ℕ)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val) :
    (blockRotationQuery clock wire).eval (Input.ofList (encode p).bits) pos =
      rotationCode ((ordinaryBlock p j).rotation q) := by
  let t := Input.ofList (encode p).bits
  have depth : sourceDepthQuery.eval t pos = p.length := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).2
  have active : (lessQuery clock sourceDepthQuery).eval t pos = (decide (j < p.length)).toNat := by
    rw [lessQuery_eval, depth, show clock.eval t pos = j from cx]
  rw [blockRotationQuery, chooseQuery_eval _ _ _ _ _ (by rw [active]; exact Bool.toNat_le _), active]
  by_cases h : j < p.length
  · simpa [ordinaryBlock, h] using sourceRotationQuery_eval p ⟨j,h⟩ q clock wire pos cx wx
  · simp [ordinaryBlock, h, rotationCode]

open TerminalSeedTransfer in
@[no_expose] def blockTransferCountQuery (clock wire : Query) (axis : Axis) : Query :=
  chooseQuery (lessQuery clock sourceDepthQuery) (sourceTransferQuery clock wire axis .count) (smallQuery 1)

open TerminalSeedTransfer in
@[no_expose] def blockTransferPortQuery (clock wire : Query) (axis : Axis) (slot : Fin 2) : Query :=
  chooseQuery (lessQuery clock sourceDepthQuery)
    (sourceTransferQuery clock wire axis (if slot.val = 0 then .first else .second))
    (.arithAt .add (.arithAt .mul (smallQuery 2) wire) (smallQuery (axisBit axis)))

open TerminalSeedTransfer in
private theorem blockTransferCountQuery_eval {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (q : Fin n) (axis : Axis) (clock wire : Query) (pos : ℕ)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (blockTransferCountQuery clock wire axis).eval (Input.ofList (encode p).bits) pos =
      ((ordinaryBlock p j).transfer (q,axis)).length := by
  let t := Input.ofList (encode p).bits
  have depth : sourceDepthQuery.eval t pos = p.length := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).2
  have active : (lessQuery clock sourceDepthQuery).eval t pos = (decide (j < p.length)).toNat := by
    rw [lessQuery_eval, depth, show clock.eval t pos = j from cx]
  rw [blockTransferCountQuery, chooseQuery_eval _ _ _ _ _ (by rw [active]; exact Bool.toNat_le _), active]
  by_cases h : j < p.length
  · simpa [ordinaryBlock, h] using sourceTransferQuery_count p ⟨j,h⟩ q axis clock wire pos cx wx
      (ordinary _ (List.getElem_mem ..))
  · simp [ordinaryBlock, h]

open TerminalSeedTransfer in
private theorem blockTransferPortQuery_eval {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (q : Fin n) (axis : Axis) (clock wire : Query) (pos : ℕ)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (slot : Fin 2) (i : Coord n)
    (hi : ((ordinaryBlock p j).transfer (q,axis))[slot.val]? = some i) :
    (blockTransferPortQuery clock wire axis slot).eval (Input.ofList (encode p).bits) pos = coordCode i := by
  let t := Input.ofList (encode p).bits
  have depth : sourceDepthQuery.eval t pos = p.length := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).2
  have active : (lessQuery clock sourceDepthQuery).eval t pos = (decide (j < p.length)).toNat := by
    rw [lessQuery_eval, depth, show clock.eval t pos = j from cx]
  rw [blockTransferPortQuery, chooseQuery_eval _ _ _ _ _ (by rw [active]; exact Bool.toNat_le _), active]
  by_cases h : j < p.length
  · simpa [h] using sourceTransferQuery_port p ⟨j,h⟩ q axis clock wire pos cx wx
      (ordinary _ (List.getElem_mem ..)) slot i (by simpa [ordinaryBlock, h] using hi)
  · have b := (List.getElem?_eq_some_iff.mp hi).1
    simp [ordinaryBlock, h] at b
    have zero : slot.val = 0 := by omega
    simp [ordinaryBlock, h, zero] at hi
    simp [h, Query.eval, Arith.eval, wx, ← hi, coordCode, coordinate]

open SerializedSeedNames in
@[no_expose] def incomingTermQuery (clock wire : Query) (axis : Axis) (slot : Fin 2)
    (k : Fin 6) : TermQuery :=
  let transfer := blockTransferPortQuery clock wire axis slot
  let previous := Query.arithAt .sub clock (smallQuery 1)
  let target := Query.arithAt .div transfer (smallQuery 2)
  let even := eqQuery (.arithAt .mod transfer (smallQuery 2)) (smallQuery 0)
  let rot := blockRotationQuery previous target
  let selected := TermQuery.select even
    (frameTermQuery sourceWidthQuery previous target rot .X k)
    (frameTermQuery sourceWidthQuery previous target rot .Z k)
  let live := .arithAt .mul (lessQuery (smallQuery 0) clock)
    (lessQuery (smallQuery slot.val) (blockTransferCountQuery clock wire axis))
  selected.guard live

open SerializedSeedNames in
theorem incomingTermQuery_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (axis : Axis) (clock wire : Query) (pos : ℕ)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (slot : Fin 2) (k : Fin 6) :
    (incomingTermQuery clock wire axis slot k).Matches (Input.ofList (encode p).bits) pos wireName
      (((ordinaryBlock p j).transfer (q,axis))[slot.val]?.bind
        (fun i => (ordinaryPrevious p j i)[k.val]?)) := by
  let t := Input.ofList (encode p).bits
  let transfer := blockTransferPortQuery clock wire axis slot
  let previous := Query.arithAt .sub clock (smallQuery 1)
  let target := Query.arithAt .div transfer (smallQuery 2)
  let even := eqQuery (.arithAt .mod transfer (smallQuery 2)) (smallQuery 0)
  let rot := blockRotationQuery previous target
  let xterm := frameTermQuery sourceWidthQuery previous target rot .X k
  let zterm := frameTermQuery sourceWidthQuery previous target rot .Z k
  let live := Query.arithAt .mul (lessQuery (smallQuery 0) clock)
    (lessQuery (smallQuery slot.val) (blockTransferCountQuery clock wire axis))
  have bw : sourceWidthQuery.eval t pos = n := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).1
  have bj : previous.eval t pos = j-1 := by
    change clock.eval t pos - (smallQuery 1).eval t pos = _
    rw [smallQuery_eval, show clock.eval t pos = j from cx]
  have count := blockTransferCountQuery_eval p j q axis clock wire pos cx wx ordinary
  have mask : live.eval t pos =
      (decide (0 < j) && decide (slot.val < ((ordinaryBlock p j).transfer (q,axis)).length)).toNat := by
    change (lessQuery (smallQuery 0) clock).eval t pos *
      (lessQuery (smallQuery slot.val) (blockTransferCountQuery clock wire axis)).eval t pos = _
    rw [lessQuery_eval, lessQuery_eval, smallQuery_eval, smallQuery_eval,
      show clock.eval t pos = j from cx,
      show (blockTransferCountQuery clock wire axis).eval t pos = _ from count]
    cases (decide (0 < j)) <;>
      cases (decide (slot.val < ((ordinaryBlock p j).transfer (q,axis)).length)) <;> decide
  change (TermQuery.guard live (TermQuery.select even xterm zterm)).Matches t pos wireName _
  cases lookup : ((ordinaryBlock p j).transfer (q,axis))[slot.val]? with
  | none =>
    have out := List.getElem?_eq_none_iff.mp lookup
    simp [TermQuery.guard, TermQuery.Matches, Query.eval, Arith.eval, mask, Nat.not_lt_of_ge out]
  | some i =>
    have inBounds := (List.getElem?_eq_some_iff.mp lookup).1
    by_cases zero : j = 0
    · simp [TermQuery.guard, TermQuery.Matches, ordinaryPrevious, zero, Query.eval, Arith.eval, mask]
    · have yes : live.eval t pos = true.toNat := by simp [mask, Nat.pos_of_ne_zero zero, inBounds]
      have code := blockTransferPortQuery_eval p j q axis clock wire pos cx wx ordinary slot i lookup
      have dest : target.eval t pos = i.1.val := by
        change transfer.eval t pos / (smallQuery 2).eval t pos = _
        rw [smallQuery_eval, code]
        obtain ⟨w,a⟩ := i
        cases a <;> simp [TerminalSeedTransfer.coordCode, TerminalSeedTransfer.coordinate,
          TerminalSeedTransfer.axisBit]; omega
      have mode : even.eval t pos = (decide (i.2 = .X)).toNat := by
        dsimp only [even]
        rw [eqQuery_eval]
        change (decide (transfer.eval t pos % (smallQuery 2).eval t pos = (smallQuery 0).eval t pos)).toNat = _
        rw [smallQuery_eval, smallQuery_eval, code]
        obtain ⟨w,a⟩ := i
        cases a <;> simp [TerminalSeedTransfer.coordCode, TerminalSeedTransfer.coordinate,
          TerminalSeedTransfer.axisBit]
      have rd := blockRotationQuery_eval p (j-1) i.1 previous target pos bj dest
      have hx := frameTermQuery_matches (ordinaryBlock p (j-1)) (j-1) i.1 .X k
        sourceWidthQuery previous target rot t pos bw bj dest rd
      have hz := frameTermQuery_matches (ordinaryBlock p (j-1)) (j-1) i.1 .Z k
        sourceWidthQuery previous target rot t pos bw bj dest rd
      have selected := TermQuery.select_matches t pos wireName even (decide (i.2 = .X)) mode
        xterm zterm _ _ hx hz
      have chosen := TermQuery.guard_matches t pos wireName live _ true _ yes selected
      obtain ⟨w,a⟩ := i
      cases a <;> simpa [ordinaryPrevious, zero] using chosen


open SerializedSeedNames in
@[no_expose] def sourceTermQuery (clock wire : Query) (axis : Axis)
    (left : Fin 13) (right : Fin 9) : TermQuery :=
  let lhs := if h : left.val = 0 then
    TermQuery.single (frameNameQuery sourceWidthQuery clock (coordFieldQuery sourceWidthQuery wire axis false))
    else incomingTermQuery clock wire axis ⟨(left.val-1)/6, by omega⟩ ⟨(left.val-1)%6, by omega⟩
  let rhs := phaseTermQuery sourceWidthQuery clock wire (blockRotationQuery clock wire) axis right
  lhs.product rhs

private theorem leftSlot_arity {n : ℕ} (p : Program (Fin n)) (j : ℕ) (i : Coord n) (r : ℕ) :
    ((leftSlot (ordinaryBlock p j) j i (ordinaryPrevious p j) r).getD []).length ≤ 2 := by
  unfold leftSlot
  split
  · simp
  · cases ((ordinaryBlock p j).transfer i)[(r-1)/6]? with
    | none => simp
    | some c =>
      cases h : (ordinaryPrevious p j c)[(r-1)%6]? with
      | none => simp [h]
      | some xs =>
        have mem := List.mem_of_getElem? h
        by_cases z : j = 0
        · simp [ordinaryPrevious, z] at h
        · have b := Seed.frame_degree (ordinaryBlock p (j-1)) (j-1) c xs
          simp only [ordinaryPrevious, z, ite_false] at mem
          simpa [h] using b mem

open SerializedSeedPhase in
private theorem phaseSlot_arity {n : ℕ} (l : Seed.Layer n) (j : ℕ) (q : Fin n) (a : Axis) (r : ℕ) :
    ((Seed.phase l j (q,a))[r]?.getD []).length ≤ 2 := by
  cases h : (Seed.phase l j (q,a))[r]? with
  | none => simp
  | some xs =>
    have mem := List.mem_of_getElem? h
    rw [Seed.phase, List.mem_append] at mem
    obtain ha | ha := mem
    · simp [lit] at ha
      simp [ha]
    · split at ha
      · exact Seed.switch_degree j q xs ha
      · simp at ha

open SerializedSeedNames in
/-- Every candidate's arity and literal values are sourced from the
original ordinary gate tape. No named bank or transfer array is supplied. -/
theorem sourceTermQuery_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (axis : Axis) (clock wire : Query) (pos : ℕ)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (left : Fin 13) (right : Fin 9) :
    (sourceTermQuery clock wire axis left right).Matches (Input.ofList (encode p).bits) pos wireName
      (termSlot (ordinaryBlock p j) j (q,axis) (ordinaryPrevious p j) (left.val*9+right.val)) := by
  let t := Input.ofList (encode p).bits
  have bw : sourceWidthQuery.eval t pos = n := by
    simpa [t, encode] using (sourceHeader_eval (encode p) pos).1
  have rq := blockRotationQuery_eval p j q clock wire pos cx wx
  have rterm := phaseTermQuery_matches (ordinaryBlock p j) j q axis right
    sourceWidthQuery clock wire (blockRotationQuery clock wire) t pos bw cx wx rq
  have lArity := leftSlot_arity p j (q,axis) left.val
  have rArity := phaseSlot_arity (ordinaryBlock p j) j q axis right.val
  have div : (left.val*9+right.val)/9 = left.val := by omega
  have mod : (left.val*9+right.val)%9 = right.val := by omega
  rw [termSlot, div, mod, sourceTermQuery]
  apply TermQuery.product_matches _ _ _ _ _ _ _ ?_ rterm lArity rArity
  rw [leftSlot]
  split
  · apply TermQuery.single_matches
    rw [frameNameQuery_eval, coordFieldQuery_eval, bw,
      show clock.eval t pos = j from cx, show wire.eval t pos = q.val from wx]
    simp [wireName, SerializedSeedNames.coordCode]
  · exact incomingTermQuery_matches p j q axis clock wire pos cx wx ordinary _ _

end DepthReduction.Uniform.TerminalSeedSerialize
