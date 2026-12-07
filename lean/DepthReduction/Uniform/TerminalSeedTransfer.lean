module

public import DepthReduction.Uniform.SerializedTBit
public import DepthReduction.SeedSize
public import DepthReduction.Manuscript.Source

/-! # Transfer rows from ordinary serialized source clocks

A query asks for one Pauli coordinate. In a disjoint clock, at most one
native gate changes the requested row. The identity/T cases use the
single original coordinate, H exchanges its axis, and S or CNOT can
add one coordinate. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedTransfer

open Circuit CircuitCode SerializedScan Seed

def axisBit : Seed.Axis → ℕ
  | .X => 0
  | .Z => 1

def coordinate (q a : ℕ) : ℕ := 2*q+a

def coordCode {n : ℕ} (i : Seed.Coord n) : ℕ := coordinate i.1.val (axisBit i.2)

structure Fields where
  first : ℕ
  second : ℕ
  count : ℕ

def Fields.row (s : Fields) : List ℕ :=
  if s.count = 2 then [s.first,s.second] else [s.first]

def initial (q a : ℕ) : Fields := ⟨coordinate q a, 0, 1⟩

def added (q a j b : ℕ) : Fields := ⟨coordinate q a, coordinate j b, 2⟩

/-- Numerical row update of an encoded ordinary gate. Unrelated gates
retain the previously found row. -/
def update (q a : ℕ) (g : GateCode) (s : Fields) : Fields :=
  match g with
  | .H j => if q = j then initial q (1-a) else s
  | .S j => if q = j ∧ a = 1 then added q a j 0 else s
  | .T _ => s
  | .cnot c t =>
    if a = 0 then
      if q = t then added q a c 0 else s
    else if q = c then added q a t 1 else s
  | .fanout _ _ => s

def rowFields (q a : ℕ) (gs : List GateCode) : Fields :=
  gs.foldl (fun s g => update q a g s) (initial q a)

private theorem transfer_gate_outside {n : ℕ} (g : Gate (Fin n))
    (r : Seed.Coord n → List (Seed.Coord n)) (i : Seed.Coord n) (h : i.1 ∉ g.support) :
    Seed.transferGate g r i = r i := by
  rcases i with ⟨q, a⟩
  cases g with
  | H j => simp [Gate.support] at h; simp [Seed.transferGate, h]
  | S j => simp [Gate.support] at h; simp [Seed.transferGate, Prod.mk.injEq, h]
  | T j => rfl
  | cnot c t _ =>
    simp [Gate.support] at h
    simp [Seed.transferGate, Prod.mk.injEq, h.1, h.2]
  | fanout c ts _ =>
    simp [Gate.support] at h
    simp [Seed.transferGate, Prod.mk.injEq, h.1, h.2]

private theorem transfer_fold_outside {n : ℕ} (gs : List (Gate (Fin n)))
    (r : Seed.Coord n → List (Seed.Coord n)) (i : Seed.Coord n)
    (h : ∀ g ∈ gs, i.1 ∉ g.support) :
    gs.foldl (fun r g => Seed.transferGate g r) r i = r i := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (Seed.transferGate g r) (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      transfer_gate_outside g r i (h g (by simp))]

private theorem update_row {n : ℕ}
    (g : Gate (Fin n)) (check : Seed.ordinary g) (r : Seed.Coord n → List (Seed.Coord n))
    (h : ∀ q ∈ g.support, ∀ a, r (q,a) = [(q,a)]) (i : Seed.Coord n) (s : Fields)
    (row : (r i).map coordCode = s.row) :
    (Seed.transferGate g r i).map coordCode =
      (update i.1.val (axisBit i.2) (GateCode.encode g) s).row := by
  obtain ⟨q, ax⟩ := i
  cases g with
  | H j =>
    by_cases eq : q = j
    · subst j
      cases ax <;> simp [Seed.transferGate, GateCode.encode, update, Fields.row,
        initial, coordCode, axisBit, h q (by simp [Gate.support])]
    · have hne : q.val ≠ j.val := fun hv => eq (Fin.ext hv)
      simpa [Seed.transferGate, GateCode.encode, update, eq, hne] using row
  | S j =>
    cases ax with
    | X => simpa [Seed.transferGate, GateCode.encode, update, axisBit] using row
    | Z =>
      by_cases eq : q = j
      · subst j
        simp [Seed.transferGate, GateCode.encode, update, Fields.row, added, coordCode, axisBit,
          h q (by simp [Gate.support])]
      · have hne : q.val ≠ j.val := fun hv => eq (Fin.ext hv)
        simpa [Seed.transferGate, GateCode.encode, update, axisBit, eq, hne] using row
  | T j => exact row
  | cnot c t distinct =>
    cases ax with
    | X =>
      by_cases eq : q = t
      · subst t
        simp [Seed.transferGate, GateCode.encode, update, Fields.row, added, coordCode, axisBit,
          h q (by simp [Gate.support]), h c (by simp [Gate.support])]
      · have hne : q.val ≠ t.val := fun hv => eq (Fin.ext hv)
        simpa [Seed.transferGate, GateCode.encode, update, axisBit, eq, hne] using row
    | Z =>
      by_cases eq : q = c
      · subst c
        simp [Seed.transferGate, GateCode.encode, update, Fields.row, added, coordCode, axisBit,
          h q (by simp [Gate.support]), h t (by simp [Gate.support])]
      · have hne : q.val ≠ c.val := fun hv => eq (Fin.ext hv)
        simpa [Seed.transferGate, GateCode.encode, update, axisBit, eq, hne] using row
  | fanout c ts separate => exact False.elim check

theorem rowFields_transfer {n : ℕ} (gs : List (Gate (Fin n)))
    (disjoint : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (ordinary : ∀ g ∈ gs, Seed.ordinary g) (i : Seed.Coord n) :
    ((gs.foldl (fun r g => Seed.transferGate g r) (fun x => [x])) i).map coordCode =
      (rowFields i.1.val (axisBit i.2) (gs.map GateCode.encode)).row := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq,
      true_and] at disjoint
    let rows := gs.foldl (fun r g => Seed.transferGate g r) (fun x => [x])
    have fresh (q : Fin n) (hq : q ∈ g.support) (a : Seed.Axis) : rows (q,a) = [(q,a)] := by
      apply transfer_fold_outside
      intro h hh forbidden
      exact Finset.disjoint_left.mp (disjoint.2 h hh) forbidden hq
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    change (Seed.transferGate g rows i).map coordCode = _
    have ord g' (h : g' ∈ gs) : Seed.ordinary g' := ordinary g' (List.mem_append_left _ h)
    have earlier : (rows i).map coordCode = _ := ih disjoint.1 ord
    have one := update_row g (ordinary g (by simp)) rows fresh i _ earlier
    simp only [rowFields, List.foldl_append, List.foldl_cons, List.foldl_nil] at one ⊢
    exact one

/-- This is the exact ordered row used by the native seed construction
on the original physical clock. -/
theorem rowFields_ofPhysical {n : ℕ} (l : Layer (Fin n))
    (ordinary : ∀ g ∈ l.gates, Seed.ordinary g) (i : Seed.Coord n) :
    (rowFields i.1.val (axisBit i.2) (l.gates.map GateCode.encode)).row =
      ((Seed.ofPhysical l).transfer i).map coordCode :=
  (rowFields_transfer l.gates l.disjoint ordinary i).symm


/-- A single queried field suffices for each reread of the same row. -/
inductive Field where
  | first | second | count

def Field.get (f : Field) (s : Fields) : ℕ :=
  match f with
  | .first => s.first
  | .second => s.second
  | .count => s.count

private def cnotTarget : GateCode → Option ℕ
  | .cnot _ t => some t
  | _ => none

private theorem less_eval {r cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (s : Fin r → Fin cap) (hcap : 1 < cap) (a b : Expr r) :
    ((Expr.arith .less a b).eval hp input pos s).val =
      if (a.eval hp input pos s).val < (b.eval hp input pos s).val then 1 else 0 := by
  change Arith.eval .less (a.eval hp input pos s).val (b.eval hp input pos s).val % cap = _
  simp only [Arith.eval]
  split <;> simp [Nat.mod_eq_of_lt hcap]

private theorem readTarget {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ extra g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) (tag : (s 1).val = opcode g) :
    ∀ v ∈ (cnotTarget g).toList,
      ((gateTail.run (by omega : 0 < cap) input pos s) 4).val = v := by
  cases g with
  | H q | S q | T q | fanout q ts => simp [cnotTarget]
  | cnot q t =>
    have three : ((Expr.const 3 : Expr 8).eval (by omega) input pos s).val = 3 :=
      Nat.mod_eq_of_lt (by omega)
    have four : ((Expr.const 4 : Expr 8).eval (by omega) input pos s).val = 4 :=
      Nat.mod_eq_of_lt hcap
    have tag' : ((Expr.reg 1 : Expr 8).eval (by omega) input pos s).val = 3 := tag
    have decode := unary_correct input pos (by omega : 1 < cap) s 0 4 (by decide)
      front suffix t tape fits start
    simpa [cnotTarget, gateTail, Code.run, less_eval input pos _ s (by omega : 1 < cap),
      tag', three, four] using decode.2.1

private theorem gateTarget_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) :
    ∀ v ∈ (cnotTarget g).toList, ((gate.run (by omega : 0 < cap) input pos s) 4).val = v := by
  let a := (unary 0 1).run (by omega : 0 < cap) input pos s
  let b := (unary 0 2).run (by omega : 0 < cap) input pos a
  have ta : input = Input.ofList
      (front ++ putNat (opcode g) ++ (putNat (primary g) ++ extra g ++ suffix)) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  obtain ⟨ac, atag, _⟩ := unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide)
    front (putNat (primary g) ++ extra g ++ suffix) (opcode g) ta fits start
  have tb : input = Input.ofList
      ((front ++ putNat (opcode g)) ++ putNat (primary g) ++ (extra g ++ suffix)) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  obtain ⟨bc, _, bk⟩ := unary_correct input pos (by omega : 1 < cap) a 0 2 (by decide)
    (front ++ putNat (opcode g)) (extra g ++ suffix) (primary g) tb fits (by simpa using ac)
  have tt : input = Input.ofList
      (((front ++ putNat (opcode g)) ++ putNat (primary g)) ++ extra g ++ suffix) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  have btag : (b 1).val = opcode g := (congrArg Fin.val (bk 1 (by decide) (by decide))).trans atag
  exact readTarget input pos hcap b g _ suffix tt fits
    (by simpa only [List.length_append] using bc) btag

def whenEq (a b : Expr 8) (body : Code 8) : Code 8 :=
  .branch (.arith .less a b) .skip (.branch (.arith .less b a) .skip body)

private theorem whenEq_run {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (s : Fin 8 → Fin cap) (hcap : 1 < cap) (a b : Expr 8) (body : Code 8) :
    (whenEq a b body).run hp input pos s =
      if (a.eval hp input pos s).val = (b.eval hp input pos s).val
        then body.run hp input pos s else s := by
  simp only [whenEq, Code.run, less_eval input pos hp s hcap]
  by_cases hl : (a.eval hp input pos s).val < (b.eval hp input pos s).val
  · simp [hl, Nat.ne_of_lt hl]
  · by_cases hg : (b.eval hp input pos s).val < (a.eval hp input pos s).val
    · simp [hl, hg, Nat.ne_of_gt hg]
    · have heq : (a.eval hp input pos s).val = (b.eval hp input pos s).val := by omega
      simp [heq]

def coordExpr (q a : Expr 8) : Expr 8 := .arith .add (.arith .mul (.const 2) q) a

private theorem coordExpr_eval {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (s : Fin 8 → Fin cap) (hcap : 2 < cap) (q a : Expr 8) (w b : ℕ)
    (qw : (q.eval hp input pos s).val = w) (ab : (a.eval hp input pos s).val = b)
    (fits : coordinate w b < cap) :
    ((coordExpr q a).eval hp input pos s).val = coordinate w b := by
  change ((2 % cap * (q.eval hp input pos s).val) % cap + (a.eval hp input pos s).val) % cap = _
  rw [qw, ab, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt (show 2*w < cap by
    simp only [coordinate] at fits; omega)]
  exact Nat.mod_eq_of_lt fits

def putField (f : Field) (one : Bool) (q a j b : Expr 8) : Code 8 :=
  .set 7 (match f with
  | .first => coordExpr q a
  | .second => if one then .const 0 else coordExpr j b
  | .count => .const (if one then 1 else 2))

/-- The encoded axis and selected field are control parameters of a fixed
program. The tape supplies the clock, wire and actual gate fields. -/
def mark (a : Seed.Axis) (f : Field) : Code 8 :=
  let tag : Expr 8 := .reg 1
  let primary : Expr 8 := .reg 2
  let target : Expr 8 := .reg 4
  let q := slotIndex
  let ax : Expr 8 := .const (axisBit a)
  .branch (.arith .less tag (.const 1))
    (whenEq q primary (putField f true q (.const (1-axisBit a)) q (.const 0)))
    (.branch (.arith .less tag (.const 2))
      (match a with
      | .X => .skip
      | .Z => whenEq q primary (putField f false q ax primary (.const 0)))
      (whenEq tag (.const 3) (match a with
      | .X => whenEq q target (putField f false q ax primary (.const 0))
      | .Z => whenEq q primary (putField f false q ax target (.const 1)))))


private theorem putField_run {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (s : Fin 8 → Fin cap) (hcap : 2 < cap) (f : Field) (one : Bool) (q a j b : Expr 8)
    (w x v y : ℕ)
    (qw : (q.eval hp input pos s).val = w) (ax : (a.eval hp input pos s).val = x)
    (jv : (j.eval hp input pos s).val = v) (by_ : (b.eval hp input pos s).val = y)
    (fits : coordinate w x < cap) (fits' : coordinate v y < cap) :
    let t := (putField f one q a j b).run hp input pos s
    t 0 = s 0 ∧ (t 7).val = f.get (if one then initial w x else added w x v y) := by
  have first := coordExpr_eval input pos hp s hcap q a w x qw ax fits
  have second := coordExpr_eval input pos hp s hcap j b v y jv by_ fits'
  cases f <;> cases one <;> simp [putField, Code.run, Field.get, first, second, initial, added,
    Expr.eval, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt (show 1 < cap by omega)]

private theorem mark_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (wire : ℕ) (a : Seed.Axis) (f : Field)
    (g : GateCode) (soFar : Fields) (result : (s 7).val = f.get soFar)
    (hopcode : (s 1).val = opcode g) (hprimary : (s 2).val = primary g)
    (htarget : ∀ v ∈ (cnotTarget g).toList, (s 4).val = v)
    (hwire : (slotIndex.eval (by omega : 0 < cap) input pos s).val = wire)
    (fits : 2*wire+1 < cap) (fits' : 2*(primary g)+1 < cap)
    (fits'' : ∀ v ∈ (cnotTarget g).toList, 2*v+1 < cap) :
    let t := (mark a f).run (by omega : 0 < cap) input pos s
    t 0 = s 0 ∧ (t 7).val = f.get (update wire (axisBit a) g soFar) := by
  let hp : 0 < cap := by omega
  have hs : 1 < cap := by omega
  have ht : 2 < cap := by omega
  have tag : ((Expr.reg 1 : Expr 8).eval hp input pos s).val = opcode g := hopcode
  have port : ((Expr.reg 2 : Expr 8).eval hp input pos s).val = primary g := hprimary
  have target (v : ℕ) (h : v ∈ (cnotTarget g).toList) :
      ((Expr.reg 4 : Expr 8).eval hp input pos s).val = v := htarget v h
  have constant (k : ℕ) (hk : k < cap) :
      ((Expr.const k : Expr 8).eval hp input pos s).val = k := Nat.mod_eq_of_lt hk
  have one := constant 1 (by omega)
  have two := constant 2 (by omega)
  have three := constant 3 (by omega)
  have zero := constant 0 hp
  have inverted : 1 - axisBit a ≤ 1 := Nat.sub_le _ _
  have hb : axisBit a ≤ 1 := by cases a <;> decide
  have start := putField_run input pos hp s ht f true slotIndex (.const (1-axisBit a))
    slotIndex (.const 0) wire (1-axisBit a) wire 0 hwire (constant _ (by omega)) hwire zero
    (by simp only [coordinate]; omega) (by simp only [coordinate]; omega)
  have addX := putField_run input pos hp s ht f false slotIndex (.const (axisBit a))
    (.reg 2) (.const 0) wire (axisBit a) (primary g) 0
    hwire (constant _ (by omega)) port zero (by simp only [coordinate]; omega)
    (by simp only [coordinate]; omega)
  simp only [mark, Code.run, less_eval input pos hp s hs, whenEq_run input pos hp s hs,
    tag, port, one, two, three, hwire]
  cases g with
  | H j =>
    by_cases h : wire = j
    · simpa [opcode, primary, update, h] using start
    · simp [opcode, primary, update, h, result]
  | S j =>
    cases a with
    | X => simp [opcode, axisBit, update, result, Code.run]
    | Z =>
      by_cases h : wire = j
      · simpa [opcode, primary, axisBit, update, h, whenEq_run input pos hp s hs, hwire, port] using addX
      · simp [opcode, primary, axisBit, update, h, result, whenEq_run input pos hp s hs, hwire, port]
  | T j | fanout j ts => simp [opcode, update, result]
  | cnot j k =>
    have kmem : k ∈ (cnotTarget (.cnot j k)).toList := by simp [cnotTarget]
    have tk := target k kmem
    have kfit := fits'' k kmem
    have addZ := putField_run input pos hp s ht f false slotIndex (.const (axisBit a))
      (.reg 4) (.const 1) wire (axisBit a) k 1
      hwire (constant _ (by omega)) tk one (by simp only [coordinate]; omega)
      (by simpa only [coordinate] using kfit)
    cases a with
    | X =>
      by_cases h : wire = k
      · simpa [opcode, primary, axisBit, update, h, tk, whenEq_run input pos hp s hs, hwire] using addX
      · simp [opcode, axisBit, update, h, tk, result, whenEq_run input pos hp s hs, hwire]
    | Z =>
      by_cases h : wire = j
      · simpa [opcode, primary, axisBit, update, h, whenEq_run input pos hp s hs, hwire, port] using addZ
      · simp [opcode, primary, axisBit, update, h, result, whenEq_run input pos hp s hs, hwire, port]

def step (a : Seed.Axis) (f : Field) : Code 8 :=
  .seq gate (mark a f)

private theorem step_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : 2*input.length+1 < cap) (start : (s 0).val = front.length)
    (wire : ℕ) (wireFits : wire ≤ input.length) (a : Seed.Axis) (f : Field) (soFar : Fields)
    (out : (s 7).val = f.get soFar)
    (wireIndex : ∀ u : Fin 8 → Fin cap,
      (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := (step a f).run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putGate g).length ∧
      (t 7).val = f.get (update wire (axisBit a) g soFar) := by
  have hp : 0 < cap := by omega
  obtain ⟨cursor, tag, port, frame⟩ := gate_correct input pos hcap s g front suffix tape
    (by omega) start
  have target' := gateTarget_correct input pos hcap s g front suffix tape (by omega) start
  let u := gate.run hp input pos s
  have keep : (u 7).val = f.get soFar :=
    (congrArg Fin.val (frame 7 (by decide))).trans out
  have len (k : ℕ) (h : k ∈ (cnotTarget g).toList) : k ≤ input.length := by
    rw [tape]
    cases g <;> simp [cnotTarget] at h
    subst k
    simp [Input.ofList, putGate, putNat]
    omega
  have pfit : primary g ≤ input.length := by
    rw [tape]
    simp [putGate_fields, Input.ofList, putNat]
    omega
  obtain ⟨still, actual⟩ := mark_correct input pos hcap u wire a f g soFar keep tag port target'
    (wireIndex u) (by omega) (by omega) (fun v hv => by have := len v hv; omega)
  exact ⟨(congrArg Fin.val still).trans cursor, actual⟩

private theorem steps_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ gs.flatMap putGate ++ suffix))
    (fits : 2*input.length+1 < cap) (start : (s 0).val = front.length)
    (wire : ℕ) (wireFits : wire ≤ input.length) (a : Seed.Axis) (f : Field) (soFar : Fields)
    (out : (s 7).val = f.get soFar)
    (wireIndex : ∀ u : Fin 8 → Fin cap,
      (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := ((step a f).run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = front.length + (gs.flatMap putGate).length ∧
      (t 7).val = f.get (gs.foldl (fun r g => update wire (axisBit a) g r) soFar) := by
  induction gs generalizing s front soFar with
  | nil => simp [start, out]
  | cons g gs ih =>
    let u := (step a f).run (by omega : 0 < cap) input pos s
    have head : input = Input.ofList (front ++ putGate g ++ (gs.flatMap putGate ++ suffix)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((front ++ putGate g) ++ gs.flatMap putGate ++ suffix) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨cursor, scanned⟩ := step_correct input pos hcap s g front (gs.flatMap putGate ++ suffix)
      head fits start wire wireFits a f soFar out wireIndex
    obtain ⟨done, result⟩ := ih u (front ++ putGate g) tail
      (by simpa only [List.length_append] using cursor) (update wire (axisBit a) g soFar) scanned wireIndex
    simp only [List.length_cons, Function.iterate_succ_apply, List.foldl_cons, List.flatMap_cons]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using done, result⟩


def initField (a : Seed.Axis) (f : Field) : Code 8 :=
  putField f true slotIndex (.const (axisBit a)) slotIndex (.const 0)

def scanRow (a : Seed.Axis) (f : Field) : Code 8 :=
  .seq (unary 0 6) (.seq (initField a f) (.repeat (.reg 6) (step a f)))

private theorem scanRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : 2*input.length+1 < cap) (start : (s 0).val = front.length)
    (wire : ℕ) (wireFits : wire ≤ input.length) (a : Seed.Axis) (f : Field)
    (wireIndex : ∀ u : Fin 8 → Fin cap,
      (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := (scanRow a f).run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧
      (t 7).val = f.get (rowFields wire (axisBit a) gs) := by
  have hp : 0 < cap := by omega
  let u := (unary 0 6).run hp input pos s
  let b := (initField a f).run hp input pos u
  have head : input = Input.ofList (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, _⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length head (by omega) start
  have tail : input = Input.ofList ((front ++ putNat gs.length) ++ gs.flatMap putGate ++ suffix) := by
    simpa only [putList, List.append_assoc] using tape
  have hb : axisBit a ≤ 1 := by cases a <;> decide
  have evalAxis : ((Expr.const (axisBit a) : Expr 8).eval hp input pos u).val = axisBit a :=
    Nat.mod_eq_of_lt (by omega)
  have eval0 : ((Expr.const 0 : Expr 8).eval hp input pos u).val = 0 := Nat.mod_eq_of_lt hp
  obtain ⟨bc, bf⟩ := putField_run input pos hp u (by omega) f true slotIndex (.const (axisBit a))
    slotIndex (.const 0) wire (axisBit a) wire 0 (wireIndex u) evalAxis (wireIndex u) eval0
    (by simp only [coordinate]; omega) (by simp only [coordinate]; omega)
  have init : (b 7).val = f.get (initial wire (axisBit a)) := bf
  have cursor : (b 0).val = (front ++ putNat gs.length).length :=
    (congrArg Fin.val bc).trans (by simpa only [List.length_append] using uc)
  have count : (b 6).val = gs.length := by simpa [b, initField, putField, Code.run] using un
  obtain ⟨cur, vals⟩ := steps_correct input pos hcap b gs (front ++ putNat gs.length) suffix
    tail fits cursor wire wireFits a f (initial wire (axisBit a)) init wireIndex
  change (((step a f).run hp input pos)^[(b 6).val] b 0).val =
      front.length + (putList putGate gs).length ∧
    (((step a f).run hp input pos)^[(b 6).val] b 7).val = _
  rw [count]
  exact ⟨by simpa only [putList, List.length_append, Nat.add_assoc] using cur, vals⟩

/-- Fixed eight-register query. Its input packs the source clock and
source wire in the same format as the checked T-occupancy query. -/
def transferQuery (a : Seed.Axis) (f : Field) : Query := .counter ⟨7, 2, .seq (unary 0 7)
  (.seq (unary 0 5) (.seq (.repeat clockIndex row) (.seq (scanRow a f) (.set 0 (.reg 7)))))⟩

theorem transferQuery_workspace (a : Seed.Axis) (f : Field) :
    ∃ C : ℕ, ∀ size, (transferQuery a f).workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, (transferQuery a f).workspaceBits_le⟩

theorem transferQuery_eval_of_shape (c : CircuitCode) (priorRows laterRows : List (List GateCode))
    (gs : List GateCode) (shape : c.clocks = priorRows ++ gs :: laterRows)
    (wire : ℕ) (wireBound : wire ≤ c.bits.length) (a : Seed.Axis) (f : Field) :
    (transferQuery a f).eval (Input.ofList c.bits) (gatePosition c priorRows.length wire) =
      f.get (rowFields wire (axisBit a) gs) := by
  let t := Input.ofList c.bits
  let pos := gatePosition c priorRows.length wire
  let cap := (t.length+2)^3
  have cap4 : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 0 < cap := by omega
  have fits : 2*t.length + 1 < cap := by
    have h : 2 * (t.length + 2) ≤ (t.length + 2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (t.length + 2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have rowLt : priorRows.length < t.length + 1 := by
    have h : c.clocks.length < t.length := by
      simp [t, Input.ofList, bits, putList, putNat]
      omega
    rw [shape] at h
    simp only [List.length_append, List.length_cons] at h
    omega
  have wireLt : wire < t.length + 1 := by
    change wire < c.bits.length + 1
    omega
  have ibound : pos < cap := calc
    pos < priorRows.length*(t.length+1)+(t.length+1) := Nat.add_lt_add_left wireLt _
    _ = (priorRows.length+1)*(t.length+1) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (t.length+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have indices (s : Fin 8 → Fin cap) :
      (clockIndex.eval hcap t pos s).val = priorRows.length ∧
      (slotIndex.eval hcap t pos s).val = wire :=
    packedIndices t _ _ hcap s (by omega) wireLt ibound
  let s : Fin 8 → Fin cap := fun _ => ⟨0, hcap⟩
  let u := (unary 0 7).run hcap t pos s
  let b := (unary 0 5).run hcap t pos u
  have uw : (u 0).val = (putNat c.width).length := by
    simpa only [List.length_nil, Nat.zero_add] using
      (unary_correct t pos (by omega : 1 < cap) s 0 7 (by decide) []
        (putList (putList putGate) c.clocks) c.width (by simp [t, bits]) (by omega) rfl).1
  let front := putNat c.width ++ putNat c.clocks.length
  have bc : (b 0).val = front.length := by
    have code : t = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
        c.clocks.flatMap (putList putGate)) := by simp [t, bits, putList, List.append_assoc]
    simpa only [front, List.length_append] using
      (unary_correct t pos (by omega : 1 < cap) u 0 5 (by decide) (putNat c.width)
        (c.clocks.flatMap (putList putGate)) c.clocks.length code (by omega) uw).1
  let tail := laterRows.flatMap (putList putGate)
  let rowBytes := priorRows.flatMap (putList putGate)
  have tape : t = Input.ofList (front ++ rowBytes ++ (putList putGate gs ++ tail)) := by
    have rows : c.clocks.flatMap (putList putGate) = rowBytes ++ (putList putGate gs ++ tail) := by
      simp only [shape, List.flatMap_append, List.flatMap_cons, rowBytes, tail]
    simp [t, bits, putList, rows, front, List.append_assoc]
  let d := (row.run hcap t pos)^[priorRows.length] b
  have dc : (d 0).val = (front ++ rowBytes).length := by
    have h := repeat_correct t pos hcap row 0 (fun _ => False) (putList putGate)
      (fun gs pre rest init eq begin_ => by
        obtain ⟨done, _, _, _⟩ := row_correct t pos cap4 init gs pre rest eq (by omega) begin_
        exact ⟨done, fun _ bad => bad.elim⟩)
      priorRows front (putList putGate gs ++ tail) b tape bc
    simpa only [List.length_append, rowBytes] using h.1
  have found := (scanRow_correct t pos cap4 d gs (front ++ rowBytes) tail
    (by simpa only [List.append_assoc] using tape) fits dc wire
    (by change wire ≤ c.bits.length; exact wireBound) a f (fun u => (indices u).2)).2
  simp only [transferQuery, Query.eval, CounterMachine.eval, CounterMachine.capacity, Code.run,
    Expr.eval, Function.update_self]
  have clock : (clockIndex.eval hcap t pos b).val = priorRows.length := (indices b).1
  change (((scanRow a f).run hcap t pos) ((row.run hcap t pos)^[
    ((clockIndex.eval hcap t pos b).val)] b) 7).val = _
  rw [clock]
  exact found

theorem transferQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length) (wire : ℕ)
    (wireBound : wire ≤ c.bits.length) (a : Seed.Axis) (f : Field) :
    (transferQuery a f).eval (Input.ofList c.bits) (gatePosition c clock.val wire) =
      f.get (rowFields wire (axisBit a) c.clocks[clock.val]) := by
  have shape := List.take_append_drop clock.val c.clocks
  rw [List.drop_eq_getElem_cons clock.isLt] at shape
  have h := transferQuery_eval_of_shape c (c.clocks.take clock.val) (c.clocks.drop (clock.val+1))
    c.clocks[clock.val] shape.symm wire wireBound a f
  simpa only [List.length_take, Nat.min_eq_left clock.isLt.le] using h

/-- The three fixed field queries together recover exactly the ordered
transfer row of the corresponding physical seed compiler. -/
theorem transferQuery_ofPhysical {n : ℕ} (p : Program (Fin n)) (clock : Fin p.length)
    (i : Seed.Coord n) (ordinary : ∀ g ∈ p[clock.val].gates, Seed.ordinary g) :
    let get := fun f => (transferQuery i.2 f).eval (Input.ofList (encode p).bits)
      (gatePosition (encode p) clock.val i.1.val)
    (Fields.mk (get .first) (get .second) (get .count)).row =
      ((Seed.ofPhysical p[clock.val]).transfer i).map coordCode := by
  have width : n ≤ (encode p).bits.length := by simp [encode, bits, putNat]
  have bound : clock.val < (encode p).clocks.length := by simp [encode]
  have q (f : Field) := transferQuery_eval (encode p) ⟨clock.val, bound⟩ i.1.val
    (i.1.isLt.le.trans width) i.2 f
  dsimp only
  rw [q .first, q .second, q .count]
  have code : (encode p).clocks[clock.val] = p[clock.val].gates.map GateCode.encode := by
    simp [encode]
  rw [code]
  exact rowFields_ofPhysical p[clock.val] ordinary i


private theorem rows_filter_clifford {n : ℕ} (gs : List (Gate (Fin n)))
    (rs : Seed.Coord n → List (Seed.Coord n)) :
    (gs.filter (FlagEncoding.keep (fun _ => false))).foldl (fun r g => Seed.transferGate g r) rs =
      gs.foldl (fun r g => Seed.transferGate g r) rs := by
  induction gs generalizing rs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | T j =>
      have tj : Seed.transferGate (Gate.T j) rs = rs := rfl
      simpa [List.filter_cons, FlagEncoding.keep, FlagEncoding.tWire, tj] using ih rs
    | H j | S j | cnot j k distinct | fanout j ks separate =>
      simpa [List.filter_cons, FlagEncoding.keep, FlagEncoding.tWire] using ih _

private theorem transfer_fold_nodup {n : ℕ} (gs : List (Gate (Fin n)))
    (disjoint : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (ordinary : ∀ g ∈ gs, Seed.ordinary g) (i : Seed.Coord n) :
    ((gs.foldl (fun r g => Seed.transferGate g r) (fun x => [x])) i).Nodup := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq,
      true_and] at disjoint
    let rows := gs.foldl (fun r g => Seed.transferGate g r) (fun x => [x])
    have fresh (q : Fin n) (hq : q ∈ g.support) (a : Seed.Axis) : rows (q,a) = [(q,a)] := by
      apply transfer_fold_outside
      intro h hh forbidden
      exact Finset.disjoint_left.mp (disjoint.2 h hh) forbidden hq
    have earlier : (rows i).Nodup := ih disjoint.1
      (fun g' hg' => ordinary g' (List.mem_append_left _ hg'))
    have gOrd := ordinary g (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Seed.transferGate g rows i).Nodup
    obtain ⟨q, ax⟩ := i
    cases g with
    | H j =>
      by_cases eq : q = j
      · subst j
        cases ax <;> simp [Seed.transferGate, fresh q (by simp [Gate.support])]
      · simpa [Seed.transferGate, eq] using earlier
    | S j =>
      cases ax with
      | X => simpa [Seed.transferGate] using earlier
      | Z =>
        by_cases eq : q = j
        · subst j
          simp [Seed.transferGate, fresh q (by simp [Gate.support])]
        · simpa [Seed.transferGate, eq] using earlier
    | T j => exact earlier
    | cnot c t distinct =>
      cases ax with
      | X =>
        by_cases eq : q = t
        · subst t
          simp [Seed.transferGate, fresh q (by simp [Gate.support]), fresh c (by simp [Gate.support]),
            distinct.symm]
        · simpa [Seed.transferGate, eq] using earlier
      | Z =>
        by_cases eq : q = c
        · subst c
          simp [Seed.transferGate, fresh q (by simp [Gate.support]), fresh t (by simp [Gate.support]),
            distinct]
        · simpa [Seed.transferGate, eq] using earlier
    | fanout q ts separate => exact False.elim gOrd

private theorem indicator_parity {A : Type} [DecidableEq A] (ls : List A) (h : ls.Nodup) (j : A) :
    Junction.parity (ls.map fun k => decide (k = j)) = decide (j ∈ ls) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have nd := List.nodup_cons.mp h
    simp only [List.map_cons, Junction.parity, List.foldr_cons]
    change xor (decide (x = j)) (Junction.parity (xs.map fun k => decide (k = j))) = _
    rw [ih nd.2]
    by_cases he : x = j
    · subst x
      simp [nd.1]
    · simp [he, Ne.symm he]

open Seed.Native.Spread in
/-- The compiler's deterministic order realizes the same frame row as
the manuscript's unordered nonzero Tableau support. -/
theorem ordinaryStage_transfer_perm {n : ℕ} (l : Layer (Fin n))
    (ordinary : ∀ g ∈ l.gates, Seed.ordinary g) (i : Seed.Coord n) :
    ((Seed.ofPhysical l).transfer i).Perm (transfers (Manuscript.ordinaryStage l).clifford i) := by
  let p := (Manuscript.ordinaryStage l).clifford
  let rs := (Seed.ofPhysical l).transfer
  have mat : CliffordFactor.matrix rs = CliffordFactor.matrix (transfers p) := by
    rw [transfer_matrix_eq, tableau]
    simp only [p, Manuscript.ordinaryStage, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      FlagEncoding.selected]
    change CliffordFactor.matrix rs =
      CliffordFactor.gateProduct (l.gates.filter (FlagEncoding.keep (fun _ => false)))
    rw [← CliffordFactor.product_eq_rows, rows_filter_clifford]
    rfl
  have nr : (rs i).Nodup := transfer_fold_nodup l.gates l.disjoint ordinary i
  have ns : (transfers p i).Nodup := (support p i).nodup_toList
  apply List.perm_iff_count.mpr
  intro j
  rw [nr.count, ns.count]
  have parity := congrFun (CliffordFactor.readout_eq rs (transfers p) mat (fun k => decide (k = j))) i
  change Junction.parity ((rs i).map fun k => decide (k = j)) =
    Junction.parity ((transfers p i).map fun k => decide (k = j)) at parity
  rw [indicator_parity _ nr, indicator_parity _ ns] at parity
  by_cases hr : j ∈ rs i <;> by_cases hs : j ∈ transfers p i <;>
    simp [hr, hs] at parity ⊢

open Seed.Native.Spread in
/-- The concrete source tape supplies every nonzero entry of the
manuscript's ordinary-stage Clifford frame, with its deterministic row
order immaterial to parity. -/
theorem transferQuery_ordinaryStage {n : ℕ} (p : Program (Fin n)) (clock : Fin p.length)
    (i : Seed.Coord n) (ordinary : ∀ g ∈ p[clock.val].gates, Seed.ordinary g) :
    let get := fun f => (transferQuery i.2 f).eval (Input.ofList (encode p).bits)
      (gatePosition (encode p) clock.val i.1.val)
    ((Fields.mk (get .first) (get .second) (get .count)).row).Perm
      ((transfers (Manuscript.ordinaryStage p[clock.val]).clifford i).map coordCode) := by
  dsimp only
  rw [transferQuery_ofPhysical p clock i ordinary]
  exact (ordinaryStage_transfer_perm p[clock.val] ordinary i).map coordCode

end DepthReduction.Uniform.TerminalSeedTransfer
