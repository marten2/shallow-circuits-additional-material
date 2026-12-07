module

public import DepthReduction.Parallel

/-! # A bit encoding of the native circuit model

Descriptions use numbered wires and an ordered list of clock rows.
Natural fields are unary runs terminated by a zero. List fields are
prefixed with their length, including the clock and per-clock gate lists.
This explicit encoding trades polynomial overhead for a small grammar.
Validation uses exactly the native circuit's support conditions.
-/

@[expose] public section

namespace DepthReduction.Uniform

open Circuit

/-- The raw fields have no well-formedness evidence. -/
inductive GateCode where
  | H (wire : ℕ)
  | S (wire : ℕ)
  | T (wire : ℕ)
  | cnot (control target : ℕ)
  | fanout (control : ℕ) (targets : List ℕ)
  deriving DecidableEq, Repr

structure CircuitCode where
  width : ℕ
  clocks : List (List GateCode)
  deriving DecidableEq, Repr

namespace GateCode

def encode {w : ℕ} : Gate (Fin w) → GateCode
  | .H q => .H q.val
  | .S q => .S q.val
  | .T q => .T q.val
  | .cnot c t _ => .cnot c.val t.val
  | .fanout c qs _ => .fanout c.val (((List.finRange w).filter (· ∈ qs)).map Fin.val)

def decodeWire (w i : ℕ) : Option (Fin w) := if h : i < w then some ⟨i, h⟩ else none

@[simp] theorem decodeWire_val {w : ℕ} (i : Fin w) : decodeWire w i.val = some i := by
  simp [decodeWire, i.isLt]

private theorem mapM_map_encode {α β : Type} (p : α → β) (q : β → Option α)
    (h : ∀ a, q (p a) = some a) (xs : List α) :
    (xs.map p).mapM q = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h, ih]

/-- Reject out-of-range wire IDs and gates with an illegal control.
Repeated entries in a fanout's target list denote one target. -/
def decode (w : ℕ) : GateCode → Option (Gate (Fin w))
  | .H q => (decodeWire w q).map .H
  | .S q => (decodeWire w q).map .S
  | .T q => (decodeWire w q).map .T
  | .cnot c t => do
    let c ← decodeWire w c
    let t ← decodeWire w t
    if h : c ≠ t then some (.cnot c t h) else none
  | .fanout c ts => do
    let c ← decodeWire w c
    let ts ← ts.mapM (decodeWire w)
    if h : c ∉ ts.toFinset then some (.fanout c ts.toFinset h) else none

@[simp] theorem decode_encode {w : ℕ} (g : Gate (Fin w)) : decode w (encode g) = some g := by
  cases g with
  | H q | S q | T q => simp [decode, encode]
  | cnot c t h => simp [decode, encode, h]
  | fanout c ts h =>
    let xs := (List.finRange w).filter (· ∈ ts)
    have hx : xs.toFinset = ts := by
      ext i
      simp [xs]
    have hc : c ∉ xs := fun hc => h (hx ▸ List.mem_toFinset.mpr hc)
    change (do
      let c ← decodeWire w c.val
      let vs ← (xs.map Fin.val).mapM (decodeWire w)
      if h : c ∉ vs.toFinset then some (Gate.fanout c vs.toFinset h) else none) =
        some (Gate.fanout c ts h)
    simp [mapM_map_encode Fin.val (decodeWire w) decodeWire_val xs, hx, hc]

/-- Rename the numerical fields in a gate occurrence. The caller supplies
the corresponding wire embedding when proving validation. -/
def mapWires (f : ℕ → ℕ) : GateCode → GateCode
  | .H q => .H (f q)
  | .S q => .S (f q)
  | .T q => .T (f q)
  | .cnot c t => .cnot (f c) (f t)
  | .fanout c ts => .fanout (f c) (ts.map f)

private theorem mapM_map_some {α β γ : Type} (p : α → β) (q : β → Option γ)
    (f : α → γ) (ok : ∀ a, q (p a) = some (f a)) (xs : List α) :
    (xs.map p).mapM q = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ok, ih]

theorem decode_mapWires_encode {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (ok : ∀ i : Fin w, f i.val = (e i).val) (g : Gate (Fin w)) :
    decode v ((encode g).mapWires f) = some (g.rename e) := by
  cases g with
  | H q | S q | T q => simp [decode, encode, mapWires, Gate.rename, ok]
  | cnot c t h => simp [decode, encode, mapWires, Gate.rename, ok, e.injective.ne h]
  | fanout c ts h =>
    let xs := (List.finRange w).filter (· ∈ ts)
    have hx : List.toFinset (xs.map e) = ts.map e := by
      ext j
      simp [xs, List.mem_map, Finset.mem_map]
    have hf : ((xs.map Fin.val).map f).mapM (decodeWire v) = some (xs.map e) := by
      rw [List.map_map]
      exact mapM_map_some _ _ _ (fun j => by simp [ok]) xs
    change (do
      let c ← decodeWire v (f c.val)
      let vs ← ((xs.map Fin.val).map f).mapM (decodeWire v)
      if h : c ∉ vs.toFinset then some (Gate.fanout c vs.toFinset h) else none) =
        some ((Gate.fanout c ts h).rename e)
    rw [ok, decodeWire_val]
    change (Option.bind (((xs.map Fin.val).map f).mapM (decodeWire v))
      (fun vs => if h : e c ∉ vs.toFinset then some (Gate.fanout (e c) vs.toFinset h) else none)) = _
    rw [hf]
    simp [Option.bind, hx, h, Gate.rename]

end GateCode

namespace CircuitCode

def encode {w : ℕ} (p : Program (Fin w)) : CircuitCode :=
  ⟨w, p.map fun l => l.gates.map GateCode.encode⟩

def decodeClock (w : ℕ) (l : List GateCode) : Option (Layer (Fin w)) := do
  let gs ← l.mapM (GateCode.decode w)
  if h : gs.Pairwise (fun g h => Disjoint g.support h.support)
    then some ⟨gs, h⟩ else none

def decode (c : CircuitCode) : Option (Program (Fin c.width)) :=
  c.clocks.mapM (decodeClock c.width)

@[simp] theorem decodeClock_encode {w : ℕ} (l : Layer (Fin w)) :
    decodeClock w (l.gates.map GateCode.encode) = some l := by
  cases l with
  | mk gs disjoint =>
    have h := GateCode.mapM_map_encode GateCode.encode (GateCode.decode w) GateCode.decode_encode gs
    simp [decodeClock, h, disjoint]

@[simp] theorem decode_encode {w : ℕ} (p : Program (Fin w)) :
    (encode p).decode = some p :=
  GateCode.mapM_map_encode _ _ decodeClock_encode p

def putNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def getNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: bs => some (0, bs)
  | true :: bs => (getNat bs).map fun (n, rest) => (n + 1, rest)

@[simp] theorem getNat_putNat (n : ℕ) (rest : List Bool) :
    getNat (putNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := congrArg (Option.map (fun (k, bs) => (k + 1, bs))) ih
    simpa [putNat, List.replicate_succ, getNat] using h

def putList {α : Type} (put : α → List Bool) (xs : List α) : List Bool :=
  putNat xs.length ++ xs.flatMap put

def getMany {α : Type} (get : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (x, rest) ← get bs
    let (xs, rest) ← getMany get n rest
    pure (x :: xs, rest)

def getList {α : Type} (get : List Bool → Option (α × List Bool)) (bs : List Bool) :
    Option (List α × List Bool) := do
  let (n, bs) ← getNat bs
  getMany get n bs

private theorem getMany_flatMap {α : Type} (put : α → List Bool)
    (get : List Bool → Option (α × List Bool))
    (ok : ∀ x bs, get (put x ++ bs) = some (x, bs))
    (xs : List α) (rest : List Bool) :
    getMany get xs.length (xs.flatMap put ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [getMany, List.append_assoc, ok, ih]

theorem getList_putList {α : Type} (put : α → List Bool)
    (get : List Bool → Option (α × List Bool))
    (ok : ∀ x bs, get (put x ++ bs) = some (x, bs))
    (xs : List α) (rest : List Bool) :
    getList get (putList put xs ++ rest) = some (xs, rest) := by
  simp [getList, putList, List.append_assoc, getNat_putNat, getMany_flatMap put get ok]

def putGate : GateCode → List Bool
  | .H q => putNat 0 ++ putNat q
  | .S q => putNat 1 ++ putNat q
  | .T q => putNat 2 ++ putNat q
  | .cnot c t => putNat 3 ++ putNat c ++ putNat t
  | .fanout c ts => putNat 4 ++ putNat c ++ putList putNat ts

def getGate (bs : List Bool) : Option (GateCode × List Bool) := do
  let (tag, bs) ← getNat bs
  let (q, bs) ← getNat bs
  match tag with
  | 0 => some (.H q, bs)
  | 1 => some (.S q, bs)
  | 2 => some (.T q, bs)
  | 3 => do
    let (t, bs) ← getNat bs
    pure (.cnot q t, bs)
  | 4 => do
    let (ts, bs) ← getList getNat bs
    pure (.fanout q ts, bs)
  | _ => none

@[simp] theorem getGate_putGate (g : GateCode) (rest : List Bool) :
    getGate (putGate g ++ rest) = some (g, rest) := by
  cases g <;>
    simp [getGate, putGate, List.append_assoc, getNat_putNat,
      getList_putList putNat getNat getNat_putNat]

/-- The output begins with the wire count, then emits clock rows in order. -/
def bits (c : CircuitCode) : List Bool := putNat c.width ++ putList (putList putGate) c.clocks

private theorem length_flatMap_le {α β : Type} (f : α → List β) (xs : List α) (b : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) |>.trans_eq (Nat.add_comm ..)

/-- The unary fields cost at most a quadratic number of bits in the wire
count for each native gate, including a full fanout. -/
theorem putGate_encode_length_le {w : ℕ} (g : Gate (Fin w)) :
    (putGate (GateCode.encode g)).length ≤ w*w + 2*w + 6 := by
  cases g with
  | H q | S q | T q =>
    simp [putGate, GateCode.encode, putNat]
    omega
  | cnot c t ok =>
    simp [putGate, GateCode.encode, putNat]
    have hc := c.isLt
    have ht := t.isLt
    omega
  | fanout c ts ok =>
    let xs := (List.finRange w).filter (· ∈ ts)
    have hn : (xs.map Fin.val).length ≤ w := by
      simpa [xs] using List.length_filter_le (fun x => decide (x ∈ ts)) (List.finRange w)
    have hb : ((xs.map Fin.val).flatMap putNat).length ≤ (xs.map Fin.val).length*w := by
      apply length_flatMap_le
      intro i hi
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hi
      simp [putNat]
    have hm := hb.trans (Nat.mul_le_mul_right w hn)
    have hc := c.isLt
    change (putGate (.fanout c.val (xs.map Fin.val))).length ≤ _
    simp only [putGate, putList, List.length_append]
    have lengthNat (n) : (putNat n).length = n + 1 := by simp [putNat]
    rw [lengthNat, lengthNat, lengthNat]
    omega

/-- Cost of the explicit output tape in terms of the number of wire IDs,
clock rows, and gate occurrences. -/
theorem bits_encode_length_le {w : ℕ} (p : Program (Fin w)) :
    (encode p).bits.length ≤
      w + 2 + 2*p.length + (p.map fun l => l.gates.length).sum*(w*w + 2*w + 7) := by
  let emit (l : Layer (Fin w)) := putList putGate (l.gates.map GateCode.encode)
  let B := w*w + 2*w + 7
  have clock (l : Layer (Fin w)) : (emit l).length ≤ 1 + l.gates.length*B := by
    have h := length_flatMap_le putGate (l.gates.map GateCode.encode) (w*w + 2*w + 6)
      (fun x hx => by
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
        exact putGate_encode_length_le g)
    simp only [List.length_map] at h
    simp only [emit, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton, List.length_map, B]
    rw [show w*w + 2*w + 7 = (w*w + 2*w + 6) + 1 from by omega, Nat.mul_add, Nat.mul_one]
    omega
  have rows : (p.flatMap emit).length ≤ p.length + (p.map fun l => l.gates.length).sum*B := by
    induction p with
    | nil => simp
    | cons l p ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
        List.sum_cons, Nat.add_mul]
      have h := clock l
      omega
  have expand : (encode p).bits.length = w + 2 + p.length + (p.flatMap emit).length := by
    simp only [encode, bits, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton, List.length_map, List.flatMap_map, emit]
    omega
  rw [expand]
  change _ ≤ w + 2 + 2*p.length + (p.map fun l => l.gates.length).sum*B
  omega

def parse (bs : List Bool) : Option CircuitCode := do
  let (width, bs) ← getNat bs
  let (clocks, rest) ← getList (getList getGate) bs
  if rest.isEmpty then some ⟨width, clocks⟩ else none

@[simp] theorem parse_bits (c : CircuitCode) : parse c.bits = some c := by
  cases c with
  | mk width clocks =>
    have h := getList_putList (putList putGate) (getList getGate)
      (getList_putList _ _ getGate_putGate) clocks []
    simp only [List.append_nil] at h
    simp [parse, bits, h]

theorem bits_injective : Function.Injective bits := by
  intro c d eq
  simpa using congrArg parse eq

/-- Successful parsing plus successful gate and clock validation. -/
def read (bs : List Bool) : Option (Σ w, Program (Fin w)) := do
  let c ← parse bs
  let p ← c.decode
  pure ⟨c.width, p⟩

@[simp] theorem read_bits (c : CircuitCode) :
    read c.bits = c.decode.map (Sigma.mk c.width) := by
  simp only [read, parse_bits, Option.bind, bind]
  cases h : c.decode <;> rfl

@[simp] theorem read_encode_bits {w : ℕ} (p : Program (Fin w)) :
    read (encode p).bits = some ⟨w, p⟩ := by
  rw [read_bits, decode_encode]
  rfl

/-- Compose descriptions on the same wire bank by concatenating clock rows. -/
def serial (p q : CircuitCode) : Option CircuitCode :=
  if p.width = q.width then some ⟨p.width, p.clocks ++ q.clocks⟩ else none

@[simp] theorem serial_encode {w : ℕ} (p q : Program (Fin w)) :
    serial (encode p) (encode q) = some (encode (p ++ q)) := by
  simp [serial, encode]

theorem serial_action {w : ℕ} (p q : Program (Fin w)) (ψ : Ket (Fin w)) :
    ∃ c, serial (encode p) (encode q) = some c ∧
      read c.bits = some ⟨w, p ++ q⟩ ∧ run (p ++ q) ψ = run q (run p ψ) :=
  ⟨encode (p ++ q), serial_encode p q, read_encode_bits _, run_append p q ψ⟩

def parallelRows : List (List GateCode) → List (List GateCode) → List (List GateCode)
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p ++ q) :: parallelRows ps qs

/-- Compose descriptions on disjoint wire banks. Source IDs in the
right bank are offset before the clock rows are zipped. -/
def parallelCode (p q : CircuitCode) : CircuitCode :=
  ⟨p.width + q.width, parallelRows p.clocks (q.clocks.map (List.map (GateCode.mapWires (p.width + ·))))⟩

theorem parallelRows_length (p q : List (List GateCode)) :
    (parallelRows p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [parallelRows]
  | cons p ps ih =>
    cases q with
    | nil => simp [parallelRows]
    | cons q qs =>
      simp only [parallelRows, List.length_cons, ih]
      omega

/-- Missing clock rows supply no gates. This is the indexed routing
rule used by a future serialized parallel-output query. -/
theorem parallelRows_lookup (p q : List (List GateCode)) (i : ℕ) :
    ((parallelRows p q)[i]?).getD [] = (p[i]?).getD [] ++ (q[i]?).getD [] := by
  induction p generalizing q i with
  | nil => simp [parallelRows]
  | cons l ps ih =>
    cases q with
    | nil => simp [parallelRows]
    | cons r qs => cases i <;> simp [parallelRows, ih]

/-- A gate-slot query uses a left-bank gate at the same index or a
right-bank gate at the adjusted index, with the wire offset applied. -/
theorem parallelCode_slot (p q : CircuitCode) (clock slot : ℕ) :
    (((parallelCode p q).clocks[clock]?).getD [])[slot]? =
      let left := (p.clocks[clock]?).getD []
      let right := (q.clocks[clock]?).getD []
      if slot < left.length then left[slot]?
      else (right[slot - left.length]?).map (GateCode.mapWires (p.width + ·)) := by
  have offset :
      (((q.clocks.map (List.map (GateCode.mapWires (p.width + ·))))[clock]?).getD []) =
        ((q.clocks[clock]?).getD []).map (GateCode.mapWires (p.width + ·)) := by
    rw [List.getElem?_map]
    cases q.clocks[clock]? <;> rfl
  simp only [parallelCode, parallelRows_lookup]
  rw [offset, List.getElem?_append]
  simp only [List.getElem?_map]

private def leftWire (w v : ℕ) : Fin w ↪ Fin (w+v) :=
  (Function.Embedding.inl : Fin w ↪ Fin w ⊕ Fin v).trans finSumFinEquiv.toEmbedding

private def rightWire (w v : ℕ) : Fin v ↪ Fin (w+v) :=
  (Function.Embedding.inr : Fin v ↪ Fin w ⊕ Fin v).trans finSumFinEquiv.toEmbedding

private theorem decode_parallel_clock {w v : ℕ} (p : Layer (Fin w)) (q : Layer (Fin v)) :
    decodeClock (w+v) (p.gates.map GateCode.encode ++
      q.gates.map (fun g => (GateCode.encode g).mapWires (w + ·))) =
      some ((parallelLayer p q).rename finSumFinEquiv.toEmbedding) := by
  let gs := (parallelLayer p q).rename finSumFinEquiv.toEmbedding
  have hl : (p.gates.map GateCode.encode).mapM (GateCode.decode (w+v)) =
      some (p.gates.map (Gate.rename (leftWire w v))) := by
    apply GateCode.mapM_map_some
    intro g
    have h := GateCode.decode_mapWires_encode id (leftWire w v) (fun _ => rfl) g
    have mid (c : GateCode) : c.mapWires id = c := by cases c <;> simp [GateCode.mapWires]
    rwa [mid] at h
  have hr : (q.gates.map (fun g => (GateCode.encode g).mapWires (w + ·))).mapM (GateCode.decode (w+v)) =
      some (q.gates.map (Gate.rename (rightWire w v))) :=
    GateCode.mapM_map_some _ _ _ (GateCode.decode_mapWires_encode _ _ fun _ => rfl) _
  have names {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (e : α ↪ β) (f : β ↪ γ) (g : Gate α) : (g.rename e).rename f = g.rename (e.trans f) := by
    cases g with
    | H _ | S _ | T _ | cnot _ _ _ => rfl
    | fanout c ts ok => simp [Gate.rename, Finset.map_map]
  have gates : gs.gates = p.gates.map (Gate.rename (leftWire w v)) ++
      q.gates.map (Gate.rename (rightWire w v)) := by
    simp [gs, parallelLayer, Layer.rename, List.map_map, Function.comp_def, names, leftWire, rightWire]
  unfold decodeClock
  rw [List.mapM_append, hl, hr]
  change (if h : _ then some ⟨_, h⟩ else none) = some gs
  rw [← gates, dite_eq_left gs.disjoint]

private theorem decode_parallelRows {w v : ℕ} (p : Program (Fin w)) (q : Program (Fin v)) :
    (parallelRows (p.map fun l => l.gates.map GateCode.encode)
        (q.map fun l => l.gates.map fun g => (GateCode.encode g).mapWires (w + ·))).mapM
      (decodeClock (w + v)) =
      some ((Circuit.parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  have onlyLeft (ls : Program (Fin w)) :
      (ls.map fun l => l.gates.map GateCode.encode).mapM (decodeClock (w+v)) =
        some (ls.map fun l => (parallelLayer l idle).rename
          (finSumFinEquiv (m := w) (n := v)).toEmbedding) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have h := decode_parallel_clock (v := v) l idle
      simp only [show (idle : Layer (Fin v)).gates = [] from rfl,
        List.map_nil, List.append_nil] at h
      simp [h, ih]
  have onlyRight (ls : Program (Fin v)) :
      (ls.map fun l => l.gates.map (fun g => (GateCode.encode g).mapWires (w + ·))).mapM
        (decodeClock (w+v)) =
        some (ls.map fun l => (parallelLayer idle l).rename
          (finSumFinEquiv (m := w) (n := v)).toEmbedding) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have h := decode_parallel_clock (w := w) idle l
      simp only [show (idle : Layer (Fin w)).gates = [] from rfl,
        List.map_nil, List.nil_append] at h
      simp [h, ih]
  induction p generalizing q with
  | nil =>
    simp only [List.map_nil, parallelRows, Circuit.parallel, List.map_map, Function.comp_def]
    exact onlyRight q
  | cons l ps ih =>
    cases q with
    | nil =>
      have h := decode_parallel_clock (v := v) l idle
      simp only [show (idle : Layer (Fin v)).gates = [] from rfl,
        List.map_nil, List.append_nil] at h
      simp only [List.map_nil, List.map_cons, parallelRows, Circuit.parallel, List.map_map,
        Function.comp_def]
      rw [List.mapM_cons, h, onlyLeft ps]
      rfl
    | cons r qs =>
      simp only [List.map_cons, parallelRows, Circuit.parallel]
      rw [List.mapM_cons, decode_parallel_clock, ih]
      rfl

theorem decode_parallel_encode {w v : ℕ} (p : Program (Fin w)) (q : Program (Fin v)) :
    (parallelCode (encode p) (encode q)).decode =
      some ((Circuit.parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  change (parallelRows (p.map fun l => l.gates.map GateCode.encode)
      ((q.map fun l => l.gates.map GateCode.encode).map
        (List.map (GateCode.mapWires (w + ·))))).mapM (decodeClock (w+v)) = _
  simp only [List.map_map, Function.comp_def]
  exact decode_parallelRows p q

theorem parallel_encoding_action {w v : ℕ} (p : Program (Fin w)) (q : Program (Fin v))
    (ψ : Ket (Fin w)) (φ : Ket (Fin v)) :
    let c := parallelCode (encode p) (encode q)
    let r := (Circuit.parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)
    read c.bits = some ⟨w+v, r⟩ ∧
      run r (relabel finSumFinEquiv (tensor ψ φ)) =
        relabel finSumFinEquiv (tensor (run p ψ) (run q φ)) := by
  refine ⟨?_, ?_⟩
  · rw [read_bits, decode_parallel_encode]
    rfl
  · rw [rename_run, parallel_run]

end CircuitCode

end DepthReduction.Uniform
