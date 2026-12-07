module

public import DepthReduction.ExtractionOrdering
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.SerializedCircuitSerial
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorCountingSeedEmit
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.InversePaddedNativeDecoded
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Strict-logspace circuit combinators and bit-length bounds for `ArithmeticUniform`

Provides uniform `Logspace.Query` arithmetic helpers, width-padding (`padCircuitWidth`),
parallel `R`-copy circuit replication (`replicateCircuit`), static sequential folding
(`serialFold`), exact parallel-to-sequential quantum semantics via `ExtractionOrdering.sweep_commute`,
clean placed-circuit slicing lemmas, and explicit `CircuitCode.bits.length` bounds for every
combinator (crucial for bounding tape growth inside `ContractingStack`). -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)
open ShorIntervalSource (idleFrame idleFrame_output)
open ShorParityEmit (serialGen)
open ShorResidueSource (emitIndexedGateRow emitIndexedGateRow_output)
open ShorProductExtensionPacking (indexedOutput)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Uniform `Logspace.Query` helpers -/

/-- Constant-0-indexed reindexing of a query `q` so it is position-independent. -/
def constQ (q : Query) : Query := .reindex q (smallQuery 0)

theorem constQ_eval (q : Query) (t : Input) (i : ℕ) :
    (constQ q).eval t i = q.eval t 0 := by
  simp [constQ, Query.eval, smallQuery_eval]

def addQ := Query.arithAt .add
def subQ := Query.arithAt .sub
def mulQ := Query.arithAt .mul
def divQ := Query.arithAt .div
def modQ := Query.arithAt .mod

def chooseLtQ (a b yes no : Query) : Query :=
  chooseQuery (lessQuery a b) yes no

def chooseEqQ (a b yes no : Query) : Query :=
  chooseQuery (eqQuery a b) yes no

def maxQ (a b : Query) : Query := chooseLtQ a b b a
def minQ (a b : Query) : Query := chooseLtQ a b a b

/-- Static natural-number power of a query. -/
def powQ (base : Query) : ℕ → Query
  | 0 => smallQuery 1
  | n + 1 => mulQ (powQ base n) base

/-- Compute `Nat.clog 2 (q.eval t 0 + 1)` as a position-independent `Query`. -/
def clog2SuccQ (q : Query) : Query :=
  constQ (.pullback ShorCountingSeed.probeWidthQuery (constQ q) (blankLength (constQ q)).bitQuery)

/-- Compute `2 ^ (expQ.eval t i)` when `2 ^ (expQ.eval t i) ≤ t.length + 2`. -/
def twoPowQ (expQ : Query) : Query :=
  .reindex ShorCountPrepRadix.twoPowAt expQ

theorem addQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (addQ a b).eval t i = a.eval t i + b.eval t i := rfl

theorem subQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (subQ a b).eval t i = a.eval t i - b.eval t i := rfl

theorem mulQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (mulQ a b).eval t i = a.eval t i * b.eval t i := rfl

theorem divQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (divQ a b).eval t i = a.eval t i / b.eval t i := rfl

theorem modQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (modQ a b).eval t i = a.eval t i % b.eval t i := rfl

theorem chooseLtQ_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (chooseLtQ a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have hb : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [chooseLtQ, chooseQuery_eval _ _ _ _ _ hb, lessQuery_eval]
  split <;> simp_all

theorem chooseEqQ_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (chooseEqQ a b yes no).eval t i =
      if a.eval t i = b.eval t i then yes.eval t i else no.eval t i := by
  have hb : (eqQuery a b).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
  rw [chooseEqQ, chooseQuery_eval _ _ _ _ _ hb, eqQuery_eval]
  split <;> simp_all

theorem maxQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (maxQ a b).eval t i = max (a.eval t i) (b.eval t i) := by
  rw [maxQ, chooseLtQ_eval]
  split <;> omega

theorem minQ_eval (a b : Query) (t : Input) (i : ℕ) :
    (minQ a b).eval t i = min (a.eval t i) (b.eval t i) := by
  rw [minQ, chooseLtQ_eval]
  split <;> omega

theorem powQ_eval (base : Query) (n : ℕ) (t : Input) (i : ℕ) :
    (powQ base n).eval t i = (base.eval t i) ^ n := by
  induction n with
  | zero => exact smallQuery_eval 1 t i
  | succ n ih =>
    rw [powQ, mulQ_eval, ih, pow_succ]

theorem clog2SuccQ_eval (q : Query) (t : Input) (i : ℕ) :
    (clog2SuccQ q).eval t i = Nat.clog 2 (q.eval t 0 + 1) := by
  rw [clog2SuccQ, constQ_eval]
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength (constQ q)).output t) 0 = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((constQ q).eval t 0 + 1) = _
  rw [constQ_eval]

theorem twoPowQ_eval (expQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (expQ.eval t i) ≤ t.length + 2) :
    (twoPowQ expQ).eval t i = 2 ^ (expQ.eval t i) :=
  ShorCountPrepRadix.twoPowAt_eval t (expQ.eval t i) hfit

/-- A `Query` computing `((x / 2^k) % 2)` when `2^k ≤ t.length + 2`. -/
def bitAtQ (valQ kQ : Query) : Query :=
  modQ (divQ valQ (twoPowQ kQ)) (smallQuery 2)

theorem bitAtQ_eval (valQ kQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (kQ.eval t i) ≤ t.length + 2) :
    (bitAtQ valQ kQ).eval t i = ((valQ.eval t i).testBit (kQ.eval t i)).toNat := by
  rw [bitAtQ, modQ_eval, divQ_eval, twoPowQ_eval kQ t i hfit, smallQuery_eval,
    Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (valQ.eval t i / 2 ^ kQ.eval t i) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((valQ.eval t i / 2 ^ kQ.eval t i) % 2) <;> rfl

/-- Bounded wire clamping: returns `f q` if `f q < w`, else `0`. -/
def clampWireQ (w : Query) (f : Query → Query) (q : Query) : Query :=
  chooseLtQ (f q) w (f q) (smallQuery 0)

/-! ## Section 2: `CircuitCode.bits.length` bounds and width padding -/

theorem putNat_length (n : ℕ) : (putNat n).length = n + 1 := by
  simp [putNat]

private theorem putGate_length_eq_fields (g : GateCode) :
    (putGate g).length = ((ShorCountTree.nativeGateFields g).map (fun v => v + 1)).sum := by
  rw [← ShorCountTree.nativeGateFields_bytes]
  induction ShorCountTree.nativeGateFields g with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, putNat_length, List.map_cons, List.sum_cons, ih]

private theorem map_add_one_sum_le {xs : List ℕ} {B : ℕ} (hB : ∀ v ∈ xs, v ≤ B) :
    (xs.map (fun v => v + 1)).sum ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hB x List.mem_cons_self
    have hrest := ih (fun v hv => hB v (List.mem_cons_of_mem _ hv))
    omega

theorem mapWires_fields_length (addr : ℕ → ℕ) (g : GateCode) :
    (ShorCountTree.nativeGateFields (g.mapWires addr)).length =
      (ShorCountTree.nativeGateFields g).length :=
  ShorResidueSource.nodeGateFields_length_map g addr

private theorem putGate_mapWires_length_le (addr : ℕ → ℕ) (W L : ℕ) (g : GateCode)
    (haddr : ∀ v ∈ ShorCountTree.nativeGateFields g, addr v ≤ W)
    (horig : ∀ v ∈ ShorCountTree.nativeGateFields g, v ≤ L) :
    (putGate (g.mapWires addr)).length ≤ (putGate g).length * (W + L + 1) := by
  rw [putGate_length_eq_fields]
  have hbound : ∀ u ∈ ShorCountTree.nativeGateFields (g.mapWires addr), u ≤ W + L := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < (ShorCountTree.nativeGateFields g).length := by
      rwa [mapWires_fields_length] at hk
    rw [ShorResidueSource.nodeGateFields_map g addr k hk']
    have hmem : (ShorCountTree.nativeGateFields g)[k] ∈ ShorCountTree.nativeGateFields g :=
      List.getElem_mem hk'
    split
    · exact (haddr _ hmem).trans (Nat.le_add_right W L)
    · exact (horig _ hmem).trans (Nat.le_add_left L W)
  have h1 := map_add_one_sum_le hbound
  rw [mapWires_fields_length] at h1
  have hlen_le : (ShorCountTree.nativeGateFields g).length ≤ (putGate g).length := by
    rw [putGate_length_eq_fields]
    clear hbound h1
    induction ShorCountTree.nativeGateFields g with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact h1.trans (Nat.mul_le_mul_right _ hlen_le)

private theorem putList_putGate_mapWires_length_le (addr : ℕ → ℕ) (W L : ℕ) (row : List GateCode)
    (haddr : ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, addr v ≤ W)
    (horig : ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, v ≤ L) :
    (putList putGate (row.map (GateCode.mapWires addr))).length ≤
      (putList putGate row).length * (W + L + 1) := by
  simp only [putList, List.length_append, putNat_length, List.length_map, List.flatMap_map]
  have hflat : (row.flatMap (fun g => putGate (g.mapWires addr))).length ≤
      (row.flatMap putGate).length * (W + L + 1) := by
    induction row with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, Nat.add_mul]
      have hg := putGate_mapWires_length_le addr W L g
        (haddr g List.mem_cons_self) (horig g List.mem_cons_self)
      have hgs := ih (fun g' h => haddr g' (List.mem_cons_of_mem _ h))
        (fun g' h => horig g' (List.mem_cons_of_mem _ h))
      omega
  have hhead : row.length + 1 ≤ (row.length + 1) * (W + L + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul]
  omega

/-- Explicit bit-length bound for any routed `CircuitCode` whose wire indices map to `≤ W`. -/
theorem routedCode_bits_length_le (c : CircuitCode) (W : ℕ) (addr : ℕ → ℕ)
    (hbound : ∀ j < c.bits.length, addr j ≤ W) :
    (⟨W, c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).bits.length ≤
      W + 2 + c.bits.length * (W + c.bits.length + 1) := by
  have hclocks :
      (c.clocks.flatMap (fun row => putList putGate (row.map (GateCode.mapWires addr)))).length ≤
        (c.clocks.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by
    have hrec : ∀ rows : List (List GateCode),
        (∀ row ∈ rows, ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, v < c.bits.length) →
        (rows.flatMap (fun row => putList putGate (row.map (GateCode.mapWires addr)))).length ≤
          (rows.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by
      intro rows hrows
      induction rows with
      | nil => simp
      | cons row rows ih =>
        simp only [List.flatMap_cons, List.length_append, Nat.add_mul]
        have hr := putList_putGate_mapWires_length_le addr W c.bits.length row
          (fun g hg v hv => hbound v (hrows row List.mem_cons_self g hg v hv))
          (fun g hg v hv => (hrows row List.mem_cons_self g hg v hv).le)
        have hrs := ih (fun r h => hrows r (List.mem_cons_of_mem _ h))
        omega
    apply hrec c.clocks
    intro row hrow g hg v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hv
    exact originalField_lt c ⟨j, hj⟩ ⟨u, hu⟩ ⟨f, hf⟩
  have hhead : c.clocks.length + 1 ≤ (c.clocks.length + 1) * (W + c.bits.length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hsub : (c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length ≤ c.bits.length := by
    change c.clocks.length + 1 + (c.clocks.flatMap (putList putGate)).length ≤
      (putNat c.width ++ (putNat c.clocks.length ++ c.clocks.flatMap (putList putGate))).length
    simp only [List.length_append, putNat_length]
    omega
  have hmul : ((c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length) *
      (W + c.bits.length + 1) ≤ c.bits.length * (W + c.bits.length + 1) :=
    Nat.mul_le_mul_right _ hsub
  have hdist : ((c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length) *
      (W + c.bits.length + 1) =
    (c.clocks.length + 1) * (W + c.bits.length + 1) +
      (c.clocks.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by ring
  have htarget :
      (⟨W, c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).bits.length =
        W + 1 + (c.clocks.length + 1 +
          (c.clocks.flatMap (fun row => putList putGate (row.map (GateCode.mapWires addr)))).length) := by
    simp only [CircuitCode.bits, putList, List.length_append, putNat_length, List.length_map,
      List.flatMap_map]
  rw [htarget]
  omega

/-- Explicit linear bit-length bound for `InversePaddedNative.code`. -/
theorem inverseCode_bits_length_le (c : CircuitCode) :
    (InversePaddedNative.code c).bits.length ≤ 16 * (c.bits.length + 1) := by
  have hcorr (b : Bool) (g : GateCode) :
      (putGate (InversePaddedNative.correctionCode b g)).length ≤ (putGate g).length + 5 := by
    cases g with
    | H q => cases b <;> simp [InversePaddedNative.correctionCode, putGate, putList, putNat]
    | S q => cases b <;> simp [InversePaddedNative.correctionCode, putGate, putList, putNat]
    | T q => cases b <;> simp [InversePaddedNative.correctionCode, putGate, putNat]
    | cnot c t => cases b <;> simp [InversePaddedNative.correctionCode, putGate, putList, putNat] <;> omega
    | fanout c ts => cases b <;> simp [InversePaddedNative.correctionCode, putGate, putList, putNat] <;> omega
  have hrow_map (b : Bool) (row : List GateCode) :
      (row.map (InversePaddedNative.correctionCode b) |>.flatMap putGate).length ≤
        4 * (row.flatMap putGate).length := by
    induction row with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append]
      have hg := hcorr b g
      have hpos : 2 ≤ (putGate g).length := by
        cases g <;> simp [putGate, putNat, putList]
      omega
  have hrev_flat (row : List GateCode) :
      (row.reverse.flatMap putGate).length = (row.flatMap putGate).length := by
    induction row with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ih]
      omega
  have hclock (row : List GateCode) :
      ((InversePaddedNative.clockCode row).flatMap (putList putGate)).length ≤
        16 * (putList putGate row).length := by
    simp only [InversePaddedNative.clockCode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, putList, putNat_length, List.length_map, List.length_reverse]
    have h1 := hrow_map false row.reverse
    have h2 := hrow_map true row.reverse
    rw [hrev_flat] at h1 h2 ⊢
    omega
  have hall (rows : List (List GateCode)) :
      ((rows.reverse.flatMap InversePaddedNative.clockCode).flatMap (putList putGate)).length ≤
        16 * (rows.flatMap (putList putGate)).length := by
    induction rows with
    | nil => simp
    | cons r rs ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hr := hclock r
      omega
  have hclen : (InversePaddedNative.code c).clocks.length = 4 * c.clocks.length := by
    simp [InversePaddedNative.code, InversePaddedNative.clockCode, List.length_flatMap, Nat.mul_comm]
  simp only [CircuitCode.bits, putList, List.length_append, putNat_length]
  rw [hclen]
  have hbody := hall c.clocks
  change c.width + 1 + (4 * c.clocks.length + 1 +
      ((c.clocks.reverse.flatMap InversePaddedNative.clockCode).flatMap (putList putGate)).length) ≤ _
  omega

/-- Bit-length bound for `serialGen` of two valid circuits. -/
theorem serialGen_bits_length_le (l r : Transducer) (t : Input) {w : ℕ}
    (p q : Program (Fin w))
    (hl : read (l.output t).toList = some ⟨w, p⟩)
    (hr : read (r.output t).toList = some ⟨w, q⟩) :
    ((serialGen l r).output t).length ≤ (l.output t).length + (r.output t).length := by
  obtain ⟨cp, hlp, _⟩ := decodedWidthSource l t p hl
  obtain ⟨cq, hrq, _⟩ := decodedWidthSource r t q hr
  have hout := ShorParityEmit.serialGen_output l r t ⟨w, cp⟩ ⟨w, cq⟩ rfl hlp hrq
  have hlen : ((serialGen l r).output t).length = (⟨w, cp ++ cq⟩ : CircuitCode).bits.length :=
    congrArg Input.length hout
  have hl_len : (l.output t).length = (⟨w, cp⟩ : CircuitCode).bits.length := congrArg Input.length hlp
  have hr_len : (r.output t).length = (⟨w, cq⟩ : CircuitCode).bits.length := congrArg Input.length hrq
  rw [hlen, hl_len, hr_len]
  simp only [CircuitCode.bits, putList, List.length_append, putNat_length, List.flatMap_append]
  omega

/-- Replace only the declared circuit width in a serialized circuit tape (transparent version of
`prefixCircuitEmitter` so we get both `read` and explicit bit-length bounds). -/
@[no_expose] def padCircuitWidth (m : Transducer) (w : Query) : Transducer :=
  (TerminalSerializedChain.unaryStream w).append
    ((TerminalSerializedChain.suffixSerializer (SerializedScan.unary 0 1)).comp m)

theorem padCircuitWidth_read_and_length (m : Transducer) (wQ : Query) (t : Input)
    {n N : ℕ} (p : Program (Fin n)) (fits : n ≤ N)
    (decoded : read (m.output t).toList = some ⟨n, p⟩)
    (wide : wQ.eval t 0 = N) :
    read ((padCircuitWidth m wQ).output t).toList =
      some ⟨N, p.map (Layer.rename (Fin.castLEEmb fits))⟩ ∧
    ((padCircuitWidth m wQ).output t).length ≤ (m.output t).length + N + 1 := by
  obtain ⟨clocks, bytes, code⟩ := decodedWidthSource m t p decoded
  have hout : (padCircuitWidth m wQ).output t = Input.ofList (⟨N, clocks⟩ : CircuitCode).bits := by
    rw [padCircuitWidth, Transducer.append_output, TerminalSerializedChain.unaryStream_output, wide,
      Transducer.comp_output, bytes]
    rw [show (⟨n, clocks⟩ : CircuitCode).bits = putNat n ++ putList (putList putGate) clocks from rfl,
      TerminalSerializedChain.stripUnary_output, Input.append_ofList]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hout, Input.toList_ofList, read_bits]
    have lift := ShorIntervalSource.clocks_decode_rename (Fin.castLEEmb fits) id (fun _ => rfl) clocks p code
    have preserve : GateCode.mapWires id = id := funext fun g => by cases g <;> simp [GateCode.mapWires]
    simpa only [CircuitCode.decode, preserve, List.map_id_fun, id_eq, Option.map_some] using
      congrArg (Option.map (@Sigma.mk ℕ (fun k => Program (Fin k)) N)) lift
  · have h1 : ((padCircuitWidth m wQ).output t).length = (⟨N, clocks⟩ : CircuitCode).bits.length :=
      congrArg Input.length hout
    have h2 : (m.output t).length = (⟨n, clocks⟩ : CircuitCode).bits.length := congrArg Input.length bytes
    rw [h1, h2]
    simp only [CircuitCode.bits, List.length_append, putNat_length]
    omega

/-- Bit-length bound for `InversePaddedNative.emit` of a valid circuit. -/
theorem inverseEmit_bits_length_le (m : Transducer) (t : Input) {w : ℕ} (p : Program (Fin w))
    (decoded : read (m.output t).toList = some ⟨w, p⟩) :
    ((InversePaddedNative.emit m (declaredCircuitWidth m)).output t).length ≤
      16 * ((m.output t).length + 1) := by
  obtain ⟨clocks, bytes, _⟩ := decodedWidthSource m t p decoded
  have hout := InversePaddedNative.emit_output m (declaredCircuitWidth m) t ⟨w, clocks⟩ bytes
    (declaredCircuitWidth_coded m t ⟨w, clocks⟩ bytes 0)
  have h1 : ((InversePaddedNative.emit m (declaredCircuitWidth m)).output t).length =
      (InversePaddedNative.code ⟨w, clocks⟩).bits.length := congrArg Input.length hout
  have h2 : (m.output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length := congrArg Input.length bytes
  rw [h1, h2]
  exact inverseCode_bits_length_le ⟨w, clocks⟩

/-- `routeCircuit` wrapper accepting `CircuitCode.read` directly, returning both decoded program
and explicit bit-length bound. -/
theorem routeCircuit_read_of_read (m : Transducer) (widthQ : Query) (port : Query → Query) (t : Input)
    {w W : ℕ} (addr : ℕ → ℕ) (p : Program (Fin w)) (e : Fin w ↪ Fin W)
    (decoded : read (m.output t).toList = some ⟨w, p⟩)
    (wide : ∀ i, widthQ.eval t i = W)
    (perm : ∀ (q : Query) (i : ℕ), (port q).eval t i = addr (q.eval t i))
    (agree : ∀ j : Fin w, addr j.val = (e j).val)
    (bound : ∀ j, addr j ≤ W) :
    read ((routeCircuit m widthQ port).output t).toList = some ⟨W, p.map (Layer.rename e)⟩ ∧
    ((routeCircuit m widthQ port).output t).length ≤
      W + 2 + (m.output t).length * (W + (m.output t).length + 1) := by
  obtain ⟨clocks, bytes, hdec⟩ := decodedWidthSource m t p decoded
  let c : CircuitCode := ⟨w, clocks⟩
  have hlen : (m.output t).length = c.bits.length := congrArg Input.length bytes
  have hout := routeCircuit_output m widthQ port t c W addr bytes wide perm (fun j _ => bound j)
  have hread := routeCircuit_read m widthQ port t c W addr p e bytes wide perm (fun j _ => bound j) agree hdec
  refine ⟨hread, ?_⟩
  have hlen_out : ((routeCircuit m widthQ port).output t).length =
      (⟨W, c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).bits.length :=
    congrArg Input.length hout
  rw [hlen_out, hlen]
  exact routedCode_bits_length_le c W addr (fun j _ => bound j)

/-! ## Section 3: Exact placed-circuit slicing and parallel-to-sequential equivalence -/

/-- Disjointness of all gates across two gate lists. -/
def GatesDisjoint {W : Type*} [DecidableEq W] (gs hs : List (Gate W)) : Prop :=
  ∀ g ∈ gs, ∀ h ∈ hs, Disjoint g.support h.support

private theorem pairwise_append_of_disjoint {W : Type*} [DecidableEq W] {gs hs : List (Gate W)}
    (hg : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (hh : hs.Pairwise (fun a b => Disjoint a.support b.support))
    (hd : GatesDisjoint gs hs) :
    (gs ++ hs).Pairwise (fun a b => Disjoint a.support b.support) := by
  rw [List.pairwise_append]
  exact ⟨hg, hh, hd⟩

private theorem rename_support_subset {w W : ℕ} (e : Fin w ↪ Fin W) (g : Gate (Fin w)) :
    ∀ x ∈ (g.rename e).support, x ∈ Set.range e := by
  intro x hx
  cases g with
  | H q | S q | T q =>
    simp only [Gate.rename, Gate.support, Finset.mem_singleton] at hx
    exact ⟨q, hx.symm⟩
  | cnot c t h =>
    simp only [Gate.rename, Gate.support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨c, rfl⟩
    · exact ⟨t, rfl⟩
  | fanout c ts h =>
    simp only [Gate.rename, Gate.support, Finset.mem_insert, Finset.mem_map] at hx
    rcases hx with rfl | ⟨q, _, rfl⟩
    · exact ⟨c, rfl⟩
    · exact ⟨q, rfl⟩

theorem disjoint_renamed_gates {w₁ w₂ W : ℕ} (e₁ : Fin w₁ ↪ Fin W) (e₂ : Fin w₂ ↪ Fin W)
    (hdisj : ∀ a b, e₁ a ≠ e₂ b) (g : Gate (Fin w₁)) (h : Gate (Fin w₂)) :
    Disjoint (g.rename e₁).support (h.rename e₂).support := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a, rfl⟩ := rename_support_subset e₁ g x hx₁
  obtain ⟨b, hb⟩ := rename_support_subset e₂ h (e₁ a) hx₂
  exact hdisj a b hb.symm

/-- Combine copies of a layer `l` along a nodup list `ss` of pairwise-disjoint embeddings. -/
def repLayerList {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (ss : List (Fin R)) (hnd : ss.Nodup) (l : Layer (Fin w)) : Layer (Fin W) where
  gates := ss.flatMap (fun s => (l.rename (e s)).gates)
  disjoint := by
    induction ss with
    | nil => simp
    | cons s rest ih =>
      obtain ⟨hs_not, hrest⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      refine pairwise_append_of_disjoint (l.rename (e s)).disjoint (ih hrest) ?_
      intro g hg h hh
      obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨t, ht, hh'⟩ := List.mem_flatMap.mp hh
      obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hh'
      have hne : s ≠ t := fun heq => hs_not (heq ▸ ht)
      exact disjoint_renamed_gates (e s) (e t) (hdisj s t hne) g₀ h₀

/-- Combine `R` copies of a layer `l` along pairwise-disjoint embeddings `e : Fin R → (Fin w ↪ Fin W)`. -/
def repLayer {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b) (l : Layer (Fin w)) :
    Layer (Fin W) :=
  repLayerList e hdisj (List.finRange R) (List.nodup_finRange R) l

/-- Parallel `R`-copy replication of `p` along pairwise-disjoint embeddings `e`. -/
def repProgram {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b) (p : Program (Fin w)) :
    Program (Fin W) :=
  p.map (repLayer e hdisj)

theorem repProgram_depth {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b) (p : Program (Fin w)) :
    depth (repProgram e hdisj p) = depth p :=
  List.length_map _

/-- Running `R` disjoint copies in lockstep (`repProgram`) gives the EXACT same ket as running
them sequentially one by one (`(List.finRange R).flatMap (fun s => p.map (Layer.rename (e s)))`). -/
theorem run_repProgram_eq_seq {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b) (p : Program (Fin w))
    (ψ : Ket (Fin W)) :
    run (repProgram e hdisj p) ψ =
      run ((List.finRange R).flatMap (fun s => p.map (Layer.rename (e s)))) ψ := by
  have run_comm_sweep : ∀ (q : Program (Fin W)) (gs : List (Gate (Fin W))),
      (∀ l ∈ q, GatesDisjoint l.gates gs) →
      ∀ φ, run q (sweep gs φ) = sweep gs (run q φ) := by
    intro q gs hdg
    induction q with
    | nil => intro φ; rfl
    | cons l q ih =>
      intro φ
      simp only [run_cons]
      rw [ExtractionOrdering.sweep_commute l.gates gs (hdg l List.mem_cons_self)]
      exact ih (fun l' hl' => hdg l' (List.mem_cons_of_mem _ hl')) _
  have hgen : ∀ (ss : List (Fin R)) (hnd : ss.Nodup) (q : Program (Fin w)) (φ : Ket (Fin W)),
      run (q.map (repLayerList e hdisj ss hnd)) φ =
        run (ss.flatMap (fun s => q.map (Layer.rename (e s)))) φ := by
    intro ss
    induction ss with
    | nil =>
      intro hnd q φ
      induction q generalizing φ with
      | nil => rfl
      | cons l q ih =>
        simp only [List.map_cons, run_cons, repLayerList, List.flatMap_nil, sweep_nil]
        exact ih φ
    | cons s rest ihs =>
      intro hnd q
      obtain ⟨hs_not, hrest⟩ := List.nodup_cons.mp hnd
      induction q with
      | nil =>
        intro φ
        have hnil : ((s :: rest).flatMap fun _ => ([] : Program (Fin W))) = [] := by
          simp
        simp only [List.map_nil, run_nil, hnil]
      | cons l q ihq =>
        intro φ
        simp only [List.map_cons, run_cons, repLayerList, List.flatMap_cons, sweep_append]
        rw [ihq]
        simp only [List.flatMap_cons, run_append, run_cons]
        have hdisj_q : ∀ l' ∈ q.map (Layer.rename (e s)),
            GatesDisjoint l'.gates (rest.flatMap (fun t => (l.rename (e t)).gates)) := by
          intro l' hl' g hg h hh
          obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl'
          obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
          obtain ⟨t, ht, hh'⟩ := List.mem_flatMap.mp hh
          obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hh'
          exact disjoint_renamed_gates (e s) (e t) (hdisj s t (fun heq => hs_not (heq ▸ ht))) g₀ h₀
        rw [run_comm_sweep _ _ hdisj_q]
        have hrest_step :=
          ihs hrest (l :: q) (run (q.map (Layer.rename (e s))) (sweep (l.rename (e s)).gates φ))
        rw [List.map_cons, run_cons] at hrest_step
        rw [ihs hrest q] at hrest_step
        exact hrest_step
  exact hgen (List.finRange R) (List.nodup_finRange R) p ψ

/-- Clean basis/superposition action of a placed program `p.map (Layer.rename e)` whose unplaced
version `p : Program (Fin w)` implements a logical permutation `f` on the first `k ≤ w`
wires with clean scratch on `k .. w - 1`. -/
noncomputable def placedInvolutive {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) : Fin W → Bool :=
  fun q =>
    if h : ∃ i : Fin k, e ⟨i.val, i.isLt.trans_le fits⟩ = q then
      f (fun j => x (e ⟨j.val, j.isLt.trans_le fits⟩)) h.choose
    else x q

theorem placedInvolutive_at_data {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (i : Fin k) :
    placedInvolutive fits e f x (e ⟨i.val, i.isLt.trans_le fits⟩) =
      f (fun j => x (e ⟨j.val, j.isLt.trans_le fits⟩)) i := by
  unfold placedInvolutive
  have hex : ∃ i' : Fin k, e ⟨i'.val, i'.isLt.trans_le fits⟩ = e ⟨i.val, i.isLt.trans_le fits⟩ :=
    ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hch : hex.choose = i := by
    have hinj := e.injective hex.choose_spec
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  rw [hch]

theorem placedInvolutive_at_scratch {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (j : Fin w) (hj : k ≤ j.val) :
    placedInvolutive fits e f x (e j) = x (e j) := by
  unfold placedInvolutive
  have hno : ¬ ∃ i : Fin k, e ⟨i.val, i.isLt.trans_le fits⟩ = e j := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val (e.injective hi)
    dsimp at this
    omega
  rw [dite_eq_right hno]

theorem placedInvolutive_outside {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (q : Fin W) (hq : q ∉ Set.range e) :
    placedInvolutive fits e f x q = x q := by
  unfold placedInvolutive
  have hno : ¬ ∃ i : Fin k, e ⟨i.val, i.isLt.trans_le fits⟩ = q := by
    rintro ⟨i, rfl⟩
    exact hq ⟨_, rfl⟩
  rw [dite_eq_right hno]

theorem placedInvolutive_involutive {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    {f : (Fin k → Bool) → (Fin k → Bool)} (hf : Function.Involutive f) :
    Function.Involutive (placedInvolutive fits e f) := by
  intro x
  funext q
  by_cases hex : ∃ i : Fin k, e ⟨i.val, i.isLt.trans_le fits⟩ = q
  · obtain ⟨i, rfl⟩ := hex
    rw [placedInvolutive_at_data]
    have hcomp : (fun j : Fin k => placedInvolutive fits e f x (e ⟨j.val, j.isLt.trans_le fits⟩)) =
        f (fun j => x (e ⟨j.val, j.isLt.trans_le fits⟩)) :=
      funext fun j => placedInvolutive_at_data fits e f x j
    rw [hcomp, hf]
  · unfold placedInvolutive
    rw [dite_eq_right hex, dite_eq_right hex]

/-- Arbitrary-ket action of a placed clean-prefix program `p` implementing a map `f`
on `Fin k`: works on any ket `ψ : Ket (Fin W)` whose `e`-scratch wires (`k ≤ j < w`) are zero. -/
theorem placed_cleanPrefix_perm {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (p : Program (Fin w)) (f : (Fin k → Bool) → (Fin k → Bool))
    (hp : ∀ φ : Ket (Fin k), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ f))
    (ψ : Ket (Fin W))
    (hclean : ∀ x : Fin W → Bool, (∃ j : Fin w, k ≤ j.val ∧ x (e j) = true) → ψ x = 0) :
    run (p.map (Layer.rename e)) ψ = ψ ∘ placedInvolutive fits e f := by
  classical
  let pe := Manuscript.Pair.placeEquiv e
  have hback : relabel pe (relabel pe.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  conv_lhs => rw [← hback, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg, rename_run]
  funext x
  change run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e))) (relabel pe.symm ψ) (x ∘ pe) = _
  have hsplit : Sum.elim (x ∘ pe ∘ Sum.inl) (x ∘ pe ∘ Sum.inr) = x ∘ pe := by
    funext u; cases u <;> rfl
  rw [← hsplit]
  change Spectator.slice (run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e)))
      (relabel pe.symm ψ)) (x ∘ pe ∘ Sum.inr) (x ∘ pe ∘ Sum.inl) = _
  rw [Spectator.parallel_slice p (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr)]
  let outerWord (u : Fin k → Bool) : Fin W → Bool :=
    fun q =>
      if h : ∃ i : Fin w, e i = q then
        if hi : h.choose.val < k then u ⟨h.choose.val, hi⟩ else false
      else x q
  let φ : Ket (Fin k) := fun u => ψ (outerWord u)
  have hleft : Spectator.slice (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr) = cleanPrefix fits φ := by
    funext v
    change ψ (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = cleanPrefix fits φ v
    have hev (j : Fin w) : (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) (e j) = v j := by
      have : pe (.inl j) = e j := Manuscript.Pair.placeEquiv_inl e j
      rw [← this]; simp [Function.comp_def]
    by_cases hzero : ∀ j : Fin (w - k), v (writePrefixLayout k w fits (.inr j)) = false
    · have hzero' : ∀ j : Fin w, k ≤ j.val → v j = false :=
        (writePrefixClean_iff fits v).mp hzero
      have harg : Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm =
          outerWord (fun i : Fin k => v ⟨i.val, i.isLt.trans_le fits⟩) := by
        funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hq
          rw [hev j]
          unfold outerWord
          have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = j := e.injective hex.choose_spec
          rw [hch]
          by_cases hlt : j.val < k
          · rw [dite_eq_left hlt]
          · rw [dite_eq_right hlt]
            exact hzero' j (by omega)
        · have hpe : pe (.inr ⟨q, hq⟩) = q := Manuscript.Pair.placeEquiv_inr e ⟨q, hq⟩
          have hsym : pe.symm q = .inr ⟨q, hq⟩ := (Equiv.symm_apply_eq pe).mpr hpe.symm
          simp only [Function.comp_apply, hsym, Sum.elim_inr, hpe]
          unfold outerWord
          have hno : ¬ ∃ i : Fin w, e i = q := fun ⟨i, hi⟩ => hq ⟨i, hi⟩
          rw [dite_eq_right hno]
      rw [harg]
      simp [cleanPrefix, relabel, cleanInput, hzero, φ]
      rfl
    · have hdirty : ∃ j : Fin w, k ≤ j.val ∧ v j = true := by
        by_contra hall
        push Not at hall
        apply hzero
        rw [writePrefixClean_iff]
        intro j hj
        cases hv : v j
        · rfl
        · exact (hall j hj hv).elim
      obtain ⟨j, hj, hvt⟩ := hdirty
      have hpsi0 : ψ (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = 0 :=
        hclean _ ⟨j, hj, by rw [hev j]; exact hvt⟩
      rw [hpsi0]
      simp [cleanPrefix, relabel, cleanInput, hzero]
  rw [hleft, hp φ]
  have hxe : x ∘ pe ∘ Sum.inl = x ∘ e := funext fun j => congrArg x (Manuscript.Pair.placeEquiv_inl e j)
  rw [hxe]
  by_cases hzero : ∀ j : Fin (w - k), (x ∘ e) (writePrefixLayout k w fits (.inr j)) = false
  · have hzero' : ∀ j : Fin w, k ≤ j.val → x (e j) = false :=
      (writePrefixClean_iff fits (x ∘ e)).mp hzero
    have hzero'' : ∀ j : Fin (w - k), x (e (writePrefixLayout k w fits (.inr j))) = false := hzero
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, ite_eq_left hzero'', φ]
    congr 1
    funext q
    by_cases hq : q ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hq
      unfold outerWord
      have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = j := e.injective hex.choose_spec
      rw [hch]
      by_cases hlt : j.val < k
      · rw [dite_eq_left hlt]
        have heq := placedInvolutive_at_data fits e f x ⟨j.val, hlt⟩
        have hfin : (⟨j.val, Nat.lt_of_lt_of_le hlt fits⟩ : Fin w) = j := Fin.ext rfl
        rw [hfin] at heq
        rw [heq]
        rfl
      · rw [dite_eq_right hlt, placedInvolutive_at_scratch fits e f x j (by omega)]
        exact (hzero' j (by omega)).symm
    · unfold outerWord
      have hno : ¬ ∃ i : Fin w, e i = q := fun ⟨i, hi⟩ => hq ⟨i, hi⟩
      rw [dite_eq_right hno, placedInvolutive_outside fits e f x q hq]
  · have hdirty : ∃ j : Fin w, k ≤ j.val ∧ x (e j) = true := by
      by_contra hall
      push Not at hall
      apply hzero
      rw [writePrefixClean_iff]
      intro j hj
      cases hv : x (e j)
      · exact hv
      · exact (hall j hj hv).elim
    obtain ⟨j, hj, hxt⟩ := hdirty
    have hzero'' : ¬ ∀ j : Fin (w - k), x (e (writePrefixLayout k w fits (.inr j))) = false := hzero
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, ite_eq_right hzero'']
    symm
    exact hclean (placedInvolutive fits e f x) ⟨j, hj, by rw [placedInvolutive_at_scratch fits e f x j hj]; exact hxt⟩

/-- Arbitrary-ket action of a placed clean state-preparation program `p : Program (Fin w)`. -/
theorem placed_cleanPrefix_prep {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (p : Program (Fin w)) (target : Ket (Fin k))
    (hp : run p (basis (fun _ => false)) = cleanPrefix fits target)
    (ψ : Ket (Fin W))
    (hzeroIn : ∀ x : Fin W → Bool, (∃ j : Fin w, x (e j) = true) → ψ x = 0) :
    run (p.map (Layer.rename e)) ψ = fun x =>
      cleanPrefix fits target (x ∘ e) *
        ψ (fun q => if q ∈ Set.range e then false else x q) := by
  classical
  let pe := Manuscript.Pair.placeEquiv e
  have hback : relabel pe (relabel pe.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  conv_lhs => rw [← hback, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg, rename_run]
  funext x
  change run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e))) (relabel pe.symm ψ) (x ∘ pe) = _
  have hsplit : Sum.elim (x ∘ pe ∘ Sum.inl) (x ∘ pe ∘ Sum.inr) = x ∘ pe := by
    funext u; cases u <;> rfl
  rw [← hsplit]
  change Spectator.slice (run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e)))
      (relabel pe.symm ψ)) (x ∘ pe ∘ Sum.inr) (x ∘ pe ∘ Sum.inl) = _
  rw [Spectator.parallel_slice p (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr)]
  let c0 : ℂ := ψ (fun q => if q ∈ Set.range e then false else x q)
  have hleft : Spectator.slice (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr) =
      c0 • basis (fun _ : Fin w => false) := by
    funext v
    change ψ (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = c0 * basis (fun _ => false) v
    have hev (j : Fin w) : (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) (e j) = v j := by
      have : pe (.inl j) = e j := Manuscript.Pair.placeEquiv_inl e j
      rw [← this]; simp [Function.comp_def]
    by_cases hv : v = fun _ => false
    · subst hv
      simp only [basis, ite_true, mul_one, c0]
      congr 1
      funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hq
        rw [hev j, ite_eq_left ⟨j, rfl⟩]
      · have hpe : pe (.inr ⟨q, hq⟩) = q := Manuscript.Pair.placeEquiv_inr e ⟨q, hq⟩
        have hsym : pe.symm q = .inr ⟨q, hq⟩ := (Equiv.symm_apply_eq pe).mpr hpe.symm
        simp only [Function.comp_apply, hsym, Sum.elim_inr, hpe, ite_eq_right hq]
    · have hex : ∃ j : Fin w, v j = true := by
        by_contra hall; push Not at hall; apply hv; funext j; cases hj : v j <;> simp_all
      obtain ⟨j, hjt⟩ := hex
      simp only [basis, ite_eq_right hv, mul_zero]
      exact hzeroIn _ ⟨j, by rw [hev j]; exact hjt⟩
  rw [hleft, ← linearRun_apply, map_smul, linearRun_apply, hp]
  have hxe : x ∘ pe ∘ Sum.inl = x ∘ e := funext fun j => congrArg x (Manuscript.Pair.placeEquiv_inl e j)
  rw [hxe]
  simp only [Pi.smul_apply, smul_eq_mul, c0]
  ring

/-- Inverse of `placed_cleanPrefix_prep`. -/
theorem placed_cleanPrefix_unprep {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (p : Program (Fin w)) (target : Ket (Fin k))
    (hp : run p (basis (fun _ => false)) = cleanPrefix fits target)
    (ψ : Ket (Fin W))
    (hzeroIn : ∀ x : Fin W → Bool, (∃ j : Fin w, x (e j) = true) → ψ x = 0) :
    run ((InversePaddedNative.program p).map (Layer.rename e))
      (fun x => cleanPrefix fits target (x ∘ e) *
        ψ (fun q => if q ∈ Set.range e then false else x q)) = ψ := by
  rw [← placed_cleanPrefix_prep fits e p target hp ψ hzeroIn,
    InversePaddedNative.program_rename, InversePaddedNative.program_cancel]

/-! ## Section 4: `replicateCircuit` (parallel `R`-copy uniform transducer) -/

private def repClockCountQ (m : Transducer) : Query :=
  .pullback clockCountQuery m.lengthQuery m.bitQuery

private def repLocalBytesQ (m : Transducer) : Query :=
  constQ m.lengthQuery

private def repGateAtQ (m : Transducer) (c : Query) : Query :=
  gateCount 0 m (smallQuery 0) c

private def repRowSizeQ (R : Query) (m : Transducer) : Query :=
  mulQ (constQ R) (repGateAtQ m (positionQuery (repClockCountQ m).outputDegree))

private def repSiteAtQ (m : Transducer) (c g : Query) : Query :=
  divQ g (repGateAtQ m c)

private def repLocalAtQ (m : Transducer) (c g : Query) : Query :=
  modQ g (repGateAtQ m c)

private def repFieldLenQ (m : Transducer) (c g : Query) : Query :=
  fieldCount 0 m (smallQuery 0) c (repLocalAtQ m c g)

private def repFieldValQ (m : Transducer) (W : Query) (port : Query → Query → Query)
    (c g f : Query) : Query :=
  routedField 0 m (clampWireQ (constQ W) (port (repSiteAtQ m c g))) (smallQuery 0) c
    (repLocalAtQ m c g) f

private def repStrideQ (m : Transducer) (W : Query) : Query :=
  addQ (addQ (constQ W) (repLocalBytesQ m)) (smallQuery 1)

private def repClockTransducer (R : Query) (m : Transducer) (W : Query)
    (port : Query → Query → Query) : Transducer :=
  emitIndexedGateRow (repClockCountQ m).outputDegree (repRowSizeQ R m) (repLocalBytesQ m)
    (repStrideQ m W) (repFieldLenQ m) (repFieldValQ m W port)

/-- Replicate a serialized circuit stream `m` `R` times in parallel into width `W`, mapping wire `j`
of copy `s < R` via `port s j`. Works for ALL `R : ℕ` (including `R = 0`). -/
@[no_expose] def replicateCircuit (R : Query) (m : Transducer) (W : Query)
    (port : Query → Query → Query) : Transducer :=
  (emitUnary (constQ W)).append (indexedRecordList (repClockCountQ m) (repClockTransducer R m W port))

theorem repRow_nonempty {R g i : ℕ} (h : i < R * g) : 0 < g := by
  by_contra! hg
  have : g = 0 := by omega
  simp [this] at h

/-- Gate list for one replicated clock row across `R` sites with address function `addr s j`. -/
def repRowCode (R : ℕ) (addr : ℕ → ℕ → ℕ) (gs : List GateCode) : List GateCode :=
  List.ofFn fun i : Fin (R * gs.length) =>
    (gs[i.val % gs.length]'(Nat.mod_lt _ (repRow_nonempty i.isLt))).mapWires
      (addr (i.val / gs.length))

private theorem repRowCode_flat (R : ℕ) (addr : ℕ → ℕ → ℕ) (gs : List GateCode) :
    repRowCode R addr gs =
      (List.finRange R).flatMap (fun s => gs.map (GateCode.mapWires (addr s.val))) := by
  rw [repRowCode, List.ofFn_mul, List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro s _
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  have hk : k < gs.length := by simpa using hk2
  have hpos : 0 < gs.length := by omega
  have hd : (s.val * gs.length + k) / gs.length = s.val := by
    rw [Nat.mul_comm s.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hm : (s.val * gs.length + k) % gs.length = k := by
    rw [Nat.mul_comm s.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp only [id_eq, List.getElem_ofFn, List.getElem_map, hd, hm]

private theorem map_const_sum {α : Type*} (xs : List α) (c : ℕ) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem repCode_bits_length_le (c : CircuitCode) (R W : ℕ) (addr : ℕ → ℕ → ℕ)
    (hbound : ∀ s < R, ∀ j < c.bits.length, addr s j ≤ W) :
    (⟨W, c.clocks.map (repRowCode R addr)⟩ : CircuitCode).bits.length ≤
      W + 2 + (R + 1) * (c.bits.length + 1) * (W + c.bits.length + 1) := by
  have hrow_single (s : Fin R) (row : List GateCode)
      (horig : ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, v < c.bits.length) :
      ((row.map (GateCode.mapWires (addr s.val))).flatMap putGate).length ≤
        (row.flatMap putGate).length * (W + c.bits.length + 1) := by
    induction row with
    | nil => simp
    | cons g gs ihg =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, Nat.add_mul]
      have hg := putGate_mapWires_length_le (addr s.val) W c.bits.length g
        (fun v hv => hbound s.val s.isLt v (horig g List.mem_cons_self v hv))
        (fun v hv => (horig g List.mem_cons_self v hv).le)
      have hgs := ihg (fun g' h => horig g' (List.mem_cons_of_mem _ h))
      omega
  have hrow (row : List GateCode)
      (horig : ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, v < c.bits.length) :
      (putList putGate (repRowCode R addr row)).length ≤
        (R + 1) * (putList putGate row).length * (W + c.bits.length + 1) := by
    rw [repRowCode_flat]
    have hlen_flat :
        ((List.finRange R).flatMap (fun s => row.map (GateCode.mapWires (addr s.val)))).length =
          R * row.length := by
      simp only [List.length_flatMap, List.length_map, map_const_sum, List.length_finRange]
    have hsum :
        (((List.finRange R).flatMap (fun s => row.map (GateCode.mapWires (addr s.val)))).flatMap
          putGate).length ≤
          R * ((row.flatMap putGate).length * (W + c.bits.length + 1)) := by
      rw [List.flatMap_assoc]
      have hgen : ∀ (ss : List (Fin R)),
          (ss.flatMap (fun s => (row.map (GateCode.mapWires (addr s.val))).flatMap putGate)).length ≤
            ss.length * ((row.flatMap putGate).length * (W + c.bits.length + 1)) := by
        intro ss
        induction ss with
        | nil => simp
        | cons s rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := hrow_single s row horig
          omega
      simpa using hgen (List.finRange R)
    have hhead : R * row.length + 1 ≤ (R + 1) * (row.length + 1) * (W + c.bits.length + 1) := by
      have h1 : R * row.length + 1 ≤ (R + 1) * (row.length + 1) := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hbody : R * ((row.flatMap putGate).length * (W + c.bits.length + 1)) ≤
        (R + 1) * (row.flatMap putGate).length * (W + c.bits.length + 1) := by
      have : R ≤ R + 1 := Nat.le_succ R
      nlinarith
    have hdist : (R + 1) * (row.length + 1 + (row.flatMap putGate).length) * (W + c.bits.length + 1) =
        (R + 1) * (row.length + 1) * (W + c.bits.length + 1) +
        (R + 1) * (row.flatMap putGate).length * (W + c.bits.length + 1) := by ring
    have hput_lhs : (putList putGate ((List.finRange R).flatMap
        (fun s => row.map (GateCode.mapWires (addr s.val))))).length =
        R * row.length + 1 +
          (((List.finRange R).flatMap (fun s => row.map (GateCode.mapWires (addr s.val)))).flatMap
            putGate).length := by
      simp only [putList, List.length_append, putNat_length, hlen_flat]
    have hput_rhs : (putList putGate row).length = row.length + 1 + (row.flatMap putGate).length := by
      simp only [putList, List.length_append, putNat_length]
    rw [hput_lhs, hput_rhs, hdist]
    omega
  have hall :
      (c.clocks.flatMap (fun row => putList putGate (repRowCode R addr row))).length ≤
        (R + 1) * (c.clocks.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by
    have hrec : ∀ rows : List (List GateCode),
        (∀ row ∈ rows, ∀ g ∈ row, ∀ v ∈ ShorCountTree.nativeGateFields g, v < c.bits.length) →
        (rows.flatMap (fun row => putList putGate (repRowCode R addr row))).length ≤
          (R + 1) * (rows.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by
      intro rows hrows
      induction rows with
      | nil => simp
      | cons row rows ih =>
        simp only [List.flatMap_cons, List.length_append]
        have hr := hrow row (hrows row List.mem_cons_self)
        have hrs := ih (fun r h => hrows r (List.mem_cons_of_mem _ h))
        have hdist : (R + 1) * ((putList putGate row).length + (rows.flatMap (putList putGate)).length) *
              (W + c.bits.length + 1) =
            (R + 1) * (putList putGate row).length * (W + c.bits.length + 1) +
            (R + 1) * (rows.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by ring
        omega
    apply hrec c.clocks
    intro row hrow g hg v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hv
    exact originalField_lt c ⟨j, hj⟩ ⟨u, hu⟩ ⟨f, hf⟩
  have hsub : (c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length ≤ c.bits.length := by
    change c.clocks.length + 1 + (c.clocks.flatMap (putList putGate)).length ≤
      (putNat c.width ++ (putNat c.clocks.length ++ c.clocks.flatMap (putList putGate))).length
    simp only [List.length_append, putNat_length]
    omega
  have hhead : c.clocks.length + 1 ≤ (R + 1) * (c.clocks.length + 1) * (W + c.bits.length + 1) := by
    have h1 : 1 ≤ (R + 1) * (W + c.bits.length + 1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hdist : (R + 1) * ((c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length) *
        (W + c.bits.length + 1) =
      (R + 1) * (c.clocks.length + 1) * (W + c.bits.length + 1) +
      (R + 1) * (c.clocks.flatMap (putList putGate)).length * (W + c.bits.length + 1) := by ring
  have hmul : (R + 1) * ((c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length) *
        (W + c.bits.length + 1) ≤
      (R + 1) * (c.bits.length + 1) * (W + c.bits.length + 1) := by
    have hle : (c.clocks.length + 1) + (c.clocks.flatMap (putList putGate)).length ≤ c.bits.length + 1 := by omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
  have htarget :
      (⟨W, c.clocks.map (repRowCode R addr)⟩ : CircuitCode).bits.length =
        W + 1 + (c.clocks.length + 1 +
          (c.clocks.flatMap (fun row => putList putGate (repRowCode R addr row))).length) := by
    simp only [CircuitCode.bits, putList, List.length_append, putNat_length, List.length_map,
      List.flatMap_map]
  rw [htarget]
  omega

private theorem mapM_flatMap_eq {α β γ : Type*} (f : α → List β) (g : β → Option γ)
    (xs : List α) (ys : α → List γ)
    (h : ∀ x ∈ xs, (f x).mapM g = some (ys x)) :
    (xs.flatMap f).mapM g = some (xs.flatMap ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.mapM_append, h x List.mem_cons_self,
      ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))]
    rfl

private theorem decodeGate_mapWires_of_agree {w W : ℕ} (e : Fin w ↪ Fin W) (addr : ℕ → ℕ)
    (agree : ∀ j : Fin w, addr j.val = (e j).val) (g : GateCode) (a : Gate (Fin w))
    (ok : g.decode w = some a) :
    (g.mapWires addr).decode W = some (a.rename e) := by
  have h1 := ShorIntervalSource.clocks_decode_rename e addr agree [[g]] [⟨[a], by simp⟩]
  have hdec : (⟨w, [[g]]⟩ : CircuitCode).decode = some [⟨[a], by simp⟩] := by
    simp [CircuitCode.decode, decodeClock, ok]
  have hres := h1 hdec
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    decodeClock, bind, Option.bind] at hres
  cases hd : (g.mapWires addr).decode W with
  | none => simp [hd] at hres
  | some b =>
    simp only [hd, Option.pure_def, List.pairwise_singleton, ↓reduceDIte,
      Option.some.injEq, List.cons.injEq, and_true] at hres
    have hg : [b] = (Layer.rename e ⟨[a], by simp⟩).gates := congrArg Layer.gates hres
    simp only [Layer.rename, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hg
    rw [hg]

private theorem decodeClock_repRow {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (addr : ℕ → ℕ → ℕ) (agree : ∀ (s : Fin R) (j : Fin w), addr s.val j.val = (e s j).val)
    (gs : List GateCode) (l : Layer (Fin w)) (ok : decodeClock w gs = some l) :
    decodeClock W (repRowCode R addr gs) = some (repLayer e hdisj l) := by
  have hgs : gs.mapM (GateCode.decode w) = some l.gates := by
    unfold decodeClock at ok
    cases hm : gs.mapM (GateCode.decode w) with
    | none => simp [hm] at ok
    | some as =>
      simp only [hm, bind, Option.bind] at ok
      split at ok
      · obtain rfl := Option.some.inj ok; rfl
      · simp at ok
  have hmap (s : Fin R) :
      (gs.map (GateCode.mapWires (addr s.val))).mapM (GateCode.decode W) =
        some (l.rename (e s)).gates := by
    have hrec : ∀ (cs : List GateCode) (as : List (Gate (Fin w))),
        cs.mapM (GateCode.decode w) = some as →
        (cs.map (GateCode.mapWires (addr s.val))).mapM (GateCode.decode W) =
          some (as.map (Gate.rename (e s))) := by
      intro cs
      induction cs with
      | nil => intro as h; simp at h; subst as; rfl
      | cons c cs ih =>
        intro as h
        cases hc : c.decode w with
        | none => simp [hc] at h
        | some a =>
          cases hrest : cs.mapM (GateCode.decode w) with
          | none => simp [hc, hrest] at h
          | some rest =>
            simp [hc, hrest] at h; subst as
            simp [List.map_cons, List.mapM_cons,
              decodeGate_mapWires_of_agree (e s) (addr s.val) (agree s) c a hc, ih rest hrest]
    exact hrec gs l.gates hgs
  rw [repRowCode_flat]
  unfold decodeClock
  rw [mapM_flatMap_eq _ _ _ (fun s => (l.rename (e s)).gates) (fun s _ => hmap s)]
  have hpw : ((List.finRange R).flatMap (fun s => (l.rename (e s)).gates)).Pairwise
      (fun g h => Disjoint g.support h.support) := (repLayer e hdisj l).disjoint
  change (if h : ((List.finRange R).flatMap (fun s => (l.rename (e s)).gates)).Pairwise
      (fun g h => Disjoint g.support h.support)
    then some ⟨_, h⟩ else none) = some (repLayer e hdisj l)
  rw [dite_eq_left hpw]
  rfl

/-- Master specification for `replicateCircuit`. -/
theorem replicateCircuit_read_of_read (R_Q : Query) (m : Transducer) (W_Q : Query)
    (port : Query → Query → Query) (t : Input)
    {w W R : ℕ} (addr : ℕ → ℕ → ℕ) (p : Program (Fin w))
    (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (decoded : read (m.output t).toList = some ⟨w, p⟩)
    (hR : R_Q.eval t 0 = R)
    (hW : W_Q.eval t 0 = W)
    (hport : ∀ (sQ jQ : Query) (i : ℕ), sQ.eval t i < R →
      (port sQ jQ).eval t i = addr (sQ.eval t i) (jQ.eval t i))
    (agree : ∀ (s : Fin R) (j : Fin w), addr s.val j.val = (e s j).val) :
    read ((replicateCircuit R_Q m W_Q port).output t).toList = some ⟨W, repProgram e hdisj p⟩ ∧
    ((replicateCircuit R_Q m W_Q port).output t).length ≤
      W + 2 + (R + 1) * ((m.output t).length + 1) * (W + (m.output t).length + 1) := by
  obtain ⟨clocks, bytes, hdec⟩ := decodedWidthSource m t p decoded
  let c : CircuitCode := ⟨w, clocks⟩
  have hlen : (m.output t).length = c.bits.length := congrArg Input.length bytes
  let clamped (s j : ℕ) : ℕ := if addr s j < W then addr s j else 0
  have hclamp_le (s j : ℕ) : clamped s j ≤ W := by
    unfold clamped; split <;> omega
  have hclamp_agree (s : Fin R) (j : Fin w) : clamped s.val j.val = (e s j).val := by
    unfold clamped
    rw [agree s j, ite_eq_left (e s j).isLt]
  have hcc : (repClockCountQ m).eval t 0 = c.clocks.length := by
    change clockCountQuery.eval (m.output t) 0 = _
    rw [bytes, clockCountQuery_eval]
  have hsrc : indexedOutput 0 m t 0 = Input.ofList c.bits := by simpa using bytes
  have hbytesQ (i : ℕ) : (repLocalBytesQ m).eval t i = c.bits.length := by
    change m.lengthQuery.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
    exact congrArg Input.length bytes
  have hWconst (i : ℕ) : (constQ W_Q).eval t i = W := by rw [constQ_eval, hW]
  have hRconst (i : ℕ) : (constQ R_Q).eval t i = R := by rw [constQ_eval, hR]
  have hstride (i : ℕ) : (repStrideQ m W_Q).eval t i = W + c.bits.length + 1 := by
    simp only [repStrideQ, addQ_eval, hWconst, hbytesQ, smallQuery_eval]
  have hevery (j : Fin c.clocks.length) :
      indexedOutput (repClockCountQ m).outputDegree (repClockTransducer R_Q m W_Q port) t j.val =
        Input.ofList (putList putGate (repRowCode R clamped c.clocks[j.val])) := by
    let row := c.clocks[j.val]
    let full := repRowCode R clamped row
    have hreq : j.val < (t.length + 2) ^ (repClockCountQ m).outputDegree :=
      j.isLt.trans (hcc ▸ (repClockCountQ m).eval_lt t 0)
    have hcount : (repRowSizeQ R_Q m).eval t j.val = full.length := by
      change (constQ R_Q).eval t j.val *
        (repGateAtQ m (positionQuery (repClockCountQ m).outputDegree)).eval t j.val = _
      rw [hRconst, repGateAtQ,
        gateCount_eval 0 m (smallQuery 0) (positionQuery (repClockCountQ m).outputDegree)
          t c j.val 0 j (smallQuery_eval ..) (positionQuery_eval _ _ _ hreq) (by simp) hsrc]
      simp [full, repRowCode, row]
    have hidx (g : Fin full.length) : g.val % row.length < row.length :=
      Nat.mod_lt _ (repRow_nonempty (by simpa [full, repRowCode] using g.isLt : g.val < R * row.length))
    have hsite_lt (g : Fin full.length) : g.val / row.length < R := by
      have hg : g.val < R * row.length := by simpa [full, repRowCode] using g.isLt
      have hpos : 0 < row.length := repRow_nonempty hg
      exact (Nat.div_lt_iff_lt_mul hpos).mpr hg
    have hget (k : ℕ) (hk : k < full.length) :
        full[k] = (row[k % row.length]'(Nat.mod_lt _ (repRow_nonempty
          (by simpa [full, repRowCode] using hk : k < R * row.length)))).mapWires
          (clamped (k / row.length)) := by
      simp [full, repRowCode]
    unfold repClockTransducer
    refine emitIndexedGateRow_output _ _ _ _ _ _ _ _ hreq full c.bits.length hcount
      (hbytesQ j.val) (by rw [hstride]; omega) ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
      rw [hget k hk, mapWires_fields_length]
      exact (fieldSize c j ⟨k % row.length, hidx ⟨k, hk⟩⟩).le
    · intro g hg f hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
      rw [hget k hk] at hf
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hf
      have hu' : u < (ShorCountTree.nativeGateFields (row[k % row.length]'(hidx ⟨k, hk⟩))).length := by
        rwa [mapWires_fields_length] at hu
      have hbd := originalField_lt c j ⟨k % row.length, hidx ⟨k, hk⟩⟩ ⟨u, hu'⟩
      rw [hstride, ShorResidueSource.nodeGateFields_map _ _ _ hu']
      split
      · exact (hclamp_le _ _).trans_lt (by omega)
      · exact hbd.trans (by omega)
    · intro g cQ gQ i hcQ hgQ
      have hgate : (repGateAtQ m cQ).eval t i = row.length :=
        gateCount_eval 0 m (smallQuery 0) cQ t c i 0 j (smallQuery_eval ..) hcQ (by simp) hsrc
      rw [hget g.val g.isLt, mapWires_fields_length]
      exact fieldCount_eval 0 m (smallQuery 0) cQ (repLocalAtQ m cQ gQ) t c i 0 j
        ⟨g.val % row.length, hidx g⟩ (smallQuery_eval ..) hcQ
        (by simp [repLocalAtQ, modQ_eval, hgate, hgQ]) (by simp) hsrc
    · intro g f cQ gQ fQ i _ hcQ hgQ hfQ
      have hgate : (repGateAtQ m cQ).eval t i = row.length :=
        gateCount_eval 0 m (smallQuery 0) cQ t c i 0 j (smallQuery_eval ..) hcQ (by simp) hsrc
      have hfu : f.val < (ShorCountTree.nativeGateFields (row[g.val % row.length]'(hidx g))).length := by
        simpa only [hget g.val g.isLt, mapWires_fields_length] using f.isLt
      have hsiteQ : (repSiteAtQ m cQ gQ).eval t i = g.val / row.length := by
        simp [repSiteAtQ, divQ_eval, hgate, hgQ]
      have hraw := routedField_eval 0 m (clampWireQ (constQ W_Q) (port (repSiteAtQ m cQ gQ)))
        (smallQuery 0) cQ (repLocalAtQ m cQ gQ) fQ t c i 0 j
        ⟨g.val % row.length, hidx g⟩ ⟨f.val, hfu⟩ (smallQuery_eval ..) hcQ
        (by simp [repLocalAtQ, modQ_eval, hgate, hgQ]) hfQ (by simp) hsrc
        (clamped (g.val / row.length))
        (fun q => by
          simp only [clampWireQ, chooseLtQ_eval, hport _ _ i (hsiteQ ▸ hsite_lt g),
            hsiteQ, hWconst, smallQuery_eval, clamped])
      have hfu_map : f.val < (ShorCountTree.nativeGateFields
          ((row[g.val % row.length]'(hidx g)).mapWires (clamped (g.val / row.length)))).length := by
        rw [mapWires_fields_length]; exact hfu
      have hget_f : (ShorCountTree.nativeGateFields full[g.val])[f.val] =
          (ShorCountTree.nativeGateFields
            ((row[g.val % row.length]'(hidx g)).mapWires (clamped (g.val / row.length))))[f.val]'hfu_map := by
        simp only [hget g.val g.isLt]
      rw [hget_f]
      exact hraw
  have hout : (replicateCircuit R_Q m W_Q port).output t =
      Input.ofList (⟨W, c.clocks.map (repRowCode R clamped)⟩ : CircuitCode).bits := by
    rw [replicateCircuit, Transducer.append_output, emitUnary_output, hWconst,
      indexedRecordList_output, hcc, Input.append_ofList]
    simp only [CircuitCode.bits, putList, List.length_map, List.flatMap_map]
    apply congrArg Input.ofList
    congr 2
    change (List.range c.clocks.length).flatMap _ = c.clocks.flatMap (fun gs => putList putGate (repRowCode R clamped gs))
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    conv_rhs => rw [← List.ofFn_getElem (xs := c.clocks), List.ofFn_eq_map, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    rw [hevery j, Input.toList_ofList]
  refine ⟨?_, ?_⟩
  · rw [hout, Input.toList_ofList, read_bits]
    have hmap : (c.clocks.map (repRowCode R clamped)).mapM (decodeClock W) =
        some (repProgram e hdisj p) := by
      have hrec : ∀ (rows : List (List GateCode)) (ps : Program (Fin w)),
          rows.mapM (decodeClock w) = some ps →
          (rows.map (repRowCode R clamped)).mapM (decodeClock W) =
            some (repProgram e hdisj ps) := by
        intro rows
        induction rows with
        | nil => intro ps h; simp at h; subst ps; rfl
        | cons r rs ih =>
          intro ps h
          cases hr : decodeClock w r with
          | none => simp [hr] at h
          | some l =>
            cases hrs : rs.mapM (decodeClock w) with
            | none => simp [hr, hrs] at h
            | some rest =>
              simp [hr, hrs] at h; subst ps
              simp [List.map_cons, List.mapM_cons,
                decodeClock_repRow e hdisj clamped hclamp_agree r l hr, ih rest hrs, repProgram]
      exact hrec c.clocks p hdec
    change Option.map (@Sigma.mk ℕ (fun n => Program (Fin n)) W)
      ((c.clocks.map (repRowCode R clamped)).mapM (decodeClock W)) = _
    rw [hmap]
    rfl
  · have hlen_out : ((replicateCircuit R_Q m W_Q port).output t).length =
        (⟨W, c.clocks.map (repRowCode R clamped)⟩ : CircuitCode).bits.length :=
      congrArg Input.length hout
    rw [hlen_out, hlen]
    exact repCode_bits_length_le c R W clamped (fun s _ j _ => hclamp_le s j)

/-! ## Section 5: Static sequential fold (`serialFold`) -/

/-- Sequentially compose `f 0, f 1, ..., f (k - 1)` on common width `W` via `serialGen`. -/
def serialFold (W : Query) : (k : ℕ) → (ℕ → Transducer) → Transducer
  | 0, _ => idleFrame (constQ W)
  | k + 1, f => serialGen (serialFold W k f) (f k)

theorem serialFold_read (W_Q : Query) (k : ℕ) (f : ℕ → Transducer) (t : Input) {W : ℕ}
    (hW : W_Q.eval t 0 = W)
    (ps : (j : ℕ) → j < k → Program (Fin W))
    (hf : ∀ j (hj : j < k), read ((f j).output t).toList = some ⟨W, ps j hj⟩) :
    read ((serialFold W_Q k f).output t).toList =
      some ⟨W, (List.finRange k).flatMap (fun j => ps j.val j.isLt)⟩ := by
  induction k with
  | zero =>
    simp only [serialFold, List.finRange_zero, List.flatMap_nil]
    rw [idleFrame_output, constQ_eval, hW, Input.toList_ofList, read_bits]
    rfl
  | succ k ih =>
    simp only [serialFold]
    have hprev := ih (fun j hj => ps j (Nat.lt_succ_of_lt hj))
      (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hlast := hf k (Nat.lt_succ_self k)
    have hcomb := serialGen_read _ _ t W _ _ hprev hlast
    rw [hcomb]
    congr 2
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    rfl

theorem serialFold_bits_length_le (W_Q : Query) (k : ℕ) (f : ℕ → Transducer) (t : Input) {W B : ℕ}
    (hW : W_Q.eval t 0 = W)
    (ps : (j : ℕ) → j < k → Program (Fin W))
    (hf : ∀ j (hj : j < k), read ((f j).output t).toList = some ⟨W, ps j hj⟩)
    (hB : ∀ j (_ : j < k), ((f j).output t).length ≤ B) :
    ((serialFold W_Q k f).output t).length ≤ W + 2 + k * B := by
  induction k with
  | zero =>
    have hout : (serialFold W_Q 0 f).output t = Input.ofList (⟨W, []⟩ : CircuitCode).bits := by
      rw [serialFold, idleFrame_output, constQ_eval, hW]
    have hlen : ((serialFold W_Q 0 f).output t).length = (⟨W, []⟩ : CircuitCode).bits.length :=
      congrArg Input.length hout
    rw [hlen]
    simp [CircuitCode.bits, putList, putNat]
  | succ k ih =>
    have hprev_read := serialFold_read W_Q k f t hW
      (fun j hj => ps j (Nat.lt_succ_of_lt hj))
      (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hprev_len := ih (fun j hj => ps j (Nat.lt_succ_of_lt hj))
      (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      (fun j hj => hB j (Nat.lt_succ_of_lt hj))
    have hstep := serialGen_bits_length_le (serialFold W_Q k f) (f k) t _ _ hprev_read
      (hf k (Nat.lt_succ_self k))
    have hlast := hB k (Nat.lt_succ_self k)
    change ((serialGen (serialFold W_Q k f) (f k)).output t).length ≤ W + 2 + (k + 1) * B
    rw [Nat.add_mul, Nat.one_mul]
    omega

end DepthReduction.Uniform.ArithmeticUniform
