module

public import DepthReduction.Uniform.ShorResidueGateRow
public import DepthReduction.Uniform.ShorIntervalFrameDecode
public import DepthReduction.Uniform.ShorResidueNodeRelocate
public import DepthReduction.Uniform.TerminalSeedSerializeChain

/-! # Route fields of a source-emitted circuit without retaining its bytes -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedCircuitRoute

open Circuit CircuitCode TerminalSeedSerialize TerminalOrigins SerializedScan
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorCountTree ShorResidueSource NativeTransferScan
open ShorProductCoefficientStream ShorProductExtensionPacking

set_option backward.isDefEq.respectTransparency false

private def k := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private def byteLength : Query := .counter ⟨0,0,.set 0 .length⟩
private theorem byteLength_eval (t : Input) (i : ℕ) : byteLength.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def radix := add byteLength (k 1)
private def position := positionQuery 4
private def field := mod position radix
private def gate := mod (div position radix) radix
private def clock := div (div position radix) radix

private def recordBase (m : Transducer) (site : Query) :=
  add (.reindex m.lengthQuery site) (k 1)

private def recordAddress (m : Transducer) (site c g f : Query) :=
  let b := recordBase m site
  add (mul (add (mul c b) g) b) f

private def packetDegree (m : Transducer) := 3*(m.lengthQuery.outputDegree+1)

private def atRecord (degree : ℕ) (m : Transducer) (q site c g f : Query) : Query :=
  .reindex (.pullbackIndexed degree (packetDegree m) q m.lengthQuery m.bitQuery)
    (packAddress (packetDegree m) site (recordAddress m site c g f))

/-- Gate count of a source-emitted clock selected by a request. -/
@[no_expose] def gateCount (degree : ℕ) (m : Transducer) (site c : Query) : Query :=
  atRecord degree m (gateCountAt clock) site c (k 0) (k 0)

/-- Number of unary fields in one gate record. -/
@[no_expose] def fieldCount (degree : ℕ) (m : Transducer) (site c g : Query) : Query :=
  atRecord degree m (nativeGateLengthAt clock gate) site c g (k 0)

/-- Numeric value of a field in one gate record. -/
@[no_expose] def fieldValue (degree : ℕ) (m : Transducer) (site c g f : Query) : Query :=
  atRecord degree m (nativeGateFieldAt clock gate field) site c g f

/-- Only physical wire fields are mapped. Opcode and fanout length are preserved. -/
@[no_expose] def routedField (degree : ℕ) (m : Transducer) (port : Query → Query)
    (site c g f : Query) : Query :=
  let tag := fieldValue degree m site c g (k 0)
  let value := fieldValue degree m site c g f
  placedField tag f value (port value)

private theorem localPacket (t : Input) (c g f : ℕ) (hc : c < t.length+1)
    (hg : g < t.length+1) (hf : f < t.length+1) :
    let b := t.length+1
    let a := (c*b+g)*b+f
    a < b^3 ∧ clock.eval t a = c ∧ gate.eval t a = g ∧ field.eval t a = f := by
  let b := t.length+1
  let a := (c*b+g)*b+f
  have pos : 0 < b := by omega
  have twice : c*b+g < b^2 := by
    rw [pow_two]
    have h : c*b+g < (c+1)*b := by rw [Nat.succ_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ hc)
  have size : a < b^3 := by
    rw [pow_succ]
    have h : a < (c*b+g+1)*b := by dsimp [a]; rw [Nat.succ_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ twice)
  have fit : a < (t.length+2)^4 := size.trans_le
    ((Nat.pow_le_pow_left (by omega : b ≤ t.length+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have readRadix (i : ℕ) : radix.eval t i = b := by
    simp [radix,add,k,Query.eval,Arith.eval,byteLength_eval,smallQuery_eval,b]
  refine ⟨size,?_⟩
  simp only [clock,gate,field,div,mod,Query.eval,Arith.eval,readRadix]
  rw [show position.eval t a = a from positionQuery_eval 4 t a fit]
  have divA : a/b = c*b+g := by
    dsimp [a]
    rw [Nat.mul_comm (c*b+g),Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hf,Nat.zero_add]
  have divB : (c*b+g)/b = c := by
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hg,Nat.zero_add]
  have modA : a%b = f := by
    dsimp [a]
    rw [Nat.mul_comm (c*b+g),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]
  have modB : (c*b+g)%b = g := by
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]
  rw [divA,divB,modA,modB]
  exact ⟨rfl,rfl,rfl⟩

private theorem pullbackRecord (k d : ℕ) (outer : Query) (m : Transducer)
    (t : Input) (r a : ℕ) (h : a < (t.length+2)^d) :
    (Query.pullbackIndexed k d outer m.lengthQuery m.bitQuery).eval t
      (Query.requestAddress k d t.length r a) = outer.eval (indexedOutput k m t r) a := by
  let addr := Query.requestAddress k d t.length r a
  obtain ⟨req,off⟩ := Query.requestAddress_decode (degree := k) (request := r) h
  have fit : addr < (t.length+2)^(k+d) :=
    Query.requestAddress_lt (degree := k) (request := r) h
  change (Query.pullbackIndexed k d outer m.lengthQuery m.bitQuery).eval t addr = _
  rw [Query.eval,Nat.mod_eq_of_lt fit]
  change outer.eval _ (addr%(t.length+2)^d) = _
  rw [show addr/(t.length+2)^d = r%(t.length+2)^k from req,
    show addr%(t.length+2)^d = a from off]
  unfold indexedOutput
  simp only [Query.requestAddress,Nat.mod_mod]

private theorem atRecord_eval (degree : ℕ) (m : Transducer) (q site c g f : Query)
    (t : Input) (code : CircuitCode) (i r j u v : ℕ)
    (rs : site.eval t i = r) (jc : c.eval t i = j) (ug : g.eval t i = u) (vf : f.eval t i = v)
    (request : r < (t.length+2)^degree) (output : indexedOutput degree m t r = Input.ofList code.bits)
    (jFit : j < code.bits.length+1) (uFit : u < code.bits.length+1) (vFit : v < code.bits.length+1) :
    let raw := Input.ofList code.bits
    let b := code.bits.length+1
    let a := (j*b+u)*b+v
    (atRecord degree m q site c g f).eval t i = q.eval raw a ∧
      clock.eval raw a = j ∧ gate.eval raw a = u ∧ field.eval raw a = v := by
  let raw := Input.ofList code.bits
  let b := code.bits.length+1
  let a := (j*b+u)*b+v
  have hlen : m.lengthQuery.eval t r = code.bits.length := by
    have e := congrArg Input.length output
    change m.lengthQuery.eval t (r%(t.length+2)^degree) = code.bits.length at e
    simpa only [Nat.mod_eq_of_lt request] using e
  have rd : (recordBase m site).eval t i = b := by
    simp only [recordBase,add,Query.eval,Arith.eval,rs,hlen,k,smallQuery_eval,b]
  have addr : (recordAddress m site c g f).eval t i = a := by
    change ((c.eval t i*(recordBase m site).eval t i+g.eval t i)*(recordBase m site).eval t i+f.eval t i) = _
    rw [jc,ug,vf,rd]
  obtain ⟨size,logs⟩ := localPacket raw j u v jFit uFit vFit
  have bound : b ≤ (t.length+2)^(m.lengthQuery.outputDegree+1) := by
    have h := m.lengthQuery.eval_lt t r
    rw [hlen] at h
    exact h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have small : a < (t.length+2)^packetDegree m := by
    unfold packetDegree
    rw [Nat.mul_comm 3,pow_mul]
    exact size.trans_le (Nat.pow_le_pow_left bound 3)
  have packed : (packAddress (packetDegree m) site (recordAddress m site c g f)).eval t i =
      Query.requestAddress degree (packetDegree m) t.length r a := by
    rw [packAddress_eval,rs,addr,Query.requestAddress,Nat.mod_eq_of_lt request]
    rfl
  change (Query.pullbackIndexed degree (packetDegree m) q m.lengthQuery m.bitQuery).eval t
    ((packAddress (packetDegree m) site (recordAddress m site c g f)).eval t i) = _ ∧ _
  rw [packed,pullbackRecord _ _ _ _ _ _ _ small,output]
  exact ⟨rfl,logs⟩

private theorem clockSize (c : CircuitCode) : c.clocks.length < c.bits.length := by
  simp [bits,putList,putNat]
  omega

private theorem itemLength {A B : Type} (f : A → List B) {x : A} {xs : List A}
    (mem : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    simp only [List.mem_cons,List.flatMap_cons,List.length_append] at *
    rcases mem with rfl|mem
    · omega
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem flatMapUnarySize (xs : List ℕ) : xs.length ≤ (xs.flatMap putNat).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,putNat,List.length_cons,List.length_replicate]
    omega

theorem gateSize (c : CircuitCode) (j : Fin c.clocks.length) :
    c.clocks[j.val].length < c.bits.length := by
  let l := c.clocks[j.val]
  change l.length < _
  have one := itemLength (putList putGate) (List.getElem_mem (l := c.clocks) j.isLt)
  change (putList putGate l).length ≤ _ at one
  change _ < (putNat c.width ++ putList (putList putGate) c.clocks).length
  simp only [putNat,putList,List.length_append,List.length_cons,List.length_replicate] at one ⊢
  omega

theorem fieldSize (c : CircuitCode) (j : Fin c.clocks.length)
    (g : Fin c.clocks[j.val].length) :
    (nativeGateFields c.clocks[j.val][g.val]).length < c.bits.length := by
  let l := c.clocks[j.val]
  let q := l[g.val]
  change (nativeGateFields q).length < _
  have one : (putGate q).length ≤ (l.flatMap putGate).length :=
    itemLength putGate (List.getElem_mem g.isLt)
  have row : (putList putGate l).length ≤ (c.clocks.flatMap (putList putGate)).length :=
    itemLength (putList putGate) (List.getElem_mem j.isLt)
  rw [← nativeGateFields_bytes] at one
  have h := (flatMapUnarySize (nativeGateFields q)).trans one
  change _ < (putNat c.width ++ putList (putList putGate) c.clocks).length
  simp only [putNat,putList,List.length_append,List.length_cons,List.length_replicate] at row ⊢
  omega

theorem gateCount_eval (degree : ℕ) (m : Transducer) (site c : Query)
    (t : Input) (code : CircuitCode) (i r : ℕ) (j : Fin code.clocks.length)
    (rs : site.eval t i = r) (jc : c.eval t i = j.val)
    (request : r < (t.length+2)^degree) (output : indexedOutput degree m t r = Input.ofList code.bits) :
    (gateCount degree m site c).eval t i = code.clocks[j.val].length := by
  obtain ⟨at_,hc,_,_⟩ := atRecord_eval degree m (gateCountAt clock) site c (k 0) (k 0)
    t code i r j.val 0 0 rs jc (smallQuery_eval ..) (smallQuery_eval ..) request output
    (j.isLt.trans (clockSize code) |>.trans_le (Nat.le_succ _)) (by omega) (by omega)
  rw [gateCount,at_]
  exact gateCountAt_eval _ _ _ _ hc

theorem fieldCount_eval (degree : ℕ) (m : Transducer) (site c g : Query)
    (t : Input) (code : CircuitCode) (i r : ℕ) (j : Fin code.clocks.length)
    (u : Fin code.clocks[j.val].length)
    (rs : site.eval t i = r) (jc : c.eval t i = j.val) (ug : g.eval t i = u.val)
    (request : r < (t.length+2)^degree) (output : indexedOutput degree m t r = Input.ofList code.bits) :
    (fieldCount degree m site c g).eval t i = (nativeGateFields code.clocks[j.val][u.val]).length := by
  obtain ⟨at_,hc,hg,_⟩ := atRecord_eval degree m (nativeGateLengthAt clock gate) site c g (k 0)
    t code i r j.val u.val 0 rs jc ug (smallQuery_eval ..) request output
    (j.isLt.trans (clockSize code) |>.trans_le (Nat.le_succ _))
    (u.isLt.trans (gateSize code j) |>.trans_le (Nat.le_succ _)) (by omega)
  rw [fieldCount,at_]
  exact nativeGateLengthAt_eval _ _ _ _ _ _ hc hg

theorem fieldValue_eval (degree : ℕ) (m : Transducer) (site c g f : Query)
    (t : Input) (code : CircuitCode) (i r : ℕ) (j : Fin code.clocks.length)
    (u : Fin code.clocks[j.val].length) (v : Fin (nativeGateFields code.clocks[j.val][u.val]).length)
    (rs : site.eval t i = r) (jc : c.eval t i = j.val) (ug : g.eval t i = u.val) (vf : f.eval t i = v.val)
    (request : r < (t.length+2)^degree) (output : indexedOutput degree m t r = Input.ofList code.bits) :
    (fieldValue degree m site c g f).eval t i = (nativeGateFields code.clocks[j.val][u.val])[v.val] := by
  obtain ⟨at_,hc,hg,hf⟩ := atRecord_eval degree m (nativeGateFieldAt clock gate field) site c g f
    t code i r j.val u.val v.val rs jc ug vf request output
    (j.isLt.trans (clockSize code) |>.trans_le (Nat.le_succ _))
    (u.isLt.trans (gateSize code j) |>.trans_le (Nat.le_succ _))
    (v.isLt.trans (fieldSize code j u) |>.trans_le (Nat.le_succ _))
  rw [fieldValue,at_]
  exact nativeGateFieldAt_eval _ _ _ _ _ _ _ hc hg v hf

theorem routedField_eval (degree : ℕ) (m : Transducer) (port : Query → Query) (site c g f : Query)
    (t : Input) (code : CircuitCode) (i r : ℕ) (j : Fin code.clocks.length)
    (u : Fin code.clocks[j.val].length) (v : Fin (nativeGateFields code.clocks[j.val][u.val]).length)
    (rs : site.eval t i = r) (jc : c.eval t i = j.val) (ug : g.eval t i = u.val) (vf : f.eval t i = v.val)
    (request : r < (t.length+2)^degree) (output : indexedOutput degree m t r = Input.ofList code.bits)
    (addr : ℕ → ℕ)
    (perm : ∀ (q : Query), (port q).eval t i = addr (q.eval t i)) :
    (routedField degree m port site c g f).eval t i =
      (nativeGateFields (code.clocks[j.val][u.val].mapWires addr))[v.val]'(by
        rw [nodeGateFields_length_map]; exact v.isLt) := by
  have len : 0 < (nativeGateFields code.clocks[j.val][u.val]).length := by simp [nativeGateFields]
  have tag := fieldValue_eval degree m site c g (k 0) t code i r j u ⟨0,len⟩
    rs jc ug (smallQuery_eval ..) request output
  have value := fieldValue_eval degree m site c g f t code i r j u v rs jc ug vf request output
  change _ = opcode code.clocks[j.val][u.val] at tag
  rw [routedField,placedField_eval,perm,tag,value,vf]
  exact (nodeGateFields_map _ _ _ v.isLt).symm

/-- All clock headers are parsed directly from the source-emitted bytes. -/
@[no_expose] def clockCountQuery : Query :=
  .counter ⟨7,2,.seq circuit (.set 0 (.reg 5))⟩

theorem clockCountQuery_eval (c : CircuitCode) (i : ℕ) :
    clockCountQuery.eval (Input.ofList c.bits) i = c.clocks.length := by
  let t := Input.ofList c.bits
  have cap : 4 < (t.length+2)^3 := by
    have := Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) 3
    omega
  have fit : t.length < (t.length+2)^3 := by
    have := Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at this
    omega
  have e := (circuit_correct t i cap (fun _ => ⟨0, by omega⟩) c [] []
    (by simp [t]) fit rfl).2.1
  simpa only [clockCountQuery,Query.eval,CounterMachine.eval,CounterMachine.capacity,
    Code.run,Expr.eval,Function.update_self,Nat.mod_eq_of_lt (by omega : 0 < (t.length+2)^3)] using e

@[simp] theorem indexedOutput_zero (m : Transducer) (t : Input) :
    indexedOutput 0 m t 0 = m.output t := by
  simp only [indexedOutput, Transducer.output, Query.requestAddress, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add]

private def tapeLength (m : Transducer) : Query := .reindex m.lengthQuery (k 0)

private def sizeQuery (m : Transducer) : Query := .pullback clockCountQuery m.lengthQuery m.bitQuery

private def routedRow (m : Transducer) (width : Query) (port : Query → Query) : Transducer :=
  let size := sizeQuery m
  let index := gateCount 0 m (k 0)
  emitIndexedGateRow size.outputDegree (index (positionQuery size.outputDegree)) (tapeLength m)
    (add (add width (tapeLength m)) (k 1))
    (fieldCount 0 m (k 0))
    (routedField 0 m port (k 0))

/-- Read the emitted source circuit, rewrite each physical wire ordinal and
serialize the routed clocks on the prescribed wider register. -/
@[no_expose] def routeCircuit (m : Transducer) (width : Query) (port : Query → Query) : Transducer :=
  (emitUnary width).append (indexedRecordList (sizeQuery m) (routedRow m width port))

theorem originalField_lt (c : CircuitCode) (j : Fin c.clocks.length)
    (g : Fin c.clocks[j.val].length) (f : Fin (nativeGateFields c.clocks[j.val][g.val]).length) :
    (nativeGateFields c.clocks[j.val][g.val])[f.val] < c.bits.length := by
  let row := c.clocks[j.val]
  let q := row[g.val]
  let fields := nativeGateFields q
  have fmem : fields[f.val] ∈ fields := List.getElem_mem f.isLt
  have one := itemLength putNat fmem
  change (putNat fields[f.val]).length ≤ (fields.flatMap putNat).length at one
  rw [show fields.flatMap putNat = putGate q from nativeGateFields_bytes _] at one
  have gate := itemLength putGate (List.getElem_mem (l := row) g.isLt)
  change (putGate q).length ≤ (row.flatMap putGate).length at gate
  have rowBound := itemLength (putList putGate) (List.getElem_mem (l := c.clocks) j.isLt)
  change (putList putGate row).length ≤ _ at rowBound
  change fields[f.val] < (putNat c.width ++ putList (putList putGate) c.clocks).length
  simp only [putNat,putList,List.length_append,List.length_cons,List.length_replicate] at one rowBound ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem routeCircuit_output (m : Transducer) (width : Query) (port : Query → Query) (t : Input)
    (c : CircuitCode) (w : ℕ) (addr : ℕ → ℕ)
    (output : m.output t = Input.ofList c.bits) (wide : ∀ i, width.eval t i = w)
    (perm : ∀ (q : Query) (i : ℕ), (port q).eval t i = addr (q.eval t i))
    (bound : ∀ j < c.bits.length, addr j ≤ w) :
    (routeCircuit m width port).output t =
      Input.ofList (⟨w,c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).bits := by
  have hsize : (sizeQuery m).eval t 0 = c.clocks.length := by
    change clockCountQuery.eval (m.output t) 0 = _
    rw [output,clockCountQuery_eval]
  have len : ∀ i, (tapeLength m).eval t i = c.bits.length := by
    intro i
    change m.lengthQuery.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
    exact congrArg Input.length output
  have source : indexedOutput 0 m t 0 = Input.ofList c.bits := by simpa using output
  have every (j : Fin c.clocks.length) :
      indexedOutput (sizeQuery m).outputDegree (routedRow m width port) t j.val =
        Input.ofList (putList putGate (c.clocks[j.val].map (GateCode.mapWires addr))) := by
    have small : j.val < (t.length+2)^(sizeQuery m).outputDegree := by
      exact j.isLt.trans (hsize ▸ (sizeQuery m).eval_lt t 0)
    have hc := gateCount_eval 0 m (k 0) (positionQuery (sizeQuery m).outputDegree)
      t c j.val 0 j (smallQuery_eval ..) (positionQuery_eval _ _ _ small) (by simp) source
    unfold routedRow
    apply emitIndexedGateRow_output _ _ _ _ _ _ _ _ small _ c.bits.length
    · simpa only [List.length_map] using hc
    · exact len _
    · change 0 < width.eval t j.val + (tapeLength m).eval t j.val + (k 1).eval t j.val
      rw [show (k 1).eval t j.val = 1 from smallQuery_eval ..]
      omega
    · intro g mem
      obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp mem
      obtain ⟨u,hu,eq⟩ := List.getElem_of_mem mem
      have hu' : u < c.clocks[j.val].length := by simpa using hu
      rw [← eq,List.getElem_map,nodeGateFields_length_map]
      exact (fieldSize c j ⟨u,hu'⟩).le
    · intro g mem f hf
      obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp mem
      obtain ⟨u,hu,eq⟩ := List.getElem_of_mem mem
      have hu' : u < c.clocks[j.val].length := by simpa using hu
      rw [← eq,List.getElem_map] at hf
      obtain ⟨v,hv,ef⟩ := List.getElem_of_mem hf
      rw [← ef]
      have hv' : v < (nativeGateFields c.clocks[j.val][u]).length := by
        rwa [nodeGateFields_length_map] at hv
      have small : (nativeGateFields c.clocks[j.val][u])[v] < c.bits.length :=
        originalField_lt c j ⟨u,hu'⟩ ⟨v,hv'⟩
      change _ < width.eval t j.val + (tapeLength m).eval t j.val + (k 1).eval t j.val
      rw [wide,len,show (k 1).eval t j.val = 1 from smallQuery_eval ..,nodeGateFields_map _ _ _ hv']
      split
      · have := bound _ small
        omega
      · omega
    · intro g rowQ gQ i jEq gEq
      rw [List.getElem_map,nodeGateFields_length_map]
      exact fieldCount_eval 0 m (k 0) rowQ gQ t c i 0 j ⟨g.val,by simpa using g.isLt⟩
        (smallQuery_eval ..) jEq gEq (by simp) source
    · intro g f rowQ gQ fQ i _ jEq gEq fEq
      simp only [List.getElem_map]
      have gf : g.val < c.clocks[j.val].length := by simpa using g.isLt
      have ff : f.val < (nativeGateFields c.clocks[j.val][g.val]).length := by
        simpa only [List.getElem_map,nodeGateFields_length_map] using f.isLt
      exact routedField_eval 0 m port (k 0) rowQ gQ fQ t c i 0 j ⟨g.val,gf⟩ ⟨f.val,ff⟩
        (smallQuery_eval ..) jEq gEq fEq (by simp) source addr (fun q => perm q i)
  rw [routeCircuit,Transducer.append_output,emitUnary_output,wide,indexedRecordList_output,hsize,
    Input.append_ofList]
  simp only [bits,putList,List.length_map,List.flatMap_map]
  apply congrArg Input.ofList
  congr 2
  have unfoldMap {A B : Type} (f : A → List B) (xs : List A) :
      xs.flatMap f = (xs.map f).flatten := by
    induction xs <;> simp_all
  rw [unfoldMap,unfoldMap]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < c.clocks.length := by simpa using h1
    have h := congrArg Input.toList (every ⟨j,hj⟩)
    simpa only [List.getElem_map,List.getElem_range,Input.toList_ofList,
      putList,List.length_map,List.flatMap_map] using h

theorem routeCircuit_read (m : Transducer) (width : Query) (port : Query → Query) (t : Input)
    (c : CircuitCode) (w : ℕ) (addr : ℕ → ℕ) (p : Program (Fin c.width))
    (e : Fin c.width ↪ Fin w) (output : m.output t = Input.ofList c.bits)
    (wide : ∀ i, width.eval t i = w)
    (perm : ∀ (q : Query) (i : ℕ), (port q).eval t i = addr (q.eval t i))
    (bound : ∀ j < c.bits.length, addr j ≤ w) (agree : ∀ j, addr j.val = (e j).val)
    (decoded : c.decode = some p) :
    read ((routeCircuit m width port).output t).toList = some ⟨w,p.map (Layer.rename e)⟩ := by
  have d := ShorIntervalSource.clocks_decode_rename e addr agree c.clocks p decoded
  rw [routeCircuit_output m width port t c w addr output wide perm bound,Input.toList_ofList,read_bits]
  change Option.map (@Sigma.mk ℕ (fun w => Program (Fin w)) w) _ = _
  rw [show (⟨w,c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).decode =
    some (p.map (Layer.rename e)) from d]
  rfl

end DepthReduction.Uniform.SerializedCircuitRoute
