module

public import DepthReduction.Uniform.GraphPhaseEmit
public import DepthReduction.Uniform.TerminalMergeTransferExecutor

/-! # Write-only output of a graph phase from scalar endpoint handlers

A fanout first counts its matching edge ports, then scans those same
ports in order to emit them. The controller retains the two widths,
the current clock, control, edge and tally, and one pending reply.
-/

@[expose] public section

namespace DepthReduction.Uniform.RuntimeGraphPhase

open Circuit CircuitCode TransferExecutor TerminalSource

inductive Request where
  | width
  | edgeCount
  | endpoint (left : Bool) (edge : ℕ)

/-- `true` selects the left endpoint and `false` the right endpoint. -/
def endpointSide {n m : ℕ} (u v : Fin m → Fin n) (left : Bool) : Fin m → Fin n :=
  if left then u else v

def answer {n m : ℕ} (u v : Fin m → Fin n) : Request → Option ℕ
  | .width => some n
  | .edgeCount => some m
  | .endpoint left j =>
    if f : j < m then some (endpointSide u v left ⟨j,f⟩).val else none

@[simp] theorem answer_endpoint {n m : ℕ} (u v : Fin m → Fin n) (left : Bool) (i : Fin m) :
    answer u v (.endpoint left i.val) = some (endpointSide u v left i).val :=
  dite_eq_left i.isLt

def isHad (clock : ℕ) : Bool := clock % 2 == 1

def isLeft (clock : ℕ) : Bool := clock == 2

structure Dimensions where
  width : ℕ
  edgeCount : ℕ

inductive Control where
  | start
  | countQuery (n : ℕ)
  | header (d : Dimensions)
  | clocks (d : Dimensions)
  | row (d : Dimensions) (clock : ℕ)
  | had (d : Dimensions) (clock edge : ℕ)
  | hadPort (d : Dimensions) (clock edge : ℕ)
  | fan (d : Dimensions) (clock control : ℕ)
  | fanWire (d : Dimensions) (clock control : ℕ)
  | countTargets (d : Dimensions) (clock control edge tally : ℕ)
  | countReply (d : Dimensions) (clock control edge tally : ℕ)
  | targets (d : Dimensions) (clock control edge : ℕ)
  | targetReply (d : Dimensions) (clock control edge : ℕ)
  | targetField (d : Dimensions) (clock control edge : ℕ)

def resume : Control → ℕ → Control
  | .start, n => .countQuery n
  | .countQuery n, m => .header ⟨n,m⟩
  | .countReply d clock a i tally, v => .countTargets d clock a (i+1) (if v = a then tally+1 else tally)
  | .targetReply d clock a i, v => if v = a then .targetField d clock a i else .targets d clock a (i+1)
  | state, _ => state

/-- A supplied offset selects the first scratch wire. The default puts
scratch immediately after the data width returned by the handler. -/
def stepWithBase (layout : Option ℕ) : Control → Instruction Control Request
  | .start => .ask .width .start
  | .countQuery n => .ask .edgeCount (.countQuery n)
  | .header d => .writeNat (layout.getD d.width+d.edgeCount) (.clocks d)
  | .clocks d => .writeNat 5 (.row d 0)
  | .row d clock =>
    if clock < 5 then
      if isHad clock then .writeNat d.edgeCount (.had d clock 0) else .writeNat d.width (.fan d clock 0)
    else .done
  | .had d clock i =>
    if i < d.edgeCount then .writeNat 0 (.hadPort d clock i) else .continue (.row d (clock+1))
  | .hadPort d clock i => .writeNat (layout.getD d.width+i) (.had d clock (i+1))
  | .fan d clock a =>
    if a < d.width then .writeNat 4 (.fanWire d clock a) else .continue (.row d (clock+1))
  | .fanWire d clock a => .writeNat a (.countTargets d clock a 0 0)
  | .countTargets d clock a i tally =>
    if i < d.edgeCount then .ask (.endpoint (isLeft clock) i) (.countReply d clock a i tally)
    else .writeNat tally (.targets d clock a 0)
  | .targets d clock a i =>
    if i < d.edgeCount then .ask (.endpoint (isLeft clock) i) (.targetReply d clock a i)
    else .continue (.fan d clock (a+1))
  | .targetField d clock a i => .writeNat (layout.getD d.width+i) (.targets d clock a (i+1))
  | _ => .done

def step := stepWithBase none

def stepAt (base : ℕ) := stepWithBase (some base)

section Serialization

variable {n m : ℕ} (u v : Fin m → Fin n)

variable (layout : Option ℕ)

local notation "Trace" => SourceRuns (stepWithBase layout) resume (answer u v)

private def records (clock : ℕ) : List ℕ := originRecords (some ∘ endpointSide u v (isLeft clock))

private theorem records_length (clock : ℕ) : (records u v clock).length = m := by
  simp [records,originRecords]

private theorem records_get (clock i : ℕ) (valid : i < m) :
    (records u v clock)[i]'(by rwa [records_length]) = (endpointSide u v (isLeft clock) ⟨i,valid⟩).val+1 := by
  simp [records,originRecords]

private def targetRemainder (base clock a i : ℕ) : List ℕ :=
  targetsFrom a (base+i) ((records u v clock).drop i)

private theorem targetRemainder_nil (base clock a i : ℕ) (late : m ≤ i) :
    targetRemainder u v base clock a i = [] := by
  unfold targetRemainder
  rw [List.drop_eq_nil_of_le (by simpa only [records_length] using late)]
  rfl

private theorem targetRemainder_cons (base clock a i : ℕ) (valid : i < m) :
    targetRemainder u v base clock a i =
      if (endpointSide u v (isLeft clock) ⟨i,valid⟩).val = a then
        (base+i) :: targetRemainder u v base clock a (i+1) else targetRemainder u v base clock a (i+1) := by
  have fit : i < (records u v clock).length := by rwa [records_length]
  unfold targetRemainder
  rw [show (records u v clock).drop i = (records u v clock)[i] :: (records u v clock).drop (i+1)
    from List.cons_getElem_drop_succ.symm,targetsFrom,records_get u v clock i valid]
  simp only [Nat.add_left_inj,Nat.add_assoc]

private theorem endpoint_read (clock i : ℕ) (valid : i < m) :
    answer u v (.endpoint (isLeft clock) i) = some (endpointSide u v (isLeft clock) ⟨i,valid⟩).val :=
  answer_endpoint u v (isLeft clock) ⟨i,valid⟩

private theorem write_targets (clock a i : ℕ) {tail : List Bool}
    (next : Trace (.fan ⟨n,m⟩ clock (a+1)) tail) :
    Trace (.targets ⟨n,m⟩ clock a i) ((targetRemainder u v (layout.getD n) clock a i).flatMap putNat ++ tail) := by
  generalize eq : m-i = left
  induction left generalizing i with
  | zero =>
    rw [targetRemainder_nil u v (layout.getD n) clock a i (by omega),List.flatMap_nil,List.nil_append]
    exact .continue (by simp [stepWithBase,show ¬i < m by omega]) next
  | succ left ih =>
    have valid : i < m := by omega
    rw [targetRemainder_cons u v (layout.getD n) clock a i valid]
    apply SourceRuns.ask (step := stepWithBase layout) (resume := resume) (next := .targetReply ⟨n,m⟩ clock a i)
      (by simp [stepWithBase,valid]) (endpoint_read u v clock i valid)
    by_cases same : (endpointSide u v (isLeft clock) ⟨i,valid⟩).val = a
    · simp only [resume,same,ite_true,List.flatMap_cons,List.append_assoc]
      exact .writeNat rfl (ih (i+1) (by omega))
    · simp only [resume,same,ite_false]
      exact ih (i+1) (by omega)

private theorem count_targets (clock a i tally : ℕ) {tail : List Bool}
    (next : Trace (.fan ⟨n,m⟩ clock (a+1)) tail) :
    Trace (.countTargets ⟨n,m⟩ clock a i tally)
      (putNat (tally+(targetRemainder u v (layout.getD n) clock a i).length) ++
        ((targetRemainder u v (layout.getD n) clock a 0).flatMap putNat ++ tail)) := by
  generalize eq : m-i = left
  induction left generalizing i tally with
  | zero =>
    rw [targetRemainder_nil u v (layout.getD n) clock a i (by omega),List.length_nil,Nat.add_zero]
    exact .writeNat (by simp [stepWithBase,show ¬i < m by omega]) (write_targets u v layout clock a 0 next)
  | succ left ih =>
    rw [targetRemainder_cons u v (layout.getD n) clock a i (show i < m by omega)]
    have valid : i < m := by omega
    apply SourceRuns.ask (step := stepWithBase layout) (resume := resume) (next := .countReply ⟨n,m⟩ clock a i tally)
      (by simp [stepWithBase,valid]) (endpoint_read u v clock i valid)
    by_cases same : (endpointSide u v (isLeft clock) ⟨i,valid⟩).val = a
    · simp only [resume,same,ite_true,List.length_cons]
      rw [show tally + ((targetRemainder u v (layout.getD n) clock a (i+1)).length + 1) =
        (tally+1) + (targetRemainder u v (layout.getD n) clock a (i+1)).length by omega]
      exact ih (i+1) (tally+1) (by omega)
    · simp only [resume,same,ite_false]
      exact ih (i+1) tally (by omega)

private def fanGate (base clock a : ℕ) : GateCode := .fanout a (targetRemainder u v base clock a 0)

private theorem fan_exact (clock a : ℕ) {tail : List Bool} (next : Trace (.row ⟨n,m⟩ (clock+1)) tail) :
    Trace (.fan ⟨n,m⟩ clock a) (((List.range' a (n-a)).flatMap (putGate ∘ fanGate u v (layout.getD n) clock)) ++ tail) := by
  generalize eq : n-a = left
  induction left generalizing a with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [stepWithBase,show ¬a < n by omega]) next
  | succ left ih =>
    rw [List.range'_succ,List.flatMap_cons]
    simp only [Function.comp_apply,fanGate,putGate,putList,List.append_assoc]
    apply SourceRuns.writeNat (step := stepWithBase layout) (next := .fanWire ⟨n,m⟩ clock a) (by simp [stepWithBase,show a < n by omega])
    apply SourceRuns.writeNat (step := stepWithBase layout) rfl
    simpa only [Nat.zero_add] using count_targets u v layout clock a 0 0 (ih (a+1) (by omega))

private theorem had_exact (clock i : ℕ) {tail : List Bool} (next : Trace (.row ⟨n,m⟩ (clock+1)) tail) :
    Trace (.had ⟨n,m⟩ clock i)
      (((List.range' i (m-i)).flatMap (fun j => putGate (.H (layout.getD n+j)))) ++ tail) := by
  generalize eq : m-i = left
  induction left generalizing i with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [stepWithBase,show ¬i < m by omega]) next
  | succ left ih =>
    rw [List.range'_succ,List.flatMap_cons]
    simp only [putGate,List.append_assoc]
    apply SourceRuns.writeNat (step := stepWithBase layout) (next := .hadPort ⟨n,m⟩ clock i) (by simp [stepWithBase,show i < m by omega])
    apply SourceRuns.writeNat (step := stepWithBase layout) rfl
    exact ih (i+1) (by omega)

private def rowCode (base clock : ℕ) : List GateCode :=
  if isHad clock then (List.range m).map (fun i => .H (base+i))
  else (List.range n).map (fanGate u v base clock)

private theorem row_exact (clock : ℕ) :
    Trace (.row ⟨n,m⟩ clock) ((List.range' clock (5-clock)).flatMap (putList putGate ∘ rowCode u v (layout.getD n))) := by
  generalize eq : 5-clock = left
  induction left generalizing clock with
  | zero =>
    exact .done (by simp [stepWithBase,show ¬clock < 5 by omega])
  | succ left ih =>
    have valid : clock < 5 := by omega
    have remain : 5-(clock+1) = left := by omega
    rw [List.range'_succ,List.flatMap_cons,Function.comp_apply]
    by_cases had : isHad clock = true
    · simp only [rowCode,had,ite_true,putList,List.length_map,List.length_range,List.flatMap_map,List.append_assoc]
      apply SourceRuns.writeNat (step := stepWithBase layout) (next := .had ⟨n,m⟩ clock 0) (by simp [stepWithBase,valid,had])
      simpa only [Nat.sub_zero,List.range_eq_range',Function.comp_def,← remain] using
        had_exact u v layout clock 0 (ih (clock+1) remain)
    · have off : isHad clock = false := Bool.eq_false_of_not_eq_true had
      simp only [rowCode,off,Bool.false_eq_true,ite_false,putList,List.length_map,List.length_range,
        List.flatMap_map,List.append_assoc]
      apply SourceRuns.writeNat (step := stepWithBase layout) (next := .fan ⟨n,m⟩ clock 0) (by simp [stepWithBase,valid,had])
      simpa only [Nat.sub_zero,List.range_eq_range',Function.comp_def,← remain] using
        fan_exact u v layout clock 0 (ih (clock+1) remain)

private theorem hadRow_encode (width count : ℕ) :
    ((GraphPhaseEmit.hadLayer width count).rename finSumFinEquiv.toEmbedding).gates.map GateCode.encode =
      (List.range count).map (fun j => .H (width+j)) := by
  simp only [GraphPhaseEmit.hadLayer,CoherentWrite.boundary,CoherentWrite.had,Layer.rename,List.map_map,
    Function.comp_def,Gate.rename,GateCode.encode]
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  rfl

private theorem rowCode_fan (clock : ℕ) (had : isHad clock = false) :
    rowCode u v n clock = TerminalCompose.scatterRow n (records u v clock) := by
  simp only [rowCode,had,Bool.false_eq_true,ite_false,TerminalCompose.scatterRow]
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  apply List.map_congr_left
  intro a _
  rw [show (fanGate u v n clock ∘ Fin.val) a = .fanout a.val (targetsFrom a.val n (records u v clock)) from rfl,
    emittedTargets_eq _ _ _ a.isLt]

private theorem clockCodes_eq :
    (List.range 5).map (rowCode u v n) = (encode (GraphPhaseEmit.program u v)).clocks := by
  rw [show List.range 5 = [0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,GraphPhaseEmit.program,GraphPhaseEmit.localProgram,encode]
  rw [rowCode_fan u v 0 rfl,rowCode_fan u v 2 rfl,rowCode_fan u v 4 rfl]
  simp only [TerminalCompose.scatterRow_encode,hadRow_encode]
  simp only [rowCode,show isHad 1 = true from rfl,show isHad 3 = true from rfl,ite_true]
  rfl

private def runtimeCode (base : ℕ) : CircuitCode :=
  ⟨base+m,(List.range 5).map (rowCode u v base)⟩

private theorem controller_exact : Trace .start (runtimeCode u v (layout.getD n)).bits := by
  rw [bits,putList]
  simp only [runtimeCode,List.length_map,List.length_range,List.flatMap_map]
  apply SourceRuns.ask (step := stepWithBase layout) (resume := resume) (next := .start) rfl
    (show answer u v .width = some n from rfl)
  apply SourceRuns.ask (step := stepWithBase layout) (resume := resume) (next := .countQuery n) rfl
    (show answer u v .edgeCount = some m from rfl)
  apply SourceRuns.writeNat (step := stepWithBase layout) rfl
  apply SourceRuns.writeNat (step := stepWithBase layout) rfl
  simpa only [Nat.sub_zero,List.range_eq_range',Function.comp_def] using row_exact u v layout 0

/-- The macro trace specifies exactly the bytes from the checked native
program, including empty fanout lists and the case of zero scratch. -/
theorem control_exact : SourceRuns step resume (answer u v) .start (encode (GraphPhaseEmit.program u v)).bits := by
  have same : runtimeCode u v n = encode (GraphPhaseEmit.program u v) := by
    exact congrArg (CircuitCode.mk (n+m)) (clockCodes_eq u v)
  rw [← same]
  exact controller_exact u v none

/-- Every handler realizing the scalar geometry produces the precise
five-clock code. Endpoint functions appear only in the proof. -/
theorem emits {Q : Type} (handler : Handler Request Q) (exactHandler : handler.Realizes (answer u v)) :
    let bytes := (encode (GraphPhaseEmit.program u v)).bits
    ∃ last : Control,
      Runs (tick step resume handler) (.ready .start) bytes (.ready last) ∧
      tick step resume handler (.ready last) = none ∧
      read bytes = some ⟨n+m,GraphPhaseEmit.program u v⟩ := by
  obtain ⟨last,done,trace⟩ := SourceRuns.lower exactHandler (control_exact u v)
  exact ⟨last,trace,by simp [tick,done],read_encode_bits _⟩

/-- The gap between the logical data and the scratch suffix is an idle
part of the register. -/
def placement {n m base : ℕ} (fits : n ≤ base) : Fin (n+m) ↪ Fin (base+m) where
  toFun i := ⟨TerminalCompose.shiftAfter n (base-n) i.val,by
    have bound := i.isLt
    unfold TerminalCompose.shiftAfter
    split <;> omega⟩
  inj' _ _ eq := Fin.ext ((TerminalCompose.shiftAfter_strict n (base-n)).injective (congrArg Fin.val eq))

noncomputable def placedProgram {base : ℕ} (fits : n ≤ base) : Program (Fin (base+m)) :=
  (GraphPhaseEmit.program u v).map (Layer.rename (placement fits))

/-- The graph code never accesses the wires occupied by other compiler work. -/
theorem placedProgram_avoids_gap {base : ℕ} (fits : n ≤ base) (x : Fin (base+m))
    (lower : n ≤ x.val) (upper : x.val < base) : ¬ Manuscript.Relay.Touches (placedProgram u v fits) x := by
  intro touches
  obtain ⟨i,_,rfl⟩ := Manuscript.Relay.touches_rename (placement fits) (GraphPhaseEmit.program u v) touches
  change n ≤ TerminalCompose.shiftAfter n (base-n) i.val at lower
  change TerminalCompose.shiftAfter n (base-n) i.val < base at upper
  by_cases live : i.val < n
  · simp [TerminalCompose.shiftAfter,live] at lower
    omega
  · simp [TerminalCompose.shiftAfter,live] at upper
    omega

private theorem targetShift (n base : ℕ) (fits : n ≤ base) (a i : ℕ) (ls : List ℕ) :
    targetsFrom a (base+i) ls = (targetsFrom a (n+i) ls).map (TerminalCompose.shiftAfter n (base-n)) := by
  induction ls generalizing i with
  | nil => rfl
  | cons w ls ih =>
    by_cases active : w = a+1
    · simp only [targetsFrom,active,ite_true,List.map_cons,Nat.add_assoc,← ih (i+1)]
      congr 1
      simp only [TerminalCompose.shiftAfter,show ¬n+i<n by omega,ite_false]
      omega
    · simp only [targetsFrom,active,ite_false,Nat.add_assoc,← ih (i+1)]

private theorem rowShift {base : ℕ} (fits : n ≤ base) (clock : ℕ) :
    rowCode u v base clock = (rowCode u v n clock).map
      (GateCode.mapWires (TerminalCompose.shiftAfter n (base-n))) := by
  unfold rowCode
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [GateCode.mapWires,Function.comp_apply,TerminalCompose.shiftAfter,
      show ¬n+j < n by omega,ite_false]
    congr 1
    omega
  · rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    have live : a < n := List.mem_range.mp ha
    simp only [fanGate,targetRemainder,Nat.add_zero,List.drop_zero,Function.comp_apply,GateCode.mapWires,
      show TerminalCompose.shiftAfter n (base-n) a = a by simp [TerminalCompose.shiftAfter,live]]
    exact congrArg (GateCode.fanout a) (by simpa only [Nat.add_zero] using targetShift n base fits a 0 (records u v clock))

private theorem placedClocks {base : ℕ} (fits : n ≤ base) :
    (runtimeCode u v base).clocks = (encode (placedProgram u v fits)).clocks := by
  let shift := TerminalCompose.shiftAfter n (base-n)
  have listed : (encode (placedProgram u v fits)).clocks =
      (encode (GraphPhaseEmit.program u v)).clocks.map (List.map (GateCode.mapWires shift)) := by
    simp only [placedProgram,encode,List.map_map]
    apply List.map_congr_left
    intro row _
    change (row.gates.map (Gate.rename (placement fits))).map GateCode.encode =
      (row.gates.map GateCode.encode).map (GateCode.mapWires shift)
    simp only [List.map_map]
    apply List.map_congr_left
    intro gate _
    exact TerminalCompose.encode_increasing_embedding shift (TerminalCompose.shiftAfter_strict n (base-n))
      (placement fits) (fun _ => rfl) gate
  rw [listed,← clockCodes_eq u v]
  change (List.range 5).map (rowCode u v base) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro clock _
  exact rowShift u v fits clock

/-- The optional scratch base changes only the graph circuit's wire
placement. The handler replies and their index ranges stay the same. -/
theorem control_exactAt {base : ℕ} (fits : n ≤ base) :
    SourceRuns (stepAt base) resume (answer u v) .start (encode (placedProgram u v fits)).bits := by
  have same : runtimeCode u v base = encode (placedProgram u v fits) := by
    exact congrArg (CircuitCode.mk (base+m)) (placedClocks u v fits)
  rw [← same]
  exact controller_exact u v (some base)

theorem emitsAt {base : ℕ} (fits : n ≤ base) {Q : Type}
    (handler : Handler Request Q) (exactHandler : handler.Realizes (answer u v)) :
    let bytes := (encode (placedProgram u v fits)).bits
    ∃ last : Control,
      Runs (tick (stepAt base) resume handler) (.ready .start) bytes (.ready last) ∧
      tick (stepAt base) resume handler (.ready last) = none ∧
      read bytes = some ⟨base+m,placedProgram u v fits⟩ := by
  obtain ⟨last,done,trace⟩ := SourceRuns.lower exactHandler (control_exactAt u v fits)
  exact ⟨last,trace,by simp [tick,done],read_encode_bits _⟩

end Serialization

end DepthReduction.Uniform.RuntimeGraphPhase
