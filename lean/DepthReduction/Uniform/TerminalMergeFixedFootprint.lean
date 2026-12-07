module

public import DepthReduction.Uniform.TerminalMergeFixedWidthBound
public import DepthReduction.Uniform.TerminalMergeCodeSize
public import DepthReduction.Uniform.TerminalMergeFixedStage

/-! # Additive code-size charges for the emitted fixed-round recursion

Wire relocation and header padding can alter unary field lengths. They
preserve numbers of clocks, gates, and fanout target occurrences, which are
the quantities accumulated through recursive composition.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalMergeChildElimination TerminalSourceOrdinaryFrame
  SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Count actual serialized field occurrences, ignoring their unary lengths. -/
def emittedCircuitUnits (m : Transducer) (t : Input) : ℕ :=
  ((parse (m.output t).toList).map circuitUnits).getD 0

theorem emittedCircuitUnits_coded (m : Transducer) (t : Input) (c : CircuitCode)
    (bytes : m.output t = Input.ofList c.bits) : emittedCircuitUnits m t = circuitUnits c := by
  simp [emittedCircuitUnits,bytes,Input.toList_ofList,parse_bits]

private theorem serialPadded_coded (l r : Transducer) (w : Query) (t : Input) (p q : CircuitCode)
    (left : l.output t = Input.ofList p.bits) (right : r.output t = Input.ofList q.bits) :
    (serialGen (prefixCircuitEmitter l w) (prefixCircuitEmitter r w)).output t =
      Input.ofList (⟨w.eval t 0,p.clocks ++ q.clocks⟩ : CircuitCode).bits :=
  serialGen_output _ _ t ⟨w.eval t 0,p.clocks⟩ ⟨w.eval t 0,q.clocks⟩ rfl
    (prefixCircuitEmitter_coded l w t p left) (prefixCircuitEmitter_coded r w t q right)

private theorem rawMergeWithPlacedChild_units (bound : ℕ) (oldWidth : Query) (child : Transducer) (t : Input)
    (p q r : CircuitCode)
    (preBytes : (rawNativeMergePrefix bound oldWidth).output t = Input.ofList p.bits)
    (middle : child.output t = Input.ofList q.bits)
    (suffix : (rawNativeMergeSuffix bound oldWidth).output t = Input.ofList r.bits) :
    emittedCircuitUnits (rawMergeWithPlacedChild bound oldWidth child) t =
      circuitUnits p + circuitUnits q + circuitUnits r := by
  let w := maximumCircuitWidth (rawNativeMergePrefix bound oldWidth) child
  let first := maximumSerialCircuitEmitter (rawNativeMergePrefix bound oldWidth) child
  let last := prefixCircuitEmitter (rawNativeMergeSuffix bound oldWidth) (declaredCircuitWidth first)
  have f : first.output t = Input.ofList (⟨w.eval t 0,p.clocks ++ q.clocks⟩ : CircuitCode).bits := by
    rw [show first = maximumSerialCircuitEmitter _ _ from rfl,maximumSerialCircuitEmitter_eq]
    exact serialPadded_coded _ _ _ t p q preBytes middle
  have header : (declaredCircuitWidth first).eval t 0 = w.eval t 0 :=
    declaredCircuitWidth_coded first t _ f 0
  have b : last.output t = Input.ofList (⟨w.eval t 0,r.clocks⟩ : CircuitCode).bits := by
    have byte := prefixCircuitEmitter_coded (rawNativeMergeSuffix bound oldWidth) (declaredCircuitWidth first) t r suffix
    change last.output t = _ at byte
    rw [header] at byte
    exact byte
  have whole : (rawMergeWithPlacedChild bound oldWidth child).output t =
      Input.ofList (⟨w.eval t 0,(p.clocks ++ q.clocks) ++ r.clocks⟩ : CircuitCode).bits :=
    serialGen_output first last t ⟨w.eval t 0,p.clocks ++ q.clocks⟩ ⟨w.eval t 0,r.clocks⟩ rfl f b
  rw [emittedCircuitUnits_coded _ _ _ whole]
  simp [circuitUnits,Nat.add_assoc]

private theorem rawFramedSuccessorChild_units (bound : ℕ) (oldWidth : Query) (child : Transducer) (t : Input)
    (p q r : CircuitCode)
    (enter : (rawChildEliminationClocks false bound oldWidth).output t = Input.ofList p.bits)
    (middle : (rawPlacedSuccessorChild bound oldWidth child).output t = Input.ofList q.bits)
    (leave : (rawChildEliminationClocks true bound oldWidth).output t = Input.ofList r.bits) :
    ∃ c : CircuitCode, (rawFramedSuccessorChild bound oldWidth child).output t = Input.ofList c.bits ∧
      circuitUnits c = circuitUnits p + circuitUnits q + circuitUnits r := by
  let placed := rawPlacedSuccessorChild bound oldWidth child
  let w := declaredCircuitWidth placed
  have header : w.eval t 0 = q.width := declaredCircuitWidth_coded placed t q middle 0
  let f := prefixCircuitEmitter (rawChildEliminationClocks false bound oldWidth) w
  let b := prefixCircuitEmitter (rawChildEliminationClocks true bound oldWidth) w
  have fbytes : f.output t = Input.ofList (⟨q.width,p.clocks⟩ : CircuitCode).bits := by
    have byte := prefixCircuitEmitter_coded (rawChildEliminationClocks false bound oldWidth) w t p enter
    change f.output t = _ at byte
    rw [header] at byte
    exact byte
  have bbytes : b.output t = Input.ofList (⟨q.width,r.clocks⟩ : CircuitCode).bits := by
    have byte := prefixCircuitEmitter_coded (rawChildEliminationClocks true bound oldWidth) w t r leave
    change b.output t = _ at byte
    rw [header] at byte
    exact byte
  have mid := serialGen_output placed b t q ⟨q.width,r.clocks⟩ rfl middle bbytes
  have whole : (rawFramedSuccessorChild bound oldWidth child).output t =
      Input.ofList (⟨q.width,p.clocks ++ (q.clocks ++ r.clocks)⟩ : CircuitCode).bits :=
    serialGen_output f (serialGen placed b) t ⟨q.width,p.clocks⟩ ⟨q.width,q.clocks ++ r.clocks⟩ rfl fbytes mid
  refine ⟨_,whole,?_⟩
  simp [circuitUnits,Nat.add_assoc]

/-- Four local streams are charged before passing to the derived compact
successor. Gate addresses and headers do not enter these charges. -/
def fixedMergeUnitsBudget : ℕ → Input → ℕ
  | 0, t => ((rawNativeTerminal exteriorOldCount).output t).length
  | j+1, t =>
    ((rawNativeMergePrefix 12 exteriorOldCount).output t).length +
      ((rawNativeMergeSuffix 12 exteriorOldCount).output t).length +
      ((rawChildEliminationClocks false 12 exteriorOldCount).output t).length +
      ((rawChildEliminationClocks true 12 exteriorOldCount).output t).length +
      fixedMergeUnitsBudget j ((rawCompactMergeSuccessor 12).output t)

private theorem emittedCircuitUnits_le_length (m : Transducer) (t : Input) :
    emittedCircuitUnits m t ≤ (m.output t).length := by
  cases h : parse (m.output t).toList with
  | none => simp [emittedCircuitUnits,h]
  | some c =>
    have word := parse_bytes _ _ h
    have len : (m.output t).length = c.bits.length := by
      simpa only [Input.toList,List.length_ofFn] using congrArg List.length word
    rw [emittedCircuitUnits,h,Option.map_some,Option.getD_some,len]
    exact circuitUnits_le_bits c

/-- Exact additive charge on the actual emitted code, including repeated
fanout target occurrences and even empty clocks. -/
theorem rawFixedMergeCompiler_units_succ (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j+1] c.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks c name)
    emittedCircuitUnits (rawFixedMergeCompiler (j+1)) t =
      emittedCircuitUnits (rawNativeMergePrefix 12 exteriorOldCount) t +
      emittedCircuitUnits (rawNativeMergeSuffix 12 exteriorOldCount) t +
      emittedCircuitUnits (rawChildEliminationClocks false 12 exteriorOldCount) t +
      emittedCircuitUnits (rawChildEliminationClocks true 12 exteriorOldCount) t +
      emittedCircuitUnits (rawFixedMergeCompiler j) ((rawCompactMergeSuccessor 12).output t) := by
  let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
  let child := rawFixedMergeCompiler j
  let middle := rawFramedSuccessorChild 12 exteriorOldCount child
  let t := mergeTape cuts (encodedBanks c name)
  have oldWidth : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
    rw [exteriorOldCount_eval c name inj cuts,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
      Nat.add_zero]
  obtain ⟨bs,h,F,preFit,front,back,symbolic,frontRead,backRead,_,_⟩ :=
    rawNativeMergeAroundChild_read 12 exteriorOldCount s name inj cuts table hd hro degree oldWidth
  let before := factorChildChain (factorExpandedBanks h)
  let after := Elim.elimChain before
  let old : c.Register → ℕ := fun a => name a.val
  let childName := compactMergeName after (eliminatedName (c := before) (factorPositionCode old))
  let childTape := mergeTape (encodedCuts after childName) (encodedBanks after childName)
  obtain ⟨out,nextTable,nextHD,nextRO,nextDegree,nextInj,_⟩ :=
    rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
  have nextTape : (rawCompactMergeSuccessor 12).output t = childTape := out
  have nextEnd : pairCount^[j] after.banks.length ≤ 4 := by
    change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
    rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
    exact terminal
  have nextDegree' : DegreeLE after 12 := fun b hb a ha => (nextDegree b hb a ha).trans (by decide)
  obtain ⟨r,p,records,readP,action⟩ :=
    rawFixedMergeCompiler_exact j after childName nextInj _ nextTable nextHD nextRO nextDegree'
      nextEnd (fun _ => rfl)
  have readAux : read ((successorChildSource 12 child).output t).toList = some ⟨_,p⟩ := by
    rw [successorChildSource_output,nextTape]
    exact readP
  obtain ⟨source,sourceBytes,_,placedBytes⟩ :=
    rawPlacedSuccessorChild_coded 12 exteriorOldCount child s name inj cuts table hd hro degree h symbolic
      oldWidth (d := 0) p readAux
  let w := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies before)
  obtain ⟨enterRead,_⟩ := rawChildEliminationClocks_read false 12 exteriorOldCount s name inj cuts table hd hro
    degree oldWidth h symbolic
  obtain ⟨leaveRead,_⟩ := rawChildEliminationClocks_read true 12 exteriorOldCount s name inj cuts table hd hro
    degree oldWidth h symbolic
  obtain ⟨preRows,preBytes,_⟩ := decodedWidthSource _ t front frontRead
  obtain ⟨outRows,outBytes,_⟩ := decodedWidthSource _ t back backRead
  obtain ⟨enterRows,enterBytes,_⟩ := decodedWidthSource _ t _ enterRead
  obtain ⟨leaveRows,leaveBytes,_⟩ := decodedWidthSource _ t _ leaveRead
  obtain ⟨framed,frameBytes,frameUnits⟩ := rawFramedSuccessorChild_units 12 exteriorOldCount child t
    ⟨w,enterRows⟩ _ ⟨w,leaveRows⟩ enterBytes placedBytes leaveBytes
  have footprint := rawMergeWithPlacedChild_units 12 exteriorOldCount middle t ⟨F,preRows⟩ framed
    ⟨CanonicalMergeOldWidth s,outRows⟩ preBytes frameBytes outBytes
  have childUnits : emittedCircuitUnits child ((rawCompactMergeSuccessor 12).output t) = circuitUnits source := by
    rw [successorChildSource_output] at sourceBytes
    exact emittedCircuitUnits_coded _ _ _ sourceBytes
  change emittedCircuitUnits (rawFixedMergeCompiler (j+1)) t = _
  rw [rawFixedMergeCompiler_succ]
  calc
    emittedCircuitUnits (rawMergeWithPlacedChild 12 exteriorOldCount middle) t =
        circuitUnits ⟨F,preRows⟩ + circuitUnits framed + circuitUnits ⟨CanonicalMergeOldWidth s,outRows⟩ :=
      footprint
    _ = circuitUnits ⟨F,preRows⟩ + circuitUnits ⟨CanonicalMergeOldWidth s,outRows⟩ +
        circuitUnits ⟨w,enterRows⟩ + circuitUnits ⟨w,leaveRows⟩ + circuitUnits source := by
      rw [frameUnits,circuitUnits_mapWires]
      ac_rfl
    _ = _ := by
      rw [emittedCircuitUnits_coded _ _ _ preBytes,emittedCircuitUnits_coded _ _ _ outBytes,
        emittedCircuitUnits_coded _ _ _ enterBytes,emittedCircuitUnits_coded _ _ _ leaveBytes,childUnits]
      rfl


/-- The actual accumulated footprint is bounded by the sum of local
serialization lengths on the compact operand stream. -/
theorem rawFixedMergeCompiler_unitsBudget (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks c name)
    emittedCircuitUnits (rawFixedMergeCompiler j) t ≤ fixedMergeUnitsBudget j t := by
  induction j generalizing c cuts with
  | zero =>
    dsimp only [fixedMergeUnitsBudget]
    rw [rawFixedMergeCompiler_zero]
    exact emittedCircuitUnits_le_length _ _
  | succ j ih =>
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    let t := mergeTape cuts (encodedBanks c name)
    let old : c.Register → ℕ := fun a => name a.val
    obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output 12 c name inj cuts table hd hro degree
    let before := factorChildChain (factorExpandedBanks h)
    let after := Elim.elimChain before
    let childName := compactMergeName after (eliminatedName (c := before) (factorPositionCode old))
    let childTape := mergeTape (encodedCuts after childName) (encodedBanks after childName)
    obtain ⟨out,nextTable,nextHD,nextRO,nextDegree,nextInj,_⟩ :=
      rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
    have nextTape : (rawCompactMergeSuccessor 12).output t = childTape := out
    have nextEnd : pairCount^[j] after.banks.length ≤ 4 := by
      change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
      rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
      exact terminal
    have nextDegree' : DegreeLE after 12 := fun b hb a ha => (nextDegree b hb a ha).trans (by decide)
    have later := ih after childName nextInj _ nextTable nextHD nextRO nextDegree' nextEnd
    change emittedCircuitUnits (rawFixedMergeCompiler (j+1)) (mergeTape cuts (encodedBanks c name)) ≤ _
    rw [rawFixedMergeCompiler_units_succ j c name inj cuts table hd hro degree terminal,fixedMergeUnitsBudget,
      show (rawCompactMergeSuccessor 12).output (mergeTape cuts (encodedBanks c name)) = childTape from nextTape]
    have a := emittedCircuitUnits_le_length (rawNativeMergePrefix 12 exteriorOldCount) t
    have b := emittedCircuitUnits_le_length (rawNativeMergeSuffix 12 exteriorOldCount) t
    have f := emittedCircuitUnits_le_length (rawChildEliminationClocks false 12 exteriorOldCount) t
    have g := emittedCircuitUnits_le_length (rawChildEliminationClocks true 12 exteriorOldCount) t
    change emittedCircuitUnits _ childTape ≤ fixedMergeUnitsBudget j childTape at later
    change emittedCircuitUnits (rawNativeMergePrefix 12 exteriorOldCount) t +
      emittedCircuitUnits (rawNativeMergeSuffix 12 exteriorOldCount) t +
      emittedCircuitUnits (rawChildEliminationClocks false 12 exteriorOldCount) t +
      emittedCircuitUnits (rawChildEliminationClocks true 12 exteriorOldCount) t +
      emittedCircuitUnits (rawFixedMergeCompiler j) childTape ≤
      ((rawNativeMergePrefix 12 exteriorOldCount).output t).length +
      ((rawNativeMergeSuffix 12 exteriorOldCount).output t).length +
      ((rawChildEliminationClocks false 12 exteriorOldCount).output t).length +
      ((rawChildEliminationClocks true 12 exteriorOldCount).output t).length +
      fixedMergeUnitsBudget j childTape
    omega

/-- The maximum fixed exponent among the five local serializers. -/
def fixedMergeUnitsDegree : ℕ :=
  max (rawNativeTerminal exteriorOldCount).lengthQuery.outputDegree
    (max (rawNativeMergePrefix 12 exteriorOldCount).lengthQuery.outputDegree
      (max (rawNativeMergeSuffix 12 exteriorOldCount).lengthQuery.outputDegree
        (max (rawChildEliminationClocks false 12 exteriorOldCount).lengthQuery.outputDegree
          (rawChildEliminationClocks true 12 exteriorOldCount).lengthQuery.outputDegree)))

private theorem localUnits_le (m : Transducer) (t : Input) (B : ℕ)
    (degree : m.lengthQuery.outputDegree ≤ fixedMergeUnitsDegree) (length : t.length+2 ≤ B) :
    (m.output t).length ≤ B^fixedMergeUnitsDegree := by
  calc
    _ ≤ (t.length+2)^m.lengthQuery.outputDegree := (m.output_length_lt t).le
    _ ≤ B^m.lengthQuery.outputDegree := Nat.pow_le_pow_left length _
    _ ≤ B^fixedMergeUnitsDegree := Nat.pow_le_pow_right (by omega) degree

private theorem compactRoundEmitter_succ_input (seed : Transducer) (j : ℕ) :
    compactRoundEmitter ((rawCompactMergeSuccessor 12).comp seed) j = compactRoundEmitter seed (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [compactRoundEmitter,compactRoundEmitter,ih]

/-- Every local charge is evaluated on one actual operand tape. No
recursive circuit is charged again after it has already been counted. -/
theorem fixedMergeUnitsBudget_of_tape_bound (seed : Transducer) (t : Input) (j B : ℕ)
    (size : ∀ i ≤ j, ((compactRoundEmitter seed i).output t).length+2 ≤ B) :
    fixedMergeUnitsBudget j (seed.output t) ≤ (4*j+1)*B^fixedMergeUnitsDegree := by
  have here : (seed.output t).length+2 ≤ B := size 0 (Nat.zero_le _)
  induction j generalizing seed with
  | zero =>
    simp only [fixedMergeUnitsBudget,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact localUnits_le _ _ _ (le_max_left ..) here
  | succ j ih =>
    let next := (rawCompactMergeSuccessor 12).comp seed
    have sizes : ∀ i ≤ j, ((compactRoundEmitter next i).output t).length+2 ≤ B := by
      intro i fit
      rw [show next = _ from rfl,compactRoundEmitter_succ_input]
      exact size (i+1) (Nat.succ_le_succ fit)
    have later := ih next sizes (sizes 0 (Nat.zero_le _))
    let P := B^fixedMergeUnitsDegree
    have pre : ((rawNativeMergePrefix 12 exteriorOldCount).output (seed.output t)).length ≤ P :=
      localUnits_le _ _ _ ((le_max_left ..).trans (le_max_right ..)) here
    have post : ((rawNativeMergeSuffix 12 exteriorOldCount).output (seed.output t)).length ≤ P :=
      localUnits_le _ _ _ ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) here
    have inSize : ((rawChildEliminationClocks false 12 exteriorOldCount).output (seed.output t)).length ≤ P :=
      localUnits_le _ _ _ ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) here
    have outSize : ((rawChildEliminationClocks true 12 exteriorOldCount).output (seed.output t)).length ≤ P :=
      localUnits_le _ _ _ ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) here
    change fixedMergeUnitsBudget j ((rawCompactMergeSuccessor 12).output (seed.output t)) ≤ (4*j+1)*P at later
    rw [fixedMergeUnitsBudget]
    rw [show (4*(j+1)+1)*B^fixedMergeUnitsDegree = (4*j+1)*P+4*P by unfold P; ring]
    omega

/-- Serialized output length from a bound on the actual successive operand
tapes. Its exponent is independent of the number of recursion rounds. -/
theorem rawFixedMergeCompiler_output_length_of_tape_bound (seed : Transducer) (t : Input) (j B : ℕ)
    (size : ∀ i ≤ j, ((compactRoundEmitter seed i).output t).length+2 ≤ B)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4) (canonical : j = 0 → cuts = encodedCuts c name)
    (root : seed.output t = mergeTape cuts (encodedBanks c name)) :
    ((rawFixedMergeCompiler j).output (seed.output t)).length ≤
      32*(j+1)^2 * B^(fixedMergeChargeDegree+fixedMergeUnitsDegree) := by
  let src := seed.output t
  let m := rawFixedMergeCompiler j
  obtain ⟨r,p,records,readP,action⟩ := rawFixedMergeCompiler_exact j c name inj cuts table hd hro degree terminal canonical
  change read (m.output (mergeTape cuts (encodedBanks c name))).toList = some ⟨_,p⟩ at readP
  rw [← root] at readP
  obtain ⟨clocks,bytes,decoded⟩ := decodedWidthSource m src p readP
  let code : CircuitCode := ⟨(activeNames c).length+r,clocks⟩
  have width := rawFixedMergeCompiler_widthBudget j c name inj cuts table hd hro degree terminal
  have unit := rawFixedMergeCompiler_unitsBudget j c name inj cuts table hd hro degree terminal
  change (declaredCircuitWidth m).eval (mergeTape cuts (encodedBanks c name)) 0 ≤ _ at width
  change emittedCircuitUnits m (mergeTape cuts (encodedBanks c name)) ≤ _ at unit
  rw [← root,declaredCircuitWidth_coded m src code bytes] at width
  rw [← root,emittedCircuitUnits_coded m src code bytes] at unit
  have w := width.trans (fixedMergeWidthBudget_of_tape_bound seed t j B size)
  have u := unit.trans (fixedMergeUnitsBudget_of_tape_bound seed t j B size)
  have pos : 0 < B := by
    have sz := size 0 (Nat.zero_le j)
    omega
  have oneW : 1 ≤ B^fixedMergeChargeDegree := Nat.one_le_pow _ _ pos
  have oneU : 1 ≤ B^fixedMergeUnitsDegree := Nat.one_le_pow _ _ pos
  have wmax : code.width+7 ≤ (8*(j+1))*B^fixedMergeChargeDegree := by
    calc
      _ ≤ ((2*j+1)+7)*B^fixedMergeChargeDegree := by
        rw [Nat.add_mul]
        have := Nat.mul_le_mul_left 7 oneW
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have umax : circuitUnits code+2 ≤ (4*(j+1))*B^fixedMergeUnitsDegree := by
    calc
      _ ≤ ((4*j+1)+2)*B^fixedMergeUnitsDegree := by
        rw [Nat.add_mul]
        have := Nat.mul_le_mul_left 2 oneU
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change (m.output src).length ≤ _
  rw [bytes]
  change code.bits.length ≤ _
  calc
    _ ≤ (code.width+7)*(circuitUnits code+2) := bits_le_circuitUnits code decoded
    _ ≤ ((8*(j+1))*B^fixedMergeChargeDegree)*((4*(j+1))*B^fixedMergeUnitsDegree) :=
      Nat.mul_le_mul wmax umax
    _ = _ := by rw [pow_add]; ring

private theorem footprintSuccessor (a : CompactMergeOperand) :
    ∃ b : CompactMergeOperand, (rawCompactMergeSuccessor 12).output a.tape = b.tape ∧
      b.cuts = encodedCuts b.state.chain b.name ∧
      b.state.chain.banks.length = pairCount a.state.chain.banks.length := by
  obtain ⟨bs,h,symbolic⟩ :=
    rawMergedBanks_output 12 a.state.chain a.name a.injective a.cuts a.cutTable a.hadamard a.noReadOnly a.degree
  let child := Elim.elimEmitter.advance (factorChildState a.state (factorExpandedBanks h))
  let source := fun w : a.state.chain.Register => a.name w.val
  let rawName := eliminatedName (c := factorChildChain (factorExpandedBanks h)) (factorPositionCode source)
  let name := compactMergeName child.chain rawName
  obtain ⟨output,table,hd,hro,degree,injective,_⟩ :=
    rawCompactMergeSuccessor_output 12 a.state a.name a.injective a.cuts h symbolic
  let b : CompactMergeOperand := {
    state := child
    name := name
    injective := injective
    cuts := encodedCuts child.chain name
    cutTable := table
    hadamard := hd
    noReadOnly := hro
    degree := fun _ hbank _ hterm => (degree _ hbank _ hterm).trans (by decide) }
  exact ⟨b,output,rfl,(rawSuccessor_counts h).2.2⟩

/-- This covers every compiled virtual tape, including a terminal suffix.
The same input-size ceiling bounds the operand streams underneath each
of those calls. -/
theorem fixedViewCompiler_suffix_lengths_of_tape_bound (seed : Transducer) (t : Input) (j B : ℕ)
    (a : CompactMergeOperand) (initial : seed.output t = a.tape)
    (size : ∀ i ≤ j, ((compactRoundEmitter seed i).output t).length+2 ≤ B)
    (terminal : pairCount^[j] a.state.chain.banks.length ≤ 4)
    (canonical : j = 0 → a.cuts = encodedCuts a.state.chain a.name)
    (i : ℕ) (fits : i ≤ j) :
    (fixedViewCompiler (j-i) ((compactRoundEmitter seed i).output t)).length ≤
      32*(j+1)^2 * B^(fixedMergeChargeDegree+fixedMergeUnitsDegree) := by
  induction i generalizing j seed a with
  | zero =>
    rw [Nat.sub_zero,compactRoundEmitter,initial]
    have same := fixedViewCompiler_output j a.state.chain a.name a.injective a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree terminal
    change fixedViewCompiler j a.tape = _ at same
    rw [same]
    change ((rawFixedMergeCompiler j).output a.tape).length ≤ _
    rw [← initial]
    exact rawFixedMergeCompiler_output_length_of_tape_bound seed t j B size a.state.chain a.name
      a.injective a.cuts a.cutTable a.hadamard a.noReadOnly a.degree terminal canonical initial
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      let next := (rawCompactMergeSuccessor 12).comp seed
      obtain ⟨b,out,bcanonical,counts⟩ := footprintSuccessor a
      have root : next.output t = b.tape := by
        change ((rawCompactMergeSuccessor 12).output (seed.output t)) = _
        rw [initial,out]
      have sizes : ∀ k ≤ j, ((compactRoundEmitter next k).output t).length+2 ≤ B := by
        intro k hk
        rw [show next = _ from rfl,compactRoundEmitter_succ_input]
        exact size _ (Nat.succ_le_succ hk)
      have endB : pairCount^[j] b.state.chain.banks.length ≤ 4 := by
        rw [counts,← Function.iterate_succ_apply]
        exact terminal
      have bound := ih next j b root sizes endB (fun _ => bcanonical) (Nat.le_of_succ_le_succ fits)
      rw [Nat.succ_sub_succ_eq_sub,← compactRoundEmitter_succ_input]
      apply bound.trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) _))

theorem ordinaryShallow_compact_tapes_bounded (K : ℕ) :
    ∃ A S : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let j := max 1 (passes (ordinaryBodyState p).chain.banks.length)
      ∀ i ≤ j, ((compactRoundEmitter ordinaryBodyOperand i).output (Input.ofList (encode p).bits)).length+2 ≤
        A*(n+2)^S := by
  obtain ⟨C,E,tapes⟩ := ordinaryCompactRoundEmitter_polynomial K
  let D := ordinaryBodyOperand.lengthQuery.outputDegree
  let d := (rawCompactMergeSuccessor 12).lengthQuery.outputDegree
  let R := (5*K+2)^D+2
  let A := R+(R^d+2)+C
  let S := max (4*D) (max ((4*D)*d) E)
  refine ⟨A,S,?_⟩
  intro n p ord shallow j i fit
  let t := Input.ofList (encode p).bits
  let L := n+2
  have pos : 0 < L := by dsimp [L]; omega
  have encoded : t.length+2 ≤ (5*K+2)*L^4 := ordinaryShallow_encode_length p shallow
  let src := ordinaryBodyOperand.output t
  have root : src.length+2 ≤ R*L^(4*D) := by
    have output : src.length ≤ (t.length+2)^D := (ordinaryBodyOperand.output_length_lt t).le
    have scale : (t.length+2)^D ≤ (5*K+2)^D*L^(4*D) := by
      rw [pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left encoded _
    have power : 1 ≤ L^(4*D) := Nat.one_le_pow _ _ pos
    have pad := Nat.mul_le_mul_left 2 power
    unfold R
    rw [Nat.add_mul]
    omega
  have next : ((rawCompactMergeSuccessor 12).output src).length+2 ≤ (R^d+2)*L^((4*D)*d) := by
    have output : ((rawCompactMergeSuccessor 12).output src).length ≤ (src.length+2)^d :=
      ((rawCompactMergeSuccessor 12).output_length_lt src).le
    have scale : (src.length+2)^d ≤ R^d*L^((4*D)*d) := by
      rw [pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left root _
    have power : 1 ≤ L^((4*D)*d) := Nat.one_le_pow _ _ pos
    have pad := Nat.mul_le_mul_left 2 power
    rw [Nat.add_mul]
    omega
  cases i with
  | zero =>
    exact root.trans (Nat.mul_le_mul (by unfold A; omega)
      (Nat.pow_le_pow_right pos (le_max_left ..)))
  | succ i =>
    by_cases inRun : i+1 ≤ passes (ordinaryBodyState p).chain.banks.length
    · exact (tapes p ord shallow i inRun).trans
        (Nat.mul_le_mul (by unfold A; omega)
          (Nat.pow_le_pow_right pos ((le_max_right ..).trans (le_max_right ..))))
    · have one : i+1 ≤ 1 := by
        dsimp [j] at fit
        omega
      obtain rfl : i = 0 := by omega
      exact next.trans (Nat.mul_le_mul (by unfold A; omega)
        (Nat.pow_le_pow_right pos ((le_max_left ..).trans (le_max_right ..))))

/-- All virtual child circuits used by the shallow ordinary compiler have a
single polynomial serialization bound, uniform in the selected recursion
count and in the suffix position. This is a size bound, not a transducer
space bound for evaluating the virtual tapes. -/
theorem ordinaryFixedViewCompiler_shallow_lengths (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let j := max 1 (passes (ordinaryBodyState p).chain.banks.length)
      ∀ i ≤ j, (fixedViewCompiler (j-i) ((compactRoundEmitter ordinaryBodyOperand i).output
        (Input.ofList (encode p).bits))).length ≤ C*(n+2)^E := by
  obtain ⟨A,S,tapes⟩ := ordinaryShallow_compact_tapes_bounded K
  let H := fixedMergeChargeDegree+fixedMergeUnitsDegree
  refine ⟨32*(K+1)^2 * A^H,2+S*H,?_⟩
  intro n p ord shallow j i fits
  let a := ordinaryCompactSeed p ord
  let L := n+2
  let source := Input.ofList (encode p).bits
  let m := (ordinaryBodyState p).chain.banks.length
  have terminal : pairCount^[j] a.state.chain.banks.length ≤ 4 := by
    have e := final_banks m
    by_cases zero : passes m = 0
    · rw [zero,Function.iterate_zero_apply] at e
      change pairCount^[max 1 (passes m)] m ≤ 4
      rw [zero,max_eq_left (by decide : 0 ≤ 1),Function.iterate_one]
      unfold pairCount
      omega
    · change pairCount^[max 1 (passes m)] m ≤ 4
      rw [max_eq_right (by omega : 1 ≤ passes m)]
      exact e
  have positive : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have init : ordinaryBodyOperand.output source = a.tape := ordinaryCompactOperand_output p ord
  have out := fixedViewCompiler_suffix_lengths_of_tape_bound ordinaryBodyOperand source j (A*L^S)
    a init (tapes p ord shallow) terminal (fun z => (Nat.ne_of_gt positive z).elim) i fits
  have rounds : j ≤ p.length+1 := by
    have bankCount : m = p.length+1 := by
      rw [show m = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,Elim.elim_length]
      exact tapeRelayBanks_length p
    have h := passes_power m
    have logBound : passes m ≤ p.length+1 := by
      apply (Nat.lt_two_pow_self (n := passes m)).le.trans
      apply h.trans
      rw [bankCount]
      omega
    exact max_le (by omega) logBound
  have depthFit : p.length+1 ≤ K*L :=
    (show p.length+1 ≤ (p.length+1)^2 by nlinarith).trans
      (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have count : j+1 ≤ (K+1)*L := by
    have h := rounds.trans depthFit
    rw [Nat.add_mul,one_mul]
    dsimp [L] at *
    omega
  exact out.trans (by
    calc
      _ ≤ 32*((K+1)*L)^2 * (A*L^S)^H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _))
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,pow_add]; ring)

/-- Framing each actual operand and recursive child also has a uniform
polynomial length bound. The unary frame header is counted. -/
theorem ordinaryFixedViewCompiler_shallow_frame_lengths (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let t := Input.ofList (encode p).bits
      let j := max 1 (passes (ordinaryBodyState p).chain.banks.length)
      ∀ i < j,
        (TerminalMergeVirtualPair.frame ((compactRoundEmitter ordinaryBodyOperand i).output t)
          (fixedViewCompiler (j-(i+1)) ((compactRoundEmitter ordinaryBodyOperand (i+1)).output t))).length ≤
        C*(n+2)^E := by
  obtain ⟨A,S,operands⟩ := ordinaryShallow_compact_tapes_bounded K
  obtain ⟨D,F,compiled⟩ := ordinaryFixedViewCompiler_shallow_lengths K
  refine ⟨2*A+D+1,max S F,?_⟩
  intro n p ord shallow t j i fits
  let L := n+2
  have pos : 0 < L := by dsimp [L]; omega
  have left := operands p ord shallow i fits.le
  have right := compiled p ord shallow (i+1) (Nat.succ_le_of_lt fits)
  let a := (compactRoundEmitter ordinaryBodyOperand i).output t
  let b := fixedViewCompiler (j-(i+1)) ((compactRoundEmitter ordinaryBodyOperand (i+1)).output t)
  change a.length+2 ≤ A*L^S at left
  have leftBound : a.length ≤ A*L^(max S F) :=
    (show a.length ≤ A*L^S from by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..)))
  have rightBound : b.length ≤ D*L^(max S F) :=
    (show b.length ≤ D*L^F from right).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..)))
  have pad : 1 ≤ L^(max S F) := Nat.one_le_pow _ _ pos
  change (TerminalMergeVirtualPair.frame a b).length ≤ (2*A+D+1)*L^(max S F)
  rw [TerminalMergeVirtualPair.frame_length,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,one_mul]
  omega

end

end DepthReduction.Uniform.TerminalMergeReceiver
