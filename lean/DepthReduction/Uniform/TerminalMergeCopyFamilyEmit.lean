module

public import DepthReduction.Uniform.TerminalMergeCopyPhysicalSlot
public import DepthReduction.Uniform.TerminalMergeSecondProduct

/-! # Emit all three native clocks of one copy family

The repeat control is the emitted head. The destination list and every
Hadamard wire are obtained from the factor bank, without fixed ordinals.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalNamedCut CircuitCode TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries TerminalMergeSchedule TerminalSerializedChain TerminalMergeBanks ShorWideStream SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def copyPhysicalQuery (k : ℕ) (banks : Transducer) (oldWidth owner slot : Query) : Query :=
  mergeFactorDescriptorPositionQuery k banks oldWidth (emittedSlotNameQuery owner slot)

private def encoderSlotRecord (k : ℕ) (banks : Transducer) (oldWidth owner slot : Query)
    (asHadamard : Bool) : Transducer :=
  let raw := indexedUnaryValue k (copyPhysicalQuery k banks oldWidth owner slot)
  if asHadamard then indexedJoin k (indexedUnaryValue k (smallQuery 0)) raw else raw

private def encoderSlots (k : ℕ) (banks : Transducer) (oldWidth owner count : Query)
    (first : ℕ) (asHadamard : Bool) : Transducer :=
  let d := count.outputDegree
  let atRequest := packedRequest k d
  let off := Query.arithAt .add (packedOffset k d) (smallQuery first)
  indexedVariableBank k count (encoderSlotRecord (k+d) banks oldWidth (.reindex owner atRequest) off asHadamard)

private def encoderSlotPayload (asHadamard : Bool) (p : ℕ) : List Bool :=
  if asHadamard then putGate (.H p) else putNat p

private theorem encoderSlotRecord_output (k : ℕ) (banks : Transducer) (oldWidth owner slot : Query)
    (asHadamard : Bool) (t : Input) (i p : ℕ) (room : i < (t.length+2)^k)
    (value : (copyPhysicalQuery k banks oldWidth owner slot).eval t i = p) :
    indexedOutput k (encoderSlotRecord k banks oldWidth owner slot asHadamard) t i =
      Input.ofList (encoderSlotPayload asHadamard p) := by
  cases asHadamard
  · rw [encoderSlotRecord,ite_eq_right (by decide),indexedUnaryValue_output _ _ _ _ room,value]
    rfl
  · rw [encoderSlotRecord,ite_eq_left rfl,indexedJoin_output _ _ _ _ _ room,
      indexedUnaryValue_output _ _ _ _ room, indexedUnaryValue_output _ _ _ _ room,
      value,smallQuery_eval,Input.append_ofList]
    rfl

private theorem encoderSlots_output (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer) (oldWidth owner count : Query) (t : Input) (i total first : ℕ)
    (room : i < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Copied s.chain) (ownerVal : owner.eval t i = factorPairName old w.val)
    (countVal : count.eval t i = total) (indices : first+total ≤ nCopies s.chain w.val+1)
    (asHadamard : Bool) :
    let wires := (List.finRange total).map (fun j => (emittedCopyPhysicalSlot s h rows w.val
      ⟨j.val+first,by have := j.isLt; omega⟩).val)
    indexedOutput k (encoderSlots k banks oldWidth owner count first asHadamard) t i =
      Input.ofList (putList (encoderSlotPayload asHadamard) wires) := by
  let d := count.outputDegree
  let request := packedRequest k d
  let slot := Query.arithAt .add (packedOffset k d) (smallQuery first)
  let emit := encoderSlotRecord (k+d) banks oldWidth (.reindex owner request) slot asHadamard
  rw [encoderSlots,indexedVariableBank_output _ _ _ _ _ room,countVal]
  simp only [putList,List.length_map,List.length_finRange,List.flatMap_map]
  apply congrArg (fun bits => Input.ofList (putNat total ++ bits))
  rw [← List.map_coe_finRange_eq_range (n := total),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  let a := addressOf t d i j.val
  have fit : j.val < (t.length+2)^d := j.isLt.trans (countVal ▸ count.eval_lt t i)
  have packed : a < (t.length+2)^(k+d) := by
    simpa only [a,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := k) (request := i) fit
  obtain ⟨req,off⟩ := packedSplit_eval k d t i j.val room fit
  let p : Fin (nCopies s.chain w.val+1) := ⟨j.val+first,by have := j.isLt; omega⟩
  have own : (Query.reindex owner request).eval t a = factorPairName old w.val := by
    change owner.eval t (request.eval t a) = _
    rw [req,ownerVal]
  have loc : slot.eval t a = p.val := by
    change (packedOffset k d).eval t a + (smallQuery first).eval t a = _
    rw [off,smallQuery_eval]
  have value : (copyPhysicalQuery (k+d) banks oldWidth (.reindex owner request) slot).eval t a =
      (emittedCopyPhysicalSlot s h rows w.val p).val :=
    emittedCopyPhysicalSlot_eval (k+d) s h rows order old inj banks oldWidth _ _ t a packed bankExact
      oldWidthExact w p own loc
  rw [show indexedOutput (k+d) emit t a = _ from encoderSlotRecord_output _ _ _ _ _ _ _ _ _ packed value,
    Input.toList_ofList]

/-- Three counted gate rows, in the order H on the emitted head, fanout
from that head, then H on every family slot. -/
@[no_expose] def emittedCopyFamilyClocks (k : ℕ) (source banks : Transducer)
    (oldWidth owner : Query) : Transducer :=
  let count := emittedCopyCountQuery source owner
  let head := copyPhysicalQuery k banks oldWidth owner (smallQuery 0)
  let first := encoderSlots k banks oldWidth owner (smallQuery 1) 0 true
  let second := indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 4))
      (indexedJoin k (indexedUnaryValue k head) (encoderSlots k banks oldWidth owner count 1 false)))
  let last := encoderSlots k banks oldWidth owner (.arithAt .add count (smallQuery 1)) 0 true
  indexedJoin k (indexedUnaryValue k (smallQuery 3)) (indexedJoin k first (indexedJoin k second last))

/-- The selected family's exact chronological native rows on the refined
physical chart. -/
def emittedCopyFamilyRows (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) : List (List GateCode) :=
  let p := emittedCopyPhysicalSlot s h rows w.val
  let head := (p 0).val
  let rest := (List.finRange (nCopies s.chain w.val)).map (fun j => (p j.succ).val)
  let all := (List.finRange (nCopies s.chain w.val+1)).map (fun j => GateCode.H (p j).val)
  [[.H head],[.fanout head rest],all]

set_option maxHeartbeats 450000 in
theorem emittedCopyFamilyClocks_output (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (source banks : Transducer) (oldWidth owner : Query) (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (sourceExact : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))))
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Copied s.chain) (ownerVal : owner.eval t i = factorPairName old w.val) :
    indexedOutput k (emittedCopyFamilyClocks k source banks oldWidth owner) t i =
      Input.ofList (putList (putList putGate) (emittedCopyFamilyRows s h rows w)) := by
  let n := nCopies s.chain w.val
  let p := emittedCopyPhysicalSlot s h rows w.val
  let count := emittedCopyCountQuery source owner
  let all := Query.arithAt .add count (smallQuery 1)
  have copyCount : count.eval t i = n := emittedCopyCountQuery_eval h old inj source t sourceExact w owner i ownerVal
  have allCount : all.eval t i = n+1 := by
    change count.eval t i + (smallQuery 1).eval t i = _
    rw [copyCount,smallQuery_eval]
  have head : (copyPhysicalQuery k banks oldWidth owner (smallQuery 0)).eval t i = (p 0).val :=
    emittedCopyPhysicalSlot_eval k s h rows order old inj banks oldWidth owner _ t i room bankExact
      oldWidthExact w 0 ownerVal (smallQuery_eval 0 t i)
  have first := encoderSlots_output k s h rows order old inj banks oldWidth owner (smallQuery 1) t i 1 0
    room bankExact oldWidthExact w ownerVal (smallQuery_eval 1 t i) (by omega) true
  have rest := encoderSlots_output k s h rows order old inj banks oldWidth owner count t i n 1
    room bankExact oldWidthExact w ownerVal copyCount (by omega) false
  have last := encoderSlots_output k s h rows order old inj banks oldWidth owner all t i (n+1) 0
    room bankExact oldWidthExact w ownerVal allCount (by omega) true
  rw [emittedCopyFamilyClocks,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
    indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,smallQuery_eval,head,first,rest,last,
    Input.append_ofList,Input.append_ofList,Input.append_ofList,Input.append_ofList,
    Input.append_ofList,Input.append_ofList]
  have one : List.finRange 1 = [0] := rfl
  simp only [emittedCopyFamilyRows,putList,encoderSlotPayload,ite_true,ite_false,Bool.false_eq_true,
    one,List.map_cons,List.map_nil,List.length_map,List.length_finRange,List.length_cons,
    List.length_nil,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,putGate,
    List.append_nil,List.append_assoc,p,n]
  rfl

/-- Remove the first unary field of a counted native row. -/
def stripCopyRowCount : Transducer := suffixSerializer (unary 0 1)

theorem stripCopyRowCount_output (n : ℕ) (tail : List Bool) :
    stripCopyRowCount.output (Input.ofList (putNat n ++ tail)) = Input.ofList tail := by
  refine suffixSerializer_output (unary 0 1) (putNat n) tail ?_
  dsimp only
  intro pos _
  let t := Input.ofList (putNat n ++ tail)
  let cap := (t.length+2)^3
  have wide : t.length+2 ≤ cap :=
    by simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ (3:ℕ))
  let positive : 0 < cap := by omega
  let regs : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  have tape : t = Input.ofList ([] ++ putNat n ++ tail) := rfl
  change (((unary (0 : Fin 4) 1).run positive t pos regs) 0).val = _
  simpa only [List.length_nil,Nat.zero_add] using
    (unary_correct t pos (by omega) regs 0 1 (by decide) [] tail n tape (by omega) rfl).1

def encoderFamilyRow (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) : List GateCode :=
  let p := emittedCopyPhysicalSlot s h rows w.val
  let head := (p 0).val
  if clock.val = 0 then [.H head]
  else if clock.val = 1 then
    [.fanout head ((List.finRange (nCopies s.chain w.val)).map (fun j => (p j.succ).val))]
  else (List.finRange (nCopies s.chain w.val+1)).map (fun j => GateCode.H (p j).val)

theorem encoderFamilyRow_length (clock : Fin 3) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Copied s.chain) : (encoderFamilyRow clock s h rows w).length =
      if clock.val = 2 then nCopies s.chain w.val+1 else 1 := by
  fin_cases clock <;> simp [encoderFamilyRow]

/-- A single family's gates, with the clock count omitted so disjoint
family payloads can be concatenated directly. -/
@[no_expose] def emittedCopyFamilyPayload (k : ℕ) (clock : Fin 3) (source banks : Transducer)
    (oldWidth owner : Query) : Transducer :=
  let copies := emittedCopyCountQuery source owner
  let head := copyPhysicalQuery k banks oldWidth owner (smallQuery 0)
  if clock.val = 0 then encoderSlotRecord k banks oldWidth owner (smallQuery 0) true
  else if clock.val = 1 then indexedJoin k (indexedUnaryValue k (smallQuery 4))
    (indexedJoin k (indexedUnaryValue k head) (encoderSlots k banks oldWidth owner copies 1 false))
  else indexedComp k stripCopyRowCount
    (encoderSlots k banks oldWidth owner (.arithAt .add copies (smallQuery 1)) 0 true)

set_option maxHeartbeats 420000 in
theorem emittedCopyFamilyPayload_output (k : ℕ) (clock : Fin 3) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (source banks : Transducer) (oldWidth owner : Query) (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (sourceExact : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))))
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Copied s.chain) (ownerVal : owner.eval t i = factorPairName old w.val) :
    indexedOutput k (emittedCopyFamilyPayload k clock source banks oldWidth owner) t i =
      Input.ofList ((encoderFamilyRow clock s h rows w).flatMap putGate) := by
  let n := nCopies s.chain w.val
  let p := emittedCopyPhysicalSlot s h rows w.val
  let copies := emittedCopyCountQuery source owner
  let all := Query.arithAt .add copies (smallQuery 1)
  have copyCount : copies.eval t i = n := emittedCopyCountQuery_eval h old inj source t sourceExact w owner i ownerVal
  have allCount : all.eval t i = n+1 := by
    change copies.eval t i + (smallQuery 1).eval t i = _
    rw [copyCount,smallQuery_eval]
  have atHead : (copyPhysicalQuery k banks oldWidth owner (smallQuery 0)).eval t i = (p 0).val :=
    emittedCopyPhysicalSlot_eval k s h rows order old inj banks oldWidth owner _ t i room bankExact
      oldWidthExact w 0 ownerVal (smallQuery_eval 0 t i)
  have targets := encoderSlots_output k s h rows order old inj banks oldWidth owner copies t i n 1
    room bankExact oldWidthExact w ownerVal copyCount (by omega) false
  have final := encoderSlots_output k s h rows order old inj banks oldWidth owner all t i (n+1) 0
    room bankExact oldWidthExact w ownerVal allCount (by omega) true
  fin_cases clock
  · rw [emittedCopyFamilyPayload,ite_eq_left rfl,encoderSlotRecord_output _ _ _ _ _ _ _ _ _ room atHead]
    simp [encoderFamilyRow,encoderSlotPayload,p]
  · rw [emittedCopyFamilyPayload,ite_eq_right (by decide),ite_eq_left rfl,
      indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
      indexedUnaryValue_output _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
      smallQuery_eval,atHead,targets,Input.append_ofList,Input.append_ofList]
    simp [encoderFamilyRow,putGate,p,n]
    rfl
  · rw [emittedCopyFamilyPayload,ite_eq_right (by decide),ite_eq_right (by decide),
      indexedComp_output _ _ _ _ _ room,final,putList,stripCopyRowCount_output]
    simp [encoderFamilyRow,encoderSlotPayload,List.flatMap_map,n]

end

end DepthReduction.Uniform.TerminalMergeReceiver
