module

public import DepthReduction.Uniform.ShorProductCandidateTape
public import DepthReduction.Uniform.ShorWeightedCopy
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Row broadcast for the final Shor correction

One flag is stored at the first wire of each incidence row. The
remaining row entries are private copies. The width field includes the
occurrence bank and the parity targets, which this clock leaves idle.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorFlagBroadcast

open Circuit CircuitCode ShorUniform ShorWeightedCopy
open ShorWideCorrectionTape ShorProductCoefficientStream ShorProductCandidateTape

abbrev width (p : ℕ) : ℕ := p*p+p*p+p

def records (p : ℕ) : List WeightRecord :=
  (List.range p).map fun i => ⟨i*p,i*p+1,p-1⟩

private def cols : Query := .arithAt .add (.reindex paddedModulus.lengthQuery (smallConstant 0)) (smallConstant 1)
private def twiceSquare : Query := .arithAt .mul (smallConstant 2) (.arithAt .mul cols cols)
private def totalWidth : Query := .arithAt .add twiceSquare cols
private def fields : Query := .arithAt .mul (smallConstant 3) cols

private def position : Query := .counter ⟨0, 2, .set 0 .position⟩
private def fieldKind : Query := .arithAt .mod position (smallConstant 3)
private def row : Query := .arithAt .div position (smallConstant 3)
private def base : Query := .arithAt .mul row cols
private def isSource : Query := .arithAt .less fieldKind (smallConstant 1)
private def isTarget : Query := .arithAt .sub (.arithAt .less fieldKind (smallConstant 2)) isSource
private def isWeight : Query := .arithAt .sub (smallConstant 1) (.arithAt .less fieldKind (smallConstant 2))
private def field : Query := .arithAt .add (.arithAt .mul isSource base)
  (.arithAt .add (.arithAt .mul isTarget (.arithAt .add base (smallConstant 1)))
    (.arithAt .mul isWeight (.arithAt .sub cols (smallConstant 1))))

private theorem cols_eval (src : Source) (i : ℕ) :
    cols.eval src.tape i = src.paddedWidth+1 := by
  have len := congrArg Input.length (paddedModulus_output src)
  rw [ShorRemainderRows.wordInput_length, List.length_nil, Nat.add_zero] at len
  change paddedModulus.lengthQuery.eval src.tape 0 = src.paddedWidth at len
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) +
    (smallConstant 1).eval src.tape i = _
  rw [smallConstant_eval _ _ _ (by decide), smallConstant_eval _ _ _ (by decide), len]

private theorem field_eval (src : Source) (j : ℕ) (hj : j < 3*(src.paddedWidth+1)) :
    field.eval src.tape j =
      if j%3 = 0 then (j/3)*(src.paddedWidth+1)
      else if j%3 = 1 then (j/3)*(src.paddedWidth+1)+1
      else src.paddedWidth := by
  have tape := src.tape_length
  have pos : position.eval src.tape j = j := by
    change j % (src.tape.length+2)^3 = j
    apply Nat.mod_eq_of_lt
    have sz : src.paddedWidth+1 ≤ 2*src.tape.length+2 := by unfold Source.paddedWidth; omega
    have cube : 6*(src.tape.length+2) ≤ (src.tape.length+2)^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (show 6 ≤ (src.tape.length+2)^2 by nlinarith)
    omega
  simp only [field, isSource, isTarget, isWeight, row, fieldKind, base, Query.eval, Arith.eval,
    pos, cols_eval, smallConstant_eval _ _ _ (by decide : 1 < 32),
    smallConstant_eval _ _ _ (by decide : 2 < 32), smallConstant_eval _ _ _ (by decide : 3 < 32)]
  change (if j%3 < 1 then 1 else 0)*(j/3*(src.paddedWidth+1)) +
    (((if j%3 < 2 then 1 else 0) - (if j%3 < 1 then 1 else 0))*(j/3*(src.paddedWidth+1)+1) +
    (1 - (if j%3 < 2 then 1 else 0))*(src.paddedWidth+1-1)) = _
  have lt := Nat.mod_lt j (by decide : 0 < 3)
  rcases (show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega) with h | h | h <;> simp [h]

private theorem triples (p n : ℕ) :
    (List.range (3*n)).flatMap (fun j => putNat
      (if j%3 = 0 then (j/3)*p else if j%3 = 1 then (j/3)*p+1 else p-1)) =
      (List.range n).flatMap (fun i => (WeightRecord.mk (i*p) (i*p+1) (p-1)).bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih]
    conv_rhs => rw [List.range_succ, List.flatMap_append]
    congr 1
    have h1 : ((3*n+1)/3) = n := by omega
    have m1 : (3*n+1)%3 = 1 := by omega
    have m2 : (3*n+2)%3 = 2 := by omega
    simp [show List.range 3 = [0,1,2] from rfl, h1,m1,m2,
      WeightRecord.bits,record,List.append_assoc]

private def recordTape : Transducer :=
  (ShorWideCorrectionTape.emitUnary totalWidth).append ((ShorWideCorrectionTape.emitUnary cols).append (unaryBank fields field))

private theorem recordTape_output (src : Source) :
    let p := src.paddedWidth+1
    recordTape.output src.tape = Input.ofList (layerRecord (width p) (records p)) := by
  let p := src.paddedWidth+1
  have w : totalWidth.eval src.tape 0 = width p := by
    change (smallConstant 2).eval src.tape 0 * (cols.eval src.tape 0 * cols.eval src.tape 0) +
      cols.eval src.tape 0 = _
    rw [smallConstant_eval _ _ _ (by decide), cols_eval]
    simp [width, p, two_mul]
  have k : fields.eval src.tape 0 = 3*p := by
    change (smallConstant 3).eval src.tape 0 * cols.eval src.tape 0 = _
    rw [smallConstant_eval _ _ _ (by decide), cols_eval]
  have rows : (List.range (3*p)).flatMap (fun i => putNat (field.eval src.tape i)) =
      (records p).flatMap WeightRecord.bits := by
    unfold records
    rw [List.flatMap_map, ← triples]
    apply List.flatMap_congr
    intro i hi
    rw [field_eval src i (List.mem_range.mp hi)]
    rfl
  rw [recordTape, Transducer.append_output, Transducer.append_output, emitUnary_output,
    emitUnary_output, unaryBank_output, w, k, cols_eval, rows]
  simp [layerRecord, putList, records, p, Input.append_ofList]

/-- A fixed native emitter on the original supplied-square tape. -/
@[no_expose] def emitBroadcast : Transducer := emitLayer.comp recordTape

theorem emitBroadcast_output (src : Source) :
    let p := src.paddedWidth+1
    emitBroadcast.output src.tape = Input.ofList (layerCode (width p) (records p)).bits := by
  rw [emitBroadcast, Transducer.comp_output, recordTape_output]
  have h := congrArg Input.ofList (emitLayer_compute (width (src.paddedWidth+1)) (records (src.paddedWidth+1)))
  simpa only [Transducer.compute, Input.ofList_toList] using h

theorem emitBroadcast_workspace :
    ∃ C, ∀ n, emitBroadcast.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitBroadcast.workspaceBits_le⟩

private theorem rowEnd (p : ℕ) (i : Fin p) : i.val*p+1+(p-1) ≤ p*p := by
  have pp : 0 < p := Nat.zero_lt_of_lt i.isLt
  have le : (i.val+1)*p ≤ p*p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at le
  omega

def sourceWire (p : ℕ) (i : Fin p) : Fin (width p) :=
  ⟨i.val*p, (by have h := rowEnd p i; unfold width; omega)⟩

private noncomputable def gate (p : ℕ) (i : Fin p) : Gate (Fin (width p)) :=
  .fanout (sourceWire p i) (targetSet (width p) (i.val*p+1) (p-1))
    (by simp [targetSet, sourceWire])

private theorem support_row (p : ℕ) (i : Fin p) (j : Fin (width p))
    (on : j ∈ (gate p i).support) : i.val*p ≤ j.val ∧ j.val < (i.val+1)*p := by
  have pp : 0 < p := Nat.zero_lt_of_lt i.isLt
  rw [gate, Gate.support, Finset.mem_insert, targetSet, Finset.mem_filter] at on
  rw [Nat.add_mul, Nat.one_mul]
  rcases on with on | ⟨_,lo,hi⟩
  · subst j
    exact ⟨le_rfl, by simp [sourceWire, pp]⟩
  · omega

private theorem gate_disjoint (p : ℕ) {i j : Fin p} (hne : i ≠ j) :
    Disjoint (gate p i).support (gate p j).support := by
  classical
  rw [Finset.disjoint_left]
  intro x hi hj
  obtain ⟨loI, hiI⟩ := support_row p i x hi
  obtain ⟨loJ, hiJ⟩ := support_row p j x hj
  rcases lt_trichotomy i.val j.val with a | a | a
  · have after : (i.val+1)*p ≤ j.val*p := Nat.mul_le_mul_right p a
    omega
  · exact hne (Fin.ext a)
  · have after : (j.val+1)*p ≤ i.val*p := Nat.mul_le_mul_right p a
    omega

/-- A single native fanout layer on precisely the parity-gather layout. -/
@[no_expose] noncomputable def nativeClock (p : ℕ) : Layer (Fin (width p)) :=
  ⟨(List.finRange p).map (gate p),
    List.Pairwise.map (gate p) (fun _ _ h => gate_disjoint p h) (List.nodup_finRange p)⟩

private theorem map_range_val (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [List.getElem_range]

/-- The emitted gate code validates as one disjoint native clock. -/
theorem broadcast_decode (p : ℕ) :
    (layerCode (width p) (records p)).decode = some [nativeClock p] := by
  classical
  have decodeRow (i : Fin p) :
      GateCode.decode (width p) (gateCode (i.val*p) (i.val*p+1) (p-1)) = some (gate p i) :=
    gateCode_decode (sourceWire p i) _ _ (by simp [sourceWire])
      ((rowEnd p i).trans (by unfold width; omega))
  have clocks (is : List (Fin p)) :
      ((is.map (fun i => gateCode (i.val*p) (i.val*p+1) (p-1))).mapM (GateCode.decode (width p))) =
        some (is.map (gate p)) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [decodeRow i, ih]
  have decoded : ((records p).map WeightRecord.gate).mapM (GateCode.decode (width p)) =
      some (nativeClock p).gates := by
    rw [records, ← map_range_val, List.map_map, List.map_map]
    exact clocks _
  have disjoint := (nativeClock p).disjoint
  have single : decodeClock (width p) ((records p).map WeightRecord.gate) = some (nativeClock p) := by
    unfold decodeClock
    rw [decoded]
    change (if h : _ then some (Layer.mk (nativeClock p).gates h) else none) = _
    rw [dite_eq_left disjoint]
  change [((records p).map WeightRecord.gate)].mapM (decodeClock (width p)) = _
  simp [single]

theorem emitBroadcast_read (src : Source) :
    let p := src.paddedWidth+1
    CircuitCode.read ((emitBroadcast.output src.tape).toList) = some ⟨width p,[nativeClock p]⟩ := by
  rw [emitBroadcast_output, Input.toList_ofList]
  unfold CircuitCode.read
  rw [parse_bits]
  let p := src.paddedWidth+1
  change ((layerCode (width p) (records p)).decode.bind
    (fun s => some (⟨width p,s⟩ : Σ w, Program (Fin w)))) = _
  rw [broadcast_decode]
  rfl

private theorem rowFloor (p : ℕ) (i : Fin p) (j : ℕ) :
    i.val*p+1 ≤ j ∧ j < i.val*p+1+(p-1) ↔ j/p = i.val ∧ j%p ≠ 0 := by
  have pp : 0 < p := Nat.zero_lt_of_lt i.isLt
  have expand := Nat.mod_add_div j p
  have rem := Nat.mod_lt j pp
  constructor
  · rintro ⟨lo,hi⟩
    have a : i.val ≤ j/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
    have b : j/p < i.val+1 := (Nat.div_lt_iff_lt_mul pp).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have eq : j/p = i.val := by omega
    rw [eq, Nat.mul_comm p i.val] at expand
    exact ⟨eq,by omega⟩
  · rintro ⟨eq,nz⟩
    rw [eq, Nat.mul_comm p i.val] at expand
    omega

/-- The full word update retains every row head and all external wires.
For each interior row position, it XORs the head of that row. -/
def broadcastWord (p : ℕ) (x : Fin (width p) → Bool) (j : Fin (width p)) : Bool :=
  if h : j.val/p < p ∧ j.val%p ≠ 0 then xor (x j) (x (sourceWire p ⟨j.val/p,h.1⟩)) else x j

private def activeWord (p : ℕ) (is : List (Fin p)) (x : Fin (width p) → Bool)
    (j : Fin (width p)) : Bool :=
  if j.val/p ∈ is.map Fin.val then broadcastWord p x j else x j

private theorem atHead (p : ℕ) (i : Fin p) (x : Fin (width p) → Bool) :
    broadcastWord p x (sourceWire p i) = x (sourceWire p i) := by
  simp [broadcastWord, sourceWire, Nat.mul_mod_left]

private theorem gateAction (p : ℕ) (i : Fin p) (ψ : Ket (Fin (width p))) :
    (gate p i).act ψ = ψ ∘ activeWord p [i] := by
  funext x
  change ψ (flipTargets (sourceWire p i) (targetSet (width p) (i.val*p+1) (p-1)) x) = _
  apply congrArg ψ
  funext j
  have test := rowFloor p i j.val
  simp only [activeWord, List.map_cons, List.map_nil, List.mem_singleton, broadcastWord,
    flipTargets, targetSet, Finset.mem_filter, Finset.mem_univ, true_and,
    test]
  by_cases eq : j.val/p = i.val
  · by_cases nonzero : j.val%p ≠ 0
    · simp [eq,i.isLt,nonzero,sourceWire]
    · simp [eq,i.isLt,nonzero]
  · simp [eq]

private theorem wordCompose (p : ℕ) (i : Fin p) (is : List (Fin p)) (fresh : i ∉ is)
    (x : Fin (width p) → Bool) :
    activeWord p [i] (activeWord p is x) = activeWord p (i::is) x := by
  funext j
  unfold activeWord
  simp only [List.map_cons, List.map_nil, List.mem_cons]
  by_cases eq : j.val/p = i.val
  · have out : j.val/p ∉ is.map Fin.val := by
      simp only [eq, List.mem_map, Fin.val_inj, exists_eq_right, fresh, not_false_eq_true]
    have unchanged : activeWord p is x j = x j := by simp [activeWord, out]
    simp only [eq,true_or,ite_true]
    unfold broadcastWord
    split
    · rename_i active
      let k : Fin p := ⟨j.val/p,active.1⟩
      change xor (activeWord p is x j) (activeWord p is x (sourceWire p k)) = _
      have head : activeWord p is x (sourceWire p k) = x (sourceWire p k) := by
        simp [activeWord, atHead]
      rw [unchanged,head]
    · exact unchanged
  · simp [eq]

private theorem broadcastSweep (p : ℕ) (is : List (Fin p)) (nodup : is.Nodup)
    (ψ : Ket (Fin (width p))) :
    sweep (is.map (gate p)) ψ = ψ ∘ activeWord p is := by
  induction is generalizing ψ with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons, sweep_cons, ih rest, gateAction]
    funext x
    exact congrArg ψ (wordCompose p i is fresh x)

theorem broadcast_action (p : ℕ) (ψ : Ket (Fin (width p))) :
    run [nativeClock p] ψ = ψ ∘ broadcastWord p := by
  rw [run_singleton]
  change sweep ((List.finRange p).map (gate p)) ψ = _
  rw [broadcastSweep _ _ (List.nodup_finRange p)]
  funext x
  apply congrArg ψ
  funext j
  have values := map_range_val p
  simp only [activeWord, values, List.mem_range, broadcastWord]
  by_cases h : j.val/p < p <;> simp [h]

end DepthReduction.Uniform.ShorFlagBroadcast
