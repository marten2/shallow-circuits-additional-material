module

public import DepthReduction.Uniform.ShorIntervalSource
public import DepthReduction.Uniform.ShorWideCorrectionTape
public import DepthReduction.Uniform.TerminalScatterEmitBank
public import DepthReduction.Uniform.ShorProductCandidateTape

/-! # Source-driven native literal scatter for the final interval tests -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode SerializedScan ShorUniform ShorProductCandidateTape ShorProductCoefficientStream
open ShorWideCorrectionTape TerminalSource TerminalScatterEmit
open DepthReduction.Exact

abbrev clauseRows (w : ℕ) := (w+1)*w
abbrev literalWires (w : ℕ) := clauseRows w*(w+1)
abbrev railWires (w : ℕ) := w+w+1

/-- Data and its complement occupy consecutive banks. The final rail
supplies the true literal for a don't-care digit. -/
def rails {w : ℕ} (x : Fin w → Bool) (u : Fin (railWires w)) : Bool :=
  if p : u.val < w then x ⟨u.val,p⟩
  else if n : u.val < w+w then !(x ⟨u.val-w,by omega⟩)
  else true

def literalRecord (w endpoint pivot digit : ℕ) : ℕ :=
  if digit = w then if endpoint.testBit pivot then railWires w else 0
  else if digit < pivot then railWires w
  else if pivot < digit ∧ endpoint.testBit digit = true then digit+1 else w+digit+1

theorem literalRecord_le (w endpoint pivot digit : ℕ) (bound : digit ≤ w) :
    literalRecord w endpoint pivot digit ≤ railWires w := by
  unfold literalRecord railWires
  split
  · split <;> omega
  · split
    · omega
    · split <;> omega

/-- The actual finite source chart. A zero record leaves its private
wire untouched, so a disabled pivot's enable slot remains zero. -/
def literalOrigin (src : Source) (u : Fin (literalWires src.paddedWidth)) :
    Option (Fin (railWires src.paddedWidth)) :=
  let w := src.paddedWidth
  let k := (u.val/(w+1))/w
  let p := (u.val/(w+1))%w
  let j := u.val%(w+1)
  let a := literalRecord w (k*src.modulus.toNat) p j
  if pos : 0 < a then some ⟨a-1,by
    have b := literalRecord_le w (k*src.modulus.toNat) p j
      (show j ≤ w from Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
    change a-1 < railWires w
    omega⟩ else none

private theorem literalOrigin_record (src : Source) (u : Fin (literalWires src.paddedWidth)) :
    (literalOrigin src u).elim 0 (fun i => i.val+1) =
      literalRecord src.paddedWidth ((u.val/(src.paddedWidth+1))/src.paddedWidth*src.modulus.toNat)
        ((u.val/(src.paddedWidth+1))%src.paddedWidth) (u.val%(src.paddedWidth+1)) := by
  unfold literalOrigin
  dsimp only
  split <;> simp <;> omega

private def wQuery : Query := .reindex paddedModulus.lengthQuery (smallConstant 0)
private def side : Query := .arithAt .add wQuery (smallConstant 1)
private def railSize : Query := .arithAt .add (.arithAt .add wQuery wQuery) (smallConstant 1)
private def clauseSize : Query := .arithAt .mul side wQuery
private def liveSize : Query := .arithAt .mul clauseSize side
private def width : Query := .arithAt .add railSize liveSize

private theorem wQuery_eval (src : Source) (i : ℕ) : wQuery.eval src.tape i = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),h]

private theorem side_eval (src : Source) (i : ℕ) : side.eval src.tape i = src.paddedWidth+1 := by
  change wQuery.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [wQuery_eval,smallConstant_eval _ _ _ (by decide)]

private theorem railSize_eval (src : Source) (i : ℕ) :
    railSize.eval src.tape i = railWires src.paddedWidth := by
  change wQuery.eval src.tape i+wQuery.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [wQuery_eval,smallConstant_eval _ _ _ (by decide)]

private theorem liveSize_eval (src : Source) (i : ℕ) : liveSize.eval src.tape i = literalWires src.paddedWidth := by
  change side.eval src.tape i*wQuery.eval src.tape i*side.eval src.tape i = _
  rw [side_eval,wQuery_eval]

private theorem width_eval (src : Source) :
    width.eval src.tape 0 = railWires src.paddedWidth+literalWires src.paddedWidth := by
  change railSize.eval src.tape 0+liveSize.eval src.tape 0 = _
  rw [railSize_eval,liveSize_eval]

private theorem paddedPositive (src : Source) : 0 < src.paddedWidth := by
  unfold Source.paddedWidth
  omega

private theorem positionFit (src : Source) :
    literalWires src.paddedWidth ≤ (src.tape.length+2)^6 := by
  let B := src.tape.length+2
  have len := src.tape_length
  have b2 : 2 ≤ B := by dsimp [B]; omega
  have small : src.paddedWidth+1 ≤ 2*B := by unfold Source.paddedWidth B; omega
  have hi : src.paddedWidth+1 ≤ B^2 := small.trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ b2)
  exact (Nat.mul_le_mul (Nat.mul_le_mul hi ((Nat.le_succ src.paddedWidth).trans hi)) hi).trans_eq (by ring)

private def index : Query := .counter ⟨0,5,.set 0 .position⟩
private def term : Query := .arithAt .div index side
private def multiple : Query := .arithAt .div term wQuery
private def pivot : Query := .arithAt .mod term wQuery
private def digit : Query := .arithAt .mod index side
private def factorBit : Query := .arithAt .mod (endpointAt multiple digit) (smallConstant 2)
private def enableBit : Query := .arithAt .mod (endpointAt multiple pivot) (smallConstant 2)
private def regular : Query := .arithAt .less digit wQuery
private def dontCare : Query := .arithAt .less digit pivot
private def positiveRail : Query := .arithAt .mul (.arithAt .less pivot digit) factorBit
private def positiveNumber : Query := .arithAt .add digit (smallConstant 1)
private def negativeNumber : Query := .arithAt .add positiveNumber wQuery

private def invert (q : Query) : Query := .arithAt .sub (smallConstant 1) q

private def literalField : Query :=
  let choice := Query.arithAt .add (.arithAt .mul positiveRail positiveNumber)
    (.arithAt .mul (invert positiveRail) negativeNumber)
  let data := Query.arithAt .add (.arithAt .mul dontCare railSize)
    (.arithAt .mul (invert dontCare) choice)
  .arithAt .add (.arithAt .mul regular data)
    (.arithAt .mul (invert regular) (.arithAt .mul enableBit railSize))

private theorem mod_two_toNat (n : ℕ) : n%2 = (n.testBit 0).toNat := by
  rw [Nat.testBit_zero]
  have h := Nat.mod_lt n (by decide : 0 < 2)
  by_cases one : n%2 = 1
  · simp [one]
  · simp [show n%2 = 0 by omega]

private theorem literalField_eval (src : Source) (u : ℕ) (hu : u < literalWires src.paddedWidth) :
    literalField.eval src.tape u =
      literalRecord src.paddedWidth ((u/(src.paddedWidth+1))/src.paddedWidth*src.modulus.toNat)
        ((u/(src.paddedWidth+1))%src.paddedWidth) (u%(src.paddedWidth+1)) := by
  let w := src.paddedWidth
  let k := (u/(w+1))/w
  let p := (u/(w+1))%w
  let j := u%(w+1)
  let e := k*src.modulus.toNat
  have idx : index.eval src.tape u = u := Nat.mod_eq_of_lt (hu.trans_le (positionFit src))
  have termEq : term.eval src.tape u = u/(w+1) := by
    change index.eval src.tape u / side.eval src.tape u = _
    rw [idx,side_eval]
  have kEq : multiple.eval src.tape u = k := by
    change term.eval src.tape u / wQuery.eval src.tape u = _
    rw [termEq,wQuery_eval]
  have pEq : pivot.eval src.tape u = p := by
    change term.eval src.tape u % wQuery.eval src.tape u = _
    rw [termEq,wQuery_eval]
  have jEq : digit.eval src.tape u = j := by
    change index.eval src.tape u % side.eval src.tape u = _
    rw [idx,side_eval]
  have jp : j < w+1 := Nat.mod_lt _ (by omega)
  have wp : 0 < w := paddedPositive src
  have pSmall : p < w := Nat.mod_lt _ wp
  have kSmall : k ≤ w := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul wp).mpr
    apply (Nat.div_lt_iff_lt_mul (show 0 < w+1 by omega)).mpr
    exact hu
  have bit (d : Query) (b : ℕ) (same : d.eval src.tape u = b) (small : b < w) :
      (Query.arithAt .mod (endpointAt multiple d) (smallConstant 2)).eval src.tape u =
        (e.testBit b).toNat := by
    change (endpointAt multiple d).eval src.tape u%(smallConstant 2).eval src.tape u = _
    rw [smallConstant_eval _ _ _ (by decide),mod_two_toNat,
      endpointAt_eval multiple d src u k b kEq same kSmall small]
  have enabled : enableBit.eval src.tape u = (e.testBit p).toNat := bit pivot p pEq pSmall
  have hc (a b : Query) (v z : ℕ) (hₐ : a.eval src.tape u = v) (hᵦ : b.eval src.tape u = z) :
      (Query.arithAt .less a b).eval src.tape u = if v < z then 1 else 0 := by
    change (if a.eval src.tape u < b.eval src.tape u then 1 else 0) = _
    rw [hₐ,hᵦ]
  have reg : regular.eval src.tape u = if j < w then 1 else 0 :=
    hc digit wQuery j w jEq (wQuery_eval src u)
  have free : dontCare.eval src.tape u = if j < p then 1 else 0 := hc digit pivot j p jEq pEq
  have active (small : j < w) : positiveRail.eval src.tape u =
      (if p < j then 1 else 0)*(e.testBit j).toNat := by
    change (Query.arithAt .less pivot digit).eval src.tape u*factorBit.eval src.tape u = _
    rw [hc pivot digit p j pEq jEq,show factorBit.eval src.tape u = _ from bit digit j jEq small]
  have inv (a : Query) : (invert a).eval src.tape u = 1-a.eval src.tape u := by
    change (smallConstant 1).eval src.tape u-a.eval src.tape u = _
    rw [smallConstant_eval _ _ _ (by decide)]
  have posNum : positiveNumber.eval src.tape u = j+1 := by
    change digit.eval src.tape u+(smallConstant 1).eval src.tape u = _
    rw [jEq,smallConstant_eval _ _ _ (by decide)]
  have negNum : negativeNumber.eval src.tape u = w+j+1 := by
    change positiveNumber.eval src.tape u+wQuery.eval src.tape u = _
    rw [posNum,wQuery_eval]
    omega
  change regular.eval src.tape u*
    (dontCare.eval src.tape u*railSize.eval src.tape u+
      (invert dontCare).eval src.tape u*
      (positiveRail.eval src.tape u*positiveNumber.eval src.tape u+
        (invert positiveRail).eval src.tape u*negativeNumber.eval src.tape u))+
    (invert regular).eval src.tape u*(enableBit.eval src.tape u*railSize.eval src.tape u) =
      literalRecord w e p j
  rw [inv,inv,inv,reg,free,enabled,railSize_eval,posNum,negNum]
  by_cases last : j = w
  · have full : ¬ j < w := by omega
    simp only [full,ite_false,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add,literalRecord,
      ite_eq_left last]
    cases e.testBit p <;> simp <;> rfl
  · have small : j < w := by omega
    rw [active small]
    by_cases beforePivot : j < p
    · simp [literalRecord,last,small,beforePivot]
      rfl
    · by_cases afterPivot : p < j <;> cases data : e.testBit j <;>
        simp [literalRecord,last,small,beforePivot,afterPivot,data]

/-- Regenerate all unary source records on demand, rather than keeping
the literal incidence matrix in workspace or taking it as advice. -/
@[no_expose] def literalOriginTape : Transducer :=
  (emitUnary railSize).append ((emitUnary liveSize).append (unaryBank liveSize literalField))

theorem literalOriginTape_output (src : Source) :
    literalOriginTape.output src.tape =
      originTape (railWires src.paddedWidth) (originRecords (literalOrigin src)) := by
  have len : (originRecords (literalOrigin src)).length = literalWires src.paddedWidth := by
    simp [originRecords]
  have scalar :
      (List.range (literalWires src.paddedWidth)).map (literalField.eval src.tape) =
        originRecords (literalOrigin src) := by
    apply List.ext_getElem (by simp [len])
    intro j hleft hright
    have hj : j < literalWires src.paddedWidth := by simpa using hleft
    simp only [List.getElem_map,List.getElem_range,originRecords,List.getElem_ofFn]
    rw [literalOrigin_record,literalField_eval src j hj]
  rw [literalOriginTape,Transducer.append_output,Transducer.append_output,emitUnary_output,
    emitUnary_output,unaryBank_output,railSize_eval,liveSize_eval,Input.append_ofList,Input.append_ofList]
  simp only [originTape,putList,len]
  rw [← scalar,List.flatMap_map]

/-- A native fanout clock with exactly the inferred literal origin map. -/
@[no_expose] def emitIntervalLiterals : Transducer :=
  (emitUnary width).append ((emitUnary (smallConstant 1)).append (rowSerializer.comp literalOriginTape))

def literalLayer (src : Source) : Layer (Fin (railWires src.paddedWidth+literalWires src.paddedWidth)) :=
  (generatedLayer (literalOrigin src)).rename finSumFinEquiv.toEmbedding

theorem emitIntervalLiterals_output (src : Source) :
    emitIntervalLiterals.output src.tape = Input.ofList (encode [literalLayer src]).bits := by
  rw [emitIntervalLiterals,Transducer.append_output,Transducer.append_output,emitUnary_output,
    emitUnary_output,Transducer.comp_output,literalOriginTape_output,rowSerializer_output,
    Input.append_ofList,Input.append_ofList,width_eval,smallConstant_eval _ _ _ (by decide),
    scatterRows_eq_boundary]
  simp only [CircuitCode.bits,encode,List.map_cons,List.map_nil,putList,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show (literalLayer src).gates.map GateCode.encode =
    TerminalCompose.scatterRow (railWires src.paddedWidth) (originRecords (literalOrigin src))
      from TerminalCompose.scatterRow_encode (literalOrigin src)]

theorem emitIntervalLiterals_roundtrip (src : Source) :
    let W := railWires src.paddedWidth+literalWires src.paddedWidth
    read (emitIntervalLiterals.output src.tape).toList = some ⟨W,[literalLayer src]⟩ ∧
    ∀ ψ : Ket (Fin (railWires src.paddedWidth) ⊕ Fin (literalWires src.paddedWidth)),
      run [literalLayer src] (relabel finSumFinEquiv ψ) =
        relabel finSumFinEquiv (run [Scatter.layer (literalOrigin src)] ψ) := by
  refine ⟨?_,fun ψ => ?_⟩
  · rw [emitIntervalLiterals_output,Input.toList_ofList,read_encode_bits]
  · rw [literalLayer,← List.map_singleton,rename_run,generatedLayer_action]

theorem emitIntervalLiterals_workspace : ∃ C, ∀ n,
    emitIntervalLiterals.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitIntervalLiterals.workspaceBits_le⟩

/-- The emitted literal clock is its own inverse on the full physical
space, so it can be replayed after consuming the literals. -/
theorem literalLayer_twice (src : Source)
    (ψ : Ket (Fin (railWires src.paddedWidth) ⊕ Fin (literalWires src.paddedWidth))) :
    run [literalLayer src,literalLayer src] (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv ψ := by
  have action := (emitIntervalLiterals_roundtrip src).2
  change run [literalLayer src] (run [literalLayer src] (relabel finSumFinEquiv ψ)) = _
  rw [action ψ,action]
  congr 1
  funext v
  simp only [run_singleton,Scatter.layer_act,Scatter.copy_twice]

/-- Each literal row is a contiguous run of data factors followed by
its enable factor. Endpoints and pivots are both in increasing order. -/
def literalSlot (w : ℕ) (k : Fin (w+1)) (p : Fin w) (j : Fin (w+1)) :
    Fin (literalWires w) := finProdFinEquiv (finProdFinEquiv (k,p),j)

def loadedLiteral (src : Source) (x : Fin src.paddedWidth → Bool)
    (i : Fin (literalWires src.paddedWidth)) : Bool :=
  ((literalOrigin src i).map (rails x)).getD false

theorem copyWord_lit (src : Source) (x : Fin src.paddedWidth → Bool)
    (i : Fin (literalWires src.paddedWidth)) :
    Scatter.copyWord (literalOrigin src) (Sum.elim (rails x) (fun _ => false)) (.inr i) =
      loadedLiteral src x i := by
  simp [Scatter.copyWord,loadedLiteral,Function.comp_def]

private theorem rails_positive {w : ℕ} (x : Fin w → Bool) (j : Fin w) :
    rails x ⟨j.val,by change j.val < w+w+1; have := j.isLt; omega⟩ = x j := by simp [rails,j.isLt]

private theorem rails_negative {w : ℕ} (x : Fin w → Bool) (j : Fin w) :
    rails x ⟨w+j.val,by change w+j.val < w+w+1; have := j.isLt; omega⟩ = !(x j) := by
  simp [rails, show ¬ w+j.val < w by omega, show w+j.val < w+w by have := j.isLt; omega]

private theorem rails_one {w : ℕ} (x : Fin w → Bool) :
    rails x ⟨w+w,by change w+w < w+w+1; omega⟩ = true := by simp [rails,show ¬ w+w < w by omega]

private theorem loaded_of_record (src : Source) (x : Fin src.paddedWidth → Bool)
    (i : Fin (literalWires src.paddedWidth)) (j : Fin (railWires src.paddedWidth))
    (value : (literalOrigin src i).elim 0 (fun a => a.val+1) = j.val+1) :
    loadedLiteral src x i = rails x j := by
  unfold loadedLiteral
  cases same : literalOrigin src i with
  | none => rw [same] at value; simp at value
  | some a =>
    rw [same] at value
    have eq : a = j := Fin.ext (by simpa using Nat.add_right_cancel value)
    subst a
    simp

private theorem loaded_zero (src : Source) (x : Fin src.paddedWidth → Bool)
    (i : Fin (literalWires src.paddedWidth))
    (value : (literalOrigin src i).elim 0 (fun a => a.val+1) = 0) :
    loadedLiteral src x i = false := by
  unfold loadedLiteral
  cases same : literalOrigin src i with
  | none => rfl
  | some a => simp [same] at value

private theorem slotRecord (src : Source) (k : Fin (src.paddedWidth+1)) (p : Fin src.paddedWidth)
    (j : Fin (src.paddedWidth+1)) :
    (literalOrigin src (literalSlot src.paddedWidth k p j)).elim 0 (fun a => a.val+1) =
      literalRecord src.paddedWidth (k.val*src.modulus.toNat) p.val j.val := by
  rw [literalOrigin_record]
  let w := src.paddedWidth
  let u := literalSlot w k p j
  have val : u.val = j.val+(w+1)*(p.val+w*k.val) := rfl
  have a : u.val/(w+1) = p.val+w*k.val := by
    rw [val,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have d : u.val%(w+1) = j.val := by
    rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have b : (p.val+w*k.val)/w = k.val := by
    rw [Nat.add_mul_div_left _ _ (paddedPositive src),Nat.div_eq_of_lt p.isLt,Nat.zero_add]
  have c : (p.val+w*k.val)%w = p.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.isLt]
  change literalRecord w ((u.val/(w+1))/w*src.modulus.toNat) ((u.val/(w+1))%w) (u.val%(w+1)) = _
  rw [a,b,c,d]

/-- Every loaded factor is the exact positive, negative, free, or
enable literal of this endpoint and pivot. -/
theorem loadedLiteral_slot (src : Source) (x : Fin src.paddedWidth → Bool)
    (k : Fin (src.paddedWidth+1)) (p : Fin src.paddedWidth) (j : Fin (src.paddedWidth+1)) :
    let w := src.paddedWidth
    let e := k.val*src.modulus.toNat
    loadedLiteral src x (literalSlot w k p j) =
      if h : j.val < w then
        if j.val < p.val then true else if j.val = p.val then !(x ⟨j.val,h⟩)
        else decide (x ⟨j.val,h⟩ = e.testBit j.val)
      else e.testBit p.val := by
  let w := src.paddedWidth
  let e := k.val*src.modulus.toNat
  let u := literalSlot w k p j
  have recordInfo := slotRecord src k p j
  change (literalOrigin src u).elim 0 (fun a => a.val+1) = literalRecord w e p.val j.val at recordInfo
  change loadedLiteral src x u = _
  have const_1 (active : literalRecord w e p.val j.val = railWires w) :
      loadedLiteral src x u = true :=
    (loaded_of_record src x u ⟨w+w,by change w+w < w+w+1; omega⟩ (recordInfo.trans active)).trans (rails_one x)
  by_cases below : j.val < w
  · let d : Fin w := ⟨j.val,below⟩
    have after : j.val ≠ w := below.ne
    rw [dite_eq_left below]
    by_cases free : j.val < p.val
    · rw [ite_eq_left free]
      exact const_1 (by simp [literalRecord,after,free])
    rw [ite_eq_right free]
    have neg (negCase : ¬ (p.val < j.val ∧ e.testBit j.val = true)) :
        loadedLiteral src x u = !(x d) := by
      have number : literalRecord w e p.val j.val = w+j.val+1 := by
        simp [literalRecord,after,free,negCase]
      exact (loaded_of_record src x u ⟨w+j.val,by change w+j.val < w+w+1; omega⟩ (recordInfo.trans number)).trans (rails_negative x d)
    by_cases same : j.val = p.val
    · rw [ite_eq_left same]
      exact neg (fun h => by omega)
    rw [ite_eq_right same]
    have above : p.val < j.val := by omega
    cases bit : e.testBit j.val
    · rw [neg (by simp [bit])]
      cases x d <;> rfl
    · have number : literalRecord w e p.val j.val = j.val+1 := by
        simp [literalRecord,after,free,above,bit]
      rw [(loaded_of_record src x u ⟨j.val,by change j.val < w+w+1; omega⟩ (recordInfo.trans number)).trans (rails_positive x d)]
      cases x d <;> rfl
  · rw [dite_eq_right below]
    have last : j.val = w := by have := j.isLt; omega
    cases b : e.testBit p.val
    · exact loaded_zero src x u (recordInfo.trans (by simp [literalRecord,last,b]))
    · exact const_1 (by simp [literalRecord,last,b])

/-- An all-ones query on the loaded row reads precisely the comparison
clause, including the enable test at the final slot. -/
theorem loadedLiteral_all_iff (src : Source) (x : Fin src.paddedWidth → Bool)
    (k : Fin (src.paddedWidth+1)) (p : Fin src.paddedWidth) :
    (∀ j, loadedLiteral src x (literalSlot src.paddedWidth k p j) = true) ↔
      Clause (k.val*src.modulus.toNat) src.paddedWidth ⟨p.val,p.isLt.trans (Nat.lt_succ_self _)⟩ x := by
  let w := src.paddedWidth
  let e := k.val*src.modulus.toNat
  change (∀ j, loadedLiteral src x (literalSlot w k p j) = true) ↔
    e.testBit p.val = true ∧ (∀ d : Fin w, d.val = p.val → x d = false) ∧
      (∀ d : Fin w, p.val < d.val → x d = e.testBit d.val)
  constructor
  · intro all
    have active := all ⟨w,Nat.lt_succ_self w⟩
    rw [loadedLiteral_slot] at active
    have last : ¬ w < src.paddedWidth := Nat.lt_irrefl _
    simp only [dite_eq_right last] at active
    refine ⟨active,?_ ,?_⟩
    · intro d dp
      have same : d = p := Fin.ext dp
      subst d
      let j : Fin (w+1) := ⟨p.val,p.isLt.trans (Nat.lt_succ_self _)⟩
      have q := all j
      rw [loadedLiteral_slot] at q
      simpa [j,p.isLt] using q
    · intro d pd
      let j : Fin (w+1) := ⟨d.val,d.isLt.trans (Nat.lt_succ_self _)⟩
      have q := all j
      rw [loadedLiteral_slot] at q
      have inside : d.val < src.paddedWidth := d.isLt
      change (if h : d.val < src.paddedWidth then
        if d.val < p.val then true else if d.val = p.val then !(x ⟨d.val,h⟩)
        else decide (x ⟨d.val,h⟩ = e.testBit d.val) else e.testBit p.val) = true at q
      rw [dite_eq_left inside,ite_eq_right (show ¬ d.val < p.val by omega),
        ite_eq_right (show d.val ≠ p.val by omega),decide_eq_true_eq] at q
      exact q
  · rintro ⟨enabled,zero,higher⟩ j
    rw [loadedLiteral_slot]
    by_cases inside : j.val < w
    · rw [dite_eq_left inside]
      by_cases free : j.val < p.val
      · simp [free]
      rw [ite_eq_right free]
      by_cases same : j.val = p.val
      · rw [ite_eq_left same,zero ⟨j.val,inside⟩ same]
        rfl
      · rw [ite_eq_right same,decide_eq_true_eq]
        exact higher ⟨j.val,inside⟩ (by change p.val < j.val; omega)
    · rw [dite_eq_right inside]
      exact enabled

end DepthReduction.Uniform.ShorIntervalSource
