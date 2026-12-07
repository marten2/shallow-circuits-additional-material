module

public import DepthReduction.Uniform.ShorManySumRadixFlagTranslation

/-! # Source-generated physical ports for every signed translation row -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagPortEmit

open CircuitCode ShorUniform ShorManySum
open ShorManySumRadixScatter (rows)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorManySumRadixFlagScatter (probes sites controls copies probeCount_eval probeCount siteCount_eval siteCount
  controlCount_eval controlCount copyCount_eval copyCount)
open ShorManySumRadixFlagPrefix (onlineWidth)
open ShorManySumRadixFlagConstants
open ShorManySumRadixFlagTranslation
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize ShorProductCoefficientStream

set_option backward.isDefEq.respectTransparency false

abbrev slots (u : ℕ) := probes u+2
abbrev count (u : ℕ) := rowSites u*slots u

def chart (u : ℕ) : Rows u × Fin (slots u) ≃ Fin (count u) :=
  (Equiv.prodCongr (rowChart u) (Equiv.refl _)).trans finProdFinEquiv

theorem chart_val (u : ℕ) (b : Rows u) (i : Fin (slots u)) :
    (chart u (b,i)).val = slots u*(rowChart u b).val+i.val := by
  change i.val+slots u*(rowChart u b).val = _
  rw [Nat.add_comm]

/-- Every row uses two controls followed by all padded digits. Only its
active prefix is part of the unpadded addition. -/
def wire (u : ℕ) (b : Rows u) (i : Fin (slots u)) : ℕ :=
  if i.val < 2 then controls u+2*(rowChart u b).val+i.val
  else onlineWidth u+(b.1.1.val*probes u+b.1.2.val)*sites u+b.2.val*probes u+(i.val-2)

theorem wire_control (u : ℕ) (b : Rows u) (c : Exact.DoubleControlledAddition.Controls) :
    wire u b ⟨(controlSlot c).val,(controlSlot c).isLt.trans_le (Nat.le_add_left _ _)⟩ =
      (controlWire u b c).val := by
  rw [wire,ite_eq_left (controlSlot c).isLt,controlWire_val]

theorem wire_seed (u : ℕ) (b : Rows u) (j : Fin (b.1.2.val+1)) :
    wire u b ⟨j.val+2,by change j.val+2 < probes u+2; have := b.1.2.isLt; have := j.isLt; omega⟩ =
      (seedWire u b j).val := by
  rw [wire,ite_eq_right (by change ¬j.val+2 < 2; omega),seedWire_val,seedCoord_val]
  change onlineWidth u+_+_+(j.val+2-2) = _
  omega

private abbrev N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def side (s : Bool) := a .add (sourceArity s) (N 1)
private def pitch (s : Bool) := a .add (probeCount s) (N 2)
private def cells (s : Bool) := a .mul (rowCount s) (pitch s)
private def pos (s : Bool) := positionQuery (cells s).outputDegree
private def rr (s : Bool) := a .div (pos s) (pitch s)
private def ss (s : Bool) := a .mod (pos s) (pitch s)

@[no_expose] def wireQuery (s : Bool) : Query :=
  let short := a .less (ss s) (N 2)
  let ctrl := a .add (a .add (controlCount s) (a .mul (N 2) (rr s))) (ss s)
  let block := a .mul (a .div (rr s) (side s)) (siteCount s)
  let row := a .mul (a .mod (rr s) (side s)) (probeCount s)
  let seed := a .add (a .add (a .add (controlCount s) (copyCount s)) block)
    (a .add row (a .sub (ss s) (N 2)))
  a .add (a .mul short ctrl) (a .mul (a .sub (N 1) short) seed)

private theorem pitch_eval (s : Bool) (src : Source) (i : ℕ) :
    (pitch s).eval src.tape i = slots (arity (rows s src)) := by
  simp only [pitch,a,Query.eval,Arith.eval,N,smallQuery_eval,probeCount_eval]

private theorem cells_eval (s : Bool) (src : Source) (i : ℕ) :
    (cells s).eval src.tape i = count (arity (rows s src)) := by
  simp only [cells,a,Query.eval,Arith.eval,rowCount_eval,pitch_eval]

theorem wireQuery_eval (s : Bool) (src : Source) (b : Rows (arity (rows s src)))
    (i : Fin (slots (arity (rows s src)))) :
    (wireQuery s).eval src.tape (chart _ (b,i)).val = wire (arity (rows s src)) b i := by
  let u := arity (rows s src)
  let t := src.tape
  let q := (chart u (b,i)).val
  have fit : q < (t.length+2)^(cells s).outputDegree :=
    (chart u (b,i)).isLt.trans (cells_eval s src 0 ▸ (cells s).eval_lt t 0)
  have f : (pos s).eval t q = q := positionQuery_eval _ _ _ fit
  have qVal : q = slots u*(rowChart u b).val+i.val := chart_val u b i
  have posSlot : 0 < slots u := by change 0 < probes u+2; omega
  have rrVal : (rr s).eval t q = (rowChart u b).val := by
    change (pos s).eval t q / (pitch s).eval t q = _
    rw [f,show (pitch s).eval t q = slots u from pitch_eval s src q,qVal,Nat.mul_add_div posSlot,
      Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  have ssVal : (ss s).eval t q = i.val := by
    change (pos s).eval t q % (pitch s).eval t q = _
    rw [f,show (pitch s).eval t q = slots u from pitch_eval s src q,qVal,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  have left : (rowChart u b).val/(u+1) = b.1.1.val*probes u+b.1.2.val := by
    rw [rowChart_val,Nat.mul_comm _ (u+1),Nat.mul_add_div (by omega : 0 < u+1),
      Nat.div_eq_of_lt b.2.isLt,Nat.add_zero]
  have right : (rowChart u b).val%(u+1) = b.2.val := by
    rw [rowChart_val,Nat.mul_comm _ (u+1),Nat.mul_add_mod,Nat.mod_eq_of_lt b.2.isLt]
  have sideVal : (side s).eval t q = u+1 := by
    simp only [side,a,Query.eval,Arith.eval,N,smallQuery_eval,sourceArity_eval,u,t]
  have ctrl : (controlCount s).eval t q = controls u := controlCount_eval s src q
  have copy : (copyCount s).eval t q = copies u := copyCount_eval s src q
  have site : (siteCount s).eval t q = sites u := siteCount_eval s src q
  have probe : (probeCount s).eval t q = probes u := probeCount_eval s src q
  change (wireQuery s).eval t q = wire u b i
  simp only [wireQuery,a,Query.eval,Arith.eval,N,smallQuery_eval,rrVal,ssVal,sideVal,ctrl,copy,site,probe,left,right]
  by_cases h : i.val < 2
  · simp only [wire,h,ite_true,Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  · simp only [wire,h,ite_false,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add]
    change onlineWidth u+_+(_+_) = _
    omega

/-- Prefix-wire coordinates in a rectangular row-major port table. -/
def portTape (u : ℕ) : Input :=
  Input.ofList (putNat (count u) ++ (List.finRange (count u)).flatMap (fun j =>
    let z := (chart u).symm j
    putNat (wire u z.1 z.2)))

@[no_expose] def emit (s : Bool) : Transducer :=
  (emitUnary (cells s)).append (unaryBank (cells s) (wireQuery s))

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = portTape (arity (rows s src)) := by
  rw [emit,Transducer.append_output,emitUnary_output,unaryBank_output,cells_eval,Input.append_ofList,portTape]
  congr 2
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  congr 1
  let u := arity (rows s src)
  let z := (chart u).symm i
  have h := wireQuery_eval s src z.1 z.2
  have same : chart u (z.1,z.2) = i := by
    change chart u z = i
    exact Equiv.apply_symm_apply _ _
  rw [same] at h
  exact h

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

end DepthReduction.Uniform.ShorManySumRadixFlagPortEmit
