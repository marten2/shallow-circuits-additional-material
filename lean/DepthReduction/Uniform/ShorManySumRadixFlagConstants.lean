module

public import DepthReduction.Uniform.ShorManySumRadixFlagScatter

/-! # Exact signed-offset records for the online translation rows -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagConstants

open ShorUniform ShorManySum
open ShorManySumRadixScatter (rows)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorManySumRadixFlagScatter
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)
open CircuitCode
open TerminalSeedSerialize ShorProductCoefficientStream

set_option backward.isDefEq.respectTransparency false

abbrev Rows (u : ℕ) := TestProbe u × Fin (u+1)
abbrev rowSites (u : ℕ) := sites u*(u+1)

def rowChart (u : ℕ) : Rows u ≃ Fin (rowSites u) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem rowChart_val (u : ℕ) (a : Rows u) :
    (rowChart u a).val = (a.1.1.val*probes u+a.1.2.val)*(u+1)+a.2.val := by
  change a.2.val+(u+1)*(a.1.2.val+probes u*a.1.1.val) = _
  ring

theorem copyChart_row (u : ℕ) (b : Rows u) (slot : Fin 2) :
    (copyChart u (b,slot)).val = 2*(rowChart u b).val+slot.val := by
  rw [copyChart_val,rowChart_val]
  ring

/-- Use only the active low digits of the seed word in this translation row. -/
def seedCoord (u : ℕ) (z : Σ b : Rows u, Fin (b.1.2.val+1)) :
    Fin (ShorCountingSeed.width u (probes u)) :=
  ShorCountingSeed.chart _ _ (z.1.1,(z.1.2,Fin.castLE z.1.1.2.isLt z.2))

theorem seedCoord_val (u : ℕ) (b : Rows u) (j : Fin (b.1.2.val+1)) :
    (seedCoord u ⟨b,j⟩).val = (b.1.1.val*probes u+b.1.2.val)*sites u+b.2.val*probes u+j.val := by
  change j.val+probes u*b.2.val+sites u*(b.1.2.val+probes u*b.1.1.val) = _
  ring

theorem seedCoord_injective (u : ℕ) : Function.Injective (seedCoord u) := by
  intro ⟨b,j⟩ ⟨c,k⟩ h
  have eq := (ShorCountingSeed.chart u (probes u)).injective h
  have sites : b.1 = c.1 := congrArg (fun w : ShorCountingSeed.Wires u (probes u) => w.1) eq
  have rows : b.2 = c.2 := congrArg (fun w : ShorCountingSeed.Wires u (probes u) => w.2.1) eq
  have bc : b = c := Prod.ext sites rows
  subst c
  have same : j.val = k.val := congrArg (fun w : ShorCountingSeed.Wires u (probes u) => w.2.2.val) eq
  rw [Fin.ext same]

private abbrev N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def side (s : Bool) : Query := a .add (sourceArity s) (N 1)

@[no_expose] def rowCount (s : Bool) : Query := a .mul (siteCount s) (side s)

theorem rowCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (rowCount s).eval src.tape i = rowSites (arity (rows s src)) := by
  simp only [rowCount,side,a,Query.eval,Arith.eval,N,smallQuery_eval,sourceArity_eval,siteCount_eval]

private def pos (s : Bool) : Query := positionQuery (rowCount s).outputDegree
private def site (s : Bool) : Query := a .div (pos s) (side s)
private def row (s : Bool) : Query := a .mod (pos s) (side s)
private def test (s : Bool) : Query := a .div (site s) (probeCount s)
private def digit (s : Bool) : Query := a .mod (site s) (probeCount s)
private def powerTapeLen (s : Bool) : Query := a .mul (N 2) (side s)

@[no_expose] def modulus (s : Bool) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt (powerTapeLen s) (blankLength (powerTapeLen s)).bitQuery)
    (a .add (digit s) (N 1))

@[no_expose] def translationConstant (s : Bool) : Query :=
  let mark := a .less (N 0) (row s)
  let m := modulus s
  let offset := a .mod (a .sub m (a .mod (test s) m)) m
  a .add mark (a .mul (a .sub (N 1) mark) offset)

private theorem row_fields (s : Bool) (src : Source)
    (b : Rows (arity (rows s src))) :
    let i := (rowChart _ b).val
    (row s).eval src.tape i = b.2.val ∧ (test s).eval src.tape i = b.1.1.val ∧
      (digit s).eval src.tape i = b.1.2.val := by
  let u := arity (rows s src)
  let i := (rowChart u b).val
  have fit : i < (src.tape.length+2)^(rowCount s).outputDegree :=
    (rowChart u b).isLt.trans (rowCount_eval s src 0 ▸ (rowCount s).eval_lt src.tape 0)
  have ix : i = (b.1.1.val*probes u+b.1.2.val)*(u+1)+b.2.val := rowChart_val u b
  have p : (pos s).eval src.tape i = i := positionQuery_eval (rowCount s).outputDegree src.tape i fit
  have w : (side s).eval src.tape i = u+1 := by
    simp only [side,a,Query.eval,Arith.eval,N,smallQuery_eval,sourceArity_eval,u]
  have z : (row s).eval src.tape i = b.2.val := by
    change (pos s).eval src.tape i % (side s).eval src.tape i = _
    rw [p,w,ix,Nat.mul_comm _ (u+1),Nat.mul_add_mod,Nat.mod_eq_of_lt b.2.isLt]
  have y : (site s).eval src.tape i = b.1.2.val+probes u*b.1.1.val := by
    change (pos s).eval src.tape i / (side s).eval src.tape i = _
    rw [p,w,ix,Nat.mul_comm _ (u+1),Nat.mul_add_div (by omega : 0 < u+1),
      Nat.div_eq_of_lt b.2.isLt,Nat.add_zero,add_comm]
    ring
  have k : (probeCount s).eval src.tape i = probes u := probeCount_eval s src i
  have nonzero : 0 < probes u := lt_of_le_of_lt (Nat.zero_le _) b.1.2.isLt
  refine ⟨z,?_,?_⟩
  · change (site s).eval src.tape i / (probeCount s).eval src.tape i = _
    rw [y,k,Nat.add_mul_div_left _ _ nonzero,Nat.div_eq_of_lt b.1.2.isLt,Nat.zero_add]
  · change (site s).eval src.tape i % (probeCount s).eval src.tape i = _
    rw [y,k,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.1.2.isLt]

theorem modulus_eval (s : Bool) (src : Source) (b : Rows (arity (rows s src))) :
    (modulus s).eval src.tape (rowChart _ b).val = 2^(b.1.2.val+1) := by
  let u := arity (rows s src)
  let t := (blankLength (powerTapeLen s)).output src.tape
  have len : t.length = 2*(u+1) := by
    change (powerTapeLen s).eval src.tape 0 = _
    simp only [powerTapeLen,side,a,Query.eval,Arith.eval,N,smallQuery_eval,sourceArity_eval,u]
  have k : 0 < Nat.clog 2 (u+1) := lt_of_le_of_lt (Nat.zero_le _) b.1.2.isLt
  have big : 1 < u+1 := by
    by_contra! h
    have e : u = 0 := by omega
    rw [e] at k
    exact (by decide : ¬0 < Nat.clog 2 (0+1)) k
  have h : 2^(Nat.clog 2 (u+1)) ≤ 2*(u+1) := by
    have small := Nat.pow_pred_clog_lt_self 2 big
    change 2^(Nat.clog 2 (u+1)-1) < u+1 at small
    rw [show Nat.clog 2 (u+1) = Nat.clog 2 (u+1)-1+1 by omega,pow_succ]
    omega
  have fit : 2^(b.1.2.val+1) ≤ t.length+2 := by
    rw [len]
    exact ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) b.1.2.isLt).trans h).trans (by omega)
  change ShorCountPrepRadix.twoPowAt.eval t
    ((digit s).eval src.tape (rowChart u b).val+(N 1).eval src.tape (rowChart u b).val) = _
  rw [(row_fields s src b).2.2,smallQuery_eval,ShorCountPrepRadix.twoPowAt_eval _ _ fit]

/-- Row zero translates by minus the tested weight. Every other row adds one. -/
theorem translationConstant_eval (s : Bool) (src : Source) (b : Rows (arity (rows s src))) :
    (translationConstant s).eval src.tape (rowChart _ b).val =
      (Exact.WeightProbe.rowConstant b.1.1.val (b.1.2,b.2)).val := by
  have fields := row_fields s src b
  change (row s).eval src.tape (rowChart _ b).val = b.2.val ∧
    (test s).eval src.tape (rowChart _ b).val = b.1.1.val ∧
    (digit s).eval src.tape (rowChart _ b).val = b.1.2.val at fields
  let m := 2^(b.1.2.val+1)
  have hm : 1 < m := by
    change 1 < 2^(b.1.2.val+1)
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  simp only [translationConstant,a,Query.eval,Arith.eval,N,smallQuery_eval,fields.1,fields.2.1,modulus_eval]
  change (if 0 < b.2.val then 1 else 0)+(1-(if 0 < b.2.val then 1 else 0))*
    ((m-b.1.1.val%m)%m) = _
  refine Fin.cases ?_ (fun _ => ?_) b.2
  · change 0+(1-0)*((m-b.1.1.val%m)%m) = (-(b.1.1.val : ZMod m)).val
    rw [ZMod.neg_val',ZMod.val_natCast]
    simp
  · simp [Exact.WeightProbe.rowConstant]
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]

def rowTape (u : ℕ) : Input :=
  let ordered := (List.finRange (rowSites u)).map (rowChart u).symm
  Input.ofList (putNat (rowSites u) ++
    ordered.flatMap (fun b => putNat (2^(b.1.2.val+1))) ++
    ordered.flatMap (fun b => putNat (Exact.WeightProbe.rowConstant b.1.1.val (b.1.2,b.2)).val))

/-- Emit the row count, then the moduli and residues in matching order. -/
@[no_expose] def emit (s : Bool) : Transducer :=
  (emitUnary (rowCount s)).append ((unaryBank (rowCount s) (modulus s)).append
    (unaryBank (rowCount s) (translationConstant s)))

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = rowTape (arity (rows s src)) := by
  let u := arity (rows s src)
  have fields (q : Query) (f : Rows u → ℕ)
      (spec : ∀ b : Rows u, q.eval src.tape (rowChart u b).val = f b) :
      List.flatMap (fun i => putNat (q.eval src.tape i)) (List.range (rowSites u)) =
        ((List.finRange (rowSites u)).map (rowChart u).symm).flatMap (fun b => putNat (f b)) := by
    rw [← List.map_coe_finRange_eq_range,List.flatMap_map,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply] using congrArg putNat (spec ((rowChart u).symm i))
  rw [emit,Transducer.append_output,Transducer.append_output,emitUnary_output,unaryBank_output,
    unaryBank_output,rowCount_eval,Input.append_ofList,Input.append_ofList,fields _ _ (modulus_eval s src),
    fields _ _ (translationConstant_eval s src)]
  simp only [rowTape,u,List.append_assoc]

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

end DepthReduction.Uniform.ShorManySumRadixFlagConstants
