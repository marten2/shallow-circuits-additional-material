module

public import DepthReduction.Uniform.ShorCRTEqualityLeavesEmit
public import DepthReduction.Uniform.ShorManySumFields

/-! # Emit the clock that XORs each comparison-tree root into its flag -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityRootEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityLeavesEmit (prefixWidth treeWidth localWidth)
open ShorCRTEqualityCopyEmit ShorRawCRTArm ShorCountingReadout ShorWideCorrectionTape
open TerminalSeedSerialize ShorProductCoefficientStream

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

def rootAddress (n r : ℕ) := prefixWidth n + nodes (height n)*r + (nodes (height n)-1)
def flagAddress (n r : ℕ) := n+r

def clock (n : ℕ) : List GateCode :=
  (List.range (2^n)).map fun r => .cnot (rootAddress n r) (flagAddress n r)

def code (n : ℕ) : CircuitCode := ⟨localWidth n,[clock n]⟩

private def prefixQuery := add (add sourceAddressWidth sourceAddressRows)
  (mul sourceAddressRows (add sourceAddressWidth (N 1)))

private def widthQuery := add prefixQuery (mul sourceAddressRows sourceNodeCount)

private theorem prefix_eval (src : Source) (i : ℕ) :
    prefixQuery.eval src.tape i = prefixWidth (addressWidth src) := by
  simp [prefixQuery,add,mul,N,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]

private theorem width_eval (src : Source) :
    widthQuery.eval src.tape 0 = localWidth (addressWidth src) := by
  change prefixQuery.eval src.tape 0+sourceAddressRows.eval src.tape 0*sourceNodeCount.eval src.tape 0 = _
  rw [prefix_eval,sourceAddressRows_eval,sourceNodeCount_eval]

private def count := mul sourceAddressRows (N 3)
private def pos := positionQuery 6
private def row := div pos (N 3)
private def slot := mod pos (N 3)
private def flag := add sourceAddressWidth row
private def root := add (add prefixQuery (mul sourceNodeCount row)) (sub sourceNodeCount (N 1))
private def field := chooseQuery (eqQuery slot (N 0)) (N 3) (chooseQuery (eqQuery slot (N 1)) root flag)

private theorem count_fit (src : Source) : 2^addressWidth src*3 ≤ (src.tape.length+2)^6 := by
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  calc
    _ ≤ 6*(src.tape.length+2) := (Nat.mul_le_mul_right 3 ((addressRows_bound src).trans
      (show 2*(src.crtBound+1) ≤ 2*(src.tape.length+2) by omega))).trans_eq (by ring)
    _ ≤ _ := by
      have low : 9 ≤ src.tape.length+2 := by omega
      exact (Nat.mul_le_mul_right (src.tape.length+2)
        (show 6 ≤ (src.tape.length+2)^5 by have := Nat.pow_le_pow_left low 5; omega)).trans_eq (by ring)

private theorem field_eval (src : Source) (r k : ℕ) (hr : r < 2^addressWidth src) (hk : k<3) :
    field.eval src.tape (r*3+k) =
      if k = 0 then 3
      else if k = 1 then rootAddress (addressWidth src) r
      else flagAddress (addressWidth src) r := by
  let i := r*3+k
  let t := src.tape
  have v := positionQuery_eval 6 src.tape i
    ((show i < 2^addressWidth src*3 from by dsimp [i]; omega).trans_le (count_fit src))
  have p : pos.eval t i = i := v
  have f : (slot).eval t i = k := by
    change pos.eval t i % (N 3).eval t i = _
    rw [p,show (N 3).eval t i = 3 from smallQuery_eval 3 _ _]
    dsimp [i]
    omega
  have a : row.eval t i = r := by
    change pos.eval t i / (N 3).eval t i = _
    rw [p,show (N 3).eval t i = 3 from smallQuery_eval 3 _ _]
    dsimp [i]
    omega
  have c (z : ℕ) : (eqQuery slot (N z)).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
  have re : root.eval t i = rootAddress (addressWidth src) r := by
    change prefixQuery.eval t i + sourceNodeCount.eval t i*row.eval t i +
      (sourceNodeCount.eval t i-(N 1).eval t i) = _
    rw [prefix_eval,sourceNodeCount_eval,a,show (N 1).eval t i = 1 from smallQuery_eval 1 _ _]
    rfl
  change field.eval t i = _
  rw [field,chooseQuery_eval _ _ _ _ _ (c 0),chooseQuery_eval _ _ _ _ _ (c 1),eqQuery_eval,eqQuery_eval,re]
  simp [f,N,flag,add,Query.eval,Arith.eval,a,t,sourceAddressWidth_eval,flagAddress]

@[no_expose] def emit : Transducer :=
  (emitUnary widthQuery).append ((emitUnary (N 1)).append
    ((emitUnary sourceAddressRows).append (unaryBank count field)))

private theorem split_triples {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.range (n*3)).flatMap f = (List.range n).flatMap (fun i => f (i*3) ++ f (i*3+1) ++ f (i*3+2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : List.range (n*3+3) = List.range (n*3) ++ [n*3,n*3+1,n*3+2] := by
      rw [List.range_add,show List.range 3 = [0,1,2] by decide]
      simp
    rw [Nat.succ_mul,step,List.flatMap_append,ih]
    simp [show List.range (n+1) = List.range n ++ [n] from List.range_succ,List.append_assoc]

private theorem bytes_eq (src : Source) :
    (List.range (2^addressWidth src*3)).flatMap (fun i => putNat (field.eval src.tape i)) =
      (clock (addressWidth src)).flatMap putGate := by
  rw [split_triples]
  unfold clock
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  have h := List.mem_range.mp hr
  rw [show r*3 = r*3+0 from rfl,field_eval src r 0 h (by decide),field_eval src r 1 h (by decide),
    field_eval src r 2 h (by decide)]
  simp [putGate,List.append_assoc]

set_option maxHeartbeats 600000 in
theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (code (addressWidth src)).bits := by
  have ct : count.eval src.tape 0 = 2^addressWidth src*3 := by
    simp [count,mul,N,Query.eval,Arith.eval,sourceAddressRows_eval]
  rw [emit,Transducer.append_output,Transducer.append_output,Transducer.append_output,emitUnary_output,
    emitUnary_output,emitUnary_output,unaryBank_output,width_eval,sourceAddressRows_eval,ct,bytes_eq,
    Input.append_ofList,Input.append_ofList,Input.append_ofList]
  simp only [N,smallQuery_eval,code,bits,putList,List.length_singleton,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  have len : (clock (addressWidth src)).length = 2^addressWidth src := by
    simp [clock]
  rw [len]

private theorem node_pos (n : ℕ) : 0 < nodes (height n) := by cases h : height n <;> simp [nodes]

private theorem root_range (n : ℕ) (r : Fin (2^n)) : rootAddress n r.val < localWidth n := by
  -- The local root is the last postorder work coordinate.
  unfold rootAddress
  change _ < prefixWidth n+2^n*nodes (height n)
  have lower := node_pos n
  have b : nodes (height n)*r.val+nodes (height n) ≤ 2^n*nodes (height n) := by
    simpa only [Nat.succ_mul,Nat.mul_comm r.val (nodes (height n))] using
      Nat.mul_le_mul_right (nodes (height n)) (Nat.succ_le_of_lt r.isLt)
  omega

private theorem flag_before (n : ℕ) (r : Fin (2^n)) (s : ℕ) : flagAddress n r.val < rootAddress n s := by
  have rlt := r.isLt
  unfold flagAddress rootAddress prefixWidth
  omega

@[no_expose] def rootPort (n : ℕ) (r : Fin (2^n)) : Fin (localWidth n) := ⟨rootAddress n r.val,root_range n r⟩
@[no_expose] def flagPort (n : ℕ) (r : Fin (2^n)) : Fin (localWidth n) :=
  ⟨flagAddress n r.val, (flag_before n r r.val).trans (root_range n r)⟩

private theorem rootPort_injective (n : ℕ) : Function.Injective (rootPort n) := by
  intro r s h
  have e : rootAddress n r.val = rootAddress n s.val := congrArg Fin.val h
  unfold rootAddress at e
  have q : nodes (height n)*r.val = nodes (height n)*s.val := by omega
  exact Fin.ext ((Nat.eq_of_mul_eq_mul_left (node_pos n) q))

private theorem flagPort_injective (n : ℕ) : Function.Injective (flagPort n) := by
  intro r s h
  apply Fin.ext
  have e : n+r.val = n+s.val := congrArg Fin.val h
  omega

@[no_expose] def copyGate (n : ℕ) (r : Fin (2^n)) : Gate (Fin (localWidth n)) :=
  .cnot (rootPort n r) (flagPort n r) (by
    intro h
    have := congrArg Fin.val h
    exact (Nat.ne_of_lt (flag_before n r r.val)) this.symm)

@[no_expose] def rootLayer (n : ℕ) : Layer (Fin (localWidth n)) :=
  ⟨(List.finRange _).map (copyGate n), by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange _).imp
    intro i j h
    apply Finset.disjoint_left.mpr
    intro w wi wj
    simp only [copyGate,Gate.support,Finset.mem_insert,Finset.mem_singleton] at wi wj
    rcases wi with rfl|rfl <;> rcases wj with e|e
    · exact h (rootPort_injective n e)
    · exact (Nat.ne_of_lt (flag_before n j i.val)) (congrArg Fin.val e).symm
    · exact (Nat.ne_of_lt (flag_before n i j.val)) (congrArg Fin.val e)
    · exact h (flagPort_injective n e)⟩

theorem rootPort_val (n : ℕ) (r : Fin (2^n)) : (rootPort n r).val = rootAddress n r.val := by
  unfold rootPort
  rfl

theorem flagPort_val (n : ℕ) (r : Fin (2^n)) : (flagPort n r).val = flagAddress n r.val := by
  unfold flagPort
  rfl

theorem copyGate_act (n : ℕ) (r : Fin (2^n)) (ψ : Ket (Fin (localWidth n)))
    (x : Fin (localWidth n) → Bool) :
    (copyGate n r).act ψ x = ψ (flipTargets (rootPort n r) {flagPort n r} x) := by
  unfold copyGate
  rfl

theorem rootLayer_gates (n : ℕ) : (rootLayer n).gates = (List.finRange _).map (copyGate n) := by
  unfold rootLayer
  rfl

theorem code_encode (n : ℕ) : code n = encode [rootLayer n] := by
  simp only [code,clock,encode,rootLayer,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
  rw [← List.map_coe_finRange_eq_range (n := 2^n),List.map_map]
  rfl

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList = some ⟨_,[rootLayer (addressWidth src)]⟩ := by
  rw [emit_output,code_encode,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTEqualityRootEmit
