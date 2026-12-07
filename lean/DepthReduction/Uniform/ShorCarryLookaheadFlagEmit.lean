module

public import DepthReduction.Uniform.ShorCarryLookaheadFlagCode
public import DepthReduction.Uniform.ShorCleanAdderEmit
public import DepthReduction.Uniform.ShorCountTreeGateFields
public import DepthReduction.Uniform.ShorManySumFields
public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Emit the constant-depth generate/propagate stage from a word width -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit CircuitCode ShorCountTree TerminalSeedSerialize TerminalSource
open ShorProductCoefficientStream ShorWideCorrectionTape SerializedScan
open ShorManySum (rectangle)
open ShorCleanAdder (seek seek_eval)
open SerializedNativeGateRows

set_option backward.isDefEq.respectTransparency false

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

/-- A structural field keeps its literal value; a wire field selects a
bank in the five-column frame. -/
private def recordFields (g : GateCode) : List (Bool × ℕ) :=
  [(false,opcode g),(true,primary g)] ++
    match g with
    | .cnot _ target => [(true,target)]
    | .fanout _ targets => (false,targets.length) :: targets.map (true,·)
    | _ => []

private theorem recordFields_map (g : GateCode) (addr : ℕ → ℕ) :
    (recordFields g).map (fun (move,i) => if move then addr i else i) =
      nativeGateFields (g.mapWires addr) := by
  cases g <;> simp [recordFields,nativeGateFields,opcode,primary,extraFields,GateCode.mapWires,Function.comp_def]

private def fields (k : ℕ) := (flagTemplate[k]?.getD []).flatMap recordFields

private theorem fields_len (k : ℕ) (hk : k<12) : (fields k).length ≤ 6 := by
  interval_cases k <;> decide

private def fieldCount (k : ℕ) : Query := mul len (N (fields k).length)

private def fieldAt (k : ℕ) : Query :=
  let pos := positionQuery 4
  let site := div pos (N (fields k).length)
  let slot := mod pos (N (fields k).length)
  seek slot ((fields k).map fun (move,a) => if move then add (mul (N a) len) site else N a)

private theorem fieldAt_eval (k : ℕ) (hk : k<12) (t : Input) (j r : ℕ)
    (hj : j<t.length) (hr : r < (fields k).length) :
    (fieldAt k).eval t (j*(fields k).length+r) =
      let (move,a) := (fields k)[r]
      if move then a*t.length+j else a := by
  let F := (fields k).length
  let p := j*F+r
  have pos : 0 < F := by omega
  have bound : p<t.length*F := calc
    _ < (j+1)*F := by dsimp [p]; rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hj
  have poly : t.length*F ≤ (t.length+2)^4 := by
    have := fields_len k hk
    have a : t.length*F ≤ (t.length+2)*6 := Nat.mul_le_mul (by omega) this
    have p : 6 ≤ (t.length+2)^3 := (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) 3)
    exact a.trans ((Nat.mul_le_mul_left _ p).trans_eq (by ring))
  have p' := positionQuery_eval 4 t p (bound.trans_le poly)
  have D : p/F=j ∧ p%F=r := by
    dsimp [p]
    rw [Nat.mul_comm j F,Nat.mul_add_div pos,Nat.div_eq_of_lt hr,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    exact ⟨rfl,rfl⟩
  let site := div (positionQuery 4) (N F)
  let slot := mod (positionQuery 4) (N F)
  have sd : site.eval t p = j := by simp [site,div,N,Query.eval,Arith.eval,p',D.1]
  have sr : slot.eval t p = r := by simp [slot,mod,N,Query.eval,Arith.eval,p',D.2]
  change (seek slot _).eval t p = _
  rw [seek_eval,sr,List.getElem?_map,List.getElem?_eq_getElem hr]
  cases hs : (fields k)[r] with
  | mk move a =>
    cases move <;> simp [add,mul,N,Query.eval,Arith.eval,len_eval] <;> exact sd

private theorem template_payload (k n j : ℕ) :
    ((fields k).map (fun (move,a) => if move then a*n+j else a)).flatMap putNat =
      (((flagTemplate[k]?.getD []).map (GateCode.mapWires (fun a => a*n+j))).flatMap putGate) := by
  rw [fields,List.map_flatMap,List.flatMap_assoc,List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  rw [recordFields_map g (fun a => a*n+j),nativeGateFields_bytes]

private def clockStream (k : ℕ) : Transducer :=
  (emitUnary (mul len (N ((flagTemplate[k]?.getD []).length)))).append
    (unaryBank (fieldCount k) (fieldAt k))

private theorem range_fields (k : ℕ) (hk : k<12) (t : Input) :
    (List.range (t.length*(fields k).length)).flatMap (fun i => putNat ((fieldAt k).eval t i)) =
      (flagClock t.length k).flatMap putGate := by
  rw [rectangle,flagClock,List.flatMap_assoc]
  apply List.flatMap_congr
  intro j hj
  rw [← template_payload]
  have out : (List.range (fields k).length).flatMap (fun r => putNat ((fieldAt k).eval t (j*(fields k).length+r))) =
      (List.finRange (fields k).length).flatMap (fun r =>
        let (move,a) := (fields k)[r.val]
        putNat (if move then a*t.length+j else a)) := by
    rw [← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    rw [fieldAt_eval k hk t j r.val (List.mem_range.mp hj) r.isLt]
  rw [out]
  conv_rhs => rw [← List.ofFn_getElem (xs := fields k),List.ofFn_eq_map,List.map_map,List.flatMap_map]
  rfl

private theorem clockStream_output (k : ℕ) (hk : k<12) (t : Input) :
    (clockStream k).output t = Input.ofList (putList putGate (flagClock t.length k)) := by
  rw [clockStream,Transducer.append_output,emitUnary_output,unaryBank_output,Input.append_ofList]
  have h : (fieldCount k).eval t 0 = t.length*(fields k).length := by simp [fieldCount,mul,len_eval,N,Query.eval,Arith.eval]
  have gates : (mul len (N ((flagTemplate[k]?.getD []).length))).eval t 0 = (flagClock t.length k).length := by
    simp [flagClock,mul,len_eval,N,Query.eval,Arith.eval,List.length_flatMap,List.map_const']
  rw [h,gates,range_fields k hk]
  rfl

private def emitClocks (start : ℕ) : ℕ → Transducer
  | 0 => ⟨N 0,N 0⟩
  | k+1 => (clockStream start).append (emitClocks (start+1) k)

private theorem emitClocks_output (start k : ℕ) (fit : start+k≤12) (t : Input) :
    (emitClocks start k).output t = Input.ofList ((List.range k).flatMap
      (fun i => putList putGate (flagClock t.length (start+i)))) := by
  induction k generalizing start with
  | zero =>
    apply Input.eq_of_read
    · change (N 0).eval t 0 = 0
      exact smallQuery_eval 0 _ _
    · intro i
      have lh : ((emitClocks start 0).output t).length = 0 := smallQuery_eval 0 t 0
      simp [lh,Input.read,Input.ofList]
  | succ k ih =>
    rw [emitClocks,Transducer.append_output,clockStream_output start (by omega),ih (start+1) (by omega),Input.append_ofList,
      List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

/-- Fixed native generator. Its input length is the word width. -/
@[no_expose] def emitFlags : Transducer :=
  chooseTape len (emitUnary (N 0) |>.append (emitUnary (N 0)))
    ((emitUnary (mul (N 5) len)).append ((emitUnary (N 12)).append (emitClocks 0 12)))

theorem emitFlags_output (t : Input) :
    emitFlags.output t = Input.ofList (flagCode t.length).bits := by
  rw [emitFlags,chooseTape_output,len_eval]
  by_cases z : t.length=0
  · rw [ite_eq_left z,z]
    simp only [emitUnary_output,Transducer.append_output,Input.append_ofList,smallQuery_eval,N]
    rfl
  · rw [ite_eq_right z,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
      emitClocks_output 0 12 (by decide),Input.append_ofList,Input.append_ofList]
    simp [flagCode,flagClockCount,z,mul,len_eval,N,Query.eval,Arith.eval,bits,putList,List.flatMap_map]

theorem emitFlags_read (t : Input) :
    read (emitFlags.output t).toList = some ⟨5*t.length,flagProgram t.length⟩ := by
  rw [emitFlags_output,flagCode_encode,Input.toList_ofList,read_encode_bits]

theorem emitFlags_workspace : ∃ C, ∀ n, emitFlags.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitFlags.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCarryLookahead
