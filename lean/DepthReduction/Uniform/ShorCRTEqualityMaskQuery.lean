module

public import DepthReduction.Uniform.ShorCRTEqualityCopyEmit
public import DepthReduction.Uniform.ShorManySumFields

/-! # Source queries for the native Pauli mask on comparison copies -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityMaskQuery

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityFlags (maskBits maskPorts)
open ShorCRTEqualityCopyEmit ShorRawCRTArm ShorWideCorrectionTape ShorReconstructionSource
open ShorCRTBankRank ShorProductCoefficientStream ShorProductExtensionPacking TerminalSeedSerialize
open Manuscript.Pair (placeProg_eq map_rename_rename)

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private def rowSize := add sourceAddressWidth (N 1)
private def copies := mul sourceAddressRows rowSize
private def addressBase := add sourceAddressWidth sourceAddressRows
@[no_expose] def width := add sourceAddressWidth sourceTailWidth

private theorem copies_eval (src : Source) (i : ℕ) :
    copies.eval src.tape i = 2^addressWidth src*(addressWidth src+1) := by
  simp [copies,rowSize,mul,add,N,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceAddressRows_eval]

theorem width_eval (src : Source) (i : ℕ) :
    width.eval src.tape i = wholeWidth (addressWidth src) := by
  simp [width,add,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceTailWidth_eval]

private theorem copies_fit (src : Source) : 2^addressWidth src*(addressWidth src+1) ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have R : 2^addressWidth src ≤ 2*L := (addressRows_bound src).trans (by omega)
  have w : addressWidth src+1 ≤ L := (Nat.add_le_add_right (addressWidth_le src) 1).trans (by
    change src.crtBound+1+1 ≤ L
    omega)
  have first := Nat.mul_le_mul R w
  have second : 2*L*L ≤ L^6 := by
    have low : 2 ≤ L := by dsimp [L]; omega
    calc
      _ = 2*L^2 := by ring
      _ ≤ L^4*L^2 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left low 4; omega)
      _ = _ := by ring
  exact first.trans second

private def p := positionQuery 6
private def candidate := div p rowSize
private def bit := mod p rowSize
@[no_expose] def maskQuery : Query :=
  mul (lessQuery bit sourceAddressWidth) (readRecordAt 6 shortBit [candidate,bit])

theorem maskQuery_eval (src : Source) (i : Fin (2^addressWidth src*(addressWidth src+1))) :
    maskQuery.eval src.tape i.val = (maskBits (addressWidth src) i).toNat := by
  let n := addressWidth src
  have pos := positionQuery_eval 6 src.tape i.val (i.isLt.trans_le (copies_fit src))
  have base : rowSize.eval src.tape i.val = n+1 := by
    simp [rowSize,add,N,Query.eval,Arith.eval,sourceAddressWidth_eval,n]
  have ix : candidate.eval src.tape i.val = i.val/(n+1) := by
    change p.eval src.tape i.val / rowSize.eval src.tape i.val = _
    rw [show p.eval src.tape i.val = i.val from pos,base]
  have jx : bit.eval src.tape i.val = i.val%(n+1) := by
    change p.eval src.tape i.val % rowSize.eval src.tape i.val = _
    rw [show p.eval src.tape i.val = i.val from pos,base]
  change ((lessQuery bit sourceAddressWidth).eval src.tape i.val) *
    ((readRecordAt 6 shortBit [candidate,bit]).eval src.tape i.val) = _
  rw [lessQuery_eval,readRecordAt_eval _ _ _ _ _ (i.isLt.trans_le (copies_fit src)),sourceAddressWidth_eval]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [ix,jx,shortBit_eval]
  change (decide (i.val%(n+1)<n)).toNat*((i.val/(n+1)).testBit (i.val%(n+1))).toNat =
    (if i.val%(n+1)<n then (i.val/(n+1)).testBit (i.val%(n+1)) else false).toNat
  split <;> simp_all

def maskTape (src : Source) : Input :=
  ⟨2^addressWidth src*(addressWidth src+1),maskBits (addressWidth src)⟩

@[no_expose] def activeCount : Query := .pullback countOuter copies maskQuery

theorem activeCount_eval (src : Source) :
    activeCount.eval src.tape 0 = (selected (maskTape src) (maskTape src).length).length := by
  let t : Input := ⟨copies.eval src.tape 0,fun j => (maskQuery.eval src.tape j.val).testBit 0⟩
  have same : t = maskTape src := by
    apply Input.eq_of_read (copies_eval src 0)
    intro i
    by_cases h : i < (maskTape src).length
    · have h' : i < t.length := by change i < copies.eval src.tape 0; rwa [copies_eval src 0]
      rw [Input.read,dite_eq_left h',Input.read,dite_eq_left h]
      change (maskQuery.eval src.tape i).testBit 0 = maskBits (addressWidth src) ⟨i,h⟩
      rw [maskQuery_eval src ⟨i,h⟩]
      cases maskBits (addressWidth src) ⟨i,h⟩ <;> rfl
    · have h' : ¬ i < t.length := by change ¬i < copies.eval src.tape 0; rwa [copies_eval src 0]
      rw [Input.read,dite_eq_right h',Input.read,dite_eq_right h]
  change countOuter.eval t 0 = _
  rw [same,countOuter_eval]
  unfold hits selected
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),List.toFinset_filter,List.toFinset_range]

@[no_expose] def fields := mul copies (N 2)
@[no_expose] def stride := add width (N 4)
private def pfield := packedOffset 0 fields.outputDegree
@[no_expose] def live : Query := .reindex maskQuery (div pfield (N 2))
@[no_expose] def payload (phase : Bool) : Query :=
  chooseQuery (eqQuery (mod pfield (N 2)) (N 0)) (N phase.toNat)
    (add addressBase (div pfield (N 2)))

theorem readField (src : Source) (i : ℕ) (h : i < fields.eval src.tape 0) :
    let a := addressOf src.tape fields.outputDegree 0 i
    live.eval src.tape a = ((maskTape src).read (i/2)).toNat ∧
    ∀ phase, (payload phase).eval src.tape a =
      if i%2 = 0 then phase.toNat else addressWidth src+2^addressWidth src+i/2 := by
  have p := (packedSplit_eval 0 fields.outputDegree src.tape 0 i (by simp)
    (h.trans (fields.eval_lt _ _))).2
  have h2 : i/2 < (maskTape src).length := by
    change i < copies.eval src.tape 0 * (N 2).eval src.tape 0 at h
    rw [copies_eval,show (N 2).eval src.tape 0 = 2 from smallQuery_eval 2 _ _] at h
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
  let a := addressOf src.tape fields.outputDegree 0 i
  have pe : pfield.eval src.tape a = i := p
  constructor
  · change maskQuery.eval src.tape ((div pfield (N 2)).eval src.tape a) = _
    rw [show (div pfield (N 2)).eval src.tape a = i/2 by simp [div,N,Query.eval,Arith.eval,pe]]
    rw [Input.read,dite_eq_left h2]
    exact maskQuery_eval src ⟨i/2,h2⟩
  · intro phase
    have one : (eqQuery (mod pfield (N 2)) (N 0)).eval src.tape a ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
    rw [payload,chooseQuery_eval _ _ _ _ _ one,eqQuery_eval]
    simp only [add,mod,div,addressBase,N,Query.eval,Arith.eval,smallQuery_eval,pe,sourceAddressWidth_eval,sourceAddressRows_eval]
    by_cases z : i%2 = 0 <;> simp [z]

theorem fields_eval (src : Source) :
    fields.eval src.tape 0 = (maskTape src).length*2 := by
  change copies.eval src.tape 0*(N 2).eval src.tape 0 = _
  rw [copies_eval,show (N 2).eval src.tape 0 = 2 from smallQuery_eval 2 _ _]
  rfl

theorem stride_eval (src : Source) :
    stride.eval src.tape 0 = wholeWidth (addressWidth src)+4 := by
  change width.eval src.tape 0+(N 4).eval src.tape 0 = _
  rw [width_eval,show (N 4).eval src.tape 0 = 4 from smallQuery_eval 4 _ _]

end DepthReduction.Uniform.ShorCRTEqualityMaskQuery
