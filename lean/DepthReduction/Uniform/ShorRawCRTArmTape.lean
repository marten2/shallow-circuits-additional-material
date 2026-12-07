module

public import DepthReduction.Uniform.ShorRawCRTArm
public import DepthReduction.Uniform.ShorManySumEmit

/-! # Emit all short-address CRT truth bits from the supplied source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRawCRTArm

open ShorUniform ShorManySum ShorReconstructionSource ShorWideCorrectionTape
open TerminalSeedSerialize ShorProductCoefficientStream

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def base : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 2))⟩
private theorem base_eval (t : Input) (i : ℕ) : base.eval t i = t.length+2 := by
  change ((t.length % (t.length+2)^2 + 2 % (t.length+2)^2) % (t.length+2)^2) = _
  have fit : t.length+2 < (t.length+2)^2 := by nlinarith
  rw [Nat.mod_eq_of_lt (by omega : t.length < (t.length+2)^2),
    Nat.mod_eq_of_lt (by omega : 2 < (t.length+2)^2),Nat.mod_eq_of_lt fit]


@[no_expose] def sourceAddressRows : Query :=
  div (.pullback (.reindex rowCountPower (N 0)) sourceCRTBound (blankLength sourceCRTBound).bitQuery) (N 2)

theorem sourceAddressRows_eval (src : Source) (i : ℕ) :
    sourceAddressRows.eval src.tape i = 2^addressWidth src := by
  let t := (blankLength sourceCRTBound).output src.tape
  change rowCountPower.eval t ((N 0).eval t i) / (N 2).eval src.tape i = _
  rw [show (N 0).eval t i = 0 from smallQuery_eval 0 t i,rowCountPower_eval]
  change 2^(Nat.clog 2 (sourceCRTBound.eval src.tape 0+1)+1) / (N 2).eval src.tape i = _
  rw [sourceCRTBound_eval,pow_succ]
  simp [N,addressWidth]

private def cols (wide : Bool) : Query := if wide then sourceCorrectionWidth else roundedWidthQuery
private def atZero (q : Query) : Query := .reindex q (N 0)
abbrev digits (wide : Bool) (src : Source) := if wide then src.residueWidth else roundedWordWidth src

private theorem cols_eval (wide : Bool) (src : Source) (i : ℕ) :
    (atZero (cols wide)).eval src.tape i = digits wide src := by
  cases wide <;> simp [cols,atZero,N,Query.eval,digits,sourceCorrectionWidth_eval,roundedWidthQuery_eval]

private def tapeLength (wide : Bool) : Query :=
  mul (atZero sourceCRTCount) (mul sourceAddressRows (atZero (cols wide)))

private def tablePosition (wide : Bool) : Query :=
  let p := positionQuery 6
  let c := atZero (cols wide)
  let row := div p c
  let site := div row sourceAddressRows
  let value := mod row sourceAddressRows
  let bit := mod p c
  let stride := mul base base
  add (mul (add (mul site stride) value) stride) bit

/-- This tape contains only bounded-size Boolean tables derived from the
original read-only source. Its order is sorted site, residue value, digit. -/
@[no_expose] def emitTruth (wide : Bool) : Transducer :=
  ⟨tapeLength wide,.reindex (if wide then wideArmBit else roundedArmBit) (tablePosition wide)⟩

theorem emitTruth_length (wide : Bool) (src : Source) :
    ((emitTruth wide).output src.tape).length =
      sourceArms src * (2^addressWidth src * digits wide src) := by
  change sourceCRTCount.eval src.tape ((N 0).eval src.tape 0) *
    (sourceAddressRows.eval src.tape 0 * (atZero (cols wide)).eval src.tape 0) = _
  rw [show (N 0).eval src.tape 0 = 0 from smallQuery_eval 0 src.tape 0,
    sourceCRTCount_eval,sourceAddressRows_eval,cols_eval]

private theorem maxDigits (wide : Bool) (src : Source) : digits wide src ≤ 2*src.tape.length+5 := by
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have s : sourceArms src ≤ src.tape.length := (Exact.ShorModExp.oddBankSize_bound _).trans K
  have c : sourceLog src ≤ src.tape.length+1 :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans (by omega)
  cases wide <;> dsimp [digits,roundedWordWidth] <;> omega

theorem emitTruth_size (wide : Bool) (src : Source) :
    ((emitTruth wide).output src.tape).length ≤ (src.tape.length+2)^6 := by
  rw [emitTruth_length]
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have a : sourceArms src ≤ L := ((Exact.ShorModExp.oddBankSize_bound _).trans K).trans (by omega)
  have b : 2^addressWidth src ≤ 2*L := (addressRows_bound src).trans (by omega)
  have c : digits wide src ≤ 3*L := (maxDigits wide src).trans (by dsimp [L]; omega)
  calc
    _ ≤ L*(2*L*(3*L)) := Nat.mul_le_mul a (Nat.mul_le_mul b c)
    _ = 6*L^3 := by ring
    _ ≤ L^3*L^3 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left (show 2 ≤ L by omega) 3; omega)
    _ = L^6 := by ring

/-- Exact flattened readout. The address and digit are quantum inputs in
a later selector. Here they index the classically generated Boolean table. -/
theorem emitTruth_read (wide : Bool) (src : Source)
    (site : Fin (sourceArms src)) (value : Fin (2^addressWidth src)) (bit : Fin (digits wide src)) :
    let p := (site.val*2^addressWidth src+value.val)*digits wide src+bit.val
    ((emitTruth wide).output src.tape).read p =
      ((if wide then wideArmBit else roundedArmBit).eval src.tape
        (armPosition src.tape site.val value.val bit.val)).testBit 0 := by
  let c := digits wide src
  let q := 2^addressWidth src
  let row := site.val*q+value.val
  let p := row*c+bit.val
  have hp : p < ((emitTruth wide).output src.tape).length := by
    rw [emitTruth_length]
    change p < sourceArms src*(q*c)
    have hrow : row < sourceArms src*q := by
      dsimp [row]
      have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt site.isLt)
      rw [Nat.succ_mul] at h
      exact (Nat.add_lt_add_left value.isLt _).trans_le h
    have h := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left bit.isLt _).trans_le (by simpa only [Nat.mul_assoc] using h)
  have fit : p < (src.tape.length+2)^6 := hp.trans_le (emitTruth_size wide src)
  have pdiv : p/c = row := by
    rw [show p = c*row+bit.val by dsimp [p]; ring,Nat.mul_add_div (Nat.zero_lt_of_lt bit.isLt),
      Nat.div_eq_of_lt bit.isLt,Nat.add_zero]
  have pmod : p%c = bit.val := by
    rw [show p = c*row+bit.val by dsimp [p]; ring,Nat.mul_add_mod,Nat.mod_eq_of_lt bit.isLt]
  have rdiv : row/q = site.val := by
    rw [show row = q*site.val+value.val by dsimp [row]; ring,Nat.mul_add_div (Nat.zero_lt_of_lt value.isLt),
      Nat.div_eq_of_lt value.isLt,Nat.add_zero]
  have rmod : row%q = value.val := by
    rw [show row = q*site.val+value.val by dsimp [row]; ring,Nat.mul_add_mod,Nat.mod_eq_of_lt value.isLt]
  change ((emitTruth wide).output src.tape).read p = _
  rw [Input.read,dite_eq_left hp]
  change ((if wide then wideArmBit else roundedArmBit).eval src.tape ((tablePosition wide).eval src.tape p)).testBit 0 = _
  congr 2
  simp [tablePosition,add,mul,div,mod,Query.eval,Arith.eval,positionQuery_eval _ _ _ fit,cols_eval,
    sourceAddressRows_eval,base_eval,pdiv,pmod,rdiv,rmod,c,q,armPosition,addressOf,Nat.pow_two]

theorem emitTruth_workspace (wide : Bool) :
    ∃ C, ∀ n, (emitTruth wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitTruth wide).workspaceBits_le⟩

open Circuit CircuitCode ShorWeightedCopy ShorFinalEmit

/-- Emits the physical incidence-mask clock for row copies in the exact
truth-table order. Each retained copy is wired to its corresponding
private occurrence precisely when that entry is true. -/
@[no_expose] def emitTruthMask (wide : Bool) : Transducer := emitMask.comp (emitTruth wide)

theorem emitTruthMask_read (wide : Bool) (src : Source) :
    let t := (emitTruth wide).output src.tape
    let W := t.length
    let e : Fin W ⊕ Fin (W*1) ≃ Fin (W+W*1) := finSumFinEquiv
    ∃ l : Layer (Fin (W+W*1)),
      read ((emitTruthMask wide).output src.tape).toList = some ⟨W+W*1,[l]⟩ ∧
      ∀ ψ : Ket (Fin W ⊕ Fin (W*1)),
        run [l] (relabel e ψ) =
          relabel e (run [Scatter.layer (rowOrigin (block := 1) (occurrenceWeights t))] ψ) := by
  let t := (emitTruth wide).output src.tape
  obtain ⟨l,_,hDecode,_,hRun⟩ := emitMask_roundtrip t
  refine ⟨l,?_,hRun⟩
  rw [emitTruthMask,Transducer.comp_output,emitMask_output,Input.toList_ofList,read_bits]
  rw [hDecode]
  rfl

theorem emitTruthMask_workspace (wide : Bool) :
    ∃ C, ∀ n, (emitTruthMask wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitTruthMask wide).workspaceBits_le⟩

end DepthReduction.Uniform.ShorRawCRTArm
