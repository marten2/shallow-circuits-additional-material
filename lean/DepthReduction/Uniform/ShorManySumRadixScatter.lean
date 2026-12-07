module

public import DepthReduction.Uniform.ShorManySumEmit
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.ShorResidueSite
public import DepthReduction.Exact.CatalyticQFTMaskTables

/-! # Source-emitted weighted inputs for parallel many-word sums -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixScatter

open Circuit CircuitCode NativeBank ShorUniform ShorManySum ShorFrameSerial
open ShorResidueSource (residueScatter_basis)
open ShorCountingSeed (probeWidthQuery probeWidthQuery_eval)
open ShorCountPrepRadix (twoPowAt twoPowAt_eval)
open ShorWideCorrectionTape (blankLength rowCountPower rowCountPower_eval)
open TerminalSeedSerialize TerminalSource Exact.ShorModExp Exact.DyadicCatalysis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- False selects the rounded sum and true selects the subtotal. -/
abbrev rows (subtotal : Bool) (src : Source) := if subtotal then sourceArms src+1 else sourceArms src
abbrev wordBits (subtotal : Bool) (src : Source) := if subtotal then subtotalWordWidth src else roundedWordWidth src
abbrev digitBits (r : ℕ) := Nat.clog 2 (r+1)
abbrev digitCount (r n : ℕ) := (n+digitBits r-1)/digitBits r
abbrev occurrenceWidth (r n : ℕ) := digitCount r n*r*digitBits r*2^digitBits r

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def atZero (q : Query) : Query := .reindex q (smallQuery 0)

private def rQuery (subtotal : Bool) : Query := atZero (if subtotal then subtotalRowsQuery else sourceCRTCount)
private def nQuery (subtotal : Bool) : Query := atZero (if subtotal then subtotalWidthQuery else roundedWidthQuery)

private theorem rQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (rQuery subtotal).eval src.tape i = rows subtotal src := by
  cases subtotal <;> simp [rQuery,atZero,Query.eval,sourceCRTCount_eval,subtotalRowsQuery_eval,rows]

private theorem nQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (nQuery subtotal).eval src.tape i = wordBits subtotal src := by
  cases subtotal <;> simp [nQuery,atZero,Query.eval,subtotalWidthQuery_eval,roundedWidthQuery_eval,wordBits]

@[no_expose] def digitBitsQuery (subtotal : Bool) : Query :=
  let r := rQuery subtotal
  .pullback probeWidthQuery r (blankLength r).bitQuery

theorem digitBitsQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (digitBitsQuery subtotal).eval src.tape i = digitBits (rows subtotal src) := by
  change probeWidthQuery.eval ((blankLength (rQuery subtotal)).output src.tape) i = _
  rw [probeWidthQuery_eval]
  change Nat.clog 2 ((rQuery subtotal).eval src.tape 0+1) = _
  rw [rQuery_eval]

private def radixQuery (subtotal : Bool) : Query :=
  let r := rQuery subtotal
  div (.pullback (atZero rowCountPower) r (blankLength r).bitQuery) (smallQuery 2)

private theorem radixQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (radixQuery subtotal).eval src.tape i = 2^digitBits (rows subtotal src) := by
  let t := (blankLength (rQuery subtotal)).output src.tape
  change rowCountPower.eval t ((smallQuery 0).eval t i)/(smallQuery 2).eval src.tape i = _
  rw [smallQuery_eval,rowCountPower_eval,smallQuery_eval]
  change 2^(digitBits ((rQuery subtotal).eval src.tape 0)+1)/2 = _
  rw [rQuery_eval,pow_succ]
  exact Nat.mul_div_cancel _ (by decide)

@[no_expose] def digitCountQuery (subtotal : Bool) : Query :=
  div (sub (add (nQuery subtotal) (digitBitsQuery subtotal)) (smallQuery 1)) (digitBitsQuery subtotal)

theorem digitCountQuery_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (digitCountQuery subtotal).eval src.tape i = digitCount (rows subtotal src) (wordBits subtotal src) := by
  simp only [digitCountQuery,div,sub,add,Query.eval,Arith.eval,nQuery_eval,digitBitsQuery_eval,smallQuery_eval]

private def destinations (subtotal : Bool) : Query :=
  mul (mul (mul (digitCountQuery subtotal) (rQuery subtotal)) (digitBitsQuery subtotal)) (radixQuery subtotal)

private def controls (subtotal : Bool) : Query := mul (rQuery subtotal) (nQuery subtotal)

private theorem destinations_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (destinations subtotal).eval src.tape i = occurrenceWidth (rows subtotal src) (wordBits subtotal src) := by
  simp only [destinations,digitCountQuery,div,mul,sub,add,Query.eval,Arith.eval,rQuery_eval,nQuery_eval,digitBitsQuery_eval,radixQuery_eval,smallQuery_eval]

private theorem controls_eval (subtotal : Bool) (src : Source) (i : ℕ) :
    (controls subtotal).eval src.tape i = rows subtotal src*wordBits subtotal src := by
  simp [controls,mul,Query.eval,Arith.eval,rQuery_eval,nQuery_eval]

/-- The arithmetic input chart is row-major. The occurrence chart is
block, row, bit, copy, with unused copy slots and the last digit's padding
represented by missing origins. -/
def origin (r n : ℕ) (u : Fin (occurrenceWidth r n)) : Option (Fin (r*n)) :=
  let b := digitBits r
  let R := 2^b
  let j := u.val/R%b
  let row := (u.val/R/b)%r
  let col := (u.val/R/b/r)*b+j
  if h : col<n ∧ u.val%R<2^j then
    some ⟨row*n+col,by
      have rpos : 0 < r := by
        by_contra! h
        have ub := u.isLt
        have zero : r = 0 := by omega
        simp [occurrenceWidth,zero] at ub
      exact (Nat.add_lt_add_left h.1 _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.mod_lt _ rpos))⟩
  else none

private def slot := positionQuery 9
private def entry (s : Bool) := div slot (radixQuery s)
private def bit (s : Bool) := mod (entry s) (digitBitsQuery s)
private def row (s : Bool) := mod (div (entry s) (digitBitsQuery s)) (rQuery s)
private def column (s : Bool) := add (mul (div (div (entry s) (digitBitsQuery s)) (rQuery s)) (digitBitsQuery s)) (bit s)
private def pow (s : Bool) : Query := .reindex twoPowAt (bit s)
private def onField (s : Bool) := add (add (mul (row s) (nQuery s)) (column s)) (smallQuery 1)
private def field (s : Bool) := chooseQuery (lessQuery (column s) (nQuery s))
  (chooseQuery (lessQuery (mod slot (radixQuery s)) (pow s)) (onField s) (smallQuery 0)) (smallQuery 0)

private theorem rows_bound (s : Bool) (src : Source) : rows s src+1 ≤ src.tape.length+2 := by
  have K : src.crtBound+3 ≤ src.tape.length+2 := by
    rw [Source.crtBound,src.tape_length]
    omega
  have arms := oddBankSize_bound src.crtBound
  cases s <;> simp only [rows,Bool.false_eq_true,ite_true,ite_false,sourceArms] <;> omega

private theorem radix_bound (r : ℕ) : 2^digitBits r ≤ 2*(r+1) := by
  cases r with
  | zero => decide
  | succ r =>
    have pos := Nat.clog_pos (by decide : 1 < (2 : ℕ)) (show 1 < r+1+1 by omega)
    have below := Nat.pow_pred_clog_lt_self 2 (show 1 < r+1+1 by omega)
    change 2^(Nat.clog 2 (r+1+1)-1) < r+1+1 at below
    change 2^Nat.clog 2 (r+1+1) ≤ _
    rw [show Nat.clog 2 (r+1+1) = Nat.clog 2 (r+1+1)-1+1 by omega,pow_succ]
    omega

private theorem digit_bound {r j : ℕ} (hj : j < digitBits r) : 2^j ≤ r+1 := by
  have one : 1 < r+1 := by
    cases r with
    | zero => simp [digitBits] at hj
    | succ r => omega
  have below := Nat.pow_pred_clog_lt_self 2 one
  have fit : j ≤ digitBits r-1 := by omega
  exact ((Nat.pow_le_pow_right (by decide) fit).trans_lt below).le

private theorem wordBits_bound (s : Bool) (src : Source) : wordBits s src ≤ (src.tape.length+2)^2 := by
  let B := src.tape.length+2
  have lo : 13 ≤ B := by rw [show B = src.tape.length+2 from rfl,src.tape_length]; omega
  have res : src.residueWidth ≤ B := by rw [show B = src.tape.length+2 from rfl,src.tape_length]; omega
  have log : sourceLog src ≤ sourceArms src+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have lg : sourceLog src ≤ B := log.trans (rows_bound false src)
  cases s
  · change 2*sourceLog src+3 ≤ B^2
    nlinarith [Nat.mul_le_mul_right B (show 4 ≤ B by omega)]
  · change src.residueWidth+sourceLog src ≤ B^2
    nlinarith [Nat.mul_le_mul_right B (show 2 ≤ B by omega)]

theorem digitBits_bound (s : Bool) (src : Source) : digitBits (rows s src) ≤ src.tape.length+2 :=
  (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (rows_bound s src)

theorem digitCount_bound (s : Bool) (src : Source) :
    digitCount (rows s src) (wordBits s src) ≤ (src.tape.length+2)^3 := by
  let B := src.tape.length+2
  let r := rows s src
  let n := wordBits s src
  let b := digitBits r
  have lo : 2 ≤ B := by dsimp [B]; omega
  have bB : b ≤ B := digitBits_bound s src
  have nB : n ≤ B^2 := wordBits_bound s src
  change (n+b-1)/b ≤ B^3
  have bSq : b ≤ B^2 := bB.trans (by nlinarith [Nat.mul_le_mul_right B (show 1 ≤ B by omega)])
  calc
    _ ≤ n+b-1 := Nat.div_le_self _ _
    _ ≤ B^2+B^2 := (Nat.sub_le ..).trans (Nat.add_le_add nB bSq)
    _ = 2*B^2 := by ring
    _ ≤ B*B^2 := Nat.mul_le_mul_right _ lo
    _ = _ := by ring

private theorem occurrences_bound (s : Bool) (src : Source) :
    occurrenceWidth (rows s src) (wordBits s src) ≤ (src.tape.length+2)^7 := by
  let B := src.tape.length+2
  let r := rows s src
  let n := wordBits s src
  let b := digitBits r
  have lo : 2 ≤ B := by dsimp [B]; omega
  have rB : r+1 ≤ B := rows_bound s src
  have bB : b ≤ B := digitBits_bound s src
  have R : 2^b ≤ B^2 := (radix_bound r).trans (by nlinarith)
  change digitCount r n*r*b*2^b ≤ B^7
  calc
    _ ≤ B^3*B*B*B^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (digitCount_bound s src) (by omega)) bB) R
    _ = _ := by ring

private theorem field_eval (s : Bool) (src : Source) (u : Fin (occurrenceWidth (rows s src) (wordBits s src))) :
    (field s).eval src.tape u.val = (origin (rows s src) (wordBits s src) u).elim 0 (fun j => j.val+1) := by
  let r := rows s src
  let n := wordBits s src
  let b := digitBits r
  let R := 2^b
  let j := u.val/R%b
  let c := (u.val/R/b/r)*b+j
  have fit : u.val < (src.tape.length+2)^9 :=
    u.isLt.trans_le ((occurrences_bound s src).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have pos : slot.eval src.tape u.val = u.val := positionQuery_eval _ _ _ fit
  have jb : j < b := Nat.mod_lt _ (by
    by_contra! zero
    have room := u.isLt
    have e : digitBits r = 0 := by omega
    simp [occurrenceWidth,show rows s src=r from rfl,e] at room)
  have bits : (bit s).eval src.tape u.val = j := by
    simp [bit,entry,div,mod,Query.eval,Arith.eval,pos,radixQuery_eval,digitBitsQuery_eval,j,b,R,r]
  have col : (column s).eval src.tape u.val = c := by
    simp [column,entry,div,add,mul,Query.eval,Arith.eval,pos,bits,radixQuery_eval,digitBitsQuery_eval,rQuery_eval,c,b,R,r]
  have places : (pow s).eval src.tape u.val = 2^j := by
    change twoPowAt.eval src.tape ((bit s).eval src.tape u.val) = _
    rw [bits,twoPowAt_eval _ _ ((digit_bound jb).trans (rows_bound s src))]
  have on : (onField s).eval src.tape u.val = (u.val/R/b)%r*n+c+1 := by
    simp [onField,row,entry,mul,div,mod,add,Query.eval,Arith.eval,col,pos,nQuery_eval,digitBitsQuery_eval,radixQuery_eval,rQuery_eval,R,b,r,n]
  have lt (x y yes no : Query) : (chooseQuery (lessQuery x y) yes no).eval src.tape u.val =
      if x.eval src.tape u.val < y.eval src.tape u.val then yes.eval src.tape u.val else no.eval src.tape u.val := by
    have boolean : (lessQuery x y).eval src.tape u.val ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [chooseQuery_eval _ _ _ _ _ boolean,lessQuery_eval]
    split <;> simp_all
  rw [field,lt,col,nQuery_eval]
  change (if c<n then (chooseQuery _ _ _).eval src.tape u.val else (smallQuery 0).eval src.tape u.val) = _
  rw [lt,places,on,smallQuery_eval]
  have localSlot : (mod slot (radixQuery s)).eval src.tape u.val = u.val%R := by
    simp [mod,Query.eval,Arith.eval,pos,radixQuery_eval,R,b,r]
  rw [localSlot]
  by_cases a : c<n
  · rw [ite_eq_left a]
    by_cases q : u.val%R<2^j
    · rw [ite_eq_left q]
      unfold origin
      rw [dite_eq_left (show c<n ∧ u.val%R<2^j from ⟨a,q⟩)]
      rfl
    · rw [ite_eq_right q]
      unfold origin
      rw [dite_eq_right (show ¬ (c<n ∧ u.val%R<2^j) from fun k => q k.2)]
      rfl
  · rw [ite_eq_right a]
    unfold origin
    rw [dite_eq_right (show ¬ (c<n ∧ u.val%R<2^j) from fun k => a k.1)]
    rfl

/-- A single native fanout clock loads all weighted occurrences and can
be replayed to erase them after the digit rows have been read. -/
@[no_expose] def emit (subtotal : Bool) : Transducer :=
  emitScatter (controls subtotal) (destinations subtotal) (field subtotal)

def program (r n : ℕ) : Program (Fin (r*n+occurrenceWidth r n)) :=
  [(generatedLayer (origin r n)).rename finSumFinEquiv.toEmbedding]

theorem emit_output (subtotal : Bool) (src : Source) :
    (emit subtotal).output src.tape = Input.ofList (encode (program (rows subtotal src) (wordBits subtotal src))).bits :=
  emitScatter_output _ _ _ _ _ (controls_eval _ _ _) (destinations_eval _ _ _) (field_eval _ _)

theorem emit_read (subtotal : Bool) (src : Source) :
    read ((emit subtotal).output src.tape).toList =
      some ⟨_,program (rows subtotal src) (wordBits subtotal src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (subtotal : Bool) : ∃ C, ∀ n, (emit subtotal).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit subtotal).workspaceBits_le⟩

/-- Exact scatter action on arbitrary input and occurrence kets. -/
theorem program_action (r n : ℕ) (ψ : Ket (Fin (r*n) ⊕ Fin (occurrenceWidth r n))) :
    run (program r n) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (run [Scatter.layer (origin r n)] ψ) := by
  change run ([generatedLayer (origin r n)].map (Layer.rename finSumFinEquiv.toEmbedding))
    (relabel finSumFinEquiv ψ) = _
  rw [rename_run,generatedLayer_action]

/-- Address of an occurrence in a digit site, with rows, bit positions,
and weighted copies ordered from outermost to innermost. -/
def occurrenceIndex {r n : ℕ} (d : Fin (digitCount r n)) (row : Fin r)
    (j : Fin (digitBits r)) (q : Fin (2^digitBits r)) : Fin (occurrenceWidth r n) :=
  finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (d,row),j),q)

theorem occurrenceIndex_val {r n : ℕ} (d : Fin (digitCount r n)) (row : Fin r)
    (j : Fin (digitBits r)) (q : Fin (2^digitBits r)) :
    (occurrenceIndex d row j q).val = ((d.val*r+row.val)*digitBits r+j.val)*2^digitBits r+q.val := by
  change q.val+2^digitBits r*(j.val+digitBits r*(row.val+r*d.val)) = _
  ring

/-- The final digit is extended by zero bits if its word boundary is short. -/
def digitWord {r n : ℕ} (x : Fin (r*n) → Bool) (d : Fin (digitCount r n))
    (row : Fin r) (j : Fin (digitBits r)) : Bool :=
  if h : d.val*digitBits r+j.val < n then x (finProdFinEquiv (row, (⟨_,h⟩ : Fin n))) else false

/-- Gain exactly `2^j` copies of bit `j`, and leave all other slots at zero. -/
theorem origin_occurrenceIndex {r n : ℕ} (x : Fin (r*n) → Bool) (d : Fin (digitCount r n))
    (row : Fin r) (j : Fin (digitBits r)) (q : Fin (2^digitBits r)) :
    ((origin r n (occurrenceIndex d row j q)).map x).getD false =
      if q.val < 2^j.val then digitWord x d row j else false := by
  let b := digitBits r
  let R := 2^b
  let u := (occurrenceIndex d row j q).val
  have num : u = R*(b*(r*d.val+row.val)+j.val)+q.val := by
    dsimp only [u]
    rw [occurrenceIndex_val]
    ring
  have divR : u/R = b*(r*d.val+row.val)+j.val := by
    rw [num,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt q.isLt,Nat.add_zero]
  have modR : u%R = q.val := by rw [num,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt q.isLt]
  have divB : u/R/b = r*d.val+row.val := by
    rw [divR,Nat.mul_add_div (by have := j.isLt; omega),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have modB : u/R%b = j.val := by rw [divR,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have divRow : u/R/b/r = d.val := by
    rw [divB,Nat.mul_add_div (by have := row.isLt; omega),Nat.div_eq_of_lt row.isLt,Nat.add_zero]
  have modRow : u/R/b%r = row.val := by rw [divB,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt row.isLt]
  unfold origin
  simp only [show (occurrenceIndex d row j q).val=u from rfl,show digitBits r = b from rfl,show 2^b=R from rfl,
    modB,divRow,modRow,modR]
  by_cases copy : q.val < 2^j.val
  · rw [ite_eq_left copy]
    by_cases col : d.val*b+j.val<n
    · rw [dite_eq_left ⟨col,copy⟩,digitWord,dite_eq_left col]
      simp only [Option.map_some,Option.getD_some]
      congr 1
      apply Fin.ext
      change row.val*n+(d.val*b+j.val) = (d.val*b+j.val)+n*row.val
      rw [Nat.mul_comm row.val,Nat.add_comm]
    · rw [dite_eq_right (fun k => col k.1),digitWord,dite_eq_right col]
      rfl
  · rw [ite_eq_right copy,dite_eq_right (fun k => copy k.2)]
    rfl

private theorem countCopies (m a : ℕ) (fits : a ≤ m) (t : Bool) :
    ∑ q : Fin m, (if q.val < a then t else false).toNat = a*t.toNat := by
  let f := fun i : ℕ => (if i < a then t else false).toNat
  rw [Fin.sum_univ_eq_sum_range f m]
  have sub : (∑ i ∈ Finset.range a, f i) = ∑ i ∈ Finset.range m, f i := by
    apply Finset.sum_subset (Finset.range_mono fits)
    intro i _ out
    have big : ¬ i < a := fun yes => out (Finset.mem_range.mpr yes)
    simp [f,big]
  rw [← sub]
  calc
    _ = ∑ i ∈ Finset.range a, t.toNat := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [f,Finset.mem_range.mp hi]
    _ = _ := by simp

/-- The Hamming weight seen by a digit counter is the exact sum of its
zero-padded digit words, even at the last, partial word boundary. -/
theorem digitWeight_eq {r n : ℕ} (x : Fin (r*n) → Bool) (d : Fin (digitCount r n)) :
    (∑ row : Fin r, ∑ j : Fin (digitBits r), ∑ q : Fin (2^digitBits r),
      (((origin r n (occurrenceIndex d row j q)).map x).getD false).toNat) =
      ∑ row : Fin r, (wordValue (digitWord x d row)).toNat := by
  apply Finset.sum_congr rfl
  intro row _
  simp only [origin_occurrenceIndex]
  let value := wordValue (digitWord x d row)
  have bit_eq (j : Fin (digitBits r)) : value.toNat.testBit j.val = digitWord x d row j :=
    congrFun ((wordEquiv (digitBits r)).apply_symm_apply (digitWord x d row)) j
  change (∑ j : Fin (digitBits r), ∑ q : Fin (2^digitBits r),
    (if q.val < 2^j.val then digitWord x d row j else false).toNat) = value.toNat
  rw [← Exact.CatalyticQFT.maskBinary_weight (digitBits r) value.toNat value.isLt]
  apply Finset.sum_congr rfl
  intro j _
  rw [bit_eq]
  exact countCopies _ _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) j.isLt.le) _

/-- The emitted clock acts on basis words by XORing the weighted inputs
into the occurrence bank, preserving the row-major inputs. -/
theorem program_basis (r n : ℕ) (x : Fin (r*n) → Bool) (y : Fin (occurrenceWidth r n) → Bool) :
    run (program r n) (relabel finSumFinEquiv (basis (Sum.elim x y))) =
      relabel finSumFinEquiv (basis (Sum.elim x (fun u => xor (y u) (((origin r n u).map x).getD false)))) := by
  rw [program_action,residueScatter_basis]
  rfl

/-- Applying the identical emitted clock again restores the entire input,
including arbitrary joint states of the data and occurrence wires. -/
theorem program_replay (r n : ℕ) (ψ : Ket (Fin (r*n+occurrenceWidth r n))) :
    run (program r n) (run (program r n) ψ) = ψ := by
  let e : Fin (r*n) ⊕ Fin (occurrenceWidth r n) ≃ Fin _ := finSumFinEquiv
  have restore : relabel e (relabel e.symm ψ) = ψ := by
    funext y
    simp [relabel,Function.comp_def]
  rw [← restore,program_action,program_action]
  apply congrArg (relabel e)
  funext y
  simp only [run_singleton,Scatter.layer_act,Scatter.copy_twice]

/-- This source-emitted setup has a single clock and polynomial width. -/
theorem program_resources (subtotal : Bool) (src : Source) :
    let r := rows subtotal src
    let n := wordBits subtotal src
    depth (program r n) = 1 ∧ r*n+occurrenceWidth r n ≤ 2*(src.tape.length+2)^7 := by
  refine ⟨rfl,?_⟩
  let B := src.tape.length+2
  have inp : rows subtotal src*wordBits subtotal src ≤ B^3 := by
    calc
      _ ≤ B*B^2 := Nat.mul_le_mul (Nat.le_of_succ_le (rows_bound subtotal src)) (wordBits_bound subtotal src)
      _ = _ := by ring
  have up : B^3 ≤ B^7 := Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)
  have out := occurrences_bound subtotal src
  change occurrenceWidth (rows subtotal src) (wordBits subtotal src) ≤ B^7 at out
  exact (Nat.add_le_add (inp.trans up) out).trans_eq (by ring)

end
end DepthReduction.Uniform.ShorManySumRadixScatter
