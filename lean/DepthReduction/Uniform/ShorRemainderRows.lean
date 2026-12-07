module

public import DepthReduction.Uniform.ShorPowerTape
public import DepthReduction.Exact.ShorReconstruction

/-! # Binary coefficients for the final remainder rows

The machine scans low bits first, multiplying a wide word by a small
counter. With the complemented input and an initial carry of the
multiplier, it generates the two's-complement subtraction mask.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorRemainderRows

open CircuitCode SerializedScan
open DepthReduction.Exact.ShorModExp

def wordInput {w : ℕ} (x : BitVec w) (tail : List Bool) : Input :=
  Input.ofList (List.ofFn (fun j : Fin w => x.getLsbD j.val) ++ tail)

theorem wordInput_length {w : ℕ} (x : BitVec w) (tail : List Bool) :
    (wordInput x tail).length = w+tail.length := by simp [wordInput,Input.ofList]

theorem wordInput_read {w : ℕ} (x : BitVec w) (tail : List Bool) (i : Fin w) :
    (wordInput x tail).read i.val = x.getLsbD i.val := by
  let xs := List.ofFn (fun j : Fin w => x.getLsbD j.val)
  have h : i.val < xs.length := by simp [xs]
  have h' : i.val < (xs ++ tail).length := h.trans_le (by simp)
  change (Input.ofList (xs ++ tail)).read i.val = _
  rw [Input.read,dite_eq_left (show i.val < (Input.ofList (xs ++ tail)).length from h')]
  change (xs ++ tail)[i.val]'h' = _
  rw [List.getElem_append_left h]
  simp [xs]

def multiplyDigit (negative : Bool) : Expr 8 :=
  if negative then .arith .sub (.const 1) (.bit (.reg 1)) else .bit (.reg 1)

def multiplyDigitValue (negative : Bool) (v : Bool) : ℕ :=
  if negative then ( !v ).toNat else v.toNat

def multiplyStep (negative : Bool) : Code 8 :=
  .seq (.set 4 (.arith .add (.reg 2) (.arith .mul (.reg 3) (multiplyDigit negative))))
    (.seq (.set 0 (.arith .mod (.reg 4) (.const 2)))
      (.seq (.set 2 (.arith .div (.reg 4) (.const 2))) (bump 1)))

/-- The radix is the input length plus one. The high component is the
small multiplier and the low component is the requested bit index. -/
def multiplierPosition (t : Input) (k j : ℕ) : ℕ := k*(t.length+1)+j

def multiplyBit (negative : Bool) : Query :=
  .counter ⟨7,2,.seq (.set 3 clockIndex)
    (.seq (.set 2 (if negative then .reg 3 else .const 0))
      (.repeat (.arith .add slotIndex (.const 1)) (multiplyStep negative)))⟩

private theorem multiplyStep_correct {cap : ℕ} (t : Input) (pos k i : ℕ) (negative : Bool)
    (fit : 2*k+2 < cap) (idx : i+1 < cap) (s : Fin 8 → Fin cap)
    (cursor : (s 1).val = i) (multiplier : (s 3).val = k) (carry : (s 2).val ≤ k) :
    let u := (multiplyStep negative).run (by omega : 0 < cap) t pos s
    let digit := multiplyDigitValue negative (t.read i)
    (u 0).val = ((s 2).val+k*digit)%2 ∧ (u 1).val = i+1 ∧
      (u 2).val = ((s 2).val+k*digit)/2 ∧ (u 3).val = k := by
  let pp : 0 < cap := by omega
  let b := t.read i
  let digit := multiplyDigitValue negative b
  let v := (s 2).val+k*digit
  have digitBound (mode value : Bool) : multiplyDigitValue mode value ≤ 1 := by
    cases mode <;> cases value <;> decide
  have dsmall : digit ≤ 1 := digitBound negative b
  have ksmall : k*digit ≤ k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k dsmall
  have room : v < cap := by dsimp [v]; omega
  have bitFit : b.toNat < cap := by cases b <;> simp <;> omega
  have c1 : 1 < cap := by omega
  have c2 : 2 < cap := by omega
  have digitEval : ((multiplyDigit negative).eval pp t pos s).val = digit := by
    change _ = multiplyDigitValue negative b
    cases hn : negative <;> cases hb : b <;>
      simp [multiplyDigit,multiplyDigitValue,Expr.eval,Arith.eval,cursor,
        Nat.mod_eq_of_lt c1, ← show b = t.read i from rfl,hb]
  have residue : v%2 < cap := (Nat.mod_lt _ (by decide)).trans c2
  have half : v/2 < cap := (Nat.div_le_self _ _).trans_lt room
  simp only [multiplyStep,Code.run,digitEval,Expr.eval,Arith.eval,multiplier,
    Nat.mod_eq_of_lt (ksmall.trans_lt (by omega : k < cap)),Nat.mod_eq_of_lt c2]
  have val : (s 2).val+k*digit = v := rfl
  simp [val, Nat.mod_eq_of_lt, room, residue, half, bump,Code.run,Expr.eval,
    Arith.eval,cursor,idx,c1,multiplier,v, digit,b]

private theorem bit_eq_div_mod (x i : ℕ) :
    (x.testBit i).toNat = (x/2^i)%2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x/2^i) (by decide : 0 < 2)
  rcases (show (x/2^i)%2 = 0 ∨ (x/2^i)%2 = 1 by omega) with he|he <;> simp [he]

private theorem digit_carry (m k bias i c : ℕ)
    (eq : c+k*(m/2^i) = (k*m+bias)/2^i) :
    let v := c+k*(m.testBit i).toNat
    v/2+k*(m/2^(i+1)) = (k*m+bias)/2^(i+1) ∧
      v%2 = ((k*m+bias).testBit i).toNat := by
  have split : m/2^i = (m.testBit i).toNat+2*(m/2^(i+1)) := by
    rw [bit_eq_div_mod,pow_succ,← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div _ 2).symm
  have high : c+k*(m.testBit i).toNat+(k*(m/2^(i+1)))*2 = (k*m+bias)/2^i := by
    rw [split,Nat.mul_add] at eq
    calc
      _ = c+(k*(m.testBit i).toNat+k*(2*(m/2^(i+1)))) := by ring
      _ = _ := eq
  constructor
  · have d := congrArg (· / 2) high
    rw [Nat.add_mul_div_right _ _ (by decide),Nat.div_div_eq_div_mul,← pow_succ] at d
    exact d
  · rw [bit_eq_div_mod (k*m+bias) i, ← high,Nat.add_mul_mod_self_right]

private theorem multiplyLoop_correct {cap : ℕ} (t : Input) (pos k j m bias : ℕ)
    (negative : Bool) (fit : 2*k+2 < cap) (bound : j+1 < cap)
    (s : Fin 8 → Fin cap)
    (reads : ∀ i ≤ j, multiplyDigitValue negative (t.read i) = (m.testBit i).toNat)
    (cursor : (s 1).val = 0) (mult : (s 3).val = k) (carry : (s 2).val = bias)
    (budget : bias ≤ k) :
    (((multiplyStep negative).run (by omega : 0 < cap) t pos)^[j+1] s 0).val =
      ((k*m+bias).testBit j).toNat := by
  let f := (multiplyStep negative).run (by omega : 0 < cap) t pos
  have stateCorrect : ∀ i ≤ j, ((f^[i] s 1).val = i) ∧ ((f^[i] s 3).val = k) ∧
      ((f^[i] s 2).val ≤ k) ∧ ((f^[i] s 2).val+k*(m/2^i) = (k*m+bias)/2^i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [cursor,mult,carry,budget,Nat.add_comm]
    | succ i ih =>
      intro hi
      obtain ⟨c,k',s',rel⟩ := ih (by omega)
      obtain ⟨_,cur,acc,key⟩ := multiplyStep_correct t pos k i negative fit (by omega)
        (f^[i] s) c k' s'
      have d : multiplyDigitValue negative (t.read i) ≤ 1 := by
        rw [reads i (by omega)]
        cases (m.testBit i) <;> decide
      have le : k*multiplyDigitValue negative (t.read i) ≤ k :=
        (Nat.mul_le_mul_left k d).trans_eq (Nat.mul_one k)
      obtain ⟨next,_⟩ := digit_carry m k bias i _ rel
      rw [Function.iterate_succ_apply']
      refine ⟨cur,key,by rw [acc]; omega,?_⟩
      rw [acc, reads i (by omega)]
      exact next
  obtain ⟨c,k',s',rel⟩ := stateCorrect j le_rfl
  have out := (multiplyStep_correct t pos k j negative fit bound
    (f^[j] s) c k' s').1
  rw [Function.iterate_succ_apply',out, reads j le_rfl]
  exact (digit_carry m k bias j _ rel).2

/-- A single fixed scan reads one product bit. Both the positive and
subtraction variants permit a wide modulus, supplied bit by bit. -/
theorem multiplyBit_eval {w : ℕ} (x : BitVec w) (tail : List Bool) (negative : Bool)
    (k : ℕ) (j : Fin w) (small : k ≤ (wordInput x tail).length) :
    (multiplyBit negative).eval (wordInput x tail)
      (multiplierPosition (wordInput x tail) k j.val) =
        ((k*(if negative then ~~~x else x).toNat+(if negative then k else 0)).testBit j.val).toNat := by
  let t := wordInput x tail
  let L := t.length
  let cap := (L+2)^3
  let pos := multiplierPosition t k j.val
  let m := (if negative then ~~~x else x).toNat
  let bias := if negative then k else 0
  change k ≤ L at small
  have len : L = w+tail.length := wordInput_length x tail
  have twice : 2*L+2 < cap := by
    change 2*L+2 < (L+2)^3
    have h : 4 ≤ (L+2)^2 := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 2
    rw [Nat.pow_succ]
    exact (by omega : 2*L+2 < 4*(L+2)).trans_le (Nat.mul_le_mul_right _ h)
  have pp : 0 < cap := by omega
  have fit : 2*k+2 < cap := by omega
  have limit : j.val+1 < cap := by have := j.isLt; omega
  have slot : j.val < L+1 := by have := j.isLt; omega
  have posCap : pos < cap := calc
    _ < k*(L+1)+(L+1) := Nat.add_lt_add_left slot _
    _ = (k+1)*(L+1) := by ring
    _ ≤ (L+2)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have unpack (s : Fin 8 → Fin cap) :
      (clockIndex.eval pp t pos s).val = k ∧ (slotIndex.eval pp t pos s).val = j.val :=
    packedIndices t k j.val pp s (by omega) slot posCap
  let zero : Fin 8 → Fin cap := fun _ => ⟨0,pp⟩
  let placed := (.set 3 clockIndex : Code 8).run pp t pos zero
  let s := (.set 2 (if negative then .reg 3 else .const 0) : Code 8).run pp t pos placed
  have key : (s 3).val = k := (unpack zero).1
  have carry : (s 2).val = bias := by
    cases negative with
    | false => rfl
    | true => exact key
  have h0 : (s 1).val = 0 := rfl
  have allowed : bias ≤ k := by dsimp [bias]; split <;> omega
  have read (i : ℕ) (hi : i ≤ j.val) :
      multiplyDigitValue negative (t.read i) = (m.testBit i).toNat := by
    have iw : i < w := hi.trans_lt j.isLt
    change multiplyDigitValue negative (t.read (⟨i,iw⟩ : Fin w).val) = _
    rw [wordInput_read x tail ⟨i,iw⟩]
    cases negative
    · rfl
    · change (!x.getLsbD i).toNat = ((~~~x).getLsbD i).toNat
      simp [iw]
  have run := multiplyLoop_correct t pos k j.val m bias negative fit limit s read h0 key carry allowed
  have times : ((Expr.arith .add slotIndex (.const 1)).eval pp t pos s).val = j.val+1 := by
    simp only [Expr.eval,Arith.eval, (unpack s).2,Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt limit]
  change (((multiplyStep negative).run pp t pos)^[((Expr.arith .add slotIndex (.const 1)).eval pp t pos s).val]
    s 0).val = _
  rw [times]
  exact run

theorem negativeProductBit {w : ℕ} (x : BitVec w) (tail : List Bool)
    (k : ℕ) (j : Fin w) (small : k ≤ (wordInput x tail).length) :
    ((multiplyBit true).eval (wordInput x tail)
      (multiplierPosition (wordInput x tail) k j.val)).testBit 0 =
        (-(BitVec.ofNat w k*x)).getLsbD j.val := by
  rw [multiplyBit_eval x tail true k j small]
  let y := k*(~~~x).toNat+k
  have wrap : BitVec.ofNat w y = -(BitVec.ofNat w k*x) := by
    calc
      _ = BitVec.ofNat w k*(~~~x+1#w) := by
        rw [show y = k*(~~~x).toNat+k from rfl,BitVec.ofNat_add,BitVec.ofNat_mul,
          BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.mul_add,BitVec.mul_one]
      _ = _ := by rw [← BitVec.neg_eq_not_add,BitVec.mul_neg]
  change ((y.testBit j.val).toNat).testBit 0 = _
  rw [← wrap,BitVec.getLsbD_ofNat]
  simp only [j.isLt,decide_true,Bool.true_and]
  cases y.testBit j.val <;> rfl

/-- Exact membership query for the threshold support used by the
physical Shor remainder oracle. Only the modulus bits are supplied. -/
theorem correctionSupport_bit (s w N : ℕ) (j : Fin w) (k : Fin (s+1)) :
    let x := BitVec.ofNat w N
    let t := wordInput x (putNat s)
    ((multiplyBit true).eval t (multiplierPosition t k.val j.val)).testBit 0 =
      decide (k ∈ correctionSupport s w N j) := by
  dsimp only
  have small : k.val ≤ (wordInput (BitVec.ofNat w N) (putNat s)).length := by
    rw [wordInput_length]
    simp [putNat]
    omega
  rw [negativeProductBit (BitVec.ofNat w N) (putNat s) k.val j small,← BitVec.ofNat_mul]
  simp [correctionSupport]

theorem multiplyBit_workspace (negative : Bool) (n : ℕ) :
    (multiplyBit negative).workspaceBits n ≤ ((multiplyBit negative).workWords*6)*Nat.clog 2 (n+2) :=
  (multiplyBit negative).workspaceBits_le n

/-- Positive threshold endpoints used alongside the subtraction mask. -/
theorem positiveProductBit {w : ℕ} (x : BitVec w) (tail : List Bool)
    (k : ℕ) (j : Fin w) (small : k ≤ (wordInput x tail).length) :
    ((multiplyBit false).eval (wordInput x tail)
      (multiplierPosition (wordInput x tail) k j.val)).testBit 0 =
        (k*x.toNat).testBit j.val := by
  rw [multiplyBit_eval x tail false k j small]
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
  cases (k*x.toNat).testBit j.val <;> rfl

private theorem multiplyStep_frame {cap : ℕ} (hp : 0 < cap)
    (t : Input) (pos : ℕ) (neg : Bool) (s : Fin 8 → Fin cap) (j : Fin 8) (hi : 5 ≤ j.val) :
    (multiplyStep neg).run hp t pos s j = s j := by
  have h0 : j ≠ 0 := by intro h; subst j; contradiction
  have h1 : j ≠ 1 := by intro h; subst j; contradiction
  have h2 : j ≠ 2 := by intro h; subst j; contradiction
  have h4 : j ≠ 4 := by intro h; subst j; contradiction
  simp [multiplyStep,bump,Code.run,Function.update_of_ne,h0,h1,h2,h4]

private theorem multiplyRepeat_frame {cap : ℕ} (hp : 0 < cap) (t : Input) (pos : ℕ)
    (neg : Bool) (s : Fin 8 → Fin cap) (j : Fin 8) (hi : 5 ≤ j.val) (n : ℕ) :
    ((multiplyStep neg).run hp t pos)^[n] s j = s j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', multiplyStep_frame hp t pos neg _ j hi,ih]

/-- Advance through one candidate quotient. The lower registers
run the multiply-and-negate bit query, and registers 5 and 6 hold
the count and the next candidate. -/
def countSupportStep : Code 8 :=
  .seq (.set 3 (.reg 6)) (.seq (.set 2 (.reg 6)) (.seq (.set 1 (.const 0))
    (.seq (.repeat (.arith .add slotIndex (.const 1)) (multiplyStep true))
      (.seq (.set 5 (.arith .add (.reg 5) (.reg 0))) (bump 6)))))

def supportCount : Query :=
  .counter ⟨7,2,.seq (.repeat (.arith .add clockIndex (.const 1)) countSupportStep)
    (.set 0 (.reg 5))⟩

private theorem countSupportStep_correct {cap : ℕ} {w : ℕ} (x : BitVec w) (tail : List Bool)
    (pos : ℕ) (k : ℕ) (j : Fin w) (hp : 0 < cap) (s : Fin 8 → Fin cap)
    (fit : 2*k+2 < cap) (bound : j.val+1 < cap) (current : (s 6).val = k)
    (slot : ∀ u : Fin 8 → Fin cap, (slotIndex.eval hp (wordInput x tail) pos u).val = j.val)
    (room : (s 5).val+1 < cap) :
    let u := countSupportStep.run hp (wordInput x tail) pos s
    (u 6).val = k+1 ∧
      (u 5).val = (s 5).val+((k*(~~~x).toNat+k).testBit j.val).toNat := by
  let t := wordInput x tail
  let a := Function.update s 3 (s 6)
  let b := Function.update a 2 (a 6)
  let u := Function.update b 1 ⟨0,hp⟩
  have key : (u 3).val = k := current
  have carry : (u 2).val = k := current
  have cursor : (u 1).val = 0 := rfl
  have read (i : ℕ) (hi : i ≤ j.val) : multiplyDigitValue true (t.read i) =
      ((~~~x).toNat.testBit i).toNat := by
    have iw : i < w := hi.trans_lt j.isLt
    change multiplyDigitValue true (t.read (⟨i,iw⟩ : Fin w).val) = _
    rw [wordInput_read x tail ⟨i,iw⟩]
    change (!x.getLsbD i).toNat = ((~~~x).getLsbD i).toNat
    simp [iw]
  have exactBit := multiplyLoop_correct t pos k j.val (~~~x).toNat k true fit bound
    u read cursor key carry le_rfl
  let v := ((multiplyStep true).run hp t pos)^[j.val+1] u
  have v0 : (v 0).val = ((k*(~~~x).toNat+k).testBit j.val).toNat := exactBit
  have v5 : v 5 = s 5 := multiplyRepeat_frame hp t pos true u 5 (by decide) _
  have v6 : v 6 = s 6 := multiplyRepeat_frame hp t pos true u 6 (by decide) _
  have c1 : 1 < cap := by omega
  have c : (v 5).val + (v 0).val < cap := by
    have bit : (v 0).val ≤ 1 := by rw [v0]; cases (k*(~~~x).toNat+k).testBit j.val <;> decide
    rw [v5]
    omega
  have times : ((Expr.arith .add slotIndex (.const 1)).eval hp t pos u).val =
      j.val+1 := by
    change (((slotIndex.eval hp t pos u).val) + 1%cap)%cap = _
    have value : (slotIndex.eval hp t pos u).val = j.val := slot u
    rw [value,Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt bound]
  change ((bump 6).run hp t pos ((.set 5 (.arith .add (.reg 5) (.reg 0)) : Code 8).run hp t pos
    (((multiplyStep true).run hp t pos)^[((Expr.arith .add slotIndex (.const 1)).eval hp t pos u).val] u)) 6).val = _
      ∧ ((bump 6).run hp t pos ((.set 5 (.arith .add (.reg 5) (.reg 0)) : Code 8).run hp t pos
    (((multiplyStep true).run hp t pos)^[((Expr.arith .add slotIndex (.const 1)).eval hp t pos u).val] u)) 5).val = _
  rw [times]
  change ((bump 6).run hp t pos ((.set 5 (.arith .add (.reg 5) (.reg 0)) : Code 8).run hp t pos v) 6).val = _
    ∧ ((bump 6).run hp t pos ((.set 5 (.arith .add (.reg 5) (.reg 0)) : Code 8).run hp t pos v) 5).val = _
  have countRoom : (s 5).val + ((k*(~~~x).toNat+k).testBit j.val).toNat < cap := by
    rw [v5,v0] at c
    exact c
  simp only [bump,Code.run,Expr.eval,Arith.eval,Function.update_self,
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 5),Nat.mod_eq_of_lt c1,v6,v5,v0,current,
    Nat.mod_eq_of_lt (show k+1 < cap by omega),Nat.mod_eq_of_lt countRoom, true_and]

/-- The finite count scan uses the actual subtraction-mask membership
test on each potential quotient. This is the arity field of the
checked threshold row after quantifying over the whole candidate set. -/
theorem supportCount_eval_on (s w N : ℕ) (tail : List Bool) (j : Fin w)
    (small : s ≤ (wordInput (BitVec.ofNat w N) tail).length) :
    let x := BitVec.ofNat w N
    let t := wordInput x tail
    supportCount.eval t (multiplierPosition t s j.val) =
      (correctionSupport s w N j).card := by
  let x := BitVec.ofNat w N
  let t := wordInput x tail
  let L := t.length
  let cap := (L+2)^3
  let pos := multiplierPosition t s j.val
  change s ≤ L at small
  have len : L = w+tail.length := wordInput_length x tail
  have fit : 2*L+2 < cap := by
    change 2*L+2 < (L+2)^3
    have h : 4 ≤ (L+2)^2 := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 2
    rw [Nat.pow_succ]
    exact (by omega : 2*L+2 < 4*(L+2)).trans_le (Nat.mul_le_mul_right _ h)
  have hp : 0 < cap := by omega
  have slotFit : j.val < L+1 := by have := j.isLt; omega
  have posFit : pos < cap := calc
    _ < s*(L+1)+(L+1) := Nat.add_lt_add_left slotFit _
    _ = (s+1)*(L+1) := by ring
    _ ≤ (L+2)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have packed (u : Fin 8 → Fin cap) :
      (clockIndex.eval hp t pos u).val = s ∧ (slotIndex.eval hp t pos u).val = j.val :=
    packedIndices t s j.val hp u (by omega) slotFit posFit
  let f := countSupportStep.run hp t pos
  let z : Fin 8 → Fin cap := fun _ => ⟨0,hp⟩
  let test (k : ℕ) := ((k*(~~~x).toNat+k).testBit j.val).toNat
  have count : ∀ a ≤ s+1, ((f^[a] z 6).val = a) ∧
      ((f^[a] z 5).val = ∑ k ∈ Finset.range a, test k) ∧ (f^[a] z 5).val ≤ a := by
    intro a
    induction a with
    | zero => intro _; simp [z]
    | succ a ih =>
      intro ha
      obtain ⟨k,c,hc⟩ := ih (by omega)
      obtain ⟨after,hit⟩ := countSupportStep_correct x tail pos a j hp (f^[a] z)
        (by omega) (by omega) k (fun u => (packed u).2) (by omega)
      rw [Function.iterate_succ_apply']
      have little : test a ≤ 1 := by unfold test; cases (a*(~~~x).toNat+a).testBit j.val <;> decide
      have hit' : (f (f^[a] z) 5).val = (f^[a] z 5).val+test a := hit
      refine ⟨after,?_,?_⟩
      · rw [hit',c,Finset.sum_range_succ]
      · rw [hit']; omega
  have total := (count (s+1) le_rfl).2.1
  have bound : s+1 < cap := by omega
  have iter : ((Expr.arith .add clockIndex (.const 1)).eval hp t pos z).val = s+1 := by
    simp only [Expr.eval,Arith.eval,(packed z).1,Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt bound]
  change ((f^[((Expr.arith .add clockIndex (.const 1)).eval hp t pos z).val] z) 5).val = _
  rw [iter,total, ← Fin.sum_univ_eq_sum_range test]
  rw [show (correctionSupport s w N j).card =
      ∑ k : Fin (s+1), if k ∈ correctionSupport s w N j then 1 else 0 by
        simp]
  apply Finset.sum_congr rfl
  intro k _
  have kfit : k.val ≤ t.length := by have := k.isLt; omega
  have same : ((multiplyBit true).eval t (multiplierPosition t k.val j.val)).testBit 0 =
      decide (k ∈ correctionSupport s w N j) := by
    rw [negativeProductBit x tail k.val j kfit]
    rw [show x = BitVec.ofNat w N from rfl,← BitVec.ofNat_mul]
    simp [correctionSupport]
  rw [multiplyBit_eval x tail true k.val j kfit] at same
  change (((k.val*(~~~x).toNat+k).testBit j.val).toNat).testBit 0 =
    decide (k ∈ correctionSupport s w N j) at same
  unfold test
  cases p : (k.val*(~~~x).toNat+k).testBit j.val
  · simp only [p,Bool.toNat_false] at same ⊢
    have no : k ∉ correctionSupport s w N j := by simpa using same.symm
    simp [no]
  · simp only [p,Bool.toNat_true] at same ⊢
    have yes : k ∈ correctionSupport s w N j := by simpa using same.symm
    simp [yes]

theorem supportCount_eval (s w N : ℕ) (j : Fin w) :
    let x := BitVec.ofNat w N
    let t := wordInput x (putNat s)
    supportCount.eval t (multiplierPosition t s j.val) =
      (correctionSupport s w N j).card := by
  apply supportCount_eval_on
  rw [wordInput_length]
  simp [putNat]
  omega

theorem supportCount_workspace (n : ℕ) :
    supportCount.workspaceBits n ≤ (supportCount.workWords*6)*Nat.clog 2 (n+2) :=
  supportCount.workspaceBits_le n

end DepthReduction.Uniform.ShorRemainderRows
