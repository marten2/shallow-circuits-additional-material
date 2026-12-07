module

public import DepthReduction.Uniform.ShorWideBatch
public import DepthReduction.Uniform.ShorWideDivision

/-! # Source-driven normalization for the reciprocal series

A fixed scan finds the leading one of the binary divisor, then
streams the bits of the gap to the next power of two. The scan
keeps bounded positions and one leading-bit index.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductReciprocalNormalization

open CircuitCode ShorWideArithmetic ShorWideBatch ShorPowerTape SerializedScan

def divisorWidth : Query := .counter ⟨3,1,.seq readOperandHead (.set 0 (.reg 3))⟩

/-- A raw little-endian divisor bit, addressed by its column. -/
def divisorBit : Query := .counter ⟨3,1,.seq readOperandHead
  (.set 0 (.bit (.arith .add (.reg 0) .position)))⟩

def divisorTape : Transducer := ⟨divisorWidth,divisorBit⟩

private theorem divisorRead {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) (i : Fin b) :
    (operandTape factors divisor).read (r+w+3+r*w+b+i.val) = divisor.getLsbD i.val := by
  let matrix := List.ofFn ((fun ij : Fin r × Fin w => (factors ij.1).getLsbD ij.2.val) ∘
    (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm)
  let front := putNat r ++ putNat w ++ matrix ++ putNat b
  let tail := List.ofFn (fun j : Fin b => divisor.getLsbD j.val)
  have shape : operandTape factors divisor = (Input.ofList front).append (Input.ofList tail) := by
    simp only [operandTape,factorTape,Input.append_ofList,front,matrix,tail,List.append_assoc]
  have length : (Input.ofList front).length = r+w+3+r*w+b := by
    simp only [front,matrix,Input.ofList,putNat,List.length_append,List.length_replicate,
      List.length_ofFn,List.length_cons,List.length_nil]
    omega
  rw [shape,Input.read_append,length,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  simp [tail,Input.read,Input.ofList,i.isLt]

private theorem operandHead_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : ℕ) :
    let t := operandTape factors divisor
    let cap := (t.length+2)^2
    let h : 0 < cap := by positivity
    let state := readOperandHead.run h t i (fun _ => ⟨0,h⟩)
    (state 0).val = r+w+3+r*w+b ∧ (state 3).val = b := by
  let t := operandTape factors divisor
  let cap := (t.length+2)^2
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let matrix := List.ofFn ((fun ij : Fin r × Fin w => (factors ij.1).getLsbD ij.2.val) ∘
    (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm)
  let bits := List.ofFn (fun j : Fin b => divisor.getLsbD j.val)
  obtain ⟨offset,_,width⟩ := readOperandHead_correct (r:=r) (w:=w) (b:=b) matrix bits []
    (by simp [matrix]) t (by simp [t,operandTape,factorTape,matrix,bits,List.append_assoc]) i cap
    (by omega) (by omega)
  exact ⟨offset,width⟩

theorem divisorWidth_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) (i : ℕ) :
    divisorWidth.eval (operandTape factors divisor) i = b :=
  (operandHead_eval factors divisor i).2

theorem divisorBit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) (i : Fin b) :
    divisorBit.eval (operandTape factors divisor) i.val = (divisor.getLsbD i.val).toNat := by
  let t := operandTape factors divisor
  let cap := (t.length+2)^2
  have pos : 0 < cap := by positivity
  let s := readOperandHead.run pos t i.val (fun _ => ⟨0,pos⟩)
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have index := i.isLt
  have cursor : (s 0).val = _ := (operandHead_eval factors divisor i.val).1
  change (t.read (((s 0).val + i.val%cap)%cap)).toNat %cap = _
  rw [cursor,Nat.mod_eq_of_lt (show i.val < cap by omega),
    Nat.mod_eq_of_lt (show r+w+3+r*w+b+i.val < cap by omega),divisorRead]
  exact Nat.mod_eq_of_lt (by cases divisor.getLsbD i.val <;> simp <;> omega)

private def rawTape {b : ℕ} (divisor : BitVec b) : Input :=
  Input.ofList (List.ofFn (fun j : Fin b => divisor.getLsbD j.val))

private theorem rawTape_read {b : ℕ} (divisor : BitVec b) (i : ℕ) :
    (rawTape divisor).read i = divisor.getLsbD i := by
  by_cases fit : i < b
  · simp [rawTape,Input.ofList,Input.read,fit]
  · simp [rawTape,Input.ofList,Input.read,fit,BitVec.getLsbD_of_ge divisor i (by omega : b ≤ i)]

/-- The virtual divisor is exactly the binary trailer of the operand tape. -/
theorem divisorTape_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    divisorTape.output (operandTape factors divisor) =
      Input.ofList (List.ofFn (fun j : Fin b => divisor.getLsbD j.val)) := by
  let t := operandTape factors divisor
  have len : (divisorTape.output t).length = b := divisorWidth_eval factors divisor 0
  change divisorTape.output t = rawTape divisor
  apply Input.eq_of_read (len.trans (by simp [rawTape,Input.ofList]))
  intro i
  rw [rawTape_read]
  by_cases hi : i < b
  · have d : i < (divisorTape.output t).length := len ▸ hi
    rw [Input.read,dite_eq_left d]
    change (divisorBit.eval t i).testBit 0 = _
    rw [divisorBit_eval factors divisor ⟨i,hi⟩]
    cases divisor.getLsbD i <;> decide
  · rw [Input.read,dite_eq_right (by rwa [len]),BitVec.getLsbD_of_ge divisor i (by omega : b ≤ i)]

private def recordSet : Code 2 :=
  .seq (.branch (.bit (.reg 0)) (.set 1 (.arith .add (.reg 0) (.const 1))) .skip)
    (bump 0)

/-- Scan the specified prefix and return one plus its highest set index,
or zero if the prefix is empty or all zero. -/
private def scanPrefix : Query :=
  .counter ⟨1,1,.seq (.repeat .position recordSet) (.set 0 (.reg 1))⟩

private def highest (t : Input) : ℕ → ℕ
  | 0 => 0
  | i+1 => if t.read i then i+1 else highest t i

private theorem highest_le (t : Input) (n : ℕ) : highest t n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold highest; split <;> omega

private theorem highest_lt_false (t : Input) {n i : ℕ} (lo : highest t n ≤ i) (hi : i < n) :
    t.read i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases he : t.read n with
    | false =>
      by_cases endBit : i = n
      · simpa [endBit] using he
      · exact ih (by simpa only [highest,he,Bool.false_eq_true,ite_false] using lo) (by omega)
    | true => simp only [highest,he,ite_true] at lo; omega

private theorem highest_pos_read (t : Input) {n : ℕ} (h : 0 < highest t n) :
    t.read (highest t n-1) = true := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ n ih =>
    cases he : t.read n with
    | false =>
      simp only [highest,he,Bool.false_eq_true,ite_false] at h ⊢
      exact ih h
    | true => simp [highest,he]

private theorem highest_pos_iff (t : Input) (n : ℕ) :
    0 < highest t n ↔ ∃ j < n, t.read j = true := by
  constructor
  · intro h
    exact ⟨highest t n-1,by have le := highest_le t n; omega,highest_pos_read t h⟩
  · rintro ⟨j,hn,hj⟩
    by_contra h
    rw [highest_lt_false t (by omega) hn] at hj
    contradiction

private theorem runRecord (t : Input) (pos : ℕ) {cap : ℕ} (large : 1 < cap)
    (s : Fin 2 → Fin cap) (i : ℕ) (fit : i+1 < cap) (a : (s 0).val = i) :
    let u := recordSet.run (by omega : 0 < cap) t pos s
    (u 0).val = i+1 ∧ (u 1).val = if t.read i then i+1 else (s 1).val := by

  cases k : t.read i <;>
    simp [recordSet,bump,Code.run,Expr.eval,Arith.eval,a,k,Nat.mod_eq_of_lt large,
      Nat.mod_eq_of_lt fit]

private theorem scanPrefix_eval (t : Input) (n : ℕ) (fit : n ≤ t.length) :
    scanPrefix.eval t n = highest t n := by
  let cap := (t.length+2)^2
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 2 → Fin cap := fun _ => ⟨0,h⟩
  let step := recordSet.run h t n
  have run (i : ℕ) (bound : i ≤ n) :
      let s := step^[i] z
      (s 0).val = i ∧ (s 1).val = highest t i := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have next := runRecord t n (by omega : 1 < cap) (step^[i] z) i (by omega) a
      rw [Function.iterate_succ_apply']
      exact ⟨next.1,by rw [next.2,b,highest]⟩
  change (((step^[n%cap]) z) 1).val = _
  rw [Nat.mod_eq_of_lt (show n < cap by omega)]
  exact (run n le_rfl).2

private def scanFull : Query :=
  .counter ⟨1,1,.seq (.repeat .length recordSet) (.set 0 (.reg 1))⟩

private theorem scanFull_eval (t : Input) : scanFull.eval t 0 = highest t t.length := by
  have e : scanFull.eval t 0 = scanPrefix.eval t t.length := rfl
  rw [e,scanPrefix_eval t t.length le_rfl]

/-- The actual divisor bit length, ignoring storage padding. -/
@[no_expose] def normalWidth : Query := .pullback scanFull divisorTape.lengthQuery divisorTape.bitQuery

theorem normalWidth_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    normalWidth.eval (operandTape factors divisor) 0 = divisor.toNat.log2+1 := by
  change scanFull.eval (divisorTape.output _) 0 = _
  rw [show divisorTape.output (operandTape factors divisor) = rawTape divisor from
    divisorTape_output factors divisor,scanFull_eval]
  have len : (rawTape divisor).length = b := by simp [rawTape,Input.ofList]
  rw [len]
  let top := highest (rawTape divisor) b
  have topBound : top ≤ b := highest_le _ _
  have lt : divisor.toNat.log2 < b := by
    have pow := Nat.log2_self_le (Nat.ne_of_gt positive)
    have fits := divisor.isLt
    by_contra h
    exact (not_le_of_gt fits) ((Nat.pow_le_pow_right (by decide) (by omega : b ≤ divisor.toNat.log2)).trans pow)
  have setBit : (rawTape divisor).read divisor.toNat.log2 = true := by
    rw [rawTape_read]
    exact Nat.testBit_log2 (by omega)
  have low : divisor.toNat.log2 < top := by
    by_contra h
    rw [highest_lt_false (rawTape divisor) (by omega) lt] at setBit
    contradiction
  have bit : (rawTape divisor).read (top-1) = true := highest_pos_read _ (by omega)
  rw [rawTape_read] at bit
  have le : top-1 ≤ divisor.toNat.log2 := by
    by_contra h
    have z : divisor.toNat.testBit (top-1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    exact Bool.false_ne_true (z.symm.trans bit)
  omega

private def sourcePrefix : Query := .pullback scanPrefix divisorTape.lengthQuery divisorTape.bitQuery

private theorem sourcePrefix_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : ℕ) (fit : i ≤ b) :
    sourcePrefix.eval (operandTape factors divisor) i = highest (rawTape divisor) i := by
  change scanPrefix.eval (divisorTape.output _) i = _
  rw [show divisorTape.output (operandTape factors divisor) = rawTape divisor from
    divisorTape_output factors divisor,scanPrefix_eval]
  simpa [rawTape,Input.ofList] using fit

private def queryPosition : Query := .counter ⟨0,2,.set 0 .position⟩

private def smallNat (n : ℕ) : Query := .counter ⟨0,1,.set 0 (.const n)⟩

private def originWidth : Query := .reindex normalWidth (smallNat 0)

/-- Low bits of the negated divisor, truncated to the actual binary
normalization width, give the reciprocal gap. -/
@[no_expose] def gapBit : Query :=
  .arithAt .mul (.arithAt .less queryPosition originWidth)
    (.arithAt .mod (.arithAt .add divisorBit (.arithAt .less (smallNat 0) sourcePrefix)) (smallNat 2))

theorem gapBit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : Fin b) (positive : 0 < divisor.toNat) :
    (gapBit.eval (operandTape factors divisor) i.val).testBit 0 =
      (reciprocalBase divisor.toNat-divisor.toNat).testBit i.val := by
  let t := operandTape factors divisor
  let e := divisor.toNat.log2+1
  let g := 2^e-divisor.toNat
  have eLe : e ≤ b := by
    have lower := Nat.log2_self_le (Nat.ne_of_gt positive)
    have bounded := divisor.isLt
    by_contra h
    exact (not_le_of_gt bounded) ((Nat.pow_le_pow_right (by decide)
      (by dsimp [e] at h; omega : b ≤ divisor.toNat.log2)).trans lower)
  have gFit : g < 2^e := by have p := Nat.two_pow_pos e; dsimp [g]; omega
  have idxFit := i.isLt
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have pos : queryPosition.eval t i.val = i.val := by
    change i.val%(t.length+2)^3 = i.val
    apply Nat.mod_eq_of_lt
    have h : t.length+2 ≤ (t.length+2)^3 := by
      simpa using Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 3)
    omega
  have zero : (smallNat 0).eval t i.val = 0 := Nat.zero_mod _
  have two : (smallNat 2).eval t i.val = 2 := Nat.mod_eq_of_lt (by nlinarith : 2 < (t.length+2)^2)
  have ew : originWidth.eval t i.val = e := by
    change normalWidth.eval t ((smallNat 0).eval t i.val) = e
    rw [zero,normalWidth_eval factors divisor positive]
  have raw : divisorBit.eval t i.val = (divisor.getLsbD i.val).toNat := divisorBit_eval factors divisor i
  have pre : sourcePrefix.eval t i.val = highest (rawTape divisor) i.val :=
    sourcePrefix_eval factors divisor i.val i.isLt.le
  change (((if queryPosition.eval t i.val < originWidth.eval t i.val then 1 else 0 : ℕ) *
    ((divisorBit.eval t i.val + (if (smallNat 0).eval t i.val < sourcePrefix.eval t i.val then 1
      else 0)) % (smallNat 2).eval t i.val))).testBit 0 = g.testBit i.val
  rw [pos,ew,raw,pre,zero,two]
  by_cases low : i.val < e
  · rw [ite_eq_left low,Nat.one_mul, Nat.testBit_zero]
    have negNat : (-divisor).toNat = 2^b-divisor.toNat := by
      rw [BitVec.toNat_neg,Nat.mod_eq_of_lt]
      have := Nat.two_pow_pos b
      omega
    have powers : 2^b = 2^(b-e)*2^e := by
      rw [← Nat.pow_add,show b-e+e = b by omega]
    have exactGap : (-divisor).toNat = (2^(b-e)-1)*2^e+g := by
      have atMost : divisor.toNat ≤ 2^e := Nat.lt_log2_self.le
      have posHigh := Nat.two_pow_pos (b-e)
      rw [negNat,powers,show 2^(b-e) = (2^(b-e)-1)+1 by omega,Nat.add_mul,Nat.one_mul]
      dsimp [g]
      omega
    have same : (-divisor).getLsbD i.val = g.testBit i.val := by
      change (-divisor).toNat.testBit i.val = _
      rw [exactGap,Nat.mul_comm (2^(b-e)-1),Nat.testBit_two_pow_mul_add _ gFit]
      simp [low]
    rw [← same,BitVec.getLsbD_neg,decide_eq_true idxFit,Bool.true_and]
    have existsEq : (0 < highest (rawTape divisor) i.val) ↔ ∃ j < i.val, divisor.getLsbD j = true := by
      simpa only [rawTape_read] using highest_pos_iff (rawTape divisor) i.val
    by_cases h : 0 < highest (rawTape divisor) i.val
    · have found := existsEq.mp h
      cases divisor.getLsbD i.val <;> simp [h,found]
    · have absent := fun found => h (existsEq.mpr found)
      rw [decide_eq_false absent]
      cases divisor.getLsbD i.val <;> simp [h]
  · rw [ite_eq_right low,Nat.zero_mul,Nat.zero_testBit]
    exact (Nat.testBit_lt_two_pow (gFit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

end DepthReduction.Uniform.ShorProductReciprocalNormalization
