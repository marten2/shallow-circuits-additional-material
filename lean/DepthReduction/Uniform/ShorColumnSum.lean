module

public import DepthReduction.Uniform.ShorPowerTape

/-! # Bounded carries for the sum of a binary word bank

The carry of a column is at most the number of input words. Low-to-high
recomputation of one output bit needs only an index and this bounded
carry, even if the total value is too wide for any work register.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorColumnSum

/-- The number of set bits in one column. -/
def column {r : ℕ} (words : Fin r → ℕ) (i : ℕ) : ℕ :=
  ∑ j, ((words j).testBit i).toNat

/-- Only the bounded carry, not the output prefix, survives each step. -/
def carry {r : ℕ} (words : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (carry words i+column words i)/2

theorem column_le {r : ℕ} (words : Fin r → ℕ) (i : ℕ) :
    column words i ≤ r := by
  calc
    _ ≤ ∑ j : Fin r, (1 : ℕ) := Finset.sum_le_sum fun j _ => by
      cases (words j).testBit i <;> decide
    _ = r := by simp

theorem carry_le {r : ℕ} (words : Fin r → ℕ) (i : ℕ) :
    carry words i ≤ r := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    have b := column_le words i
    simp only [carry]
    omega

private theorem column_word (a i : ℕ) :
    a/2^i = (a.testBit i).toNat+2*(a/2^(i+1)) := by
  have bit : (a.testBit i).toNat = (a/2^i)%2 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h := Nat.mod_lt (a/2^i) (by decide : 0 < 2)
    by_cases z : a/2^i%2 = 0
    · simp [z]
    · have o : a/2^i%2 = 1 := by omega
      simp [o]
  rw [bit, pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ 2).symm

theorem column_decompose {r : ℕ} (words : Fin r → ℕ) (i : ℕ) :
    (∑ j, words j/2^i) = column words i + 2*(∑ j, words j/2^(i+1)) := by
  unfold column
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => column_word (words j) i

/-- The suffixes of all input words plus the carry equal the exact
suffix of the sum. -/
theorem carry_suffix {r : ℕ} (words : Fin r → ℕ) (i : ℕ) :
    carry words i + (∑ j, words j/2^i) = (∑ j, words j)/2^i := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    let q := ∑ j, words j/2^(i+1)
    have eq : (carry words i+column words i)+q*2 = (∑ j, words j)/2^i := by
      rw [column_decompose words i] at ih
      exact (by dsimp [q]; omega)
    have shifted := congrArg (· / 2) eq
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_div_eq_div_mul, ← pow_succ] at shifted
    exact shifted

/-- Recover an individual output bit using only bounded quantities. -/
theorem sum_testBit {r : ℕ} (words : Fin r → ℕ) (i : ℕ) :
    (carry words i+column words i)%2 = ((∑ j, words j).testBit i).toNat := by
  have eq := carry_suffix words i
  rw [column_decompose words i] at eq
  have bit := column_word (∑ j, words j) i
  have shifted : (∑ j, words j)/2^i =
      (carry words i+column words i)+(∑ j, words j/2^(i+1))*2 := by omega
  rw [shifted] at bit
  have parity := congrArg (· % 2) bit
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left] at parity
  exact parity.trans (Nat.mod_eq_of_lt (by cases (∑ j, words j).testBit i <;> decide))


open CircuitCode SerializedScan ShorPowerTape

/-- The common read-only tape format is a unary row count and width,
followed by the low-endian bits of each row. -/
def sumTape {r w : ℕ} (words : Fin r → BitVec w) (tail : List Bool) : Input :=
  factorTape (fun p : Fin r × Fin w => (words p.1).getLsbD p.2.val) tail

private def loadBit : Code 8 :=
  .seq (.set 5 (.arith .add (.reg 5) (.bit (.reg 7))))
    (.set 7 (.arith .add (.reg 7) (.reg 2)))

private def loadColumn : Code 8 :=
  .seq (.set 5 (.const 0))
    (.seq (.set 7 (.arith .add (.reg 0) (.reg 3)))
      (.branch (.arith .less (.reg 3) (.reg 2)) (.repeat (.reg 1) loadBit) .skip))

private def advanceColumn : Code 8 :=
  let total : Expr 8 := .arith .add (.reg 4) (.reg 5)
  .seq loadColumn
    (.seq (.set 6 (.arith .mod total (.const 2)))
      (.seq (.set 4 (.arith .div total (.const 2))) (bump 3)))

/-- Request one output bit of the sum from the raw rows. Earlier
columns are recomputed, and only the carry survives between columns. -/
@[no_expose] def sumBitQuery : Query :=
  .counter ⟨7, 1, .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.repeat (.arith .add .position (.const 1)) advanceColumn)
      (.set 0 (.reg 6))))⟩

private def countPrefix (input : Input) (start width n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (input.read (start+j*width)).toNat

private theorem countPrefix_le (input : Input) (start width n : ℕ) :
    countPrefix input start width n ≤ n := by
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1 : ℕ) := Finset.sum_le_sum fun j _ => by
      cases input.read (start+j*width) <;> decide
    _ = _ := by simp

private theorem loadBit_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 1 < cap) (s : Fin 8 → Fin cap) (sum address width : ℕ)
    (sSum : (s 5).val = sum) (sAddress : (s 7).val = address) (sWidth : (s 2).val = width)
    (fit : sum+1 < cap) (addrFit : address+width < cap) :
    let t := loadBit.run (by omega : 0 < cap) input pos s
    (t 5).val = sum+(input.read address).toNat ∧ (t 7).val = address+width ∧
      ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  have h : (input.read address).toNat ≤ 1 := by cases input.read address <;> decide
  simp only [loadBit, Code.run, Expr.eval, Arith.eval,
    Function.update_of_ne (by decide : (7 : Fin 8) ≠ 5),
    Function.update_of_ne (by decide : (2 : Fin 8) ≠ 5),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 7), Function.update_self,
    sSum, sAddress, sWidth, Nat.mod_eq_of_lt (show (input.read address).toNat < cap by omega),
    Nat.mod_eq_of_lt (show sum+(input.read address).toNat < cap by omega),
    Nat.mod_eq_of_lt addrFit]
  refine ⟨trivial, trivial, fun k k5 k7 => ?_⟩
  simp only [Function.update_of_ne k5, Function.update_of_ne k7]

private theorem loadBits_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 8 → Fin cap) (base width count : ℕ)
    (sSum : (s 5).val = 0) (sAddress : (s 7).val = base) (sWidth : (s 2).val = width)
    (fit : count < cap) (addrFit : base+count*width < cap) :
    let t := (loadBit.run (by omega : 0 < cap) input pos)^[count] s
    (t 5).val = countPrefix input base width count ∧
      ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  let step := loadBit.run (by omega : 0 < cap) input pos
  have loop (n : ℕ) (bound : n ≤ count) :
      let t := step^[n] s
      (t 5).val = countPrefix input base width n ∧ (t 7).val = base+n*width ∧
        ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
    induction n with
    | zero => simp [sSum, sAddress, countPrefix]
    | succ n ih =>
      let u := step^[n] s
      have hu := ih (by omega)
      have sn : (u 5).val = countPrefix input base width n := hu.1
      have an : (u 7).val = base+n*width := hu.2.1
      have wn : (u 2).val = width :=
        (congrArg Fin.val (hu.2.2 2 (by decide) (by decide))).trans sWidth
      have room : base+n*width+width < cap := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right width bound) base).trans_lt addrFit
      have accum := countPrefix_le input base width n
      obtain ⟨out, next, frame⟩ := loadBit_correct input pos hc u
        (countPrefix input base width n) (base+n*width) width sn an wn (by omega) room
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, fun k k5 k7 => (frame k k5 k7).trans (hu.2.2 k k5 k7)⟩
      · simpa only [countPrefix, Finset.sum_range_succ] using out
      · simpa only [Nat.succ_mul, Nat.add_assoc] using next
  exact ⟨(loop count le_rfl).1, (loop count le_rfl).2.2⟩

private theorem loadColumn_correct {cap r w : ℕ} (words : Fin r → BitVec w)
    (tail : List Bool) (pos i : ℕ) (hc : 1 < cap) (s : Fin 8 → Fin cap)
    (start : (s 0).val = r+w+2) (rows : (s 1).val = r) (width : (s 2).val = w)
    (idx : (s 3).val = i) (rFit : r < cap) (addrFit : r+w+2+i+r*w < cap) :
    let input := sumTape words tail
    let t := loadColumn.run (by omega : 0 < cap) input pos s
    (t 5).val = column (fun j => (words j).toNat) i ∧
      ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  let input := sumTape words tail
  let init : Fin 8 → Fin cap := Function.update s 5 ⟨0, by omega⟩
  let placed := Function.update init 7 (⟨r+w+2+i, by omega⟩ : Fin cap)
  have frame (k : Fin 8) (k5 : k ≠ 5) (k7 : k ≠ 7) : placed k = s k := by
    simp [placed, init, Function.update_of_ne k5, Function.update_of_ne k7]
  have prep : ((Code.set 7 (.arith .add (.reg 0) (.reg 3))).run (by omega : 0 < cap)
      input pos init) = placed := by
    simp only [Code.run, Expr.eval, Arith.eval, init, placed,
      Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5),
      Function.update_of_ne (by decide : (3 : Fin 8) ≠ 5), start, idx,
      Nat.mod_eq_of_lt (show r+w+2+i < cap by omega)]
  have setup : loadColumn.run (by omega : 0 < cap) input pos s =
      ((Code.branch (.arith .less (.reg 3) (.reg 2)) (.repeat (.reg 1) loadBit) .skip).run
        (by omega : 0 < cap) input pos placed) := prep ▸ rfl
  have pcol : (placed 3).val = i :=
    (congrArg Fin.val (frame _ (by decide) (by decide))).trans idx
  have pwidth : (placed 2).val = w :=
    (congrArg Fin.val (frame _ (by decide) (by decide))).trans width
  have prows : (placed 1).val = r :=
    (congrArg Fin.val (frame _ (by decide) (by decide))).trans rows
  have pzero : (placed 5).val = 0 := by simp [placed, init]
  have paddr : (placed 7).val = r+w+2+i := by simp [placed]
  change ((loadColumn.run _ input pos s) 5).val = _ ∧ _
  rw [setup]
  have test : ((Expr.arith .less (.reg 3) (.reg 2)).eval (by omega : 0 < cap)
      input pos placed).val = if i < w then 1 else 0 := by
    change (Arith.eval .less (placed 3).val (placed 2).val) % cap = _
    rw [pcol, pwidth]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt hc]
  simp only [Code.run, test]
  by_cases inWidth : i < w
  · have run := loadBits_correct input pos hc placed (r+w+2+i) w r pzero paddr pwidth rFit addrFit
    have identified : countPrefix input (r+w+2+i) w r =
        column (fun j => (words j).toNat) i := by
      rw [countPrefix, column, ← Fin.sum_univ_eq_sum_range
        (fun j => (input.read (r+w+2+i+j*w)).toNat) r]
      apply Finset.sum_congr rfl
      intro k _
      let j := k.val
      let b : Fin w := ⟨i,inWidth⟩
      have lookup := factorTape_read
        (fun p : Fin r × Fin w => (words p.1).getLsbD p.2.val) tail k b
      have loc : r+w+2+i+j*w = r+w+2+w*k.val+b.val := by
        simp [j,b,Nat.mul_comm j w,Nat.add_right_comm]
      rw [loc]
      change ((factorTape (fun p : Fin r × Fin w => (words p.1).getLsbD p.2.val) tail).read
        (r+w+2+w*k.val+b.val)).toNat = _
      rw [lookup]
      rfl
    simp only [inWidth, ite_true, Nat.one_ne_zero, ite_false, Expr.eval, prows]
    exact ⟨run.1.trans identified, fun k k5 k7 => (run.2 k k5 k7).trans (frame k k5 k7)⟩
  · have z (j : Fin r) : (words j).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow ((words j).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [inWidth, ite_false, ite_true, pzero, column, z,
      Bool.toNat_false, Finset.sum_const_zero]
    exact ⟨trivial, frame⟩


private def Ready {cap r w : ℕ} (words : Fin r → BitVec w) (i : ℕ)
    (s : Fin 8 → Fin cap) : Prop :=
  (s 0).val = r+w+2 ∧ (s 1).val = r ∧ (s 2).val = w ∧ (s 3).val = i ∧
    (s 4).val = carry (fun j => (words j).toNat) i

private theorem advanceColumn_correct {cap r w : ℕ} (words : Fin r → BitVec w)
    (tail : List Bool) (pos i : ℕ) (hc : 2 < cap) (s : Fin 8 → Fin cap)
    (init : Ready words i s) (fit : 2*r < cap)
    (addrFit : r+w+2+i+r*w < cap) (next : i+1 < cap) :
    let input := sumTape words tail
    let t := advanceColumn.run (by omega : 0 < cap) input pos s
    Ready words (i+1) t ∧ (t 6).val = ((∑ j, (words j).toNat).testBit i).toNat := by
  let input := sumTape words tail
  let a := loadColumn.run (by omega : 0 < cap) input pos s
  let f : Fin r → ℕ := fun j => (words j).toNat
  obtain ⟨base, rows, width, idx, cy⟩ := init
  have ha := loadColumn_correct words tail pos i (by omega) s base rows width idx (by omega) addrFit
  let v := carry f i+column f i
  have vfit : v < cap :=
    (Nat.add_le_add (carry_le f i) (column_le f i)).trans_lt (by omega)
  have av : (a 4).val+(a 5).val = v := by
    have x : (a 4).val = carry f i :=
      (congrArg Fin.val (ha.2 4 (by decide) (by decide))).trans cy
    exact congrArg₂ (· + ·) x ha.1
  let u := advanceColumn.run (by omega : 0 < cap) input pos s
  let b := Function.update a 6 (⟨v%2, (Nat.mod_lt _ (by decide)).trans hc⟩ : Fin cap)
  let c := Function.update b 4 (⟨v/2, (Nat.div_le_self _ _).trans_lt vfit⟩ : Fin cap)
  have p : (c 3).val = i := by
    simp only [c, b, Function.update_of_ne (by decide : (3 : Fin 8) ≠ 4),
      Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6)]
    exact (congrArg Fin.val (ha.2 3 (by decide) (by decide))).trans idx
  have vb : (b 4).val+(b 5).val = v := by
    simp only [b, Function.update_of_ne (by decide : (4 : Fin 8) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6)]
    exact av
  have first : (Code.set 6 (.arith .mod (.arith .add (.reg 4) (.reg 5)) (.const 2))).run
      (by omega : 0 < cap) input pos a = b := by
    simp [Code.run, Expr.eval, Arith.eval, b, av, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt vfit, Nat.mod_eq_of_lt ((Nat.mod_lt v (by decide)).trans hc)]
  have second : (Code.set 4 (.arith .div (.arith .add (.reg 4) (.reg 5)) (.const 2))).run
      (by omega : 0 < cap) input pos b = c := by
    simp [Code.run, Expr.eval, Arith.eval, c, vb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt vfit, Nat.mod_eq_of_lt ((Nat.div_le_self v 2).trans_lt vfit)]
  have third : (bump (3 : Fin 8)).run (by omega : 0 < cap) input pos c =
      Function.update c 3 ⟨i+1,next⟩ := by
    simp [bump, Code.run, Expr.eval, Arith.eval, p, Nat.mod_eq_of_lt next,
      Nat.mod_eq_of_lt (show 1 < cap by omega)]
  have ud : u = Function.update c 3 ⟨i+1,next⟩ := by
    change (bump (3 : Fin 8)).run (by omega : 0 < cap) input pos
      ((Code.set 4 (.arith .div (.arith .add (.reg 4) (.reg 5)) (.const 2))).run
        (by omega : 0 < cap) input pos
        ((Code.set 6 (.arith .mod (.arith .add (.reg 4) (.reg 5)) (.const 2))).run
          (by omega : 0 < cap) input pos a)) = _
    rw [first, second, third]
  have keep (k : Fin 8) (k3 : k ≠ 3) (k4 : k ≠ 4) (k6 : k ≠ 6) : u k = c k ∧ c k = a k := by
    simp only [ud, c, b, Function.update_of_ne k3, Function.update_of_ne k4, Function.update_of_ne k6,
      and_self]
  have head (k : Fin 8) (k3 : k ≠ 3) (k4 : k ≠ 4) (k5 : k ≠ 5) (k6 : k ≠ 6) (k7 : k ≠ 7) :
      u k = s k := by
    obtain ⟨uc, ca⟩ := keep k k3 k4 k6
    exact uc.trans (ca.trans (ha.2 k k5 k7))
  refine ⟨⟨(congrArg Fin.val (head 0 (by decide) (by decide) (by decide) (by decide) (by decide))).trans base,
    (congrArg Fin.val (head 1 (by decide) (by decide) (by decide) (by decide) (by decide))).trans rows,
    (congrArg Fin.val (head 2 (by decide) (by decide) (by decide) (by decide) (by decide))).trans width,
    ?_, ?_⟩, ?_⟩
  · change (u 3).val = _
    simp [ud]
  · change (u 4).val = _
    rw [ud,Function.update_of_ne (by decide : (4 : Fin 8) ≠ 3)]
    simp [c, carry, v, f]
  · change (u 6).val = _
    rw [ud, Function.update_of_ne (by decide : (6 : Fin 8) ≠ 3)]
    rw [show c 6 = b 6 from Function.update_of_ne (by decide : (6 : Fin 8) ≠ 4) ..]
    change (Function.update a 6 (⟨v%2, _⟩ : Fin cap) 6).val = _
    simpa only [Function.update_self] using sum_testBit f i

/-- This fixed query computes any requested sum bit through the tape
length, including the whole carry beyond the stored row width. -/
theorem sumBitQuery_eval {r w : ℕ} (words : Fin r → BitVec w) (tail : List Bool) (i : ℕ)
    (small : i ≤ (sumTape words tail).length) :
    sumBitQuery.eval (sumTape words tail) i = ((∑ j, (words j).toNat).testBit i).toNat := by
  let input := sumTape words tail
  let L := input.length
  let cap := (L+2)^2
  have size : L = r+w+2+r*w+tail.length := factorTape_length ..
  change i ≤ L at small
  have capBound : 2*L+2 < cap := by dsimp [cap]; nlinarith
  have hc : 2 < cap := by omega
  have fits : input.length < cap := by change L < cap; omega
  have posLt : i < cap := by omega
  let init : Fin 8 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (unary (0 : Fin 8) 1).run (by omega : 0 < cap) input i init
  let b := (unary (0 : Fin 8) 2).run (by omega : 0 < cap) input i a
  let payload := List.ofFn ((fun p : Fin r × Fin w => (words p.1).getLsbD p.2.val) ∘ finProdFinEquiv.symm) ++ tail
  have tape : input = Input.ofList (putNat r ++ putNat w ++ payload) := by
    simp [input, sumTape, factorTape, payload, List.append_assoc]
  have ha := unary_correct input i (by omega) init 0 1 (by decide) [] (putNat w ++ payload)
    r (by simpa only [List.nil_append, List.append_assoc] using tape) fits rfl
  have hb := unary_correct input i (by omega) a 0 2 (by decide) (putNat r) payload
    w tape fits (by simpa only [List.length_nil, Nat.zero_add] using ha.1)
  have bbase : (b 0).val = r+w+2 := by
    have h : (b 0).val = (putNat r).length+(putNat w).length := hb.1
    simp only [putNat,List.length_append,List.length_replicate,List.length_singleton] at h
    omega
  have br : (b 1).val = r := (congrArg Fin.val (hb.2.2 1 (by decide) (by decide))).trans ha.2.1
  have keep (k : Fin 8) (k0 : k ≠ 0) (k1 : k ≠ 1) (k2 : k ≠ 2) : b k = init k :=
    (hb.2.2 k k0 k2).trans (ha.2.2 k k0 k1)
  have ready : Ready words 0 b := ⟨bbase, br, hb.2.1,
    congrArg Fin.val (keep 3 (by decide) (by decide) (by decide)),
    congrArg Fin.val (keep 4 (by decide) (by decide) (by decide))⟩
  let step := advanceColumn.run (by omega : 0 < cap) input i
  have iter (j : ℕ) (hj : j ≤ i) : Ready words j (step^[j] b) := by
    induction j with
    | zero => exact ready
    | succ j ih =>
      have rj := ih (by omega)
      have h := advanceColumn_correct words tail i j hc (step^[j] b) rj (by omega)
        (by omega) (by omega)
      rw [Function.iterate_succ_apply']
      exact h.1
  have end_ : ((step^[i+1] b) 6).val = ((∑ j, (words j).toNat).testBit i).toNat := by
    rw [Function.iterate_succ_apply']
    exact (advanceColumn_correct words tail i i hc (step^[i] b) (iter i le_rfl) (by omega)
      (by omega) (by omega)).2
  let count : Expr 8 := .arith .add .position (.const 1)
  have c : (count.eval (by omega : 0 < cap) input i b).val = i+1 := by
    simp [count, Expr.eval, Arith.eval, Nat.mod_eq_of_lt posLt,
      Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show i+1 < cap by omega)]
  let out := step^[(count.eval (by omega : 0 < cap) input i b).val] b
  change (Function.update out 0 (out 6) 0).val = _
  change (Function.update (step^[(count.eval (by omega : 0 < cap) input i b).val] b) 0
    ((step^[(count.eval (by omega : 0 < cap) input i b).val] b) 6) 0).val = _
  rw [c, Function.update_self, end_]

theorem sumBitQuery_workspace :
    ∃ C, ∀ size, sumBitQuery.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, sumBitQuery.workspaceBits_le⟩

end DepthReduction.Uniform.ShorColumnSum
