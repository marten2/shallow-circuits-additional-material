module

public import DepthReduction.Uniform.ShorProductGrid

/-! # Streaming comparison of normalized CRT grids

Two equal-width little-endian tapes are read from their most
significant ends. The first differing bit determines the order. The
running state contains only the width, cursor and comparison outcome.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductGridCompare

open CircuitCode SerializedScan ShorProductGrid ShorProductReconstruct

/-- Read-only little-endian bits of a fixed-width word. -/
def word {d : ℕ} (x : BitVec d) : Input :=
  ⟨d, fun j => x.getLsbD j.val⟩

private def orderCode (x y : ℕ) : ℕ := if x < y then 1 else if y < x then 2 else 0

private theorem orderCode_extend (x y a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    orderCode (2*x+a) (2*y+b) = if orderCode x y = 0 then orderCode a b else orderCode x y := by
  rcases lt_trichotomy x y with h | h | h
  · have k : 2*x+a < 2*y+b := by omega
    simp [orderCode, h, k]
  · subst y
    have k : 2*x+a < 2*x+b ↔ a < b := by omega
    have l : 2*x+b < 2*x+a ↔ b < a := by omega
    simp [orderCode, k, l]
  · have k : 2*y+b < 2*x+a := by omega
    simp [orderCode, h, h.not_gt, k, k.not_gt]

private theorem binarySuffix (x j : ℕ) :
    x/2^j = 2*(x/2^(j+1))+(x.testBit j).toNat := by
  have h : (x.testBit j).toNat = (x/2^j)%2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have b := Nat.mod_lt (x/2^j) (by decide : 0 < 2)
    by_cases z : x/2^j%2 = 0
    · simp [z]
    · have o : x/2^j%2 = 1 := by omega
      simp [o]
  rw [h, pow_succ, ← Nat.div_div_eq_div_mul]
  simpa only [Nat.add_comm] using (Nat.mod_add_div (x/2^j) 2).symm

private def leftBit : Expr 4 := .bit (.reg 2)
private def rightBit : Expr 4 := .bit (.arith .add (.reg 1) (.reg 2))

private def choose : Code 4 :=
  .branch leftBit (.branch rightBit .skip (.set 3 (.const 2)))
    (.branch rightBit (.set 3 (.const 1)) .skip)

private def tick : Code 4 :=
  .seq (.set 2 (.arith .sub (.reg 2) (.const 1)))
    (.branch (.reg 3) .skip choose)

private def start : Code 4 :=
  .seq (.set 1 (.arith .div .length (.const 2))) (.set 2 (.reg 1))

/-- The low bit of the returned outcome decides strict order.
Return values are zero for equality, one for less, two for greater. -/
@[no_expose] def compareWords : Query :=
  .counter ⟨3, 1, .seq start (.seq (.repeat (.reg 1) tick) (.set 0 (.reg 3)))⟩

private theorem word_read {d : ℕ} (x : BitVec d) (j : ℕ) (hi : j < d) :
    (word x).read j = x.toNat.testBit j := by
  rw [Input.read, dite_eq_left (show j < (word x).length from hi)]
  rfl

private theorem choose_correct {cap : ℕ} (input : Input) (pos d j : ℕ)
    (hc : 2 < cap) (s : Fin 4 → Fin cap) (width : (s 1).val = d) (cursor : (s 2).val = j)
    (room : d+j < cap) (equal : (s 3).val = 0) :
    let t := choose.run (by omega : 0 < cap) input pos s
    t 1 = s 1 ∧ t 2 = s 2 ∧
      (t 3).val = orderCode (input.read j).toNat (input.read (d+j)).toNat := by
  have left : (leftBit.eval (by omega : 0 < cap) input pos s).val =
      (input.read j).toNat := by
    have lt : (input.read j).toNat < cap := by
      cases input.read j <;> simp <;> omega
    simp [leftBit, Expr.eval, cursor, Nat.mod_eq_of_lt lt]
  have right : (rightBit.eval (by omega : 0 < cap) input pos s).val =
      (input.read (d+j)).toNat := by
    have lt : (input.read (d+j)).toNat < cap := by
      cases input.read (d+j) <;> simp <;> omega
    simp [rightBit, Expr.eval, Arith.eval, width, cursor, Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt lt]
  simp only [choose, Code.run, left, right]
  cases input.read j <;> cases input.read (d+j) <;>
    simp [Expr.eval, equal, orderCode, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (show 1 < cap by omega)]

private theorem tick_correct {cap : ℕ} (input : Input) (pos d j : ℕ)
    (hc : 2 < cap) (s : Fin 4 → Fin cap) (width : (s 1).val = d) (cursor : (s 2).val = j+1)
    (room : d+j < cap) :
    let t := tick.run (by omega : 0 < cap) input pos s
    (t 1).val = d ∧ (t 2).val = j ∧
      (t 3).val = if (s 3).val = 0 then orderCode (input.read j).toNat (input.read (d+j)).toNat
        else (s 3).val := by
  let a := Function.update s 2 (⟨j, by omega⟩ : Fin cap)
  have move : (Code.set 2 (.arith .sub (.reg 2) (.const 1))).run
      (by omega : 0 < cap) input pos s = a := by
    simp [a, Code.run, Expr.eval, Arith.eval, cursor,
      Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show j < cap by omega)]
  have aw : (a 1).val = d := by simp [a, width]
  have aj : (a 2).val = j := by simp [a]
  have ar : (a 3).val = (s 3).val := by simp [a]
  have branch : tick.run (by omega : 0 < cap) input pos s =
      (Code.branch (.reg 3) .skip choose).run (by omega : 0 < cap) input pos a := by
    change (Code.branch (.reg 3) .skip choose).run _ input pos
      ((Code.set 2 (.arith .sub (.reg 2) (.const 1))).run _ input pos s) = _
    rw [move]
  have test : ((Expr.reg 3).eval (by omega : 0 < cap) input pos a).val = (s 3).val := ar
  rw [branch]
  simp only [Code.run, test]
  by_cases eq : (s 3).val = 0
  · simp only [eq, ite_true]
    obtain ⟨w,c,f⟩ := choose_correct input pos d j hc a aw aj room (ar.trans eq)
    exact ⟨(congrArg Fin.val w).trans aw, (congrArg Fin.val c).trans aj, f⟩
  · simp only [eq, ite_false]
    exact ⟨aw,aj,ar⟩

/-- Exact MSB-first comparison on two concatenated equal-width words. -/
theorem compareWords_eval {d : ℕ} (x y : BitVec d) :
    (compareWords.eval ((word x).append (word y)) 0).testBit 0 =
      decide (x.toNat < y.toNat) := by
  let input := (word x).append (word y)
  let cap := (input.length+2)^2
  have len : input.length = d+d := rfl
  have fit : input.length+2 < cap := by dsimp [cap]; nlinarith
  have hc : 2 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (Code.set 1 (.arith .div .length (.const 2))).run (by omega : 0 < cap) input 0 s
  let b := start.run (by omega : 0 < cap) input 0 s
  have ad : (a 1).val = d := by
    change ((input.length%cap)/(2%cap))%cap = d
    rw [Nat.mod_eq_of_lt (show input.length < cap by omega), Nat.mod_eq_of_lt hc,
      len, ← two_mul, Nat.mul_comm 2 d, Nat.mul_div_left _ (by decide),
      Nat.mod_eq_of_lt (show d < cap by omega)]
  have bw : (b 1).val = d := ad
  have bc : (b 2).val = d := ad
  have br : (b 3).val = 0 := rfl
  let step := tick.run (by omega : 0 < cap) input 0
  have trace (n : ℕ) (small : n ≤ d) :
      let t := step^[n] b
      (t 1).val = d ∧ (t 2).val = d-n ∧
        (t 3).val = orderCode (x.toNat/2^(d-n)) (y.toNat/2^(d-n)) := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
      exact ⟨bw,bc,by rw [br, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt]; decide⟩
    | succ n ih =>
      let u := step^[n] b
      let j := d-(n+1)
      have jlt : j < d := by dsimp [j]; omega
      have adjust : d-n = j+1 := by dsimp [j]; omega
      obtain ⟨w,c,f⟩ := ih (by omega)
      have cur : (u 2).val = j+1 := c.trans adjust
      have cmp : (u 3).val = orderCode (x.toNat/2^(j+1)) (y.toNat/2^(j+1)) := by
        simpa only [adjust] using f
      obtain ⟨w',c',f'⟩ := tick_correct input 0 d j hc u w cur (by omega)
      have one : input.read j = x.toNat.testBit j := by
        rw [show input = (word x).append (word y) from rfl, Input.read_append,
          ite_eq_left (show j < (word x).length from jlt), word_read _ _ jlt]
      have two : input.read (d+j) = y.toNat.testBit j := by
        rw [show input = (word x).append (word y) from rfl, Input.read_append,
          ite_eq_right (show ¬ d+j < (word x).length from by change ¬ d+j < d; omega),
          show d+j-(word x).length = j from Nat.add_sub_cancel_left d j, word_read _ _ jlt]
      rw [Function.iterate_succ_apply']
      refine ⟨w',c',?_⟩
      rw [f', one, two, cmp]
      change _ = orderCode (x.toNat/2^j) (y.toNat/2^j)
      rw [binarySuffix x.toNat j, binarySuffix y.toNat j]
      apply (orderCode_extend _ _ _ _ _ _).symm
      · cases x.toNat.testBit j <;> decide
      · cases y.toNat.testBit j <;> decide
  let t := step^[(b 1).val] b
  have stat : (t 3).val = orderCode x.toNat y.toNat := by
    dsimp only [t]
    rw [bw]
    simpa only [Nat.sub_self,pow_zero,Nat.div_one] using (trace d le_rfl).2.2
  change ((Function.update t 0 (t 3) 0).val).testBit 0 = _
  simp only [Function.update_self, stat, orderCode]
  rcases lt_trichotomy x.toNat y.toNat with h | h | h
  · simp [h]
  · simp [h]
  · simp [h,h.not_gt]


/-- Length of the fractional bit stream, given by the source precision
field. The first unary field is only the row count. -/
def precisionQuery : Query :=
  .counter ⟨2,1,.seq (unary 0 1) (.seq (unary 0 2) (.set 0 (.reg 2)))⟩

theorem precisionQuery_eval (d : ℕ) (rows : List (ℕ × ℕ)) :
    precisionQuery.eval (coefficientTape d rows) 0 = d := by
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  have hcap : 1 < cap := by dsimp [cap]; nlinarith [Nat.zero_le input.length]
  have fit : input.length < cap := by dsimp [cap]; nlinarith [Nat.zero_le input.length]
  let s : Fin 3 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (unary (0 : Fin 3) 1).run (by omega : 0 < cap) input 0 s
  let b := (unary (0 : Fin 3) 2).run (by omega : 0 < cap) input 0 a
  have ha := unary_correct input 0 hcap s 0 1 (by decide) [] (putNat d ++ rows.flatMap pairBits)
    (rows.length+1) (by simp [input, coefficientTape, header, List.append_assoc]) fit rfl
  have hb := unary_correct input 0 hcap a 0 2 (by decide) (putNat (rows.length+1))
    (rows.flatMap pairBits) d rfl fit (by simpa only [List.length_nil, Nat.zero_add] using ha.1)
  change (Function.update b 0 (b 2) 0).val = _
  simpa only [Function.update_self] using hb.2.1

/-- Expose the leading precision-many fractional bits as a virtual
word, each generated on demand from the short pairs. -/
def gridBits : Transducer := ⟨precisionQuery, formattedGridBit⟩

theorem gridBits_output {s : ℕ} (q u : Fin s → ℕ) (d : ℕ)
    (odd : ∀ i, q i%2 = 1) (proper : ∀ i, u i < q i) (bias : s < 2^d) :
    gridBits.output (coefficientTape d (coefficientRows q u)) =
      word (BitVec.ofNat d (fraction q u (2^d))) := by
  let input := coefficientTape d (coefficientRows q u)
  let f := fraction q u (2^d)
  let t := gridBits.output input
  let x := BitVec.ofNat d f
  have actual : x.toNat = f :=
    (BitVec.toNat_ofNat f d).trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)))
  have len : t.length = d := precisionQuery_eval d (coefficientRows q u)
  apply Input.eq_of_read len
  intro j
  by_cases h : j < d
  · have tfit : j < t.length := by rwa [len]
    change t.read j = (word x).read j
    rw [Input.read, dite_eq_left tfit, word_read x j h, actual]
    exact formattedGridBit_eval q u d ⟨j,h⟩ odd proper bias
  · have tfit : ¬ j < t.length := by rwa [len]
    have wfit : ¬ j < (word x).length := h
    change t.read j = (word x).read j
    rw [Input.read, dite_eq_right tfit, Input.read, dite_eq_right wfit]

/-- Compare two equal-width virtual words produced from one source.
Only the two tape producers and the requested read positions enter
the bounded evaluation, never an intermediate binary prefix. -/
def compareVirtual (left right : Transducer) : Query :=
  let pair := left.append right
  .pullback compareWords pair.lengthQuery pair.bitQuery

theorem compareVirtual_eval (left right : Transducer) (input : Input) {d : ℕ}
    (x y : BitVec d) (lx : left.output input = word x) (ry : right.output input = word y) :
    ((compareVirtual left right).eval input 0).testBit 0 = decide (x.toNat < y.toNat) := by
  change (compareWords.eval ((left.append right).output input) 0).testBit 0 = _
  rw [Transducer.append_output, lx, ry]
  exact compareWords_eval x y

/-- The incoming virtual tapes carry short coefficient pairs. Both
fractional bit banks are computed on demand before comparison. -/
def compareFormatted (left right : Transducer) : Query :=
  compareVirtual (gridBits.comp left) (gridBits.comp right)

theorem compareFormatted_eval {s : ℕ} (q u v : Fin s → ℕ) (d : ℕ)
    (odd : ∀ i, q i%2 = 1) (up : ∀ i, u i < q i) (vp : ∀ i, v i < q i)
    (bias : s < 2^d) (left right : Transducer) (input : Input)
    (lx : left.output input = coefficientTape d (coefficientRows q u))
    (ry : right.output input = coefficientTape d (coefficientRows q v)) :
    ((compareFormatted left right).eval input 0).testBit 0 =
      decide (fraction q u (2^d) < fraction q v (2^d)) := by
  have low (a : Fin s → ℕ) : (BitVec.ofNat d (fraction q a (2^d))).toNat = fraction q a (2^d) :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)))
  have h := compareVirtual_eval (gridBits.comp left) (gridBits.comp right) input
    (BitVec.ofNat d (fraction q u (2^d))) (BitVec.ofNat d (fraction q v (2^d)))
    (by rw [Transducer.comp_output, lx, gridBits_output q u d odd up bias])
    (by rw [Transducer.comp_output, ry, gridBits_output q v d odd vp bias])
  simpa only [compareFormatted, low] using h

theorem compareFormatted_workspace (left right : Transducer) :
    ∃ C, ∀ n, (compareFormatted left right).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (compareFormatted left right).workspaceBits_le⟩

open DepthReduction.Exact.CatalyticQFT

/-- Canonical coefficients reduce the streamed fractional comparison
to exact order of the represented integers. -/
theorem compareCRT_eval {s : ℕ} (q : Fin s → ℕ) (d X Y : ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (odd : ∀ i, q i%2 = 1)
    (prec : s*product q < 2^d) (hx : X < product q) (hy : Y < product q)
    (left right : Transducer) (input : Input)
    (lx : left.output input =
      coefficientTape d (coefficientRows q (coefficients q pair (fun i => X%q i))))
    (ry : right.output input =
      coefficientTape d (coefficientRows q (coefficients q pair (fun i => Y%q i)))) :
    ((compareFormatted left right).eval input 0).testBit 0 = decide (X < Y) := by
  have pos (i : Fin s) : 0 < q i := by have := odd i; omega
  have bias : s < 2^d :=
    (Nat.le_mul_of_pos_right s (product_pos q pos)).trans_lt prec
  have proper (A : ℕ) (i : Fin s) : coefficients q pair (fun j => A%q j) i < q i :=
    (maskCRTTable_modEq (q i) (cofactor q i) (A%q i)
      (maskCRTWeight_coprime q pair i) (pos i)).1
  rw [compareFormatted_eval q _ _ d odd (proper X) (proper Y) bias left right input lx ry]
  simp only [fraction_compare q pair pos (2^d) X Y prec hx hy]

/-- Apply the fixed streamed comparison to one extension candidate.
An actual pair of coefficient streams is enough to recognize precisely
the matching new residue. -/
theorem compareExtension_eval {s : ℕ} (q : Fin s → ℕ) (p d X : ℕ) (c : Fin p)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (odd : ∀ i, extensionModuli q p i % 2 = 1)
    (prec : (s+1)*product (extensionModuli q p) < 2^d)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (left right : Transducer) (input : Input)
    (lx : left.output input =
      coefficientTape d (coefficientRows (extensionModuli q p) (coefficients (extensionModuli q p) pair
        (Fin.cases c.val (fun i => X%q i)))))
    (ry : right.output input =
      coefficientTape d (coefficientRows (extensionModuli q p) (coefficients (extensionModuli q p) pair
        (Fin.cases (product q%p) (fun _ => 0))))) :
    ((compareFormatted left right).eval input 0).testBit 0 = decide (c.val = X%p) := by
  let q' := extensionModuli q p
  have pos (i : Fin (s+1)) : 0 < q' i := by
    have h := odd i
    change q' i % 2 = 1 at h
    omega
  have bias : s+1 < 2^d :=
    (Nat.le_mul_of_pos_right (s+1) (product_pos q' pos)).trans_lt prec
  have small (a : Fin (s+1) → ℕ) (i : Fin (s+1)) : coefficients q' pair a i < q' i :=
    (maskCRTTable_modEq (q' i) (cofactor q' i) (a i) (maskCRTWeight_coprime q' pair i) (pos i)).1
  rw [compareFormatted_eval q' _ _ d odd (small _) (small _) bias left right input lx ry]
  have test := basis_extension_test q p (2^d) X pair pos prec proper coprime range c
  dsimp only at test
  simp only [q', test]

end DepthReduction.Uniform.ShorProductGridCompare
