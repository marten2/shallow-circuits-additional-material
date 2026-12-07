module

public import DepthReduction.Uniform.ShorProductReconstruct
public import DepthReduction.Uniform.CounterEmission

/-! # Virtual CRT quotient grid from small input pairs

The original tape consists only of unary row/precision dimensions and
short modulus/coefficient pairs. Each quotient bit is generated from
a bounded doubling recurrence when the sum query requests it.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductGrid

open CircuitCode SerializedScan ShorProductReconstruct

/-- Only short inputs, in modulus-then-coefficient order. -/
def pairBits (a : ℕ × ℕ) : List Bool := putNat a.1 ++ putNat a.2

def header (s d : ℕ) : List Bool := putNat (s+1) ++ putNat d

def coefficientTape (d : ℕ) (rows : List (ℕ × ℕ)) : Input :=
  Input.ofList (header rows.length d ++ rows.flatMap pairBits)

private def readHeader : Code 8 := .seq (unary 0 1) (unary 0 2)

private theorem readHeader_correct {cap : ℕ} (d pos : ℕ) (rows : List (ℕ × ℕ))
    (hc : 1 < cap) (fit : (coefficientTape d rows).length < cap) (s : Fin 8 → Fin cap)
    (start : (s 0).val = 0) :
    let t := readHeader.run (by omega : 0 < cap) (coefficientTape d rows) pos s
    (t 0).val = (header rows.length d).length ∧ (t 1).val = rows.length+1 ∧ (t 2).val = d := by
  let input := coefficientTape d rows
  let a := (unary (0 : Fin 8) 1).run (by omega : 0 < cap) input pos s
  let b := (unary (0 : Fin 8) 2).run (by omega : 0 < cap) input pos a
  have h₁ := unary_correct input pos hc s 0 1 (by decide) [] (putNat d ++ rows.flatMap pairBits)
    (rows.length+1) (by simp [input, coefficientTape, header, List.append_assoc]) fit
    (by simpa only [List.length_nil] using start)
  have h₂ := unary_correct input pos hc a 0 2 (by decide) (putNat (rows.length+1))
    (rows.flatMap pairBits) d rfl fit (by simpa only [List.length_nil, Nat.zero_add] using h₁.1)
  change (b 0).val = _ ∧ (b 1).val = _ ∧ (b 2).val = _
  exact ⟨by simpa only [header, List.length_append] using h₂.1,
    (congrArg Fin.val (h₂.2.2 1 (by decide) (by decide))).trans h₁.2.1, h₂.2.1⟩

private def readPair : Code 8 := .seq (unary 0 5) (unary 0 6)

private theorem readPair_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (fit : input.length < cap) (a : ℕ × ℕ) (before after : List Bool)
    (s : Fin 8 → Fin cap) (tape : input = Input.ofList (before ++ pairBits a ++ after))
    (start : (s 0).val = before.length) :
    let t := readPair.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length+(pairBits a).length ∧ (t 5).val = a.1 ∧ (t 6).val = a.2 ∧
      ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 6 → t i = s i := by
  let u := (unary (0 : Fin 8) 5).run (by omega : 0 < cap) input pos s
  let v := (unary (0 : Fin 8) 6).run (by omega : 0 < cap) input pos u
  have h₁ := unary_correct input pos hc s 0 5 (by decide) before (putNat a.2 ++ after)
    a.1 (by simpa only [pairBits, List.append_assoc] using tape) fit start
  have h₂ := unary_correct input pos hc u 0 6 (by decide) (before ++ putNat a.1)
    after a.2 (by simpa only [pairBits, List.append_assoc] using tape) fit
    (by simpa only [List.length_append] using h₁.1)
  change (v 0).val = _ ∧ (v 5).val = _ ∧ (v 6).val = _ ∧ _
  exact ⟨by simpa only [pairBits, List.length_append, Nat.add_assoc] using h₂.1,
    (congrArg Fin.val (h₂.2.2 5 (by decide) (by decide))).trans h₁.2.1, h₂.2.1,
    fun i i0 i5 i6 => (h₂.2.2 i i0 i6).trans (h₁.2.2 i i0 i5)⟩

private theorem readPairAt_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (fit : input.length < cap) (a : ℕ × ℕ) (before after : List Bool)
    (prior : List (ℕ × ℕ)) (s : Fin 8 → Fin cap)
    (tape : input = Input.ofList (before ++ prior.flatMap pairBits ++ pairBits a ++ after))
    (start : (s 0).val = before.length) :
    let t := (readPair.run (by omega : 0 < cap) input pos)^[prior.length+1] s
    (t 5).val = a.1 ∧ (t 6).val = a.2 ∧
      ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 6 → t i = s i := by
  have sr := SerializedScan.repeat_correct input pos (by omega : 0 < cap) readPair 0
    (fun i => i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 6) pairBits
    (fun r pre post u t h => by
      obtain ⟨cur, _, _, frame⟩ := readPair_correct input pos hc fit r pre post u t h
      exact ⟨cur, fun i hi => frame i hi.1 hi.2.1 hi.2.2⟩)
    prior before (pairBits a ++ after) s (by simpa only [List.append_assoc] using tape) start
  have h := readPair_correct input pos hc fit a (before ++ prior.flatMap pairBits) after
    ((readPair.run (by omega : 0 < cap) input pos)^[prior.length] s) tape
    (by simpa only [List.length_append] using sr.1)
  rw [Function.iterate_succ_apply']
  exact ⟨h.2.1, h.2.2.1, fun i h0 h5 h6 => (h.2.2.2 i h0 h5 h6).trans (sr.2 i ⟨h0,h5,h6⟩)⟩

private def halve : Code 8 := .set 6 (.arith .div (.reg 6) (.const 2))
private def doubleMod : Code 8 :=
  .set 6 (.arith .mod (.arith .add (.reg 6) (.reg 6)) (.reg 5))

private def biasBit : Code 8 :=
  .seq (.set 6 (.arith .sub (.reg 1) (.const 1)))
    (.seq (.repeat (.reg 4) halve) (.set 0 (.arith .mod (.reg 6) (.const 2))))

private def rowBit : Code 8 :=
  .seq (.repeat (.reg 3) readPair)
    (.seq (.set 6 (.arith .mod (.reg 6) (.reg 5)))
      (.seq (.repeat (.arith .sub (.reg 2) (.reg 4)) doubleMod)
        (.set 0 (.arith .mod (.reg 6) (.const 2)))))

private def matrixBody : Code 8 :=
  .seq (.set 3 (.arith .div .position (.reg 2)))
    (.seq (.set 4 (.arith .mod .position (.reg 2)))
      (.branch (.reg 3) rowBit biasBit))

/-- This query returns a rectangular bit address computed against the
row-major output grid. No source row stores any precomputed quotient. -/
@[no_expose] def matrixBit : Query :=
  .counter ⟨7, 1, .seq readHeader matrixBody⟩

@[no_expose] def matrixLength : Query :=
  .counter ⟨7, 1, .seq readHeader (.set 0 (.arith .mul (.reg 1) (.reg 2)))⟩

@[no_expose] def headerLength : Query := .counter ⟨7, 1, readHeader⟩

/-- Copy the two dimensions as a bounded prefix, then append the
virtually generated matrix. -/
def formatGrid : Transducer :=
  (⟨headerLength,.counter ⟨0,1,.set 0 (.bit .position)⟩⟩ : Transducer).append
    ⟨matrixLength,matrixBit⟩

private theorem fits (d : ℕ) (rows : List (ℕ × ℕ)) :
    let L := (coefficientTape d rows).length
    let c := (L+2)^2
    L < c ∧ 2*L+2 < c ∧ rows.length+1+d < L ∧
      (rows.length+1)*d < c := by
  let L := (coefficientTape d rows).length
  have le : rows.length+1+d+2 ≤ L := by
    simp [L, coefficientTape, header, Input.ofList, putNat]
    omega
  have m := Nat.mul_le_mul (show rows.length+1 ≤ L by omega) (show d ≤ L by omega)
  dsimp only
  change L < (L+2)^2 ∧ 2*L+2 < (L+2)^2 ∧ rows.length+1+d < L ∧
    (rows.length+1)*d < (L+2)^2
  exact ⟨by nlinarith, by nlinarith, by omega, by nlinarith⟩

theorem matrixLength_eval (d : ℕ) (rows : List (ℕ × ℕ)) :
    matrixLength.eval (coefficientTape d rows) 0 = (rows.length+1)*d := by
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  obtain ⟨h, two, _, prod⟩ := fits d rows
  change input.length < cap at h
  change 2*input.length+2 < cap at two
  let s : Fin 8 → Fin cap := fun _ => ⟨0, by omega⟩
  let t := readHeader.run (by omega : 0 < cap) input 0 s
  have ht := readHeader_correct d 0 rows (by omega) h s rfl
  change ((t 1).val*(t 2).val)%cap = _
  exact (congrArg (· % cap) (congrArg₂ (· * ·) ht.2.1 ht.2.2)).trans
    (Nat.mod_eq_of_lt prod)

theorem headerLength_eval (d pos : ℕ) (rows : List (ℕ × ℕ)) :
    headerLength.eval (coefficientTape d rows) pos = (header rows.length d).length := by
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  obtain ⟨h, two, _, _⟩ := fits d rows
  change input.length < cap at h
  change 2*input.length+2 < cap at two
  let s : Fin 8 → Fin cap := fun _ => ⟨0, by omega⟩
  exact (readHeader_correct d pos rows (by omega) h s rfl).1


private theorem parity_mod (a : ℕ) : (a%2).testBit 0 = a.testBit 0 := by
  simp only [Nat.testBit_zero,Nat.mod_mod]

private theorem halve_iter {cap : ℕ} (input : Input) (pos : ℕ) (hc : 2 < cap)
    (state : Fin 8 → Fin cap) (n : ℕ) :
    (((halve.run (by omega : 0 < cap) input pos)^[n] state) 6).val =
      (state 6).val / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let t := (halve.run (by omega : 0 < cap) input pos)^[n] state
    have before : (t 6).val = (state 6).val / 2^n := ih
    have small := (Nat.div_le_self (t 6).val 2).trans_lt (t 6).isLt
    change ((halve.run _ input pos t) 6).val = _
    simp only [halve, Code.run, Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hc]
    change (t 6).val / 2 % cap = _
    rw [Nat.mod_eq_of_lt small, before, Nat.div_div_eq_div_mul, pow_succ]

private theorem double_iter {cap : ℕ} (input : Input) (pos q u : ℕ) (hc : 1 < cap)
    (positive : 0 < q) (fit : 2*q < cap) (state : Fin 8 → Fin cap)
    (hq : (state 5).val = q) (hu : (state 6).val = u%q) (n : ℕ) :
    let t := (doubleMod.run (by omega : 0 < cap) input pos)^[n] state
    (t 5).val = q ∧ (t 6).val = (2^n*u)%q := by
  induction n with
  | zero => simp [hq, hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let t := (doubleMod.run (by omega : 0 < cap) input pos)^[n] state
    have tq : (t 5).val = q := ih.1
    have tu : (t 6).val = (2^n*u)%q := ih.2
    have spent : (t 6).val < q := by rw [tu]; exact Nat.mod_lt _ positive
    have h₂ : (t 6).val+(t 6).val < cap := by omega
    have c₂ : ((t 6).val+(t 6).val)%q < cap := (Nat.mod_lt _ positive).trans (by omega)
    have modEq : (2*((2^n*u)%q))%q = (2*(2^n*u))%q :=
      (Nat.ModEq.refl 2).mul (Nat.mod_modEq (2^n*u) q)
    change ((doubleMod.run _ input pos t) 5).val = q ∧
      ((doubleMod.run _ input pos t) 6).val = _
    simp only [doubleMod, Code.run, Expr.eval, Arith.eval, Function.update_self,
      Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6), tq, true_and]
    change ((t 6).val+(t 6).val)%cap%q%cap = _
    rw [Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt c₂, tu, ← two_mul, modEq, pow_succ]
    congr 1
    ring

private theorem biasBit_correct {cap : ℕ} (input : Input) (pos s j : ℕ) (hc : 2 < cap)
    (state : Fin 8 → Fin cap) (count : (state 1).val = s+1)
    (idx : (state 4).val = j) :
    ((biasBit.run (by omega : 0 < cap) input pos state 0).val).testBit 0 = s.testBit j := by
  have small : s < cap := by have := (state 1).isLt; omega
  let init := (Code.set 6 (.arith .sub (.reg 1) (.const 1))).run
    (by omega : 0 < cap) input pos state
  have init6 : (init 6).val = s := by
    simp [init, Code.run, Expr.eval, Arith.eval, count, Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt small]
  have init4 : (init 4).val = j := idx
  let t := (halve.run (by omega : 0 < cap) input pos)^[(init 4).val] init
  have value : (t 6).val = s / 2^j := by
    dsimp only [t]
    rw [init4, halve_iter input pos hc, init6]
  have limit : (s / 2^j)%2 < cap := (Nat.mod_lt _ (by decide)).trans hc
  change ((Function.update t 0 ((Expr.arith .mod (.reg 6) (.const 2)).eval
    (by omega : 0 < cap) input pos t) 0).val).testBit 0 = _
  simp only [Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hc, value,
    Nat.mod_eq_of_lt limit, parity_mod, Nat.testBit_div_two_pow, Nat.zero_add]

private theorem rowBit_correct {cap : ℕ} (input : Input) (pos d j q u : ℕ) (hc : 2 < cap)
    (fit : input.length < cap) (big : 2*input.length+2 < cap) (low : j < d)
    (odd : q%2 = 1) (before after : List Bool) (prior : List (ℕ × ℕ)) (state : Fin 8 → Fin cap)
    (tape : input = Input.ofList (before ++ prior.flatMap pairBits ++ pairBits (q,u) ++ after))
    (cursor : (state 0).val = before.length) (precision : (state 2).val = d)
    (ridx : (state 3).val = prior.length+1) (idx : (state 4).val = j) :
    ((rowBit.run (by omega : 0 < cap) input pos state 0).val).testBit 0 =
      ((2^d*u)/q).testBit j := by
  have qpos : 0 < q := by omega
  have qsmall : q < input.length := by
    rw [tape]
    simp only [Input.ofList, pairBits, putNat, List.length_append, List.length_replicate, List.length_singleton]
    omega
  let loaded := (readPair.run (by omega : 0 < cap) input pos)^[(state 3).val] state
  have h : (loaded 5).val = q ∧ (loaded 6).val = u ∧
      ∀ k, k ≠ 0 → k ≠ 5 → k ≠ 6 → loaded k = state k := by
    dsimp only [loaded]
    rw [ridx]
    exact readPairAt_correct input pos (by omega) fit (q,u) before after prior state tape cursor
  let init := (Code.set 6 (.arith .mod (.reg 6) (.reg 5))).run
    (by omega : 0 < cap) input pos loaded
  have iq : (init 5).val = q := h.1
  have iu : (init 6).val = u%q := by
    simp [init, Code.run, Expr.eval, Arith.eval, h.1, h.2.1,
      Nat.mod_eq_of_lt ((Nat.mod_lt u qpos).trans (by omega : q < cap))]
  have id : (init 2).val = d :=
    (congrArg Fin.val (h.2.2 2 (by decide) (by decide) (by decide))).trans precision
  have ij : (init 4).val = j :=
    (congrArg Fin.val (h.2.2 4 (by decide) (by decide) (by decide))).trans idx
  let count : Expr 8 := .arith .sub (.reg 2) (.reg 4)
  have number : (count.eval (by omega : 0 < cap) input pos init).val = d-j := by
    have dsmall : d < cap := id ▸ (init 2).isLt
    simp [count, Expr.eval, Arith.eval, id, ij, Nat.mod_eq_of_lt (by omega : d-j < cap)]
  let t := (doubleMod.run (by omega : 0 < cap) input pos)^[
    (count.eval (by omega : 0 < cap) input pos init).val] init
  have val : (t 6).val = (2^(d-j)*u)%q := by
    dsimp only [t]
    rw [number]
    exact (double_iter input pos q u (by omega) qpos (by omega) init iq iu (d-j)).2
  change ((Function.update t 0 ((Expr.arith .mod (.reg 6) (.const 2)).eval
    (by omega : 0 < cap) input pos t) 0).val).testBit 0 = _
  simp only [Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hc, val,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < (2 : ℕ))).trans hc), parity_mod]
  exact (quotient_grid_bit q u d j odd low).symm

private theorem matrixBody_correct {cap : ℕ} (input : Input) (pos d r j : ℕ) (hc : 2 < cap)
    (hp : pos < cap) (hd : 0 < d) (rowFit : r < cap) (low : j < d)
    (packed : pos = r*d+j) (state : Fin 8 → Fin cap) (width : (state 2).val = d) :
    let located := Function.update
      (Function.update state 3 (⟨r,rowFit⟩ : Fin cap)) 4
        (⟨j, low.trans (width ▸ (state 2).isLt)⟩ : Fin cap)
    matrixBody.run (by omega : 0 < cap) input pos state =
      if r = 0 then biasBit.run (by omega : 0 < cap) input pos located
      else rowBit.run (by omega : 0 < cap) input pos located := by
  have pj : j < cap := low.trans (width ▸ (state 2).isLt)
  have ip : pos/d = r := by
    rw [packed, Nat.mul_comm r d, Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt low, zero_add]
  have jp : pos%d = j := by
    rw [packed, Nat.mul_comm r d, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
  let a := Function.update state 3 (⟨r,rowFit⟩ : Fin cap)
  let b := Function.update a 4 (⟨j,pj⟩ : Fin cap)
  have one : (Code.set 3 (.arith .div .position (.reg 2))).run
      (by omega : 0 < cap) input pos state = a := by
    simp [a, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hp, width, ip, Nat.mod_eq_of_lt rowFit]
  have two : (Code.set 4 (.arith .mod .position (.reg 2))).run
      (by omega : 0 < cap) input pos a = b := by
    simp [a,b, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hp, width, jp, Nat.mod_eq_of_lt pj]
  change (Code.branch (.reg 3) rowBit biasBit).run (by omega : 0 < cap) input pos
    ((Code.set 4 (.arith .mod .position (.reg 2))).run (by omega : 0 < cap) input pos
      ((Code.set 3 (.arith .div .position (.reg 2))).run (by omega : 0 < cap) input pos state)) = _
  rw [one, two]
  rfl


private theorem matrixBit_locate (d : ℕ) (rows : List (ℕ × ℕ)) (r : Fin (rows.length+1))
    (j : Fin d) :
    let input := coefficientTape d rows
    let cap := (input.length+2)^2
    let pos := r.val*d+j.val
    ∃ (hc : 2 < cap) (state : Fin 8 → Fin cap),
      (state 0).val = (header rows.length d).length ∧ (state 1).val = rows.length+1 ∧
      (state 2).val = d ∧ (state 3).val = r.val ∧ (state 4).val = j.val ∧
      matrixBit.eval input pos = if r.val = 0 then
        (biasBit.run (by omega : 0 < cap) input pos state 0).val
      else (rowBit.run (Nat.zero_lt_two.trans hc) input pos state 0).val := by
  dsimp only
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  let pos := r.val*d+j.val
  obtain ⟨fit, two, digits, matrix⟩ := fits d rows
  change 2*input.length+2 < cap at two
  change rows.length+1+d < input.length at digits
  have hc : 2 < cap := by omega
  have hd : 0 < d := by have := j.isLt; omega
  have bound : pos < (rows.length+1)*d := by
    calc
      pos < r.val*d+d := Nat.add_lt_add_left j.isLt _
      _ = (r.val+1)*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r.isLt)
  have pfit : pos < cap := bound.trans matrix
  have rfit : r.val < cap := by have := r.isLt; change input.length < cap at fit; omega
  let s : Fin 8 → Fin cap := fun _ => ⟨0, by omega⟩
  let t := readHeader.run (by omega : 0 < cap) input pos s
  obtain ⟨t0,t1,t2⟩ := readHeader_correct d pos rows (by omega) fit s rfl
  let a := Function.update t 3 (⟨r.val,rfit⟩ : Fin cap)
  let state := Function.update a 4 (⟨j.val, j.isLt.trans
    (show d < cap by exact t2 ▸ (t 2).isLt)⟩ : Fin cap)
  have code : matrixBody.run (by omega : 0 < cap) input pos t =
      if r.val = 0 then biasBit.run (by omega : 0 < cap) input pos state
      else rowBit.run (by omega : 0 < cap) input pos state :=
    matrixBody_correct input pos d r.val j.val hc pfit hd rfit j.isLt rfl t t2
  refine ⟨hc, state, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [a,state] using t0
  · simpa [a,state] using t1
  · simpa [a,state] using t2
  · simp [state,a]
  · simp [state]
  · change (matrixBody.run (by omega : 0 < cap) input pos t 0).val = _
    rw [code]
    split <;> rfl

theorem matrixBit_eval_bias (d : ℕ) (rows : List (ℕ × ℕ)) (j : Fin d) :
    (matrixBit.eval (coefficientTape d rows) j.val).testBit 0 = rows.length.testBit j.val := by
  let input := coefficientTape d rows
  let r : Fin (rows.length+1) := 0
  obtain ⟨hc, state, h0, h1, h2, h3, h4, spec⟩ := matrixBit_locate d rows r j
  have k : matrixBit.eval input j.val =
      (biasBit.run (Nat.zero_lt_two.trans hc) input j.val state 0).val := by
    simpa only [r, Fin.val_zero, Nat.zero_mul, Nat.zero_add, ite_true] using spec
  rw [k]
  exact biasBit_correct input j.val rows.length j.val hc state h1 h4

theorem matrixBit_eval_row (d : ℕ) (prior post : List (ℕ × ℕ)) (q u : ℕ) (j : Fin d)
    (odd : q%2 = 1) :
    let rows := prior ++ (q,u) :: post
    (matrixBit.eval (coefficientTape d rows) ((prior.length+1)*d+j.val)).testBit 0 =
      ((2^d*u)/q).testBit j.val := by
  dsimp only
  let rows := prior ++ (q,u) :: post
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  let r : Fin (rows.length+1) := ⟨prior.length+1, by simp [rows]⟩
  let pos := r.val*d+j.val
  obtain ⟨hc, state, h0, h1, h2, h3, h4, spec⟩ := matrixBit_locate d rows r j
  have k : matrixBit.eval input pos =
      (rowBit.run (Nat.zero_lt_two.trans hc) input pos state 0).val := by
    have nonzero : r.val ≠ 0 := by simp [r]
    simpa only [nonzero, ite_false] using spec
  change (matrixBit.eval input pos).testBit 0 = _
  rw [k]
  obtain ⟨fit, big, _, _⟩ := fits d rows
  apply rowBit_correct input pos d j.val q u hc fit big j.isLt odd (header rows.length d)
    (post.flatMap pairBits) prior state _ h0 h2 h3 h4
  simp only [input, coefficientTape, rows, List.flatMap_append, List.flatMap_cons, List.append_assoc]


/-- Put the short pair vector in the original tape ordering. -/
def coefficientRows {s : ℕ} (q u : Fin s → ℕ) : List (ℕ × ℕ) :=
  (List.finRange s).map fun i => (q i,u i)

private theorem matrixBit_gridRows {s : ℕ} (q u : Fin s → ℕ) (d : ℕ)
    (odd : ∀ i, q i%2 = 1) (r : Fin (s+1)) (j : Fin d) :
    (matrixBit.eval (coefficientTape d (coefficientRows q u)) (r.val*d+j.val)).testBit 0 =
      (gridRows q u d r).getLsbD j.val := by
  refine Fin.cases ?_ (fun i => ?_) r
  · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, gridRows, Fin.cases_zero]
    rw [BitVec.getLsbD_ofNat]
    simpa only [coefficientRows, List.length_map, List.length_finRange, j.isLt, decide_true,
      Bool.true_and] using matrixBit_eval_bias d (coefficientRows q u) j
  · let rows := coefficientRows q u
    have length : rows.length = s := by simp [rows,coefficientRows]
    have atRow : i.val < rows.length := by rw [length]; exact i.isLt
    have item : rows[i.val] = (q i,u i) := by simp [rows, coefficientRows, List.getElem_finRange]
    obtain ⟨prior,post,shape,idx⟩ :
        ∃ prior post : List (ℕ × ℕ), rows = prior ++ (q i,u i) :: post ∧
          prior.length = i.val := by
      refine ⟨rows.take i.val, rows.drop (i.val+1), ?_, ?_⟩
      · have split := List.take_append_drop i.val rows
        rw [List.drop_eq_getElem_cons atRow, item] at split
        exact split.symm
      · simp [List.length_take, min_eq_left atRow.le]
    have data := matrixBit_eval_row d prior post (q i) (u i) j (odd i)
    simpa only [← shape, idx, Fin.val_succ, gridRows, Fin.cases_succ,
      BitVec.getLsbD_ofNat, j.isLt, decide_true, Bool.true_and] using data

private theorem headerOutput (d : ℕ) (rows : List (ℕ × ℕ)) :
    ((⟨headerLength,.counter ⟨0,1,.set 0 (.bit .position)⟩⟩ : Transducer).output
      (coefficientTape d rows)) = Input.ofList (header rows.length d) := by
  let input := coefficientTape d rows
  let pre := header rows.length d
  let t := (⟨headerLength,.counter ⟨0,1,.set 0 (.bit .position)⟩⟩ : Transducer).output input
  have len : t.length = pre.length := headerLength_eval d 0 rows
  apply Input.eq_of_read len
  intro i
  by_cases hi : i < pre.length
  · have ti : i < t.length := by rwa [len]
    have cap : i < (input.length+2)^2 := by
      have il : pre.length ≤ input.length := by simp [pre,input,coefficientTape,Input.ofList]
      nlinarith
    rw [Input.read, dite_eq_left ti]
    change (((input.read (i%(input.length+2)^2)).toNat % (input.length+2)^2).testBit 0) = _
    rw [Nat.mod_eq_of_lt cap]
    have source : input.read i = (Input.ofList pre).read i :=
      CounterEmission.read_append_left pre (rows.flatMap pairBits) i hi
    rw [← source]
    have cap1 : 1 < (input.length+2)^2 :=
      (by decide : 1 < (2 : ℕ)^2).trans_le (Nat.pow_le_pow_left (by omega) 2)
    cases input.read i <;> simp [Nat.mod_eq_of_lt cap1]
  · have out : ¬ i < t.length := by rwa [len]
    have original : ¬ i < (Input.ofList pre).length := hi
    rw [Input.read, dite_eq_right out, Input.read, dite_eq_right original]

/-- Virtual input for the column-carry query. The output is precisely
the bias and short-quotient row bank, generated from small pairs. -/
theorem formatGrid_output {s : ℕ} (q u : Fin s → ℕ) (d : ℕ) (odd : ∀ i, q i%2 = 1) :
    formatGrid.output (coefficientTape d (coefficientRows q u)) =
      ShorColumnSum.sumTape (gridRows q u d) [] := by
  let rows := coefficientRows q u
  let input := coefficientTape d rows
  let pre := header s d
  let data : Fin (s+1) × Fin d → Bool := fun p => (gridRows q u d p.1).getLsbD p.2.val
  let e : Fin (s+1) × Fin d ≃ Fin ((s+1)*d) := finProdFinEquiv
  let bits := List.ofFn (data ∘ e.symm)
  have rl : rows.length = s := by simp [rows, coefficientRows]
  have h := headerOutput d rows
  rw [rl] at h
  unfold formatGrid
  rw [Transducer.append_output, h]
  have shape : ShorColumnSum.sumTape (gridRows q u d) [] = Input.ofList (pre ++ bits) := by
    simp [ShorColumnSum.sumTape, ShorPowerTape.factorTape, pre, header, bits, e, data, List.append_assoc]
  rw [shape]
  change (Input.ofList pre).append ((⟨matrixLength,matrixBit⟩ : Transducer).output input) =
    Input.ofList (pre ++ bits)
  rw [← Input.append_ofList]
  apply congrArg ((Input.ofList pre).append)
  let t := (⟨matrixLength,matrixBit⟩ : Transducer).output input
  have len : t.length = (s+1)*d := (matrixLength_eval d rows).trans (by rw [rl])
  have bl : (Input.ofList bits).length = (s+1)*d := by simp [bits,Input.ofList]
  apply Input.eq_of_read (len.trans bl.symm)
  intro i
  by_cases hi : i < (s+1)*d
  · let k : Fin ((s+1)*d) := ⟨i,hi⟩
    let p := e.symm k
    have pi : i = p.1.val*d+p.2.val := by
      calc
        i = (e (e.symm k)).val := by rw [Equiv.apply_symm_apply]
        _ = _ := by
          change p.2.val + d*p.1.val = _
          rw [Nat.mul_comm d, Nat.add_comm]
    have bi : i < (Input.ofList bits).length := by rwa [bl]
    have datum : (Input.ofList bits).bit ⟨i,bi⟩ = data p := by
      change bits.get ⟨i,bi⟩ = _
      simp only [bits, List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
      rfl
    change t.read i = (Input.ofList bits).read i
    rw [Input.read, dite_eq_left (show i < t.length by rwa [len]), Input.read,
      dite_eq_left bi, datum]
    change (matrixBit.eval input i).testBit 0 = data p
    rw [pi]
    exact matrixBit_gridRows q u d odd p.1 p.2
  · rw [Input.read, dite_eq_right (show ¬ i < t.length by rwa [len]), Input.read,
      dite_eq_right (show ¬ i < (Input.ofList bits).length by rwa [bl])]

/-- Composition of the virtual-grid formatter and the fixed carry
query. It works directly on the short moduli and coefficients. -/
def formattedGridBit : Query :=
  .pullback ShorColumnSum.sumBitQuery formatGrid.lengthQuery formatGrid.bitQuery

theorem formattedGridBit_eval {s : ℕ} (q u : Fin s → ℕ) (d : ℕ)
    (j : Fin d) (odd : ∀ i, q i%2 = 1) (proper : ∀ i, u i < q i) (bias : s < 2^d) :
    (formattedGridBit.eval (coefficientTape d (coefficientRows q u)) j.val).testBit 0 =
      (fraction q u (2^d)).testBit j.val := by
  change (ShorColumnSum.sumBitQuery.eval
    (formatGrid.output (coefficientTape d (coefficientRows q u))) j.val).testBit 0 = _
  rw [formatGrid_output q u d odd]
  exact gridBit_eval q u d j proper bias

theorem formattedGridBit_workspace :
    ∃ C, ∀ n, formattedGridBit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, formattedGridBit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductGrid
