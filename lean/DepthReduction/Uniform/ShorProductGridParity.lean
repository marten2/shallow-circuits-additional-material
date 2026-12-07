module

public import DepthReduction.Uniform.ShorProductGridCompare

/-! # Parity in an odd CRT basis

The rank term and every coefficient term have odd multipliers.
Consequently the parity of the represented integer is the exclusive
or of the coefficient-sum parity and the rank parity. Both can be
streamed from the short-pair tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductGridParity

open CircuitCode SerializedScan ShorProductReconstruct ShorProductGrid ShorProductGridCompare
open DepthReduction.Exact.CatalyticQFT

private theorem odd_product {I : Type} [DecidableEq I] (q : I → ℕ) (S : Finset I)
    (odd : ∀ i ∈ S, q i%2 = 1) :
    (∏ i ∈ S, q i).bodd = true := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have aodd : (q a).bodd = true := by
      change (q a).testBit 0 = true
      rw [Nat.testBit_zero, odd a (Finset.mem_insert_self ..)]
      rfl
    rw [Finset.prod_insert ha, Nat.bodd_mul, aodd,
      ih (fun i hi => odd i (Finset.mem_insert_of_mem hi))]
    rfl

/-- For odd moduli, the low bit follows from the signed CRT
reconstruction without extending the basis by the prime two. -/
theorem parity_from_rank {s : ℕ} (q u : Fin s → ℕ) (X : ℕ)
    (odd : ∀ i, q i%2 = 1)
    (range : X < product q) (repr : weighted q u ≡ X [MOD product q]) :
    X.testBit 0 = xor ((∑ i, u i).testBit 0) ((weighted q u / product q).testBit 0) := by
  have oddP : (product q).bodd = true := odd_product q _ (fun i _ => odd i)
  have oddC (i : Fin s) : (cofactor q i).bodd = true :=
    odd_product q _ (fun j _ => odd j)
  have h : weighted q u ≡ (∑ i, u i) [MOD 2] := by
    unfold weighted
    apply Nat.ModEq.sum
    intro i _
    change (u i*cofactor q i)%2 = (u i)%2
    rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, Nat.bodd_mul, oddC, Bool.and_true]
  have parityWeighted : (weighted q u).bodd = (∑ i, u i).bodd := by
    change (weighted q u).testBit 0 = (∑ i, u i).testBit 0
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have h' : weighted q u %2 = (∑ i, u i)%2 := h
    rw [h']
  have split := congrArg Nat.bodd (mask_crt_split (weighted q u) (product q) X range repr)
  rw [parityWeighted, Nat.bodd_add, Nat.bodd_mul, oddP, Bool.and_true] at split
  change X.bodd = xor ((∑ i, u i).bodd) (weighted q u / product q).bodd
  rw [split]
  cases (weighted q u / product q).bodd <;> cases X.bodd <;> rfl

/-- All indexed bits of the integer grid sum. In particular the
column just above the stored rows returns the rank parity. -/
def rankBits : Query :=
  .pullback ShorColumnSum.sumBitQuery formatGrid.lengthQuery formatGrid.bitQuery

private theorem gridRows_total {s : ℕ} (q u : Fin s → ℕ) (d : ℕ)
    (proper : ∀ i, u i < q i) (bias : s < 2^d) :
    (∑ i, (gridRows q u d i).toNat) = grid q u (2^d) := by
  rw [Fin.sum_univ_succ]
  have head : (gridRows q u d 0).toNat = s := by
    simp [gridRows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bias]
  have tail (i : Fin s) : (gridRows q u d i.succ).toNat = (2^d*u i)/q i := by
    have pos : 0 < q i := (Nat.zero_le _).trans_lt (proper i)
    have fit : (2^d*u i)/q i < 2^d := (Nat.div_lt_iff_lt_mul pos).mpr
      (Nat.mul_lt_mul_of_pos_left (proper i) (by positivity))
    simp [gridRows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  simp only [head, tail, grid, Nat.add_comm]

/-- The carry machine reads the rank parity beyond the last stored
column, without needing any extra coefficient or quotient bits. -/
theorem rankBit_eval {s : ℕ} (q u : Fin s → ℕ) (d X : ℕ)
    (odd : ∀ i, q i%2 = 1) (proper : ∀ i, u i < q i)
    (precision : s*product q < 2^d) (range : X < product q)
    (repr : weighted q u ≡ X [MOD product q]) :
    (rankBits.eval (coefficientTape d (coefficientRows q u)) d).testBit 0 =
      (weighted q u / product q).testBit 0 := by
  have pos (i : Fin s) : 0 < q i := by have := odd i; omega
  have bias : s < 2^d :=
    (Nat.le_mul_of_pos_right s (product_pos q pos)).trans_lt precision
  change (ShorColumnSum.sumBitQuery.eval
    (formatGrid.output (coefficientTape d (coefficientRows q u))) d).testBit 0 = _
  rw [formatGrid_output q u d odd]
  have room : d ≤ (ShorColumnSum.sumTape (gridRows q u d) []).length := by
    unfold ShorColumnSum.sumTape
    rw [ShorPowerTape.factorTape_length]
    omega
  rw [ShorColumnSum.sumBitQuery_eval _ _ _ room, gridRows_total q u d proper bias]
  have one (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
  rw [one]
  have h := Nat.testBit_div_two_pow (n := d) (grid q u (2^d)) 0
  rw [Nat.zero_add, (rank_and_fraction q u (2^d) X pos precision range repr).1] at h
  exact h.symm


private def readCoefficient : Code 4 :=
  .seq (unary 0 2) (.seq (unary 0 2)
    (.set 3 (.arith .mod (.arith .add (.reg 3) (.reg 2)) (.const 2))))

/-- Read the original short tape once, retaining only the parity of
the coefficients and a fixed number of cursor/count words. -/
@[no_expose] def coefficientParity : Query :=
  .counter ⟨3,1,.seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.repeat (.arith .sub (.reg 1) (.const 1)) readCoefficient) (.set 0 (.reg 3))))⟩

private theorem readCoefficient_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 2 < cap)
    (fit : input.length < cap) (wide : input.length+2 < cap)
    (row : ℕ × ℕ) (before after : List Bool) (s : Fin 4 → Fin cap)
    (tape : input = Input.ofList (before ++ pairBits row ++ after))
    (cursor : (s 0).val = before.length) (small : (s 3).val < 2) :
    let t := readCoefficient.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length+(pairBits row).length ∧
      (t 3).val = ((s 3).val+row.2)%2 := by
  let a := (unary (0 : Fin 4) 2).run (by omega : 0 < cap) input pos s
  let b := (unary (0 : Fin 4) 2).run (by omega : 0 < cap) input pos a
  have ha := unary_correct input pos (by omega) s 0 2 (by decide) before
    (putNat row.2 ++ after) row.1 (by simpa only [pairBits, List.append_assoc] using tape) fit cursor
  have hb := unary_correct input pos (by omega) a 0 2 (by decide) (before ++ putNat row.1)
    after row.2 (by simpa only [pairBits, List.append_assoc] using tape) fit
    (by simpa only [List.length_append] using ha.1)
  have at3 : b 3 = s 3 := (hb.2.2 3 (by decide) (by decide)).trans (ha.2.2 3 (by decide) (by decide))
  have full : row.2 < input.length := by
    rw [tape]
    simp only [Input.ofList,List.length_append,pairBits,putNat,List.length_replicate,List.length_singleton]
    omega
  have pos0 : (b 0).val = before.length+(pairBits row).length := by
    simpa only [pairBits, List.length_append, Nat.add_assoc] using hb.1
  have c : (b 2).val = row.2 := hb.2.1
  let t := Function.update b 3 ((Expr.arith .mod (.arith .add (.reg 3) (.reg 2)) (.const 2)
    : Expr 4).eval (by omega : 0 < cap) input pos b)
  change (t 0).val = _ ∧ (t 3).val = _
  simp only [t, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), pos0, true_and,
    Function.update_self, Expr.eval, Arith.eval, at3, c, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (show (s 3).val+row.2 < cap by omega),
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < (2 : ℕ))).trans hc)]

private theorem coefficientScan_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 2 < cap)
    (fit : input.length < cap) (wide : input.length+2 < cap) (rows : List (ℕ × ℕ))
    (before after : List Bool) (s : Fin 4 → Fin cap)
    (tape : input = Input.ofList (before ++ rows.flatMap pairBits ++ after))
    (cursor : (s 0).val = before.length) (small : (s 3).val < 2) :
    let t := (readCoefficient.run (by omega : 0 < cap) input pos)^[rows.length] s
    (t 3).val = ((s 3).val+(rows.map Prod.snd).sum)%2 := by
  induction rows generalizing before s with
  | nil => simp [Nat.mod_eq_of_lt small]
  | cons a rows ih =>
    let t := readCoefficient.run (by omega : 0 < cap) input pos s
    have h := readCoefficient_correct input pos hc fit wide a before
      (rows.flatMap pairBits ++ after) s
      (by simpa only [List.flatMap_cons,List.append_assoc] using tape) cursor small
    have val : (t 3).val = ((s 3).val+a.2)%2 := h.2
    have st : (t 0).val = (before ++ pairBits a).length := by
      simpa only [List.length_append] using h.1
    have next := ih (before ++ pairBits a) t
      (by simpa only [List.flatMap_cons, List.append_assoc] using tape) st
      (by rw [val]; exact Nat.mod_lt _ (by decide))
    rw [List.length_cons, Function.iterate_succ_apply]
    change (((readCoefficient.run (by omega : 0 < cap) input pos)^[rows.length] t) 3).val = _
    rw [next, val, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact (Nat.mod_modEq ((s 3).val+a.2) 2).add (Nat.ModEq.refl (rows.map Prod.snd).sum)

theorem coefficientParity_value (d pos : ℕ) (rows : List (ℕ × ℕ)) :
    coefficientParity.eval (coefficientTape d rows) pos = (rows.map Prod.snd).sum%2 := by
  let input := coefficientTape d rows
  let cap := (input.length+2)^2
  have wide : input.length+2 < cap := by dsimp [cap]; nlinarith
  have hc : 2 < cap := by omega
  have fit : input.length < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,by omega⟩
  let a := (unary (0 : Fin 4) 1).run (by omega : 0 < cap) input pos s
  let b := (unary (0 : Fin 4) 2).run (by omega : 0 < cap) input pos a
  have ha := unary_correct input pos (by omega) s 0 1 (by decide) [] (putNat d ++ rows.flatMap pairBits)
    (rows.length+1) (by simp [input, coefficientTape, header, List.append_assoc]) fit rfl
  have hb := unary_correct input pos (by omega) a 0 2 (by decide) (putNat (rows.length+1))
    (rows.flatMap pairBits) d rfl fit (by simpa only [List.length_nil,Nat.zero_add] using ha.1)
  have count : (b 1).val = rows.length+1 :=
    (congrArg Fin.val (hb.2.2 1 (by decide) (by decide))).trans ha.2.1
  have bias : (b 3).val = 0 :=
    congrArg Fin.val ((hb.2.2 3 (by decide) (by decide)).trans (ha.2.2 3 (by decide) (by decide)))
  have cursor : (b 0).val = (header rows.length d).length := by
    simpa only [header, List.length_append] using hb.1
  have stepCount : ((Expr.arith .sub (.reg 1) (.const 1)).eval
      (by omega : 0 < cap) input pos b).val = rows.length := by
    have room : rows.length < cap := by have h := (b 1).isLt; omega
    simp [Expr.eval, Arith.eval, count, Nat.mod_eq_of_lt room,
      Nat.mod_eq_of_lt (show 1 < cap by omega)]
  let step := readCoefficient.run (by omega : 0 < cap) input pos
  let n := ((Expr.arith .sub (.reg 1) (.const 1)).eval (by omega : 0 < cap) input pos b).val
  let t := step^[n] b
  change (Function.update t 0 (t 3) 0).val = _
  have ht : (t 3).val = ((b 3).val+(rows.map Prod.snd).sum)%2 := by
    have hn : n = rows.length := stepCount
    change (step^[n] b 3).val = _
    rw [hn]
    exact coefficientScan_correct input pos hc fit wide rows (header rows.length d) [] b
      (by simp [input, coefficientTape]) cursor (by simp [bias])
  simp only [Function.update_self, ht, bias, Nat.zero_add]

/-- The coefficient-sum parity from the actual small-pair tape. -/
theorem coefficientParity_eval {s : ℕ} (q u : Fin s → ℕ) (d pos : ℕ) :
    (coefficientParity.eval (coefficientTape d (coefficientRows q u)) pos).testBit 0 =
      (∑ i, u i).testBit 0 := by
  rw [coefficientParity_value]
  have total : ((coefficientRows q u).map Prod.snd).sum = ∑ i, u i := by
    rw [coefficientRows, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  rw [total, Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod]


def oneQuery : Query := .counter ⟨0,1,.set 0 (.const 1)⟩

theorem oneQuery_eval (input : Input) : oneQuery.eval input 0 = 1 := by
  have small : 1 < (input.length+2)^2 :=
    (by decide : 1 < (2 : ℕ)^2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  exact Nat.mod_eq_of_lt small

private def coefficientBitTape : Transducer := ⟨oneQuery, coefficientParity⟩
private def rankBitTape : Transducer := ⟨.addLengths precisionQuery oneQuery, rankBits⟩

def xorEnds : Query :=
  .counter ⟨0,1,.set 0 (.arith .mod (.arith .add (.bit (.const 0))
    (.bit (.arith .sub .length (.const 1)))) (.const 2))⟩

theorem xorEnds_eval (input : Input) :
    (xorEnds.eval input 0).testBit 0 = xor (input.read 0) (input.read (input.length-1)) := by
  let cap := (input.length+2)^2
  have room : input.length+2 < cap := by dsimp [cap]; nlinarith
  have a (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  change ((((input.read (0%cap)).toNat%cap +
    (input.read ((input.length%cap-1%cap)%cap)).toNat%cap)%cap % (2%cap))%cap).testBit 0 = _
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (show input.length < cap by omega),
    Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show input.length-1 < cap by omega),
    Nat.mod_eq_of_lt (show 2 < cap by omega)]
  let l := input.read 0
  let r := input.read (input.length-1)
  change ((((l.toNat%cap+r.toNat%cap)%cap)%2)%cap).testBit 0 = xor l r
  have bits : l.toNat+r.toNat < cap := by have := a l; have := a r; omega
  rw [Nat.mod_eq_of_lt (show l.toNat < cap by have := a l; omega),
    Nat.mod_eq_of_lt (show r.toNat < cap by have := a r; omega), Nat.mod_eq_of_lt bits,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < (2 : ℕ))).trans (by omega))]
  cases l <;> cases r <;> rfl

/-- Stream the low bit of the represented integer from the original
short-pair tape. One virtual stream holds the coefficient parity;
the other exposes the grid carry at the precision boundary. -/
@[no_expose] def crtParity : Query :=
  let passes := coefficientBitTape.append rankBitTape
  .pullback xorEnds passes.lengthQuery passes.bitQuery

theorem crtParity_eval {s : ℕ} (q u : Fin s → ℕ) (d X : ℕ)
    (odd : ∀ i, q i%2 = 1) (proper : ∀ i, u i < q i)
    (precision : s*product q < 2^d) (range : X < product q)
    (repr : weighted q u ≡ X [MOD product q]) :
    (crtParity.eval (coefficientTape d (coefficientRows q u)) 0).testBit 0 = X.testBit 0 := by
  let input := coefficientTape d (coefficientRows q u)
  let left := coefficientBitTape.output input
  let right := rankBitTape.output input
  have ll : left.length = 1 := oneQuery_eval input
  have rl : right.length = d+1 := by
    change precisionQuery.eval input 0+oneQuery.eval input 0 = _
    rw [precisionQuery_eval, oneQuery_eval]
  have total : (left.append right).length = d+2 := by
    change left.length+right.length = _
    omega
  have lbit : (left.append right).read 0 = (∑ i, u i).testBit 0 := by
    rw [Input.read_append, ite_eq_left (by omega : 0 < left.length), Input.read,
      dite_eq_left (by omega : 0 < left.length)]
    exact coefficientParity_eval q u d 0
  have rbit : (left.append right).read ((left.append right).length-1) =
      (weighted q u / product q).testBit 0 := by
    rw [total, show d+2-1 = d+1 by omega, Input.read_append,
      ite_eq_right (by omega : ¬ d+1 < left.length), ll, show d+1-1 = d by omega,
      Input.read, dite_eq_left (by omega : d < right.length)]
    exact rankBit_eval q u d X odd proper precision range repr
  change (xorEnds.eval ((coefficientBitTape.append rankBitTape).output input) 0).testBit 0 = _
  rw [Transducer.append_output, xorEnds_eval, lbit, rbit]
  exact (parity_from_rank q u X odd range repr).symm

theorem crtParity_workspace :
    ∃ C, ∀ n, crtParity.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, crtParity.workspaceBits_le⟩

/-- Specialization to canonical coefficients for an odd basis. -/
theorem crtParity_canonical {s : ℕ} (q : Fin s → ℕ) (d X : ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (odd : ∀ i, q i%2 = 1)
    (precision : s*product q < 2^d) (range : X < product q) :
    (crtParity.eval (coefficientTape d (coefficientRows q (coefficients q pair (fun i => X%q i)))) 0).testBit 0 =
      X.testBit 0 := by
  let u := coefficients q pair (fun i => X%q i)
  have pos (i : Fin s) : 0 < q i := by have := odd i; omega
  have proper (i : Fin s) : u i < q i :=
    (maskCRTTable_modEq (q i) (cofactor q i) (X%q i)
      (maskCRTWeight_coprime q pair i) (pos i)).1
  exact crtParity_eval q u d X odd proper precision range
    (coefficients_repr q pair pos _ X (fun i => Nat.mod_modEq X (q i)))

end DepthReduction.Uniform.ShorProductGridParity
