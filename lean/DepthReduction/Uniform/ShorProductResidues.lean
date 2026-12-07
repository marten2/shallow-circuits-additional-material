module

public import DepthReduction.Uniform.ShorWideSource

/-! # Small auxiliary residues of wide CRT products

A fixed counter machine scans every little-endian factor row. It
retains only a residue, a residue of the bit weight, and the running
product residue. The request specifies a small auxiliary modulus
and either an omitted row or the full-product sentinel.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductResidues

open CircuitCode SerializedScan ShorPowerTape ShorArithmeticTape ShorUniform ShorWideArithmetic
open DepthReduction.Exact.DyadicCatalysis DepthReduction.Exact.ShorModExp DepthReduction.Exact.CatalyticQFT

def auxiliaryBound (t : Input) : ℕ := (t.length+2)^2

def productResiduePosition (t : Input) (deleted q : ℕ) : ℕ :=
  deleted*(auxiliaryBound t+1)+q

theorem productResiduePosition_lt (t : Input) (deleted q : ℕ)
    (deletedFit : deleted ≤ t.length) (qFit : q ≤ auxiliaryBound t) :
    productResiduePosition t deleted q < (t.length+2)^4 := by
  let a := t.length+2
  have two : 2 ≤ a := by dsimp [a]; omega
  have sq : 4 ≤ a^2 := Nat.pow_le_pow_left two 2
  have stride : a^2+1 ≤ a^3 := calc
    _ ≤ a^2*2 := by omega
    _ ≤ a^2*a := Nat.mul_le_mul_left _ two
    _ = a^3 := (pow_succ a 2).symm
  have next : deleted+1 ≤ a := by dsimp [a]; omega
  change q ≤ a^2 at qFit
  calc
    productResiduePosition t deleted q < (deleted+1)*(a^2+1) := by
      change deleted*(a^2+1)+q < _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (by omega) _
    _ ≤ a*a^3 := Nat.mul_le_mul next stride
    _ = _ := by dsimp [a]; ring

def requestBase : Expr 9 :=
  let d : Expr 9 := .arith .add .length (.const 2)
  .arith .add (.arith .mul d d) (.const 1)

/-- Registers zero through eight hold cursor, row count, row width,
modulus, omitted row, current row, total, row residue and bit weight. -/
def factorTick : Code 9 :=
  .seq (.set 7 (.arith .mod (.arith .add (.reg 7)
    (.arith .mul (.reg 8) (.bit (.reg 0)))) (.reg 3)))
    (.seq (.set 8 (.arith .mod (.arith .mul (.const 2) (.reg 8)) (.reg 3))) (bump 0))

def scanFactor : Code 9 :=
  .seq (.set 7 (.const 0)) (.seq (.set 8 (.arith .mod (.const 1) (.reg 3)))
    (.repeat (.reg 2) factorTick))

def differentRow : Expr 9 :=
  .arith .add (.arith .less (.reg 4) (.reg 5)) (.arith .less (.reg 5) (.reg 4))

def foldFactor : Code 9 :=
  .seq scanFactor (.seq (.branch differentRow
    (.set 6 (.arith .mod (.arith .mul (.reg 6) (.reg 7)) (.reg 3))) .skip) (bump 5))

def factorScan : Code 9 :=
  .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.set 3 (.arith .mod .position requestBase))
      (.seq (.set 4 (.arith .div .position requestBase))
        (.seq (.set 6 (.arith .mod (.const 1) (.reg 3))) (.repeat (.reg 1) foldFactor)))))

def productResidue : Query := .counter ⟨8,4,.seq factorScan (.set 0 (.reg 6))⟩

private theorem factorTick_correct {cap : ℕ} (t : Input) (position q : ℕ)
    (h : 0 < cap) (qpos : 0 < q) (hcap : 2*q+2 < cap)
    (s : Fin 9 → Fin cap) (a : ℕ) (cursor : (s 0).val = a) (fits : a+1 < cap)
    (hq : (s 3).val = q) (acc : (s 7).val < q) (power : (s 8).val < q) :
    let u := factorTick.run h t position s
    (u 0).val = a+1 ∧
      (u 7).val = ((s 7).val+(s 8).val*(t.read a).toNat)%q ∧
      (u 8).val = (2*(s 8).val)%q ∧
      ∀ k, k ≠ 0 → k ≠ 7 → k ≠ 8 → u k = s k := by
  have bit : (t.read a).toNat ≤ 1 := by cases t.read a <;> decide
  have mul : (s 8).val*(t.read a).toNat ≤ (s 8).val := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s 8).val bit
  have hc : (s 7).val+(s 8).val*(t.read a).toNat < cap := by omega
  have hd : 2*(s 8).val < cap := by omega
  have eq : (t.read a).toNat < cap := by omega
  have rem (a : ℕ) : a % q < cap := (Nat.mod_lt _ qpos).trans (by omega)
  simp only [factorTick, bump, Code.run, Expr.eval, Arith.eval, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 9) ≠ 7),
    Function.update_of_ne (by decide : (0 : Fin 9) ≠ 8),
    Function.update_of_ne (by decide : (7 : Fin 9) ≠ 8),
    Function.update_of_ne (by decide : (7 : Fin 9) ≠ 0),
    Function.update_of_ne (by decide : (8 : Fin 9) ≠ 7),
    Function.update_of_ne (by decide : (8 : Fin 9) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 9) ≠ 7),
    cursor, hq, Nat.mod_eq_of_lt eq, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show (s 8).val*(t.read a).toNat < cap by omega),
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show 2 < cap by omega), Nat.mod_eq_of_lt (rem _), true_and]
  intro k k0 k7 k8
  simp only [Function.update_of_ne k0, Function.update_of_ne k7, Function.update_of_ne k8]

private def prefixValue (t : Input) (address width : ℕ) : ℕ :=
  ∑ j ∈ Finset.range width, 2^j*(t.read (address+j)).toNat

private theorem scanFactor_correct {cap : ℕ} (t : Input) (position q a w : ℕ)
    (h : 0 < cap) (qpos : 0 < q) (hcap : 2*q+2 < cap) (limit : a+w < cap)
    (s : Fin 9 → Fin cap) (cursor : (s 0).val = a)
    (width : (s 2).val = w) (hq : (s 3).val = q) :
    let u := scanFactor.run h t position s
    (u 0).val = a+w ∧ (u 7).val = prefixValue t a w % q ∧
      ∀ k, k ≠ 0 → k ≠ 7 → k ≠ 8 → u k = s k := by
  let init := (.set 8 (.arith .mod (.const 1) (.reg 3)) : Code 9).run h t position
    ((.set 7 (.const 0) : Code 9).run h t position s)
  let f := factorTick.run h t position
  have initialFrame (k : Fin 9) (h7 : k ≠ 7) (h8 : k ≠ 8) : init k = s k := by
    simp only [init, Code.run, Function.update_of_ne h7, Function.update_of_ne h8]
  have initialValue : (init 7).val = 0 := by
    simp only [init, Code.run, Function.update_self, Expr.eval, Nat.zero_mod,
      Function.update_of_ne (by decide : (7 : Fin 9) ≠ 8)]
  have initialPower : (init 8).val = 1%q := by
    simp only [init, Code.run, Function.update_self, Expr.eval, Arith.eval,
      Function.update_of_ne (by decide : (3 : Fin 9) ≠ 7), hq,
      Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt ((Nat.mod_lt 1 qpos).trans (show q < cap by omega))]
  have invariant (j : ℕ) (within : j ≤ w) :
      let u := f^[j] init
      (u 0).val = a+j ∧ (u 7).val = prefixValue t a j % q ∧ (u 8).val = 2^j % q ∧
        ∀ k, k ≠ 0 → k ≠ 7 → k ≠ 8 → u k = s k := by
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero, prefixValue, Finset.range_zero,
        Finset.sum_empty, Nat.zero_mod, pow_zero]
      exact ⟨(congrArg Fin.val (initialFrame 0 (by decide) (by decide))).trans cursor,
        initialValue, initialPower, fun k _ => initialFrame k⟩
    | succ j ih =>
      obtain ⟨p,acc,power,frame⟩ := ih (by omega)
      have qreg : ((f^[j] init) 3).val = q :=
        (congrArg Fin.val (frame 3 (by decide) (by decide) (by decide))).trans hq
      obtain ⟨c,out,pow,fr⟩ := factorTick_correct t position q h qpos hcap (f^[j] init)
        (a+j) p (by omega) qreg (acc.trans_lt (Nat.mod_lt _ qpos)) (power.trans_lt (Nat.mod_lt _ qpos))
      simp only [Function.iterate_succ_apply']
      refine ⟨by simpa only [Nat.add_assoc] using c, ?_, ?_,
        fun k h0 h7 h8 => (fr k h0 h7 h8).trans (frame k h0 h7 h8)⟩
      · change (factorTick.run h t position (f^[j] init) 7).val = _
        rw [out, acc, power, prefixValue, prefixValue, Finset.sum_range_succ]
        rw [Nat.add_mod, Nat.mul_mod]
        simp only [Nat.mod_mod]
        rw [← Nat.mul_mod]
        exact (Nat.add_mod _ _ _).symm
      · change (factorTick.run h t position (f^[j] init) 8).val = _
        rw [pow, power, pow_succ', Nat.mul_mod]
        simp only [Nat.mod_mod]
        exact (Nat.mul_mod _ _ _).symm
  have count : (init 2).val = w := (congrArg Fin.val (initialFrame 2 (by decide) (by decide))).trans width
  change let u := f^[(init 2).val] init
    (u 0).val = a+w ∧ (u 7).val = prefixValue t a w % q ∧
      ∀ k, k ≠ 0 → k ≠ 7 → k ≠ 8 → u k = s k
  rw [count]
  obtain ⟨x,y,_,z⟩ := invariant w le_rfl
  exact ⟨x,y,z⟩

private theorem prefixValue_factor {r w : ℕ} (bits : Fin r × Fin w → Bool)
    (tail : List Bool) (row : Fin r) :
    prefixValue (factorTape bits tail) (r+w+2+w*row.val) w =
      (wordValue (fun j => bits (row,j))).toNat := by
  rw [prefixValue, DepthReduction.Exact.PhaseGradientBlock.bitvec_toNat_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h : (wordValue (fun k => bits (row,k))).getLsbD j.val = bits (row,j) :=
    congrFun ((wordEquiv w).apply_symm_apply (fun k => bits (row,k))) j
  rw [factorTape_read bits tail row j,h]
  cases bits (row,j) <;> simp


private theorem foldFactor_correct {cap : ℕ} (t : Input) (position q cursor w deleted row : ℕ)
    (h : 0 < cap) (qpos : 0 < q) (hcap : 2*q+2 < cap) (square : q*q ≤ cap)
    (limit : cursor+w < cap) (next : row+1 < cap)
    (s : Fin 9 → Fin cap) (start : (s 0).val = cursor) (width : (s 2).val = w)
    (hq : (s 3).val = q) (ho : (s 4).val = deleted) (hr : (s 5).val = row)
    (total : (s 6).val < q) :
    let u := foldFactor.run h t position s
    (u 0).val = cursor+w ∧ (u 5).val = row+1 ∧
      (u 6).val = ((s 6).val*(if row = deleted then 1 else prefixValue t cursor w))%q ∧
      ∀ k, k ≠ 0 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → u k = s k := by
  let a := scanFactor.run h t position s
  obtain ⟨cur,res,frame⟩ := scanFactor_correct t position q cursor w h qpos hcap limit s start width hq
  have a3 : (a 3).val = q := (congrArg Fin.val (frame 3 (by decide) (by decide) (by decide))).trans hq
  have a4 : (a 4).val = deleted := (congrArg Fin.val (frame 4 (by decide) (by decide) (by decide))).trans ho
  have a5 : (a 5).val = row := (congrArg Fin.val (frame 5 (by decide) (by decide) (by decide))).trans hr
  have a6 : (a 6).val = (s 6).val := congrArg Fin.val (frame 6 (by decide) (by decide) (by decide))
  have a7 : (a 7).val = prefixValue t cursor w%q := res
  have one : 1 < cap := by omega
  have test : (differentRow.eval h t position a).val = if row = deleted then 0 else 1 := by
    simp only [differentRow, Expr.eval, Arith.eval, a4, a5]
    rcases lt_trichotomy row deleted with lt | rfl | gt
    · simp [lt, not_lt_of_ge lt.le, ne_of_lt lt, Nat.mod_eq_of_lt one]
    · simp
    · simp [gt, not_lt_of_ge gt.le, ne_of_gt gt, Nat.mod_eq_of_lt one]
  let upd : Code 9 := .set 6 (.arith .mod (.arith .mul (.reg 6) (.reg 7)) (.reg 3))
  let b := (Code.branch differentRow upd .skip).run h t position a
  have how : b = if row = deleted then a else upd.run h t position a := by
    change (if (differentRow.eval h t position a).val = 0 then a else upd.run h t position a) = _
    rw [test]
    by_cases eq : row = deleted <;> simp [eq]
  have bframe (k : Fin 9) (h6 : k ≠ 6) : b k = a k := by
    rw [how]
    split <;> simp [upd, Code.run, Function.update_of_ne h6]
  have bb : (b 6).val = ((s 6).val*(if row = deleted then 1 else prefixValue t cursor w))%q := by
    rw [how]
    by_cases eq : row = deleted
    · simp [eq, a6, Nat.mod_eq_of_lt total]
    · have prodFit : (s 6).val*(prefixValue t cursor w%q) < cap :=
        (Nat.mul_lt_mul_of_lt_of_le total (Nat.mod_lt _ qpos).le qpos).trans_le square
      have remFit : (s 6).val*(prefixValue t cursor w%q)%q < cap := (Nat.mod_lt _ qpos).trans (by omega)
      simp only [eq, ite_false, upd, Code.run, Function.update_self, Expr.eval, Arith.eval,
        a6, a7, a3, Nat.mod_eq_of_lt prodFit, Nat.mod_eq_of_lt remFit]
      conv_rhs => rw [Nat.mul_mod]
      rw [Nat.mod_eq_of_lt total]
  have b5 : (b 5).val = row := (congrArg Fin.val (bframe 5 (by decide))).trans a5
  change let u := (bump 5).run h t position b
    (u 0).val = cursor+w ∧ (u 5).val = row+1 ∧
      (u 6).val = ((s 6).val*(if row = deleted then 1 else prefixValue t cursor w))%q ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg Fin.val (Function.update_of_ne (by decide : (0 : Fin 9) ≠ 5) _ _)).trans
      ((congrArg Fin.val (bframe 0 (by decide))).trans cur)
  · simp only [bump, Code.run, Function.update_self, Expr.eval, Arith.eval, b5,
      Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt next]
  · exact (congrArg Fin.val (Function.update_of_ne (by decide : (6 : Fin 9) ≠ 5) _ _)).trans bb
  · intro k k0 k5 k6 k7 k8
    exact (Function.update_of_ne k5 _ _).trans ((bframe k k6).trans (frame k k0 k7 k8))

noncomputable def factorValue {r w : ℕ} (bits : Fin r × Fin w → Bool) (deleted row : ℕ) : ℕ :=
  if row = deleted then 1 else if h : row < r then
    (wordValue (fun j => bits (⟨row,h⟩,j))).toNat else 1

private theorem productSteps_correct {r w cap : ℕ} (bits : Fin r × Fin w → Bool)
    (tail : List Bool) (position q deleted : ℕ) (h : 0 < cap) (qpos : 0 < q)
    (hcap : 2*q+2 < cap) (square : q*q ≤ cap) (tfit : (factorTape bits tail).length < cap)
    (s : Fin 9 → Fin cap) (cur : (s 0).val = r+w+2) (width : (s 2).val = w)
    (hq : (s 3).val = q) (ho : (s 4).val = deleted) (rowZero : (s 5).val = 0)
    (accOne : (s 6).val = 1%q) :
    let t := factorTape bits tail
    (((foldFactor.run h t position)^[r] s) 6).val =
      (∏ j ∈ Finset.range r, factorValue bits deleted j)%q := by
  let t := factorTape bits tail
  let f := foldFactor.run h t position
  have len := factorTape_length bits tail
  have invariant (k : ℕ) (hk : k ≤ r) :
      let a := f^[k] s
      (a 0).val = r+w+2+w*k ∧ (a 5).val = k ∧
        (a 6).val = (∏ j ∈ Finset.range k, factorValue bits deleted j)%q ∧
        (a 2).val = w ∧ (a 3).val = q ∧ (a 4).val = deleted := by
    induction k with
    | zero => simpa only [Function.iterate_zero, id_eq, Nat.mul_zero, Nat.add_zero, Finset.range_zero,
        Finset.prod_empty] using ⟨cur,rowZero,accOne,width,hq,ho⟩
    | succ k ih =>
      obtain ⟨cursor,row,total,wr,qr,dr⟩ := ih (by omega)
      let a := f^[k] s
      have pm := Nat.mul_le_mul_left w hk
      rw [Nat.mul_comm w r, Nat.mul_add, Nat.mul_one] at pm
      have lim : r+w+2+w*k+w < cap := by omega
      have nx : k+1 < cap := by omega
      obtain ⟨c,p,res,fr⟩ := foldFactor_correct t position q (r+w+2+w*k) w deleted k
        h qpos hcap square lim nx a cursor wr qr dr row (total.trans_lt (Nat.mod_lt _ qpos))
      have read : prefixValue t (r+w+2+w*k) w = (wordValue (fun j => bits (⟨k, hk⟩,j))).toNat :=
        prefixValue_factor bits tail ⟨k,hk⟩
      simp only [Function.iterate_succ_apply']
      refine ⟨by simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using c, p, ?_,
        (congrArg Fin.val (fr 2 (by decide) (by decide) (by decide) (by decide) (by decide))).trans wr,
        (congrArg Fin.val (fr 3 (by decide) (by decide) (by decide) (by decide) (by decide))).trans qr,
        (congrArg Fin.val (fr 4 (by decide) (by decide) (by decide) (by decide) (by decide))).trans dr⟩
      change (foldFactor.run h t position a 6).val = _
      rw [res, show (a 6).val = _ from total, read, Finset.prod_range_succ]
      simp only [factorValue, dite_eq_left (show k < r from hk)]
      conv_rhs => rw [Nat.mul_mod]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
  exact (invariant r le_rfl).2.2.1


/-- The fixed scanner supports all bounded auxiliary moduli, including
composite ones, and every distinguished row or the full-product sentinel. -/
theorem productResidue_eval {r w : ℕ} (bits : Fin r × Fin w → Bool) (tail : List Bool)
    (deleted q : ℕ) (valid : deleted ≤ r) (qpos : 0 < q)
    (qmax : q ≤ auxiliaryBound (factorTape bits tail)) :
    let t := factorTape bits tail
    productResidue.eval t (productResiduePosition t deleted q) =
      (∏ i : Fin r, if i.val = deleted then 1 else (wordValue (fun j => bits (i,j))).toNat)%q := by
  let t := factorTape bits tail
  let L := t.length
  let A := L+2
  let C := A^5
  let req := productResiduePosition t deleted q
  have len : L = r+w+2+r*w+tail.length := factorTape_length bits tail
  have two : 2 ≤ A := by dsimp [A]; omega
  have apow (n : ℕ) (hn : n < 5) : A^n < C := Nat.pow_lt_pow_right (by omega) hn
  have Afit : A < C := by simpa only [pow_one] using apow 1 (by decide)
  have fit : L < C := by dsimp [A] at Afit; omega
  have one : 1 < C := by omega
  have hp : 0 < C := by omega
  change q ≤ A^2 at qmax
  have asq : 4 ≤ A^2 := Nat.pow_le_pow_left two 2
  have auxFit : A^2+1 ≤ A^3 := calc
    _ ≤ A^2*2 := by omega
    _ ≤ A^2*A := Nat.mul_le_mul_left _ two
    _ = A^3 := (pow_succ A 2).symm
  have square : q*q ≤ C := calc
    q*q ≤ A^2*A^2 := Nat.mul_le_mul qmax qmax
    _ = A^4 := by ring
    _ ≤ C := (apow 4 (by decide)).le
  have qroom : 2*q+2 < C := calc
    _ ≤ 2*(A^2)+2 := by omega
    _ < 4*(A^2) := by omega
    _ ≤ A^4 := by
      rw [show A^4 = A^2*A^2 by ring]
      exact Nat.mul_le_mul_right _ asq
    _ ≤ C := (apow 4 (by decide)).le
  have qfit : q < C := by omega
  have af : A^2 < C := apow 2 (by decide)
  have bf : A^2+1 < C := auxFit.trans_lt (apow 3 (by decide))
  have requestFit : req < C :=
    (productResiduePosition_lt t deleted q (by omega) qmax).trans (apow 4 (by decide))
  have eqs (s : Fin 9 → Fin C) :
      ((.arith .mod .position requestBase : Expr 9).eval hp t req s).val = q ∧
      ((.arith .div .position requestBase : Expr 9).eval hp t req s).val = deleted := by
    have base : (requestBase.eval hp t req s).val = A^2+1 := by
      change (((((L%C+2%C)%C)*((L%C+2%C)%C))%C)+(1%C))%C = _
      rw [Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (show 2 < C by omega),
        Nat.mod_eq_of_lt Afit, Nat.mod_eq_of_lt one, ← pow_two,
        Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf]
    have modEq : req%(A^2+1) = q := by
      change (deleted*(A^2+1)+q)%(A^2+1) = q
      rw [Nat.mul_comm deleted, Nat.mul_add_mod, Nat.mod_eq_of_lt (show q < A^2+1 by omega)]
    have divEq : req/(A^2+1) = deleted := by
      change (deleted*(A^2+1)+q)/(A^2+1) = deleted
      rw [Nat.mul_comm deleted, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show q < A^2+1 by omega), Nat.add_zero]
    change (((req%C)%(requestBase.eval hp t req s).val)%C = q) ∧
      (((req%C)/(requestBase.eval hp t req s).val)%C = deleted)
    rw [base, Nat.mod_eq_of_lt requestFit, modEq, divEq, Nat.mod_eq_of_lt qfit,
      Nat.mod_eq_of_lt (show deleted < C by omega)]
    exact ⟨rfl,rfl⟩
  let z : Fin 9 → Fin C := fun _ => ⟨0,hp⟩
  let a := (unary 0 1).run hp t req z
  let b := (unary 0 2).run hp t req a
  let suffix := List.ofFn (bits ∘ (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm) ++ tail
  obtain ⟨a0,a1,aframe⟩ := unary_correct t req one z 0 1 (by decide) [] (putNat w ++ suffix)
    r (by simp [t, suffix, factorTape, List.append_assoc]) fit rfl
  obtain ⟨b0,b2,bframe⟩ := unary_correct t req one a 0 2 (by decide) (putNat r) suffix w
    (by simp [t, suffix, factorTape, List.append_assoc]) fit
    (by simpa only [List.length_nil, Nat.zero_add] using a0)
  have b0' : (b 0).val = r+w+2 := by rw [b0]; simp [putNat]; omega
  have b1 : (b 1).val = r := (congrArg Fin.val (bframe 1 (by decide) (by decide))).trans a1
  have b5 : (b 5).val = 0 := congrArg Fin.val
    ((bframe 5 (by decide) (by decide)).trans (aframe 5 (by decide) (by decide)))
  let c := Function.update b 3 ⟨q,qfit⟩
  let d := Function.update c 4 ⟨deleted,by omega⟩
  let e := Function.update d 6 ⟨1%q,(Nat.mod_lt 1 qpos).trans qfit⟩
  have cRun : (.set 3 (.arith .mod .position requestBase) : Code 9).run hp t req b = c := by
    simp only [c, Code.run]
    exact congrArg (Function.update b 3) (Fin.ext (eqs b).1)
  have dRun : (.set 4 (.arith .div .position requestBase) : Code 9).run hp t req c = d := by
    simp only [d, Code.run]
    exact congrArg (Function.update c 4) (Fin.ext (eqs c).2)
  have ld : (d 3).val = q := by simp [d,c]
  have eRun : (.set 6 (.arith .mod (.const 1) (.reg 3)) : Code 9).run hp t req d = e := by
    simp only [e, Code.run]
    apply congrArg (Function.update d 6)
    apply Fin.ext
    change ((1%C)%(d 3).val)%C = 1%q
    rw [ld, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt ((Nat.mod_lt 1 qpos).trans qfit)]
  have e0 : (e 0).val = r+w+2 := by simp [e,d,c,Function.update_of_ne,b0']
  have e1 : (e 1).val = r := by simp [e,d,c,Function.update_of_ne,b1]
  have e2 : (e 2).val = w := by simpa [e,d,c,Function.update_of_ne] using b2
  have e3 : (e 3).val = q := by simp [e,ld]
  have e4 : (e 4).val = deleted := by simp [e,d]
  have e5 : (e 5).val = 0 := by simp [e,d,c,Function.update_of_ne,b5]
  have e6 : (e 6).val = 1%q := by simp [e]
  have run : factorScan.run hp t req z = (foldFactor.run hp t req)^[r] e := by
    change (foldFactor.run hp t req)^[(((.set 6 (.arith .mod (.const 1) (.reg 3)) : Code 9).run
      hp t req ((.set 4 (.arith .div .position requestBase) : Code 9).run hp t req
        ((.set 3 (.arith .mod .position requestBase) : Code 9).run hp t req b))) 1).val]
      ((.set 6 (.arith .mod (.const 1) (.reg 3)) : Code 9).run hp t req
      ((.set 4 (.arith .div .position requestBase) : Code 9).run hp t req
        ((.set 3 (.arith .mod .position requestBase) : Code 9).run hp t req b))) = _
    rw [cRun,dRun,eRun,e1]
  change (factorScan.run hp t req z 6).val = _
  rw [run, productSteps_correct bits tail req q deleted hp qpos qroom square fit e e0 e2 e3 e4 e5 e6]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (factorValue bits deleted) r]
  apply Finset.prod_congr rfl
  intro i _
  simp [factorValue, i.isLt]

theorem productResidue_operand {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted q : ℕ) (valid : deleted ≤ r) (qpos : 0 < q)
    (qmax : q ≤ auxiliaryBound (operandTape factors divisor)) :
    let t := operandTape factors divisor
    productResidue.eval t (productResiduePosition t deleted q) =
      (∏ i, selectedFactors factors deleted i)%q := by
  dsimp only [operandTape] at *
  rw [productResidue_eval _ _ deleted q valid qpos qmax]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [selectedFactors]
  rw [show wordValue (fun j : Fin w => (factors i).getLsbD j.val) = factors i from
    (wordEquiv w).symm_apply_apply (factors i)]

def sourceProductResidue : Query :=
  .pullback productResidue candidateTapeTransducer.lengthQuery candidateTapeTransducer.bitQuery

/-- Full product residue of the actual CRT bank with source-derived factors. -/
theorem sourceFullProductResidue_eval (src : Source) (q : ℕ) (qpos : 0 < q)
    (qmax : q ≤ auxiliaryBound (candidateTape src)) :
    sourceProductResidue.eval src.tape (productResiduePosition (candidateTape src) (src.crtBound+1) q) =
      (∏ i, oddBankModulus src.crtBound i)%q := by
  change productResidue.eval (candidateTapeTransducer.output src.tape) _ = _
  rw [candidateTapeTransducer_output, ← operandTape_candidateTape src,
    productResidue_operand _ _ _ _ le_rfl qpos
      (by rwa [operandTape_candidateTape]), selectedProduct_all]
  simp only [sourceWords, candidateFactor_word, candidateFullProduct]

/-- Cofactor residue of the actual CRT bank, with the omitted row indexed
by the prime underlying the checked bank coordinate. -/
theorem sourceCofactorResidue_eval (src : Source)
    (i : Fin (oddBankSize src.crtBound)) (q : ℕ) (qpos : 0 < q)
    (qmax : q ≤ auxiliaryBound (candidateTape src)) :
    sourceProductResidue.eval src.tape
      (productResiduePosition (candidateTape src) (oddBankPrime src.crtBound i) q) =
      maskCRTWeight (oddBankModulus src.crtBound) i % q := by
  have primeLe : oddBankPrime src.crtBound i ≤ src.crtBound := by
    unfold oddBankPrime
    exact (Nat.mem_primesLE.mp (Finset.mem_erase.mp ((Fintype.equivFin _).symm i).property).2).1
  change productResidue.eval (candidateTapeTransducer.output src.tape) _ = _
  rw [candidateTapeTransducer_output, ← operandTape_candidateTape src,
    productResidue_operand _ _ _ _ (primeLe.trans (Nat.le_succ _)) qpos
      (by rwa [operandTape_candidateTape])]
  simp only [selectedFactors, sourceWords, candidateFactor_word, candidateOmittedProduct]

theorem productResidues_workspace (n : ℕ) :
    productResidue.workspaceBits n ≤ productResidue.workWords*productResidue.workDegree*Nat.clog 2 (n+2) ∧
      sourceProductResidue.workspaceBits n ≤
        sourceProductResidue.workWords*sourceProductResidue.workDegree*Nat.clog 2 (n+2) :=
  ⟨productResidue.workspaceBits_le n,sourceProductResidue.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorProductResidues
