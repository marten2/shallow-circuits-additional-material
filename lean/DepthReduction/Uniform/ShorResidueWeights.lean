module

public import DepthReduction.Uniform.ShorTables

/-! # Arithmetic queries for the selected-residue truth table

The unary header supplies the prime base, generator representative,
small modulus and packing radix. The query decodes the two exponents
from a weighted-count index. Both power loops retain only a residue.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueWeights

open CircuitCode SerializedScan
open DepthReduction.Exact.ShorModExp

/-- The four small parameters are stored as unary fields. -/
def truthTape (p g q radix : ℕ) : Input :=
  Input.ofList (putNat p ++ putNat g ++ putNat q ++ putNat radix)

def truthHeader : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq (unary 0 3) (unary 0 4)))

private theorem truthHeader_run {cap : ℕ} (p g q radix pos : ℕ) (hcap : 1 < cap)
    (fit : (truthTape p g q radix).length < cap)
    (s : Fin 5 → Fin cap) (start : (s 0).val = 0) :
    let t := truthHeader.run (by omega : 0 < cap) (truthTape p g q radix) pos s
    (t 1).val = p ∧ (t 2).val = g ∧ (t 3).val = q ∧ (t 4).val = radix := by
  let input := truthTape p g q radix
  let a := (unary 0 1).run (by omega : 0 < cap) input pos s
  let b := (unary 0 2).run (by omega : 0 < cap) input pos a
  let c := (unary 0 3).run (by omega : 0 < cap) input pos b
  obtain ⟨a0, a1, _⟩ := unary_correct input pos hcap s 0 1 (by decide) []
    (putNat g ++ putNat q ++ putNat radix) p (by simp [input, truthTape, List.append_assoc])
    fit start
  obtain ⟨b0,b2,br⟩ := unary_correct input pos hcap a 0 2 (by decide) (putNat p)
    (putNat q ++ putNat radix) g (by simp [input, truthTape, List.append_assoc]) fit
    (by simpa only [List.length_nil, Nat.zero_add] using a0)
  obtain ⟨c0,c3,cr⟩ := unary_correct input pos hcap b 0 3 (by decide) (putNat p ++ putNat g)
    (putNat radix) q (by simp [input, truthTape, List.append_assoc]) fit
    (by simpa only [List.length_append] using b0)
  obtain ⟨_,e4,er⟩ := unary_correct input pos hcap c 0 4 (by decide)
    (putNat p ++ putNat g ++ putNat q) [] radix (by simp [input, truthTape]) fit
    (by simpa only [List.length_append] using c0)
  change (((unary 0 4).run _ input pos c) 1).val = p ∧
    (((unary 0 4).run _ input pos c) 2).val = g ∧
    (((unary 0 4).run _ input pos c) 3).val = q ∧
    (((unary 0 4).run _ input pos c) 4).val = radix
  rw [er 1 (by decide) (by decide), er 2 (by decide) (by decide), er 3 (by decide) (by decide)]
  have c1 : c 1 = b 1 := cr 1 (by decide) (by decide)
  have c2 : c 2 = b 2 := cr 2 (by decide) (by decide)
  have b1 : b 1 = a 1 := br 1 (by decide) (by decide)
  rw [c1, c2, b1]
  exact ⟨a1,b2,c3,e4⟩

/-- Multiply register zero by a base register, with both operands
reduced before the multiplication. Register three stores the modulus. -/
def multiplyStep (j : Fin 5) : Code 5 :=
  .set 0 (.arith .mod (.arith .mul (.reg 0) (.arith .mod (.reg j) (.reg 3))) (.reg 3))

private theorem multiplyStep_run {cap : ℕ} (input : Input) (pos : ℕ) (positive : 0 < cap)
    (s : Fin 5 → Fin cap) (j : Fin 5) (q : ℕ) (qpos : 0 < q) (sq : q*q ≤ cap)
    (qcap : q < cap) (modulus : (s 3).val = q) (acc : (s 0).val < q) :
    let t := (multiplyStep j).run positive input pos s
    (t 0).val = (s 0).val * (s j).val % q ∧ ∀ k, k ≠ 0 → t k = s k := by
  have b := Nat.mod_lt (s j).val qpos
  have prod : (s 0).val*((s j).val%q) < cap :=
    (Nat.mul_lt_mul_of_lt_of_le acc b.le qpos).trans_le sq
  have out : (s 0).val*((s j).val%q)%q < cap := (Nat.mod_lt _ qpos).trans qcap
  refine ⟨?_, fun k hk => Function.update_of_ne hk _ _⟩
  simp only [multiplyStep, Code.run, Function.update_self, Expr.eval, Arith.eval, modulus,
    Nat.mod_eq_of_lt (b.trans qcap), Nat.mod_eq_of_lt prod, Nat.mod_eq_of_lt out]
  conv_rhs => rw [Nat.mul_mod]
  rw [Nat.mod_eq_of_lt acc]

/-- Repeated modular multiplication computes a power times the initial
residue. All other registers form an unchanged frame. -/
theorem multiplyLoop_run {cap : ℕ} (input : Input) (pos : ℕ) (positive : 0 < cap)
    (s : Fin 5 → Fin cap) (j : Fin 5) (j0 : j ≠ 0) (q : ℕ) (qpos : 0 < q) (sq : q*q ≤ cap)
    (qcap : q < cap) (modulus : (s 3).val = q) (acc : (s 0).val < q) (k : ℕ) :
    let t := ((multiplyStep j).run positive input pos)^[k] s
    (t 0).val = (s 0).val * (s j).val^k % q ∧ ∀ i, i ≠ 0 → t i = s i := by
  let f := (multiplyStep j).run positive input pos
  induction k with
  | zero => simp [Nat.mod_eq_of_lt acc]
  | succ k ih =>
    let t := f^[k] s
    obtain ⟨h0, frame⟩ := ih
    have tq : (t 3).val = q := (congrArg Fin.val (frame 3 (by decide))).trans modulus
    have ta : (t 0).val < q := h0.trans_lt (Nat.mod_lt _ qpos)
    obtain ⟨u0, same⟩ := multiplyStep_run input pos positive t j q qpos sq qcap tq ta
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun i hi => (same i hi).trans (frame i hi)⟩
    change (f t 0).val = _
    rw [show (f t 0).val = _ from u0, show (t 0).val = _ from h0,
      show t j = s j from frame j j0, pow_succ, ← mul_assoc]
    exact (Nat.mod_modEq ((s 0).val*(s j).val^k) q).mul Nat.ModEq.rfl

def truthCore (count : Expr 5) : Code 5 :=
  .seq (.set 0 (.arith .mod (.const 1) (.reg 3)))
    (.seq (.repeat (.arith .mod count (.reg 4)) (multiplyStep 1))
      (.repeat (.arith .div count (.reg 4)) (multiplyStep 2)))

private theorem truthCore_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 5 → Fin cap) (count : Expr 5) (y p g q radix : ℕ)
    (hy : ∀ t : Fin 5 → Fin cap, (count.eval (by omega : 0 < cap) input pos t).val = y)
    (yr : y < cap) (pr : (s 1).val = p) (gr : (s 2).val = g) (qr : (s 3).val = q)
    (rr : (s 4).val = radix) (qpos : 0 < q) (rpos : 0 < radix) (sq : q*q ≤ cap) :
    ((truthCore count).run (by omega : 0 < cap) input pos s 0).val =
      (p^(y%radix)*g^(y/radix)) % q := by
  let posCap : 0 < cap := by omega
  let t := (.set 0 (.arith .mod (.const 1) (.reg 3)) : Code 5).run posCap input pos s
  have qcap : q < cap := qr ▸ (s 3).isLt
  have radCap : radix < cap := rr ▸ (s 4).isLt
  have tq : (t 3).val = q := qr
  have tr : (t 4).val = radix := rr
  have t0 : (t 0).val = 1%q := by
    simp only [t, Code.run, Function.update_self, Expr.eval, Arith.eval, qr,
      Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt ((Nat.mod_lt 1 qpos).trans qcap)]
  let u := ((multiplyStep 1).run posCap input pos)^[y%radix] t
  obtain ⟨u0, frame⟩ := multiplyLoop_run input pos posCap t 1 (by decide) q qpos sq qcap tq
    (t0.trans_lt (Nat.mod_lt 1 qpos)) (y%radix)
  have ug : (u 2).val = g := (congrArg Fin.val (frame 2 (by decide))).trans gr
  have uq : (u 3).val = q := (congrArg Fin.val (frame 3 (by decide))).trans qr
  have ur : (u 4).val = radix := (congrArg Fin.val (frame 4 (by decide))).trans rr
  have tp : (t 1).val = p := pr
  have uEq : (u 0).val = p^(y%radix) % q := by
    rw [show (u 0).val = _ from u0, show (t 0).val = _ from t0, tp]
    have eq := (Nat.mod_modEq 1 q).mul (Nat.ModEq.refl (p^(y%radix)))
    simpa only [Nat.ModEq, one_mul] using eq
  have m : ((.arith .mod count (.reg 4) : Expr 5).eval posCap input pos t).val = y%radix := by
    change ((count.eval posCap input pos t).val % (t 4).val) % cap = _
    rw [hy, tr, Nat.mod_eq_of_lt ((Nat.mod_lt _ rpos).trans radCap)]
  have d : ((.arith .div count (.reg 4) : Expr 5).eval posCap input pos u).val = y/radix := by
    change ((count.eval posCap input pos u).val / (u 4).val) % cap = _
    rw [hy, ur, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt yr)]
  change (((multiplyStep 2).run posCap input pos)^[
    ((.arith .div count (.reg 4) : Expr 5).eval posCap input pos
      (((multiplyStep 1).run posCap input pos)^[
        ((.arith .mod count (.reg 4) : Expr 5).eval posCap input pos t).val] t)).val]
      (((multiplyStep 1).run posCap input pos)^[
        ((.arith .mod count (.reg 4) : Expr 5).eval posCap input pos t).val] t) 0).val = _
  rw [m]
  change ((((multiplyStep 2).run posCap input pos)^[
    ((.arith .div count (.reg 4) : Expr 5).eval posCap input pos u).val] u) 0).val = _
  rw [d, (multiplyLoop_run input pos posCap u 2 (by decide) q qpos sq qcap uq
    (uEq.trans_lt (Nat.mod_lt _ qpos)) _).1, uEq, ug]
  exact (Nat.mod_modEq (p^(y%radix)) q).mul Nat.ModEq.rfl

/-- The numerical truth query for the packed valuation and unit exponent. -/
def truthQuery : Query := .counter ⟨4, 2, .seq truthHeader (truthCore .position)⟩

theorem truthQuery_eval (p g q radix y : ℕ) (qpos : 0 < q) (rpos : 0 < radix)
    (fits : y < ((truthTape p g q radix).length+2)^3) :
    truthQuery.eval (truthTape p g q radix) y =
      (p^(y%radix)*g^(y/radix)) % q := by
  let input := truthTape p g q radix
  let L := input.length
  let cap := (L+2)^3
  have size : L+2 ≤ cap := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _
  have hcap : 1 < cap := by omega
  have len : L < cap := by omega
  have small : q ≤ L := by simp [input, L, truthTape, Input.ofList, putNat]; omega
  have sq : q*q ≤ cap := by
    calc
      q*q ≤ (L+2)*(L+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L+2)^2 := (Nat.pow_two _).symm
      _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  let s : Fin 5 → Fin cap := fun _ => ⟨0, by omega⟩
  let t := truthHeader.run (by omega : 0 < cap) input y s
  obtain ⟨pr, gr, qr, rr⟩ := truthHeader_run p g q radix y hcap len s rfl
  exact truthCore_run input y hcap t .position y p g q radix
    (fun _ => Nat.mod_eq_of_lt fits) fits pr gr qr rr qpos rpos sq

theorem truthQuery_space (n : ℕ) :
    truthQuery.workspaceBits n ≤ (truthQuery.workWords*6) * Nat.clog 2 (n+2) :=
  truthQuery.workspaceBits_le n

/-- A supplied valuation and discrete-log pair for each factor is
semantically sufficient to generate exact truth-table values. This
uses the same packed weighted count (V+(rQ+1)B) as the checked
selected-residue network. -/
theorem truthQuery_selectedProduct {r : ℕ} (a v u : Fin r → ℕ) (p g q Q : ℕ)
    (x : Fin r → Bool) (qpos : 0 < q) (vb : ∀ j, v j ≤ Q) (ub : ∀ j, u j ≤ Q)
    (coverage : ∀ j, a j ≡ p^(v j)*g^(u j) [MOD q]) :
    let radix := r*Q+1
    let count := ∑ j, (v j+radix*u j)*(x j).toNat
    truthQuery.eval (truthTape p g q radix) count = selectedProduct a x % q := by
  dsimp only
  let radix := r*Q+1
  let V := ∑ j, if x j then v j else 0
  let B := ∑ j, if x j then u j else 0
  have bound (w : Fin r → ℕ) (hw : ∀ j, w j ≤ Q) :
      (∑ j, if x j then w j else 0) ≤ r*Q := by
    calc
      _ ≤ ∑ _ : Fin r, Q := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact hw j
        · exact Nat.zero_le _
      _ = _ := by simp
  have hV : V < radix := Nat.lt_succ_of_le (bound v vb)
  have hB : B < radix := Nat.lt_succ_of_le (bound u ub)
  have packed : (∑ j, (v j+radix*u j)*(x j).toNat) = V+radix*B := by
    dsimp only [V,B]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp
  have fit : V+radix*B < ((truthTape p g q radix).length+2)^3 := by
    have lt : V+radix*B < radix*(B+1) := by rw [Nat.mul_add, mul_one]; omega
    have one := Nat.mul_le_mul_left radix (show B+1 ≤ radix from hB)
    have z : radix ≤ (truthTape p g q radix).length := by
      simp [truthTape, Input.ofList, putNat]
      omega
    calc
      _ < radix*radix := lt.trans_le one
      _ ≤ ((truthTape p g q radix).length+2)*((truthTape p g q radix).length+2) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  rw [packed, truthQuery_eval p g q radix _ qpos (by simp [radix]) fit,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hV, Nat.add_mul_div_left _ _ (by simp [radix]),
    Nat.div_eq_of_lt hV, zero_add]
  have values :
      selectedProduct a x ≡
        ∏ j : Fin r, (p^(if x j then v j else 0)*g^(if x j then u j else 0)) [MOD q] := by
    unfold selectedProduct
    apply Nat.ModEq.prod
    intro j _
    cases h : x j
    · simp [Nat.ModEq]
    · simpa only [h, ite_true] using coverage j
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at values
  exact values.symm

def truthStride : Expr 5 := .arith .add .length (.const 1)

def truthHalf : Code 5 := .set 0 (.arith .div (.reg 0) (.const 2))

private theorem truthHalf_run {cap : ℕ} (input : Input) (pos : ℕ) (positive : 0 < cap)
    (large : 2 < cap) (s : Fin 5 → Fin cap) (j : ℕ) :
    (((truthHalf.run positive input pos)^[j] s) 0).val = (s 0).val / 2^j := by
  let f := truthHalf.run positive input pos
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have fits : ((f^[j] s) 0).val / 2 < cap :=
      (Nat.div_le_self _ _).trans_lt (Fin.isLt _)
    change (((f^[j] s) 0).val / (2%cap)) % cap = _
    rw [Nat.mod_eq_of_lt large, Nat.mod_eq_of_lt fits, show ((f^[j] s) 0).val = _ from ih,
      Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- A fixed query for a single truth bit. Its position packs a
weighted-count index followed by a bit index. -/
def truthBitQuery : Query :=
  .counter ⟨4, 3, .seq truthHeader
    (.seq (truthCore (.arith .div .position truthStride))
      (.seq (.repeat (.arith .mod .position truthStride) truthHalf)
        (.set 0 (.arith .mod (.reg 0) (.const 2)))))⟩

theorem truthBitQuery_eval (p g q radix y bit : ℕ) (qpos : 0 < q) (rpos : 0 < radix)
    (fits : y < ((truthTape p g q radix).length+2)^3)
    (bitFits : bit < ShorTables.stride (truthTape p g q radix)) :
    let input := truthTape p g q radix
    (truthBitQuery.eval input (ShorTables.packedPosition input y bit)).testBit 0 =
      ((p^(y%radix)*g^(y/radix)) % q).testBit bit := by
  dsimp only
  let input := truthTape p g q radix
  let L := input.length
  let cap := (L+2)^4
  let idx := ShorTables.packedPosition input y bit
  have size : L+2 ≤ cap := Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _
  have len : L < cap := by omega
  have large : 2 < cap := by
    have lo : 2^4 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 1 < cap := by omega
  have fity : y < cap := fits.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have small : q ≤ L := by simp [input, L, truthTape, Input.ofList, putNat]; omega
  have sq : q*q ≤ cap := by
    calc
      q*q ≤ (L+2)*(L+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L+2)^2 := (Nat.pow_two _).symm
      _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
  have hbit : bit < L+1 := bitFits
  have idxLt : idx < cap := by
    have hy : y+1 ≤ (L+2)^3 := fits
    calc
      idx < (L+1)*(y+1) := by
        rw [show idx = (L+1)*y+bit from rfl, Nat.mul_add, mul_one]
        omega
      _ < (L+2)*(y+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ cap := by
        rw [show cap = (L+2)*(L+2)^3 from by dsimp [cap]; rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_le_mul_left _ hy
  have indexDiv : idx/(L+1) = y := by
    rw [show idx = bit+(L+1)*y by simp [idx, ShorTables.packedPosition, ShorTables.stride, L, Nat.add_comm],
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hbit, zero_add]
  have indexMod : idx%(L+1) = bit := by
    rw [show idx = bit+(L+1)*y by simp [idx, ShorTables.packedPosition, ShorTables.stride, L, Nat.add_comm],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbit]
  let posCap : 0 < cap := by omega
  let s : Fin 5 → Fin cap := fun _ => ⟨0, posCap⟩
  let t := truthHeader.run posCap input idx s
  obtain ⟨pr, gr, qr, rr⟩ := truthHeader_run p g q radix idx hcap len s rfl
  let count : Expr 5 := .arith .div .position truthStride
  have estride (state : Fin 5 → Fin cap) :
      (truthStride.eval posCap input idx state).val = L+1 := by
    simp only [truthStride, Expr.eval, Arith.eval, show input.length = L from rfl,
      Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt (show L+1 < cap by omega)]
  have ey (state : Fin 5 → Fin cap) : (count.eval posCap input idx state).val = y := by
    change (idx % cap / (truthStride.eval posCap input idx state).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt idxLt, indexDiv, Nat.mod_eq_of_lt fity]
  let u := (truthCore count).run posCap input idx t
  have ru : (u 0).val = (p^(y%radix)*g^(y/radix)) % q :=
    truthCore_run input idx hcap t count y p g q radix ey fity pr gr qr rr qpos rpos sq
  let jExpr : Expr 5 := .arith .mod .position truthStride
  have ej : (jExpr.eval posCap input idx u).val = bit := by
    change (idx % cap % (truthStride.eval posCap input idx u).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt idxLt, indexMod, Nat.mod_eq_of_lt (show bit < cap by omega)]
  let v := (.repeat jExpr truthHalf : Code 5).run posCap input idx u
  have rv : (v 0).val = ((p^(y%radix)*g^(y/radix)) % q) / 2^bit := by
    change (((truthHalf.run posCap input idx)^[(jExpr.eval posCap input idx u).val] u) 0).val = _
    rw [ej, truthHalf_run _ _ _ large, ru]
  change (((.set 0 (.arith .mod (.reg 0) (.const 2)) : Code 5).run posCap input idx v 0).val).testBit 0 = _
  have lt : (v 0).val % 2 < cap := (Nat.mod_lt _ (by decide)).trans large
  simp only [Code.run, Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large]
  rw [Nat.mod_eq_of_lt lt, Nat.testBit_zero, Nat.mod_mod, rv, Nat.testBit_eq_decide_div_mod_eq]

theorem truthBitQuery_space (n : ℕ) :
    truthBitQuery.workspaceBits n ≤ (truthBitQuery.workWords*8) * Nat.clog 2 (n+2) :=
  truthBitQuery.workspaceBits_le n

/-- The actual weighted count fits the fixed truth-bit query on every
covered set of valuation/exponent coordinates. Indices past the
residue word are clamped to a position which is already zero. -/
theorem truthBitQuery_selectedProduct {r : ℕ} (a v u : Fin r → ℕ) (p g q Q bit : ℕ)
    (x : Fin r → Bool) (qpos : 0 < q) (vb : ∀ j, v j ≤ Q) (ub : ∀ j, u j ≤ Q)
    (coverage : ∀ j, a j ≡ p^(v j)*g^(u j) [MOD q]) :
    let radix := r*Q+1
    let count := ∑ j, (v j+radix*u j)*(x j).toNat
    let input := truthTape p g q radix
    (truthBitQuery.eval input
      (ShorTables.packedPosition input count (min bit input.length))).testBit 0 =
      (selectedProduct a x % q).testBit bit := by
  dsimp only
  let radix := r*Q+1
  let input := truthTape p g q radix
  let count := ∑ j, (v j+radix*u j)*(x j).toNat
  have bd : count ≤ r*(Q+radix*Q) := by
    calc
      _ ≤ ∑ _ : Fin r, (Q+radix*Q) := by
        unfold count
        apply Finset.sum_le_sum
        intro j _
        cases value : x j
        · simp
        · simpa only [value, Bool.toNat_true, mul_one] using
            Nat.add_le_add (vb j) (Nat.mul_le_mul_left radix (ub j))
      _ = _ := by simp
  have packedSq : r*(Q+radix*Q)+1 = radix^2 := by dsimp [radix]; ring
  have baseSize : radix ≤ input.length := by
    simp [input, truthTape, Input.ofList, putNat]
    omega
  have fit : count < (input.length+2)^3 := by
    calc
      _ < radix^2 := by omega
      _ ≤ (input.length+2)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have bitFits : min bit input.length < ShorTables.stride input :=
    Nat.lt_succ_of_le (min_le_right _ _)
  rw [truthBitQuery_eval p g q radix count _ qpos (by simp [radix]) fit bitFits,
    ← truthQuery_eval p g q radix count qpos (by simp [radix]) fit,
    truthQuery_selectedProduct a v u p g q Q x qpos vb ub coverage]
  by_cases hb : bit ≤ input.length
  · rw [Nat.min_eq_left hb]
  · have qsize : q ≤ input.length := by
      simp [input, truthTape, Input.ofList, putNat]
      omega
    have small : selectedProduct a x % q < 2^input.length :=
      ((Nat.mod_lt _ qpos).trans_le qsize).trans Nat.lt_two_pow_self
    rw [Nat.min_eq_right (by omega), Nat.testBit_lt_two_pow small,
      Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

end DepthReduction.Uniform.ShorResidueWeights
