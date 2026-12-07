module

public import DepthReduction.Uniform.SerializedScan
public import DepthReduction.Exact.ShorReconstruction
public import Mathlib.Algebra.Order.Floor.Div

/-! # Bounded queries for the rounded CRT reconstruction arm

A read-only arm record supplies the positive small modulus, the residue
of the CRT weight inverse, and the small rounding scale in unary. A
query computes the exact rounded coefficient from the weighted-count
index, or emits one bit of it. The inverse residue is supplied data.
The large CRT weight and large-modulus correction fields are separate.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorTables

open CircuitCode SerializedScan
open DepthReduction.Exact.CatalyticQFT
open DepthReduction.Exact.ShorModExp
open DepthReduction.Exact.DyadicCatalysis

/-- Encode a small CRT arm, allowing other read-only data after its header. -/
def armTape (q inv scale : ℕ) (tail : List Bool) : Input :=
  Input.ofList (putNat q ++ putNat inv ++ putNat scale ++ tail)

def armHeader : Code 4 :=
  .seq (unary 0 1) (.seq (unary 0 2) (unary 0 3))

private theorem header_lengths (q inv scale : ℕ) (tail : List Bool) :
    q ≤ (armTape q inv scale tail).length ∧ inv ≤ (armTape q inv scale tail).length ∧
      scale ≤ (armTape q inv scale tail).length := by
  simp [armTape, Input.ofList, putNat]
  omega

theorem armHeader_correct {cap : ℕ} (q inv scale : ℕ) (tail : List Bool) (pos : ℕ)
    (hcap : 1 < cap) (fits : (armTape q inv scale tail).length < cap)
    (s : Fin 4 → Fin cap) (start : (s 0).val = 0) :
    let t := (armHeader.run (by omega : 0 < cap) (armTape q inv scale tail) pos s)
    (t 1).val = q ∧ (t 2).val = inv ∧ (t 3).val = scale := by
  let input := armTape q inv scale tail
  let h₁ := (unary 0 1).run (by omega : 0 < cap) input pos s
  let h₂ := (unary 0 2).run (by omega : 0 < cap) input pos h₁
  have a := unary_correct input pos hcap s 0 1 (by decide) []
    (putNat inv ++ putNat scale ++ tail) q (by simp [input, armTape, List.append_assoc])
    fits start
  have b := unary_correct input pos hcap h₁ 0 2 (by decide) (putNat q)
    (putNat scale ++ tail) inv (by simp [input, armTape, List.append_assoc])
    fits (by simpa only [List.length_nil, Nat.zero_add] using a.1)
  have c := unary_correct input pos hcap h₂ 0 3 (by decide) (putNat q ++ putNat inv)
    tail scale (by simp [input, armTape, List.append_assoc])
    fits (by simpa only [List.length_append] using b.1)
  have hb : (h₂ 1).val = q := by
    have h₁₂ : h₂ 1 = h₁ 1 := b.2.2 1 (by decide) (by decide)
    rw [h₁₂]
    exact a.2.1
  change (((unary 0 3).run _ input pos h₂) 1).val = q ∧
    (((unary 0 3).run _ input pos h₂) 2).val = inv ∧
    (((unary 0 3).run _ input pos h₂) 3).val = scale
  rw [c.2.2 1 (by decide) (by decide), c.2.2 2 (by decide) (by decide)]
  exact ⟨hb, b.2.1, c.2.1⟩

/-- Form the small representative of the CRT coefficient. -/
def coefficient (q inv y : ℕ) : ℕ := ((y % q) * inv) % q

/-- The rounded arm's integer formula, with no real arithmetic in the machine. -/
def rounded (q inv scale y : ℕ) : ℕ := (scale * coefficient q inv y + q - 1) / q

def coefficientExpr (count : Expr 4) : Expr 4 :=
  .arith .mod (.arith .mul (.arith .mod count (.reg 1)) (.reg 2)) (.reg 1)

def roundedExpr (count : Expr 4) : Expr 4 :=
  .arith .div
    (.arith .sub (.arith .add (.arith .mul (.reg 3) (coefficientExpr count)) (.reg 1)) (.const 1))
    (.reg 1)

private theorem roundedExpr_eval {cap : ℕ} (input : Input) (pos : ℕ)
    (positive : 0 < cap) (s : Fin 4 → Fin cap) (count : Expr 4)
    (q inv scale y L : ℕ) (qpos : 0 < q)
    (hq : (s 1).val = q) (hi : (s 2).val = inv) (hs : (s 3).val = scale)
    (hy : (count.eval positive input pos s).val = y)
    (qsmall : q ≤ L) (ismall : inv ≤ L) (ssmall : scale ≤ L)
    (fits : (L+2)^2 ≤ cap) :
    ((roundedExpr count).eval positive input pos s).val = rounded q inv scale y := by
  have LL : L*L + L < cap := by
    rw [Nat.pow_two] at fits
    nlinarith
  have lt1 : 1 < cap := by
    rw [Nat.pow_two] at fits
    nlinarith
  have yq : y % q < q := Nat.mod_lt _ qpos
  have yCap : y % q < cap := by omega
  have product1 : (y%q)*inv < cap := by
    have p : (y%q)*inv ≤ L*L := Nat.mul_le_mul (yq.le.trans qsmall) ismall
    omega
  have ul : coefficient q inv y < q := Nat.mod_lt _ qpos
  have uCap : coefficient q inv y < cap := by omega
  have prod : scale * coefficient q inv y ≤ L*L :=
    Nat.mul_le_mul ssmall (ul.le.trans qsmall)
  have prodCap : scale * coefficient q inv y < cap := by omega
  have addCap : scale * coefficient q inv y + q < cap := by omega
  have subCap : scale * coefficient q inv y + q - 1 < cap := by omega
  have divCap : rounded q inv scale y < cap :=
    (Nat.div_le_self _ _).trans_lt subCap
  change ((roundedExpr count).eval positive input pos s).val = _
  simp only [roundedExpr, coefficientExpr, Expr.eval, Arith.eval, hq, hi, hs, hy,
    Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt yCap, Nat.mod_eq_of_lt product1]
  change (((scale * (coefficient q inv y % cap) % cap + q) % cap - 1) % cap / q) % cap =
    rounded q inv scale y
  rw [Nat.mod_eq_of_lt uCap, Nat.mod_eq_of_lt prodCap, Nat.mod_eq_of_lt addCap,
    Nat.mod_eq_of_lt subCap]
  exact Nat.mod_eq_of_lt divCap

/-- Query a full rounded word when its index fits in one bounded register. -/
def roundedQuery : Query :=
  .counter ⟨3, 2, .seq armHeader (.set 0 (roundedExpr .position))⟩

theorem roundedQuery_eval (q inv scale y : ℕ) (tail : List Bool) (qpos : 0 < q)
    (inRange : y < ((armTape q inv scale tail).length+2)^3) :
    roundedQuery.eval (armTape q inv scale tail) y = rounded q inv scale y := by
  let input := armTape q inv scale tail
  let L := input.length
  let cap := (L+2)^3
  have fit : (L+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have big : L+2 ≤ (L+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hcap : 1 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  let h := armHeader.run (by omega : 0 < cap) input y z
  obtain ⟨h1,h2,h3⟩ := armHeader_correct q inv scale tail y hcap
    (show L < cap by omega) z rfl
  obtain ⟨lq,li,ls⟩ := header_lengths q inv scale tail
  change ((armHeader.seq (.set 0 (roundedExpr .position))).run _ input y z 0).val = _
  simp only [Code.run, Function.update_self]
  exact roundedExpr_eval input y _ h .position q inv scale y L qpos h1 h2 h3
    (Nat.mod_eq_of_lt inRange) lq li ls fit

/-- Position stride for the requested bit of a rounded row. -/
def stride (input : Input) : ℕ := input.length + 1

def packedPosition (input : Input) (y bit : ℕ) : ℕ := stride input*y + bit

def strideExpr : Expr 4 := .arith .add .length (.const 1)

def halve : Code 4 := .set 0 (.arith .div (.reg 0) (.const 2))

private theorem halve_run {cap : ℕ} (pos : 0 < cap) (hcap : 2 < cap) (t : Input) (idx : ℕ)
    (s : Fin 4 → Fin cap) (j : ℕ) :
    (((halve.run pos t idx)^[j] s) 0).val = (s 0).val / 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have fit : (((halve.run pos t idx)^[j] s) 0).val / 2 < cap :=
      (Nat.div_le_self _ _).trans_lt (Fin.isLt _)
    change (((halve.run pos t idx)^[j] s) 0).val / (2 % cap) % cap = _
    rw [Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt fit, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- Emit a bit from the small rounded CRT field. The tape position
packs the weighted count and bit index using the tape length. -/
def roundedBitQuery : Query :=
  .counter ⟨3, 3, .seq armHeader
    (.seq (.set 0 (roundedExpr (.arith .div .position strideExpr)))
      (.seq (.repeat (.arith .mod .position strideExpr) halve)
        (.set 0 (.arith .mod (.reg 0) (.const 2)))))⟩

theorem roundedBitQuery_eval (q inv scale y bit : ℕ) (tail : List Bool) (qpos : 0 < q)
    (inRange : y < ((armTape q inv scale tail).length+2)^3)
    (bitRange : bit < stride (armTape q inv scale tail)) :
    (roundedBitQuery.eval (armTape q inv scale tail)
      (packedPosition (armTape q inv scale tail) y bit)).testBit 0 =
        (rounded q inv scale y).testBit bit := by
  let input := armTape q inv scale tail
  let L := input.length
  let cap := (L+2)^4
  let idx := packedPosition input y bit
  have fit : (L+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have big : L+2 ≤ (L+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have large : 2 < cap := by
    have h : 2^4 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 1 < cap := by omega
  have hb : bit < L+1 := bitRange
  have hp : idx < cap := by
    have hb' : L+1 < L+2 := by omega
    have hy : y+1 ≤ (L+2)^3 := inRange
    calc
      idx < (L+1)*(y+1) := by
        rw [show idx = (L+1)*y+bit from rfl, Nat.mul_add, mul_one]
        omega
      _ < (L+2)*(y+1) := Nat.mul_lt_mul_of_pos_right hb' (by omega)
      _ ≤ cap := by rw [show cap = (L+2)*(L+2)^3 from by dsimp [cap]; rw [Nat.pow_succ, Nat.mul_comm]]; exact Nat.mul_le_mul_left _ hy
  have indexDiv : idx/(L+1) = y := by
    rw [show idx = bit+(L+1)*y by simp [idx, packedPosition, stride, L, Nat.add_comm],
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  have indexMod : idx%(L+1) = bit := by
    rw [show idx = bit+(L+1)*y by simp [idx, packedPosition, stride, L, Nat.add_comm],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  let z : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  let h := armHeader.run (by omega : 0 < cap) input idx z
  obtain ⟨h1,h2,h3⟩ := armHeader_correct q inv scale tail idx hcap
    (show L < cap by omega) z rfl
  obtain ⟨lq,li,ls⟩ := header_lengths q inv scale tail
  let yExpr : Expr 4 := .arith .div .position strideExpr
  have estride (s : Fin 4 → Fin cap) :
      ((strideExpr.eval (by omega : 0 < cap) input idx s).val) = L+1 := by
    simp only [strideExpr, Expr.eval, Arith.eval, show input.length = L from rfl,
      Nat.mod_eq_of_lt (show L < cap by omega), Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt (show L+1 < cap by omega)]
  have iy : (yExpr.eval (by omega : 0 < cap) input idx h).val = y := by
    have yBound : y < cap := inRange.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
    change (idx % cap / (strideExpr.eval _ input idx h).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt hp, indexDiv, Nat.mod_eq_of_lt yBound]
  let first := (.set 0 (roundedExpr yExpr) : Code 4).run (by omega : 0 < cap) input idx h
  have f0 : (first 0).val = rounded q inv scale y :=
    roundedExpr_eval input idx _ h yExpr q inv scale y L qpos h1 h2 h3 iy lq li ls fit
  have ib : ((.arith .mod .position strideExpr : Expr 4).eval
      (by omega : 0 < cap) input idx first).val = bit := by
    change (idx % cap % (strideExpr.eval _ input idx first).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt hp, indexMod, Nat.mod_eq_of_lt (show bit < cap by omega)]
  let h' := ((.repeat (.arith .mod .position strideExpr) halve : Code 4).run
    (by omega : 0 < cap) input idx first)
  have final : (h' 0).val = rounded q inv scale y / 2^bit := by
    change ((((halve.run _ input idx)^[(Expr.eval _ input idx first _).val]) first) 0).val = _
    rw [ib, halve_run _ large, f0]
  change (((.set 0 (.arith .mod (.reg 0) (.const 2)) : Code 4).run _ input idx h' 0).val).testBit 0 = _
  have lt : (h' 0).val % 2 < cap := (Nat.mod_lt _ (by decide)).trans large
  simp only [Code.run, Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt large]
  rw [Nat.mod_eq_of_lt lt, Nat.testBit_zero, Nat.mod_mod, final, Nat.testBit_eq_decide_div_mod_eq]

theorem roundedBitQuery_space (n : ℕ) :
    roundedBitQuery.workspaceBits n ≤ (roundedBitQuery.workWords * 8) * Nat.clog 2 (n+2) :=
  roundedBitQuery.workspaceBits_le n

/-- The natural-number ceiling division is exactly the ceiling used by
the checked reconstruction arm. -/
theorem rounded_eq_real (q inv scale y : ℕ) (qpos : 0 < q) :
    rounded q inv scale y = ⌈(scale : ℝ) * coefficient q inv y / (q : ℝ)⌉₊ := by
  let u := coefficient q inv y
  have cmp (k : ℕ) :
      rounded q inv scale y ≤ k ↔ ⌈(scale : ℝ) * u / (q : ℝ)⌉₊ ≤ k := by
    change (scale * u + q - 1) / q ≤ k ↔ _
    rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul qpos,
      Nat.ceil_le, div_le_iff₀ (by exact_mod_cast qpos : (0 : ℝ) < q)]
    rw [mul_comm (k : ℝ) (q : ℝ)]
    exact_mod_cast (Iff.rfl : (scale*u ≤ q*k) ↔ (scale*u ≤ q*k))
  apply le_antisymm
  · exact (cmp _).mpr le_rfl
  · exact (cmp _).mp le_rfl

/-- The canonical unsigned inverse residue supplied for an arm. -/
noncomputable def inverseResidue (q Q : ℕ) (h : Q.Coprime q) : ℕ :=
  ((↑((ZMod.unitOfCoprime Q h)⁻¹)) : ZMod q).val

theorem coefficient_eq_maskCRTTable (q Q y : ℕ) (cop : Q.Coprime q) (qpos : 0 < q) :
    coefficient q (inverseResidue q Q cop) y = maskCRTTable q Q (y%q) cop := by
  let _ : NeZero q := ⟨qpos.ne'⟩
  rw [coefficient, ← ZMod.val_natCast, Nat.cast_mul, inverseResidue, ZMod.natCast_zmod_val]
  rw [maskCRTTable, mul_comm]

/-- The emitted bit is the rounded half of the checked CRT reconstruction
arm. The count may be any representative of the same residue, including
the weighted occurrence count used by `reconstruction_arm_network`. -/
theorem reconstructionArm_rounded_bit {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (b h n D N : ℕ)
    (x : Fin s × Fin b → Bool) (i : Fin s) (j : Fin h) (y : ℕ) (tail : List Bool)
    (qpos : 0 < q i) (yEq : y ≡ (wordValue (fun k => x (i,k))).toNat [MOD q i]) :
    let inv := inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i)
    let input := armTape (q i) inv D tail
    y < (input.length+2)^3 → j.val < stride input →
    (roundedBitQuery.eval input (packedPosition input y j.val)).testBit 0 =
      reconstructionArmBits q pair b h n D N x (i, .inl j) := by
  dsimp only
  intro high bit
  rw [roundedBitQuery_eval _ _ _ _ _ _ qpos high bit, rounded_eq_real _ _ _ _ qpos,
    coefficient_eq_maskCRTTable _ _ _ _ qpos]
  unfold reconstructionArmBits
  rw [yEq]
  rfl

/-- The exact occurrence count used by the checked reconstruction
threshold layer before its small lookup. -/
def armCount {s b : ℕ} (q : Fin s → ℕ) (x : Fin s × Fin b → Bool) (i : Fin s) : ℕ :=
  ∑ j : Fin b, (2^j.val % q i) * (x (i,j)).toNat

theorem armCount_bound {s b : ℕ} (q : Fin s → ℕ) (x : Fin s × Fin b → Bool)
    (i : Fin s) (qpos : 0 < q i) :
    armCount q x i ≤ b*q i := by
  calc
    _ ≤ ∑ _ : Fin b, q i := by
      apply Finset.sum_le_sum
      intro j _
      cases v : x (i,j)
      · simp
      · simpa only [v, Bool.toNat_true, mul_one] using (Nat.mod_lt (2^j.val) qpos).le
    _ = _ := by simp

theorem armCount_modEq {s b : ℕ} (q : Fin s → ℕ) (x : Fin s × Fin b → Bool)
    (i : Fin s) :
    armCount q x i ≡ (wordValue (fun j => x (i,j))).toNat [MOD q i] := by
  let a := wordValue (fun j => x (i,j))
  have num : (∑ j : Fin b, 2^j.val*(x (i,j)).toNat) = a.toNat := by
    have bits (j : Fin b) : x (i,j) = a.toNat.testBit j.val :=
      (congrFun ((wordEquiv b).apply_symm_apply (fun j => x (i,j))) j).symm
    simp only [bits]
    exact maskBinary_weight b a.toNat a.isLt
  rw [← num]
  exact Nat.ModEq.sum (fun j _ => (Nat.mod_modEq (2^j.val) (q i)).mul Nat.ModEq.rfl)

/-- Supplying the unary row dimensions makes every true occurrence
count and output index fit the fixed query. -/
theorem reconstructionArm_rounded_count_bit {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (b h n D N : ℕ)
    (x : Fin s × Fin b → Bool) (i : Fin s) (j : Fin h) (qpos : 0 < q i) :
    let inv := inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i)
    let input := armTape (q i) inv D (putNat b ++ putNat h)
    (roundedBitQuery.eval input (packedPosition input (armCount q x i) j.val)).testBit 0 =
      reconstructionArmBits q pair b h n D N x (i, .inl j) := by
  dsimp only
  apply reconstructionArm_rounded_bit q pair _ _ _ _ _ _ _ _ _ _ qpos (armCount_modEq q x i)
  · let T := armTape (q i)
      (inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i))
      D (putNat b ++ putNat h)
    have sizeQ : q i ≤ T.length := (header_lengths _ _ _ _).1
    have sizeB : b ≤ T.length := by simp [T, armTape, Input.ofList, putNat]; omega
    have bound := (armCount_bound q x i qpos).trans (Nat.mul_le_mul sizeB sizeQ)
    have power : T.length*T.length < (T.length+2)^3 := by
      have h₁ : T.length^2 < (T.length+2)^2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
      simpa only [Nat.pow_two] using
        h₁.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
    exact bound.trans_lt power
  · have hj := j.isLt
    simp [stride, armTape, Input.ofList, putNat]
    omega

end DepthReduction.Uniform.ShorTables
