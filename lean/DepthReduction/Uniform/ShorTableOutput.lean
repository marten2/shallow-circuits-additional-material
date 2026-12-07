module

public import DepthReduction.Uniform.ShorTables

/-! # Indexed output of a supplied CRT correction table

An arm's wide residue word may exceed a work register. Its bits are
supplied in a rectangular read-only table, one row per small coefficient.
The query computes the coefficient and reads only the requested bit.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorTableOutput

open CircuitCode ShorTables
open DepthReduction.Exact.CatalyticQFT
open DepthReduction.Exact.ShorModExp
open DepthReduction.Exact.DyadicCatalysis

/-- A unary header followed by the table bits in row-major order. -/
def wordTape (q inv n : ℕ) (table : Fin q × Fin n → Bool) (tail : List Bool) : Input :=
  armTape q inv n (List.ofFn (table ∘ finProdFinEquiv.symm) ++ tail)

/-- The header length is the sum of the unary lengths of its fields. -/
def headerLengthExpr : Expr 4 :=
  .arith .add (.const 3) (.arith .add (.reg 1) (.arith .add (.reg 2) (.reg 3)))

def rowExpr : Expr 4 :=
  coefficientExpr (.arith .div .position strideExpr)

def columnExpr : Expr 4 := .arith .mod .position strideExpr

def addressExpr : Expr 4 :=
  .arith .add headerLengthExpr (.arith .add (.arith .mul (.reg 3) rowExpr) columnExpr)

/-- The query's position packs the weighted count and bit index. The
returned register contains zero or one, without storing any wide row. -/
def wordBitQuery : Query :=
  .counter ⟨3, 3, .seq armHeader (.set 0 (.bit addressExpr))⟩

private theorem wordTape_read (q inv n : ℕ) (table : Fin q × Fin n → Bool)
    (tail : List Bool) (u : Fin q) (j : Fin n) :
    (wordTape q inv n table tail).read (q+inv+n+3+(n*u.val+j.val)) = table (u,j) := by
  let header := putNat q ++ putNat inv ++ putNat n
  let rows := List.ofFn (table ∘ (finProdFinEquiv : (Fin q × Fin n) ≃ Fin (q*n)).symm)
  let k := finProdFinEquiv (u,j)
  have headlen : header.length = q+inv+n+3 := by simp [header, putNat]; omega
  have hflat : k.val = n*u.val+j.val := by
    change j.val+n*u.val = _
    omega
  have hr : k.val < rows.length := by simp [rows]
  have hr' : k.val < (rows ++ tail).length := by simp only [List.length_append]; omega
  have h : header.length+k.val < (header ++ (rows ++ tail)).length := by
    simp only [List.length_append] at *
    omega
  rw [← headlen, ← hflat, show wordTape q inv n table tail =
      Input.ofList (header ++ (rows ++ tail)) from by
        simp [wordTape, armTape, header, rows, List.append_assoc]]
  have hb : header.length+k.val < (Input.ofList (header ++ (rows ++ tail))).length := h
  unfold Input.read
  rw [dite_eq_left hb]
  change (header ++ (rows ++ tail))[header.length+k.val]'h = _
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hr]
  simp only [rows, List.getElem_ofFn, Function.comp_apply]
  exact congrArg table (finProdFinEquiv.symm_apply_apply (u,j))

/-- The table index uses a bounded coefficient and an in-range bit
index. The program computes the address and reads its exact bit. -/
theorem wordBitQuery_eval (q inv n y : ℕ) (table : Fin q × Fin n → Bool)
    (tail : List Bool) (j : Fin n) (qpos : 0 < q)
    (inRange : y < ((wordTape q inv n table tail).length+2)^3) :
    let input := wordTape q inv n table tail
    (wordBitQuery.eval input (packedPosition input y j.val)).testBit 0 =
      table (⟨coefficient q inv y, Nat.mod_lt _ qpos⟩, j) := by
  dsimp only
  let rows := List.ofFn (table ∘ (finProdFinEquiv : (Fin q × Fin n) ≃ Fin (q*n)).symm)
  let input := wordTape q inv n table tail
  let L := input.length
  let cap := (L+2)^4
  let idx := packedPosition input y j.val
  let u : Fin q := ⟨coefficient q inv y, Nat.mod_lt _ qpos⟩
  let addr := q+inv+n+3+(n*u.val+j.val)
  have lenEq : L = q+inv+n+3+(q*n)+tail.length := by
    simp [L, input, wordTape, armTape, Input.ofList, putNat]
    omega
  have lenQ : q ≤ L := by omega
  have lenI : inv ≤ L := by omega
  have lenN : n ≤ L := by omega
  have offset : n*u.val+j.val < q*n := by
    have bound := Nat.mul_le_mul_left n (show u.val+1 ≤ q from Nat.succ_le_of_lt u.isLt)
    rw [Nat.mul_add, mul_one, Nat.mul_comm n q] at bound
    have := j.isLt
    omega
  have addrLt : addr < L := by
    dsimp [addr]
    omega
  have fit : (L+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have powFit : L+2 ≤ (L+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have large : 2 < cap := by
    have lo : 2^4 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 1 < cap := by omega
  have hbit : j.val < L+1 := j.isLt.trans_le (by omega)
  have idxLt : idx < cap := by
    have hy : y+1 ≤ (L+2)^3 := inRange
    calc
      idx < (L+1)*(y+1) := by
        rw [show idx = (L+1)*y+j.val from rfl, Nat.mul_add, mul_one]
        omega
      _ < (L+2)*(y+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ cap := by
        rw [show cap = (L+2)*(L+2)^3 from by dsimp [cap]; rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_le_mul_left _ hy
  have indexDiv : idx/(L+1) = y := by
    rw [show idx = j.val+(L+1)*y by simp [idx, packedPosition, stride, L, Nat.add_comm],
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hbit, zero_add]
  have indexMod : idx%(L+1) = j.val := by
    rw [show idx = j.val+(L+1)*y by simp [idx, packedPosition, stride, L, Nat.add_comm],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbit]
  let z : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  let h := armHeader.run (by omega : 0 < cap) input idx z
  obtain ⟨h1,h2,h3⟩ := armHeader_correct q inv n (rows ++ tail) idx hcap
    (show L < cap by omega) z rfl
  have r1 : (h 1).val = q := h1
  have r2 : (h 2).val = inv := h2
  have r3 : (h 3).val = n := h3
  have estride : (strideExpr.eval (by omega : 0 < cap) input idx h).val = L+1 := by
    simp only [strideExpr, Expr.eval, Arith.eval, show input.length = L from rfl,
      Nat.mod_eq_of_lt (show L < cap by omega), Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt (show L+1 < cap by omega)]
  have cy : ((.arith .div .position strideExpr : Expr 4).eval
      (by omega : 0 < cap) input idx h).val = y := by
    have byCap : y < cap := inRange.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
    change (idx % cap / (strideExpr.eval _ input idx h).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt idxLt, indexDiv, Nat.mod_eq_of_lt byCap]
  have cj : (columnExpr.eval (by omega : 0 < cap) input idx h).val = j.val := by
    change (idx % cap % (strideExpr.eval _ input idx h).val) % cap = _
    rw [estride, Nat.mod_eq_of_lt idxLt, indexMod, Nat.mod_eq_of_lt (show j.val < cap by omega)]
  have row : (rowExpr.eval (by omega : 0 < cap) input idx h).val = u.val := by
    have yq := Nat.mod_lt y qpos
    have prod : (y%q)*inv ≤ L*L := Nat.mul_le_mul (yq.le.trans lenQ) lenI
    have Lcap : L*L < cap := by rw [Nat.pow_two] at fit; nlinarith
    have prodCap : (y%q)*inv < cap := prod.trans_lt Lcap
    change ((((Expr.eval _ input idx h (.arith .div .position strideExpr)).val %
      (h 1).val) % cap * (h 2).val) % cap % (h 1).val) % cap = _
    rw [cy, r1, r2, Nat.mod_eq_of_lt (show y%q < cap by omega), Nat.mod_eq_of_lt prodCap]
    exact Nat.mod_eq_of_lt (show u.val < cap by have := u.isLt; omega)
  have head : (headerLengthExpr.eval (by omega : 0 < cap) input idx h).val = q+inv+n+3 := by
    have hb : q+inv+n+3 ≤ L := by omega
    simp only [headerLengthExpr, Expr.eval, Arith.eval, r1, r2, r3,
      Nat.mod_eq_of_lt (show 3 < cap by omega), Nat.mod_eq_of_lt (show inv+n < cap by omega),
      Nat.mod_eq_of_lt (show q+(inv+n) < cap by omega), Nat.mod_eq_of_lt (show 3+(q+(inv+n)) < cap by omega)]
    omega
  have addrEval : (addressExpr.eval (by omega : 0 < cap) input idx h).val = addr := by
    have flatLt : n*u.val+j.val < cap := by dsimp [addr] at addrLt; omega
    change ((headerLengthExpr.eval _ input idx h).val +
      (((h 3).val*(rowExpr.eval _ input idx h).val) % cap +
        (columnExpr.eval _ input idx h).val) % cap) % cap = _
    rw [head, r3, row, cj, Nat.mod_eq_of_lt (show n*u.val < cap by omega),
      Nat.mod_eq_of_lt flatLt]
    exact Nat.mod_eq_of_lt (addrLt.trans (by omega))
  change (((.set 0 (.bit addressExpr) : Code 4).run _ input idx h 0).val).testBit 0 = table (u,j)
  simp only [Code.run, Function.update_self]
  change ((input.read (addressExpr.eval _ input idx h).val).toNat % cap).testBit 0 = _
  rw [addrEval, show input.read addr = _ from wordTape_read q inv n table tail u j]
  cases table (u,j) <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]

theorem wordBitQuery_space (n : ℕ) :
    wordBitQuery.workspaceBits n ≤ (wordBitQuery.workWords * 8) * Nat.clog 2 (n+2) :=
  wordBitQuery.workspaceBits_le n

/-- Supply the existing large-modulus word bits as a read-only row
table. Every weighted count from the reconstruction layer fits the
query once its input width is included in the tape. -/
theorem reconstructionArm_word_count_bit {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (b h n D N : ℕ)
    (x : Fin s × Fin b → Bool) (i : Fin s) (j : Fin n) (qpos : 0 < q i) :
    let W := maskCRTWeight q i
    let inv := inverseResidue (q i) W (maskCRTWeight_coprime q pair i)
    let table (u : Fin (q i) × Fin n) := ((u.1.val*W) % N).testBit u.2.val
    let input := wordTape (q i) inv n table (putNat b)
    (wordBitQuery.eval input (packedPosition input (armCount q x i) j.val)).testBit 0 =
      reconstructionArmBits q pair b h n D N x (i, .inr j) := by
  dsimp only
  let W := maskCRTWeight q i
  let inv := inverseResidue (q i) W (maskCRTWeight_coprime q pair i)
  let table (u : Fin (q i) × Fin n) := ((u.1.val*W) % N).testBit u.2.val
  let T := wordTape (q i) inv n table (putNat b)
  have sizeQ : q i ≤ T.length := by simp [T, wordTape, armTape, Input.ofList, putNat]
  have sizeB : b ≤ T.length := by simp [T, wordTape, armTape, Input.ofList, putNat]; omega
  have bound := (armCount_bound q x i qpos).trans (Nat.mul_le_mul sizeB sizeQ)
  have cap : armCount q x i < (T.length+2)^3 := by
    have p : T.length^2 < (T.length+2)^2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    exact (by simpa only [Nat.pow_two] using bound :
      armCount q x i ≤ T.length^2).trans_lt
        (p.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
  rw [wordBitQuery_eval (q i) inv n (armCount q x i) table _ j qpos cap]
  change ((coefficient (q i) inv (armCount q x i)*W)%N).testBit j.val = _
  rw [coefficient_eq_maskCRTTable _ _ _ _ qpos, armCount_modEq q x i]
  rfl

/-- The unsigned arm lookup needs only the cofactor reduced modulo `N`.
The distinct inverse field still uses the cofactor modulo the small `q i`. -/
theorem reconstructionArm_word_count_bit_reduced {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (b h n D N : ℕ)
    (x : Fin s × Fin b → Bool) (i : Fin s) (j : Fin n) (qpos : 0 < q i) :
    let W := maskCRTWeight q i
    let inv := inverseResidue (q i) W (maskCRTWeight_coprime q pair i)
    let table (u : Fin (q i) × Fin n) := ((u.1.val*(W % N)) % N).testBit u.2.val
    let input := wordTape (q i) inv n table (putNat b)
    (wordBitQuery.eval input (packedPosition input (armCount q x i) j.val)).testBit 0 =
      reconstructionArmBits q pair b h n D N x (i, .inr j) := by
  dsimp only
  have row (u : Fin (q i) × Fin n) :
      (u.1.val*(maskCRTWeight q i % N)) % N = (u.1.val*maskCRTWeight q i) % N := by
    rw [Nat.mul_mod u.1.val (maskCRTWeight q i % N), Nat.mod_mod]
    exact (Nat.mul_mod u.1.val (maskCRTWeight q i) N).symm
  simpa only [row] using reconstructionArm_word_count_bit q pair b h n D N x i j qpos

end DepthReduction.Uniform.ShorTableOutput
