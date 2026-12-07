module

public import DepthReduction.Uniform.ShorTables

/-! # CRT parameter queries on supplied small moduli

The product query scans a list of unary factors. Its accumulator is
always reduced modulo the supplied modulus. In the CRT bank, omitting
one factor from the supplied list makes this query compute the
corresponding CRT weight residue.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTParameters

open CircuitCode SerializedScan
open DepthReduction.Exact.CatalyticQFT

/-- One unary modulus followed by a counted list of unary factors. -/
def productTape (q : ℕ) (factors : List ℕ) : Input :=
  Input.ofList (putNat q ++ putList putNat factors)

/-- Registers 0, 1, 2, 3, 4 hold the cursor, modulus, factor count,
accumulator and current factor respectively. -/
def productStep : Code 5 :=
  .seq (unary 0 4)
    (.set 3 (.arith .mod (.arith .mul (.reg 3) (.arith .mod (.reg 4) (.reg 1))) (.reg 1)))

def productScan : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.set 3 (.arith .mod (.const 1) (.reg 1))) (.repeat (.reg 2) productStep)))

/-- Fixed bounded-counter machine computing a product residue. -/
def productQuery : Query :=
  .counter ⟨4, 2, .seq productScan (.set 0 (.reg 3))⟩

private theorem productStep_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (fit : input.length < cap) (q : ℕ)
    (qpos : 0 < q) (qcap : q < cap) (square : q*q ≤ cap)
    (a : ℕ) (front tail : List Bool) (s : Fin 5 → Fin cap)
    (tape : input = Input.ofList (front ++ putNat a ++ tail))
    (start : (s 0).val = front.length) (modulus : (s 1).val = q) (acc : (s 3).val < q) :
    let out := productStep.run (by omega : 0 < cap) input pos s
    (out 0).val = front.length + (putNat a).length ∧
      (out 1).val = q ∧ (out 3).val = (s 3).val * a % q := by
  let t := (unary 0 4).run (by omega : 0 < cap) input pos s
  obtain ⟨tc, tv, rest⟩ := unary_correct input pos hcap s 0 4 (by decide) front tail
    a tape fit start
  have tq : (t 1).val = q := (congrArg Fin.val (rest 1 (by decide) (by decide))).trans modulus
  have t0 : (t 0).val = front.length + (putNat a).length := tc
  have t3 : (t 3).val = (s 3).val := congrArg Fin.val (rest 3 (by decide) (by decide))
  have t4 : (t 4).val = a := tv
  have afit : a%q < q := Nat.mod_lt _ qpos
  have abCap : (s 3).val * (a%q) < cap :=
    (Nat.mul_lt_mul_of_lt_of_le (a := (s 3).val) (b := a%q) acc afit.le qpos).trans_le square
  change ((.set 3 _ : Code 5).run _ input pos t 0).val = _ ∧
    ((.set 3 _ : Code 5).run _ input pos t 1).val = _ ∧
    ((.set 3 _ : Code 5).run _ input pos t 3).val = _
  simp only [Code.run, Expr.eval, Arith.eval, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3), t0, tq, t4, t3,
    Nat.mod_eq_of_lt (afit.trans qcap), Nat.mod_eq_of_lt abCap,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ qpos).trans qcap), true_and]
  conv_rhs => rw [Nat.mul_mod]
  rw [Nat.mod_eq_of_lt acc]

private theorem productFold_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (fit : input.length < cap) (q : ℕ)
    (qpos : 0 < q) (qcap : q < cap) (square : q*q ≤ cap)
    (factors : List ℕ) (front tail : List Bool) (s : Fin 5 → Fin cap)
    (tape : input = Input.ofList (front ++ factors.flatMap putNat ++ tail))
    (start : (s 0).val = front.length) (modulus : (s 1).val = q) (acc : (s 3).val < q) :
    (((productStep.run (by omega : 0 < cap) input pos)^[factors.length] s) 3).val =
      (s 3).val * factors.prod % q := by
  induction factors generalizing front s with
  | nil => simp [Nat.mod_eq_of_lt acc]
  | cons a as ih =>
    let u := productStep.run (by omega : 0 < cap) input pos s
    have head : input = Input.ofList (front ++ putNat a ++ (as.flatMap putNat ++ tail)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have remaining : input = Input.ofList ((front ++ putNat a) ++ as.flatMap putNat ++ tail) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨u0, u1, u3⟩ := productStep_correct input pos hcap fit q qpos qcap square
      a front (as.flatMap putNat ++ tail) s head start modulus acc
    have uacc : (u 3).val < q := u3.trans_lt (Nat.mod_lt _ qpos)
    simp only [List.length_cons, Function.iterate_succ_apply, List.prod_cons]
    rw [ih _ u remaining (by simpa only [List.length_append] using u0) u1 uacc]
    have hu : (u 3).val = (s 3).val*a%q := u3
    rw [hu]
    conv_rhs => rw [← mul_assoc, Nat.mul_mod]
    conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]

/-- The work is logarithmic in the explicit tape length and independent
of the magnitude of the full product. -/
theorem productQuery_eval (q : ℕ) (factors : List ℕ) (qpos : 0 < q) :
    productQuery.eval (productTape q factors) 0 = factors.prod % q := by
  let input := productTape q factors
  let L := input.length
  let cap := (L+2)^3
  have base : L+2 ≤ cap := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _
  have fits : L < cap := by omega
  have hcap : 1 < cap := by omega
  have qsmall : q ≤ L := by simp [L, input, productTape, Input.ofList, putNat]
  have qcap : q < cap := qsmall.trans_lt fits
  have square : q*q ≤ cap := by
    calc
      q*q ≤ (L+2)*(L+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L+2)^2 := (Nat.pow_two _).symm
      _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  let s : Fin 5 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (unary 0 1).run (by omega : 0 < cap) input 0 s
  let t := (unary 0 2).run (by omega : 0 < cap) input 0 a
  obtain ⟨a0, a1, _⟩ := unary_correct input 0 hcap s 0 1 (by decide) []
    (putList putNat factors) q (by simp [input, productTape]) fits rfl
  obtain ⟨t0, t2, tr⟩ := unary_correct input 0 hcap a 0 2 (by decide) (putNat q)
    (factors.flatMap putNat) factors.length (by simp [input, productTape, putList])
    fits (by simpa only [List.length_nil, Nat.zero_add] using a0)
  let u := (.set 3 (.arith .mod (.const 1) (.reg 1)) : Code 5).run
    (by omega : 0 < cap) input 0 t
  have t1 : (t 1).val = q := (congrArg Fin.val (tr 1 (by decide) (by decide))).trans a1
  have u0 : (u 0).val = (putNat q ++ putNat factors.length).length := by
    simpa only [u, Code.run, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
      List.length_append] using t0
  have u1 : (u 1).val = q := by
    simpa only [u, Code.run, Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3)] using t1
  have u2 : (u 2).val = factors.length := by
    simpa only [u, Code.run, Function.update_of_ne (by decide : (2 : Fin 5) ≠ 3)] using t2
  have u3 : (u 3).val = 1%q := by
    simp only [u, Code.run, Function.update_self, Expr.eval, Arith.eval, t1,
      Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt ((Nat.mod_lt 1 qpos).trans qcap)]
  have tape : input = Input.ofList ((putNat q ++ putNat factors.length) ++ factors.flatMap putNat ++ []) := by
    simp [input, productTape, putList, List.append_assoc]
  have result := productFold_correct input 0 hcap fits q qpos qcap square factors
    (putNat q ++ putNat factors.length) [] u tape u0 u1
    (u3.trans_lt (Nat.mod_lt _ qpos))
  change (((productStep.run _ input 0)^[((u 2).val)] u) 3).val = _
  rw [u2, result, u3]
  calc
    _ = (1 * factors.prod) % q := by
      conv_rhs => rw [Nat.mul_mod]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
    _ = _ := by simp

theorem productQuery_space (n : ℕ) :
    productQuery.workspaceBits n ≤ (productQuery.workWords * 6) * Nat.clog 2 (n+2) :=
  productQuery.workspaceBits_le n

/-- Use an explicit list of all bank factors except the selected one.
Only the residue of the CRT weight is materialized. -/
def otherModuli {s : ℕ} (q : Fin s → ℕ) (i : Fin s) : List ℕ :=
  ((List.finRange s).filter fun j => decide (j ≠ i)).map q

theorem productQuery_maskCRTWeight {s : ℕ} (q : Fin s → ℕ) (i : Fin s) (qpos : 0 < q i) :
    productQuery.eval (productTape (q i) (otherModuli q i)) 0 =
      maskCRTWeight q i % q i := by
  rw [productQuery_eval _ _ qpos, otherModuli, ← List.prod_toFinset _
    ((List.nodup_finRange s).filter _), maskCRTWeight]
  congr 2
  ext j
  simp

end DepthReduction.Uniform.ShorCRTParameters
