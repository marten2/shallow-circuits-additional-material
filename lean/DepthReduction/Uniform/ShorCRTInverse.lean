module

public import DepthReduction.Uniform.ShorCRTParameters

/-! # Exact small CRT inverse query

After the checked modular product scan, a bounded loop tests every
possible inverse modulo the supplied small modulus. The same register
file serves both scans. The large CRT weight is never materialized.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTInverse

open CircuitCode SerializedScan ShorTables ShorCRTParameters
open DepthReduction.Exact.CatalyticQFT

private theorem iterate_keep {S A : Type} (f : S → S) (read : S → A)
    (keep : ∀ s, read (f s) = read s) (n : ℕ) (s : S) :
    read (f^[n] s) = read s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', keep, ih]

private theorem unary_keep {r cap : ℕ} (pos : 0 < cap) (input : Input) (idx : ℕ)
    (cursor value k : Fin r) (hc : k ≠ cursor) (hv : k ≠ value)
    (s : Fin r → Fin cap) :
    ((unary cursor value).run pos input idx s) k = s k := by
  let f := (unaryTick cursor value).run pos input idx
  let a := (.set value (.const 0) : Code r).run pos input idx s
  have frame (v : Fin r → Fin cap) : f v k = v k := by
    simp only [f, unaryTick, Code.run]
    split
    · rfl
    · simp only [bump, Code.run, Function.update_of_ne hv, Function.update_of_ne hc]
  change ((bump cursor).run pos input idx (f^[((.length : Expr r).eval pos input idx a).val] a)) k = _
  simp only [bump, Code.run, Function.update_of_ne hc]
  rw [iterate_keep f (fun v => v k) frame]
  exact Function.update_of_ne hv _ _

private theorem productScan_modulus (q : ℕ) (factors : List ℕ) {cap : ℕ}
    (hcap : 1 < cap) (fits : (productTape q factors).length < cap)
    (s : Fin 5 → Fin cap) (start : (s 0).val = 0) :
    ((productScan.run (by omega : 0 < cap) (productTape q factors) 0 s) 1).val = q := by
  let input := productTape q factors
  let posCap : 0 < cap := by omega
  let a := (unary 0 1).run posCap input 0 s
  obtain ⟨_, a1, _⟩ := unary_correct input 0 hcap s 0 1 (by decide) []
    (putList putNat factors) q (by simp [input, productTape]) fits start
  let t := (unary 0 2).run posCap input 0 a
  let u := (.set 3 (.arith .mod (.const 1) (.reg 1)) : Code 5).run posCap input 0 t
  have t1 : t 1 = a 1 := unary_keep posCap input 0 0 2 1 (by decide) (by decide) a
  have u1 : u 1 = t 1 := Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3) _ _
  let step := productStep.run posCap input 0
  have keep (v : Fin 5 → Fin cap) : step v 1 = v 1 := by
    change ((.set 3 _ : Code 5).run posCap input 0 ((unary 0 4).run posCap input 0 v)) 1 = _
    simp only [Code.run, Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3)]
    exact unary_keep posCap input 0 0 4 1 (by decide) (by decide) v
  change ((step^[(u 2).val] u) 1).val = q
  rw [iterate_keep step (fun v => v 1) keep, show u 1 = t 1 from u1, t1]
  exact a1

/-- The residue-product test and its target value. -/
def candidateExpr : Expr 5 := .arith .mod (.arith .mul (.reg 3) (.reg 2)) (.reg 1)

def targetExpr : Expr 5 := .arith .mod (.const 1) (.reg 1)

def testExpr : Expr 5 :=
  .arith .add (.arith .less candidateExpr targetExpr) (.arith .less targetExpr candidateExpr)

/-- Register 2 enumerates candidates, and register 4 retains the match. -/
def inverseStep : Code 5 :=
  .seq (.branch testExpr .skip (.set 4 (.reg 2))) (bump 2)

def inverseCore : Code 5 :=
  .seq (.set 2 (.const 0)) (.seq (.set 4 (.reg 1)) (.repeat (.reg 1) inverseStep))

private theorem inverseStep_run {cap : ℕ} (input : Input) (idx : ℕ) (positive : 0 < cap)
    (capTwo : 2 < cap) (s : Fin 5 → Fin cap) (q a k : ℕ) (qpos : 0 < q)
    (hq : (s 1).val = q) (ha : (s 3).val = a) (hk : (s 2).val = k)
    (ltA : a < q) (ltK : k < q) (qcap : q < cap) (sq : q*q ≤ cap) :
    let t := inverseStep.run positive input idx s
    (t 1).val = q ∧ (t 3).val = a ∧ (t 2).val = k+1 ∧
      (t 4).val = if (a*k)%q = 1%q then k else (s 4).val := by
  let m := (a*k)%q
  let goal := 1%q
  have prod : a*k < cap := (Nat.mul_lt_mul_of_lt_of_le ltA ltK.le qpos).trans_le sq
  have mcap : m < cap := (Nat.mod_lt _ qpos).trans qcap
  have gcap : goal < cap := (Nat.mod_lt _ qpos).trans qcap
  have capOne : 1 < cap := by omega
  have capInc : k+1 < cap := by omega
  have ce : (candidateExpr.eval positive input idx s).val = m := by
    simp only [candidateExpr, Expr.eval, Arith.eval, hq, ha, hk, Nat.mod_eq_of_lt prod]
    exact Nat.mod_eq_of_lt mcap
  have ge : (targetExpr.eval positive input idx s).val = goal := by
    simp only [targetExpr, Expr.eval, Arith.eval, hq, Nat.mod_eq_of_lt capOne]
    exact Nat.mod_eq_of_lt gcap
  have te : (testExpr.eval positive input idx s).val = 0 ↔ m = goal := by
    change ((Arith.less.eval (candidateExpr.eval _ input idx s).val (targetExpr.eval _ input idx s).val) % cap +
      (Arith.less.eval (targetExpr.eval _ input idx s).val (candidateExpr.eval _ input idx s).val) % cap) % cap = 0 ↔ _
    rw [ce, ge]
    rcases lt_trichotomy m goal with h | h | h
    · simp [Arith.eval, h, Nat.not_lt_of_ge h.le, Nat.mod_eq_of_lt capOne, h.ne]
    · simp [Arith.eval, h]
    · simp [Arith.eval, h, Nat.not_lt_of_ge h.le, Nat.mod_eq_of_lt capOne, h.ne.symm]
  simp only [inverseStep, Code.run, te]
  by_cases same : m = goal
  · have h' : a*k%q = 1%q := same
    simp [same, h', Code.run, bump, Expr.eval, Arith.eval, Function.update_of_ne,
      hq, ha, hk, Nat.mod_eq_of_lt capOne, Nat.mod_eq_of_lt capInc]
  · have h' : ¬ a*k%q = 1%q := same
    simp [same, h', Code.run, bump, Expr.eval, Arith.eval, Function.update_of_ne,
      hq, ha, hk, Nat.mod_eq_of_lt capOne, Nat.mod_eq_of_lt capInc]

theorem inverseCore_run {cap : ℕ} (input : Input) (idx : ℕ) (positive : 0 < cap)
    (capTwo : 2 < cap) (s : Fin 5 → Fin cap) (q a u : ℕ) (qpos : 0 < q)
    (hq : (s 1).val = q) (ha : (s 3).val = a) (ltA : a < q) (ltU : u < q)
    (qcap : q < cap) (sq : q*q ≤ cap)
    (unique : ∀ k < q, (a*k)%q = 1%q ↔ k = u) :
    ((inverseCore.run positive input idx s) 4).val = u := by
  let z := ((.set 2 (.const 0) : Code 5).seq (.set 4 (.reg 1))).run positive input idx s
  have z1 : (z 1).val = q := hq
  have z3 : (z 3).val = a := ha
  have z2 : (z 2).val = 0 := by simp [z, Code.run, Expr.eval]
  have z4 : (z 4).val = q := hq
  let f := inverseStep.run positive input idx
  have inv : ∀ k ≤ q,
      ((f^[k] z) 1).val = q ∧ ((f^[k] z) 3).val = a ∧ ((f^[k] z) 2).val = k ∧
      ((f^[k] z) 4).val = if u < k then u else q := by
    intro k
    induction k with
    | zero => intro _; simp [z1,z3,z2,z4]
    | succ k ih =>
      intro hk
      obtain ⟨r1,r3,r2,r4⟩ := ih (by omega)
      obtain ⟨t1,t3,t2,t4⟩ := inverseStep_run input idx positive capTwo (f^[k] z)
        q a k qpos r1 r3 r2 ltA (by omega) qcap sq
      rw [Function.iterate_succ_apply']
      refine ⟨t1,t3,t2,?_⟩
      have eq : (f (f^[k] z) 4).val = _ := t4
      rw [eq]
      simp only [unique k (by omega), r4]
      by_cases h : k = u
      · simp [h]
      · have hu : u < k+1 ↔ u < k := by omega
        simp [h, hu]
  change ((f^[(z 1).val] z) 4).val = _
  rw [z1, (inv _ le_rfl).2.2.2, ite_eq_left ltU]

/-- The canonical inverse representative is the unique match in one
complete residue system, including the modulus-one case. -/
theorem inverseResidue_match (q W : ℕ) (cop : W.Coprime q) (qpos : 0 < q) :
    let u := inverseResidue q W cop
    u < q ∧ ∀ k < q, ((W%q)*k)%q = 1%q ↔ k = u := by
  let u := inverseResidue q W cop
  have eq : u = maskCRTTable q W 1 cop := by simp [u, inverseResidue, maskCRTTable]
  obtain ⟨ltU, prod⟩ := maskCRTTable_modEq q W 1 cop qpos
  rw [← eq] at ltU prod
  refine ⟨ltU, fun k ltK => ?_⟩
  have eqprod : ((W%q)*k)%q = (W*k)%q := (Nat.mod_modEq W q).mul Nat.ModEq.rfl
  rw [eqprod, mul_comm W k]
  constructor
  · intro h
    have h' : k*W ≡ 1 [MOD q] := h
    have cop' : Nat.gcd q W = 1 := cop.symm
    have result := Nat.ModEq.cancel_right_of_coprime cop' (h'.trans prod.symm)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ltK, Nat.mod_eq_of_lt ltU] using result
  · rintro rfl
    exact prod

/-- The inverse generator performs the checked product scan followed by
bounded search. Its tape contains the modulus and other moduli only. -/
def productInverseQuery : Query :=
  .counter ⟨4, 2, .seq productScan (.seq inverseCore (.set 0 (.reg 4)))⟩

theorem productInverseQuery_eval (q W : ℕ) (factors : List ℕ) (qpos : 0 < q)
    (cop : W.Coprime q) (residue : factors.prod ≡ W [MOD q]) :
    productInverseQuery.eval (productTape q factors) 0 = inverseResidue q W cop := by
  let input := productTape q factors
  let L := input.length
  let cap := (L+2)^3
  have size : L+2 ≤ cap := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _
  have fits : L < cap := by omega
  have capTwo : 2 < cap := by
    have lo : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 1 < cap := by omega
  have qsmall : q ≤ L := by simp [L, input, productTape, Input.ofList, putNat]
  have qcap : q < cap := qsmall.trans_lt fits
  have square : q*q ≤ cap := by
    calc
      _ ≤ (L+2)*(L+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L+2)^2 := (Nat.pow_two _).symm
      _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  let s : Fin 5 → Fin cap := fun _ => ⟨0, by omega⟩
  let t := productScan.run (by omega : 0 < cap) input 0 s
  have hq : (t 1).val = q := productScan_modulus q factors hcap fits s rfl
  have a : (t 3).val = factors.prod % q := productQuery_eval q factors qpos
  have ha : (t 3).val = W%q := a.trans residue
  obtain ⟨ltU, unique⟩ := inverseResidue_match q W cop qpos
  change ((inverseCore.run _ input 0 t) 4).val = _
  exact inverseCore_run _ _ _ capTwo t q (W%q) _ qpos hq ha (Nat.mod_lt _ qpos)
    ltU qcap square unique

theorem productInverseQuery_space (n : ℕ) :
    productInverseQuery.workspaceBits n ≤ (productInverseQuery.workWords*6) * Nat.clog 2 (n+2) :=
  productInverseQuery.workspaceBits_le n

/-- Produce the exact inverse field used in the existing CRT arm
record without supplying an inverse table. -/
theorem productInverseQuery_maskCRTWeight {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (i : Fin s) (qpos : 0 < q i) :
    productInverseQuery.eval (productTape (q i) (otherModuli q i)) 0 =
      inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i) := by
  apply productInverseQuery_eval _ _ _ qpos
  change (otherModuli q i).prod % q i = _
  rw [← productQuery_eval _ _ qpos]
  exact productQuery_maskCRTWeight q i qpos

end DepthReduction.Uniform.ShorCRTInverse
