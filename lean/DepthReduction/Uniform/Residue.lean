module

public import DepthReduction.Uniform.Logspace

/-! # Streaming reduction modulo small integers

The tape starts with the most significant bit. The modulus is supplied
as the numerical query position. Its magnitude must allow a residue and
its one-bit update to fit in a bounded register.
-/

@[expose] public section

namespace DepthReduction.Uniform

/-- The natural number represented by the first `i` bits of a tape. -/
def Input.prefixValue (t : Input) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2 * t.prefixValue i + (t.read i).toNat

namespace Residue

def step : Code 2 :=
  .seq
    (.set 0 (.arith .mod
      (.arith .add (.arith .mul (.const 2) (.reg 0)) (.bit (.reg 1))) .position))
    (.set 1 (.arith .add (.reg 1) (.const 1)))

/-- The result is stored in register zero and the input index in register one. -/
def machine (e : ℕ) : CounterMachine :=
  ⟨1, e, .repeat .length step⟩

private theorem step_run {cap q i : ℕ} (pos : 0 < cap) (t : Input) (r : Fin 2 → Fin cap)
    (iq : (r 1).val = i) (rq : (r 0).val < q)
    (small : 2*q < cap) (qpos : 0 < q) (inRange : i+1 < cap) :
    ((step.run pos t q r 0).val = (2*(r 0).val + (t.read i).toNat) % q) ∧
      (step.run pos t q r 1).val = i+1 := by
  have bit : (t.read i).toNat ≤ 1 := by cases t.read i <;> decide
  have ltbit : (t.read i).toNat < cap := by omega
  have lt2 : 2 < cap := by omega
  have lt1 : 1 < cap := by omega
  have ltq : q < cap := by omega
  have dbl : 2*(r 0).val < cap := by omega
  have update : 2*(r 0).val + (t.read i).toNat < cap := by omega
  have rem : (2*(r 0).val + (t.read i).toNat) % q < cap :=
    (Nat.mod_lt _ qpos).trans ltq
  simp [step, Code.run, Expr.eval, Arith.eval, iq, Nat.mod_eq_of_lt, ltbit, lt2, lt1,
    ltq, dbl, update, rem, inRange]

/-- For `0 < q` with `2q < (N+2)^(e+1)`, this fixed machine computes the
exact residue. The invariant charges only an address and a residue. -/
theorem machine_eval (e : ℕ) (t : Input) (q : ℕ) (qpos : 0 < q)
    (small : 2*q < (machine e).capacity t.length) :
    (machine e).eval t q = t.prefixValue t.length % q := by
  let cap := (machine e).capacity t.length
  have pos : 0 < cap := (machine e).capacity_pos t.length
  have len : t.length < cap := by
    change t.length < (t.length+2)^(e+1)
    rw [Nat.pow_succ]
    have hp : 0 < (t.length+2)^e := Nat.pow_pos (by omega)
    exact (show t.length < t.length+2 by omega).trans_le (Nat.le_mul_of_pos_left _ hp)
  let z : Fin 2 → Fin cap := fun _ => ⟨0, pos⟩
  let f := step.run pos t q
  have inv : ∀ i ≤ t.length,
      ((f^[i] z 0).val = t.prefixValue i % q) ∧ (f^[i] z 1).val = i := by
    intro i
    induction i with
    | zero => intro _; simp [z, Input.prefixValue]
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have bound : (f^[i] z 0).val < q := h.1.trans_lt (Nat.mod_lt _ qpos)
      have sr := step_run pos t (f^[i] z) h.2 bound small qpos (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨sr.1.trans ?_, sr.2⟩
      rw [h.1, Input.prefixValue, Nat.add_mod, Nat.mul_mod]
      simp only [Nat.mod_mod]
      rw [← Nat.mul_mod]
      exact (Nat.add_mod (2*t.prefixValue i) (t.read i).toNat q).symm
  change ((f^[t.length % cap] z) 0).val = _
  rw [Nat.mod_eq_of_lt len]
  exact (inv _ le_rfl).1

/-- A logspace query for the whole residue, when it is a small word. -/
def query (e : ℕ) : Query := .counter (machine e)

theorem query_eval (e : ℕ) (t : Input) (q : ℕ) (qpos : 0 < q)
    (small : 2*q < (t.length + 2)^(e+1)) :
    (query e).eval t q = t.prefixValue t.length % q :=
  machine_eval e t q qpos small

theorem query_space (e n : ℕ) :
    (query e).workspaceBits n ≤ ((query e).workWords * (2*(e+1))) * Nat.clog 2 (n+2) :=
  (query e).workspaceBits_le n

/-- Fixed syntax for the query-index radix `(N+2)^e`. -/
def queryRadix {r : ℕ} : ℕ → Expr r
  | 0 => .const 1
  | e+1 => .arith .mul (queryRadix e) (.arith .add .length (.const 2))

private theorem queryRadix_eval {r cap : ℕ} (pos : 0 < cap) (t : Input) (i : ℕ)
    (regs : Fin r → Fin cap) (e : ℕ) (h : t.length+2 < cap)
    (hp : (t.length+2)^e < cap) :
    ((queryRadix e).eval pos t i regs).val = (t.length+2)^e := by
  have l : t.length < cap := by omega
  have c2 : 2 < cap := by omega
  induction e with
  | zero => simp [queryRadix, Expr.eval, Nat.mod_eq_of_lt (show 1 < cap by omega)]
  | succ e ih =>
    have sub : (t.length+2)^e < cap :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ e)).trans_lt hp
    simp only [queryRadix, Expr.eval, Arith.eval, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt c2,
      Nat.mod_eq_of_lt h, ih sub, ← Nat.pow_succ, Nat.mod_eq_of_lt hp]

def powerScanStep : Code 4 :=
  .seq
    (.set 0 (.arith .mod
      (.arith .add (.arith .mul (.const 2) (.reg 0)) (.bit (.reg 1))) (.reg 2)))
    (.set 1 (.arith .add (.reg 1) (.const 1)))

def squareStep : Code 4 :=
  .set 0 (.arith .mod (.arith .mul (.reg 0) (.reg 0)) (.reg 2))

/-- The query position packs `q + (N+2)^(e+1) * i`. The first loop reduces
the base, then the second performs `i` modular squarings. -/
def powerMachine (e : ℕ) : CounterMachine :=
  ⟨3, 2*(e+1)+1, .seq
    (.seq (.set 2 (.arith .mod .position (queryRadix (e+1))))
      (.set 3 (.arith .div .position (queryRadix (e+1)))))
    (.seq (.repeat .length powerScanStep) (.repeat (.reg 3) squareStep))⟩

private theorem powerScanStep_run {cap q i k : ℕ} (pos : 0 < cap) (t : Input) (j : ℕ)
    (r : Fin 4 → Fin cap) (iq : (r 1).val = i) (rq : (r 0).val < q)
    (modEq : (r 2).val = q) (itEq : (r 3).val = k)
    (small : 2*q < cap) (qpos : 0 < q) (inRange : i+1 < cap) :
    let s := powerScanStep.run pos t j r
    (s 0).val = (2*(r 0).val + (t.read i).toNat) % q ∧
    (s 1).val = i+1 ∧ (s 2).val = q ∧ (s 3).val = k := by
  have bit : (t.read i).toNat ≤ 1 := by cases t.read i <;> decide
  have ltbit : (t.read i).toNat < cap := by omega
  have lt2 : 2 < cap := by omega
  have lt1 : 1 < cap := by omega
  have ltq : q < cap := by omega
  have dbl : 2*(r 0).val < cap := by omega
  have update : 2*(r 0).val + (t.read i).toNat < cap := by omega
  have rem : (2*(r 0).val + (t.read i).toNat) % q < cap :=
    (Nat.mod_lt _ qpos).trans ltq
  simp [powerScanStep, Code.run, Expr.eval, Arith.eval, iq, modEq, itEq, Nat.mod_eq_of_lt,
    ltbit, lt2, lt1, dbl, update, rem, inRange]

/-- Powers modulo small moduli can be queried without storing the whole
input number or its exponential-size power. The bound on `q` is
polynomial in the input length, and `i` is at most the input length. -/
theorem powerMachine_eval (e : ℕ) (t : Input) (q i : ℕ) (qpos : 0 < q)
    (small : q < (t.length+2)^(e+1)) (hi : i ≤ t.length) :
    (powerMachine e).eval t (q+(t.length+2)^(e+1)*i) =
      (t.prefixValue t.length)^(2^i) % q := by
  let B := (t.length+2)^(e+1)
  let cap := (powerMachine e).capacity t.length
  have pos : 0 < cap := (powerMachine e).capacity_pos t.length
  have hB : t.length+2 ≤ B := Nat.le_self_pow (by omega : e+1 ≠ 0) (t.length+2)
  have capEq : cap = B*B*(t.length+2)^2 := by
    change (t.length+2)^(2*(e+1)+1+1) = _
    rw [show 2*(e+1)+1+1 = (e+1)+(e+1)+2 by omega]
    rw [Nat.pow_add, Nat.pow_add]
  have sqCap : B*B < cap := by
    have h : 1 < (t.length+2)^2 := by
      rw [Nat.pow_two]
      have hh : 2*(t.length+2) ≤ (t.length+2)*(t.length+2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [capEq]
    have m := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by omega : 0 < B) (by omega : 0 < B))
    simpa only [Nat.mul_one] using m
  have BB : 2*B ≤ B*B := Nat.mul_le_mul_right _ (by omega)
  have capLen : t.length+2 < cap := (hB.trans (by omega : B ≤ B*B)).trans_lt sqCap
  have capB : B < cap := (show B ≤ B*B by omega).trans_lt sqCap
  let j := q+B*i
  have hj : j < cap := by
    have h1 : B*(i+1) ≤ B*B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact (show j < B*B by dsimp [j]; omega).trans sqCap
  have jq : j % B = q := by
    exact (Nat.add_mul_mod_self_left q B i).trans (Nat.mod_eq_of_lt small)
  have ji : j / B = i := by
    rw [show j = q+B*i from rfl, Nat.add_mul_div_left _ _ (by omega : 0 < B),
      Nat.div_eq_of_lt small, Nat.zero_add]
  let z : Fin 4 → Fin cap := fun _ => ⟨0, pos⟩
  let r := ((.seq (.set 2 (.arith .mod .position (queryRadix (e+1))))
    (.set 3 (.arith .div .position (queryRadix (e+1))))) : Code 4).run pos t j z
  have out (k : Fin 4) :
      (r k).val = if k = 2 then q else if k = 3 then i else 0 := by
    have jmod : j % (t.length+2)^(e+1) = q := jq
    have jdiv : j / (t.length+2)^(e+1) = i := ji
    have ltq : q < cap := small.trans capB
    have lti : i < cap := by omega
    have ne32 : (3 : Fin 4) ≠ 2 := by decide
    rcases eq_or_ne k 3 with rfl | h3
    · simp [r, Code.run, Expr.eval, Arith.eval, queryRadix_eval pos t j _ (e+1) capLen capB,
        Nat.mod_eq_of_lt hj, jdiv, Nat.mod_eq_of_lt lti, ne32]
    rcases eq_or_ne k 2 with rfl | h2
    · simp [r, Code.run, Expr.eval, Arith.eval, queryRadix_eval pos t j _ (e+1) capLen capB,
        Nat.mod_eq_of_lt hj, jmod, Nat.mod_eq_of_lt ltq, h3]
    · simp [r, z, Code.run, Function.update_of_ne, h2, h3]
  let f := powerScanStep.run pos t j
  have inv : ∀ k ≤ t.length,
      (f^[k] r 0).val = t.prefixValue k % q ∧ (f^[k] r 1).val = k ∧
      (f^[k] r 2).val = q ∧ (f^[k] r 3).val = i := by
    intro k
    induction k with
    | zero => intro _; simp [out, Input.prefixValue]
    | succ k ih =>
      intro hk
      obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨v0, v1, v2, v3⟩ := powerScanStep_run pos t j (f^[k] r) h1
        (h0.trans_lt (Nat.mod_lt _ qpos)) h2 h3 (by omega) qpos (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨v0.trans ?_, v1, v2, v3⟩
      rw [h0, Input.prefixValue, Nat.add_mod, Nat.mul_mod]
      simp only [Nat.mod_mod]
      rw [← Nat.mul_mod]
      exact (Nat.add_mod (2*t.prefixValue k) (t.read k).toNat q).symm
  let s := f^[t.length] r
  let g := squareStep.run pos t j
  have sqInv : ∀ k,
      (g^[k] s 0).val = (t.prefixValue t.length)^(2^k) % q ∧
      (g^[k] s 2).val = q := by
    intro k
    induction k with
    | zero => simpa using And.intro (inv _ le_rfl).1 (inv _ le_rfl).2.2.1
    | succ k ih =>
      let v := g^[k] s
      have vlt : (v 0).val < q := ih.1.trans_lt (Nat.mod_lt _ qpos)
      have prod : (v 0).val*(v 0).val < cap :=
        ((Nat.mul_lt_mul_of_lt_of_le (vlt.trans small) (vlt.trans small).le
          (by omega : 0 < B))).trans sqCap
      have rem : ((v 0).val * (v 0).val) % q < cap := (Nat.mod_lt _ qpos).trans (small.trans capB)
      have vq : (v 2).val = q := ih.2
      have v0 : (v 0).val = _ := ih.1
      rw [Function.iterate_succ_apply']
      change (g v 0).val = _ ∧ (g v 2).val = _
      simp only [g, squareStep, Code.run, Function.update_self, Expr.eval, Arith.eval,
        Nat.mod_eq_of_lt prod, vq, Nat.mod_eq_of_lt rem, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
      rw [v0, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two, ← Nat.mul_mod]
      exact ⟨rfl, trivial⟩
  change ((g^[((f^[t.length % cap] r) 3).val] (f^[t.length % cap] r)) 0).val = _
  rw [Nat.mod_eq_of_lt (show t.length < cap by omega), (inv _ le_rfl).2.2.2]
  exact (sqInv i).1

def powerQuery (e : ℕ) : Query := .counter (powerMachine e)

theorem powerQuery_eval (e : ℕ) (t : Input) (q i : ℕ) (qpos : 0 < q)
    (small : q < (t.length+2)^(e+1)) (hi : i ≤ t.length) :
    (powerQuery e).eval t (q+(t.length+2)^(e+1)*i) =
      (t.prefixValue t.length)^(2^i) % q :=
  powerMachine_eval e t q i qpos small hi

end Residue
end DepthReduction.Uniform
