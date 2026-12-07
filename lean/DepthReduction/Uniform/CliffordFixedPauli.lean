module

public import DepthReduction.PassComposition

/-! # Exact symplectic and phase propagation for fixed-depth Clifford circuits

Pushing an arbitrary Pauli operator `Z^u X^v` forward through one native
Clifford clock layer (including unbounded fanout) produces an exact phase
`i^φ` times `Z^{u'} X^{v'}`, where `(u', v')` is a `GF(2)`-linear function of
`(u, v)` determined by three local predicates on the layer (`H`, `S`, and
CNOT/fanout edges). Composing this across `D` padded layers decomposes the
interleaved Bell-teleportation branch into an explicit global phase and
canonical Pauli frame `(U b, V b)` acting on `run p ψ`.
-/

@[expose] public section

namespace DepthReduction.Uniform.CliffordFixedPauli

open Circuit Paper.Composition

noncomputable section

/-! ## Canonical Pauli operators `Z^u X^v` -/

/-- `Z^u` on `Fin n`. -/
def pauliZ {n : ℕ} (u : Fin n → Bool) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  fun x => (∏ i : Fin n, Slots.phase (u i && x i)) * ψ x

/-- `X^v` on `Fin n`. -/
def pauliX {n : ℕ} (v : Fin n → Bool) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  fun x => ψ (fun i => xor (x i) (v i))

/-- Canonical Pauli `Z^u X^v`: applies `X^v`, then `Z^u`. -/
def pauli {n : ℕ} (u v : Fin n → Bool) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  pauliZ u (pauliX v ψ)

/-- Indicator vector with a single `true` at `q`. -/
def singleBool {m : ℕ} (q : Fin m) : Fin m → Bool :=
  fun i => decide (i = q)

/-- Parity inner product of two Boolean vectors. -/
def boolDot {m : ℕ} (a b : Fin m → Bool) : Bool :=
  Nat.bodd (∑ i : Fin m, (a i && b i).toNat)

/-- `GF(2)` matrix-vector product. -/
def matVec {m : ℕ} (A : Fin m → Fin m → Bool) (x : Fin m → Bool) : Fin m → Bool :=
  fun out => boolDot (A out) x

/-- `GF(2)` matrix-matrix product. -/
def matMul {m : ℕ} (A B : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  fun out inp => boolDot (A out) (fun k => B k inp)

/-- `m × m` Boolean identity matrix. -/
def idMat {m : ℕ} : Fin m → Fin m → Bool :=
  fun out inp => decide (out = inp)

/-! ### Phase and parity algebra -/

theorem phase_and_xor (a b c : Bool) :
    Slots.phase (a && xor b c) = Slots.phase (a && b) * Slots.phase (a && c) := by
  cases a <;> cases b <;> cases c <;> simp [Slots.phase]

theorem phase_xor_and (a b c : Bool) :
    Slots.phase (xor a b && c) = Slots.phase (a && c) * Slots.phase (b && c) := by
  cases a <;> cases b <;> cases c <;> simp [Slots.phase]

theorem phase_sq (b : Bool) : Slots.phase b * Slots.phase b = 1 := by
  cases b <;> simp [Slots.phase]

theorem phase_bodd (k : ℕ) : Slots.phase (Nat.bodd k) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp [Slots.phase]
  | succ k ih =>
    rw [Nat.bodd_succ, pow_succ]
    cases h : Nat.bodd k
    · rw [h] at ih; simp [Slots.phase] at ih ⊢; rw [← ih]
    · rw [h] at ih; simp [Slots.phase] at ih ⊢; rw [← ih]; ring

theorem phase_bodd_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    Slots.phase (Nat.bodd (∑ i ∈ s, (f i).toNat)) = ∏ i ∈ s, Slots.phase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Slots.phase]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_bodd, pow_add, ← phase_bodd, ← phase_bodd, ih]
    cases f a <;> simp [Slots.phase]

theorem phase_boolDot {m : ℕ} (a b : Fin m → Bool) :
    Slots.phase (boolDot a b) = ∏ i : Fin m, Slots.phase (a i && b i) :=
  phase_bodd_sum Finset.univ (fun i => a i && b i)

theorem bodd_toNat (b : Bool) : Nat.bodd b.toNat = b := by
  cases b <;> rfl

theorem bodd_mod_two (k : ℕ) : Nat.bodd (k % 2) = Nat.bodd k := by
  rw [Nat.mod_two_of_bodd]
  cases Nat.bodd k <;> rfl

theorem boolDot_comm {m : ℕ} (a b : Fin m → Bool) : boolDot a b = boolDot b a := by
  unfold boolDot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Bool.and_comm]

theorem boolDot_single_right {m : ℕ} (a : Fin m → Bool) (q : Fin m) :
    boolDot a (singleBool q) = a q := by
  unfold boolDot singleBool
  have h : (∑ i : Fin m, (a i && decide (i = q)).toNat) = (a q).toNat := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ q)).elim
  rw [h, bodd_toNat]

theorem boolDot_single_left {m : ℕ} (q : Fin m) (b : Fin m → Bool) :
    boolDot (singleBool q) b = b q := by
  rw [boolDot_comm, boolDot_single_right]

theorem matVec_id {m : ℕ} (x : Fin m → Bool) : matVec idMat x = x := by
  funext out
  unfold matVec idMat
  have h : (fun inp => decide (out = inp)) = singleBool out := by
    funext inp; simp [singleBool, eq_comm]
  rw [h, boolDot_single_left]

theorem matVec_single {m : ℕ} (A : Fin m → Fin m → Bool) (q : Fin m) :
    matVec A (singleBool q) = fun out => A out q := by
  funext out
  exact boolDot_single_right (A out) q

theorem matMul_vec {m : ℕ} (A B : Fin m → Fin m → Bool) (x : Fin m → Bool) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext out
  have aux : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ),
      Nat.bodd (∑ i ∈ s, (Nat.bodd (f i)).toNat) = Nat.bodd (∑ i ∈ s, f i) := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.bodd_add, Nat.bodd_add, bodd_toNat, ih]
  unfold matVec matMul boolDot
  have lhs_eq :
      Nat.bodd (∑ j : Fin m, (Nat.bodd (∑ k : Fin m, (A out k && B k j).toNat) && x j).toNat) =
      Nat.bodd (∑ j : Fin m, ∑ k : Fin m, (A out k && B k j && x j).toNat) := by
    have step1 : ∀ j : Fin m,
        Nat.bodd ((Nat.bodd (∑ k : Fin m, (A out k && B k j).toNat) && x j).toNat) =
        Nat.bodd (∑ k : Fin m, (A out k && B k j && x j).toNat) := by
      intro j
      cases hj : x j
      · simp
      · simp [bodd_toNat]
    calc
      _ = Nat.bodd (∑ j : Fin m,
            (Nat.bodd ((Nat.bodd (∑ k : Fin m, (A out k && B k j).toNat) && x j).toNat)).toNat) := by
        rw [aux]
      _ = Nat.bodd (∑ j : Fin m,
            (Nat.bodd (∑ k : Fin m, (A out k && B k j && x j).toNat)).toNat) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [step1 j]
      _ = _ := aux Finset.univ _
  have rhs_eq :
      Nat.bodd (∑ k : Fin m, (A out k && Nat.bodd (∑ j : Fin m, (B k j && x j).toNat)).toNat) =
      Nat.bodd (∑ k : Fin m, ∑ j : Fin m, (A out k && B k j && x j).toNat) := by
    have step1 : ∀ k : Fin m,
        Nat.bodd ((A out k && Nat.bodd (∑ j : Fin m, (B k j && x j).toNat)).toNat) =
        Nat.bodd (∑ j : Fin m, (A out k && B k j && x j).toNat) := by
      intro k
      cases hk : A out k
      · simp
      · simp [bodd_toNat]
    calc
      _ = Nat.bodd (∑ k : Fin m,
            (Nat.bodd ((A out k && Nat.bodd (∑ j : Fin m, (B k j && x j).toNat)).toNat)).toNat) := by
        rw [aux]
      _ = Nat.bodd (∑ k : Fin m,
            (Nat.bodd (∑ j : Fin m, (A out k && B k j && x j).toNat)).toNat) := by
        congr 1; exact Finset.sum_congr rfl fun k _ => by rw [step1 k]
      _ = _ := aux Finset.univ _
  rw [lhs_eq, rhs_eq, Finset.sum_comm]

/-! ### Pauli operator identities -/

theorem pauliZ_zero {n : ℕ} (ψ : Ket (Fin n)) : pauliZ (fun _ => false) ψ = ψ := by
  funext x; simp [pauliZ, Slots.phase]

theorem pauliX_zero {n : ℕ} (ψ : Ket (Fin n)) : pauliX (fun _ => false) ψ = ψ := by
  funext x; simp [pauliX]

theorem pauli_zero {n : ℕ} (ψ : Ket (Fin n)) :
    pauli (fun _ => false) (fun _ => false) ψ = ψ := by
  simp [pauli, pauliZ_zero, pauliX_zero]

theorem pauliZ_smul {n : ℕ} (u : Fin n → Bool) (c : ℂ) (ψ : Ket (Fin n)) :
    pauliZ u (c • ψ) = c • pauliZ u ψ := by
  funext x; simp [pauliZ]; ring

theorem pauliX_smul {n : ℕ} (v : Fin n → Bool) (c : ℂ) (ψ : Ket (Fin n)) :
    pauliX v (c • ψ) = c • pauliX v ψ := by
  funext x; simp [pauliX]

theorem pauli_smul {n : ℕ} (u v : Fin n → Bool) (c : ℂ) (ψ : Ket (Fin n)) :
    pauli u v (c • ψ) = c • pauli u v ψ := by
  simp [pauli, pauliZ_smul, pauliX_smul]

theorem pauliZ_comp {n : ℕ} (u₁ u₂ : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauliZ u₁ (pauliZ u₂ ψ) = pauliZ (fun i => xor (u₁ i) (u₂ i)) ψ := by
  funext x
  simp only [pauliZ, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (phase_xor_and (u₁ i) (u₂ i) (x i)).symm

theorem pauliX_comp {n : ℕ} (v₁ v₂ : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauliX v₁ (pauliX v₂ ψ) = pauliX (fun i => xor (v₁ i) (v₂ i)) ψ := by
  funext x
  simp only [pauliX]
  congr 1; funext i; cases x i <;> cases v₁ i <;> cases v₂ i <;> rfl

theorem pauliZ_cancel {n : ℕ} (u : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauliZ u (pauliZ u ψ) = ψ := by
  rw [pauliZ_comp]
  have h : (fun i => xor (u i) (u i)) = fun _ => false := by funext i; simp
  rw [h, pauliZ_zero]

theorem pauliX_cancel {n : ℕ} (v : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauliX v (pauliX v ψ) = ψ := by
  rw [pauliX_comp]
  have h : (fun i => xor (v i) (v i)) = fun _ => false := by funext i; simp
  rw [h, pauliX_zero]

/-- Exact composition rule for canonical Paulis:
`Z^{u₁} X^{v₁} · Z^{u₂} X^{v₂} = (-1)^{⟨v₁, u₂⟩} Z^{u₁ ⊕ u₂} X^{v₁ ⊕ v₂}`. -/
theorem pauli_comp {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → Bool) (ψ : Ket (Fin n)) :
    pauli u₁ v₁ (pauli u₂ v₂ ψ) =
      Slots.phase (boolDot v₁ u₂) •
        pauli (fun i => xor (u₁ i) (u₂ i)) (fun i => xor (v₁ i) (v₂ i)) ψ := by
  funext x
  simp only [pauli, pauliZ, pauliX, Pi.smul_apply, smul_eq_mul, phase_boolDot]
  have harg : (fun i => xor (xor (x i) (v₁ i)) (v₂ i)) = fun i => xor (x i) (xor (v₁ i) (v₂ i)) := by
    funext i; cases x i <;> cases v₁ i <;> cases v₂ i <;> rfl
  rw [harg]
  have hprod :
      (∏ i : Fin n, Slots.phase (u₁ i && x i)) *
        (∏ i : Fin n, Slots.phase (u₂ i && xor (x i) (v₁ i))) =
      (∏ i : Fin n, Slots.phase (v₁ i && u₂ i)) *
        (∏ i : Fin n, Slots.phase (xor (u₁ i) (u₂ i) && x i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases u₁ i <;> cases u₂ i <;> cases v₁ i <;> cases x i <;> simp [Slots.phase]
  calc
    (∏ i : Fin n, Slots.phase (u₁ i && x i)) *
        ((∏ i : Fin n, Slots.phase (u₂ i && xor (x i) (v₁ i))) *
          ψ (fun i => xor (x i) (xor (v₁ i) (v₂ i))))
      = ((∏ i : Fin n, Slots.phase (u₁ i && x i)) *
          (∏ i : Fin n, Slots.phase (u₂ i && xor (x i) (v₁ i)))) *
          ψ (fun i => xor (x i) (xor (v₁ i) (v₂ i))) := by ring
    _ = ((∏ i : Fin n, Slots.phase (v₁ i && u₂ i)) *
          (∏ i : Fin n, Slots.phase (xor (u₁ i) (u₂ i) && x i))) *
          ψ (fun i => xor (x i) (xor (v₁ i) (v₂ i))) := by rw [hprod]
    _ = _ := by ring

/-! ## Coordinate packing between `Fin (2 * n)` and `(Z/X, Fin n)` -/

/-- Axis bit of a symplectic coordinate: `false` = `Z` (`0..n-1`), `true` = `X` (`n..2n-1`). -/
def coordAxis {n : ℕ} (c : Fin (2 * n)) : Bool :=
  decide (n ≤ c.val)

/-- Wire index of a symplectic coordinate. -/
def coordWire {n : ℕ} (c : Fin (2 * n)) : Fin n :=
  ⟨c.val % n, Nat.mod_lt _ (by have := c.isLt; omega)⟩

/-- Construct a symplectic coordinate from `(axis, wire)`. -/
def mkCoord {n : ℕ} (axis : Bool) (q : Fin n) : Fin (2 * n) :=
  ⟨(if axis then n else 0) + q.val, by have := q.isLt; cases axis <;> simp <;> omega⟩

@[simp] theorem coordAxis_mkCoord {n : ℕ} (axis : Bool) (q : Fin n) :
    coordAxis (mkCoord axis q) = axis := by
  have := q.isLt
  cases axis <;> simp [coordAxis, mkCoord]

@[simp] theorem coordWire_mkCoord {n : ℕ} (axis : Bool) (q : Fin n) :
    coordWire (mkCoord axis q) = q := by
  apply Fin.ext
  have hq := q.isLt
  cases axis
  · simp [coordWire, mkCoord, Nat.mod_eq_of_lt hq]
  · simp [coordWire, mkCoord, Nat.mod_eq_of_lt hq]

@[simp] theorem mkCoord_eta {n : ℕ} (c : Fin (2 * n)) :
    mkCoord (coordAxis c) (coordWire c) = c := by
  apply Fin.ext
  have hc := c.isLt
  by_cases h : n ≤ c.val
  · have hmod : c.val % n = c.val - n := by
      have hsub : c.val - n < n := by omega
      have heq : c.val = n + (c.val - n) := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
    simp [mkCoord, coordAxis, coordWire, h, hmod]
  · simp [mkCoord, coordAxis, coordWire, h, Nat.mod_eq_of_lt (by omega : c.val < n)]

def vecOfUV {n : ℕ} (u v : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun c => if coordAxis c then v (coordWire c) else u (coordWire c)

def uOfVec {n : ℕ} (x : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun q => x (mkCoord false q)

def vOfVec {n : ℕ} (x : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun q => x (mkCoord true q)

@[simp] theorem uOfVec_vecOfUV {n : ℕ} (u v : Fin n → Bool) :
    uOfVec (vecOfUV u v) = u := by
  funext q; simp [uOfVec, vecOfUV]

@[simp] theorem vOfVec_vecOfUV {n : ℕ} (u v : Fin n → Bool) :
    vOfVec (vecOfUV u v) = v := by
  funext q; simp [vOfVec, vecOfUV]

@[simp] theorem vecOfUV_uOfVec_vOfVec {n : ℕ} (x : Fin (2 * n) → Bool) :
    vecOfUV (uOfVec x) (vOfVec x) = x := by
  funext c
  simp only [vecOfUV, uOfVec, vOfVec]
  cases ha : coordAxis c <;> simp [← ha, mkCoord_eta]

theorem uOfVec_single_false {n : ℕ} (q : Fin n) :
    uOfVec (singleBool (mkCoord false q)) = singleBool q := by
  funext r
  simp only [uOfVec, singleBool]
  by_cases h : r = q
  · subst h; simp
  · simp [h, Fin.ext_iff, mkCoord, Fin.val_ne_of_ne h]

theorem vOfVec_single_false {n : ℕ} (q : Fin n) :
    vOfVec (singleBool (mkCoord false q)) = fun _ => false := by
  funext r
  have hq := q.isLt
  have hr := r.isLt
  simp [vOfVec, singleBool, Fin.ext_iff, mkCoord]
  omega

theorem uOfVec_single_true {n : ℕ} (q : Fin n) :
    uOfVec (singleBool (mkCoord true q)) = fun _ => false := by
  funext r
  have hq := q.isLt
  have hr := r.isLt
  simp [uOfVec, singleBool, Fin.ext_iff, mkCoord]
  omega

theorem vOfVec_single_true {n : ℕ} (q : Fin n) :
    vOfVec (singleBool (mkCoord true q)) = singleBool q := by
  funext r
  simp only [vOfVec, singleBool]
  by_cases h : r = q
  · subst h; simp
  · simp [h, Fin.ext_iff, mkCoord, Fin.val_ne_of_ne h]

/-! ## Single-gate Clifford conjugation -/

private theorem gate_H_conj {n : ℕ} (q : Fin n) (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    (Gate.H q).act (pauli u v ψ) =
      (Complex.I ^ (if u q && v q then 2 else 0)) •
        pauli (Function.update u q (v q)) (Function.update v q (u q)) ((Gate.H q).act ψ) := by
  funext x
  let u' := Function.update u q (v q)
  let v' := Function.update v q (u q)
  let prest : ℂ := ∏ i ∈ Finset.univ.erase q, Slots.phase (u i && x i)
  have prod_split (w : Fin n → Bool) (y : Fin n → Bool) :
      (∏ i : Fin n, Slots.phase (w i && y i)) =
        Slots.phase (w q && y q) * ∏ i ∈ Finset.univ.erase q, Slots.phase (w i && y i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have rest_upd (b : Bool) :
      (∏ i ∈ Finset.univ.erase q, Slots.phase (u i && Function.update x q b i)) = prest := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have rest_u' :
      (∏ i ∈ Finset.univ.erase q, Slots.phase (u' i && x i)) = prest := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [u', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have arg_eq (b : Bool) :
      (fun i => xor (Function.update x q b i) (v i)) =
        Function.update (fun i => xor (x i) (v' i)) q (xor b (v q)) := by
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [v', Function.update_of_ne hi]
  simp only [Gate.act, Slots.H, pauli, pauliZ, pauliX, Pi.smul_apply, smul_eq_mul]
  rw [prod_split u (Function.update x q false), prod_split u (Function.update x q true),
    rest_upd false, rest_upd true, prod_split u' x, rest_u', arg_eq false, arg_eq true]
  simp only [Function.update_self, u', v']
  clear u' v' prod_split rest_upd rest_u' arg_eq
  cases hu : u q <;> cases hv : v q <;> cases hx : x q <;>
    simp [Slots.phase, Complex.I_sq] <;> ring

private theorem gate_S_conj {n : ℕ} (q : Fin n) (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    (Gate.S q).act (pauli u v ψ) =
      (Complex.I ^ (if v q then 3 else 0)) •
        pauli (Function.update u q (xor (u q) (v q))) v ((Gate.S q).act ψ) := by
  funext x
  let u' := Function.update u q (xor (u q) (v q))
  have prod_split (w : Fin n → Bool) :
      (∏ i : Fin n, Slots.phase (w i && x i)) =
        Slots.phase (w q && x q) * ∏ i ∈ Finset.univ.erase q, Slots.phase (w i && x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have rest_u' :
      (∏ i ∈ Finset.univ.erase q, Slots.phase (u' i && x i)) =
        ∏ i ∈ Finset.univ.erase q, Slots.phase (u i && x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [u', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp only [Gate.act, pauli, pauliZ, pauliX, Pi.smul_apply, smul_eq_mul]
  rw [prod_split u, prod_split u', rest_u']
  simp only [u', Function.update_self]
  clear u' prod_split rest_u'
  have I3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring
  rcases Bool.eq_false_or_eq_true (u q) with hu | hu <;>
    rcases Bool.eq_false_or_eq_true (v q) with hv | hv <;>
    rcases Bool.eq_false_or_eq_true (x q) with hx | hx <;>
    simp [hu, hv, hx, Slots.phase, I3] <;> ring_nf <;> simp [Complex.I_sq]

private theorem gate_fanout_conj {n : ℕ} (c : Fin n) (ts : Finset (Fin n)) (hc : c ∉ ts)
    (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    (Gate.fanout c ts hc).act (pauli u v ψ) =
      pauli (Function.update u c (xor (u c) (Nat.bodd (∑ t ∈ ts, (u t).toNat))))
            (fun i => if i ∈ ts then xor (v i) (v c) else v i)
            ((Gate.fanout c ts hc).act ψ) := by
  funext x
  let u' := Function.update u c (xor (u c) (Nat.bodd (∑ t ∈ ts, (u t).toNat)))
  let v' := fun i => if i ∈ ts then xor (v i) (v c) else v i
  simp only [Gate.act, pauli, pauliZ, pauliX]
  have harg : (fun i => xor (flipTargets c ts x i) (v i)) =
      flipTargets c ts (fun i => xor (x i) (v' i)) := by
    funext i
    by_cases hi : i ∈ ts
    · simp only [flipTargets, hi, ite_true, v', hc, ite_false]
      cases x i <;> cases x c <;> cases v i <;> cases v c <;> rfl
    · simp only [flipTargets, hi, ite_false, v']
  rw [harg]
  congr 1
  have h1 : (∏ i : Fin n, Slots.phase (u i && flipTargets c ts x i)) =
      (∏ i : Fin n, Slots.phase (u i && x i)) * (∏ i ∈ ts, Slots.phase (u i && x c)) := by
    have split_each : ∀ i : Fin n,
        Slots.phase (u i && flipTargets c ts x i) =
          Slots.phase (u i && x i) * (if i ∈ ts then Slots.phase (u i && x c) else 1) := by
      intro i
      by_cases hi : i ∈ ts
      · simp [flipTargets, hi, phase_and_xor]
      · simp [flipTargets, hi]
    simp_rw [split_each, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext i; simp
  have h2 : (∏ i ∈ ts, Slots.phase (u i && x c)) =
      Slots.phase (Nat.bodd (∑ t ∈ ts, (u t).toNat) && x c) := by
    cases hxc : x c
    · simp [Slots.phase]
    · simp [phase_bodd_sum]
  rw [h1, h2]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => Slots.phase (u i && x i)) (Finset.mem_univ c)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => Slots.phase (u' i && x i)) (Finset.mem_univ c)]
  have hrest : (∏ i ∈ Finset.univ.erase c, Slots.phase (u' i && x i)) =
      ∏ i ∈ Finset.univ.erase c, Slots.phase (u i && x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [u', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest]
  simp only [u', Function.update_self, phase_xor_and]
  ring

private theorem gate_cnot_conj {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    (Gate.cnot c t h).act (pauli u v ψ) =
      pauli (Function.update u c (xor (u c) (u t)))
            (Function.update v t (xor (v t) (v c)))
            ((Gate.cnot c t h).act ψ) := by
  have hc : c ∉ ({t} : Finset (Fin n)) := by simp [h]
  have hact : ∀ φ : Ket (Fin n), (Gate.cnot c t h).act φ = (Gate.fanout c {t} hc).act φ := fun _ => rfl
  rw [hact, hact, gate_fanout_conj c {t} hc u v ψ]
  congr 1
  · funext i
    simp [bodd_toNat]
  · funext i
    by_cases hi : i = t <;> simp [hi]

/-! ## Layer predicates, symplectic matrix, and layer phase -/

/-- Whether wire `q` receives an `H` gate in layer `L`. -/
def layerHasH {n : ℕ} (L : Layer (Fin n)) (q : Fin n) : Bool :=
  L.gates.any fun g => match g with | .H w => decide (w = q) | _ => false

/-- Whether wire `q` receives an `S` gate in layer `L`. -/
def layerHasS {n : ℕ} (L : Layer (Fin n)) (q : Fin n) : Bool :=
  L.gates.any fun g => match g with | .S w => decide (w = q) | _ => false

/-- Whether layer `L` contains a CNOT or fanout with control `c` and target `t`. -/
def layerHasEdge {n : ℕ} (L : Layer (Fin n)) (c t : Fin n) : Bool :=
  L.gates.any fun g => match g with
    | .cnot c' t' _ => decide (c' = c ∧ t' = t)
    | .fanout c' ts _ => decide (c' = c ∧ t ∈ ts)
    | _ => false

/-- The `2n × 2n` Boolean symplectic matrix of one Clifford layer `L`. -/
def layerSympMat {n : ℕ} (L : Layer (Fin n)) (outC inC : Fin (2 * n)) : Bool :=
  let ao := coordAxis outC
  let qo := coordWire outC
  let ai := coordAxis inC
  let qi := coordWire inC
  if qo = qi then
    match ao, ai with
    | false, false => !layerHasH L qo
    | true, true => !layerHasH L qo
    | false, true => layerHasH L qo || layerHasS L qo
    | true, false => layerHasH L qo
  else
    match ao, ai with
    | false, false => layerHasEdge L qo qi
    | true, true => layerHasEdge L qi qo
    | _, _ => false

/-- Phase exponent (mod 4) acquired when pushing `Z^u X^v` through layer `L`. -/
def layerPhase {n : ℕ} (L : Layer (Fin n)) (u v : Fin n → Bool) : ℕ :=
  (2 * (∑ q : Fin n, (layerHasH L q && u q && v q).toNat) +
   3 * (∑ q : Fin n, (layerHasS L q && v q).toNat)) % 4

theorem I_pow_mod_four (k : ℕ) : (Complex.I : ℂ) ^ (k % 4) = Complex.I ^ k := by
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

private def gateNextU {n : ℕ} (g : Gate (Fin n)) (u v : Fin n → Bool) : Fin n → Bool :=
  match g with
  | .H q => Function.update u q (v q)
  | .S q => Function.update u q (xor (u q) (v q))
  | .T _ => u
  | .cnot c t _ => Function.update u c (xor (u c) (u t))
  | .fanout c ts _ => Function.update u c (xor (u c) (Nat.bodd (∑ t ∈ ts, (u t).toNat)))

private def gateNextV {n : ℕ} (g : Gate (Fin n)) (u v : Fin n → Bool) : Fin n → Bool :=
  match g with
  | .H q => Function.update v q (u q)
  | .S _ => v
  | .T _ => v
  | .cnot c t _ => Function.update v t (xor (v t) (v c))
  | .fanout c ts _ => fun i => if i ∈ ts then xor (v i) (v c) else v i

private def gatePhase {n : ℕ} (g : Gate (Fin n)) (u v : Fin n → Bool) : ℕ :=
  match g with
  | .H q => if u q && v q then 2 else 0
  | .S q => if v q then 3 else 0
  | _ => 0

private theorem gate_conj_pauli {n : ℕ} (g : Gate (Fin n)) (hg : FlagEncoding.tWire g = none)
    (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    g.act (pauli u v ψ) =
      (Complex.I ^ gatePhase g u v) • pauli (gateNextU g u v) (gateNextV g u v) (g.act ψ) := by
  cases g with
  | H q => exact gate_H_conj q u v ψ
  | S q => exact gate_S_conj q u v ψ
  | T q => simp [FlagEncoding.tWire] at hg
  | cnot c t h => simpa [gatePhase, gateNextU, gateNextV] using gate_cnot_conj c t h u v ψ
  | fanout c ts hc => simpa [gatePhase, gateNextU, gateNextV] using gate_fanout_conj c ts hc u v ψ

private theorem gateNextU_outside {n : ℕ} (g : Gate (Fin n)) (u v : Fin n → Bool)
    {q : Fin n} (hq : q ∉ g.support) : gateNextU g u v q = u q := by
  cases g with
  | H w | S w | T w =>
    have hne : q ≠ w := by simpa [Gate.support] using hq
    simp [gateNextU, Function.update_of_ne hne]
  | cnot c t _ =>
    have hne : q ≠ c := fun e => hq (by simp [Gate.support, e])
    simp [gateNextU, Function.update_of_ne hne]
  | fanout c ts _ =>
    have hne : q ≠ c := fun e => hq (by simp [Gate.support, e])
    simp [gateNextU, Function.update_of_ne hne]

private theorem gateNextV_outside {n : ℕ} (g : Gate (Fin n)) (u v : Fin n → Bool)
    {q : Fin n} (hq : q ∉ g.support) : gateNextV g u v q = v q := by
  cases g with
  | H w =>
    have hne : q ≠ w := by simpa [Gate.support] using hq
    simp [gateNextV, Function.update_of_ne hne]
  | S _ | T _ => rfl
  | cnot c t _ =>
    have hne : q ≠ t := fun e => hq (by simp [Gate.support, e])
    simp [gateNextV, Function.update_of_ne hne]
  | fanout c ts _ =>
    have hnt : q ∉ ts := fun hm => hq (by simp [Gate.support, hm])
    simp [gateNextV, hnt]

private theorem gateNext_congr_on_support {n : ℕ} (g : Gate (Fin n))
    (u₁ v₁ u₂ v₂ : Fin n → Bool)
    (hu : ∀ i ∈ g.support, u₁ i = u₂ i) (hv : ∀ i ∈ g.support, v₁ i = v₂ i) :
    (∀ i ∈ g.support, gateNextU g u₁ v₁ i = gateNextU g u₂ v₂ i) ∧
    (∀ i ∈ g.support, gateNextV g u₁ v₁ i = gateNextV g u₂ v₂ i) ∧
    gatePhase g u₁ v₁ = gatePhase g u₂ v₂ := by
  cases g with
  | H q =>
    have hq : q ∈ (Gate.H q).support := by simp [Gate.support]
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have : i = q := by simpa [Gate.support] using hi
      subst i; simp [gateNextU, hv q hq]
    · have : i = q := by simpa [Gate.support] using hi
      subst i; simp [gateNextV, hu q hq]
    · simp [gatePhase, hu q hq, hv q hq]
  | S q =>
    have hq : q ∈ (Gate.S q).support := by simp [Gate.support]
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have : i = q := by simpa [Gate.support] using hi
      subst i; simp [gateNextU, hu q hq, hv q hq]
    · exact hv i hi
    · simp [gatePhase, hv q hq]
  | T q => exact ⟨hu, hv, rfl⟩
  | cnot c t h =>
    have hc : c ∈ (Gate.cnot c t h).support := by simp [Gate.support]
    have ht : t ∈ (Gate.cnot c t h).support := by simp [Gate.support]
    refine ⟨fun i hi => ?_, fun i hi => ?_, rfl⟩
    · by_cases e : i = c
      · subst i; simp [gateNextU, hu c hc, hu t ht]
      · simp [gateNextU, Function.update_of_ne e, hu i hi]
    · by_cases e : i = t
      · subst i; simp [gateNextV, hv t ht, hv c hc]
      · simp [gateNextV, Function.update_of_ne e, hv i hi]
  | fanout c ts hc =>
    have hcm : c ∈ (Gate.fanout c ts hc).support := by simp [Gate.support]
    have htm : ∀ t ∈ ts, t ∈ (Gate.fanout c ts hc).support := fun t ht => by
      simp [Gate.support, ht]
    refine ⟨fun i hi => ?_, fun i hi => ?_, rfl⟩
    · by_cases e : i = c
      · subst i
        simp only [gateNextU, Function.update_self, hu c hcm]
        congr 2
        exact Finset.sum_congr rfl fun t ht => by rw [hu t (htm t ht)]
      · simp [gateNextU, Function.update_of_ne e, hu i hi]
    · by_cases ht : i ∈ ts
      · simp [gateNextV, ht, hv i hi, hv c hcm]
      · simp [gateNextV, ht, hv i hi]

private theorem linear_gate_act {n : ℕ} (g : Gate (Fin n)) (c : ℂ) (ψ : Ket (Fin n)) :
    g.act (c • ψ) = c • g.act ψ := by
  funext x
  cases g with
  | H q => simp [Gate.act, Slots.H]; ring
  | S q => simp [Gate.act, mul_left_comm]
  | T q => simp [Gate.act, mul_left_comm]
  | cnot c t h => simp [Gate.act]
  | fanout c ts h => simp [Gate.act]

private theorem linear_foldl_gates {n : ℕ} (gs : List (Gate (Fin n))) (c : ℂ) (ψ : Ket (Fin n)) :
    gs.foldl (fun v g => g.act v) (c • ψ) = c • gs.foldl (fun v g => g.act v) ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, linear_gate_act, ih]

private theorem gates_fold_conj {n : ℕ} (gs : List (Gate (Fin n)))
    (hdisj : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (hcl : ∀ g ∈ gs, FlagEncoding.tWire g = none)
    (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    ∃ (u' v' : Fin n → Bool) (φ : ℕ),
      gs.foldl (fun state g => g.act state) (pauli u v ψ) =
        (Complex.I ^ φ) • pauli u' v' (gs.foldl (fun state g => g.act state) ψ) ∧
      (∀ q, (∀ g ∈ gs, q ∉ g.support) → u' q = u q ∧ v' q = v q) ∧
      (∀ g ∈ gs, ∀ q ∈ g.support, u' q = gateNextU g u v q ∧ v' q = gateNextV g u v q) ∧
      φ = (gs.map (fun g => gatePhase g u v)).sum := by
  induction gs generalizing u v ψ with
  | nil =>
    exact ⟨u, v, 0, by simp, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h, rfl⟩
  | cons g gs ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨hdisj_g, hdisj_gs⟩ := hdisj
    have hcl_g : FlagEncoding.tWire g = none := hcl g List.mem_cons_self
    have hcl_gs : ∀ h ∈ gs, FlagEncoding.tWire h = none := fun h hh =>
      hcl h (List.mem_cons_of_mem _ hh)
    let u₁ := gateNextU g u v
    let v₁ := gateNextV g u v
    obtain ⟨u', v', φ', hrun', hout', hin', hφ'⟩ :=
      ih hdisj_gs hcl_gs u₁ v₁ (g.act ψ)
    refine ⟨u', v', gatePhase g u v + φ', ?_, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons]
      rw [gate_conj_pauli g hcl_g u v ψ, linear_foldl_gates, hrun', smul_smul, ← pow_add]
    · intro q hq
      have hqg : q ∉ g.support := hq g List.mem_cons_self
      have hqgs : ∀ h ∈ gs, q ∉ h.support := fun h hh => hq h (List.mem_cons_of_mem _ hh)
      obtain ⟨hu', hv'⟩ := hout' q hqgs
      exact ⟨hu'.trans (gateNextU_outside g u v hqg), hv'.trans (gateNextV_outside g u v hqg)⟩
    · intro h hh q hq
      rcases List.mem_cons.mp hh with rfl | hhgs
      · have hqgs : ∀ h' ∈ gs, q ∉ h'.support := fun h' hh' =>
          Finset.disjoint_left.mp (hdisj_g h' hh') hq
        exact hout' q hqgs
      · have hdis : Disjoint g.support h.support := hdisj_g h hhgs
        have hu_eq : ∀ i ∈ h.support, u₁ i = u i := fun i hi =>
          gateNextU_outside g u v (Finset.disjoint_right.mp hdis hi)
        have hv_eq : ∀ i ∈ h.support, v₁ i = v i := fun i hi =>
          gateNextV_outside g u v (Finset.disjoint_right.mp hdis hi)
        obtain ⟨hu_c, hv_c, _⟩ := gateNext_congr_on_support h u₁ v₁ u v hu_eq hv_eq
        obtain ⟨hu', hv'⟩ := hin' h hhgs q hq
        exact ⟨hu'.trans (hu_c q hq), hv'.trans (hv_c q hq)⟩
    · simp only [List.map_cons, List.sum_cons, hφ']
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro h hh
      have hdis : Disjoint g.support h.support := hdisj_g h hh
      have hu_eq : ∀ i ∈ h.support, u₁ i = u i := fun i hi =>
        gateNextU_outside g u v (Finset.disjoint_right.mp hdis hi)
      have hv_eq : ∀ i ∈ h.support, v₁ i = v i := fun i hi =>
        gateNextV_outside g u v (Finset.disjoint_right.mp hdis hi)
      exact (gateNext_congr_on_support h u₁ v₁ u v hu_eq hv_eq).2.2

theorem layerHasH_iff {n : ℕ} (L : Layer (Fin n)) (q : Fin n) :
    layerHasH L q = true ↔ Gate.H q ∈ L.gates := by
  simp only [layerHasH, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    cases g with
    | H w => simp at h; subst h; exact hg
    | S _ | T _ | cnot _ _ _ | fanout _ _ _ => simp at h
  · intro h
    exact ⟨.H q, h, by simp⟩

theorem layerHasS_iff {n : ℕ} (L : Layer (Fin n)) (q : Fin n) :
    layerHasS L q = true ↔ Gate.S q ∈ L.gates := by
  simp only [layerHasS, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    cases g with
    | S w => simp at h; subst h; exact hg
    | H _ | T _ | cnot _ _ _ | fanout _ _ _ => simp at h
  · intro h
    exact ⟨.S q, h, by simp⟩

theorem layerHasEdge_iff {n : ℕ} (L : Layer (Fin n)) (c t : Fin n) :
    layerHasEdge L c t = true ↔
      (∃ h : c ≠ t, Gate.cnot c t h ∈ L.gates) ∨
      (∃ ts hc, Gate.fanout c ts hc ∈ L.gates ∧ t ∈ ts) := by
  simp only [layerHasEdge, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    cases g with
    | H _ | S _ | T _ => simp at h
    | cnot c' t' hne =>
      simp at h; rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨hne, hg⟩
    | fanout c' ts hc =>
      simp at h; rcases h with ⟨rfl, ht⟩; exact Or.inr ⟨ts, hc, hg, ht⟩
  · rintro (⟨hne, hg⟩ | ⟨ts, hc, hg, ht⟩)
    · exact ⟨.cnot c t hne, hg, by simp⟩
    · exact ⟨.fanout c ts hc, hg, by simp [ht]⟩

private theorem unique_gate_of_mem_support {n : ℕ} (L : Layer (Fin n))
    {g h : Gate (Fin n)} (hg : g ∈ L.gates) (hh : h ∈ L.gates)
    {q : Fin n} (hqg : q ∈ g.support) (hqh : q ∈ h.support) : g = h := by
  have not_disj : ¬ Disjoint g.support h.support := fun d =>
    Finset.disjoint_left.mp d hqg hqh
  have hd := L.disjoint
  generalize L.gates = gs at hd hg hh
  induction gs with
  | nil => simp at hg
  | cons a as ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp hg with rfl | hg' <;> rcases List.mem_cons.mp hh with rfl | hh'
    · rfl
    · exact (not_disj (hd.1 h hh')).elim
    · exact (not_disj (hd.1 g hg').symm).elim
    · exact ih hd.2 hg' hh'

private theorem boolDot_layerSympMat_vec {n : ℕ} (L : Layer (Fin n))
    (u v : Fin n → Bool) (ao : Bool) (qo : Fin n) :
    matVec (layerSympMat L) (vecOfUV u v) (mkCoord ao qo) =
      xor (match ao with
           | false => xor (!layerHasH L qo && u qo) ((layerHasH L qo || layerHasS L qo) && v qo)
           | true => xor (layerHasH L qo && u qo) (!layerHasH L qo && v qo))
          (match ao with
           | false => Nat.bodd (∑ qi ∈ Finset.univ.erase qo, (layerHasEdge L qo qi && u qi).toNat)
           | true => Nat.bodd (∑ qi ∈ Finset.univ.erase qo, (layerHasEdge L qi qo && v qi).toNat)) := by
  unfold matVec boolDot
  let f : Fin (2 * n) → ℕ := fun c => (layerSympMat L (mkCoord ao qo) c && vecOfUV u v c).toNat
  have sum_split : (∑ c : Fin (2 * n), f c) =
      (∑ q : Fin n, f (mkCoord false q)) + (∑ q : Fin n, f (mkCoord true q)) := by
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun := fun x => Sum.elim (mkCoord false) (mkCoord true) x
        invFun := fun c => if coordAxis c then .inr (coordWire c) else .inl (coordWire c)
        left_inv := fun x => by cases x <;> simp
        right_inv := fun c => by
          cases ha : coordAxis c
          · simpa [ha] using mkCoord_eta c
          · simpa [ha] using mkCoord_eta c }
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
    rfl
  change Nat.bodd (∑ c : Fin (2 * n), f c) = _
  rw [sum_split]
  rw [← Finset.add_sum_erase Finset.univ (fun q => f (mkCoord false q)) (Finset.mem_univ qo)]
  rw [← Finset.add_sum_erase Finset.univ (fun q => f (mkCoord true q)) (Finset.mem_univ qo)]
  have f_eq_false : f (mkCoord false qo) =
      ((match ao with | false => !layerHasH L qo | true => layerHasH L qo) && u qo).toNat := by
    cases ao <;> simp [f, layerSympMat, vecOfUV]
  have f_eq_true : f (mkCoord true qo) =
      ((match ao with | false => layerHasH L qo || layerHasS L qo | true => !layerHasH L qo) && v qo).toNat := by
    cases ao <;> simp [f, layerSympMat, vecOfUV]
  have f_ne_false : ∀ qi ∈ Finset.univ.erase qo,
      f (mkCoord false qi) =
        ((match ao with | false => layerHasEdge L qo qi | true => false) && u qi).toNat := by
    intro qi hqi
    have hne : qo ≠ qi := (Finset.mem_erase.mp hqi).1.symm
    cases ao <;> simp [f, layerSympMat, vecOfUV, hne]
  have f_ne_true : ∀ qi ∈ Finset.univ.erase qo,
      f (mkCoord true qi) =
        ((match ao with | false => false | true => layerHasEdge L qi qo) && v qi).toNat := by
    intro qi hqi
    have hne : qo ≠ qi := (Finset.mem_erase.mp hqi).1.symm
    cases ao <;> simp [f, layerSympMat, vecOfUV, hne]
  rw [f_eq_false, f_eq_true, Finset.sum_congr rfl f_ne_false, Finset.sum_congr rfl f_ne_true]
  cases ao
  · simp only [Bool.false_and, Bool.toNat_false, Finset.sum_const_zero, add_zero]
    rw [show ((!layerHasH L qo && u qo).toNat + ∑ x ∈ Finset.univ.erase qo, (layerHasEdge L qo x && u x).toNat) +
        ((layerHasH L qo || layerHasS L qo) && v qo).toNat =
        ((!layerHasH L qo && u qo).toNat + ((layerHasH L qo || layerHasS L qo) && v qo).toNat) +
        ∑ x ∈ Finset.univ.erase qo, (layerHasEdge L qo x && u x).toNat by omega]
    rw [Nat.bodd_add, Nat.bodd_add, bodd_toNat, bodd_toNat]
  · simp only [Bool.false_and, Bool.toNat_false, Finset.sum_const_zero, add_zero]
    rw [show (layerHasH L qo && u qo).toNat +
        ((!layerHasH L qo && v qo).toNat + ∑ x ∈ Finset.univ.erase qo, (layerHasEdge L x qo && v x).toNat) =
        ((layerHasH L qo && u qo).toNat + (!layerHasH L qo && v qo).toNat) +
        ∑ x ∈ Finset.univ.erase qo, (layerHasEdge L x qo && v x).toNat by omega]
    rw [Nat.bodd_add, Nat.bodd_add, bodd_toNat, bodd_toNat]

private theorem sum_gatePhase_eq {n : ℕ} (L : Layer (Fin n))
    (u v : Fin n → Bool) :
    (L.gates.map (fun g => gatePhase g u v)).sum =
      2 * (∑ q : Fin n, (layerHasH L q && u q && v q).toNat) +
      3 * (∑ q : Fin n, (layerHasS L q && v q).toNat) := by
  have hd := L.disjoint
  have hH_sum : ∀ (gs : List (Gate (Fin n))),
      gs.Pairwise (fun g h => Disjoint g.support h.support) →
      (gs.map (fun g => match g with | .H q => if u q && v q then 2 else 0 | _ => 0)).sum =
      2 * (∑ q : Fin n, (gs.any (fun g => match g with | .H w => decide (w = q) | _ => false) && u q && v q).toNat) := by
    intro gs hgd
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.pairwise_cons] at hgd
      simp only [List.map_cons, List.sum_cons, ih hgd.2]
      cases g with
      | H w =>
        have hnot : gs.any (fun g => match g with | .H w' => decide (w' = w) | _ => false) = false := by
          rw [Bool.eq_false_iff]; intro h
          rw [List.any_eq_true] at h
          obtain ⟨h', hh', hmatch⟩ := h
          cases h' with
          | H w' =>
            simp at hmatch; subst w'
            exact Finset.disjoint_left.mp (hgd.1 (.H w) hh') (show w ∈ (Gate.H w).support by simp [Gate.support]) (by simp [Gate.support])
          | _ => simp at hmatch
        have hstep : ∀ q : Fin n,
            (((Gate.H w :: gs).any fun g => match g with | .H w' => decide (w' = q) | _ => false) && u q && v q).toNat =
            (if q = w then (u w && v w).toNat else 0) +
            ((gs.any fun g => match g with | .H w' => decide (w' = q) | _ => false) && u q && v q).toNat := by
          intro q
          by_cases hq : q = w
          · subst hq; simp [hnot]
          · simp [hq, Ne.symm hq]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.mul_add]
        cases u w <;> cases v w <;> simp
      | S _ | T _ | cnot _ _ _ | fanout _ _ _ => simp
  have hS_sum : ∀ (gs : List (Gate (Fin n))),
      gs.Pairwise (fun g h => Disjoint g.support h.support) →
      (gs.map (fun g => match g with | .S q => if v q then 3 else 0 | _ => 0)).sum =
      3 * (∑ q : Fin n, (gs.any (fun g => match g with | .S w => decide (w = q) | _ => false) && v q).toNat) := by
    intro gs hgd
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.pairwise_cons] at hgd
      simp only [List.map_cons, List.sum_cons, ih hgd.2]
      cases g with
      | S w =>
        have hnot : gs.any (fun g => match g with | .S w' => decide (w' = w) | _ => false) = false := by
          rw [Bool.eq_false_iff]; intro h
          rw [List.any_eq_true] at h
          obtain ⟨h', hh', hmatch⟩ := h
          cases h' with
          | S w' =>
            simp at hmatch; subst w'
            exact Finset.disjoint_left.mp (hgd.1 (.S w) hh') (show w ∈ (Gate.S w).support by simp [Gate.support]) (by simp [Gate.support])
          | _ => simp at hmatch
        have hstep : ∀ q : Fin n,
            (((Gate.S w :: gs).any fun g => match g with | .S w' => decide (w' = q) | _ => false) && v q).toNat =
            (if q = w then (v w).toNat else 0) +
            ((gs.any fun g => match g with | .S w' => decide (w' = q) | _ => false) && v q).toNat := by
          intro q
          by_cases hq : q = w
          · subst hq; simp [hnot]
          · simp [hq, Ne.symm hq]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.mul_add]
        cases v w <;> simp
      | H _ | T _ | cnot _ _ _ | fanout _ _ _ => simp
  have hsplit : ∀ gs : List (Gate (Fin n)),
      (gs.map (fun g => gatePhase g u v)).sum =
      (gs.map (fun g => match g with | .H q => if u q && v q then 2 else 0 | _ => 0)).sum +
      (gs.map (fun g => match g with | .S q => if v q then 3 else 0 | _ => 0)).sum := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases g <;> simp [gatePhase] <;> omega
  rw [hsplit, hH_sum L.gates hd, hS_sum L.gates hd]
  rfl

/-- Exact single-layer Clifford conjugation theorem (handles unbounded fanout). -/
theorem layer_conj_pauli {n : ℕ} (L : Layer (Fin n))
    (hcl : ∀ g ∈ L.gates, FlagEncoding.tWire g = none)
    (u v : Fin n → Bool) (ψ : Ket (Fin n)) :
    run [L] (pauli u v ψ) =
      (Complex.I ^ layerPhase L u v) •
        pauli (uOfVec (matVec (layerSympMat L) (vecOfUV u v)))
              (vOfVec (matVec (layerSympMat L) (vecOfUV u v)))
              (run [L] ψ) := by
  obtain ⟨u', v', φ, hrun, hout, hin, hφ⟩ := gates_fold_conj L.gates L.disjoint hcl u v ψ
  change L.gates.foldl (fun state g => g.act state) (pauli u v ψ) = _
  rw [hrun]
  have hphase : (Complex.I : ℂ) ^ φ = Complex.I ^ layerPhase L u v := by
    rw [hφ, sum_gatePhase_eq, layerPhase, I_pow_mod_four]
  rw [hphase]
  congr 1
  have hu_eq : u' = uOfVec (matVec (layerSympMat L) (vecOfUV u v)) := by
    funext q
    change u' q = matVec (layerSympMat L) (vecOfUV u v) (mkCoord false q)
    rw [boolDot_layerSympMat_vec]
    by_cases hmem : ∃ g ∈ L.gates, q ∈ g.support
    · obtain ⟨g, hg, hq⟩ := hmem
      have huniq : ∀ h ∈ L.gates, q ∈ h.support → h = g := fun h hh hqh =>
        unique_gate_of_mem_support L hh hg hqh hq
      have hcl_g := hcl g hg
      rw [(hin g hg q hq).1]
      cases g with
      | H w =>
        have hw : q = w := by simpa [Gate.support] using hq
        subst hw
        have hH : layerHasH L q = true := (layerHasH_iff L q).mpr hg
        have hS : layerHasS L q = false := by
          rw [Bool.eq_false_iff]; intro hs
          have := huniq (.S q) ((layerHasS_iff L q).mp hs) (by simp [Gate.support])
          cases this
        have hE : ∀ qi, layerHasEdge L q qi = false := by
          intro qi; rw [Bool.eq_false_iff]; intro he
          rcases (layerHasEdge_iff L q qi).mp he with ⟨hne, hcn⟩ | ⟨ts, hc, hfn, _⟩
          · cases huniq (.cnot q qi hne) hcn (by simp [Gate.support])
          · cases huniq (.fanout q ts hc) hfn (by simp [Gate.support])
        simp [gateNextU, hH, hS, hE]
      | S w =>
        have hw : q = w := by simpa [Gate.support] using hq
        subst hw
        have hS : layerHasS L q = true := (layerHasS_iff L q).mpr hg
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        have hE : ∀ qi, layerHasEdge L q qi = false := by
          intro qi; rw [Bool.eq_false_iff]; intro he
          rcases (layerHasEdge_iff L q qi).mp he with ⟨hne, hcn⟩ | ⟨ts, hc, hfn, _⟩
          · cases huniq (.cnot q qi hne) hcn (by simp [Gate.support])
          · cases huniq (.fanout q ts hc) hfn (by simp [Gate.support])
        simp [gateNextU, hH, hS, hE]
      | T w => simp [FlagEncoding.tWire] at hcl_g
      | cnot c t hne =>
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        have hS : layerHasS L q = false := by
          rw [Bool.eq_false_iff]; intro hs
          cases huniq (.S q) ((layerHasS_iff L q).mp hs) (by simp [Gate.support])
        rcases (by simpa [Gate.support] using hq : q = c ∨ q = t) with rfl | rfl
        · have hE : ∀ qi, layerHasEdge L q qi = decide (qi = t) := by
            intro qi
            cases hdec : decide (qi = t)
            · rw [Bool.eq_false_iff]; intro he
              have hne_qi : qi ≠ t := by simpa using hdec
              rcases (layerHasEdge_iff L q qi).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, _⟩
              · have e := huniq (.cnot q qi h1) hcn (by simp [Gate.support])
                cases e; exact hne_qi rfl
              · cases huniq (.fanout q ts hc) hfn (by simp [Gate.support])
            · have : qi = t := by simpa using hdec
              subst this; exact (layerHasEdge_iff L q qi).mpr (Or.inl ⟨hne, hg⟩)
          have hsum : (∑ qi ∈ Finset.univ.erase q, (layerHasEdge L q qi && u qi).toNat) = (u t).toNat := by
            rw [Finset.sum_eq_single t]
            · simp [hE]
            · intro b _ hb; simp [hE, hb]
            · intro hnt; exact (hnt (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩)).elim
          simp [gateNextU, hH, hS, hsum, bodd_toNat]
        · have hE : ∀ qi, layerHasEdge L q qi = false := by
            intro qi; rw [Bool.eq_false_iff]; intro he
            rcases (layerHasEdge_iff L q qi).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, _⟩
            · have e := huniq (.cnot q qi h1) hcn (by simp [Gate.support])
              cases e; exact hne rfl
            · cases huniq (.fanout q ts hc) hfn (by simp [Gate.support])
          simp [gateNextU, Function.update_of_ne hne.symm, hH, hS, hE]
      | fanout c ts hc =>
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        have hS : layerHasS L q = false := by
          rw [Bool.eq_false_iff]; intro hs
          cases huniq (.S q) ((layerHasS_iff L q).mp hs) (by simp [Gate.support])
        rcases (by simpa [Gate.support] using hq : q = c ∨ q ∈ ts) with rfl | hqt
        · have hE : ∀ qi, layerHasEdge L q qi = decide (qi ∈ ts) := by
            intro qi
            by_cases hm : qi ∈ ts
            · simp [hm, (layerHasEdge_iff L q qi).mpr (Or.inr ⟨ts, hc, hg, hm⟩)]
            · simp only [hm, decide_false]
              rw [Bool.eq_false_iff]; intro he
              rcases (layerHasEdge_iff L q qi).mp he with ⟨h1, hcn⟩ | ⟨ts', hc', hfn, hmem'⟩
              · cases huniq (.cnot q qi h1) hcn (by simp [Gate.support])
              · have e := huniq (.fanout q ts' hc') hfn (by simp [Gate.support])
                cases e; exact hm hmem'
          have hsum : (∑ qi ∈ Finset.univ.erase q, (layerHasEdge L q qi && u qi).toNat) =
              ∑ t ∈ ts, (u t).toNat := by
            have hsub : ts ⊆ Finset.univ.erase q := fun x hx =>
              Finset.mem_erase.mpr ⟨fun e => hc (e ▸ hx), Finset.mem_univ x⟩
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun x hx => by simp [hE, hx]
            · intro x _ hx; simp [hE, hx]
          simp [gateNextU, hH, hS, hsum]
        · have hne : q ≠ c := fun e => hc (e ▸ hqt)
          have hE : ∀ qi, layerHasEdge L q qi = false := by
            intro qi; rw [Bool.eq_false_iff]; intro he
            rcases (layerHasEdge_iff L q qi).mp he with ⟨h1, hcn⟩ | ⟨ts', hc', hfn, _⟩
            · cases huniq (.cnot q qi h1) hcn (by simp [Gate.support])
            · have e := huniq (.fanout q ts' hc') hfn (by simp [Gate.support])
              cases e; exact hne rfl
          simp [gateNextU, Function.update_of_ne hne, hH, hS, hE]
    · push Not at hmem
      rw [(hout q hmem).1]
      have hH : layerHasH L q = false := by
        rw [Bool.eq_false_iff]; intro hh
        exact hmem (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
      have hS : layerHasS L q = false := by
        rw [Bool.eq_false_iff]; intro hs
        exact hmem (.S q) ((layerHasS_iff L q).mp hs) (by simp [Gate.support])
      have hE : ∀ qi, layerHasEdge L q qi = false := by
        intro qi; rw [Bool.eq_false_iff]; intro he
        rcases (layerHasEdge_iff L q qi).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, _⟩
        · exact hmem (.cnot q qi h1) hcn (by simp [Gate.support])
        · exact hmem (.fanout q ts hc) hfn (by simp [Gate.support])
      simp [hH, hS, hE]
  have hv_eq : v' = vOfVec (matVec (layerSympMat L) (vecOfUV u v)) := by
    funext q
    change v' q = matVec (layerSympMat L) (vecOfUV u v) (mkCoord true q)
    rw [boolDot_layerSympMat_vec]
    by_cases hmem : ∃ g ∈ L.gates, q ∈ g.support
    · obtain ⟨g, hg, hq⟩ := hmem
      have huniq : ∀ h ∈ L.gates, q ∈ h.support → h = g := fun h hh hqh =>
        unique_gate_of_mem_support L hh hg hqh hq
      have hcl_g := hcl g hg
      rw [(hin g hg q hq).2]
      cases g with
      | H w =>
        have hw : q = w := by simpa [Gate.support] using hq
        subst hw
        have hH : layerHasH L q = true := (layerHasH_iff L q).mpr hg
        have hE : ∀ qi, layerHasEdge L qi q = false := by
          intro qi; rw [Bool.eq_false_iff]; intro he
          rcases (layerHasEdge_iff L qi q).mp he with ⟨hne, hcn⟩ | ⟨ts, hc, hfn, hmem'⟩
          · cases huniq (.cnot qi q hne) hcn (by simp [Gate.support])
          · cases huniq (.fanout qi ts hc) hfn (by simp [Gate.support, hmem'])
        simp [gateNextV, hH, hE]
      | S w =>
        have hw : q = w := by simpa [Gate.support] using hq
        subst hw
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        have hE : ∀ qi, layerHasEdge L qi q = false := by
          intro qi; rw [Bool.eq_false_iff]; intro he
          rcases (layerHasEdge_iff L qi q).mp he with ⟨hne, hcn⟩ | ⟨ts, hc, hfn, hmem'⟩
          · cases huniq (.cnot qi q hne) hcn (by simp [Gate.support])
          · cases huniq (.fanout qi ts hc) hfn (by simp [Gate.support, hmem'])
        simp [gateNextV, hH, hE]
      | T w => simp [FlagEncoding.tWire] at hcl_g
      | cnot c t hne =>
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        rcases (by simpa [Gate.support] using hq : q = c ∨ q = t) with rfl | rfl
        · have hE : ∀ qi, layerHasEdge L qi q = false := by
            intro qi; rw [Bool.eq_false_iff]; intro he
            rcases (layerHasEdge_iff L qi q).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, hmem'⟩
            · have e := huniq (.cnot qi q h1) hcn (by simp [Gate.support])
              cases e; exact hne rfl
            · cases huniq (.fanout qi ts hc) hfn (by simp [Gate.support, hmem'])
          simp [gateNextV, Function.update_of_ne hne, hH, hE]
        · have hE : ∀ qi, layerHasEdge L qi q = decide (qi = c) := by
            intro qi
            by_cases hc' : qi = c
            · subst hc'; simp [(layerHasEdge_iff L qi q).mpr (Or.inl ⟨hne, hg⟩)]
            · simp only [hc', decide_false]
              rw [Bool.eq_false_iff]; intro he
              rcases (layerHasEdge_iff L qi q).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, hmem'⟩
              · have e := huniq (.cnot qi q h1) hcn (by simp [Gate.support])
                cases e; exact hc' rfl
              · cases huniq (.fanout qi ts hc) hfn (by simp [Gate.support, hmem'])
          have hsum : (∑ qi ∈ Finset.univ.erase q, (layerHasEdge L qi q && v qi).toNat) = (v c).toNat := by
            rw [Finset.sum_eq_single c]
            · simp [hE]
            · intro b _ hb; simp [hE, hb]
            · intro hnc; exact (hnc (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)).elim
          simp [gateNextV, hH, hsum, bodd_toNat]
      | fanout c ts hc =>
        have hH : layerHasH L q = false := by
          rw [Bool.eq_false_iff]; intro hh
          cases huniq (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
        rcases (by simpa [Gate.support] using hq : q = c ∨ q ∈ ts) with rfl | hqt
        · have hE : ∀ qi, layerHasEdge L qi q = false := by
            intro qi; rw [Bool.eq_false_iff]; intro he
            rcases (layerHasEdge_iff L qi q).mp he with ⟨h1, hcn⟩ | ⟨ts', hc', hfn, hmem'⟩
            · cases huniq (.cnot qi q h1) hcn (by simp [Gate.support])
            · have e := huniq (.fanout qi ts' hc') hfn (by simp [Gate.support, hmem'])
              cases e; exact hc hmem'
          simp [gateNextV, hc, hH, hE]
        · have hne : c ≠ q := fun e => hc (e ▸ hqt)
          have hE : ∀ qi, layerHasEdge L qi q = decide (qi = c) := by
            intro qi
            by_cases hqc : qi = c
            · subst hqc; simp [(layerHasEdge_iff L qi q).mpr (Or.inr ⟨ts, hc, hg, hqt⟩)]
            · simp only [hqc, decide_false]
              rw [Bool.eq_false_iff]; intro he
              rcases (layerHasEdge_iff L qi q).mp he with ⟨h1, hcn⟩ | ⟨ts', hc', hfn, hmem'⟩
              · cases huniq (.cnot qi q h1) hcn (by simp [Gate.support])
              · have e := huniq (.fanout qi ts' hc') hfn (by simp [Gate.support, hmem'])
                cases e; exact hqc rfl
          have hsum : (∑ qi ∈ Finset.univ.erase q, (layerHasEdge L qi q && v qi).toNat) = (v c).toNat := by
            rw [Finset.sum_eq_single c]
            · simp [hE]
            · intro b _ hb; simp [hE, hb]
            · intro hnc; exact (hnc (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)).elim
          simp [gateNextV, hqt, hH, hsum, bodd_toNat]
    · push Not at hmem
      rw [(hout q hmem).2]
      have hH : layerHasH L q = false := by
        rw [Bool.eq_false_iff]; intro hh
        exact hmem (.H q) ((layerHasH_iff L q).mp hh) (by simp [Gate.support])
      have hE : ∀ qi, layerHasEdge L qi q = false := by
        intro qi; rw [Bool.eq_false_iff]; intro he
        rcases (layerHasEdge_iff L qi q).mp he with ⟨h1, hcn⟩ | ⟨ts, hc, hfn, hmem'⟩
        · exact hmem (.cnot qi q h1) hcn (by simp [Gate.support])
        · exact hmem (.fanout qi ts hc) hfn (by simp [Gate.support, hmem'])
      simp [hH, hE]
  rw [hu_eq, hv_eq]
  rfl

/-! ## Multi-layer symplectic & phase propagation across `D` padded layers -/

/-- Layer `t` of `p`, padded with the empty layer when `t ≥ p.length`. -/
def paddedLayer {n : ℕ} (p : Program (Fin n)) (t : ℕ) : Layer (Fin n) :=
  if h : t < p.length then p[t] else ⟨[], by simp⟩

theorem paddedLayer_clifford {n : ℕ} {p : Program (Fin n)} (hcl : CliffordProgram p) (t : ℕ) :
    ∀ g ∈ (paddedLayer p t).gates, FlagEncoding.tWire g = none := by
  unfold paddedLayer
  split_ifs with h
  · exact hcl p[t] (List.getElem_mem h)
  · simp

/-- Run padded layers `t, t+1, ..., s-1`. -/
def runLayers {n : ℕ} (p : Program (Fin n)) (t : ℕ) : ℕ → Ket (Fin n) → Ket (Fin n)
  | 0, ψ => ψ
  | s + 1, ψ => if t ≤ s then run [paddedLayer p s] (runLayers p t s ψ) else ψ

theorem runLayers_self {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (h : s ≤ t) (ψ : Ket (Fin n)) :
    runLayers p t s ψ = ψ := by
  cases s with
  | zero => rfl
  | succ s =>
    simp [runLayers, show ¬ (t ≤ s) by omega]

theorem runLayers_step_left {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (h : t < s) (ψ : Ket (Fin n)) :
    runLayers p t s ψ = runLayers p (t + 1) s (run [paddedLayer p t] ψ) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases he : t = s
    · subst he
      simp [runLayers, runLayers_self p t t (le_refl t)]
    · have hts : t < s := by omega
      have hts' : t ≤ s := hts.le
      have hts1 : t + 1 ≤ s := hts
      simp only [runLayers, hts', hts1, ite_true]
      rw [ih hts]

theorem runLayers_zero_eq_run {n : ℕ} (p : Program (Fin n)) (D : ℕ) (hp : p.length ≤ D)
    (ψ : Ket (Fin n)) : runLayers p 0 D ψ = run p ψ := by
  have htake : ∀ k : ℕ, runLayers p 0 k ψ = run (p.take k) ψ := by
    intro k
    induction k with
    | zero => simp [runLayers, run]
    | succ k ih =>
      simp only [runLayers, Nat.zero_le, ite_true, ih]
      by_cases hk : k < p.length
      · rw [List.take_succ_eq_append_getElem hk, run_append]
        simp [paddedLayer, hk]
      · have hle : p.length ≤ k := by omega
        rw [List.take_of_length_le hle, List.take_of_length_le (by omega)]
        simp [paddedLayer, hk, run]
  rw [htake D, List.take_of_length_le hp]

/-- Symplectic matrix `M_{L_{s-1}} ⋯ M_{L_t}` for `t ≤ s`. -/
def sympMat {n : ℕ} (p : Program (Fin n)) (t : ℕ) : ℕ → Fin (2 * n) → Fin (2 * n) → Bool
  | 0 => idMat
  | s + 1 =>
    if t ≤ s then matMul (layerSympMat (paddedLayer p s)) (sympMat p t s)
    else idMat

theorem sympMat_le {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (h : s ≤ t) :
    sympMat p t s = idMat := by
  cases s with
  | zero => rfl
  | succ s => simp [sympMat, show ¬ (t ≤ s) by omega]

/-- Accumulated phase mod 4 when pushing generator `cIn` from layer `t` through layer `s-1`. -/
def progPhase {n : ℕ} (p : Program (Fin n)) (t : ℕ) : ℕ → Fin (2 * n) → ℕ
  | 0, _ => 0
  | s + 1, cIn =>
    if t ≤ s then
      let col := fun out => sympMat p t s out cIn
      (progPhase p t s cIn + layerPhase (paddedLayer p s) (uOfVec col) (vOfVec col)) % 4
    else 0

theorem progPhase_le {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (h : s ≤ t) (cIn : Fin (2 * n)) :
    progPhase p t s cIn = 0 := by
  cases s with
  | zero => rfl
  | succ s => simp [progPhase, show ¬ (t ≤ s) by omega]

theorem progPhase_lt_four {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (cIn : Fin (2 * n)) :
    progPhase p t s cIn < 4 := by
  cases s with
  | zero => simp [progPhase]
  | succ s =>
    unfold progPhase
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · decide

private theorem linear_run_layer {n : ℕ} (L : Layer (Fin n)) (c : ℂ) (ψ : Ket (Fin n)) :
    run [L] (c • ψ) = c • run [L] ψ :=
  linear_foldl_gates L.gates c ψ

private theorem linear_runLayers {n : ℕ} (p : Program (Fin n)) (t s : ℕ) (c : ℂ)
    (ψ : Ket (Fin n)) : runLayers p t s (c • ψ) = c • runLayers p t s ψ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold runLayers
    split_ifs
    · rw [ih, linear_run_layer]
    · rfl

/-- Pushing a single-wire generator `e_{cIn}` from stage `t` through stage `s`. -/
theorem push_single_pauli {n : ℕ} (p : Program (Fin n)) (hcl : CliffordProgram p)
    (t s : ℕ) (hts : t ≤ s) (cIn : Fin (2 * n)) (ψ : Ket (Fin n)) :
    runLayers p t s (pauli (uOfVec (singleBool cIn)) (vOfVec (singleBool cIn)) ψ) =
      (Complex.I ^ progPhase p t s cIn) •
        pauli (uOfVec (fun out => sympMat p t s out cIn))
              (vOfVec (fun out => sympMat p t s out cIn))
              (runLayers p t s ψ) := by
  induction s with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [runLayers, progPhase, sympMat, pow_zero, one_smul]
    have hcol : (fun out => idMat out cIn) = singleBool cIn := by
      funext out; simp [idMat, singleBool]
    rw [hcol]
  | succ s ih =>
    by_cases he : t = s + 1
    · subst he
      simp only [runLayers_self p (s + 1) (s + 1) (le_refl _),
        progPhase_le p (s + 1) (s + 1) (le_refl _),
        sympMat_le p (s + 1) (s + 1) (le_refl _), pow_zero, one_smul]
      have hcol : (fun out => idMat out cIn) = singleBool cIn := by
        funext out; simp [idMat, singleBool]
      rw [hcol]
    · have hts' : t ≤ s := by omega
      simp only [runLayers, hts', ite_true]
      rw [ih hts', linear_run_layer]
      rw [layer_conj_pauli (paddedLayer p s) (paddedLayer_clifford hcl s)]
      rw [smul_smul, ← pow_add]
      have hph : (Complex.I : ℂ) ^ (progPhase p t s cIn +
          layerPhase (paddedLayer p s)
            (uOfVec (fun out => sympMat p t s out cIn))
            (vOfVec (fun out => sympMat p t s out cIn))) =
          Complex.I ^ progPhase p t (s + 1) cIn := by
        simp only [progPhase, hts', ite_true, I_pow_mod_four]
      rw [hph]
      have hmat : matVec (layerSympMat (paddedLayer p s))
          (vecOfUV (uOfVec (fun out => sympMat p t s out cIn))
                   (vOfVec (fun out => sympMat p t s out cIn))) =
          fun out => sympMat p t (s + 1) out cIn := by
        rw [vecOfUV_uOfVec_vOfVec]
        funext out
        simp only [sympMat, hts', ite_true, matMul, matVec]
      rw [hmat]

/-! ## Bell measurement wire indexing and frame decomposition -/

/-- Stage index `t < D` of Bell measurement wire `k : Fin (2 * D * n)`. -/
def wireStage {D n : ℕ} (k : Fin (2 * D * n)) : ℕ :=
  k.val / (2 * n)

/-- Local symplectic coordinate `c < 2 * n` of Bell measurement wire `k`. -/
def wireCoord {D n : ℕ} (k : Fin (2 * D * n)) : Fin (2 * n) :=
  ⟨k.val % (2 * n), Nat.mod_lt _ (by
    have hk := k.isLt
    by_contra h
    have hn : n = 0 := by omega
    subst hn; simp at hk)⟩

theorem wireStage_lt {D n : ℕ} (k : Fin (2 * D * n)) : wireStage k < D := by
  have hk := k.isLt
  have h2n : 0 < 2 * n := by
    by_contra h
    have hn : n = 0 := by omega
    subst hn; simp at hk
  exact (Nat.div_lt_iff_lt_mul h2n).mpr (by rw [show D * (2 * n) = 2 * D * n by ring]; exact hk)

/-- Final `Z`-exponent vector `u_k` of Bell bit `k`. -/
def frameU (D : ℕ) {n : ℕ} (p : Program (Fin n)) (k : Fin (2 * D * n)) : Fin n → Bool :=
  uOfVec (fun out => sympMat p (wireStage k) D out (wireCoord k))

/-- Final `X`-exponent vector `v_k` of Bell bit `k`. -/
def frameV (D : ℕ) {n : ℕ} (p : Program (Fin n)) (k : Fin (2 * D * n)) : Fin n → Bool :=
  vOfVec (fun out => sympMat p (wireStage k) D out (wireCoord k))

/-- Final phase exponent `c_k ∈ {0,1,2,3}` of Bell bit `k`. -/
def framePhase (D : ℕ) {n : ℕ} (p : Program (Fin n)) (k : Fin (2 * D * n)) : ℕ :=
  progPhase p (wireStage k) D (wireCoord k)

/-- Commutation bit `⟨v_k, u_j⟩` (for `j < k`). -/
def frameComm (D : ℕ) {n : ℕ} (p : Program (Fin n)) (j k : Fin (2 * D * n)) : Bool :=
  boolDot (frameV D p k) (frameU D p j)

/-- Combined `Z` frame `U b`. -/
def totalFrameU (D : ℕ) {n : ℕ} (p : Program (Fin n)) (b : Fin (2 * D * n) → Bool) : Fin n → Bool :=
  fun r => boolDot b (fun k => frameU D p k r)

/-- Combined `X` frame `V b`. -/
def totalFrameV (D : ℕ) {n : ℕ} (p : Program (Fin n)) (b : Fin (2 * D * n) → Bool) : Fin n → Bool :=
  fun r => boolDot b (fun k => frameV D p k r)

/-- Bell `Z` record `ν_t` at stage `t < D`. -/
def nuOf {D n : ℕ} (b : Fin (2 * D * n) → Bool) (t : ℕ) (ht : t < D) : Fin n → Bool :=
  fun q => b ⟨(2 * t) * n + q.val, by
    have hq := q.isLt
    have h1 : (2 * t) * n + q.val < (2 * t + 1) * n := by nlinarith
    have h2 : (2 * t + 1) * n ≤ 2 * D * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

/-- Bell `X` record `μ_t` at stage `t < D`. -/
def muOf {D n : ℕ} (b : Fin (2 * D * n) → Bool) (t : ℕ) (ht : t < D) : Fin n → Bool :=
  fun q => b ⟨(2 * t + 1) * n + q.val, by
    have hq := q.isLt
    have h1 : (2 * t + 1) * n + q.val < (2 * t + 2) * n := by nlinarith
    have h2 : (2 * t + 2) * n ≤ 2 * D * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

/-- Interleaved execution of the first `s` teleported layers with Bell records `b`. -/
def teleportedPrefix (D : ℕ) {n : ℕ} (p : Program (Fin n)) (b : Fin (2 * D * n) → Bool) :
    (s : ℕ) → s ≤ D → Ket (Fin n) → Ket (Fin n)
  | 0, _, ψ => ψ
  | s + 1, hs, ψ =>
    run [paddedLayer p s]
      (pauliX (muOf b s (by omega)) (pauliZ (nuOf b s (by omega))
        (teleportedPrefix D p b s (by omega) ψ)))

/-- Full `D`-stage teleported branch ket on `out_{D-1}` for Bell outcome `b`. -/
def teleportedKet (D : ℕ) {n : ℕ} (p : Program (Fin n)) (b : Fin (2 * D * n) → Bool)
    (ψ : Ket (Fin n)) : Ket (Fin n) :=
  teleportedPrefix D p b D (le_refl D) ψ

/-- Sequentially apply the first `m` propagated frame generators `Q_k^{b_k}`. -/
def applyFramePrefix (D : ℕ) {n : ℕ} (p : Program (Fin n)) (b : Fin (2 * D * n) → Bool) :
    (m : ℕ) → m ≤ 2 * D * n → Ket (Fin n) → Ket (Fin n)
  | 0, _, ψ => ψ
  | m + 1, hm, ψ =>
    let k : Fin (2 * D * n) := ⟨m, hm⟩
    let prev := applyFramePrefix D p b m (Nat.le_of_succ_le hm) ψ
    if b k then (Complex.I ^ framePhase D p k) • pauli (frameU D p k) (frameV D p k) prev
    else prev

private theorem applyFramePrefix_congr {D n : ℕ} (p : Program (Fin n))
    (b : Fin (2 * D * n) → Bool) {m₁ m₂ : ℕ} (he : m₁ = m₂)
    (h1 : m₁ ≤ 2 * D * n) (h2 : m₂ ≤ 2 * D * n) (ψ : Ket (Fin n)) :
    applyFramePrefix D p b m₁ h1 ψ = applyFramePrefix D p b m₂ h2 ψ := by
  subst he; rfl

private theorem pauliZ_prefix_step {n : ℕ} (u : Fin n → Bool) (r : ℕ) (hr : r < n)
    (ψ : Ket (Fin n)) :
    pauliZ (fun i => if i.val < r + 1 then u i else false) ψ =
      (if u ⟨r, hr⟩ then pauli (singleBool ⟨r, hr⟩) (fun _ => false)
        (pauliZ (fun i => if i.val < r then u i else false) ψ)
       else pauliZ (fun i => if i.val < r then u i else false) ψ) := by
  by_cases hu : u ⟨r, hr⟩ = true
  · simp only [hu, ite_true, pauli, pauliX_zero, pauliZ_comp]
    congr 1; funext i
    by_cases hi : i.val = r
    · have e : i = ⟨r, hr⟩ := Fin.ext hi
      subst e; simp [singleBool, hu]
    · by_cases hlt : i.val < r
      · have hne : i ≠ ⟨r, hr⟩ := fun e => hi (congrArg Fin.val e)
        simp [singleBool, hne, hlt, show i.val < r + 1 by omega]
      · have hne : i ≠ ⟨r, hr⟩ := fun e => hi (congrArg Fin.val e)
        simp [singleBool, hne, hlt, show ¬ i.val < r + 1 by omega]
  · simp only [Bool.not_eq_true] at hu
    simp only [hu, Bool.false_eq_true, ite_false]
    congr 1; funext i
    by_cases hi : i.val = r
    · have e : i = ⟨r, hr⟩ := Fin.ext hi
      subst e; simp [hu]
    · by_cases hlt : i.val < r <;> simp [hlt, show (i.val < r + 1) ↔ (i.val < r) by omega]

private theorem pauliX_prefix_step {n : ℕ} (v : Fin n → Bool) (r : ℕ) (hr : r < n)
    (ψ : Ket (Fin n)) :
    pauliX (fun i => if i.val < r + 1 then v i else false) ψ =
      (if v ⟨r, hr⟩ then pauli (fun _ => false) (singleBool ⟨r, hr⟩)
        (pauliX (fun i => if i.val < r then v i else false) ψ)
       else pauliX (fun i => if i.val < r then v i else false) ψ) := by
  by_cases hv : v ⟨r, hr⟩ = true
  · simp only [hv, ite_true, pauli, pauliZ_zero, pauliX_comp]
    congr 1; funext i
    by_cases hi : i.val = r
    · have e : i = ⟨r, hr⟩ := Fin.ext hi
      subst e; simp [singleBool, hv]
    · by_cases hlt : i.val < r
      · have hne : i ≠ ⟨r, hr⟩ := fun e => hi (congrArg Fin.val e)
        simp [singleBool, hne, hlt, show i.val < r + 1 by omega]
      · have hne : i ≠ ⟨r, hr⟩ := fun e => hi (congrArg Fin.val e)
        simp [singleBool, hne, hlt, show ¬ i.val < r + 1 by omega]
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, ite_false]
    congr 1; funext i
    by_cases hi : i.val = r
    · have e : i = ⟨r, hr⟩ := Fin.ext hi
      subst e; simp [hv]
    · by_cases hlt : i.val < r <;> simp [hlt, show (i.val < r + 1) ↔ (i.val < r) by omega]

private theorem wireStage_nu {D n : ℕ} (s : ℕ) (_hs : s < D) (q : Fin n)
    (h : (2 * s) * n + q.val < 2 * D * n) :
    wireStage (⟨(2 * s) * n + q.val, h⟩ : Fin (2 * D * n)) = s ∧
    wireCoord (⟨(2 * s) * n + q.val, h⟩ : Fin (2 * D * n)) = mkCoord false q := by
  have hq := q.isLt
  have h2n : 0 < 2 * n := by omega
  have heq : (2 * s) * n + q.val = s * (2 * n) + q.val := by ring
  constructor
  · unfold wireStage
    change ((2 * s) * n + q.val) / (2 * n) = s
    rw [heq, Nat.mul_comm s (2 * n), Nat.add_comm, Nat.add_mul_div_left _ _ h2n,
      Nat.div_eq_of_lt (by omega : q.val < 2 * n), Nat.zero_add]
  · apply Fin.ext
    change ((2 * s) * n + q.val) % (2 * n) = 0 + q.val
    rw [heq, Nat.mul_comm s (2 * n), Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : q.val < 2 * n), Nat.zero_add]

private theorem wireStage_mu {D n : ℕ} (s : ℕ) (_hs : s < D) (q : Fin n)
    (h : (2 * s + 1) * n + q.val < 2 * D * n) :
    wireStage (⟨(2 * s + 1) * n + q.val, h⟩ : Fin (2 * D * n)) = s ∧
    wireCoord (⟨(2 * s + 1) * n + q.val, h⟩ : Fin (2 * D * n)) = mkCoord true q := by
  have hq := q.isLt
  have h2n : 0 < 2 * n := by omega
  have heq : (2 * s + 1) * n + q.val = s * (2 * n) + (n + q.val) := by ring
  constructor
  · unfold wireStage
    change ((2 * s + 1) * n + q.val) / (2 * n) = s
    rw [heq, Nat.mul_comm s (2 * n), Nat.add_comm, Nat.add_mul_div_left _ _ h2n,
      Nat.div_eq_of_lt (by omega : n + q.val < 2 * n), Nat.zero_add]
  · apply Fin.ext
    change ((2 * s + 1) * n + q.val) % (2 * n) = n + q.val
    rw [heq, Nat.mul_comm s (2 * n), Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : n + q.val < 2 * n)]

private theorem push_nu_block {D n : ℕ} (p : Program (Fin n)) (hcl : CliffordProgram p)
    (b : Fin (2 * D * n) → Bool) (s : ℕ) (hs : s < D)
    (r : ℕ) (hr : r ≤ n) (hbound : (2 * s) * n + r ≤ 2 * D * n)
    (ψ φ : Ket (Fin n))
    (hinit : runLayers p s D ψ = applyFramePrefix D p b ((2 * s) * n) (by omega) φ) :
    runLayers p s D (pauliZ (fun i => if i.val < r then nuOf b s hs i else false) ψ) =
      applyFramePrefix D p b ((2 * s) * n + r) hbound φ := by
  induction r with
  | zero =>
    simpa [pauliZ_zero] using hinit
  | succ r ih =>
    have hr' : r < n := by omega
    rw [pauliZ_prefix_step (nuOf b s hs) r hr']
    have hlt : (2 * s) * n + r < 2 * D * n := by omega
    have hws := wireStage_nu s hs ⟨r, hr'⟩ hlt
    change runLayers p s D _ =
      applyFramePrefix D p b (((2 * s) * n + r) + 1) hbound φ
    simp only [applyFramePrefix]
    by_cases hbit : b ⟨(2 * s) * n + r, hlt⟩ = true
    · have hnu : nuOf b s hs ⟨r, hr'⟩ = true := hbit
      simp only [hnu, ite_true, hbit]
      have hpush := push_single_pauli p hcl s D (by omega) (mkCoord false ⟨r, hr'⟩)
        (pauliZ (fun i => if i.val < r then nuOf b s hs i else false) ψ)
      rw [uOfVec_single_false, vOfVec_single_false] at hpush
      rw [hpush, ih (by omega) (by omega) hinit]
      simp only [framePhase, frameU, frameV, hws.1, hws.2]
    · simp only [Bool.not_eq_true] at hbit
      have hnu : nuOf b s hs ⟨r, hr'⟩ = false := hbit
      simp only [hnu, Bool.false_eq_true, ite_false, hbit]
      exact ih (by omega) (by omega) hinit

private theorem push_mu_block {D n : ℕ} (p : Program (Fin n)) (hcl : CliffordProgram p)
    (b : Fin (2 * D * n) → Bool) (s : ℕ) (hs : s < D)
    (r : ℕ) (hr : r ≤ n) (hbound : (2 * s + 1) * n + r ≤ 2 * D * n)
    (ψ φ : Ket (Fin n))
    (hinit : runLayers p s D ψ = applyFramePrefix D p b ((2 * s + 1) * n) (by omega) φ) :
    runLayers p s D (pauliX (fun i => if i.val < r then muOf b s hs i else false) ψ) =
      applyFramePrefix D p b ((2 * s + 1) * n + r) hbound φ := by
  induction r with
  | zero =>
    simpa [pauliX_zero] using hinit
  | succ r ih =>
    have hr' : r < n := by omega
    rw [pauliX_prefix_step (muOf b s hs) r hr']
    have hlt : (2 * s + 1) * n + r < 2 * D * n := by omega
    have hws := wireStage_mu s hs ⟨r, hr'⟩ hlt
    change runLayers p s D _ =
      applyFramePrefix D p b (((2 * s + 1) * n + r) + 1) hbound φ
    simp only [applyFramePrefix]
    by_cases hbit : b ⟨(2 * s + 1) * n + r, hlt⟩ = true
    · have hmu : muOf b s hs ⟨r, hr'⟩ = true := hbit
      simp only [hmu, ite_true, hbit]
      have hpush := push_single_pauli p hcl s D (by omega) (mkCoord true ⟨r, hr'⟩)
        (pauliX (fun i => if i.val < r then muOf b s hs i else false) ψ)
      rw [uOfVec_single_true, vOfVec_single_true] at hpush
      rw [hpush, ih (by omega) (by omega) hinit]
      simp only [framePhase, frameU, frameV, hws.1, hws.2]
    · simp only [Bool.not_eq_true] at hbit
      have hmu : muOf b s hs ⟨r, hr'⟩ = false := hbit
      simp only [hmu, Bool.false_eq_true, ite_false, hbit]
      exact ih (by omega) (by omega) hinit

private theorem runLayers_teleportedPrefix {D n : ℕ} (p : Program (Fin n))
    (hcl : CliffordProgram p) (b : Fin (2 * D * n) → Bool)
    (s : ℕ) (hs : s ≤ D) (ψ : Ket (Fin n)) :
    runLayers p s D (teleportedPrefix D p b s hs ψ) =
      applyFramePrefix D p b (2 * s * n)
        (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hs))
        (runLayers p 0 D ψ) := by
  induction s with
  | zero =>
    simp only [teleportedPrefix]
    rw [applyFramePrefix_congr p b (show 2 * 0 * n = 0 by simp) _ (Nat.zero_le _)]
    rfl
  | succ s ih =>
    have hs_lt : s < D := by omega
    simp only [teleportedPrefix]
    rw [← runLayers_step_left p s D hs_lt]
    have hnu_all : (fun i : Fin n => if i.val < n then nuOf b s hs_lt i else false) = nuOf b s hs_lt := by
      funext i; simp [i.isLt]
    have hmu_all : (fun i : Fin n => if i.val < n then muOf b s hs_lt i else false) = muOf b s hs_lt := by
      funext i; simp [i.isLt]
    have h1 : (2 * s) * n + n = (2 * s + 1) * n := by ring
    have h2 : (2 * s + 1) * n + n = 2 * (s + 1) * n := by ring
    have hb1 : (2 * s) * n + n ≤ 2 * D * n := by
      rw [h1]; exact Nat.mul_le_mul_right n (by omega)
    have hb2 : (2 * s + 1) * n + n ≤ 2 * D * n := by
      rw [h2]; exact Nat.mul_le_mul_right n (by omega)
    have step1 := push_nu_block p hcl b s hs_lt n (le_refl n) hb1
      (teleportedPrefix D p b s (by omega) ψ) (runLayers p 0 D ψ) (ih (by omega))
    rw [hnu_all] at step1
    have step1' : runLayers p s D (pauliZ (nuOf b s hs_lt) (teleportedPrefix D p b s (by omega) ψ)) =
        applyFramePrefix D p b ((2 * s + 1) * n) (by omega) (runLayers p 0 D ψ) :=
      step1.trans (applyFramePrefix_congr p b h1 hb1 (by omega) _)
    have step2 := push_mu_block p hcl b s hs_lt n (le_refl n) hb2
      (pauliZ (nuOf b s hs_lt) (teleportedPrefix D p b s (by omega) ψ))
      (runLayers p 0 D ψ) step1'
    rw [hmu_all] at step2
    exact step2.trans (applyFramePrefix_congr p b h2 hb2 _ _)

private theorem applyFramePrefix_eq {D n : ℕ} (p : Program (Fin n))
    (b : Fin (2 * D * n) → Bool) (m : ℕ) (hm : m ≤ 2 * D * n) (φ : Ket (Fin n)) :
    applyFramePrefix D p b m hm φ =
      ((∏ k : Fin (2 * D * n), if k.val < m ∧ b k then Complex.I ^ framePhase D p k else 1) *
       (∏ j : Fin (2 * D * n), ∏ k : Fin (2 * D * n),
          if j < k ∧ k.val < m then Slots.phase (b j && b k && frameComm D p j k) else 1)) •
      pauli (fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameU D p k r).toNat else 0))
            (fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameV D p k r).toNat else 0))
            φ := by
  induction m with
  | zero =>
    simp [applyFramePrefix, pauli_zero]
  | succ m ih =>
    let k₀ : Fin (2 * D * n) := ⟨m, hm⟩
    have hph_split :
        (∏ k : Fin (2 * D * n), if k.val < m + 1 ∧ b k then Complex.I ^ framePhase D p k else 1) =
        (if b k₀ then Complex.I ^ framePhase D p k₀ else 1) *
        (∏ k : Fin (2 * D * n), if k.val < m ∧ b k then Complex.I ^ framePhase D p k else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun k => if k.val < m ∧ b k then Complex.I ^ framePhase D p k else 1) (Finset.mem_univ k₀)]
      simp only [k₀, Nat.lt_succ_self, true_and, lt_self_iff_false, false_and, ite_false, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k.val ≠ m := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
      have hlt : (k.val < m + 1) ↔ (k.val < m) := by omega
      simp [hlt]
    have hcomm_split :
        (∏ j : Fin (2 * D * n), ∏ k : Fin (2 * D * n),
          if j < k ∧ k.val < m + 1 then Slots.phase (b j && b k && frameComm D p j k) else 1) =
        (∏ j : Fin (2 * D * n), if j.val < m then Slots.phase (b j && b k₀ && frameComm D p j k₀) else 1) *
        (∏ j : Fin (2 * D * n), ∏ k : Fin (2 * D * n),
          if j < k ∧ k.val < m then Slots.phase (b j && b k && frameComm D p j k) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun k => if j < k ∧ k.val < m then Slots.phase (b j && b k && frameComm D p j k) else 1) (Finset.mem_univ k₀)]
      simp only [k₀, Fin.lt_def, Nat.lt_succ_self, and_true, lt_self_iff_false, and_false, ite_false, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k.val ≠ m := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
      have hlt : (k.val < m + 1) ↔ (k.val < m) := by omega
      simp [hlt]
    have hU_step : ∀ r : Fin n,
        Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameU D p k r).toNat else 0) =
        xor (b k₀ && frameU D p k₀ r)
            (Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameU D p k r).toNat else 0)) := by
      intro r
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ (fun k => if k.val < m then (b k && frameU D p k r).toNat else 0) (Finset.mem_univ k₀)]
      simp only [k₀, Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, zero_add]
      have hrest : (∑ k ∈ Finset.univ.erase ⟨m, hm⟩, if k.val < m + 1 then (b k && frameU D p k r).toNat else 0) =
          ∑ k ∈ Finset.univ.erase ⟨m, hm⟩, if k.val < m then (b k && frameU D p k r).toNat else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ m := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
        simp [show (k.val < m + 1) ↔ (k.val < m) by omega]
      rw [hrest, Nat.bodd_add, bodd_toNat]
    have hV_step : ∀ r : Fin n,
        Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameV D p k r).toNat else 0) =
        xor (b k₀ && frameV D p k₀ r)
            (Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameV D p k r).toNat else 0)) := by
      intro r
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ (fun k => if k.val < m then (b k && frameV D p k r).toNat else 0) (Finset.mem_univ k₀)]
      simp only [k₀, Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, zero_add]
      have hrest : (∑ k ∈ Finset.univ.erase ⟨m, hm⟩, if k.val < m + 1 then (b k && frameV D p k r).toNat else 0) =
          ∑ k ∈ Finset.univ.erase ⟨m, hm⟩, if k.val < m then (b k && frameV D p k r).toNat else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ m := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
        simp [show (k.val < m + 1) ↔ (k.val < m) by omega]
      rw [hrest, Nat.bodd_add, bodd_toNat]
    change (if b k₀ then (Complex.I ^ framePhase D p k₀) •
        pauli (frameU D p k₀) (frameV D p k₀) (applyFramePrefix D p b m (Nat.le_of_succ_le hm) φ)
      else applyFramePrefix D p b m (Nat.le_of_succ_le hm) φ) = _
    rw [ih (Nat.le_of_succ_le hm)]
    by_cases hbit : b k₀ = true
    · simp only [hbit, ite_true, pauli_smul, pauli_comp, smul_smul]
      rw [hph_split, hcomm_split]
      simp only [hbit, ite_true, Bool.and_true]
      have hdot :
          Slots.phase (boolDot (frameV D p k₀)
            (fun r => Nat.bodd (∑ j : Fin (2 * D * n), if j.val < m then (b j && frameU D p j r).toNat else 0))) =
          ∏ j : Fin (2 * D * n), if j.val < m then Slots.phase (b j && frameComm D p j k₀) else 1 := by
        rw [phase_boolDot]
        have each_r : ∀ r : Fin n,
            Slots.phase (frameV D p k₀ r &&
              Nat.bodd (∑ j : Fin (2 * D * n), if j.val < m then (b j && frameU D p j r).toNat else 0)) =
            ∏ j : Fin (2 * D * n), if j.val < m then Slots.phase (b j && (frameV D p k₀ r && frameU D p j r)) else 1 := by
          intro r
          cases hv : frameV D p k₀ r
          · simp [Slots.phase]
          · simp only [Bool.true_and]
            have hsum_eq : (∑ j : Fin (2 * D * n), if j.val < m then (b j && frameU D p j r).toNat else 0) =
                ∑ j : Fin (2 * D * n), (decide (j.val < m) && (b j && frameU D p j r)).toNat := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j.val < m <;> simp [hj]
            rw [hsum_eq, phase_bodd_sum]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j.val < m <;> simp [hj, Slots.phase]
        simp_rw [each_r]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j.val < m
        · simp only [hj, ite_true, frameComm]
          cases hbj : b j
          · simp [Slots.phase]
          · simp [phase_boolDot]
        · simp [hj]
      rw [hdot]
      have hU_fn : (fun r => xor (frameU D p k₀ r)
          (Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameU D p k r).toNat else 0))) =
          fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameU D p k r).toNat else 0) := by
        funext r; rw [hU_step r, hbit, Bool.true_and]
      have hV_fn : (fun r => xor (frameV D p k₀ r)
          (Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameV D p k r).toNat else 0))) =
          fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameV D p k r).toNat else 0) := by
        funext r; rw [hV_step r, hbit, Bool.true_and]
      rw [hU_fn, hV_fn]
      congr 1; ring
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit, Bool.false_eq_true, ite_false]
      rw [hph_split, hcomm_split]
      simp only [hbit, Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_and, one_mul,
        Slots.phase, ite_self, Finset.prod_const_one]
      have hU_fn : (fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameU D p k r).toNat else 0)) =
          fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameU D p k r).toNat else 0) := by
        funext r; rw [hU_step r, hbit, Bool.false_and, Bool.false_xor]
      have hV_fn : (fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m then (b k && frameV D p k r).toNat else 0)) =
          fun r => Nat.bodd (∑ k : Fin (2 * D * n), if k.val < m + 1 then (b k && frameV D p k r).toNat else 0) := by
        funext r; rw [hV_step r, hbit, Bool.false_and, Bool.false_xor]
      rw [hU_fn, hV_fn]

/-- **Main algebraic decomposition theorem**: the `D`-stage teleported branch
for Bell measurement outcome `b : Fin (2 * D * n) → Bool` equals an explicit
linear-in-`b` phase `i^{∑ c_k b_k}`, an explicit quadratic sign
`(-1)^{∑_{j < k} b_j b_k ⟨v_k, u_j⟩}`, and the canonical Pauli
`Z^{U b} X^{V b}` applied to `run p ψ`. -/
theorem teleportedKet_eq {D n : ℕ} (p : Program (Fin n))
    (hp : p.length ≤ D) (hcl : CliffordProgram p)
    (b : Fin (2 * D * n) → Bool) (ψ : Ket (Fin n)) :
    teleportedKet D p b ψ =
      ((∏ k : Fin (2 * D * n), if b k then Complex.I ^ framePhase D p k else 1) *
       (∏ j : Fin (2 * D * n), ∏ k : Fin (2 * D * n),
          if j < k then Slots.phase (b j && b k && frameComm D p j k) else 1)) •
      pauli (totalFrameU D p b) (totalFrameV D p b) (run p ψ) := by
  have h1 := runLayers_teleportedPrefix p hcl b D (le_refl D) ψ
  rw [runLayers_self p D D (le_refl D), runLayers_zero_eq_run p D hp] at h1
  unfold teleportedKet
  rw [h1, applyFramePrefix_eq]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun k _ => by simp [k.isLt]
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => by simp [k.isLt]
  · congr 1
    · funext r; unfold totalFrameU boolDot
      congr 1; exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    · funext r; unfold totalFrameV boolDot
      congr 1; exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]

/-- Exact single-wire cancellation identity for `framePhase`:
`(-1)^{e_k ≥ 2} · i^{c_k % 2} · i^{c_k} = 1` where `e_k = (4 - c_k) % 4`. -/
theorem phase_inverse_cancel (c : ℕ) (hc : c < 4) (bit : Bool) :
    (if bit then Slots.phase (decide (2 ≤ (4 - c) % 4)) else 1) *
    (if bit && decide (c % 2 = 1) then Complex.I else 1) *
    (if bit then Complex.I ^ c else 1) = 1 := by
  cases bit
  · simp
  · have I3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring
    interval_cases c <;> simp [Slots.phase, Complex.I_sq, I3]

end

end DepthReduction.Uniform.CliffordFixedPauli
