module

public import DepthReductionCslib.QuantumCircuit
public import DepthReduction.Exact.FormulaBalancing
public import DepthReduction.Manuscript.ClassicalBounds
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses

/-! # Cslib Boolean Formula & `NC¹` Bridges

Connects `Cslib.Circuits` Boolean formulas and circuit complexity classes directly to
`DepthReduction`'s classical-consequence theorems and `Cslib.Quantum.Circuit.eval`:

1. **De Morgan formula bridge**:
   - `ofCslibFormula` pushes negations to the leaves of any
     `Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n`, preserving semantics
     (`eval_ofCslibFormula`) and bounding size (`size_ofCslibFormula_le`).
   - `cslib_formula_oracle_unconditional` gives an unconditional constant-depth
     (`≤ Manuscript.depthBound`) clean quantum XOR oracle on `Cslib.Quantum.Qubits (n + 1)`
     of width `≤ n + 2 ^ (C * (⌈log₂(F.size + 2)⌉ + 1)²)`.
   - `cslib_superpolynomial_formula_lower_bound` derives a superpolynomial De Morgan formula
     size lower bound directly over `Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature`
     from width lower bounds on `CslibClean` depth-`≤ Manuscript.depthBound` quantum XOR oracles.
2. **Bounded fan-in circuit & `NC¹` bridge**:
   - `stepLayer` levels any straight-line `Cslib.Circuits.Program Cslib.Circuits.Boolean.signature`
     into a uniform `Manuscript.Classical.BinaryLayer (Cslib.Circuits.Wire n g)` whose
     `C.depth`-fold iteration agrees exactly with `C.eval` (`evaluate_cslibCircuit`).
   - `cslib_circuit_oracle_sliced` compiles any single-output De Morgan circuit `C` into a
     clean `Cslib.Quantum` XOR oracle via `Manuscript.Classical.nc_sliced_polynomial`.
   - `cslib_nc1_quantum_oracle` proves that every language `L ∈ Cslib.Circuits.Boolean.NC 1`
     admits an exact clean `Cslib.Quantum` XOR oracle of **polynomial width** `O((n + 2)^E)`
     and **sublogarithmic depth** `O(√(log₂ n + 1))`. -/

@[expose] public section

namespace DepthReductionCslib

open DepthReduction Circuit Manuscript.Classical Exact.FormulaBarrier
open Cslib.Circuits
open scoped BigOperators

/-! ## Section 1: De Morgan Formula Bridge -/

/-- Translate any `Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n` into a negation-at-leaves
`DepthReduction.Exact.FormulaBarrier.Formula (Fin n)`, pushing an optional negation flag `neg` down
by De Morgan's laws. -/
def ofCslibFormula {n : ℕ} :
    Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n → Bool →
      Exact.FormulaBarrier.Formula (Fin n)
  | .input i, neg => .lit i neg
  | .gate op args, neg =>
    match op, args with
    | .const b, _ => .const (xor b neg)
    | .not, args => ofCslibFormula (args 0) (!neg)
    | .and, args =>
      if neg then .or (ofCslibFormula (args 0) true) (ofCslibFormula (args 1) true)
      else .and (ofCslibFormula (args 0) false) (ofCslibFormula (args 1) false)
    | .or, args =>
      if neg then .and (ofCslibFormula (args 0) true) (ofCslibFormula (args 1) true)
      else .or (ofCslibFormula (args 0) false) (ofCslibFormula (args 1) false)

/-- Semantic preservation of De Morgan negation pushing (`ofCslibFormula`). -/
theorem eval_ofCslibFormula {n : ℕ}
    (F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n)
    (neg : Bool) (x : Fin n → Bool) :
    (ofCslibFormula F neg).eval x = xor (F.eval Cslib.Circuits.Boolean.interpretation x) neg := by
  induction F generalizing neg with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => rfl
    | not =>
      simp only [ofCslibFormula, Cslib.Circuits.Formula.eval_gate,
        Cslib.Circuits.Boolean.interpretation, ih 0 (!neg)]
      cases (args 0).eval Cslib.Circuits.Boolean.interpretation x <;> cases neg <;> rfl
    | and =>
      cases neg <;>
      · simp only [ofCslibFormula, Bool.false_eq_true, ↓reduceIte, Exact.FormulaBarrier.Formula.eval,
          Cslib.Circuits.Formula.eval_gate, Cslib.Circuits.Boolean.interpretation, ih 0, ih 1]
        cases (args 0).eval Cslib.Circuits.Boolean.interpretation x <;>
        cases (args 1).eval Cslib.Circuits.Boolean.interpretation x <;> rfl
    | or =>
      cases neg <;>
      · simp only [ofCslibFormula, Bool.false_eq_true, ↓reduceIte, Exact.FormulaBarrier.Formula.eval,
          Cslib.Circuits.Formula.eval_gate, Cslib.Circuits.Boolean.interpretation, ih 0, ih 1]
        cases (args 0).eval Cslib.Circuits.Boolean.interpretation x <;>
        cases (args 1).eval Cslib.Circuits.Boolean.interpretation x <;> rfl

/-- Linear size bound for `ofCslibFormula`: pushing negations to the leaves adds no internal nodes
and counts input leaves, giving `(ofCslibFormula F neg).size ≤ 2 * F.size + 1`. -/
theorem size_ofCslibFormula_le {n : ℕ}
    (F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n) (neg : Bool) :
    (ofCslibFormula F neg).size ≤ 2 * F.size + 1 := by
  induction F generalizing neg with
  | input i => simp [ofCslibFormula, Exact.FormulaBarrier.Formula.size]
  | gate op args ih =>
    cases op with
    | const b => simp [ofCslibFormula, Exact.FormulaBarrier.Formula.size]
    | not =>
      have h0 := ih 0 (!neg)
      simp only [ofCslibFormula, Cslib.Circuits.Formula.size_gate, Fin.sum_univ_one]
      omega
    | and =>
      have h0 := ih 0 neg
      have h1 := ih 1 neg
      cases neg <;> simp only [ofCslibFormula, Bool.false_eq_true, ↓reduceIte,
        Exact.FormulaBarrier.Formula.size, Cslib.Circuits.Formula.size_gate, Fin.sum_univ_two] <;>
        omega
    | or =>
      have h0 := ih 0 neg
      have h1 := ih 1 neg
      cases neg <;> simp only [ofCslibFormula, Bool.false_eq_true, ↓reduceIte,
        Exact.FormulaBarrier.Formula.size, Cslib.Circuits.Formula.size_gate, Fin.sum_univ_two] <;>
        omega

private def unitFinOneEquiv : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv k := Subsingleton.elim 0 k

private def finUnitEquiv (n : ℕ) : (Fin n ⊕ Unit) ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) unitFinOneEquiv).trans finSumFinEquiv

/-- **Unconditional Formula-to-Constant-Depth Quantum XOR Oracle over `Cslib`**:
every `Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n` has an exact clean quantum XOR
oracle (evaluated via `Cslib.Quantum.Circuit.eval ∘ programToCslib`) of depth
`≤ Manuscript.depthBound` and total width `≤ n + 2 ^ (C * (⌈log₂(F.size + 2)⌉ + 1)²)`. -/
theorem cslib_formula_oracle_unconditional :
    ∃ C : ℕ, ∀ {n : ℕ} (F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n),
      ∃ (a : ℕ) (q : DepthReduction.Circuit.Program (Fin (n + 1 + a))),
        CslibClean (n + 1) a (programToCslib q)
          (xorOracleUnitary (F.eval Cslib.Circuits.Boolean.interpretation)) ∧
        depth q ≤ Manuscript.depthBound ∧
        n + 1 + a ≤ n + 2 ^ (C * (Nat.clog 2 (F.size + 2) + 1) ^ 2) := by
  obtain ⟨C₀, hbuild⟩ := formula_oracle_unconditional
  refine ⟨4 * C₀, fun {n} F => ?_⟩
  obtain ⟨R, p₀, hclean, hdep, hwidth⟩ := hbuild (ofCslibFormula F false)
  let a := Fintype.card R.Wire
  let eL := finUnitEquiv n
  let e : ((Fin n ⊕ Unit) ⊕ R.Wire) ≃ Fin (n + 1 + a) :=
    (Equiv.sumCongr eL (Fintype.equivFin R.Wire)).trans finSumFinEquiv
  let q : DepthReduction.Circuit.Program (Fin (n + 1 + a)) :=
    p₀.map (Layer.rename e.toEmbedding)
  have hTU (ψ : Cslib.Quantum.Qubits (n + 1)) :
      relabel eL ((relabel eL.symm ψ.ofLp) ∘
        xorWrite (fun x (_ : Unit) => (ofCslibFormula F false).eval x)) =
      (xorOracleUnitary (F.eval Cslib.Circuits.Boolean.interpretation) ψ).ofLp := by
    rw [xorOracleUnitary, xorOracleMultiUnitary, unitaryEquiv_ofInvolutive_apply]
    funext z
    simp only [relabel, Function.comp_apply]
    apply congrArg ψ.ofLp
    funext i
    simp only [Function.comp_apply, xorOracleMultiMap]
    cases hi : finSumFinEquiv.symm i with
    | inl j =>
      dsimp only
      have hi' : Fin.castAdd 1 j = i := by
        have := congrArg finSumFinEquiv hi
        simpa [finSumFinEquiv_apply_left] using this.symm
      have hsym : eL.symm i = .inl j := by
        apply eL.injective
        rw [Equiv.apply_symm_apply]
        simpa [eL, finUnitEquiv, finSumFinEquiv_apply_left] using hi'.symm
      rw [hsym]
      simp only [xorWrite, Sum.elim_inl, Function.comp_apply]
      have h1 : eL (.inl j) = Fin.castAdd 1 j := by
        simp [eL, finUnitEquiv, finSumFinEquiv_apply_left]
      rw [h1]
    | inr k =>
      dsimp only
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hi' : Fin.natAdd n (0 : Fin 1) = i := by
        have := congrArg finSumFinEquiv hi
        simpa [finSumFinEquiv_apply_right] using this.symm
      have hsym : eL.symm i = .inr () := by
        apply eL.injective
        rw [Equiv.apply_symm_apply]
        simpa [eL, finUnitEquiv, unitFinOneEquiv, finSumFinEquiv_apply_right] using hi'.symm
      rw [hsym]
      simp only [xorWrite, Sum.elim_inr, Function.comp_apply, eval_ofCslibFormula, Bool.xor_false]
      have h1 : eL (.inr ()) = Fin.natAdd n (0 : Fin 1) := by
        simp [eL, finUnitEquiv, unitFinOneEquiv, finSumFinEquiv_apply_right]
      rw [h1]
      congr 2
  refine ⟨a, q, cslibClean_of_clean_equiv eL hclean hTU, by simpa [q, depth] using hdep, ?_⟩
  have hcard : n + 1 + a = Fintype.card ((Fin n ⊕ Unit) ⊕ R.Wire) := by
    simp [a, Fintype.card_sum, Fintype.card_fin]
  rw [hcard]
  refine hwidth.trans ?_
  simp only [Fintype.card_fin]
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by decide)
  have hsz : (ofCslibFormula F false).size + 2 ≤ 2 * (F.size + 2) := by
    have := size_ofCslibFormula_le F false
    omega
  have hclog : Nat.clog 2 ((ofCslibFormula F false).size + 2) ≤ Nat.clog 2 (F.size + 2) + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_succ, Nat.mul_comm _ 2]
    exact hsz.trans (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) (F.size + 2)))
  have hlin : Nat.clog 2 ((ofCslibFormula F false).size + 2) + 1 ≤
      2 * (Nat.clog 2 (F.size + 2) + 1) := by omega
  calc
    C₀ * (Nat.clog 2 ((ofCslibFormula F false).size + 2) + 1) ^ 2
      ≤ C₀ * (2 * (Nat.clog 2 (F.size + 2) + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin 2)
    _ = 4 * C₀ * (Nat.clog 2 (F.size + 2) + 1) ^ 2 := by ring

private theorem poly_formula_width_bound (n L k C : ℕ) (hL : L ≤ (n + 2) ^ k) :
    n + 2 ^ (C * (Nat.clog 2 (L + 2) + 1) ^ 2) ≤
      2 ^ ((C * (k + 3) ^ 2 + 2) * (Nat.clog 2 (n + 2) + 1) ^ 2) := by
  let d := Nat.clog 2 (n + 2)
  let B := d + 1
  have two : 2 ≤ n + 2 := by omega
  have hp : n + 2 ≤ 2 ^ d := Nat.le_pow_clog (by decide) (n + 2)
  have hL2 : L + 2 ≤ (n + 2) ^ (k + 2) := by
    have hpos : 0 < (n + 2) ^ k := by positivity
    have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left two 2
    rw [pow_add]
    exact (show L + 2 ≤ (n + 2) ^ k * 4 by omega).trans (Nat.mul_le_mul_left _ h4)
  have hlog : Nat.clog 2 (L + 2) ≤ (k + 2) * d := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [Nat.mul_comm (k + 2), pow_mul]
    exact hL2.trans (Nat.pow_le_pow_left hp _)
  have hB : Nat.clog 2 (L + 2) + 1 ≤ (k + 3) * B := by
    change _ ≤ (k + 3) * (d + 1)
    rw [Nat.mul_add, Nat.add_mul (k + 2) 1, Nat.one_mul, Nat.mul_one]
    omega
  let K := C * (k + 3) ^ 2
  have hle : C * (Nat.clog 2 (L + 2) + 1) ^ 2 ≤ K * B ^ 2 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 2)).trans_eq (by rw [mul_pow, ← Nat.mul_assoc])
  have dsmall : d ≤ (K + 1) * B ^ 2 := by
    have p : d ≤ B ^ 2 := (Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_self _)
    exact p.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have p1 : n ≤ 2 ^ ((K + 1) * B ^ 2) :=
    (Nat.le_add_right n 2).trans (hp.trans (Nat.pow_le_pow_right (by decide) dsmall))
  have p2 : 2 ^ (C * (Nat.clog 2 (L + 2) + 1) ^ 2) ≤ 2 ^ ((K + 1) * B ^ 2) :=
    Nat.pow_le_pow_right (by decide) (hle.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  calc
    n + 2 ^ (C * (Nat.clog 2 (L + 2) + 1) ^ 2)
      ≤ 2 ^ ((K + 1) * B ^ 2) + 2 ^ ((K + 1) * B ^ 2) := Nat.add_le_add p1 p2
    _ = 2 ^ ((K + 1) * B ^ 2 + 1) := by rw [pow_succ (2 : ℕ), Nat.mul_two]
    _ ≤ 2 ^ ((K + 2) * B ^ 2) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [show K + 2 = (K + 1) + 1 by omega, Nat.add_mul (K + 1) 1, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos _)) _

/-- **Superpolynomial De Morgan Formula Lower Bound Barrier over `Cslib`**:
if a Boolean function family `f` requires super-quasipolynomial width for clean depth-`≤ depthBound`
quantum XOR oracles (evaluated via `Cslib.Quantum.Circuit.eval ∘ programToCslib`), then `f` has
no polynomial-size De Morgan formula family in `Cslib.Circuits.Formula`. -/
theorem cslib_superpolynomial_formula_lower_bound
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (wide : ∀ C n₀ : ℕ, ∃ n ≥ n₀,
      ∀ (a : ℕ) (q : DepthReduction.Circuit.Program (Fin (n + 1 + a))),
        CslibClean (n + 1) a (programToCslib q) (xorOracleUnitary (f n)) →
        depth q ≤ Manuscript.depthBound →
        2 ^ (C * (Nat.clog 2 (n + 2) + 1) ^ 2) < n + 1 + a) :
    ∀ k n₀ : ℕ, ∃ n ≥ n₀,
      ∀ F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n,
        F.Computes Cslib.Circuits.Boolean.interpretation (f n) → (n + 2) ^ k < F.size := by
  obtain ⟨C, hbuild⟩ := cslib_formula_oracle_unconditional
  intro k n₀
  obtain ⟨n, hn, hbig⟩ := wide (C * (k + 3) ^ 2 + 2) n₀
  refine ⟨n, hn, fun F hcomp => ?_⟩
  apply lt_of_not_ge
  intro hsz
  obtain ⟨a, q, hcl, hdep, hw⟩ := hbuild F
  have hfeq : F.eval Cslib.Circuits.Boolean.interpretation = f n := funext hcomp
  rw [hfeq] at hcl
  have hsmall := hw.trans (poly_formula_width_bound n F.size k C hsz)
  exact (not_lt_of_ge hsmall) (hbig a q hcl hdep)

/-! ## Section 2: Leveling `Cslib.Circuits.Circuit` & `Cslib.Circuits.Boolean.NC 1` Bridge -/

/-- Every internal gate of a straight-line program has strictly positive depth. -/
theorem depths_pos {σ : Signature} {n g : ℕ} (p : Cslib.Circuits.Program σ n g) (j : Fin g) :
    0 < p.depths j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Cslib.Circuits.Program.depths_gate_last]
      exact Cslib.Circuits.Line.depth_pos line p.wireDepths
    · rw [Cslib.Circuits.Program.depths_gate_castSucc]
      exact ih j'

/-- Every argument wire of a widened program line `p.lines j` has depth strictly smaller than
the gate's own depth `p.depths j`. -/
theorem wireDepths_lines_lt {σ : Signature} {n g : ℕ} (p : Cslib.Circuits.Program σ n g)
    (j : Fin g) (arg : Fin (σ.Arity (p.lines j).op)) :
    p.wireDepths ((p.lines j).wires arg) < p.depths j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    revert arg
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro arg
      have hline : (p.gate line).lines (Fin.last g) = line.mapWires Wire.Renaming.castSucc :=
        Cslib.Circuits.Program.lines_gate_last p line
      have hdep : (p.gate line).depths (Fin.last g) = line.depth p.wireDepths :=
        Cslib.Circuits.Program.depths_gate_last p line
      rw [hdep]
      revert arg
      rw [hline]
      intro arg
      change (p.gate line).wireDepths (line.wires arg).castSucc < line.depth p.wireDepths
      rw [Cslib.Circuits.Program.wireDepths_gate_castSucc]
      have hpos : 0 < line.depth p.wireDepths := Cslib.Circuits.Line.depth_pos line p.wireDepths
      have hle : line.depth p.wireDepths ≤ (line.depth p.wireDepths - 1) + 1 := by omega
      have harg := (Cslib.Circuits.Line.depth_le_add_one_iff line p.wireDepths).mp hle arg
      omega
    · intro arg
      have hline : (p.gate line).lines j'.castSucc = (p.lines j').mapWires Wire.Renaming.castSucc :=
        Cslib.Circuits.Program.lines_gate_castSucc p line j'
      have hdep : (p.gate line).depths j'.castSucc = p.depths j' :=
        Cslib.Circuits.Program.depths_gate_castSucc p line j'
      rw [hdep]
      revert arg
      rw [hline]
      intro arg
      change (p.gate line).wireDepths ((p.lines j').wires arg).castSucc < p.depths j'
      rw [Cslib.Circuits.Program.wireDepths_gate_castSucc]
      exact ih j' arg

/-- One uniform fan-in-two step layer on `Cslib.Circuits.Wire n g` for a De Morgan straight-line
program `p`: input wires are preserved, and each gate wire recomputes its widened line from the
previous layer's wire values. -/
def stepLayer {n g : ℕ} (p : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature n g) :
    BinaryLayer (Wire n g) where
  left
    | .input i => .input i
    | .gate j =>
      match p.lines j with
      | ⟨.const _, _⟩ => .gate j
      | ⟨.not, ws⟩ => ws 0
      | ⟨.and, ws⟩ => ws 0
      | ⟨.or, ws⟩ => ws 0
  right
    | .input i => .input i
    | .gate j =>
      match p.lines j with
      | ⟨.const _, _⟩ => .gate j
      | ⟨.not, ws⟩ => ws 0
      | ⟨.and, ws⟩ => ws 1
      | ⟨.or, ws⟩ => ws 1
  table
    | .input _, a, _ => a
    | .gate j, a, b =>
      match (p.lines j).op with
      | .const c => c
      | .not => !a
      | .and => a && b
      | .or => a || b

private theorem stepLayer_apply_gate {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature n g)
    (s : Wire n g → Bool) (x : Fin n → Bool) (j : Fin g)
    (hargs : ∀ arg : Fin (Cslib.Circuits.Boolean.signature.Arity (p.lines j).op),
      s ((p.lines j).wires arg) = p.trace Cslib.Circuits.Boolean.interpretation x ((p.lines j).wires arg)) :
    (stepLayer p).apply s (.gate j) = p.eval Cslib.Circuits.Boolean.interpretation x j := by
  rw [← p.lines_eval Cslib.Circuits.Boolean.interpretation x j]
  unfold BinaryLayer.apply stepLayer
  dsimp only
  revert hargs
  generalize p.lines j = l
  intro hargs
  rcases l with ⟨op, ws⟩
  cases op with
  | const c =>
    rfl
  | not =>
    simp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Boolean.interpretation,
      Function.comp_apply]
    exact congrArg Bool.not (hargs 0)
  | and =>
    simp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Boolean.interpretation,
      Function.comp_apply]
    exact congrArg₂ Bool.and (hargs 0) (hargs 1)
  | or =>
    simp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Boolean.interpretation,
      Function.comp_apply]
    exact congrArg₂ Bool.or (hargs 0) (hargs 1)

/-- Iterating `stepLayer p` for `k` clocks computes `p.trace` exactly on every wire of depth `≤ k`. -/
theorem evaluate_replicate_stepLayer {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature n g)
    (k : ℕ) (x : Fin n → Bool) (w : Wire n g) (hw : p.wireDepths w ≤ k) :
    evaluate (List.replicate k (stepLayer p)) (Wire.elim x (fun _ => false)) w =
      p.trace Cslib.Circuits.Boolean.interpretation x w := by
  induction k generalizing w with
  | zero =>
    cases w with
    | input i => rfl
    | gate j =>
      have hpos := depths_pos p j
      simp only [Cslib.Circuits.Program.wireDepths_gateWire] at hw
      omega
  | succ k ih =>
    rw [List.replicate_succ, evaluate, Function.comp_apply]
    cases w with
    | input i =>
      change evaluate (List.replicate k (stepLayer p)) (Wire.elim x (fun _ => false)) (.input i) = x i
      exact ih (.input i) (Nat.zero_le k)
    | gate j =>
      rw [Cslib.Circuits.Program.trace_gateWire, Cslib.Circuits.Program.gateFunction_apply]
      apply stepLayer_apply_gate p _ x j
      intro arg
      apply ih ((p.lines j).wires arg)
      have hlt := wireDepths_lines_lt p j arg
      simp only [Cslib.Circuits.Program.wireDepths_gateWire] at hw
      omega

/-- Exact leveling of any single-output De Morgan circuit `C` into `C.depth` binary layers. -/
theorem evaluate_cslibCircuit {n : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) (x : Fin n → Bool) :
    networkOutput (List.replicate C.depth (stepLayer C.program)) C.outputs
      (Wire.elim x (fun _ => false)) 0 =
      C.eval Cslib.Circuits.Boolean.interpretation x 0 := by
  unfold networkOutput
  rw [Function.comp_apply]
  exact evaluate_replicate_stepLayer C.program C.depth x (C.outputs 0) (C.outputDepths_le_depth 0)

/-- Reindex `((Wire n g ⊕ Fin 1) ⊕ R.Wire) ≃ Fin (n + 1 + (g + card R.Wire))` placing inputs on
`0 .. n - 1`, the output target on `n`, internal gate wires on `n + 1 .. n + g`, and circuit
ancillas on the remaining coordinates. -/
private noncomputable def wireCircuitEquiv (n g : ℕ) (R : Paper.Composition.Register) :
    ((Wire n g ⊕ Fin 1) ⊕ R.Wire) ≃ Fin (n + 1 + (g + Fintype.card R.Wire)) :=
  let e1 : ((Wire n g ⊕ Fin 1) ⊕ R.Wire) ≃ (((Fin n ⊕ Fin g) ⊕ Fin 1) ⊕ Fin (Fintype.card R.Wire)) :=
    Equiv.sumCongr (Equiv.sumCongr (Wire.equiv n g) (Equiv.refl (Fin 1))) (Fintype.equivFin R.Wire)
  let e2 : (((Fin n ⊕ Fin g) ⊕ Fin 1) ⊕ Fin (Fintype.card R.Wire)) ≃
      ((Fin n ⊕ Fin 1) ⊕ (Fin g ⊕ Fin (Fintype.card R.Wire))) :=
    { toFun
        | .inl (.inl (.inl i)) => .inl (.inl i)
        | .inl (.inl (.inr j)) => .inr (.inl j)
        | .inl (.inr k) => .inl (.inr k)
        | .inr w => .inr (.inr w)
      invFun
        | .inl (.inl i) => .inl (.inl (.inl i))
        | .inl (.inr k) => .inl (.inr k)
        | .inr (.inl j) => .inl (.inl (.inr j))
        | .inr (.inr w) => .inr w
      left_inv := by rintro (((i | j) | k) | w) <;> rfl
      right_inv := by rintro ((i | k) | (j | w)) <;> rfl }
  let e3 : ((Fin n ⊕ Fin 1) ⊕ (Fin g ⊕ Fin (Fintype.card R.Wire))) ≃
      Fin (n + 1 + (g + Fintype.card R.Wire)) :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- **Sliced Quantum XOR Oracle for Any Single-Output De Morgan Circuit `C`**:
compiles `C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1` directly into a clean
`Cslib.Quantum` XOR oracle via `Manuscript.Classical.nc_sliced_polynomial`, treating internal gate
wires as clean `|0⟩` ancillas. -/
theorem cslib_circuit_oracle_sliced {n : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    let N := n + C.size + 3
    let b := N.log2.sqrt
    let r := C.depth ⌈/⌉ b
    ∃ (a : ℕ) (q : DepthReduction.Circuit.Program (Fin (n + 1 + a))),
      CslibClean (n + 1) a (programToCslib q)
        (xorOracleUnitary (fun x => C.eval Cslib.Circuits.Boolean.interpretation x 0)) ∧
      depth q ≤ 2 * r * (Manuscript.depthBound + 2) + 1 ∧
      n + 1 + a ≤
        (1 + Manuscript.Assembly.widthConstant * 663 ^ 8) *
          (N + C.depth) ^ (25 + Manuscript.Assembly.ordinaryExponent * 221 ^ 2) := by
  intro N b r
  let ls := List.replicate C.depth (stepLayer C.program)
  obtain ⟨R, p₀, ⟨ζ, hζ, hclean⟩, hdep, hwidth⟩ := nc_sliced_polynomial ls C.outputs
  have hN : Fintype.card (Wire n C.size) + Fintype.card (Fin 1) + 2 = N := by
    simp [N, Wire.card]
  have hlen : ls.length = C.depth := List.length_replicate
  let a := C.size + Fintype.card R.Wire
  let e := wireCircuitEquiv n C.size R
  let q : DepthReduction.Circuit.Program (Fin (n + 1 + a)) :=
    p₀.map (Layer.rename e.toEmbedding)
  -- Helper: embed `χ : Qubits (n + 1)` onto `Wire n C.size ⊕ Fin 1` with internal gate wires zeroed.
  let padGate (χ : Cslib.Quantum.Qubits (n + 1)) : Ket (Wire n C.size ⊕ Fin 1) :=
    fun y =>
      if ∀ j : Fin C.size, y (.inl (.gate j)) = false then
        χ.ofLp (fun k =>
          match finSumFinEquiv.symm k with
          | .inl i => y (.inl (.input i))
          | .inr u => y (.inr u))
      else 0
  have hrelabel_gen (χ : Cslib.Quantum.Qubits (n + 1)) :
      (cleanEmbed (n + 1) a χ).ofLp = relabel e (cleanInput (padGate χ)) := by
    funext x
    simp only [cleanEmbed, relabel, cleanInput, padGate, Function.comp_apply]
    have hanc_iff :
        (∀ t : Fin a, x (Fin.natAdd (n + 1) t) = false) ↔
        ((∀ w : R.Wire, x (e (.inr w)) = false) ∧
         (∀ j : Fin C.size, x (e (.inl (.inl (.gate j)))) = false)) := by
      constructor
      · intro h
        refine ⟨fun w => ?_, fun j => ?_⟩
        · have he : e (.inr w) = Fin.natAdd (n + 1) (Fin.natAdd C.size (Fintype.equivFin R.Wire w)) := by
            simp [e, wireCircuitEquiv, finSumFinEquiv_apply_right]
          rw [he]; exact h _
        · have he : e (.inl (.inl (.gate j))) = Fin.natAdd (n + 1) (Fin.castAdd (Fintype.card R.Wire) j) := by
            simp [e, wireCircuitEquiv, Wire.equiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          rw [he]; exact h _
      · rintro ⟨hR, hG⟩ t
        rcases hsplit : finSumFinEquiv.symm t with j | w
        · have ht : t = Fin.castAdd (Fintype.card R.Wire) j := by
            have := congrArg finSumFinEquiv hsplit
            simpa [finSumFinEquiv_apply_left] using this
          have he : e (.inl (.inl (.gate j))) = Fin.natAdd (n + 1) t := by
            rw [ht]; simp [e, wireCircuitEquiv, Wire.equiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          rw [← he]; exact hG j
        · have ht : t = Fin.natAdd C.size w := by
            have := congrArg finSumFinEquiv hsplit
            simpa [finSumFinEquiv_apply_right] using this
          have he : e (.inr ((Fintype.equivFin R.Wire).symm w)) = Fin.natAdd (n + 1) t := by
            rw [ht]; simp [e, wireCircuitEquiv, finSumFinEquiv_apply_right]
          rw [← he]; exact hR _
    by_cases hanc : ∀ t : Fin a, x (Fin.natAdd (n + 1) t) = false
    · obtain ⟨hR, hG⟩ := hanc_iff.mp hanc
      rw [ite_eq_left hanc, ite_eq_left hR, ite_eq_left hG]
      apply congrArg χ.ofLp
      funext k
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        dsimp only
        have hk' : k = Fin.castAdd 1 i := by
          have := congrArg finSumFinEquiv hk
          simpa [finSumFinEquiv_apply_left] using this
        have he : e (.inl (.inl (.input i))) = Fin.castAdd a k := by
          rw [hk']
          apply Fin.ext
          simp [e, wireCircuitEquiv, Wire.equiv, finSumFinEquiv_apply_left]
        rw [he]
      | inr u =>
        dsimp only
        have hk' : k = Fin.natAdd n u := by
          have := congrArg finSumFinEquiv hk
          simpa [finSumFinEquiv_apply_right] using this
        have he : e (.inl (.inr u)) = Fin.castAdd a k := by
          rw [hk']
          apply Fin.ext
          simp [e, wireCircuitEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [he]
    · rw [ite_eq_right hanc]
      by_cases hR : ∀ w : R.Wire, x (e (.inr w)) = false
      · rw [ite_eq_left hR]
        have hnotG : ¬ ∀ j : Fin C.size, x (e (.inl (.inl (.gate j)))) = false :=
          fun hG => hanc (hanc_iff.mpr ⟨hR, hG⟩)
        rw [ite_eq_right hnotG]
      · rw [ite_eq_right hR]
  have hwrite (ψ : Cslib.Quantum.Qubits (n + 1)) :
      (padGate ψ) ∘ Exact.ThresholdLayer.writeMove (networkOutput ls C.outputs) =
        padGate (xorOracleUnitary (fun x => C.eval Cslib.Circuits.Boolean.interpretation x 0) ψ) := by
    funext y
    simp only [Function.comp_apply, padGate,
      xorOracleUnitary, xorOracleMultiUnitary, unitaryEquiv_ofInvolutive_apply]
    have hgate_eq (j : Fin C.size) :
        Exact.ThresholdLayer.writeMove (networkOutput ls C.outputs) y (.inl (.gate j)) =
          y (.inl (.gate j)) := rfl
    have hG_iff :
        (∀ j : Fin C.size,
          Exact.ThresholdLayer.writeMove (networkOutput ls C.outputs) y (.inl (.gate j)) = false) ↔
        (∀ j : Fin C.size, y (.inl (.gate j)) = false) := by
      simp_rw [hgate_eq]
    by_cases hG : ∀ j : Fin C.size, y (.inl (.gate j)) = false
    · rw [ite_eq_left (hG_iff.mpr hG), ite_eq_left hG]
      apply congrArg ψ.ofLp
      funext k
      simp only [xorOracleMultiMap]
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        dsimp only
        have hsym : finSumFinEquiv.symm (Fin.castAdd 1 i) = .inl i := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
        rw [hsym]
        rfl
      | inr u =>
        dsimp only
        have hu0 : u = 0 := Subsingleton.elim u 0
        subst hu0
        have hsym : finSumFinEquiv.symm (Fin.natAdd n (0 : Fin 1)) = .inr 0 := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        rw [hsym]
        dsimp only [Exact.ThresholdLayer.writeMove, Sum.elim_inr]
        congr 1
        have hy_eq : (y ∘ Sum.inl) = Wire.elim (fun i => y (.inl (.input i))) (fun _ => false) := by
          funext w
          cases w with
          | input i => rfl
          | gate j => exact hG j
        have hleft : (fun i : Fin n =>
            match finSumFinEquiv.symm (Fin.castAdd 1 i) with
            | .inl i' => y (.inl (.input i'))
            | .inr u' => y (.inr u')) = fun i => y (.inl (.input i)) := by
          funext i
          have hsym' : finSumFinEquiv.symm (Fin.castAdd 1 i) = .inl i := by
            apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
          rw [hsym']
        rw [hy_eq, hleft]
        exact evaluate_cslibCircuit C (fun i => y (.inl (.input i)))
    · rw [ite_eq_right (fun h => hG (hG_iff.mp h)), ite_eq_right hG]
  refine ⟨a, q, ⟨ζ, hζ, fun ψ => ?_⟩, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [eval_programToCslib, hrelabel_gen ψ, run_rename_equiv, hclean (padGate ψ)]
    dsimp only
    rw [hwrite ψ]
    funext x
    rw [WithLp.ofLp_smul, Pi.smul_apply, hrelabel_gen]
    rfl
  · simpa [q, depth, hN, hlen, b, r] using hdep
  · have hcard : n + 1 + a = Fintype.card ((Wire n C.size ⊕ Fin 1) ⊕ R.Wire) := by
      simp [a, Fintype.card_sum, Wire.card]; omega
    rw [hcard]
    simpa [hN, hlen] using hwidth

/-- **`NC¹` Quantum XOR Oracle over `Cslib`**:
every language `L ∈ Cslib.Circuits.Boolean.NC 1` has an exact clean quantum XOR oracle family
(evaluated via `Cslib.Quantum.Circuit.eval ∘ programToCslib`) of **polynomial width**
`≤ K * (n + 2)^E` and **sublogarithmic depth** `O(√(log₂ n + 1))`. -/
theorem cslib_nc1_quantum_oracle {L : Language Bool}
    (hL : L ∈ Cslib.Circuits.Boolean.NC 1) :
    ∃ H K E : ℕ, ∀ n : ℕ,
      ∃ (a : ℕ) (q : DepthReduction.Circuit.Program (Fin (n + 1 + a))),
        CslibClean (n + 1) a (programToCslib q) (xorOracleUnitary (L.slice n)) ∧
        depth q ≤ H * (Nat.log 2 n + 1).sqrt ∧
        n + 1 + a ≤ K * (n + 2) ^ E := by
  obtain ⟨c, s, hs, hC⟩ := hL
  obtain ⟨c_s, d_s, hs_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  let E₀ := 25 + Manuscript.Assembly.ordinaryExponent * 221 ^ 2
  let W₀ := 1 + Manuscript.Assembly.widthConstant * 663 ^ 8
  let H := 16 * c * (Manuscript.depthBound + 2) + 1
  let K := W₀ * (2 * c_s + 4) ^ E₀
  let E := (d_s + 1) * E₀
  refine ⟨H, K, E, fun n => ?_⟩
  obtain ⟨C, hcomp, hCd, hCs⟩ := hC n
  obtain ⟨a, q, hcl, hdep, hw⟩ := cslib_circuit_oracle_sliced C
  have hslice : (fun x => C.eval Cslib.Circuits.Boolean.interpretation x 0) = L.slice n := by
    funext x
    exact congrFun (hcomp x) 0
  rw [hslice] at hcl
  refine ⟨a, q, hcl, ?_, ?_⟩
  · -- Depth bound: `r = C.depth ⌈/⌉ (n + C.size + 3).log2.sqrt ≤ 8 * c * (Nat.log 2 n + 1).sqrt`.
    let N := n + C.size + 3
    let b := N.log2.sqrt
    have hN2 : 2 ≤ N := by dsimp [N]; omega
    have hNlog_pos : 0 < N.log2 := (Nat.le_log2 (by omega)).2 hN2
    have hb_pos : 0 < b := Nat.sqrt_pos.2 hNlog_pos
    have hsqrt_pos : 1 ≤ (Nat.log 2 n + 1).sqrt := Nat.sqrt_pos.2 (Nat.succ_pos _)
    have hCd' : C.depth ≤ c * (Nat.log 2 n + 1) := by simpa only [pow_one] using hCd
    have hr_le : C.depth ⌈/⌉ b ≤ 8 * c * (Nat.log 2 n + 1).sqrt := by
      apply (ceilDiv_le_iff_le_mul hb_pos).2
      by_cases hn2 : n < 2
      · have hlog0 : Nat.log 2 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hn2)
        rw [hlog0] at hCd' ⊢
        have hsq1 : (0 + 1).sqrt = 1 := by decide
        rw [hsq1]
        have h1 : 1 ≤ b * 8 := by omega
        calc
          C.depth ≤ c * (0 + 1) := hCd'
          _ = c * 1 := by ring
          _ ≤ c * (b * 8) := Nat.mul_le_mul_left c h1
          _ ≤ b * (8 * c * 1) := by exact (by ring : c * (b * 8) = b * (8 * c * 1)).le
      · have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) (by omega)
        have hlog_le : Nat.log 2 n ≤ N.log2 := by
          rw [Nat.log2_eq_log_two]
          exact Nat.log_mono_right (by dsimp [N]; omega)
        have hsqrt_le_b : (Nat.log 2 n).sqrt ≤ b := Nat.sqrt_le_sqrt hlog_le
        have hsqrt_le_succ : (Nat.log 2 n).sqrt ≤ (Nat.log 2 n + 1).sqrt :=
          Nat.sqrt_le_sqrt (Nat.le_succ _)
        have hms_pos : 1 ≤ (Nat.log 2 n).sqrt := Nat.sqrt_pos.2 hlog_pos
        have hlt : Nat.log 2 n < ((Nat.log 2 n).sqrt + 1) ^ 2 := by
          rw [pow_two]
          exact Nat.lt_succ_sqrt _
        have hsq : Nat.log 2 n ≤ 4 * (Nat.log 2 n).sqrt * (Nat.log 2 n).sqrt := by
          have h2 : (Nat.log 2 n).sqrt + 1 ≤ 2 * (Nat.log 2 n).sqrt := by omega
          have h3 : ((Nat.log 2 n).sqrt + 1) ^ 2 ≤ (2 * (Nat.log 2 n).sqrt) ^ 2 :=
            Nat.pow_le_pow_left h2 2
          have h4 : (2 * (Nat.log 2 n).sqrt) ^ 2 = 4 * (Nat.log 2 n).sqrt * (Nat.log 2 n).sqrt := by ring
          omega
        calc
          C.depth ≤ c * (Nat.log 2 n + 1) := hCd'
          _ ≤ c * (2 * Nat.log 2 n) := Nat.mul_le_mul_left c (by omega)
          _ ≤ c * (2 * (4 * (Nat.log 2 n).sqrt * (Nat.log 2 n).sqrt)) :=
            Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 hsq)
          _ = (Nat.log 2 n).sqrt * (8 * c * (Nat.log 2 n).sqrt) := by ring
          _ ≤ b * (8 * c * (Nat.log 2 n + 1).sqrt) :=
            Nat.mul_le_mul hsqrt_le_b (Nat.mul_le_mul_left (8 * c) hsqrt_le_succ)
    calc
      depth q ≤ 2 * (C.depth ⌈/⌉ b) * (Manuscript.depthBound + 2) + 1 := hdep
      _ ≤ 2 * (8 * c * (Nat.log 2 n + 1).sqrt) * (Manuscript.depthBound + 2) +
            1 * (Nat.log 2 n + 1).sqrt :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr_le)) (by omega)
      _ = H * (Nat.log 2 n + 1).sqrt := by dsimp only [H]; ring
  · -- Width bound: `n + C.size + 3 + C.depth ≤ (2 * c_s + 4) * (n + 2) ^ (d_s + 1)`.
    have hdepth_le : C.depth ≤ C.size := C.depth_le_size
    have hCs_poly : C.size ≤ c_s * (n + 2) ^ d_s :=
      (hCs.trans (hs_le n)).trans (Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left (by omega) d_s))
    have hpow_ge : 1 ≤ (n + 2) ^ d_s := Nat.pow_pos (by omega)
    have hpow_le : (n + 2) ^ d_s ≤ (n + 2) ^ (d_s + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d_s)
    have hbase : n + 2 ≤ (n + 2) ^ (d_s + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n + 2) (Nat.succ_pos d_s)
    have hsum : n + C.size + 3 + C.depth ≤ (2 * c_s + 4) * (n + 2) ^ (d_s + 1) := by
      calc
        n + C.size + 3 + C.depth
          ≤ (n + 2) + 2 * C.size + 1 := by omega
        _ ≤ (n + 2) ^ (d_s + 1) + 2 * (c_s * (n + 2) ^ (d_s + 1)) + (n + 2) ^ (d_s + 1) := by
          have h1 : C.size ≤ c_s * (n + 2) ^ (d_s + 1) :=
            hCs_poly.trans (Nat.mul_le_mul_left c_s hpow_le)
          have h2 : 1 ≤ (n + 2) ^ (d_s + 1) := Nat.pow_pos (by omega)
          omega
        _ ≤ (2 * c_s + 4) * (n + 2) ^ (d_s + 1) := by
          have : (n + 2) ^ (d_s + 1) + 2 * (c_s * (n + 2) ^ (d_s + 1)) + (n + 2) ^ (d_s + 1) =
              (2 * c_s + 2) * (n + 2) ^ (d_s + 1) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
    calc
      n + 1 + a ≤ W₀ * (n + C.size + 3 + C.depth) ^ E₀ := hw
      _ ≤ W₀ * ((2 * c_s + 4) * (n + 2) ^ (d_s + 1)) ^ E₀ :=
        Nat.mul_le_mul_left W₀ (Nat.pow_le_pow_left hsum E₀)
      _ = K * (n + 2) ^ E := by
        dsimp only [K, E]
        rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]

end DepthReductionCslib
