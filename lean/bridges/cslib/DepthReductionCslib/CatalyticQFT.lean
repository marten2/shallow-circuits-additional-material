module

public import DepthReductionCslib.QuantumCircuit
public import DepthReduction.Exact.CatalyticQFTSector
public import DepthReduction.Exact.ShorCompiler
public import DepthReduction.Uniform.CatalyticQFTUniform
public import CslibFrontier.Foundations.Quantum.Fourier

/-! # Cslib QFT & Shor Bridge for Exact & Uniform Catalytic QFT

Proves that `DepthReduction.Exact.CatalyticQFT.maskWordFourier n` coincides identically
(same `1/√(2^n)` normalization, same `+2πi jk / 2^n` phase convention, zero global phase)
with `Cslib.Quantum.qft (2 ^ n)` under the canonical binary equivalence `(Fin n → Bool) ≃ ZMod (2 ^ n)`.
Restates `Exact.CatalyticQFT.native_catalytic_qft_exact`,
`Uniform.CatalyticQFTUniform.catalyticQFT_exact_uniform_exists_advice`, and
`Exact.ShorModExp.exact_mod_exp_144` directly in terms of `Cslib.Quantum.qft`,
`Cslib.Quantum.Qubits`, and `Cslib.Quantum.Circuit.eval`. -/

@[expose] public section

namespace DepthReductionCslib

open DepthReduction Circuit Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation
open DepthReduction.Uniform DepthReduction.Uniform.CatalyticQFTUniform
open scoped BigOperators

/-- Canonical binary bijection between `n`-bit strings and `ZMod (2 ^ n)` matching
`DepthReduction.Exact.DyadicCatalysis.wordValue` (LSB-first: bit `i` has weight `2^i`). -/
noncomputable def bitStringZModEquiv (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun x := wordResidue (wordValue x)
  invFun z := wordEquiv n (BitVec.ofNat n z.val)
  left_inv x := by
    dsimp only
    have hlt : (wordValue x).toNat < 2 ^ n := (wordValue x).isLt
    have hval : (wordResidue (wordValue x)).val = (wordValue x).toNat := by
      simp only [wordResidue, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (wordEquiv n).apply_symm_apply x
  right_inv z := by
    dsimp only
    have hlt : z.val < 2 ^ n := z.val_lt
    simp only [wordValue, Equiv.symm_apply_apply, wordResidue, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

/-- `Cslib.Quantum.qft (2 ^ n)` transported along `bitStringZModEquiv n` to an operator on
`Cslib.Quantum.Qubits n`. -/
noncomputable def cslibQFTOnQubits (n : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun v =>
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ n))
      (WithLp.toLp 2 (ψ.ofLp ∘ (bitStringZModEquiv n).symm))).ofLp (bitStringZModEquiv n v)

private theorem sqrt_two_pow (n : ℕ) :
    (Real.sqrt 2) ^ n = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity)]

private theorem scale_pow_eq_inv_sqrt_pow (n : ℕ) :
    Slots.scale ^ n = (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  have h1 : Slots.scale = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hreal : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      rw [inv_eq_one_div, div_eq_div_iff h2 (by norm_num : (2 : ℝ) ≠ 0)]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hreal]; simp only [Slots.scale]; push_cast; rfl
  rw [h1]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((((Real.sqrt 2)⁻¹ ^ n : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hpow]
  congr 1
  rw [inv_pow, sqrt_two_pow]

/-- **Exact QFT agreement**: `DepthReduction.Exact.CatalyticQFT.maskWordFourier n` equals
`Cslib.Quantum.qft (2 ^ n)` (via `cslibQFTOnQubits n`) on every state `ψ : Cslib.Quantum.Qubits n`. -/
theorem maskWordFourier_eq_cslibQFT (n : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    maskWordFourier n ψ.ofLp = (cslibQFTOnQubits n ψ).ofLp := by
  funext v
  simp only [maskWordFourier, LinearMap.coe_mk, AddHom.coe_mk, wordCharacter, maskedCharacter,
    cslibQFTOnQubits, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.qft_apply, Function.comp_apply]
  have hsum := Fintype.sum_equiv (bitStringZModEquiv n)
    (fun x : Fin n → Bool =>
      ψ.ofLp x * (Slots.scale ^ n * ZMod.stdAddChar (wordResidue (wordValue x) * wordResidue (wordValue v))))
    (fun k : ZMod (2 ^ n) =>
      ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) * ZMod.stdAddChar (bitStringZModEquiv n v * k) *
        ψ.ofLp ((bitStringZModEquiv n).symm k))
    (fun x => by
      rw [Equiv.symm_apply_apply]
      simp only [scale_pow_eq_inv_sqrt_pow, bitStringZModEquiv, Equiv.coe_fn_mk]
      rw [mul_comm (wordResidue (wordValue x)) (wordResidue (wordValue v))]
      ring)
  exact hsum

/-- Input state `|ψ⟩ ⊗ |gradient n⟩ ⊗ |0^work⟩` directly on `Cslib.Quantum.Qubits (2 * n + work)`. -/
noncomputable def cslibCatalystInput (n work : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Qubits (2 * n + work) :=
  WithLp.toLp 2 (relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) ψ.ofLp))

/-- **Exact Catalytic QFT over `Cslib.Quantum.qft`**:
for every `n`, there is a constant-depth (`≤ D`), polynomial-width (`≤ C * (n + 4)^E`) native
circuit `p` whose `Cslib.Quantum.Circuit.eval (programToCslib p)` implements
`Cslib.Quantum.qft (2 ^ n)` at **literal phase 1**, restoring both the phase-gradient catalyst
and all zero work qubits. -/
theorem cslib_catalytic_qft_exact :
    ∃ D C E : ℕ, ∀ n : ℕ, ∃ (work : ℕ) (p : Program (Fin (2 * n + work))),
      depth p ≤ D ∧
      2 * n + work ≤ C * (n + 4) ^ E ∧
      ∀ ψ : Cslib.Quantum.Qubits n,
        Cslib.Quantum.Circuit.eval (programToCslib p) (cslibCatalystInput n work ψ) =
          cslibCatalystInput n work (cslibQFTOnQubits n ψ) := by
  obtain ⟨D, C, E, h⟩ := native_catalytic_qft_exact
  refine ⟨D, C, E, fun n => ?_⟩
  obtain ⟨W, p₀, hdep, _, hwidth, hact⟩ := h n
  let work := Fintype.card W.Wire
  let eW : (Words n ⊕ W.Wire) ≃ (Words n ⊕ Fin work) :=
    Equiv.sumCongr (Equiv.refl (Words n)) (Fintype.equivFin W.Wire)
  let e : (Words n ⊕ W.Wire) ≃ Fin (2 * n + work) := eW.trans (wordsWorkEquiv n work)
  let p : Program (Fin (2 * n + work)) := p₀.map (Layer.rename e.toEmbedding)
  refine ⟨work, p, by simpa [p, depth] using hdep, ?_, fun ψ => ?_⟩
  · simpa [work, Words, Fintype.card_sum, Fintype.card_fin, two_mul] using hwidth
  · apply WithLp.ofLp_injective 2
    rw [eval_programToCslib]
    have hin (χ : Ket (Fin n)) :
        relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) χ) =
          relabel e (maskCatalystInput (gradient n) χ) := by
      funext x
      simp only [relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply]
      have hiff : (∀ w : Fin work, x (wordsWorkEquiv n work (.inr w)) = false) ↔
          (∀ w : W.Wire, x (e (.inr w)) = false) := by
        constructor
        · intro hw w; exact hw (Fintype.equivFin W.Wire w)
        · intro hw w
          have h1 := hw ((Fintype.equivFin W.Wire).symm w)
          simpa [e, eW] using h1
      by_cases hc : ∀ w : Fin work, x (wordsWorkEquiv n work (.inr w)) = false
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg χ; funext i; simp [e, eW]
        · apply congrArg (gradient n); funext i; simp [e, eW]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
    change run p (relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) ψ.ofLp)) =
      relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) (cslibQFTOnQubits n ψ).ofLp)
    rw [hin ψ.ofLp, run_rename_equiv, hact ψ.ofLp, ← hin, maskWordFourier_eq_cslibQFT]

/-- **Strict-Logspace Uniform Exact Catalytic QFT over `Cslib.Quantum.qft`**:
restates `Uniform.CatalyticQFTUniform.catalyticQFT_exact_uniform_exists_advice` directly against
`Cslib.Quantum.qft (2 ^ n)` and `Cslib.Quantum.Circuit.eval`. -/
theorem cslib_catalytic_qft_exact_uniform :
    ∃ (C E C_b C_ws : ℕ),
      (∀ N, catalyticQFTExactTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
      (∀ n, exactQFTCompletionBits n ≤ C_b * (n + 4) ^ 2) ∧
      ∀ n : ℕ,
        ∃ (m work : ℕ) (p : Program (Fin (2 * n + work))),
          m < 2 ^ exactQFTCompletionBits n ∧
          CircuitCode.read (catalyticQFTExactTransducer.output (exactQFTInput n m)).toList =
            some ⟨2 * n + work, p⟩ ∧
          depth p ≤ Uniform.MainUniform.uniformDepthBound ∧
          2 * n + work ≤ C * (n + 4) ^ E ∧
          ∀ ψ : Cslib.Quantum.Qubits n,
            Cslib.Quantum.Circuit.eval (programToCslib p) (cslibCatalystInput n work ψ) =
              cslibCatalystInput n work (cslibQFTOnQubits n ψ) := by
  obtain ⟨C, E, C_b, C_ws, hws, hbits, h⟩ := catalyticQFT_exact_uniform_exists_advice
  refine ⟨C, E, C_b, C_ws, hws, hbits, fun n => ?_⟩
  obtain ⟨m, work, q, hm, hread, hdep, hwidth, hact⟩ := h n
  let p : Program (Fin (2 * n + work)) := q.map (Layer.rename (wordsWorkEquiv n work).toEmbedding)
  refine ⟨m, work, p, hm, hread, by simpa [p, depth] using hdep, hwidth, fun ψ => ?_⟩
  apply WithLp.ofLp_injective 2
  rw [eval_programToCslib]
  change run p (relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) ψ.ofLp)) =
    relabel (wordsWorkEquiv n work) (maskCatalystInput (gradient n) (cslibQFTOnQubits n ψ).ofLp)
  rw [run_rename_equiv, hact ψ.ofLp, maskWordFourier_eq_cslibQFT]

/-- **Exact Modular Exponentiation for Shor's Algorithm over `Cslib.Quantum`**:
restates `Exact.ShorModExp.exact_mod_exp_144` directly on `Cslib.Quantum.Qubits (r + n)` and
`Cslib.Quantum.Circuit.eval`, providing both a depth-`≤ 144` unbounded-fanout circuit and an
equivalent ordinary Clifford+T circuit with `≤ 144` T-clocks and `O(log(r + n))` depth. -/
theorem cslib_shor_mod_exp_144 :
    ∃ K C E : ℕ, ∀ r n N a : ℕ, 0 < N → N ≤ 2 ^ n →
      ∃ (anc : ℕ) (p q : Program (Fin (r + n + anc))),
        CslibClean (r + n) anc (programToCslib p)
          (xorOracleMultiUnitary (Exact.ShorModExp.modExpBits (r := r) n N a)) ∧
        depth p ≤ 144 ∧
        Exact.FanoutExpansion.OrdinaryProgram q ∧
        CslibClean (r + n) anc (programToCslib q)
          (xorOracleMultiUnitary (Exact.ShorModExp.modExpBits (r := r) n N a)) ∧
        Exact.FanoutExpansion.tClocks q ≤ 144 ∧
        depth q ≤ K * Nat.clog 2 (r + n + 4) ∧
        r + n + anc ≤ C * (r + n + 4) ^ E := by
  obtain ⟨K, C, E, h⟩ := Exact.ShorModExp.exact_mod_exp_144
  refine ⟨K, C, E, fun r n N a hpos hle => ?_⟩
  obtain ⟨R, p₀, q₀, hpClean, hpDep, hqOrd, hqClean, hqT, hqDep, hW⟩ := h r n N a hpos hle
  let anc := Fintype.card R.Wire
  let e : ((Fin r ⊕ Fin n) ⊕ R.Wire) ≃ Fin (r + n + anc) :=
    (Equiv.sumCongr finSumFinEquiv (Fintype.equivFin R.Wire)).trans finSumFinEquiv
  let p : Program (Fin (r + n + anc)) := p₀.map (Layer.rename e.toEmbedding)
  let q : Program (Fin (r + n + anc)) := q₀.map (Layer.rename e.toEmbedding)
  have hTU (ψ : Cslib.Quantum.Qubits (r + n)) :
      relabel finSumFinEquiv
        ((relabel finSumFinEquiv.symm ψ.ofLp) ∘
          Exact.ThresholdLayer.writeMove (Exact.ShorModExp.modExpBits (r := r) n N a)) =
      (xorOracleMultiUnitary (Exact.ShorModExp.modExpBits (r := r) n N a) ψ).ofLp := by
    rw [xorOracleMultiUnitary, unitaryEquiv_ofInvolutive_apply]
    funext z
    simp only [relabel, Function.comp_apply]
    apply congrArg ψ.ofLp
    funext i
    simp only [Function.comp_apply, xorOracleMultiMap]
    cases hi : finSumFinEquiv.symm i with
    | inl j =>
      simp only [Exact.ThresholdLayer.writeMove, Function.comp_apply, Sum.elim_inl,
        finSumFinEquiv_apply_left]
    | inr k =>
      simp only [Exact.ThresholdLayer.writeMove, Function.comp_apply, Sum.elim_inr,
        finSumFinEquiv_apply_right]
      congr 2
  have hqOrd' : Exact.FanoutExpansion.OrdinaryProgram q :=
    Exact.FanoutExpansion.ordinary_rename e.toEmbedding hqOrd
  have hqT' : Exact.FanoutExpansion.tClocks q ≤ 144 := by
    have heq : Exact.FanoutExpansion.tClocks q = Exact.FanoutExpansion.tClocks q₀ := by
      classical
      unfold Exact.FanoutExpansion.tClocks
      dsimp only [q]
      rw [List.countP_map]
      congr 1
      funext l₀
      have hiff : Exact.FanoutExpansion.NoT (l₀.rename e.toEmbedding) ↔
          Exact.FanoutExpansion.NoT l₀ := by
        constructor
        · intro h g hg w hw
          subst hw
          exact h (.T (e w)) (List.mem_map_of_mem hg) (e w) rfl
        · intro h g hg w hw
          rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
          cases g₀ with
          | T u => exact h (.T u) hg₀ u rfl
          | H _ | S _ | cnot _ _ _ | fanout _ _ _ => cases hw
      simp only [Function.comp_apply, decide_eq_decide, not_iff_not]
      exact hiff
    rw [heq]; exact hqT
  refine ⟨anc, p, q,
    cslibClean_of_clean_equiv finSumFinEquiv hpClean hTU,
    by simpa [p, depth] using hpDep,
    hqOrd',
    cslibClean_of_clean_equiv finSumFinEquiv hqClean hTU,
    hqT',
    by simpa [q, depth] using hqDep,
    by simpa [anc, Fintype.card_sum, Fintype.card_fin] using hW⟩

end DepthReductionCslib
