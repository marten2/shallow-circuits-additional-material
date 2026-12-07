module

public import DepthReduction.Uniform.ArithmeticUniform

/-! # Constant-Depth Parallel Table Lookup and Bit-Extraction Primitives

Provides the core constant-depth uniform building blocks for Wave 4A:
1. `testBitQ` and `bit0Q`: unconditional strict-logspace bit extraction for arbitrary `Query`s.
2. `repProgram_placed_cleanPrefix_perm`: general ket-action lemma for `replicateCircuit` of any
   clean-prefix permutation circuit on pairwise-disjoint wire embeddings.
3. `emitParallelTableLookup`: constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width,
   strict-logspace parallel table lookup computing `S` independent `L`-bit-addressed, `M`-entry,
   `outW`-bit XOR lookups in parallel (`M ≤ 2 ^ L`). -/

@[expose] public section

namespace DepthReduction.Uniform.ShorConstDepth

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ArithmeticUniform
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Depth-cap helper and unconditional `testBitQ` / `bit0Q` -/

theorem le_stepDepthCap_of_linear {d h : ℕ} (hd : d ≤ 100 * h + 500)
    (hh : h = MainUniform.uniformDepthBound) :
    d ≤ MainUniform.stepDepthCap := by
  subst hh; exact hd

theorem mul_add_div_right_eq {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Extract bit 0 of any `Query` as `0` or `1`. -/
def bit0Q (q : Query) : Query :=
  modQ q (smallQuery 2)

theorem bit0Q_eval (q : Query) (t : Input) (i : ℕ) :
    (bit0Q q).eval t i = ((q.eval t i).testBit 0).toNat := by
  rw [bit0Q, modQ_eval, smallQuery_eval, Nat.testBit_zero]
  have hmod : q.eval t i % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (q.eval t i % 2) <;> rfl

/-- Multiply register `1` by `(.length + 2)` statically `d` times. -/
def powBaseCode : ℕ → Code 2
  | 0 => .set 1 (.const 1)
  | d + 1 => .seq (powBaseCode d) (.set 1 (.arith .mul (.reg 1) (.arith .add .length (.const 2))))

/-- Counter machine computing `2 ^ i` whenever `2 ^ i < (t.length + 2) ^ deg`, and returning
either `0` or a value `≥ (t.length + 2) ^ deg` otherwise (for any `i < (t.length + 2) ^ (deg + 1)`). -/
def twoPowBounded (deg : ℕ) : Query :=
  .counter ⟨1, deg,
    .seq (powBaseCode deg)
      (.seq (.set 0 (.const 1))
        (.repeat .position
          (.branch (.arith .less (.reg 0) (.reg 1))
            (.set 0 (.arith .mul (.reg 0) (.const 2)))
            (.set 0 (.const 0)))))⟩

private theorem powBaseCode_eval (t : Input) (pos : ℕ) (deg k : ℕ) (hk : k ≤ deg) :
    let cap := (t.length + 2) ^ (deg + 1)
    let hp : 0 < cap := Nat.pow_pos (by omega)
    (((powBaseCode k).run hp t pos (fun _ => ⟨0, hp⟩)) 1).val = (t.length + 2) ^ k := by
  induction k with
  | zero =>
    dsimp only [powBaseCode, Code.run, Expr.eval]
    have h1 : 1 < (t.length + 2) ^ (deg + 1) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ (t.length + 2) ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ (t.length + 2) ^ (deg + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [Function.update_self] using Nat.mod_eq_of_lt h1
  | succ k ih =>
    have hprev := ih (by omega)
    let cap := (t.length + 2) ^ (deg + 1)
    let hp : 0 < cap := Nat.pow_pos (by omega)
    let s := (powBaseCode k).run hp t pos (fun _ => ⟨0, hp⟩)
    have hcap_ge : (t.length + 2) ^ (k + 1) < cap := by
      dsimp only [cap]
      have hle : (t.length + 2) ^ (k + 1) ≤ (t.length + 2) ^ deg :=
        Nat.pow_le_pow_right (by omega) hk
      have hlt : (t.length + 2) ^ deg < (t.length + 2) ^ (deg + 1) := by
        rw [Nat.pow_succ]
        have hpos : 0 < (t.length + 2) ^ deg := Nat.pow_pos (by omega)
        nlinarith
      exact hle.trans_lt hlt
    have hlt_len : t.length < cap := by
      have h1 : t.length + 2 ≤ cap := by
        dsimp only [cap]
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by omega : 1 ≤ deg + 1)
      omega
    have hlt_two : 2 < cap := by
      have h2 : t.length + 2 ≤ cap := by
        dsimp only [cap]
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by omega : 1 ≤ deg + 1)
      by_cases hd : deg = 0
      · omega
      · have h2le : 2 ^ 2 ≤ cap := by
          dsimp only [cap]
          exact (Nat.pow_le_pow_left (by omega : 2 ≤ t.length + 2) 2).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
        omega
    have hlt_base : t.length + 2 < cap := by
      have h1 : 1 ≤ k + 1 := by omega
      have hle : t.length + 2 ≤ (t.length + 2) ^ (k + 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) h1
      exact hle.trans_lt hcap_ge
    change (((s 1).val * ((t.length % cap + 2 % cap) % cap)) % cap) = (t.length + 2) ^ (k + 1)
    rw [hprev, Nat.mod_eq_of_lt hlt_len, Nat.mod_eq_of_lt hlt_two, Nat.mod_eq_of_lt hlt_base,
      ← Nat.pow_succ, Nat.mod_eq_of_lt hcap_ge]

private theorem twoPowBounded_spec (deg : ℕ) (t : Input) (k : ℕ)
    (hk : k < (t.length + 2) ^ (deg + 1)) :
    let B := (t.length + 2) ^ deg
    let v := (twoPowBounded deg).eval t k
    (2 ^ k < B → v = 2 ^ k) ∧ (B ≤ 2 ^ k → v = 0 ∨ B ≤ v) := by
  let B := (t.length + 2) ^ deg
  let cap := (t.length + 2) ^ (deg + 1)
  have hp : 0 < cap := Nat.pow_pos (by omega)
  have hBpos : 0 < B := Nat.pow_pos (by omega)
  have hcap_eq : cap = B * (t.length + 2) := by
    dsimp only [cap, B]; rw [Nat.pow_succ]
  have h2B_le : 2 * B ≤ cap := by
    rw [hcap_eq]; nlinarith
  have h1_lt : 1 < cap := by omega
  let s0 := (powBaseCode deg).run hp t k (fun _ => ⟨0, hp⟩)
  have hs0_1 : (s0 1).val = B := powBaseCode_eval t k deg deg le_rfl
  let s1 := Function.update s0 0 (⟨1 % cap, Nat.mod_lt _ hp⟩ : Fin cap)
  have hs1_0 : (s1 0).val = 1 := by simp [s1, Nat.mod_eq_of_lt h1_lt]
  have hs1_1 : (s1 1).val = B := by simp [s1, hs0_1]
  let body : Code 2 :=
    .branch (.arith .less (.reg 0) (.reg 1))
      (.set 0 (.arith .mul (.reg 0) (.const 2)))
      (.set 0 (.const 0))
  let step := body.run hp t k
  have hinv : ∀ j : ℕ,
      ((step^[j] s1) 1).val = B ∧
      (2 ^ j < B → ((step^[j] s1) 0).val = 2 ^ j) ∧
      (B ≤ 2 ^ j → ((step^[j] s1) 0).val = 0 ∨ B ≤ ((step^[j] s1) 0).val) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hs1_1, ?_, ?_⟩
      · intro _; simpa only [Function.iterate_zero, id_eq, pow_zero] using hs1_0
      · intro hB1; right; simpa only [Function.iterate_zero, id_eq, pow_zero, hs1_0] using hB1
    | succ j ih =>
      obtain ⟨h1j, hltj, hgej⟩ := ih
      let u := step^[j] s1
      have hstep_eq : step^[j + 1] s1 = body.run hp t k u := by
        rw [Function.iterate_succ_apply']
      have hcond : ((Expr.arith .less (.reg 0) (.reg 1)).eval hp t k u).val =
          if (u 0).val < B then 1 else 0 := by
        change (if (u 0).val < (u 1).val then 1 else 0) % cap = _
        rw [h1j]; split <;> simp [Nat.mod_eq_of_lt h1_lt]
      have hreg1 : (body.run hp t k u 1).val = B := by
        dsimp only [body, Code.run]
        rw [hcond]
        by_cases hu : (u 0).val < B
        · simpa [hu, u] using h1j
        · simpa [hu, u] using h1j
      have hreg0 : (body.run hp t k u 0).val =
          if (u 0).val < B then ((u 0).val * (2 % cap)) % cap else 0 := by
        dsimp only [body, Code.run]
        rw [hcond]
        by_cases hu : (u 0).val < B
        · simp [hu, Expr.eval, Arith.eval]
        · simp [hu, Expr.eval]
      rw [hstep_eq]
      refine ⟨hreg1, ?_, ?_⟩
      · intro h2succ
        have h2j : 2 ^ j < B := by rw [pow_succ] at h2succ; omega
        have hu0 : (u 0).val = 2 ^ j := hltj h2j
        rw [hreg0, ite_eq_left (hu0 ▸ h2j), hu0]
        have h2cap : 2 % cap = 2 := by
          by_cases h2 : 2 < cap
          · exact Nat.mod_eq_of_lt h2
          · exfalso; have : 2 ^ (j + 1) ≥ 2 := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        rw [h2cap, ← pow_succ, Nat.mod_eq_of_lt (by omega)]
      · intro hB_le
        by_cases h2j : 2 ^ j < B
        · have hu0 : (u 0).val = 2 ^ j := hltj h2j
          rw [hreg0, ite_eq_left (hu0 ▸ h2j), hu0]
          have h2lt : 2 < cap := by
            have : 2 ≤ B := by omega
            omega
          rw [Nat.mod_eq_of_lt h2lt, ← pow_succ]
          have hltcap : 2 ^ (j + 1) < cap := by
            rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt hltcap]
          exact Or.inr hB_le
        · have hB_j : B ≤ 2 ^ j := Nat.le_of_not_lt h2j
          rcases hgej hB_j with hz | hge
          · left; rw [hreg0, ite_eq_left (hz ▸ hBpos), hz]; simp
          · left; rw [hreg0, ite_eq_right (Nat.not_lt_of_ge hge)]
  have hpos_mod : k % cap = k := Nat.mod_eq_of_lt hk
  have heval_eq : (twoPowBounded deg).eval t k = ((step^[k] s1) 0).val := by
    dsimp only [twoPowBounded, Query.eval, CounterMachine.eval, Code.run, Expr.eval]
    change ((step^[k % cap] s1) 0).val = _
    rw [hpos_mod]
  rw [heval_eq]
  exact ⟨(hinv k).2.1, (hinv k).2.2⟩

/-- Unconditional strict-logspace bit-extraction query returning `((valQ.eval t i).testBit (kQ.eval t i)).toNat`. -/
@[no_expose] def testBitQ (valQ kQ : Query) : Query :=
  modQ (divQ valQ (.reindex (twoPowBounded (max valQ.outputDegree kQ.outputDegree)) kQ)) (smallQuery 2)

theorem testBitQ_eval (valQ kQ : Query) (t : Input) (i : ℕ) :
    (testBitQ valQ kQ).eval t i = ((valQ.eval t i).testBit (kQ.eval t i)).toNat := by
  let deg := max valQ.outputDegree kQ.outputDegree
  let B := (t.length + 2) ^ deg
  let val := valQ.eval t i
  let k := kQ.eval t i
  have hval_lt : val < B :=
    (valQ.eval_lt t i).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hk_lt_B : k < B :=
    (kQ.eval_lt t i).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hk_lt_cap : k < (t.length + 2) ^ (deg + 1) :=
    hk_lt_B.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  obtain ⟨hsmall, hbig⟩ := twoPowBounded_spec deg t k hk_lt_cap
  rw [testBitQ, modQ_eval, divQ_eval, smallQuery_eval]
  change (val / (twoPowBounded deg).eval t k) % 2 = (val.testBit k).toNat
  by_cases hpow : 2 ^ k < B
  · rw [hsmall hpow, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (val / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases ((val / 2 ^ k) % 2) <;> rfl
  · have hB_le : B ≤ 2 ^ k := Nat.le_of_not_lt hpow
    have hbit_false : val.testBit k = false := Nat.testBit_lt_two_pow (hval_lt.trans_le hB_le)
    rw [hbit_false, Bool.toNat_false]
    rcases hbig hB_le with hz | hge
    · rw [hz, Nat.div_zero, Nat.zero_mod]
    · rw [Nat.div_eq_of_lt (hval_lt.trans_le hge), Nat.zero_mod]

/-! ## Section 2: Parallel `repProgram` ket action and one-hot parity helper -/

/-- Simultaneous application of a clean-prefix logical permutation `f` across `R` pairwise-disjoint
embeddings `e : Fin R → (Fin w ↪ Fin W)`. -/
noncomputable def repPlacedWord {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) : Fin W → Bool :=
  fun q =>
    if h : ∃ p : Fin R × Fin k, e p.1 ⟨p.2.val, p.2.isLt.trans_le fits⟩ = q then
      f (fun j => x (e h.choose.1 ⟨j.val, j.isLt.trans_le fits⟩)) h.choose.2
    else x q

theorem repPlacedWord_at_data {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (s : Fin R) (i : Fin k) :
    repPlacedWord fits e f x (e s ⟨i.val, i.isLt.trans_le fits⟩) =
      f (fun j => x (e s ⟨j.val, j.isLt.trans_le fits⟩)) i := by
  unfold repPlacedWord
  have hex : ∃ p : Fin R × Fin k, e p.1 ⟨p.2.val, p.2.isLt.trans_le fits⟩ =
      e s ⟨i.val, i.isLt.trans_le fits⟩ := ⟨(s, i), rfl⟩
  rw [dite_eq_left hex]
  have hp : hex.choose = (s, i) := by
    have hs : hex.choose.1 = s := by
      by_contra hne
      exact hdisj hex.choose.1 s hne _ _ hex.choose_spec
    have hsp := hex.choose_spec
    rw [hs] at hsp
    have hi : hex.choose.2 = i := Fin.ext (by simpa using congrArg Fin.val ((e s).injective hsp))
    exact Prod.ext hs hi
  rw [hp]

theorem repPlacedWord_at_scratch {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (s : Fin R) (j : Fin w) (hj : k ≤ j.val) :
    repPlacedWord fits e f x (e s j) = x (e s j) := by
  unfold repPlacedWord
  have hno : ¬ ∃ p : Fin R × Fin k, e p.1 ⟨p.2.val, p.2.isLt.trans_le fits⟩ = e s j := by
    rintro ⟨⟨s', i⟩, hi⟩
    by_cases hs : s' = s
    · subst hs
      have hval := congrArg Fin.val ((e s').injective hi)
      dsimp at hval; omega
    · exact hdisj s' s hs _ _ hi
  rw [dite_eq_right hno]

theorem repPlacedWord_outside {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (q : Fin W)
    (hq : ∀ s : Fin R, q ∉ Set.range (e s)) :
    repPlacedWord fits e f x q = x q := by
  unfold repPlacedWord
  have hno : ¬ ∃ p : Fin R × Fin k, e p.1 ⟨p.2.val, p.2.isLt.trans_le fits⟩ = q := by
    rintro ⟨⟨s, i⟩, rfl⟩
    exact hq s ⟨_, rfl⟩
  rw [dite_eq_right hno]

/-- Exact ket action of `repProgram e hdisj p` on any ket whose `e`-scratch wires are zero. -/
theorem repProgram_placed_cleanPrefix_perm {k w W R : ℕ} (fits : k ≤ w)
    (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (p : Program (Fin w)) (f : (Fin k → Bool) → (Fin k → Bool))
    (hp : ∀ φ : Ket (Fin k), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ f))
    (ψ : Ket (Fin W))
    (hclean : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin w), k ≤ j.val ∧ x (e s j) = true) → ψ x = 0) :
    run (repProgram e hdisj p) ψ = ψ ∘ repPlacedWord fits e f := by
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (ss : List (Fin R)), ss.Nodup →
      ∀ φ : Ket (Fin W),
        (∀ x : Fin W → Bool, (∃ s ∈ ss, ∃ j : Fin w, k ≤ j.val ∧ x (e s j) = true) → φ x = 0) →
        run (ss.flatMap fun s => p.map (Layer.rename (e s))) φ =
          fun x => φ (fun q =>
            if h : ∃ u : Fin R × Fin k, u.1 ∈ ss ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q then
              f (fun j => x (e h.choose.1 ⟨j.val, j.isLt.trans_le fits⟩)) h.choose.2
            else x q) := by
    intro ss
    induction ss with
    | nil =>
      intro _ φ _
      funext x; simp [run_nil]
    | cons s₀ rest ih =>
      intro hnd φ hcl
      obtain ⟨hs₀_not, hrest⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, run_append]
      have hcl0 : ∀ x : Fin W → Bool, (∃ j : Fin w, k ≤ j.val ∧ x (e s₀ j) = true) → φ x = 0 :=
        fun x ⟨j, hj, hxt⟩ => hcl x ⟨s₀, List.mem_cons_self, j, hj, hxt⟩
      rw [placed_cleanPrefix_perm fits (e s₀) p f hp φ hcl0]
      have hcl_rest : ∀ x : Fin W → Bool,
          (∃ s ∈ rest, ∃ j : Fin w, k ≤ j.val ∧ x (e s j) = true) →
          (φ ∘ placedInvolutive fits (e s₀) f) x = 0 := by
        intro x ⟨s, hs, j, hj, hxt⟩
        have hne : s₀ ≠ s := fun h => hs₀_not (h ▸ hs)
        have hout : e s j ∉ Set.range (e s₀) := by
          rintro ⟨a, ha⟩; exact hdisj s₀ s hne a j ha
        exact hcl _ ⟨s, List.mem_cons_of_mem _ hs, j, hj, by
          rw [placedInvolutive_outside fits (e s₀) f x (e s j) hout]; exact hxt⟩
      rw [ih hrest (φ ∘ placedInvolutive fits (e s₀) f) hcl_rest]
      funext x; dsimp only [Function.comp_apply]
      apply congrArg φ; funext q
      let inner : Fin W → Bool := fun q' =>
        if h : ∃ u : Fin R × Fin k, u.1 ∈ rest ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q' then
          f (fun j => x (e h.choose.1 ⟨j.val, j.isLt.trans_le fits⟩)) h.choose.2
        else x q'
      have hinner_at_s0 (j : Fin k) :
          inner (e s₀ ⟨j.val, j.isLt.trans_le fits⟩) = x (e s₀ ⟨j.val, j.isLt.trans_le fits⟩) := by
        have hno : ¬ ∃ u : Fin R × Fin k, u.1 ∈ rest ∧
            e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = e s₀ ⟨j.val, j.isLt.trans_le fits⟩ := by
          rintro ⟨⟨s, i⟩, hs, hi⟩
          exact hdisj s s₀ (fun h => hs₀_not (h ▸ hs)) _ _ hi
        exact dite_eq_right hno
      by_cases hqs0 : ∃ i : Fin k, e s₀ ⟨i.val, i.isLt.trans_le fits⟩ = q
      · obtain ⟨i, rfl⟩ := hqs0
        rw [placedInvolutive_at_data fits (e s₀) f inner i]
        have hex : ∃ u : Fin R × Fin k, u.1 ∈ s₀ :: rest ∧
            e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = e s₀ ⟨i.val, i.isLt.trans_le fits⟩ :=
          ⟨(s₀, i), List.mem_cons_self, rfl⟩
        rw [dite_eq_left hex]
        have hch : hex.choose = (s₀, i) := by
          have hs : hex.choose.1 = s₀ := by
            by_contra hne
            exact hdisj hex.choose.1 s₀ hne _ _ hex.choose_spec.2
          have hsp := hex.choose_spec.2
          rw [hs] at hsp
          have hi : hex.choose.2 = i := Fin.ext (by simpa using congrArg Fin.val ((e s₀).injective hsp))
          exact Prod.ext hs hi
        rw [hch]
        exact congrArg (fun g => f g i) (funext hinner_at_s0)
      · have hnot_data : placedInvolutive fits (e s₀) f inner q = inner q := by
          unfold placedInvolutive; exact dite_eq_right hqs0
        rw [hnot_data]
        by_cases hqrest : ∃ u : Fin R × Fin k, u.1 ∈ rest ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q
        · have hex : ∃ u : Fin R × Fin k, u.1 ∈ s₀ :: rest ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q :=
            let ⟨u, hu, he⟩ := hqrest; ⟨u, List.mem_cons_of_mem _ hu, he⟩
          dsimp only [inner]
          rw [dite_eq_left hqrest, dite_eq_left hex]
          have hch : hex.choose = hqrest.choose := by
            have hs : hex.choose.1 = hqrest.choose.1 := by
              by_contra hne
              exact hdisj hex.choose.1 hqrest.choose.1 hne _ _
                (hex.choose_spec.2.trans hqrest.choose_spec.2.symm)
            have h1 := hex.choose_spec.2
            have h2 := hqrest.choose_spec.2
            rw [hs] at h1
            have hi : hex.choose.2 = hqrest.choose.2 :=
              Fin.ext (by simpa using congrArg Fin.val ((e hqrest.choose.1).injective (h1.trans h2.symm)))
            exact Prod.ext hs hi
          rw [hch]
        · have hno : ¬ ∃ u : Fin R × Fin k, u.1 ∈ s₀ :: rest ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q := by
            rintro ⟨⟨s, i⟩, hs, hi⟩
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hqs0 ⟨i, hi⟩
            · exact hqrest ⟨(s, i), hs', hi⟩
          dsimp only [inner]
          rw [dite_eq_right hqrest, dite_eq_right hno]
  rw [hrec (List.finRange R) (List.nodup_finRange R) ψ (fun x ⟨s, _, j, hj, hxt⟩ => hclean x ⟨s, j, hj, hxt⟩)]
  funext x; dsimp only [Function.comp_apply]
  apply congrArg ψ; funext q
  unfold repPlacedWord
  by_cases h : ∃ u : Fin R × Fin k, e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q
  · have h' : ∃ u : Fin R × Fin k, u.1 ∈ List.finRange R ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q :=
      let ⟨u, hu⟩ := h; ⟨u, List.mem_finRange u.1, hu⟩
    rw [dite_eq_left h', dite_eq_left h]
    have hch : h'.choose = h.choose := by
      have hs : h'.choose.1 = h.choose.1 := by
        by_contra hne
        exact hdisj h'.choose.1 h.choose.1 hne _ _
          (h'.choose_spec.2.trans h.choose_spec.symm)
      have h1 := h'.choose_spec.2
      have h2 := h.choose_spec
      rw [hs] at h1
      have hi : h'.choose.2 = h.choose.2 :=
        Fin.ext (by simpa using congrArg Fin.val ((e h.choose.1).injective (h1.trans h2.symm)))
      exact Prod.ext hs hi
    rw [hch]
  · have h' : ¬ ∃ u : Fin R × Fin k, u.1 ∈ List.finRange R ∧ e u.1 ⟨u.2.val, u.2.isLt.trans_le fits⟩ = q :=
      fun ⟨u, _, hu⟩ => h ⟨u, hu⟩
    rw [dite_eq_right h', dite_eq_right h]

/-- Parity fold of a one-hot-masked function over `List.finRange M`. -/
theorem foldl_xor_oneHot (M v : ℕ) (b : ℕ → Bool) :
    (List.finRange M).foldl (fun acc (k : Fin M) => xor acc (decide (v = k.val) && b k.val)) false =
      if v < M then b v else false := by
  have hgen : ∀ (n : ℕ) (init : Bool),
      (List.finRange n).foldl (fun acc (k : Fin n) => xor acc (decide (v = k.val) && b k.val)) init =
        xor init (if v < n then b v else false) := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
      intro init
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
      simp only [Fin.val_castSucc, List.foldl_cons, List.foldl_nil, Fin.val_last]
      rw [ih init]
      by_cases hlt : v < n
      · have hne : v ≠ n := by omega
        have hlt1 : v < n + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : v = n
        · subst heq
          simp
        · have hge : ¬ (v < n + 1) := by omega
          simp [hlt, heq, hge]
  simpa using hgen M false

/-- Equality of a `L`-bit word with a natural `k < 2 ^ L` via bit-by-bit XOR. -/
theorem wordVal_eq_iff_xor_false {L k : ℕ} (hk : k < 2 ^ L) (x : Fin L → Bool) :
    (∀ j : Fin L, xor (x j) (k.testBit j.val) = false) ↔ wordVal x = k := by
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < L
    · rw [wordVal_testBit x ⟨i, hi⟩]
      have h := hall ⟨i, hi⟩
      cases hx : x ⟨i, hi⟩ <;> cases hb : k.testBit i <;> simp_all
    · rw [Nat.testBit_lt_two_pow ((wordVal_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro heq j
    rw [← heq, wordVal_testBit x j, Bool.xor_self]

/-! ## Section 3: Constant-Depth Parallel Table Lookup (`emitParallelTableLookup`) -/

private theorem pos_right_of_lt_mul {a b c : ℕ} (h : c < a * b) : 0 < b :=
  Nat.pos_of_ne_zero fun hb => by rw [hb, Nat.mul_zero] at h; omega

/-- Logical XOR bijection for `S` parallel `L`-bit-addressed, `M`-entry, `outW`-bit table lookups
on `Fin (S * L + S * outW)`.
Input layout:
- `0 .. S * L - 1`: site `s` address bit `b` at `s * L + b`
- `S * L .. S * L + S * outW - 1`: site `s` output target bit `o` at `S * L + s * outW + o`. -/
def parallelLookupWord (S L M outW : ℕ) (tableFn : ℕ → ℕ → ℕ → Bool)
    (x : Fin (S * L + S * outW) → Bool) : Fin (S * L + S * outW) → Bool :=
  fun q =>
    if h : S * L ≤ q.val then
      let rel := q.val - S * L
      let s := rel / outW
      let o := rel % outW
      let idx := wordVal (fun b : Fin L =>
        x ⟨s * L + b.val, by
          have hout : 0 < outW := pos_right_of_lt_mul (show rel < S * outW by have := q.isLt; omega)
          have hs : s < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
          have hmul : (s + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
          rw [Nat.succ_mul] at hmul; have := b.isLt; omega⟩)
      xor (x q) (if idx < M then tableFn s idx o else false)
    else x q

theorem parallelLookupWord_involutive (S L M outW : ℕ) (tableFn : ℕ → ℕ → ℕ → Bool) :
    Function.Involutive (parallelLookupWord S L M outW tableFn) := by
  intro x; funext q
  by_cases hq : S * L ≤ q.val
  · have hout : 0 < outW := pos_right_of_lt_mul (show q.val - S * L < S * outW by have := q.isLt; omega)
    have hs : (q.val - S * L) / outW < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
    have hidx :
        wordVal (fun b : Fin L => parallelLookupWord S L M outW tableFn x ⟨((q.val - S * L) / outW) * L + b.val, by
          have hmul : ((q.val - S * L) / outW + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
          rw [Nat.succ_mul] at hmul; have := b.isLt; omega⟩) =
        wordVal (fun b : Fin L => x ⟨((q.val - S * L) / outW) * L + b.val, by
          have hmul : ((q.val - S * L) / outW + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
          rw [Nat.succ_mul] at hmul; have := b.isLt; omega⟩) := by
      apply congrArg wordVal; funext b
      have hmul : ((q.val - S * L) / outW + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
      rw [Nat.succ_mul] at hmul
      dsimp only [parallelLookupWord]
      rw [dite_eq_right (by have := b.isLt; omega)]
    have hstep (y : Fin (S * L + S * outW) → Bool) :
        parallelLookupWord S L M outW tableFn y q =
          xor (y q) (if wordVal (fun b : Fin L => y ⟨((q.val - S * L) / outW) * L + b.val, by
              have hmul : ((q.val - S * L) / outW + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
              rw [Nat.succ_mul] at hmul; have := b.isLt; omega⟩) < M then
              tableFn ((q.val - S * L) / outW)
                (wordVal (fun b : Fin L => y ⟨((q.val - S * L) / outW) * L + b.val, by
                  have hmul : ((q.val - S * L) / outW + 1) * L ≤ S * L := Nat.mul_le_mul_right L hs
                  rw [Nat.succ_mul] at hmul; have := b.isLt; omega⟩))
                ((q.val - S * L) % outW)
            else false) := by
      unfold parallelLookupWord; rw [dite_eq_left hq]
    rw [hstep, hidx, hstep, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [parallelLookupWord, hq, ↓reduceDIte]

/-- Constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width, strict-logspace
parallel table lookup emitter. -/
noncomputable def emitParallelTableLookup (S_Q inW_Q M_Q outW_Q : Query)
    (tableBitQ : Query → Query → Query → Query) : Transducer :=
  let S := constQ S_Q
  let L := constQ inW_Q
  let M := constQ M_Q
  let outW := constQ outW_Q
  let SL := mulQ S L
  let SM := mulQ S M
  let Sout := mulQ S outW
  let inEnd := SL
  let dataW := addQ inEnd Sout
  let inCopyBase := dataW
  let flagBase := addQ inCopyBase (mulQ SL M)
  let zt := emitZeroTest L
  let W_zt := constQ (declaredCircuitWidth zt)
  let ztScr := subQ W_zt (addQ L (smallQuery 1))
  let ztScrBase := addQ flagBase SM
  let flagCopyBase := addQ ztScrBase (mulQ SM ztScr)
  let maskedBase := addQ flagCopyBase (mulQ SM outW)
  let W := addQ maskedBase (mulQ Sout M)
  -- Step 1: Fan out `in[g]` (`g < S * L`) to `M` copies at `inCopyBase + g * M + k`
  let tFanIn := emitRangeFanout W SL id (fun g => addQ inCopyBase (mulQ g M)) (fun _ => M)
  -- Step 2: XOR `k.testBit b` onto `inCopy[s, b, k]`
  let maskK (q : Query) : Query :=
    chooseLtQ q inCopyBase (smallQuery 0)
      (chooseLtQ q flagBase
        (let rel := subQ q inCopyBase
         let k := modQ rel M
         let b := modQ (divQ rel M) L
         testBitQ k b)
        (smallQuery 0))
  let tMaskK := emitMaskX W maskK
  -- Step 3: `S * M` parallel copies of `emitZeroTest L` computing `flag[s, k]`
  let ztPort (idx j : Query) : Query :=
    let s := divQ idx M
    let k := modQ idx M
    chooseLtQ j L (addQ inCopyBase (addQ (mulQ (addQ (mulQ s L) j) M) k))
      (chooseEqQ j L (addQ flagBase idx)
        (addQ ztScrBase (addQ (mulQ idx ztScr) (subQ j (addQ L (smallQuery 1))))))
  let tZT := replicateCircuit SM zt W ztPort
  -- Step 4: Fan out `flag[idx]` (`idx < S * M`) to `outW` copies at `flagCopyBase + idx * outW + o`
  let tFanFlag := emitRangeFanout W SM (fun idx => addQ flagBase idx)
    (fun idx => addQ flagCopyBase (mulQ idx outW)) (fun _ => outW)
  -- Step 5: Masked CNOT from `flagCopy[s, k, o]` to `masked[s, o, k]` iff `tableBitQ s k o = 1`
  let totalCnot := mulQ SM outW
  let cnotCtrl (g : Query) : Query := addQ flagCopyBase g
  let cnotTgt (g : Query) : Query :=
    let idx := divQ g outW
    let o := modQ g outW
    let s := divQ idx M
    let k := modQ idx M
    addQ maskedBase (addQ (mulQ (addQ (mulQ s outW) o) M) k)
  let cnotAct (g : Query) : Query :=
    let idx := divQ g outW
    let o := modQ g outW
    let s := divQ idx M
    let k := modQ idx M
    tableBitQ s k o
  let tMaskT := emitCNOTClock W totalCnot cnotCtrl cnotTgt cnotAct
  -- Step 6: `S * outW` parallel 3-clock parity fanins from `masked[c, 0..M-1]` into `out[c]`
  let par := emitParityFanin (addQ M (smallQuery 1)) (smallQuery 0) (smallQuery 1) M
  let parPort (c j : Query) : Query :=
    chooseEqQ j (smallQuery 0) (addQ inEnd c)
      (addQ maskedBase (addQ (mulQ c M) (subQ j (smallQuery 1))))
  let tPar := replicateCircuit Sout par W parPort
  -- Compute, parity-XOR into output, uncompute in exact reverse order
  let raw :=
    serialGen tFanIn <|
    serialGen tMaskK <|
    serialGen tZT <|
    serialGen tFanFlag <|
    serialGen tMaskT <|
    serialGen tPar <|
    serialGen tMaskT <|
    serialGen tFanFlag <|
    serialGen tZT <|
    serialGen tMaskK tFanIn
  MainUniform.compileStep.comp raw

set_option maxHeartbeats 2400000 in
theorem emitParallelTableLookup_exact (S_Q inW_Q M_Q outW_Q : Query)
    (tableBitQ : Query → Query → Query → Query) (t : Input)
    {S L M outW : ℕ} (tableFn : ℕ → ℕ → ℕ → Bool)
    (hS : S_Q.eval t 0 = S) (hL : inW_Q.eval t 0 = L)
    (hM : M_Q.eval t 0 = M) (houtW : outW_Q.eval t 0 = outW)
    (hMfit : M ≤ 2 ^ L)
    (htable : ∀ (sQ kQ oQ : Query) (i : ℕ),
      sQ.eval t i < S → kQ.eval t i < M → oQ.eval t i < outW →
      (tableBitQ sQ kQ oQ).eval t i = (tableFn (sQ.eval t i) (kQ.eval t i) (oQ.eval t i)).toNat) :
    ∃ (W : ℕ) (fits : S * L + S * outW ≤ W) (p : Program (Fin W)),
      read ((emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (S * L + S * outW)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ parallelLookupWord S L M outW tableFn) := by
  let S_c := constQ S_Q
  let L_c := constQ inW_Q
  let M_c := constQ M_Q
  let outW_c := constQ outW_Q
  have hS' : S_c.eval t 0 = S := by rw [constQ_eval, hS]
  have hL' : L_c.eval t 0 = L := by rw [constQ_eval, hL]
  have hM' : M_c.eval t 0 = M := by rw [constQ_eval, hM]
  have houtW' : outW_c.eval t 0 = outW := by rw [constQ_eval, houtW]
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact L_c t hL'
  obtain ⟨clZT, hbytesZT, _⟩ := decodedWidthSource (emitZeroTest L_c) t pZT hZT_read
  have hWzt : (declaredCircuitWidth (emitZeroTest L_c)).eval t 0 = W_zt :=
    declaredCircuitWidth_coded _ t ⟨W_zt, clZT⟩ hbytesZT 0
  obtain ⟨pPar, hPar_read, hPar_dep, _, hPar_act⟩ :=
    emitParityFanin_read (addQ M_c (smallQuery 1)) (smallQuery 0) (smallQuery 1) M_c t
      (W := M + 1) (tgt := 0) (base := 1) (len := M)
      (by simp only [addQ_eval, smallQuery_eval, hM']) (smallQuery_eval 0 t 0)
      (smallQuery_eval 1 t 0) hM' (by omega) (by omega) (by omega)
  let SL := S * L
  let SM := S * M
  let Sout := S * outW
  let inEnd := SL
  let dataW := inEnd + Sout
  let inCopyBase := dataW
  let flagBase := inCopyBase + SL * M
  let ztScr := W_zt - (L + 1)
  let ztScrBase := flagBase + SM
  let flagCopyBase := ztScrBase + SM * ztScr
  let maskedBase := flagCopyBase + SM * outW
  let W_raw := maskedBase + Sout * M
  have hWzt_eq : W_zt = L + 1 + ztScr := by omega
  let SL_Q := mulQ S_c L_c
  let SM_Q := mulQ S_c M_c
  let Sout_Q := mulQ S_c outW_c
  let dataW_Q := addQ SL_Q Sout_Q
  let flagBase_Q := addQ dataW_Q (mulQ SL_Q M_c)
  let ztScr_Q := subQ (constQ (declaredCircuitWidth (emitZeroTest L_c))) (addQ L_c (smallQuery 1))
  let ztScrBase_Q := addQ flagBase_Q SM_Q
  let flagCopyBase_Q := addQ ztScrBase_Q (mulQ SM_Q ztScr_Q)
  let maskedBase_Q := addQ flagCopyBase_Q (mulQ SM_Q outW_c)
  let W_raw_Q := addQ maskedBase_Q (mulQ Sout_Q M_c)
  have hQ (i : ℕ) :
      S_c.eval t i = S ∧ L_c.eval t i = L ∧ M_c.eval t i = M ∧ outW_c.eval t i = outW ∧
      SL_Q.eval t i = SL ∧ SM_Q.eval t i = SM ∧ Sout_Q.eval t i = Sout ∧
      dataW_Q.eval t i = dataW ∧ flagBase_Q.eval t i = flagBase ∧ ztScr_Q.eval t i = ztScr ∧
      ztScrBase_Q.eval t i = ztScrBase ∧ flagCopyBase_Q.eval t i = flagCopyBase ∧
      maskedBase_Q.eval t i = maskedBase ∧ W_raw_Q.eval t i = W_raw := by
    have h1 : S_c.eval t i = S := by rw [constQ_eval, hS]
    have h2 : L_c.eval t i = L := by rw [constQ_eval, hL]
    have h3 : M_c.eval t i = M := by rw [constQ_eval, hM]
    have h4 : outW_c.eval t i = outW := by rw [constQ_eval, houtW]
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [SL_Q, SM_Q, Sout_Q, dataW_Q, flagBase_Q, ztScr_Q, ztScrBase_Q,
      flagCopyBase_Q, maskedBase_Q, W_raw_Q, addQ_eval, subQ_eval, mulQ_eval, constQ_eval,
      smallQuery_eval, h1, h2, h3, h4, hWzt] <;> rfl
  have hW_0 : W_raw_Q.eval t 0 = W_raw := (hQ 0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSL_0 : SL_Q.eval t 0 = SL := (hQ 0).2.2.2.2.1
  have hSM_0 : SM_Q.eval t 0 = SM := (hQ 0).2.2.2.2.2.1
  have hSout_0 : Sout_Q.eval t 0 = Sout := (hQ 0).2.2.2.2.2.2.1
  -- Step 1: `tFanIn`
  obtain ⟨lFanIn, hFanIn_read, _, hFanIn_act⟩ :=
    emitRangeFanout_read W_raw_Q SL_Q id (fun g => addQ dataW_Q (mulQ g M_c)) (fun _ => M_c) t
      id (fun g => inCopyBase + g * M) (fun _ => M) hW_0 hSL_0
      (fun _ _ _ => rfl)
      (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, (hQ i).2.2.2.2.2.2.2.1, (hQ i).2.2.1]; rfl)
      (fun _ i _ => (hQ i).2.2.1)
      (fun j hj => by dsimp; omega)
      (fun j hj => by
        have hmul : (j + 1) * M ≤ SL * M := Nat.mul_le_mul_right M hj
        rw [Nat.succ_mul] at hmul; omega)
      (fun j hj => by dsimp; omega)
      (fun j₁ j₂ h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, fun q hq => by
        rcases hq with ⟨a1, a2, b1, b2⟩
        have h12 : j₁ < j₂ ∨ j₂ < j₁ := by omega
        rcases h12 with hlt | hlt
        · have : (j₁ + 1) * M ≤ j₂ * M := Nat.mul_le_mul_right M hlt
          rw [Nat.succ_mul] at this; omega
        · have : (j₂ + 1) * M ≤ j₁ * M := Nat.mul_le_mul_right M hlt
          rw [Nat.succ_mul] at this; omega⟩)
  -- Step 2: `tMaskK`
  let maskKFn : Fin W_raw → Bool := fun q =>
    if inCopyBase ≤ q.val ∧ q.val < flagBase then
      ((q.val - inCopyBase) % M).testBit (((q.val - inCopyBase) / M) % L)
    else false
  let maskK_Q (q : Query) : Query :=
    chooseLtQ q dataW_Q (smallQuery 0)
      (chooseLtQ q flagBase_Q
        (testBitQ (modQ (subQ q dataW_Q) M_c) (modQ (divQ (subQ q dataW_Q) M_c) L_c))
        (smallQuery 0))
  obtain ⟨pMaskK, hMaskK_read, hMaskK_dep, _, hMaskK_act⟩ :=
    emitMaskX_read W_raw_Q maskK_Q t maskKFn hW_0 (fun gQ i hlt => by
      simp only [maskK_Q, chooseLtQ_eval, smallQuery_eval, (hQ i).2.2.2.2.2.2.2.1,
        (hQ i).2.2.2.2.2.2.2.2.1, maskKFn]
      by_cases h1 : gQ.eval t i < inCopyBase
      · rw [ite_eq_left h1, ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right h1]
        by_cases h2 : gQ.eval t i < flagBase
        · rw [ite_eq_left h2, ite_eq_left (by omega), testBitQ_eval]
          simp only [modQ_eval, divQ_eval, subQ_eval, (hQ i).2.2.2.2.2.2.2.1, (hQ i).2.2.1, (hQ i).2.1]
          rfl
        · rw [ite_eq_right h2, ite_eq_right (by omega)]; rfl)
  -- Step 3: `tZT`
  have hMpos_of_SM : ∀ idx : Fin SM, 0 < M := fun idx => pos_right_of_lt_mul idx.isLt
  have hzt_lt (idx : Fin SM) (j : Fin W_zt) :
      (if j.val < L then inCopyBase + ((idx.val / M) * L + j.val) * M + idx.val % M
       else if j.val = L then flagBase + idx.val
       else ztScrBase + idx.val * ztScr + (j.val - (L + 1))) < W_raw := by
    have hMpos := hMpos_of_SM idx
    have hs : idx.val / M < S := (Nat.div_lt_iff_lt_mul hMpos).mpr idx.isLt
    have hk : idx.val % M < M := Nat.mod_lt _ hMpos
    split_ifs with h1 h2
    · have h1m : (idx.val / M + 1) * L ≤ SL := Nat.mul_le_mul_right L hs
      rw [Nat.succ_mul] at h1m
      have h2m : ((idx.val / M) * L + j.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at h2m
      omega
    · omega
    · have h3m : (idx.val + 1) * ztScr ≤ SM * ztScr := Nat.mul_le_mul_right ztScr idx.isLt
      rw [Nat.succ_mul] at h3m
      have hj := j.isLt; omega
  let ztAddr (idx j : ℕ) : ℕ :=
    if j < L then inCopyBase + ((idx / M) * L + j) * M + idx % M
    else if j = L then flagBase + idx
    else ztScrBase + idx * ztScr + (j - (L + 1))
  let eZT (idx : Fin SM) : Fin W_zt ↪ Fin W_raw :=
    ⟨fun j => ⟨ztAddr idx.val j.val, hzt_lt idx j⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [ztAddr] at hv
      have hMpos := hMpos_of_SM idx
      have hk : idx.val % M < M := Nat.mod_lt _ hMpos
      have hs : idx.val / M < S := (Nat.div_lt_iff_lt_mul hMpos).mpr idx.isLt
      have h1m : (idx.val / M + 1) * L ≤ SL := Nat.mul_le_mul_right L hs
      rw [Nat.succ_mul] at h1m
      split_ifs at hv with ha1 hb1 hb2 ha2 hb3 hb4 ha3 hb5
      · have heq : ((idx.val / M) * L + a.val) * M = ((idx.val / M) * L + b.val) * M := by omega
        have heq2 := Nat.eq_of_mul_eq_mul_right hMpos heq
        exact Fin.ext (by omega)
      · have h2m : ((idx.val / M) * L + a.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h2m; omega
      · have h2m : ((idx.val / M) * L + a.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h2m; omega
      · have h2m : ((idx.val / M) * L + b.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h2m; omega
      · exact Fin.ext (by omega)
      · omega
      · have h2m : ((idx.val / M) * L + b.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h2m; omega
      · omega
      · exact Fin.ext (by omega)⟩
  have heZT_disj : ∀ idx₁ idx₂ : Fin SM, idx₁ ≠ idx₂ → ∀ a b, eZT idx₁ a ≠ eZT idx₂ b := by
    intro idx₁ idx₂ hne a b heq
    have hv := congrArg Fin.val heq; dsimp [eZT, ztAddr] at hv
    have hMpos := hMpos_of_SM idx₁
    have hs1 : idx₁.val / M < S := (Nat.div_lt_iff_lt_mul hMpos).mpr idx₁.isLt
    have hs2 : idx₂.val / M < S := (Nat.div_lt_iff_lt_mul hMpos).mpr idx₂.isLt
    have hk1 : idx₁.val % M < M := Nat.mod_lt _ hMpos
    have hk2 : idx₂.val % M < M := Nat.mod_lt _ hMpos
    have h1m : (idx₁.val / M + 1) * L ≤ SL := Nat.mul_le_mul_right L hs1
    have h2m : (idx₂.val / M + 1) * L ≤ SL := Nat.mul_le_mul_right L hs2
    rw [Nat.succ_mul] at h1m h2m
    split_ifs at hv with ha1 hb1 hb2 ha2 hb3 hb4 ha3 hb5
    · have hrel : ((idx₁.val / M) * L + a.val) * M + idx₁.val % M =
          ((idx₂.val / M) * L + b.val) * M + idx₂.val % M := by omega
      have hmod := congrArg (· % M) hrel
      rw [Nat.mul_add_mod_of_lt hk1, Nat.mul_add_mod_of_lt hk2] at hmod
      have hdiv := congrArg (· / M) hrel
      rw [Nat.mul_comm _ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hk1, Nat.add_zero,
        Nat.mul_comm _ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hk2, Nat.add_zero] at hdiv
      have hLpos : 0 < L := by omega
      have hsdiv := congrArg (· / L) hdiv
      rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt ha1, Nat.add_zero,
        Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hb1, Nat.add_zero] at hsdiv
      have hid : idx₁.val = idx₂.val := by
        rw [← Nat.div_add_mod idx₁.val M, ← Nat.div_add_mod idx₂.val M, hsdiv, hmod]
      exact hne (Fin.ext hid)
    · have hbm : ((idx₁.val / M) * L + a.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at hbm; omega
    · have hbm : ((idx₁.val / M) * L + a.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at hbm; omega
    · have hbm : ((idx₂.val / M) * L + b.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at hbm; omega
    · exact hne (Fin.ext (by omega))
    · omega
    · have hbm : ((idx₂.val / M) * L + b.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at hbm; omega
    · omega
    · have hrel : idx₁.val * ztScr + (a.val - (L + 1)) = idx₂.val * ztScr + (b.val - (L + 1)) := by omega
      have ha_lt : a.val - (L + 1) < ztScr := by have := a.isLt; omega
      have hb_lt : b.val - (L + 1) < ztScr := by have := b.isLt; omega
      have hzpos : 0 < ztScr := by omega
      have hdiv := congrArg (· / ztScr) hrel
      rw [Nat.mul_comm _ ztScr, Nat.mul_add_div hzpos, Nat.div_eq_of_lt ha_lt, Nat.add_zero,
        Nat.mul_comm _ ztScr, Nat.mul_add_div hzpos, Nat.div_eq_of_lt hb_lt, Nat.add_zero] at hdiv
      exact hne (Fin.ext hdiv)
  let ztPort (idx j : Query) : Query :=
    chooseLtQ j L_c (addQ dataW_Q (addQ (mulQ (addQ (mulQ (divQ idx M_c) L_c) j) M_c) (modQ idx M_c)))
      (chooseEqQ j L_c (addQ flagBase_Q idx)
        (addQ ztScrBase_Q (addQ (mulQ idx ztScr_Q) (subQ j (addQ L_c (smallQuery 1))))))
  obtain ⟨hTZT_read, _⟩ := replicateCircuit_read_of_read SM_Q (emitZeroTest L_c) W_raw_Q ztPort t
    ztAddr pZT eZT heZT_disj hZT_read hSM_0 hW_0
    (fun sQ jQ i _ => by
      simp only [ztPort, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval,
        modQ_eval, smallQuery_eval, (hQ i).2.1, (hQ i).2.2.1, (hQ i).2.2.2.2.2.2.2.1,
        (hQ i).2.2.2.2.2.2.2.2.1, (hQ i).2.2.2.2.2.2.2.2.2.1, (hQ i).2.2.2.2.2.2.2.2.2.2.1,
        ztAddr, Nat.add_assoc]; rfl)
    (fun _ _ => rfl)
  -- Step 4: `tFanFlag`
  obtain ⟨lFanFlag, hFanFlag_read, _, hFanFlag_act⟩ :=
    emitRangeFanout_read W_raw_Q SM_Q (fun idx => addQ flagBase_Q idx)
      (fun idx => addQ flagCopyBase_Q (mulQ idx outW_c)) (fun _ => outW_c) t
      (fun idx => flagBase + idx) (fun idx => flagCopyBase + idx * outW) (fun _ => outW) hW_0 hSM_0
      (fun gQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.2.2.2.2.1])
      (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, (hQ i).2.2.2.2.2.2.2.2.2.2.2.1, (hQ i).2.2.2.1])
      (fun _ i _ => (hQ i).2.2.2.1)
      (fun j hj => by omega)
      (fun j hj => by
        have hmul : (j + 1) * outW ≤ SM * outW := Nat.mul_le_mul_right outW hj
        rw [Nat.succ_mul] at hmul; omega)
      (fun j hj => by omega)
      (fun j₁ j₂ h1 h2 hne => ⟨by omega, by omega, by omega, fun q hq => by
        rcases hq with ⟨a1, a2, b1, b2⟩
        have h12 : j₁ < j₂ ∨ j₂ < j₁ := by omega
        rcases h12 with hlt | hlt
        · have : (j₁ + 1) * outW ≤ j₂ * outW := Nat.mul_le_mul_right outW hlt
          rw [Nat.succ_mul] at this; omega
        · have : (j₂ + 1) * outW ≤ j₁ * outW := Nat.mul_le_mul_right outW hlt
          rw [Nat.succ_mul] at this; omega⟩)
  -- Step 5: `tMaskT`
  let totalCnot := SM * outW
  let totalCnot_Q := mulQ SM_Q outW_c
  have hTot_0 : totalCnot_Q.eval t 0 = totalCnot := by
    simp only [totalCnot_Q, mulQ_eval, hSM_0, houtW']; rfl
  let cnotCtrlFn (g : ℕ) : ℕ := flagCopyBase + g
  let cnotTgtFn (g : ℕ) : ℕ := maskedBase + (((g / outW) / M) * outW + g % outW) * M + (g / outW) % M
  let cnotActFn (g : ℕ) : Bool := tableFn ((g / outW) / M) ((g / outW) % M) (g % outW)
  have hcnot_pos : ∀ g < totalCnot, 0 < outW ∧ 0 < M := fun g hg =>
    ⟨pos_right_of_lt_mul hg,
     pos_right_of_lt_mul ((Nat.div_lt_iff_lt_mul (pos_right_of_lt_mul hg)).mpr hg)⟩
  obtain ⟨pMaskT, hMaskT_read, hMaskT_dep, _, hMaskT_act⟩ :=
    emitCNOTClock_action W_raw_Q totalCnot_Q
      (fun g => addQ flagCopyBase_Q g)
      (fun g => addQ maskedBase_Q (addQ (mulQ (addQ (mulQ (divQ (divQ g outW_c) M_c) outW_c) (modQ g outW_c)) M_c) (modQ (divQ g outW_c) M_c)))
      (fun g => tableBitQ (divQ (divQ g outW_c) M_c) (modQ (divQ g outW_c) M_c) (modQ g outW_c))
      t cnotCtrlFn cnotTgtFn cnotActFn hW_0 hTot_0
      (fun gQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
      (fun gQ i _ => by
        simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, (hQ i).2.2.1, (hQ i).2.2.2.1,
          (hQ i).2.2.2.2.2.2.2.2.2.2.2.2.1, cnotTgtFn, Nat.add_assoc])
      (fun gQ i hlt => by
        obtain ⟨ho, hMp⟩ := hcnot_pos (gQ.eval t i) hlt
        have hidx_lt : gQ.eval t i / outW < SM := (Nat.div_lt_iff_lt_mul ho).mpr hlt
        have hs_lt : (gQ.eval t i / outW) / M < S := (Nat.div_lt_iff_lt_mul hMp).mpr hidx_lt
        have hk_lt : (gQ.eval t i / outW) % M < M := Nat.mod_lt _ hMp
        have ho_lt : gQ.eval t i % outW < outW := Nat.mod_lt _ ho
        have h1 : (divQ (divQ gQ outW_c) M_c).eval t i = (gQ.eval t i / outW) / M := by
          simp only [divQ_eval, (hQ i).2.2.1, (hQ i).2.2.2.1]
        have h2 : (modQ (divQ gQ outW_c) M_c).eval t i = (gQ.eval t i / outW) % M := by
          simp only [modQ_eval, divQ_eval, (hQ i).2.2.1, (hQ i).2.2.2.1]
        have h3 : (modQ gQ outW_c).eval t i = gQ.eval t i % outW := by
          simp only [modQ_eval, (hQ i).2.2.2.1]
        rw [htable _ _ _ i (h1 ▸ hs_lt) (h2 ▸ hk_lt) (h3 ▸ ho_lt), h1, h2, h3])
      (fun j hj => by dsimp [cnotCtrlFn]; omega)
      (fun j hj => by
        obtain ⟨ho, hMp⟩ := hcnot_pos j hj
        have hidx_lt : j / outW < SM := (Nat.div_lt_iff_lt_mul ho).mpr hj
        have hs_lt : (j / outW) / M < S := (Nat.div_lt_iff_lt_mul hMp).mpr hidx_lt
        have hk_lt : (j / outW) % M < M := Nat.mod_lt _ hMp
        have ho_lt : j % outW < outW := Nat.mod_lt _ ho
        have h1m : ((j / outW) / M + 1) * outW ≤ Sout := Nat.mul_le_mul_right outW hs_lt
        rw [Nat.succ_mul] at h1m
        have h2m : (((j / outW) / M) * outW + j % outW + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h2m
        dsimp [cnotTgtFn]; omega)
      (fun j hj => by dsimp [cnotCtrlFn, cnotTgtFn]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        obtain ⟨ho, hMp⟩ := hcnot_pos j₁ h1
        refine ⟨by dsimp [cnotCtrlFn]; omega, by dsimp [cnotCtrlFn, cnotTgtFn]; omega,
          by dsimp [cnotCtrlFn, cnotTgtFn]; omega, ?_⟩
        intro heq; dsimp [cnotTgtFn] at heq
        have hrel : (((j₁ / outW) / M) * outW + j₁ % outW) * M + (j₁ / outW) % M =
            (((j₂ / outW) / M) * outW + j₂ % outW) * M + (j₂ / outW) % M := by omega
        have hk1 : (j₁ / outW) % M < M := Nat.mod_lt _ hMp
        have hk2 : (j₂ / outW) % M < M := Nat.mod_lt _ hMp
        have ho1 : j₁ % outW < outW := Nat.mod_lt _ ho
        have ho2 : j₂ % outW < outW := Nat.mod_lt _ ho
        have hmodM := congrArg (· % M) hrel
        rw [Nat.mul_add_mod_of_lt hk1, Nat.mul_add_mod_of_lt hk2] at hmodM
        have hdivM := congrArg (· / M) hrel
        rw [Nat.mul_comm _ M, Nat.mul_add_div hMp, Nat.div_eq_of_lt hk1, Nat.add_zero,
          Nat.mul_comm _ M, Nat.mul_add_div hMp, Nat.div_eq_of_lt hk2, Nat.add_zero] at hdivM
        have hmodO := congrArg (· % outW) hdivM
        rw [Nat.mul_add_mod_of_lt ho1, Nat.mul_add_mod_of_lt ho2] at hmodO
        have hdivO := congrArg (· / outW) hdivM
        rw [Nat.mul_comm _ outW, Nat.mul_add_div ho, Nat.div_eq_of_lt ho1, Nat.add_zero,
          Nat.mul_comm _ outW, Nat.mul_add_div ho, Nat.div_eq_of_lt ho2, Nat.add_zero] at hdivO
        have hidx : j₁ / outW = j₂ / outW := by
          rw [← Nat.div_add_mod (j₁ / outW) M, ← Nat.div_add_mod (j₂ / outW) M, hdivO, hmodM]
        have hj : j₁ = j₂ := by
          rw [← Nat.div_add_mod j₁ outW, ← Nat.div_add_mod j₂ outW, hidx, hmodO]
        exact hne hj)
  -- Step 6: `tPar`
  let parAddr (c j : ℕ) : ℕ := if j = 0 then inEnd + c else maskedBase + c * M + (j - 1)
  have hpar_lt (c : Fin Sout) (j : Fin (M + 1)) : parAddr c.val j.val < W_raw := by
    dsimp [parAddr]; split_ifs with h0
    · omega
    · have hcm : (c.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M c.isLt
      rw [Nat.succ_mul] at hcm; have := j.isLt; omega
  let ePar (c : Fin Sout) : Fin (M + 1) ↪ Fin W_raw :=
    ⟨fun j => ⟨parAddr c.val j.val, hpar_lt c j⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [parAddr] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  have hePar_disj : ∀ c₁ c₂ : Fin Sout, c₁ ≠ c₂ → ∀ a b, ePar c₁ a ≠ ePar c₂ b := by
    intro c₁ c₂ hne a b heq
    have hv := congrArg Fin.val heq; dsimp [ePar, parAddr] at hv
    split_ifs at hv with ha hb hb2
    · exact hne (Fin.ext (by omega))
    · omega
    · omega
    · have hrel : c₁.val * M + (a.val - 1) = c₂.val * M + (b.val - 1) := by omega
      have ha_lt : a.val - 1 < M := by have := a.isLt; omega
      have hb_lt : b.val - 1 < M := by have := b.isLt; omega
      have hMp : 0 < M := by omega
      have hdiv := congrArg (· / M) hrel
      rw [Nat.mul_comm _ M, Nat.mul_add_div hMp, Nat.div_eq_of_lt ha_lt, Nat.add_zero,
        Nat.mul_comm _ M, Nat.mul_add_div hMp, Nat.div_eq_of_lt hb_lt, Nat.add_zero] at hdiv
      exact hne (Fin.ext hdiv)
  let parM := emitParityFanin (addQ M_c (smallQuery 1)) (smallQuery 0) (smallQuery 1) M_c
  let parPort (c j : Query) : Query :=
    chooseEqQ j (smallQuery 0) (addQ SL_Q c) (addQ maskedBase_Q (addQ (mulQ c M_c) (subQ j (smallQuery 1))))
  obtain ⟨hTPar_read, _⟩ := replicateCircuit_read_of_read Sout_Q parM W_raw_Q parPort t
    parAddr pPar ePar hePar_disj hPar_read hSout_0 hW_0
    (fun sQ jQ i _ => by
      simp only [parPort, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        (hQ i).2.2.1, (hQ i).2.2.2.2.1, (hQ i).2.2.2.2.2.2.2.2.2.2.2.2.1, parAddr, Nat.add_assoc]; rfl)
    (fun _ _ => rfl)
  -- Assemble `pRaw`
  let pFanIn : Program (Fin W_raw) := [lFanIn]
  let pTZT := repProgram eZT heZT_disj pZT
  let pFanFlag : Program (Fin W_raw) := [lFanFlag]
  let pTPar := repProgram ePar hePar_disj pPar
  let pRaw := pFanIn ++ (pMaskK ++ (pTZT ++ (pFanFlag ++ (pMaskT ++
    (pTPar ++ (pMaskT ++ (pFanFlag ++ (pTZT ++ (pMaskK ++ pFanIn)))))))))
  have hRaw_read :
      read ((serialGen (emitRangeFanout W_raw_Q SL_Q id (fun g => addQ dataW_Q (mulQ g M_c)) (fun _ => M_c)) <|
        serialGen (emitMaskX W_raw_Q maskK_Q) <|
        serialGen (replicateCircuit SM_Q (emitZeroTest L_c) W_raw_Q ztPort) <|
        serialGen (emitRangeFanout W_raw_Q SM_Q (fun idx => addQ flagBase_Q idx)
          (fun idx => addQ flagCopyBase_Q (mulQ idx outW_c)) (fun _ => outW_c)) <|
        serialGen (emitCNOTClock W_raw_Q totalCnot_Q
          (fun g => addQ flagCopyBase_Q g)
          (fun g => addQ maskedBase_Q (addQ (mulQ (addQ (mulQ (divQ (divQ g outW_c) M_c) outW_c) (modQ g outW_c)) M_c) (modQ (divQ g outW_c) M_c)))
          (fun g => tableBitQ (divQ (divQ g outW_c) M_c) (modQ (divQ g outW_c) M_c) (modQ g outW_c))) <|
        serialGen (replicateCircuit Sout_Q parM W_raw_Q parPort) <|
        serialGen (emitCNOTClock W_raw_Q totalCnot_Q
          (fun g => addQ flagCopyBase_Q g)
          (fun g => addQ maskedBase_Q (addQ (mulQ (addQ (mulQ (divQ (divQ g outW_c) M_c) outW_c) (modQ g outW_c)) M_c) (modQ (divQ g outW_c) M_c)))
          (fun g => tableBitQ (divQ (divQ g outW_c) M_c) (modQ (divQ g outW_c) M_c) (modQ g outW_c))) <|
        serialGen (emitRangeFanout W_raw_Q SM_Q (fun idx => addQ flagBase_Q idx)
          (fun idx => addQ flagCopyBase_Q (mulQ idx outW_c)) (fun _ => outW_c)) <|
        serialGen (replicateCircuit SM_Q (emitZeroTest L_c) W_raw_Q ztPort) <|
        serialGen (emitMaskX W_raw_Q maskK_Q)
          (emitRangeFanout W_raw_Q SL_Q id (fun g => addQ dataW_Q (mulQ g M_c)) (fun _ => M_c))).output t).toList =
      some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hFanIn_read <|
    serialGen_read _ _ t W_raw _ _ hMaskK_read <|
    serialGen_read _ _ t W_raw _ _ hTZT_read <|
    serialGen_read _ _ t W_raw _ _ hFanFlag_read <|
    serialGen_read _ _ t W_raw _ _ hMaskT_read <|
    serialGen_read _ _ t W_raw _ _ hTPar_read <|
    serialGen_read _ _ t W_raw _ _ hMaskT_read <|
    serialGen_read _ _ t W_raw _ _ hFanFlag_read <|
    serialGen_read _ _ t W_raw _ _ hTZT_read <|
    serialGen_read _ _ t W_raw _ _ hMaskK_read hFanIn_read
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd : depth pRaw = 2 * depth pZT + 17 := by
      simp only [pRaw, pFanIn, pTZT, pFanFlag, pTPar, depth, List.length_append, List.length_singleton]
      have d1 : pMaskK.length = 4 := hMaskK_dep
      have d2 : (repProgram eZT heZT_disj pZT).length = pZT.length := repProgram_depth eZT heZT_disj pZT
      have d3 : pMaskT.length = 1 := hMaskT_dep
      have d4 : (repProgram ePar hePar_disj pPar).length = 3 :=
        (repProgram_depth ePar hePar_disj pPar).trans hPar_dep
      omega
    have hZT' : depth pZT ≤ MainUniform.uniformDepthBound := hZT_dep
    generalize hH : MainUniform.uniformDepthBound = Hvar at hZT'
    exact le_stepDepthCap_of_linear (h := Hvar) (by omega) hH.symm
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitParallelTableLookup, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw (φ ∘ parallelLookupWord S L M outW tableFn) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define exact step involutions on `Fin W_raw → Bool`
  let fFanIn : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ g : Fin SL, inCopyBase + g.val * M ≤ q.val ∧ q.val < inCopyBase + g.val * M + M then
      xor (x q) (x ⟨h.choose.val, by omega⟩)
    else x q
  let fMaskK : (Fin W_raw → Bool) → Fin W_raw → Bool := maskFlipWord maskKFn
  let fZT : (Fin W_raw → Bool) → Fin W_raw → Bool := repPlacedWord fitsZT eZT (zeroTestWord L)
  let fFanFlag : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ idx : Fin SM, flagCopyBase + idx.val * outW ≤ q.val ∧ q.val < flagCopyBase + idx.val * outW + outW then
      xor (x q) (x ⟨flagBase + h.choose.val, by omega⟩)
    else x q
  let fMaskT : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ g : Fin totalCnot, cnotActFn g.val = true ∧ cnotTgtFn g.val = q.val then
      xor (x q) (x ⟨cnotCtrlFn h.choose.val, by dsimp [cnotCtrlFn]; omega⟩)
    else x q
  let fParWord : (Fin (M + 1) → Bool) → Fin (M + 1) → Bool := fun v =>
    Function.update v ⟨0, Nat.succ_pos M⟩
      (xor (v ⟨0, Nat.succ_pos M⟩) ((List.finRange M).foldl (fun acc j => xor acc (v ⟨1 + j.val, by omega⟩)) false))
  let fPar : (Fin W_raw → Bool) → Fin W_raw → Bool := repPlacedWord (le_refl (M + 1)) ePar fParWord
  -- Pointwise characterization of each step
  have hfFanIn_at (x : Fin W_raw → Bool) (q : Fin W_raw) :
      fFanIn x q = if h : inCopyBase ≤ q.val ∧ q.val < flagBase then
          xor (x q) (x ⟨(q.val - inCopyBase) / M, by
            have hMp : 0 < M := pos_right_of_lt_mul (show q.val - inCopyBase < SL * M by omega)
            have hlt : (q.val - inCopyBase) / M < SL := (Nat.div_lt_iff_lt_mul hMp).mpr (by omega)
            omega⟩)
        else x q := by
    dsimp [fFanIn]
    by_cases hq : inCopyBase ≤ q.val ∧ q.val < flagBase
    · have hMp : 0 < M := pos_right_of_lt_mul (show q.val - inCopyBase < SL * M by omega)
      let g0 := (q.val - inCopyBase) / M
      have hg0_lt : g0 < SL := (Nat.div_lt_iff_lt_mul hMp).mpr (by omega)
      have hdm : g0 * M + (q.val - inCopyBase) % M = q.val - inCopyBase := Nat.div_add_mod' (q.val - inCopyBase) M
      have hrm : (q.val - inCopyBase) % M < M := Nat.mod_lt (q.val - inCopyBase) hMp
      have hex : ∃ g : Fin SL, inCopyBase + g.val * M ≤ q.val ∧ q.val < inCopyBase + g.val * M + M :=
        ⟨⟨g0, hg0_lt⟩, by change inCopyBase + g0 * M ≤ q.val; omega, by change q.val < inCopyBase + g0 * M + M; omega⟩
      have hch : hex.choose.val = g0 := by
        have h1 := hex.choose_spec
        have hlt1 : q.val - inCopyBase - hex.choose.val * M < M := by omega
        have hdiv := congrArg (· / M) (show q.val - inCopyBase = hex.choose.val * M + (q.val - inCopyBase - hex.choose.val * M) by omega)
        rw [mul_add_div_right_eq hlt1] at hdiv
        exact hdiv.symm
      rw [dite_eq_left hex, dite_eq_left hq]
      exact congrArg (xor (x q)) (congrArg x (Fin.ext hch))
    · have hno : ¬ ∃ g : Fin SL, inCopyBase + g.val * M ≤ q.val ∧ q.val < inCopyBase + g.val * M + M := by
        rintro ⟨g, h1, h2⟩
        have hmul : (g.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M g.isLt
        rw [Nat.succ_mul] at hmul; omega
      rw [dite_eq_right hno, dite_eq_right hq]
  have hfFanIn_outside (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (inCopyBase ≤ q.val ∧ q.val < flagBase)) :
      fFanIn x q = x q := by
    rw [hfFanIn_at, dite_eq_right hq]
  have hfMaskK_outside (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (inCopyBase ≤ q.val ∧ q.val < flagBase)) :
      fMaskK x q = x q := by
    dsimp [fMaskK, maskFlipWord, maskKFn]; rw [ite_eq_right hq, Bool.xor_false]
  have hfZT_at_flag (x : Fin W_raw → Bool) (idx : Fin SM) :
      fZT x ⟨flagBase + idx.val, by omega⟩ =
        xor (x ⟨flagBase + idx.val, by omega⟩)
          (decide (∀ b : Fin L, x ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by
            have hMp := hMpos_of_SM idx
            have hs := (Nat.div_lt_iff_lt_mul hMp).mpr idx.isLt
            have hk := Nat.mod_lt idx.val hMp
            have h1 := Nat.mul_le_mul_right L hs; rw [Nat.succ_mul] at h1
            have h2 := Nat.mul_le_mul_right M (show (idx.val / M) * L + b.val < SL by have := b.isLt; omega)
            rw [Nat.succ_mul] at h2; omega⟩ = false)) := by
    have he : eZT idx ⟨L, by omega⟩ = ⟨flagBase + idx.val, by omega⟩ := by
      apply Fin.ext; dsimp [eZT, ztAddr]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    dsimp only [fZT]; rw [← he, repPlacedWord_at_data fitsZT eZT heZT_disj _ x idx ⟨L, by omega⟩]
    dsimp [zeroTestWord]; rw [Function.update_self, he]
    apply congrArg (xor _)
    refine decide_eq_decide.mpr (forall_congr' fun b => ?_)
    have heb : eZT idx ⟨b.val, by omega⟩ =
        ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by
          have hMp := hMpos_of_SM idx
          have hs := (Nat.div_lt_iff_lt_mul hMp).mpr idx.isLt
          have hk := Nat.mod_lt idx.val hMp
          have h1 := Nat.mul_le_mul_right L hs; rw [Nat.succ_mul] at h1
          have h2 := Nat.mul_le_mul_right M (show (idx.val / M) * L + b.val < SL by have := b.isLt; omega)
          rw [Nat.succ_mul] at h2; omega⟩ := by
      apply Fin.ext; dsimp [eZT, ztAddr]; rw [ite_eq_left b.isLt]
    rw [heb]
  have hfZT_outside_flag (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (flagBase ≤ q.val ∧ q.val < ztScrBase)) : fZT x q = x q := by
    by_cases hmem : ∃ u : Fin SM × Fin (L + 1), eZT u.1 ⟨u.2.val, u.2.isLt.trans_le fitsZT⟩ = q
    · obtain ⟨⟨idx, i⟩, rfl⟩ := hmem
      by_cases hi : i.val < L
      · dsimp only [fZT]; rw [repPlacedWord_at_data fitsZT eZT heZT_disj _ x idx i]
        dsimp [zeroTestWord]
        rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · exfalso; apply hq; dsimp [eZT, ztAddr]
        have hiL : i.val = L := by omega
        rw [ite_eq_right (by omega), ite_eq_left hiL]; omega
    · dsimp only [fZT, repPlacedWord]; rw [dite_eq_right hmem]
  have hfFanFlag_at (x : Fin W_raw → Bool) (q : Fin W_raw) :
      fFanFlag x q = if h : flagCopyBase ≤ q.val ∧ q.val < maskedBase then
          xor (x q) (x ⟨flagBase + (q.val - flagCopyBase) / outW, by
            have ho : 0 < outW := pos_right_of_lt_mul (show q.val - flagCopyBase < SM * outW by omega)
            have hlt : (q.val - flagCopyBase) / outW < SM := (Nat.div_lt_iff_lt_mul ho).mpr (by omega)
            omega⟩)
        else x q := by
    dsimp [fFanFlag]
    by_cases hq : flagCopyBase ≤ q.val ∧ q.val < maskedBase
    · have ho : 0 < outW := pos_right_of_lt_mul (show q.val - flagCopyBase < SM * outW by omega)
      let idx0 := (q.val - flagCopyBase) / outW
      have hidx0 : idx0 < SM := (Nat.div_lt_iff_lt_mul ho).mpr (by omega)
      have hdm : idx0 * outW + (q.val - flagCopyBase) % outW = q.val - flagCopyBase := Nat.div_add_mod' (q.val - flagCopyBase) outW
      have hrm : (q.val - flagCopyBase) % outW < outW := Nat.mod_lt (q.val - flagCopyBase) ho
      have hex : ∃ idx : Fin SM, flagCopyBase + idx.val * outW ≤ q.val ∧ q.val < flagCopyBase + idx.val * outW + outW :=
        ⟨⟨idx0, hidx0⟩, by change flagCopyBase + idx0 * outW ≤ q.val; omega, by change q.val < flagCopyBase + idx0 * outW + outW; omega⟩
      have hch : hex.choose.val = idx0 := by
        have h1 := hex.choose_spec
        have hlt1 : q.val - flagCopyBase - hex.choose.val * outW < outW := by omega
        have hdiv := congrArg (· / outW) (show q.val - flagCopyBase = hex.choose.val * outW + (q.val - flagCopyBase - hex.choose.val * outW) by omega)
        rw [mul_add_div_right_eq hlt1] at hdiv
        exact hdiv.symm
      rw [dite_eq_left hex, dite_eq_left hq]
      exact congrArg (xor (x q)) (congrArg x (Fin.ext (by dsimp; omega)))
    · have hno : ¬ ∃ idx : Fin SM, flagCopyBase + idx.val * outW ≤ q.val ∧ q.val < flagCopyBase + idx.val * outW + outW := by
        rintro ⟨idx, h1, h2⟩
        have hmul : (idx.val + 1) * outW ≤ SM * outW := Nat.mul_le_mul_right outW idx.isLt
        rw [Nat.succ_mul] at hmul; omega
      rw [dite_eq_right hno, dite_eq_right hq]
  have hfFanFlag_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (flagCopyBase ≤ q.val ∧ q.val < maskedBase)) : fFanFlag x q = x q := by
    rw [hfFanFlag_at, dite_eq_right hq]
  have hfMaskT_at_masked (x : Fin W_raw → Bool) (c : Fin Sout) (k : Fin M) :
      fMaskT x ⟨maskedBase + c.val * M + k.val, by
        have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩ =
        xor (x ⟨maskedBase + c.val * M + k.val, by
          have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩)
          (if tableFn (c.val / outW) k.val (c.val % outW) then
            x ⟨flagCopyBase + ((c.val / outW) * M + k.val) * outW + c.val % outW, by
              have ho : 0 < outW := pos_right_of_lt_mul c.isLt
              have hs : c.val / outW < S := (Nat.div_lt_iff_lt_mul ho).mpr c.isLt
              have h1 := Nat.mul_le_mul_right M hs; rw [Nat.succ_mul] at h1
              have h2 := Nat.mul_le_mul_right outW (show (c.val / outW) * M + k.val < SM by have := k.isLt; omega)
              rw [Nat.succ_mul] at h2; have := Nat.mod_lt c.val ho; omega⟩
           else false) := by
    have ho : 0 < outW := pos_right_of_lt_mul c.isLt
    have hMp : 0 < M := Nat.zero_lt_of_lt k.isLt
    have hs : c.val / outW < S := (Nat.div_lt_iff_lt_mul ho).mpr c.isLt
    have ho_lt : c.val % outW < outW := Nat.mod_lt _ ho
    have hidx_lt : (c.val / outW) * M + k.val < SM := by
      have h1 := Nat.mul_le_mul_right M hs; rw [Nat.succ_mul] at h1; omega
    let g0 := ((c.val / outW) * M + k.val) * outW + c.val % outW
    have hg0_lt : g0 < totalCnot := by
      have h2 := Nat.mul_le_mul_right outW hidx_lt; rw [Nat.succ_mul] at h2; dsimp [g0, totalCnot]; omega
    have hg0_divO : g0 / outW = (c.val / outW) * M + k.val := mul_add_div_right_eq ho_lt
    have hg0_modO : g0 % outW = c.val % outW := Nat.mul_add_mod_of_lt ho_lt
    have hg0_divM : (g0 / outW) / M = c.val / outW := by
      rw [hg0_divO]; exact mul_add_div_right_eq k.isLt
    have hg0_modM : (g0 / outW) % M = k.val := by
      rw [hg0_divO]; exact Nat.mul_add_mod_of_lt k.isLt
    have hg0_tgt : cnotTgtFn g0 = maskedBase + c.val * M + k.val := by
      dsimp [cnotTgtFn]; rw [hg0_divM, hg0_modO, hg0_modM, Nat.div_add_mod']
    have huniq_g : ∀ g : ℕ, cnotTgtFn g = maskedBase + c.val * M + k.val → g = g0 := by
      intro g htgt
      have hrel : (((g / outW) / M) * outW + g % outW) * M + (g / outW) % M = c.val * M + k.val := by
        dsimp [cnotTgtFn] at htgt; omega
      have hgm := congrArg (· % M) hrel
      rw [Nat.mul_add_mod_of_lt (Nat.mod_lt _ hMp), Nat.mul_add_mod_of_lt k.isLt] at hgm
      have hgd := congrArg (· / M) hrel
      rw [mul_add_div_right_eq (Nat.mod_lt _ hMp), mul_add_div_right_eq k.isLt] at hgd
      have hgo := congrArg (· % outW) hgd
      rw [Nat.mul_add_mod_of_lt (Nat.mod_lt _ ho)] at hgo
      have hgs := congrArg (· / outW) hgd
      rw [mul_add_div_right_eq (Nat.mod_lt _ ho)] at hgs
      have hidx_eq : g / outW = (c.val / outW) * M + k.val := by
        rw [← Nat.div_add_mod' (g / outW) M, hgs, hgm]
      rw [← Nat.div_add_mod' g outW, hidx_eq, hgo]
    dsimp [fMaskT]
    cases htb : tableFn (c.val / outW) k.val (c.val % outW)
    · rw [ite_eq_right (by decide), Bool.xor_false]
      have hno : ¬ ∃ g : Fin totalCnot, cnotActFn g.val = true ∧ cnotTgtFn g.val = maskedBase + c.val * M + k.val := by
        rintro ⟨g, hact, htgt⟩
        rw [huniq_g g.val htgt] at hact
        dsimp [cnotActFn] at hact
        rw [hg0_divM, hg0_modM, hg0_modO, htb] at hact; cases hact
      rw [dite_eq_right hno]
    · rw [ite_eq_left rfl]
      have hex : ∃ g : Fin totalCnot, cnotActFn g.val = true ∧ cnotTgtFn g.val = maskedBase + c.val * M + k.val :=
        ⟨⟨g0, hg0_lt⟩, by dsimp [cnotActFn]; rw [hg0_divM, hg0_modM, hg0_modO, htb], hg0_tgt⟩
      have hch : hex.choose.val = g0 := huniq_g hex.choose.val hex.choose_spec.2
      rw [dite_eq_left hex]
      apply congrArg (xor _); apply congrArg x; apply Fin.ext
      dsimp [cnotCtrlFn]; rw [hch]; dsimp [g0]; omega
  have hfMaskT_outside (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val < maskedBase) :
      fMaskT x q = x q := by
    dsimp [fMaskT]
    have hno : ¬ ∃ g : Fin totalCnot, cnotActFn g.val = true ∧ cnotTgtFn g.val = q.val := by
      rintro ⟨g, _, htgt⟩; dsimp [cnotTgtFn] at htgt; omega
    rw [dite_eq_right hno]
  have hfPar_at_out (x : Fin W_raw → Bool) (c : Fin Sout) :
      fPar x ⟨inEnd + c.val, by omega⟩ =
        xor (x ⟨inEnd + c.val, by omega⟩)
          ((List.finRange M).foldl (fun acc (k : Fin M) =>
            xor acc (x ⟨maskedBase + c.val * M + k.val, by
              have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩)) false) := by
    have he : ePar c ⟨0, Nat.succ_pos M⟩ = ⟨inEnd + c.val, by omega⟩ := by
      apply Fin.ext; dsimp [ePar, parAddr]
    have he0 : ePar c 0 = ⟨inEnd + c.val, by omega⟩ := he
    dsimp only [fPar]
    conv_lhs => rw [← he]
    rw [repPlacedWord_at_data (le_refl (M + 1)) ePar hePar_disj _ x c ⟨0, Nat.succ_pos M⟩]
    dsimp [fParWord]; rw [Function.update_self, he0]
    apply congrArg (xor _)
    have hstep : ∀ (ks : List (Fin M)) (init : Bool),
        ks.foldl (fun acc (j : Fin M) => xor acc (x (ePar c ⟨1 + j.val, by omega⟩))) init =
        ks.foldl (fun acc (k : Fin M) => xor acc (x ⟨maskedBase + c.val * M + k.val, by
          have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩)) init := by
      intro ks; induction ks with
      | nil => intro _; rfl
      | cons k rest ih =>
        intro init; simp only [List.foldl_cons]
        have hek : ePar c ⟨1 + k.val, by omega⟩ = ⟨maskedBase + c.val * M + k.val, by
          have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩ := by
          apply Fin.ext; dsimp [ePar, parAddr]; rw [ite_eq_right (by omega)]; omega
        rw [hek]; exact ih _
    exact hstep (List.finRange M) false
  have hfPar_outside_out (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : fPar x q = x q := by
    by_cases hmem : ∃ u : Fin Sout × Fin (M + 1), ePar u.1 u.2 = q
    · obtain ⟨⟨c, i⟩, rfl⟩ := hmem
      by_cases hi : i.val = 0
      · exfalso; apply hq; dsimp [ePar, parAddr]; rw [ite_eq_left hi]; omega
      · dsimp only [fPar]; rw [repPlacedWord_at_data (le_refl (M + 1)) ePar hePar_disj _ x c i]
        dsimp [fParWord]
        rw [Function.update_of_ne (fun h => hi (congrArg Fin.val h))]
    · dsimp only [fPar, repPlacedWord]; rw [dite_eq_right hmem]
  -- Evaluate `run pRaw (cleanPrefix fitsRaw φ)` step by step
  have hpPar_clean : ∀ ξ : Ket (Fin (M + 1)),
      run pPar (cleanPrefix (le_refl (M + 1)) ξ) = cleanPrefix (le_refl (M + 1)) (ξ ∘ fParWord) := by
    intro ξ
    have hcp (χ : Ket (Fin (M + 1))) : cleanPrefix (le_refl (M + 1)) χ = χ := by
      funext v; simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
      rw [ite_eq_left (fun a : Fin (M + 1 - (M + 1)) => Fin.elim0 (a.cast (Nat.sub_self (M + 1))))]
      exact congrArg χ (funext fun j => congrArg v (Fin.ext rfl))
    rw [hcp, hcp]; exact hPar_act ξ
  have hrun_TPar (ξ : Ket (Fin W_raw)) : run pTPar ξ = ξ ∘ fPar := by
    refine repProgram_placed_cleanPrefix_perm (le_refl (M + 1)) ePar hePar_disj pPar fParWord hpPar_clean ξ ?_
    intro _ h
    obtain ⟨_, j, hj, _⟩ := h
    exact absurd j.isLt (Nat.not_lt_of_ge hj)
  -- Track cleanliness of `ztScr` wires through the first 9 steps
  have hztScr_unch_pre (x : Fin W_raw → Bool) (idx : Fin SM) (j : Fin W_zt) (hj : L + 1 ≤ j.val) :
      fFanIn (fMaskK x) (eZT idx j) = x (eZT idx j) := by
    have hge : ztScrBase ≤ (eZT idx j).val := by
      dsimp [eZT, ztAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [hfFanIn_outside _ _ (by omega), hfMaskK_outside _ _ (by omega)]
  have hcZT1 : ∀ x : Fin W_raw → Bool,
      (∃ (idx : Fin SM) (j : Fin W_zt), L + 1 ≤ j.val ∧ x (eZT idx j) = true) →
      ((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) x = 0 := by
    intro x ⟨idx, j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    rw [ite_eq_right (fun h => by
      have hge : dataW ≤ (eZT idx j).val := by
        dsimp [eZT, ztAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have h0 := h (eZT idx j) hge
      rw [hztScr_unch_pre x idx j hj, hxt] at h0; cases h0)]
  have hcZT2 : ∀ x : Fin W_raw → Bool,
      (∃ (idx : Fin SM) (j : Fin W_zt), L + 1 ≤ j.val ∧ x (eZT idx j) = true) →
      ((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) x = 0 := by
    intro x ⟨idx, j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hval : ztScrBase ≤ (eZT idx j).val ∧ (eZT idx j).val < flagCopyBase := by
      dsimp [eZT, ztAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h1 := Nat.mul_le_mul_right ztScr idx.isLt; rw [Nat.succ_mul] at h1
      have := j.isLt; omega
    rw [ite_eq_right (fun h => by
      have h0 := h (eZT idx j) (by omega)
      rw [hztScr_unch_pre _ idx j hj,
        hfZT_outside_flag _ _ (by omega),
        hfFanFlag_outside _ _ (by omega),
        hfMaskT_outside _ _ (by omega),
        hfPar_outside_out _ _ (by omega),
        hfMaskT_outside _ _ (by omega),
        hfFanFlag_outside _ _ (by omega), hxt] at h0
      cases h0)]
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) =
      ((((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘
        fMaskT) ∘ fFanFlag) ∘ fZT) ∘ fMaskK) ∘ fFanIn := by
    have s1 : run pFanIn (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ fFanIn := hFanIn_act _
    have s2 : run pMaskK (cleanPrefix fitsRaw φ ∘ fFanIn) = (cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK := hMaskK_act _
    have s3 : run pTZT ((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) =
        ((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT :=
      repProgram_placed_cleanPrefix_perm fitsZT eZT heZT_disj pZT (zeroTestWord L) hZT_act _ hcZT1
    have s4 : run pFanFlag (((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) =
        (((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag := hFanFlag_act _
    have s5 : run pMaskT ((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) =
        ((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT := hMaskT_act _
    have s6 : run pTPar (((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) =
        (((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar := hrun_TPar _
    have s7 : run pMaskT ((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) =
        ((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT := hMaskT_act _
    have s8 : run pFanFlag (((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) =
        (((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag := hFanFlag_act _
    have s9 : run pTZT ((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) =
        ((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) ∘ fZT :=
      repProgram_placed_cleanPrefix_perm fitsZT eZT heZT_disj pZT (zeroTestWord L) hZT_act _ hcZT2
    have s10 : run pMaskK (((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) ∘ fZT) =
        (((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) ∘ fZT) ∘ fMaskK := hMaskK_act _
    have s11 : run pFanIn ((((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) ∘ fZT) ∘ fMaskK) =
        ((((((((((cleanPrefix fitsRaw φ ∘ fFanIn) ∘ fMaskK) ∘ fZT) ∘ fFanFlag) ∘ fMaskT) ∘ fPar) ∘ fMaskT) ∘ fFanFlag) ∘ fZT) ∘ fMaskK) ∘ fFanIn := hFanIn_act _
    simp only [pRaw, run_append]
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  rw [hrun_all]
  -- Pointwise check of the full 11-step involution!
  funext x; dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fFanIn x
  let y2 := fMaskK y1
  let y3 := fZT y2
  let y4 := fFanFlag y3
  let y5 := fMaskT y4
  let y6 := fPar y5
  let y7 := fMaskT y6
  let y8 := fFanFlag y7
  let y9 := fZT y8
  let y10 := fMaskK y9
  let y11 := fFanIn y10
  -- Key invariance: `fPar` only touches `[inEnd, dataW)`, so `y6` agrees with `y5` on ALL scratch wires AND input wires!
  have hy6_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y6 q = y5 q :=
    hfPar_outside_out y5 q hq
  -- Consequently `y7 = y4` on all wires outside `[inEnd, dataW)`, `y8 = y3`, `y9 = y2`, `y10 = y1`, `y11 = x`!
  have hy7_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y7 q = y4 q := by
    by_cases hm : q.val < maskedBase
    · dsimp only [y7]; rw [hfMaskT_outside y6 q hm, hy6_eq q hq]; dsimp only [y5]; exact hfMaskT_outside y4 q hm
    · have hrel : q.val - maskedBase < Sout * M := by have := q.isLt; omega
      have hMp : 0 < M := pos_right_of_lt_mul hrel
      let c : Fin Sout := ⟨(q.val - maskedBase) / M, (Nat.div_lt_iff_lt_mul hMp).mpr hrel⟩
      let k : Fin M := ⟨(q.val - maskedBase) % M, Nat.mod_lt _ hMp⟩
      have hq_fin : q = ⟨maskedBase + c.val * M + k.val, by
          have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩ := by
        apply Fin.ext; dsimp [c, k]; have := Nat.div_add_mod' (q.val - maskedBase) M; omega
      have ho : 0 < outW := pos_right_of_lt_mul c.isLt
      have hs : c.val / outW < S := (Nat.div_lt_iff_lt_mul ho).mpr c.isLt
      have h1 := Nat.mul_le_mul_right M hs; rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right outW (show (c.val / outW) * M + k.val < SM by have := k.isLt; omega)
      rw [Nat.succ_mul] at h2
      have hmod_o := Nat.mod_lt c.val ho
      rw [hq_fin]; dsimp only [y7]
      rw [hfMaskT_at_masked y6 c k, hy6_eq _ (by dsimp; omega)]
      have hctrl_eq : y6 ⟨flagCopyBase + ((c.val / outW) * M + k.val) * outW + c.val % outW, by omega⟩ =
          y4 ⟨flagCopyBase + ((c.val / outW) * M + k.val) * outW + c.val % outW, by omega⟩ := by
        rw [hy6_eq _ (by dsimp; omega)]; dsimp only [y5]; exact hfMaskT_outside y4 _ (by dsimp; omega)
      rw [hctrl_eq]; dsimp only [y5]
      rw [hfMaskT_at_masked y4 c k, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hy8_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y8 q = y3 q := by
    by_cases hf : flagCopyBase ≤ q.val ∧ q.val < maskedBase
    · have ho : 0 < outW := pos_right_of_lt_mul (show q.val - flagCopyBase < SM * outW by omega)
      have hdiv_lt : (q.val - flagCopyBase) / outW < SM := (Nat.div_lt_iff_lt_mul ho).mpr (by omega)
      have hdw_le_fb : dataW ≤ flagBase := Nat.le_add_right _ _
      have hfl_not_out : ¬ (inEnd ≤ flagBase + (q.val - flagCopyBase) / outW ∧ flagBase + (q.val - flagCopyBase) / outW < dataW) :=
        fun h => Nat.not_lt_of_ge (hdw_le_fb.trans (Nat.le_add_right _ _)) h.2
      have hfl_not_fc : ¬ (flagCopyBase ≤ flagBase + (q.val - flagCopyBase) / outW ∧ flagBase + (q.val - flagCopyBase) / outW < maskedBase) := by omega
      dsimp only [y8]; rw [hfFanFlag_at y7 q, dite_eq_left hf, hy7_eq q hq, hy7_eq _ hfl_not_out]
      dsimp only [y4]; rw [hfFanFlag_at y3 q, dite_eq_left hf, hfFanFlag_outside y3 _ hfl_not_fc,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y8]; rw [hfFanFlag_outside y7 q hf, hy7_eq q hq]; dsimp only [y4]; exact hfFanFlag_outside y3 q hf
  have hy9_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y9 q = y2 q := by
    by_cases hf : flagBase ≤ q.val ∧ q.val < ztScrBase
    · let idx : Fin SM := ⟨q.val - flagBase, by omega⟩
      have hq_fin : q = ⟨flagBase + idx.val, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      rw [hq_fin]; dsimp only [y9]; rw [hfZT_at_flag y8 idx, hy8_eq _ (by dsimp; omega)]
      have harg : (∀ b : Fin L, y8 ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by
            have hMp := hMpos_of_SM idx
            have hs := (Nat.div_lt_iff_lt_mul hMp).mpr idx.isLt
            have hk := Nat.mod_lt idx.val hMp
            have h1 := Nat.mul_le_mul_right L hs; rw [Nat.succ_mul] at h1
            have h2 := Nat.mul_le_mul_right M (show (idx.val / M) * L + b.val < SL by have := b.isLt; omega)
            rw [Nat.succ_mul] at h2; omega⟩ = false) ↔
          (∀ b : Fin L, y2 ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by
            have hMp := hMpos_of_SM idx
            have hs := (Nat.div_lt_iff_lt_mul hMp).mpr idx.isLt
            have hk := Nat.mod_lt idx.val hMp
            have h1 := Nat.mul_le_mul_right L hs; rw [Nat.succ_mul] at h1
            have h2 := Nat.mul_le_mul_right M (show (idx.val / M) * L + b.val < SL by have := b.isLt; omega)
            rw [Nat.succ_mul] at h2; omega⟩ = false) :=
        forall_congr' fun b => by
          rw [hy8_eq _ (by dsimp; omega)]; dsimp only [y3]
          have h1m : (idx.val / M + 1) * L ≤ SL := Nat.mul_le_mul_right L ((Nat.div_lt_iff_lt_mul (hMpos_of_SM idx)).mpr idx.isLt)
          rw [Nat.succ_mul] at h1m
          have h2m : ((idx.val / M) * L + b.val + 1) * M ≤ SL * M := Nat.mul_le_mul_right M (by have := b.isLt; omega)
          rw [Nat.succ_mul] at h2m
          have hk := Nat.mod_lt idx.val (hMpos_of_SM idx)
          rw [hfZT_outside_flag y2 _ (by dsimp; omega)]
      rw [decide_eq_decide.mpr harg]; dsimp only [y3]
      rw [hfZT_at_flag y2 idx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y9]; rw [hfZT_outside_flag y8 q hf, hy8_eq q hq]; dsimp only [y3]; exact hfZT_outside_flag y2 q hf
  have hy10_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y10 q = y1 q := by
    dsimp only [y10, fMaskK, maskFlipWord]
    rw [hy9_eq q hq]; dsimp only [y2, fMaskK, maskFlipWord]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hy11_eq (q : Fin W_raw) (hq : ¬ (inEnd ≤ q.val ∧ q.val < dataW)) : y11 q = x q := by
    by_cases hi : inCopyBase ≤ q.val ∧ q.val < flagBase
    · have hMp : 0 < M := pos_right_of_lt_mul (show q.val - inCopyBase < SL * M by omega)
      have hdiv_lt : (q.val - inCopyBase) / M < SL := (Nat.div_lt_iff_lt_mul hMp).mpr (by omega)
      have hin_not_out : ¬ (inEnd ≤ (q.val - inCopyBase) / M ∧ (q.val - inCopyBase) / M < dataW) := by omega
      have hin_not_ic : ¬ (inCopyBase ≤ (q.val - inCopyBase) / M ∧ (q.val - inCopyBase) / M < flagBase) := by omega
      dsimp only [y11]; rw [hfFanIn_at y10 q, dite_eq_left hi, hy10_eq q hq, hy10_eq _ hin_not_out]
      dsimp only [y1]; rw [hfFanIn_at x q, dite_eq_left hi, hfFanIn_outside x _ hin_not_ic,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y11]; rw [hfFanIn_outside y10 q hi, hy10_eq q hq]; dsimp only [y1]; exact hfFanIn_outside x q hi
  have hc_iff : (∀ q : Fin W_raw, dataW ≤ q.val → y11 q = false) ↔
      (∀ q : Fin W_raw, dataW ≤ q.val → x q = false) :=
    ⟨fun h q hq => by rw [← hy11_eq q (by omega)]; exact h q hq,
     fun h q hq => by rw [hy11_eq q (by omega)]; exact h q hq⟩
  change (if ∀ q : Fin W_raw, dataW ≤ q.val → y11 q = false then
      φ ((y11 ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) else 0) =
    (if ∀ q : Fin W_raw, dataW ≤ q.val → x q = false then
      φ (parallelLookupWord S L M outW tableFn ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl)) else 0)
  by_cases hxc : ∀ q : Fin W_raw, dataW ≤ q.val → x q = false
  · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw i
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : SL ≤ i.val
    · -- Output bit `i.val = inEnd + c`
      let c : Fin Sout := ⟨i.val - SL, by omega⟩
      have hi_fin : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨inEnd + c.val, by omega⟩ :=
        Fin.ext (by dsimp [c, inEnd]; omega)
      -- `y11 = y6` at output wire `inEnd + c`
      have hout_eq : y11 ⟨inEnd + c.val, by omega⟩ = y6 ⟨inEnd + c.val, by omega⟩ := by
        dsimp only [y11, y10, y9, y8, y7]
        rw [hfFanIn_outside _ _ (by dsimp; omega), hfMaskK_outside _ _ (by dsimp; omega),
          hfZT_outside_flag _ _ (by dsimp; omega), hfFanFlag_outside _ _ (by dsimp; omega),
          hfMaskT_outside _ _ (by dsimp; omega)]
      have hy5_out : y5 ⟨inEnd + c.val, by omega⟩ = x ⟨inEnd + c.val, by omega⟩ := by
        dsimp only [y5, y4, y3, y2, y1]
        rw [hfMaskT_outside _ _ (by dsimp; omega), hfFanFlag_outside _ _ (by dsimp; omega),
          hfZT_outside_flag _ _ (by dsimp; omega), hfMaskK_outside _ _ (by dsimp; omega),
          hfFanIn_outside _ _ (by dsimp; omega)]
      have ho : 0 < outW := pos_right_of_lt_mul c.isLt
      have hs_lt : c.val / outW < S := (Nat.div_lt_iff_lt_mul ho).mpr c.isLt
      let inWord : Fin L → Bool := fun b =>
        x ⟨(c.val / outW) * L + b.val, by
          have h1 := Nat.mul_le_mul_right L hs_lt; rw [Nat.succ_mul] at h1; have := b.isLt; omega⟩
      -- Compute `y5` at each `masked[c, k]`
      have hy5_masked (k : Fin M) :
          y5 ⟨maskedBase + c.val * M + k.val, by
            have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩ =
          (decide (wordVal inWord = k.val) && tableFn (c.val / outW) k.val (c.val % outW)) := by
        have hMp : 0 < M := Nat.zero_lt_of_lt k.isLt
        have hidx_lt : (c.val / outW) * M + k.val < SM := by
          have h1 := Nat.mul_le_mul_right M hs_lt; rw [Nat.succ_mul] at h1; omega
        let idx : Fin SM := ⟨(c.val / outW) * M + k.val, hidx_lt⟩
        have hidx_div : idx.val / M = c.val / outW := mul_add_div_right_eq k.isLt
        have hidx_mod : idx.val % M = k.val := Nat.mul_add_mod_of_lt k.isLt
        have hy4_m0 : y4 ⟨maskedBase + c.val * M + k.val, by
            have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩ = false := by
          dsimp only [y4, y3, y2, y1]
          rw [hfFanFlag_outside _ _ (by dsimp; omega), hfZT_outside_flag _ _ (by dsimp; omega),
            hfMaskK_outside _ _ (by dsimp; omega), hfFanIn_outside _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have h2 := Nat.mul_le_mul_right outW hidx_lt; rw [Nat.succ_mul] at h2
        have ho_lt := Nat.mod_lt c.val ho
        have hfc_lt : flagCopyBase + idx.val * outW + c.val % outW < maskedBase := by
          dsimp [idx]; omega
        have hy4_fc : y4 ⟨flagCopyBase + idx.val * outW + c.val % outW, by omega⟩ =
            decide (wordVal inWord = k.val) := by
          dsimp only [y4]; rw [hfFanFlag_at y3 _, dite_eq_left (by dsimp; omega)]
          have hy3_fc0 : y3 ⟨flagCopyBase + idx.val * outW + c.val % outW, by omega⟩ = false := by
            dsimp only [y3, y2, y1]
            rw [hfZT_outside_flag _ _ (by dsimp; omega), hfMaskK_outside _ _ (by dsimp; omega),
              hfFanIn_outside _ _ (by dsimp; omega)]
            exact hxc _ (by dsimp; omega)
          rw [hy3_fc0, Bool.false_xor]
          have hdiv_fc : (flagCopyBase + idx.val * outW + c.val % outW - flagCopyBase) / outW = idx.val := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left]
            exact mul_add_div_right_eq ho_lt
          have hfin_fl : (⟨flagBase + (flagCopyBase + idx.val * outW + c.val % outW - flagCopyBase) / outW, by
              have : (flagCopyBase + idx.val * outW + c.val % outW - flagCopyBase) / outW < SM := by rw [hdiv_fc]; exact hidx_lt
              omega⟩ : Fin W_raw) = ⟨flagBase + idx.val, by omega⟩ := Fin.ext (by dsimp; rw [hdiv_fc])
          rw [hfin_fl]; dsimp only [y3]; rw [hfZT_at_flag y2 idx]
          have hy2_fl0 : y2 ⟨flagBase + idx.val, by omega⟩ = false := by
            dsimp only [y2, y1]; rw [hfMaskK_outside _ _ (by dsimp; omega), hfFanIn_outside _ _ (by dsimp; omega)]
            exact hxc _ (by dsimp; omega)
          rw [hy2_fl0, Bool.false_xor]
          have hiff : (∀ b : Fin L, y2 ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by
                have h1 := Nat.mul_le_mul_right L hs_lt; rw [Nat.succ_mul] at h1
                have h2m := Nat.mul_le_mul_right M (show (idx.val / M) * L + b.val < SL by rw [hidx_div]; have := b.isLt; omega)
                rw [Nat.succ_mul] at h2m; rw [hidx_mod]; omega⟩ = false) ↔
              wordVal inWord = k.val := by
            rw [← wordVal_eq_iff_xor_false (k.isLt.trans_le hMfit) inWord]
            refine forall_congr' fun b => ?_
            have h1 := Nat.mul_le_mul_right L hs_lt; rw [Nat.succ_mul] at h1
            have hb_sl : (idx.val / M) * L + b.val < SL := by rw [hidx_div]; have := b.isLt; omega
            have h2m := Nat.mul_le_mul_right M hb_sl; rw [Nat.succ_mul] at h2m
            have hlt_fb : inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M < flagBase := by
              rw [hidx_mod]; omega
            have hrel_sub : inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M - inCopyBase =
                ((idx.val / M) * L + b.val) * M + k.val := by rw [hidx_mod]; omega
            have hmask_val : maskKFn ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by omega⟩ =
                k.val.testBit b.val := by
              dsimp only [maskKFn]
              rw [ite_eq_left (by omega), hrel_sub, Nat.mul_add_mod_of_lt k.isLt,
                mul_add_div_right_eq k.isLt, hidx_div, Nat.mul_add_mod_of_lt b.isLt]
            have hy1_val : y1 ⟨inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M, by omega⟩ =
                inWord b := by
              dsimp only [y1]; rw [hfFanIn_at x _, dite_eq_left (by dsimp only; omega)]
              have hge_dw : dataW ≤ inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M := by omega
              rw [hxc _ hge_dw, Bool.false_xor]
              have hdiv_g : (inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M - inCopyBase) / M =
                  (c.val / outW) * L + b.val := by
                rw [hrel_sub, mul_add_div_right_eq k.isLt, hidx_div]
              have hfin_in : (⟨(inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M - inCopyBase) / M, by
                  have := (Nat.div_lt_iff_lt_mul hMp).mpr (show inCopyBase + ((idx.val / M) * L + b.val) * M + idx.val % M - inCopyBase < SL * M by omega)
                  omega⟩ : Fin W_raw) = ⟨(c.val / outW) * L + b.val, by have := b.isLt; omega⟩ :=
                Fin.ext hdiv_g
              rw [hfin_in]
            dsimp only [y2, fMaskK, maskFlipWord]
            rw [hy1_val, hmask_val]
          exact decide_eq_decide.mpr hiff
        dsimp only [y5]; rw [hfMaskT_at_masked y4 c k, hy4_m0, Bool.false_xor]
        cases htb : tableFn (c.val / outW) k.val (c.val % outW)
        · simp
        · simp only [↓reduceIte, Bool.and_true]
          simpa only [idx] using hy4_fc
      rw [hi_fin, hout_eq]; dsimp only [y6]; rw [hfPar_at_out y5 c, hy5_out]
      dsimp only [parallelLookupWord]; rw [dite_eq_left hi]
      dsimp only [Function.comp_apply]; rw [hfin, hi_fin]
      apply congrArg (xor _)
      have hfold_eq : (List.finRange M).foldl (fun acc (k : Fin M) =>
          xor acc (y5 ⟨maskedBase + c.val * M + k.val, by
            have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩)) false =
          (List.finRange M).foldl (fun acc (k : Fin M) =>
            xor acc (decide (wordVal inWord = k.val) && tableFn (c.val / outW) k.val (c.val % outW))) false := by
        have hstep : ∀ (ks : List (Fin M)) (init : Bool),
            ks.foldl (fun acc (k : Fin M) => xor acc (y5 ⟨maskedBase + c.val * M + k.val, by
              have hcm := Nat.mul_le_mul_right M c.isLt; rw [Nat.succ_mul] at hcm; have := k.isLt; omega⟩)) init =
            ks.foldl (fun acc (k : Fin M) =>
              xor acc (decide (wordVal inWord = k.val) && tableFn (c.val / outW) k.val (c.val % outW))) init := by
          intro ks; induction ks with
          | nil => intro _; rfl
          | cons k rest ih => intro init; simp only [List.foldl_cons, hy5_masked k]; exact ih _
        exact hstep (List.finRange M) false
      rw [hfold_eq, foldl_xor_oneHot M (wordVal inWord) (fun k => tableFn (c.val / outW) k (c.val % outW))]
      have hword_eq : wordVal inWord =
          wordVal (fun b : Fin L =>
            x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨((i.val - SL) / outW) * L + b.val, by
              have h1 := Nat.mul_le_mul_right L hs_lt; rw [Nat.succ_mul] at h1; have := b.isLt; dsimp [c] at h1; omega⟩))) := by
        apply congrArg wordVal; funext b; dsimp [inWord, c]
        apply congrArg x; apply Fin.ext
        rw [writePrefixLayout_left_val]
      rw [hword_eq]
    · -- Input bit `i.val < SL`
      rw [hy11_eq ⟨i.val, by omega⟩ (by dsimp [inEnd]; omega)]
      dsimp only [parallelLookupWord]; rw [dite_eq_right hi]
      dsimp only [Function.comp_apply]; rw [hfin]
  · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]

theorem emitParallelTableLookup_workspace (S_Q inW_Q M_Q outW_Q : Query)
    (tableBitQ : Query → Query → Query → Query) :
    ∃ C, ∀ N, (emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ).workspaceBits N ≤
      C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitParallelTableLookup S_Q inW_Q M_Q outW_Q tableBitQ).workspaceBits_le⟩

end DepthReduction.Uniform.ShorConstDepth
