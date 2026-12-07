module

public import DepthReduction.Uniform.CatalyticQFTUniformBase
public import DepthReduction.LayeredToffoli
public import DepthReduction.Manuscript.MergeCore

/-! # Strict-Logspace Controlled Programs, Binary Averaging, and Work-Zero Reflection

This module provides three strict-logspace, constant-depth circuit combinators
needed for uniform exact Catalytic QFT:

1. `emitControlledProgram`: lifts any validated native circuit `p` on `Fin W`
   to a controlled circuit `ctrlProgram p` on `Fin (3 * W + 1)` with selector
   wire `W` (`depth = 63 * depth p`), and `emitCompiledControlled` compresses it
   back to `depth ≤ MainUniform.uniformDepthBound` via `MainUniform.compileStep`.
2. `emitBinaryAverage`: given two constant-depth (`≤ H₀`) block-encoding
   transducers `m0, m1` sharing `Words n` at `[0, 2 * n)`, emits a compiled
   (`depth ≤ H₀`) circuit whose forward and `Inverse.compact` zero-work blocks
   are `(2⁻¹ : ℂ) • (B₀ + B₁)` and `(2⁻¹ : ℂ) • (B₀† + B₁†)`.
3. `emitWorkZeroReflection`: emits a compiled (`depth ≤ H₀`) circuit reflecting
   the zero state on work wires `[dataW, dataW + workW)`.
-/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode
open ArithmeticUniform TerminalMergeReceiver SerializedCircuitSerial
open ShorParityEmit (serialGen)
open SerializedCircuitRoute SerializedScan SerializedNativeGateRows
open ShorCountTree ShorResidueSource TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open InversePaddedNative (anchor anchor_mem)
open Exact.CatalyticQFT Exact.DyadicCatalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem cleanPrefix_apply_iff {d W : ℕ} (fits : d ≤ W) (φ : Ket (Fin d)) (x : Fin W → Bool) :
    cleanPrefix fits φ x =
      if (∀ i : Fin W, d ≤ i.val → x i = false) then
        φ (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt fits⟩)
      else 0 := by
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  have hiff : (∀ r : Fin (W - d), x (writePrefixLayout d W fits (.inr r)) = false) ↔
      (∀ i : Fin W, d ≤ i.val → x i = false) := by
    constructor
    · intro h i hi
      have heq : i = writePrefixLayout d W fits (.inr ⟨i.val - d, by omega⟩) :=
        Fin.ext (by simp [writePrefixLayout, finSumFinEquiv_apply_right]; omega)
      rw [heq]; exact h _
    · intro h r
      exact h _ (by simp [writePrefixLayout, finSumFinEquiv_apply_right])
  by_cases hc : ∀ i : Fin W, d ≤ i.val → x i = false
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    congr 1
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-! ## Section 1: Semantic Controlled Native Program (`ctrlLayer`, `ctrlProgram`) -/

def ctrlWidth (W : ℕ) : ℕ := 3 * W + 1

def ctrlDataEmb (W : ℕ) : Fin W ↪ Fin (ctrlWidth W) :=
  ⟨fun q => ⟨q.val, by unfold ctrlWidth; omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val (n := ctrlWidth W)) h)⟩

def ctrlSelWire (W : ℕ) : Fin (ctrlWidth W) := ⟨W, by unfold ctrlWidth; omega⟩

def ctrlCopyWire {W : ℕ} (q : Fin W) : Fin (ctrlWidth W) :=
  ⟨W + 1 + q.val, by unfold ctrlWidth; omega⟩

def ctrlAuxWire {W : ℕ} (q : Fin W) : Fin (ctrlWidth W) :=
  ⟨2 * W + 1 + q.val, by unfold ctrlWidth; omega⟩

def ctrlFits (W : ℕ) : W + 1 ≤ ctrlWidth W := by unfold ctrlWidth; omega

/-- Helper: append a single selector bit to a `Fin W → Bool` word. -/
def snocBool {W : ℕ} (x : Fin W → Bool) (b : Bool) : Fin (W + 1) → Bool :=
  fun i => if h : i.val < W then x ⟨i.val, h⟩ else b

/-- Controlled action of a gate `g` on `Fin (W + 1)` with selector at wire `W`. -/
noncomputable def ctrlGateAct {W : ℕ} (g : Gate (Fin W)) (φ : Ket (Fin (W + 1))) :
    Ket (Fin (W + 1)) :=
  fun x =>
    if x ⟨W, Nat.lt_succ_self W⟩ then
      g.act (fun y => φ (snocBool y true)) (fun i => x ⟨i.val, by omega⟩)
    else
      φ x

/-- Controlled action of a gate list on `Fin (W + 1)` with selector at wire `W`. -/
noncomputable def ctrlSweepAct {W : ℕ} (gs : List (Gate (Fin W))) (φ : Ket (Fin (W + 1))) :
    Ket (Fin (W + 1)) :=
  fun x =>
    if x ⟨W, Nat.lt_succ_self W⟩ then
      sweep gs (fun y => φ (snocBool y true)) (fun i => x ⟨i.val, by omega⟩)
    else
      φ x

/-- Controlled action of a native program on `Fin (W + 1)` with selector at wire `W`. -/
noncomputable def ctrlAction {W : ℕ} (p : Program (Fin W)) (φ : Ket (Fin (W + 1))) :
    Ket (Fin (W + 1)) :=
  fun x =>
    if x ⟨W, Nat.lt_succ_self W⟩ then
      run p (fun y => φ (snocBool y true)) (fun i => x ⟨i.val, by omega⟩)
    else
      φ x

private theorem snocBool_true_proj {W : ℕ} (x : Fin (W + 1) → Bool)
    (h : x ⟨W, Nat.lt_succ_self W⟩ = true) :
    snocBool (fun i : Fin W => x ⟨i.val, by omega⟩) true = x := by
  funext i
  by_cases hi : i.val < W
  · simp [snocBool, hi]
  · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    subst heq; simp [snocBool, h]

private theorem ctrlSweepAct_nil {W : ℕ} (φ : Ket (Fin (W + 1))) :
    ctrlSweepAct ([] : List (Gate (Fin W))) φ = φ := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlSweepAct, h, ite_true, sweep_nil]
    exact congrArg φ (snocBool_true_proj x h)
  · simp [ctrlSweepAct, h]

private theorem ctrlSweepAct_cons {W : ℕ} (g : Gate (Fin W)) (gs : List (Gate (Fin W)))
    (φ : Ket (Fin (W + 1))) :
    ctrlSweepAct (g :: gs) φ = ctrlSweepAct gs (ctrlGateAct g φ) := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlSweepAct, h, ite_true, sweep_cons]
    congr 1
    funext y
    simp only [ctrlGateAct, snocBool, show ¬(W < W) by omega, dite_false, ite_true]
    congr 1
    funext i
    simp [i.isLt]
  · simp [ctrlSweepAct, ctrlGateAct, h]

private theorem ctrlAction_nil {W : ℕ} (φ : Ket (Fin (W + 1))) :
    ctrlAction ([] : Program (Fin W)) φ = φ := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlAction, h, ite_true, run_nil]
    exact congrArg φ (snocBool_true_proj x h)
  · simp [ctrlAction, h]

private theorem ctrlAction_cons {W : ℕ} (l : Layer (Fin W)) (p : Program (Fin W))
    (φ : Ket (Fin (W + 1))) :
    ctrlAction (l :: p) φ = ctrlAction p (ctrlSweepAct l.gates φ) := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlAction, h, ite_true, run_cons]
    congr 1
    funext y
    simp only [ctrlSweepAct, snocBool, show ¬(W < W) by omega, dite_false, ite_true]
    congr 1
    funext i
    simp [i.isLt]
  · simp [ctrlAction, ctrlSweepAct, h]

theorem ctrlAction_cancel {W : ℕ} (p : Program (Fin W)) (φ : Ket (Fin (W + 1))) :
    ctrlAction (Inverse.compact p) (ctrlAction p φ) = φ := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlAction, h, ite_true]
    have hinner : (fun y : Fin W → Bool =>
        if snocBool y true ⟨W, Nat.lt_succ_self W⟩ = true then
          run p (fun z => φ (snocBool z true)) (fun i => snocBool y true ⟨i.val, by omega⟩)
        else φ (snocBool y true)) =
        run p (fun z => φ (snocBool z true)) := by
      funext y
      simp only [snocBool, show ¬(W < W) by omega, dite_false, ite_true]
      congr 1; funext i; simp [i.isLt]
    rw [hinner, Inverse.compact_cancel]
    exact congrArg φ (snocBool_true_proj x h)
  · simp [ctrlAction, h]

theorem ctrlAction_cancel_right {W : ℕ} (p : Program (Fin W)) (φ : Ket (Fin (W + 1))) :
    ctrlAction p (ctrlAction (Inverse.compact p) φ) = φ := by
  funext x
  by_cases h : x ⟨W, Nat.lt_succ_self W⟩ = true
  · simp only [ctrlAction, h, ite_true]
    have hinner : (fun y : Fin W → Bool =>
        if snocBool y true ⟨W, Nat.lt_succ_self W⟩ = true then
          run (Inverse.compact p) (fun z => φ (snocBool z true))
            (fun i => snocBool y true ⟨i.val, by omega⟩)
        else φ (snocBool y true)) =
        run (Inverse.compact p) (fun z => φ (snocBool z true)) := by
      funext y
      simp only [snocBool, show ¬(W < W) by omega, dite_false, ite_true]
      congr 1; funext i; simp [i.isLt]
    rw [hinner, compact_cancel_right]
    exact congrArg φ (snocBool_true_proj x h)
  · simp [ctrlAction, h]

/-- 21-gate serialized Toffoli with only 1- and 2-qubit gates (splitting the
2-target fanout of `cczClocks` into two CNOTs). -/
def toffoliSerial {V : Type*} [DecidableEq V] (a b t : V)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) : List (Gate V) :=
  [.H t,
   .cnot a b ab,
   .S a, .cnot t b bt.symm,
   .cnot b a ab.symm, .cnot b t bt,
   .T a, .T b, .T t,
   .S b, .cnot t a at'.symm,
   .T a, .cnot b t bt,
   .S t, .cnot a b ab,
   .S b, .cnot t a at'.symm,
   .T a, .T b, .T t,
   .H t]

theorem toffoliSerial_length {V : Type*} [DecidableEq V] (a b t : V)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    (toffoliSerial a b t ab at' bt).length = 21 := rfl

theorem toffoliSerial_support {V : Type*} [DecidableEq V] (a b t : V)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) {g : Gate V}
    (hg : g ∈ toffoliSerial a b t ab at' bt) :
    g.support ⊆ ({a, b, t} : Finset V) := by
  simp only [toffoliSerial, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro x hx <;> simp [Gate.support] at hx ⊢ <;> tauto

private theorem fanout_pair_eq_cnots {V : Type*} [DecidableEq V] (a b t : V)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (ψ : Ket V) :
    (Gate.fanout b {a, t} (by simp [ab.symm, bt])).act ψ =
      (Gate.cnot b t bt).act ((Gate.cnot b a ab.symm).act ψ) := by
  funext x
  simp only [Gate.act]
  congr 1
  funext j
  by_cases hjb : j = b
  · subst hjb; simp [flipTargets, ab.symm, bt]
  · by_cases hja : j = a
    · subst hja; simp [flipTargets, ab, at', bt]
    · by_cases hjt : j = t
      · subst hjt; simp [flipTargets, at'.symm, bt.symm]
      · simp [flipTargets, hja, hjt]

theorem toffoliSerial_act {V : Type*} [DecidableEq V] (a b t : V)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (ψ : Ket V) (x : V → Bool) :
    sweep (toffoliSerial a b t ab at' bt) ψ x =
      ψ (Function.update x t (xor (x t) (x a && x b))) := by
  have hflat : sweep (toffoliSerial a b t ab at' bt) ψ =
      run (toffoliLayers a b t ab at' bt) ψ := by
    have h1 : run (toffoliLayers a b t ab at' bt) ψ =
        run ([⟨[.H t], by simp⟩] ++ cczLayers a b t ab at' bt ++ [⟨[.H t], by simp⟩]) ψ := by
      rw [run_flatten, run_flatten]; rfl
    rw [h1, run_flatten]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      cczLayers_gates, cczClocks, List.flatten_cons, List.flatten_nil, List.cons_append,
      List.nil_append]
    simp only [toffoliSerial, sweep_cons, sweep_nil, fanout_pair_eq_cnots a b t ab at' bt]
  rw [hflat, toffoliLayers_act]

/-- 7-gate Hadamard-diagonalization basis change (`H = hBasisInv ∘ X ∘ hBasis`). -/
def hBasisGates {V : Type*} [DecidableEq V] (a : V) : List (Gate V) :=
  [.S a, .S a, .S a, .H a, .T a, .H a, .S a]

/-- 10-gate exact inverse of `hBasisGates`. -/
def hBasisInvGates {V : Type*} [DecidableEq V] (a : V) : List (Gate V) :=
  [.S a, .S a, .S a, .H a, .S a, .S a, .S a, .T a, .H a, .S a]

private theorem s4_act {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) :
    (Gate.S a).act ((Gate.S a).act ((Gate.S a).act ((Gate.S a).act ψ))) = ψ := by
  funext x
  cases h : x a <;> simp [Gate.act, h, ← mul_assoc]

private theorem h2_act {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) :
    (Gate.H a).act ((Gate.H a).act ψ) = ψ := by
  funext x
  simpa [Gate.act, Slots.H, Function.update_idem] using
    congrFun (Slots.H_twice (fun b => ψ (Function.update x a b))) (x a)

private theorem t_s3_t_act {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) :
    (Gate.T a).act ((Gate.S a).act ((Gate.S a).act ((Gate.S a).act ((Gate.T a).act ψ)))) = ψ := by
  funext x
  cases h : x a <;> simp [Gate.act, h]
  have h1 : eighthRoot * (Complex.I * (Complex.I * (Complex.I * (eighthRoot * ψ x)))) =
      (eighthRoot ^ 2) * (Complex.I ^ 2) * Complex.I * ψ x := by ring
  rw [h1, root_sq, Complex.I_sq]; simp

theorem hBasis_cancel {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) :
    sweep (hBasisInvGates a) (sweep (hBasisGates a) ψ) = ψ := by
  simp only [hBasisGates, hBasisInvGates, sweep_cons, sweep_nil, s4_act, h2_act, t_s3_t_act]

private theorem hBasis_matrix {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) (x : V → Bool) :
    sweep (hBasisGates a) ψ x =
      let A := (1 + eighthRoot) / 2
      let B := Complex.I * (1 - eighthRoot) / 2
      if x a then B * ψ (Function.update x a false) + A * ψ (Function.update x a true)
      else A * ψ (Function.update x a false) - B * ψ (Function.update x a true) := by
  have s2 : Slots.scale ^ 2 = (1 / 2 : ℂ) := by rw [pow_two, Slots.scale_sq]
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; simp
  have i4 : Complex.I ^ 4 = 1 := by rw [pow_succ, i3, neg_mul, Complex.I_mul_I]; simp
  have hx_eq (b : Bool) (hb : x a = b) : Function.update x a b = x :=
    hb ▸ Function.update_eq_self a x
  cases h : x a <;>
    simp [hBasisGates, sweep_cons, sweep_nil, Gate.act, Slots.H, Slots.phase,
      Function.update_self, Function.update_idem, h, hx_eq _ h] <;>
    ring_nf <;> rw [s2] <;> simp only [i3, i4] <;> ring

private theorem hBasis_intertwines_wire {V : Type*} [DecidableEq V] (a : V) (ψ : Ket V) (x : V → Bool) :
    sweep (hBasisGates a) ((Gate.H a).act ψ) x =
      sweep (hBasisGates a) ψ (Function.update x a !(x a)) := by
  let A := (1 + eighthRoot) / 2
  let B := Complex.I * (1 - eighthRoot) / 2
  have s2 : Slots.scale ^ 2 = (1 / 2 : ℂ) := by rw [pow_two, Slots.scale_sq]
  have plus : Slots.scale * (A + B) = A := by
    dsimp [A, B, eighthRoot]; ring_nf; simp [Complex.I_sq, s2]; ring
  have minus : Slots.scale * (A - B) = B := by
    dsimp [A, B, eighthRoot]; ring_nf; simp [Complex.I_sq, s2]; ring
  rw [hBasis_matrix, hBasis_matrix]
  simp only [Gate.act, Slots.H, Slots.phase, Function.update_self, Function.update_idem]
  set p0 := ψ (Function.update x a false)
  set p1 := ψ (Function.update x a true)
  cases h : x a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    change A * (Slots.scale * (p0 + 1 * p1)) - B * (Slots.scale * (p0 + (-1) * p1)) = B * p0 + A * p1
    linear_combination p0 * minus + p1 * plus
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    change B * (Slots.scale * (p0 + 1 * p1)) + A * (Slots.scale * (p0 + (-1) * p1)) = A * p0 - B * p1
    linear_combination p0 * plus - p1 * minus

theorem hBasis_ctrlH {V : Type*} [DecidableEq V] (c a : V) (hca : c ≠ a)
    (ψ : Ket V) (x : V → Bool) :
    sweep (hBasisInvGates a) ((Gate.cnot c a hca).act (sweep (hBasisGates a) ψ)) x =
      if x c then (Gate.H a).act ψ x else ψ x := by
  have hslice (b : Bool) (hx : x c = b) :
      sweep (hBasisInvGates a) ((Gate.cnot c a hca).act (sweep (hBasisGates a) ψ)) x =
      if b then (Gate.H a).act ψ x else ψ x := by
    have hlocal (χ₁ χ₂ : Ket V) (hag : ∀ y : V → Bool, y c = b → χ₁ y = χ₂ y) :
        ∀ gs : List (Gate V), (∀ g ∈ gs, g.support ⊆ ({a} : Finset V)) →
        ∀ y : V → Bool, y c = b → sweep gs χ₁ y = sweep gs χ₂ y := by
      intro gs hgs
      induction gs generalizing χ₁ χ₂ with
      | nil => intro y hy; exact hag y hy
      | cons g gs ih =>
        have hg := hgs g List.mem_cons_self
        have htail : ∀ g' ∈ gs, g'.support ⊆ ({a} : Finset V) :=
          fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
        intro y hy
        rw [sweep_cons, sweep_cons]
        apply ih _ _ _ htail y hy
        intro z hz
        cases g with
        | H q =>
          have hqa : q = a := Finset.mem_singleton.mp (hg (by simp [Gate.support]))
          subst hqa
          simp only [Gate.act, Slots.H]
          rw [hag _ (by rw [Function.update_of_ne hca]; exact hz),
            hag _ (by rw [Function.update_of_ne hca]; exact hz)]
        | S q =>
          simp only [Gate.act]; rw [hag z hz]
        | T q =>
          simp only [Gate.act]; rw [hag z hz]
        | cnot u v huv =>
          have hu : u = a := Finset.mem_singleton.mp (hg (by simp [Gate.support]))
          have hv : v = a := Finset.mem_singleton.mp (hg (by simp [Gate.support]))
          exact (huv (hu.trans hv.symm)).elim
        | fanout u ts hts =>
          have hts0 : ts = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hw
            have hu : u = a := Finset.mem_singleton.mp (hg (by simp [Gate.support]))
            have hw' : w = a := Finset.mem_singleton.mp (hg (by simp [Gate.support, hw]))
            exact hts (hu ▸ hw' ▸ hw)
          subst hts0
          simp only [Gate.act]
          have hf : flipTargets u ∅ z = z := by funext j; simp [flipTargets]
          rw [hf]; exact hag z hz
    have hinvSupp : ∀ g ∈ hBasisInvGates a, g.support ⊆ ({a} : Finset V) := by
      intro g hg
      simp only [hBasisInvGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Gate.support]
    cases b
    · have hag : ∀ y : V → Bool, y c = false →
          (Gate.cnot c a hca).act (sweep (hBasisGates a) ψ) y = sweep (hBasisGates a) ψ y := by
        intro y hy
        simp only [Gate.act]
        congr 1; funext j; simp [flipTargets, hy]
      rw [hlocal _ _ hag _ hinvSupp x hx, hBasis_cancel]; simp
    · have hag : ∀ y : V → Bool, y c = true →
          (Gate.cnot c a hca).act (sweep (hBasisGates a) ψ) y =
          sweep (hBasisGates a) ((Gate.H a).act ψ) y := by
        intro y hy
        rw [hBasis_intertwines_wire]
        simp only [Gate.act]
        congr 1; funext j
        by_cases hja : j = a
        · subst hja; simp [flipTargets, hy]
        · simp [flipTargets, hja, Function.update_of_ne hja]
      rw [hlocal _ _ hag _ hinvSupp x hx, hBasis_cancel]; simp
  exact hslice (x c) rfl

/-- Controlled non-Hadamard action gate for Tick 22 (`k = 22`). -/
def ctrlActionGate {W : ℕ} : Gate (Fin W) → Gate (Fin (ctrlWidth W))
  | .H q => .fanout (ctrlAuxWire q) ∅ (by simp)
  | .S q => .S (ctrlAuxWire q)
  | .T q => .T (ctrlAuxWire q)
  | .cnot c t _ => .cnot (ctrlAuxWire c) (ctrlDataEmb W t)
      (by intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega)
  | .fanout c ts _ => .fanout (ctrlAuxWire c) (ts.map (ctrlDataEmb W))
      (by
        simp only [Finset.mem_map, not_exists, not_and]
        intro x _ h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega)

def hBasisOp (u : ℕ) : ℕ :=
  if u = 3 ∨ u = 5 ∨ u = 11 ∨ u = 16 then 0
  else if u = 4 ∨ u = 15 then 2
  else 1

/-- One interior tick (`t ∈ Fin 61`) for a single source gate `g : Gate (Fin W)`.
- `t ∈ [0..20]`: `toffoliSerial (a, copy[a], aux[a])`
- `t = 21`: `ctrlActionGate g`
- `t ∈ [22..42]`: `toffoliSerial (a, copy[a], aux[a])`
- `t ∈ [43..49]`: `hBasisGates a` (if `g = .H a`, else noop `.fanout a ∅`)
- `t = 50`: `.cnot copy[a] a` (if `g = .H a`, else noop `.fanout a ∅`)
- `t ∈ [51..60]`: `hBasisInvGates a` (if `g = .H a`, else noop `.fanout a ∅`)
-/
def ctrlInteriorGate {W : ℕ} (t : Fin 61) (g : Gate (Fin W)) : Gate (Fin (ctrlWidth W)) :=
  let a := ctrlDataEmb W (anchor g)
  let b := ctrlCopyWire (anchor g)
  let aux := ctrlAuxWire (anchor g)
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b, ctrlDataEmb, ctrlCopyWire] at this; omega
  have haa : a ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [a, aux, ctrlDataEmb, ctrlAuxWire] at this; omega
  have hba : b ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [b, aux, ctrlCopyWire, ctrlAuxWire] at this; omega
  if h1 : t.val < 21 then
    (toffoliSerial a b aux hab haa hba)[t.val]'(by simpa [toffoliSerial_length] using h1)
  else if t.val = 21 then
    ctrlActionGate g
  else if h2 : t.val < 43 then
    (toffoliSerial a b aux hab haa hba)[t.val - 22]'(by rw [toffoliSerial_length]; omega)
  else
    match g with
    | .H q =>
      let aq := ctrlDataEmb W q
      let bq := ctrlCopyWire q
      if h3 : t.val < 50 then
        (hBasisGates aq)[t.val - 43]'(by simp [hBasisGates]; omega)
      else if t.val = 50 then
        .cnot bq aq (by intro h; have := congrArg Fin.val h; dsimp [aq, bq, ctrlDataEmb, ctrlCopyWire] at this; omega)
      else
        (hBasisInvGates aq)[t.val - 51]'(by simp [hBasisInvGates]; omega)
    | _ => .fanout a ∅ (by simp)

def ctrlExtSupport {W : ℕ} (g : Gate (Fin W)) : Finset (Fin (ctrlWidth W)) :=
  g.support.map (ctrlDataEmb W) ∪ {ctrlCopyWire (anchor g), ctrlAuxWire (anchor g)}

theorem ctrlInteriorGate_support {W : ℕ} (t : Fin 61) (g : Gate (Fin W)) :
    (ctrlInteriorGate t g).support ⊆ ctrlExtSupport g := by
  have ha_mem : ctrlDataEmb W (anchor g) ∈ ctrlExtSupport g :=
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨anchor g, anchor_mem g, rfl⟩)
  have hb_mem : ctrlCopyWire (anchor g) ∈ ctrlExtSupport g :=
    Finset.mem_union_right _ (by simp)
  have haux_mem : ctrlAuxWire (anchor g) ∈ ctrlExtSupport g :=
    Finset.mem_union_right _ (by simp)
  unfold ctrlInteriorGate
  dsimp only
  by_cases h1 : t.val < 21
  · simp only [h1, ↓reduceDIte]
    exact (toffoliSerial_support _ _ _ _ _ _ (List.getElem_mem _)).trans (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : t.val = 21
    · simp only [h2, ↓reduceIte]
      cases g with
      | H q | S q | T q =>
        intro x hx; simp only [ctrlActionGate, Gate.support, Finset.mem_insert,
          Finset.notMem_empty, Finset.mem_singleton, or_false] at hx
        subst hx; exact haux_mem
      | cnot c t h =>
        intro x hx; simp only [ctrlActionGate, Gate.support, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haux_mem
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t, by simp [Gate.support], rfl⟩)
      | fanout c ts h =>
        intro x hx; simp only [ctrlActionGate, Gate.support, Finset.mem_insert,
          Finset.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact haux_mem
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y, by simp [Gate.support, hy], rfl⟩)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t.val < 43
      · simp only [h3, ↓reduceDIte]
        exact (toffoliSerial_support _ _ _ _ _ _ (List.getElem_mem _)).trans (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
      · simp only [h3, ↓reduceDIte]
        cases g with
        | H q =>
          dsimp only
          split_ifs with h4 h5
          · have hmem := List.getElem_mem (l := hBasisGates (ctrlDataEmb W q)) (n := t.val - 43)
              (by simp [hBasisGates]; omega)
            simp only [hBasisGates, List.mem_cons, List.not_mem_nil, or_false] at hmem
            dsimp only [hBasisGates]
            rcases hmem with heq | heq | heq | heq | heq | heq | heq <;>
              rw [heq] <;> intro x hx <;> simp [Gate.support] at hx <;> subst hx <;> exact ha_mem
          · intro x hx; simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hb_mem
            · exact ha_mem
          · have hmem := List.getElem_mem (l := hBasisInvGates (ctrlDataEmb W q)) (n := t.val - 51)
              (by simp [hBasisInvGates]; omega)
            simp only [hBasisInvGates, List.mem_cons, List.not_mem_nil, or_false] at hmem
            dsimp only [hBasisInvGates]
            rcases hmem with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
              rw [heq] <;> intro x hx <;> simp [Gate.support] at hx <;> subst hx <;> exact ha_mem
        | S q | T q | cnot _ _ _ | fanout _ _ _ =>
          intro x hx; simp [Gate.support] at hx; subst hx; exact ha_mem

theorem ctrlExtSupport_disjoint {W : ℕ} {g h : Gate (Fin W)}
    (hdisj : Disjoint g.support h.support) :
    Disjoint (ctrlExtSupport g) (ctrlExtSupport h) := by
  have hne : anchor g ≠ anchor h := fun heq =>
    Finset.disjoint_left.mp hdisj (anchor_mem g) (heq ▸ anchor_mem h)
  rw [Finset.disjoint_left]
  intro x hxg hxh
  simp only [ctrlExtSupport, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
    Finset.mem_singleton] at hxg hxh
  rcases hxg with ⟨u, hu, rfl⟩ | rfl | rfl <;> rcases hxh with ⟨v, hv, heq⟩ | heq | heq
  · exact Finset.disjoint_left.mp hdisj hu ((ctrlDataEmb W).injective heq ▸ hv)
  · have := congrArg Fin.val heq; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega
  · have := congrArg Fin.val heq; dsimp [ctrlDataEmb, ctrlAuxWire] at this; omega
  · have := congrArg Fin.val heq; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega
  · exact hne (Fin.ext (by have := congrArg Fin.val heq; dsimp [ctrlCopyWire] at this; omega))
  · have := congrArg Fin.val heq; dsimp [ctrlCopyWire, ctrlAuxWire] at this; omega
  · have := congrArg Fin.val heq; dsimp [ctrlDataEmb, ctrlAuxWire] at this; omega
  · have := congrArg Fin.val heq; dsimp [ctrlCopyWire, ctrlAuxWire] at this; omega
  · exact hne (Fin.ext (by have := congrArg Fin.val heq; dsimp [ctrlAuxWire] at this; omega))

/-- Copy selector `W` onto all `copyWire q` (`q < W`). -/
def ctrlCopyLayer (W : ℕ) : Layer (Fin (ctrlWidth W)) :=
  ⟨[.fanout (ctrlSelWire W) (Finset.univ.image ctrlCopyWire) (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro q h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlCopyWire] at this; omega)],
   by simp⟩

def ctrlInteriorLayer {W : ℕ} (l : Layer (Fin W)) (t : Fin 61) : Layer (Fin (ctrlWidth W)) :=
  ⟨l.gates.map (ctrlInteriorGate t),
   List.pairwise_map.mpr (l.disjoint.imp fun h =>
     Disjoint.mono (ctrlInteriorGate_support t _) (ctrlInteriorGate_support t _)
       (ctrlExtSupport_disjoint h))⟩

/-- 63-clock controlled version of a single native layer `l : Layer (Fin W)`. -/
def ctrlLayer {W : ℕ} (l : Layer (Fin W)) : Program (Fin (ctrlWidth W)) :=
  [ctrlCopyLayer W] ++ List.ofFn (ctrlInteriorLayer l) ++ [ctrlCopyLayer W]

/-- Controlled version of a native program `p : Program (Fin W)`. -/
def ctrlProgram {W : ℕ} (p : Program (Fin W)) : Program (Fin (ctrlWidth W)) :=
  p.flatMap ctrlLayer

theorem ctrlLayer_depth {W : ℕ} (l : Layer (Fin W)) : depth (ctrlLayer l) = 63 := by
  simp [ctrlLayer, depth]

theorem ctrlProgram_depth {W : ℕ} (p : Program (Fin W)) : depth (ctrlProgram p) = 63 * depth p := by
  simp [ctrlProgram, depth, List.length_flatMap, ctrlLayer, Nat.mul_comm]

/-- Transposing `T` layers of disjoint `xs.map (mkGate t)` into sequential per-item sweeps. -/
private theorem run_transposed_layers {α V : Type*} [DecidableEq V]
    (T : ℕ) (xs : List α) (mkGate : Fin T → α → Gate V)
    (hdisj : xs.Pairwise fun a b => ∀ t₁ t₂ : Fin T, Disjoint (mkGate t₁ a).support (mkGate t₂ b).support)
    (ψ : Ket V) :
    let layers : Program V := List.ofFn fun t : Fin T =>
      ⟨xs.map (mkGate t), List.pairwise_map.mpr (hdisj.imp fun h => h t t)⟩
    run layers ψ =
      xs.foldl (fun φ x => sweep (List.ofFn fun t : Fin T => mkGate t x) φ) ψ := by
  induction xs generalizing ψ with
  | nil =>
    dsimp only
    have hnil : ∀ (k : ℕ) (f : Fin k → Layer V), (∀ i, (f i).gates = []) →
        ∀ φ, run (List.ofFn f) φ = φ := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro f hf φ
        rw [List.ofFn_succ, run_cons, hf 0, sweep_nil]
        exact ih (fun i => f i.succ) (fun i => hf i.succ) φ
    exact hnil T _ (fun _ => rfl) ψ
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    dsimp only
    rw [List.foldl_cons]
    have hstep : ∀ (k : ℕ) (mk : Fin k → α → Gate V)
        (hd : ∀ y ∈ xs, ∀ t₁ t₂ : Fin k, Disjoint (mk t₁ x).support (mk t₂ y).support)
        (ht : xs.Pairwise fun a b => ∀ t₁ t₂ : Fin k, Disjoint (mk t₁ a).support (mk t₂ b).support)
        (φ : Ket V),
        run (List.ofFn fun t : Fin k =>
          ⟨(x :: xs).map (mk t),
           List.pairwise_map.mpr (List.pairwise_cons.mpr ⟨fun y hy => hd y hy t t, ht.imp fun h => h t t⟩)⟩) φ =
        run (List.ofFn fun t : Fin k =>
          ⟨xs.map (mk t), List.pairwise_map.mpr (ht.imp fun h => h t t)⟩)
          (sweep (List.ofFn fun t : Fin k => mk t x) φ) := by
      intro k
      induction k with
      | zero => intro _ _ _ φ; rfl
      | succ k ihk =>
        intro mk hd ht φ
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, run_cons, run_cons]
        have hhead_g : (⟨(x :: xs).map (mk 0),
            List.pairwise_map.mpr (List.pairwise_cons.mpr ⟨fun y hy => hd y hy 0 0, ht.imp fun h => h 0 0⟩)⟩ : Layer V).gates =
            mk 0 x :: xs.map (mk 0) := rfl
        rw [hhead_g, sweep_cons, sweep_cons]
        have hcomm : sweep (xs.map (mk 0)) ((mk 0 x).act φ) =
            (mk 0 x).act (sweep (xs.map (mk 0)) φ) := by
          have hc := ExtractionOrdering.sweep_commute [mk 0 x] (xs.map (mk 0)) (by
            intro g hg g' hg'
            simp only [List.mem_singleton] at hg; subst hg
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg'
            exact hd y hy 0 0) φ
          simpa only [sweep_cons, sweep_nil] using hc.symm
        rw [ihk (fun t : Fin k => mk t.succ) (fun y hy (t₁ t₂ : Fin k) => hd y hy t₁.succ t₂.succ)
          (ht.imp fun h (t₁ t₂ : Fin k) => h t₁.succ t₂.succ)]
        have hcomm2 :
            sweep (List.ofFn fun t : Fin k => mk t.succ x) (sweep (xs.map (mk 0)) ((mk 0 x).act φ)) =
            sweep (xs.map (mk 0)) (sweep (List.ofFn fun t : Fin k => mk t.succ x) ((mk 0 x).act φ)) := by
          exact (ExtractionOrdering.sweep_commute (xs.map (mk 0))
            (List.ofFn fun t : Fin k => mk t.succ x) (by
              intro g hg g' hg'
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
              obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hg'
              exact (hd y hy t.succ 0).symm) _).symm
        rw [hcomm2]
    rw [hstep T mkGate hhead htail ψ]
    exact ih htail _

/-- Intermediate state where `copyWire q = x selWire` and `auxWire q = false`. -/
def copiedEmbed {W : ℕ} (φ : Ket (Fin (W + 1))) : Ket (Fin (ctrlWidth W)) :=
  fun x =>
    if (∀ q : Fin W, x (ctrlCopyWire q) = x (ctrlSelWire W) ∧ x (ctrlAuxWire q) = false) then
      φ (fun i => x ⟨i.val, by unfold ctrlWidth; omega⟩)
    else 0

private theorem ctrlCopyLayer_from_clean {W : ℕ} (φ : Ket (Fin (W + 1))) :
    run [ctrlCopyLayer W] (cleanPrefix (ctrlFits W) φ) = copiedEmbed φ := by
  funext x
  simp only [ctrlCopyLayer, run_singleton, sweep_cons, sweep_nil, Gate.act,
    cleanPrefix_apply_iff, copiedEmbed]
  have hflip_data (i : Fin (W + 1)) :
      flipTargets (ctrlSelWire W) (Finset.univ.image ctrlCopyWire) x
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (ctrlFits W)⟩ =
      x ⟨i.val, by unfold ctrlWidth; omega⟩ := by
    have hnot : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (ctrlFits W)⟩ : Fin (ctrlWidth W)) ∉
        Finset.univ.image ctrlCopyWire := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro q h; have := congrArg Fin.val h; dsimp [ctrlCopyWire] at this; omega
    simp [flipTargets, hnot]
  have hcond : (∀ i : Fin (ctrlWidth W), W + 1 ≤ i.val →
        flipTargets (ctrlSelWire W) (Finset.univ.image ctrlCopyWire) x i = false) ↔
      (∀ q : Fin W, x (ctrlCopyWire q) = x (ctrlSelWire W) ∧ x (ctrlAuxWire q) = false) := by
    constructor
    · intro h q
      have hc := h (ctrlCopyWire q) (by dsimp [ctrlCopyWire]; omega)
      have ha := h (ctrlAuxWire q) (by dsimp [ctrlAuxWire]; omega)
      have hcmem : ctrlCopyWire q ∈ Finset.univ.image ctrlCopyWire :=
        Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      have hanot : ctrlAuxWire q ∉ Finset.univ.image ctrlCopyWire := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro r hr; have := congrArg Fin.val hr; dsimp [ctrlCopyWire, ctrlAuxWire] at this; omega
      simp only [flipTargets, hcmem, hanot, ite_true, ite_false] at hc ha
      exact ⟨by cases h1 : x (ctrlCopyWire q) <;> cases h2 : x (ctrlSelWire W) <;> simp_all, ha⟩
    · intro h i hi
      by_cases hlt : i.val < 2 * W + 1
      · let q : Fin W := ⟨i.val - (W + 1), by omega⟩
        have hiq : i = ctrlCopyWire q := Fin.ext (by dsimp [ctrlCopyWire, q]; omega)
        rw [hiq]
        have hcmem : ctrlCopyWire q ∈ Finset.univ.image ctrlCopyWire :=
          Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
        simp only [flipTargets, hcmem, ite_true, (h q).1, Bool.xor_self]
      · let q : Fin W := ⟨i.val - (2 * W + 1), by have := i.isLt; unfold ctrlWidth at this; omega⟩
        have hiq : i = ctrlAuxWire q := Fin.ext (by dsimp [ctrlAuxWire, q]; omega)
        rw [hiq]
        have hanot : ctrlAuxWire q ∉ Finset.univ.image ctrlCopyWire := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro r hr; have := congrArg Fin.val hr; dsimp [ctrlCopyWire, ctrlAuxWire] at this; omega
        simp only [flipTargets, hanot, ite_false, (h q).2]
  by_cases hc : ∀ q : Fin W, x (ctrlCopyWire q) = x (ctrlSelWire W) ∧ x (ctrlAuxWire q) = false
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    congr 1; funext i; exact hflip_data i
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

private theorem ctrlCopyLayer_to_clean {W : ℕ} (φ : Ket (Fin (W + 1))) :
    run [ctrlCopyLayer W] (copiedEmbed φ) = cleanPrefix (ctrlFits W) φ := by
  rw [← ctrlCopyLayer_from_clean]
  simp only [ctrlCopyLayer, run_singleton, sweep_cons, sweep_nil, Gate.act]
  funext x
  congr 1
  exact flipTargets_twice _ _ (by
    intro h; simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨q, hq⟩ := h; have := congrArg Fin.val hq; dsimp [ctrlSelWire, ctrlCopyWire] at this; omega) x

private theorem ctrlInteriorBlock_act {W : ℕ} (g : Gate (Fin W)) (φ : Ket (Fin (W + 1))) :
    sweep (List.ofFn fun t : Fin 61 => ctrlInteriorGate t g) (copiedEmbed φ) =
      copiedEmbed (ctrlGateAct g φ) := by
  let a := ctrlDataEmb W (anchor g)
  let b := ctrlCopyWire (anchor g)
  let aux := ctrlAuxWire (anchor g)
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b, ctrlDataEmb, ctrlCopyWire] at this; omega
  have haa : a ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [a, aux, ctrlDataEmb, ctrlAuxWire] at this; omega
  have hba : b ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [b, aux, ctrlCopyWire, ctrlAuxWire] at this; omega
  have hsplit : (List.ofFn fun t : Fin 61 => ctrlInteriorGate t g) =
      toffoliSerial a b aux hab haa hba ++
      [ctrlActionGate g] ++
      toffoliSerial a b aux hab haa hba ++
      (match g with
       | .H q => hBasisGates (ctrlDataEmb W q) ++
           [.cnot (ctrlCopyWire q) (ctrlDataEmb W q)
             (by intro h; have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega)] ++
           hBasisInvGates (ctrlDataEmb W q)
       | _ => List.replicate 18 (.fanout a ∅ (by simp))) := by
    cases g <;> (
      apply List.ext_getElem (by
        simp [toffoliSerial, hBasisGates, hBasisInvGates, List.length_append, List.length_ofFn,
          List.length_replicate, List.length_cons, List.length_nil])
      intro i h1 h2
      have hi61 : i < 61 := by simpa using h1
      interval_cases i <;> rfl)
  rw [hsplit, sweep_append, sweep_append, sweep_append]
  have hnoop_rep (k : ℕ) (ψ : Ket (Fin (ctrlWidth W))) :
      sweep (List.replicate k (.fanout a ∅ (by simp))) ψ = ψ := by
    induction k generalizing ψ with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, sweep_cons]
      have hid : (Gate.fanout a ∅ (by simp)).act ψ = ψ := by
        funext x; have hfl : flipTargets a ∅ x = x := funext fun j => by simp [flipTargets]
        simp [Gate.act, hfl]
      rw [hid]; exact ih ψ
  have hphase1 : ∀ (ψ : Ket (Fin (ctrlWidth W))),
      (∀ x, (∃ q, x (ctrlCopyWire q) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire q) ≠ false) → ψ x = 0) →
      sweep (toffoliSerial a b aux hab haa hba)
        (sweep [ctrlActionGate g] (sweep (toffoliSerial a b aux hab haa hba) ψ)) =
      match g with
      | .H _ => ψ
      | _ => fun x =>
          if x (ctrlSelWire W) then
            (g.rename (ctrlDataEmb W)).act ψ x
          else ψ x := by
    intro ψ hψ
    cases g with
    | H q =>
      funext x
      rw [toffoliSerial_act, sweep_cons, sweep_nil]
      have hid : (ctrlActionGate (.H q)).act
          (sweep (toffoliSerial a b aux hab haa hba) ψ) =
          sweep (toffoliSerial a b aux hab haa hba) ψ := by
        funext y; have hfl : flipTargets (ctrlAuxWire q) ∅ y = y := funext fun j => by simp [flipTargets]
        simp [ctrlActionGate, Gate.act, hfl]
      rw [hid, toffoliSerial_act]
      congr 1; funext j
      by_cases hj : j = aux
      · subst hj
        simp only [Function.update_self, Function.update_of_ne haa, Function.update_of_ne hba]
        cases x aux <;> cases (x a && x b) <;> rfl
      · simp [Function.update_of_ne hj]
    | S q =>
      funext x
      rw [toffoliSerial_act, sweep_cons, sweep_nil]
      simp only [ctrlActionGate, Gate.act, toffoliSerial_act, Function.update_self,
        Function.update_of_ne haa, Function.update_of_ne hba, Function.update_idem]
      have hcancel : Function.update x aux (xor (xor (x aux) (x a && x b)) (x a && x b)) = x := by
        funext j; by_cases hj : j = aux
        · subst hj; simp only [Function.update_self]; cases x aux <;> cases (x a && x b) <;> rfl
        · simp [Function.update_of_ne hj]
      rw [hcancel]
      by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
      · have hbq : x b = x (ctrlSelWire W) := (hgood q).1
        have hauxq : x aux = false := (hgood q).2
        rw [hbq, hauxq, Bool.false_xor]
        cases hsel : x (ctrlSelWire W) <;> cases ha : x a <;>
          (dsimp only [a, anchor] at ha; simp [Gate.rename, Gate.act, a, aux, anchor, hsel, ha])
      · push_neg at hgood
        obtain ⟨r, hr⟩ := hgood
        have hbad : ∃ r : Fin W, x (ctrlCopyWire r) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire r) ≠ false := by
          by_cases h1 : x (ctrlCopyWire r) = x (ctrlSelWire W)
          · exact ⟨r, Or.inr (hr h1)⟩
          · exact ⟨r, Or.inl h1⟩
        rw [hψ x hbad]
        split_ifs <;> simp [Gate.rename, Gate.act, hψ x hbad]
    | T q =>
      funext x
      rw [toffoliSerial_act, sweep_cons, sweep_nil]
      simp only [ctrlActionGate, Gate.act, toffoliSerial_act, Function.update_self,
        Function.update_of_ne haa, Function.update_of_ne hba, Function.update_idem]
      have hcancel : Function.update x aux (xor (xor (x aux) (x a && x b)) (x a && x b)) = x := by
        funext j; by_cases hj : j = aux
        · subst hj; simp only [Function.update_self]; cases x aux <;> cases (x a && x b) <;> rfl
        · simp [Function.update_of_ne hj]
      rw [hcancel]
      by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
      · have hbq : x b = x (ctrlSelWire W) := (hgood q).1
        have hauxq : x aux = false := (hgood q).2
        rw [hbq, hauxq, Bool.false_xor]
        cases hsel : x (ctrlSelWire W) <;> cases ha : x a <;>
          (dsimp only [a, anchor] at ha; simp [Gate.rename, Gate.act, a, aux, anchor, hsel, ha])
      · push_neg at hgood
        obtain ⟨r, hr⟩ := hgood
        have hbad : ∃ r : Fin W, x (ctrlCopyWire r) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire r) ≠ false := by
          by_cases h1 : x (ctrlCopyWire r) = x (ctrlSelWire W)
          · exact ⟨r, Or.inr (hr h1)⟩
          · exact ⟨r, Or.inl h1⟩
        rw [hψ x hbad]
        split_ifs <;> simp [Gate.rename, Gate.act, hψ x hbad]
    | cnot c t hct =>
      funext x
      rw [toffoliSerial_act, sweep_cons, sweep_nil]
      simp only [ctrlActionGate, Gate.act, toffoliSerial_act]
      have hnt_a : ctrlDataEmb W t ≠ a := fun h => hct ((ctrlDataEmb W).injective h).symm
      have hnt_b : ctrlDataEmb W t ≠ b := by
        intro h; have := congrArg Fin.val h; dsimp [ctrlDataEmb, b, ctrlCopyWire] at this; omega
      have hnt_aux : ctrlDataEmb W t ≠ aux := by
        intro h; have := congrArg Fin.val h; dsimp [ctrlDataEmb, aux, ctrlAuxWire] at this; omega
      let x1 := Function.update x aux (xor (x aux) (x a && x b))
      let x2 := flipTargets aux {ctrlDataEmb W t} x1
      let x3 := Function.update x2 aux (xor (x2 aux) (x2 a && x2 b))
      have hx2_a : x2 a = x a := by
        simp [x2, x1, flipTargets, hnt_a.symm, Function.update_of_ne haa]
      have hx2_b : x2 b = x b := by
        simp [x2, x1, flipTargets, hnt_b.symm, Function.update_of_ne hba]
      have hx2_aux : x2 aux = xor (x aux) (x a && x b) := by
        simp [x2, x1, flipTargets, hnt_aux.symm]
      have hx3_eq : x3 = Function.update x (ctrlDataEmb W t)
          (xor (x (ctrlDataEmb W t)) (xor (x aux) (x a && x b))) := by
        funext j
        by_cases hjaux : j = aux
        · subst hjaux
          simp only [x3, Function.update_self, Function.update_of_ne hnt_aux.symm, hx2_aux, hx2_a, hx2_b]
          cases x aux <;> cases (x a && x b) <;> rfl
        · by_cases hjt : j = ctrlDataEmb W t
          · subst hjt
            simp only [x3, x2, x1, Function.update_of_ne hnt_aux, Function.update_self, flipTargets,
              Finset.mem_singleton, ite_true]
          · simp [x3, x2, x1, Function.update_of_ne hjaux, Function.update_of_ne hjt, flipTargets, hjt]
      change ψ x3 = _
      rw [hx3_eq]
      by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
      · have hbc : x b = x (ctrlSelWire W) := (hgood c).1
        have hauxc : x aux = false := (hgood c).2
        rw [hbc, hauxc, Bool.false_xor]
        cases hsel : x (ctrlSelWire W)
        · simp only [Bool.and_false, Bool.xor_false, Bool.false_eq_true, ite_false, Function.update_eq_self]
        · simp only [Bool.and_true, ite_true, Gate.rename, Gate.act]
          congr 1; funext j
          by_cases hjt : j = ctrlDataEmb W t
          · subst hjt; simp [flipTargets, a, anchor]
          · simp [flipTargets, hjt, Function.update_of_ne hjt]
      · push_neg at hgood
        obtain ⟨r, hr⟩ := hgood
        have hbad_x : ∃ r : Fin W, x (ctrlCopyWire r) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire r) ≠ false := by
          by_cases h1 : x (ctrlCopyWire r) = x (ctrlSelWire W)
          · exact ⟨r, Or.inr (hr h1)⟩
          · exact ⟨r, Or.inl h1⟩
        have hbad_upd : ∀ v : Bool, ∃ r : Fin W,
            (Function.update x (ctrlDataEmb W t) v) (ctrlCopyWire r) ≠
              (Function.update x (ctrlDataEmb W t) v) (ctrlSelWire W) ∨
            (Function.update x (ctrlDataEmb W t) v) (ctrlAuxWire r) ≠ false := by
          intro v; obtain ⟨r, hr'⟩ := hbad_x; refine ⟨r, ?_⟩
          have hne1 : ctrlCopyWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
          have hne2 : ctrlSelWire W ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
          have hne3 : ctrlAuxWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
          simpa [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3] using hr'
        rw [hψ _ (hbad_upd _)]
        split_ifs
        · simp only [Gate.rename, Gate.act]
          have hbad_f : ∃ r : Fin W,
              (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlCopyWire r) ≠
                (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlSelWire W) ∨
              (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlAuxWire r) ≠ false := by
            obtain ⟨r, hr'⟩ := hbad_x; refine ⟨r, ?_⟩
            have hne1 : ctrlCopyWire r ≠ ctrlDataEmb W t := by
              intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
            have hne2 : ctrlSelWire W ≠ ctrlDataEmb W t := by
              intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
            have hne3 : ctrlAuxWire r ≠ ctrlDataEmb W t := by
              intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
            simpa [flipTargets, hne1, hne2, hne3] using hr'
          rw [hψ _ hbad_f]
        · rw [hψ x hbad_x]
    | fanout c ts hcts =>
      funext x
      rw [toffoliSerial_act, sweep_cons, sweep_nil]
      simp only [ctrlActionGate, Gate.act, toffoliSerial_act]
      have ha_not_ts : a ∉ ts.map (ctrlDataEmb W) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro y hy h; dsimp only [a, anchor] at h; exact hcts (((ctrlDataEmb W).injective h) ▸ hy)
      have hb_not_ts : b ∉ ts.map (ctrlDataEmb W) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro y _ h; have := congrArg Fin.val h; dsimp [ctrlDataEmb, b, ctrlCopyWire] at this; omega
      have haux_not_ts : aux ∉ ts.map (ctrlDataEmb W) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro y _ h; have := congrArg Fin.val h; dsimp [ctrlDataEmb, aux, ctrlAuxWire] at this; omega
      let x1 := Function.update x aux (xor (x aux) (x a && x b))
      let x2 := flipTargets aux (ts.map (ctrlDataEmb W)) x1
      let x3 := Function.update x2 aux (xor (x2 aux) (x2 a && x2 b))
      have hx2_a : x2 a = x a := by
        simp [x2, x1, flipTargets, ha_not_ts, Function.update_of_ne haa]
      have hx2_b : x2 b = x b := by
        simp [x2, x1, flipTargets, hb_not_ts, Function.update_of_ne hba]
      have hx2_aux : x2 aux = xor (x aux) (x a && x b) := by
        simp [x2, x1, flipTargets, haux_not_ts]
      have hx3_eq : x3 = fun j => if j ∈ ts.map (ctrlDataEmb W) then
          xor (x j) (xor (x aux) (x a && x b)) else x j := by
        funext j
        by_cases hjaux : j = aux
        · subst hjaux
          simp only [x3, Function.update_self, haux_not_ts, ite_false, hx2_aux, hx2_a, hx2_b]
          cases x aux <;> cases (x a && x b) <;> rfl
        · simp only [x3, x2, x1, Function.update_of_ne hjaux, flipTargets, Function.update_self]
      change ψ x3 = _
      rw [hx3_eq]
      by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
      · have hbc : x b = x (ctrlSelWire W) := (hgood c).1
        have hauxc : x aux = false := (hgood c).2
        rw [hbc, hauxc, Bool.false_xor]
        cases hsel : x (ctrlSelWire W)
        · simp only [Bool.and_false, Bool.xor_false, ite_self, Bool.false_eq_true, ite_false]
        · simp only [Bool.and_true, ite_true, Gate.rename, Gate.act]
          congr 1
      · push_neg at hgood
        obtain ⟨r, hr⟩ := hgood
        have hbad_x : ∃ r : Fin W, x (ctrlCopyWire r) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire r) ≠ false := by
          by_cases h1 : x (ctrlCopyWire r) = x (ctrlSelWire W)
          · exact ⟨r, Or.inr (hr h1)⟩
          · exact ⟨r, Or.inl h1⟩
        have hbad_flip (v : Bool) : ∃ r : Fin W,
            (fun j => if j ∈ ts.map (ctrlDataEmb W) then xor (x j) v else x j) (ctrlCopyWire r) ≠
              (fun j => if j ∈ ts.map (ctrlDataEmb W) then xor (x j) v else x j) (ctrlSelWire W) ∨
            (fun j => if j ∈ ts.map (ctrlDataEmb W) then xor (x j) v else x j) (ctrlAuxWire r) ≠ false := by
          obtain ⟨r, hr'⟩ := hbad_x; refine ⟨r, ?_⟩
          have h1 : ctrlCopyWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega
          have h2 : ctrlSelWire W ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlSelWire] at this; omega
          have h3 : ctrlAuxWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlAuxWire] at this; omega
          simpa [h1, h2, h3] using hr'
        rw [hψ _ (hbad_flip _)]
        split_ifs
        · simp only [Gate.rename, Gate.act]
          have hbad_f : ∃ r : Fin W,
              (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlCopyWire r) ≠
                (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlSelWire W) ∨
              (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlAuxWire r) ≠ false := by
            simpa [flipTargets] using hbad_flip (x (ctrlDataEmb W c))
          rw [hψ _ hbad_f]
        · rw [hψ x hbad_x]
  have hclean_zero : ∀ x, (∃ q : Fin W, x (ctrlCopyWire q) ≠ x (ctrlSelWire W) ∨
      x (ctrlAuxWire q) ≠ false) → copiedEmbed φ x = 0 := by
    intro x ⟨q, hq⟩
    simp only [copiedEmbed, ite_eq_right_iff]
    intro hall
    rcases hq with h1 | h2
    · exact (h1 (hall q).1).elim
    · exact (h2 (hall q).2).elim
  rw [hphase1 (copiedEmbed φ) hclean_zero]
  cases g with
  | H q =>
    rw [sweep_append, sweep_append, sweep_cons, sweep_nil]
    funext x
    rw [hBasis_ctrlH]
    by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
    · have hcq : x (ctrlCopyWire q) = x (ctrlSelWire W) := (hgood q).1
      rw [hcq]
      cases hsel : x (ctrlSelWire W)
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = false := hsel
        simp [copiedEmbed, ctrlGateAct, hgood, hsel, hsel']
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = true := hsel
        simp only [ite_true, copiedEmbed, hgood, ctrlGateAct, hsel, hsel', Gate.act, Slots.H,
          implies_true, true_and, ↓reduceIte]
        have hupd (v : Bool) : (∀ r : Fin W,
            (Function.update x (ctrlDataEmb W q) v) (ctrlCopyWire r) =
              (Function.update x (ctrlDataEmb W q) v) (ctrlSelWire W) ∧
            (Function.update x (ctrlDataEmb W q) v) (ctrlAuxWire r) = false) := by
          intro r
          have h1 : ctrlCopyWire r ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
          have h2 : ctrlSelWire W ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
          have h3 : ctrlAuxWire r ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
          simpa [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3] using hgood r
        simp only [hupd false, hupd true, ite_true]
        have harg (v : Bool) :
            (fun i : Fin (W + 1) => Function.update x (ctrlDataEmb W q) v ⟨i.val, by unfold ctrlWidth; omega⟩) =
            snocBool (Function.update (fun i : Fin W => x ⟨i.val, by unfold ctrlWidth; omega⟩) q v) true := by
          funext i
          by_cases hi : i.val < W
          · simp only [snocBool, hi, dite_true]
            by_cases hiq : (⟨i.val, hi⟩ : Fin W) = q
            · have heq : (⟨i.val, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) = ctrlDataEmb W q :=
                Fin.ext (show i.val = q.val from congrArg Fin.val hiq)
              rw [heq, hiq, Function.update_self, Function.update_self]
            · have hne : (⟨i.val, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) ≠ ctrlDataEmb W q :=
                fun h => hiq (Fin.ext (show i.val = q.val from congrArg Fin.val h))
              rw [Function.update_of_ne hne, Function.update_of_ne hiq]
          · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst heq
            have hne : (⟨W, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) ≠ ctrlDataEmb W q := by
              intro h; have := congrArg Fin.val h; dsimp [ctrlDataEmb] at this; omega
            simp only [snocBool, show ¬(W < W) by omega, dite_false, Function.update_of_ne hne]
            exact hsel'
        rw [harg false, harg true]
        simp only [implies_true, true_and, ↓reduceIte]; rfl
    · simp only [copiedEmbed, ite_eq_right_iff] at *
      have hbad : ∃ r : Fin W, x (ctrlCopyWire r) ≠ x (ctrlSelWire W) ∨ x (ctrlAuxWire r) ≠ false := by
        push_neg at hgood; obtain ⟨r, hr⟩ := hgood
        by_cases h1 : x (ctrlCopyWire r) = x (ctrlSelWire W)
        · exact ⟨r, Or.inr (hr h1)⟩
        · exact ⟨r, Or.inl h1⟩
      rw [ite_eq_right hgood]
      split_ifs
      · simp only [Gate.act, Slots.H]
        have hbad_u (v : Bool) : ¬ (∀ r : Fin W,
            (Function.update x (ctrlDataEmb W q) v) (ctrlCopyWire r) =
              (Function.update x (ctrlDataEmb W q) v) (ctrlSelWire W) ∧
            (Function.update x (ctrlDataEmb W q) v) (ctrlAuxWire r) = false) := by
          intro hall; apply hgood; intro r
          have h1 : ctrlCopyWire r ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
          have h2 : ctrlSelWire W ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
          have h3 : ctrlAuxWire r ≠ ctrlDataEmb W q := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
          simpa [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3] using hall r
        simp [copiedEmbed, hbad_u false, hbad_u true]
      · simp [copiedEmbed, hgood]
  | S q =>
    rw [hnoop_rep]; funext x
    by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
    · cases hsel : x (ctrlSelWire W)
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = false := hsel
        simp [copiedEmbed, ctrlGateAct, hgood, hsel, hsel']
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = true := hsel
        simp only [ite_true, Gate.rename, Gate.act, copiedEmbed, ctrlGateAct,
          hgood, hsel, hsel', implies_true, true_and, ↓reduceIte]
        have hproj : snocBool (fun i : Fin W => x ⟨i.val, by unfold ctrlWidth; omega⟩) true =
            fun i : Fin (W + 1) => x ⟨i.val, by unfold ctrlWidth; omega⟩ := by
          funext i; by_cases hi : i.val < W
          · simp [snocBool, hi]
          · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst heq; simp only [snocBool, lt_irrefl, ↓reduceDIte]
            exact hsel'.symm
        rw [hproj]; rfl
    · simp only [copiedEmbed, ite_eq_right hgood]
      split_ifs <;> simp [Gate.rename, Gate.act, copiedEmbed, hgood]
  | T q =>
    rw [hnoop_rep]; funext x
    by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
    · cases hsel : x (ctrlSelWire W)
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = false := hsel
        simp [copiedEmbed, ctrlGateAct, hgood, hsel, hsel']
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = true := hsel
        simp only [ite_true, Gate.rename, Gate.act, copiedEmbed, ctrlGateAct,
          hgood, hsel, hsel', implies_true, true_and, ↓reduceIte]
        have hproj : snocBool (fun i : Fin W => x ⟨i.val, by unfold ctrlWidth; omega⟩) true =
            fun i : Fin (W + 1) => x ⟨i.val, by unfold ctrlWidth; omega⟩ := by
          funext i; by_cases hi : i.val < W
          · simp [snocBool, hi]
          · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst heq; simp only [snocBool, lt_irrefl, ↓reduceDIte]
            exact hsel'.symm
        rw [hproj]; rfl
    · simp only [copiedEmbed, ite_eq_right hgood]
      split_ifs <;> simp [Gate.rename, Gate.act, copiedEmbed, hgood]
  | cnot c t hct =>
    rw [hnoop_rep]; funext x
    by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
    · cases hsel : x (ctrlSelWire W)
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = false := hsel
        simp [copiedEmbed, ctrlGateAct, hgood, hsel, hsel']
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = true := hsel
        simp only [ite_true, Gate.rename, Gate.act, copiedEmbed, ctrlGateAct,
          hgood, hsel, hsel', implies_true, true_and, ↓reduceIte]
        have hgood' : ∀ r : Fin W,
            (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlCopyWire r) =
              (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlSelWire W) ∧
            (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlAuxWire r) = false := by
          intro r
          have h1 : ctrlCopyWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
          have h2 : ctrlSelWire W ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
          have h3 : ctrlAuxWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
          simpa [flipTargets, h1, h2, h3] using hgood r
        rw [ite_eq_left hgood']
        congr 1; funext i
        by_cases hi : i.val < W
        · simp only [snocBool, hi, dite_true, flipTargets, Finset.mem_singleton]
          have heq : ((⟨i.val, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) = ctrlDataEmb W t) ↔
              (⟨i.val, hi⟩ : Fin W) = t := by
            constructor
            · intro h; exact Fin.ext (show i.val = t.val from congrArg Fin.val h)
            · intro h; exact Fin.ext (show i.val = t.val from congrArg Fin.val h)
          simp only [heq]; rfl
        · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst heq
          have hne : (⟨W, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlDataEmb] at this; omega
          simp only [snocBool, show ¬(W < W) by omega, dite_false, flipTargets, Finset.mem_singleton,
            hne, ite_false]
          exact hsel'
    · simp only [copiedEmbed, ite_eq_right hgood]
      split_ifs
      · simp only [Gate.rename, Gate.act, copiedEmbed]
        have hbad' : ¬ (∀ r : Fin W,
            (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlCopyWire r) =
              (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlSelWire W) ∧
            (flipTargets (ctrlDataEmb W c) {ctrlDataEmb W t} x) (ctrlAuxWire r) = false) := by
          intro hall; apply hgood; intro r
          have h1 : ctrlCopyWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlCopyWire, ctrlDataEmb] at this; omega
          have h2 : ctrlSelWire W ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlDataEmb] at this; omega
          have h3 : ctrlAuxWire r ≠ ctrlDataEmb W t := by
            intro h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
          simpa [flipTargets, h1, h2, h3] using hall r
        rw [ite_eq_right hbad']
      · rfl
  | fanout c ts hcts =>
    rw [hnoop_rep]; funext x
    by_cases hgood : ∀ r : Fin W, x (ctrlCopyWire r) = x (ctrlSelWire W) ∧ x (ctrlAuxWire r) = false
    · cases hsel : x (ctrlSelWire W)
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = false := hsel
        simp [copiedEmbed, ctrlGateAct, hgood, hsel, hsel']
      · have hsel' : x ⟨W, by unfold ctrlWidth; omega⟩ = true := hsel
        simp only [ite_true, Gate.rename, Gate.act, copiedEmbed, ctrlGateAct,
          hgood, hsel, hsel', implies_true, true_and, ↓reduceIte]
        have hgood' : ∀ r : Fin W,
            (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlCopyWire r) =
              (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlSelWire W) ∧
            (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlAuxWire r) = false := by
          intro r
          have h1 : ctrlCopyWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega
          have h2 : ctrlSelWire W ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlSelWire] at this; omega
          have h3 : ctrlAuxWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlAuxWire] at this; omega
          simpa [flipTargets, h1, h2, h3] using hgood r
        rw [ite_eq_left hgood']
        congr 1; funext i
        by_cases hi : i.val < W
        · simp only [snocBool, hi, dite_true, flipTargets, Finset.mem_map]
          have hmem : (∃ y ∈ ts, ctrlDataEmb W y = ⟨i.val, by unfold ctrlWidth; omega⟩) ↔
              (⟨i.val, hi⟩ : Fin W) ∈ ts := by
            constructor
            · rintro ⟨y, hy, h⟩; exact (Fin.ext (show y.val = i.val from congrArg Fin.val h) : y = ⟨i.val, hi⟩) ▸ hy
            · intro h; exact ⟨⟨i.val, hi⟩, h, rfl⟩
          simp only [hmem]; rfl
        · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst heq
          have hne : (⟨W, by unfold ctrlWidth; omega⟩ : Fin (ctrlWidth W)) ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb] at this; omega
          simp only [snocBool, show ¬(W < W) by omega, dite_false, flipTargets, hne, ite_false]
          exact hsel'
    · simp only [copiedEmbed, ite_eq_right hgood]
      split_ifs
      · simp only [Gate.rename, Gate.act, copiedEmbed]
        have hbad' : ¬ (∀ r : Fin W,
            (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlCopyWire r) =
              (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlSelWire W) ∧
            (flipTargets (ctrlDataEmb W c) (ts.map (ctrlDataEmb W)) x) (ctrlAuxWire r) = false) := by
          intro hall; apply hgood; intro r
          have h1 : ctrlCopyWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlCopyWire] at this; omega
          have h2 : ctrlSelWire W ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlSelWire] at this; omega
          have h3 : ctrlAuxWire r ∉ ts.map (ctrlDataEmb W) := by
            simp only [Finset.mem_map, not_exists, not_and]; intro y _ h
            have := congrArg Fin.val h; dsimp [ctrlDataEmb, ctrlAuxWire] at this; omega
          simpa [flipTargets, h1, h2, h3] using hall r
        rw [ite_eq_right hbad']
      · rfl

theorem ctrlLayer_cleanPrefix {W : ℕ} (l : Layer (Fin W)) (φ : Ket (Fin (W + 1))) :
    run (ctrlLayer l) (cleanPrefix (ctrlFits W) φ) =
      cleanPrefix (ctrlFits W) (ctrlSweepAct l.gates φ) := by
  unfold ctrlLayer
  rw [run_append, run_append, ctrlCopyLayer_from_clean]
  have hdisj : l.gates.Pairwise fun a b => ∀ t₁ t₂ : Fin 61,
      Disjoint (ctrlInteriorGate t₁ a).support (ctrlInteriorGate t₂ b).support :=
    l.disjoint.imp fun h t₁ t₂ =>
      Disjoint.mono (ctrlInteriorGate_support t₁ _) (ctrlInteriorGate_support t₂ _)
        (ctrlExtSupport_disjoint h)
  have htrans := run_transposed_layers 61 l.gates ctrlInteriorGate hdisj (copiedEmbed φ)
  change run [ctrlCopyLayer W] (run (List.ofFn (ctrlInteriorLayer l)) (copiedEmbed φ)) = _
  rw [show List.ofFn (ctrlInteriorLayer l) = List.ofFn (fun t : Fin 61 =>
    ⟨l.gates.map (ctrlInteriorGate t), List.pairwise_map.mpr (hdisj.imp fun h => h t t)⟩) from rfl,
    htrans]
  have hfold : ∀ (gs : List (Gate (Fin W))) (ψ : Ket (Fin (W + 1))),
      gs.foldl (fun χ g => sweep (List.ofFn fun t : Fin 61 => ctrlInteriorGate t g) χ)
        (copiedEmbed ψ) = copiedEmbed (ctrlSweepAct gs ψ) := by
    intro gs
    induction gs with
    | nil => intro ψ; simp [ctrlSweepAct_nil]
    | cons g gs ih =>
      intro ψ
      rw [List.foldl_cons, ctrlInteriorBlock_act, ih, ctrlSweepAct_cons]
  rw [hfold l.gates φ, ctrlCopyLayer_to_clean]

theorem ctrlProgram_cleanPrefix {W : ℕ} (p : Program (Fin W)) (φ : Ket (Fin (W + 1))) :
    run (ctrlProgram p) (cleanPrefix (ctrlFits W) φ) =
      cleanPrefix (ctrlFits W) (ctrlAction p φ) := by
  induction p generalizing φ with
  | nil => simp [ctrlProgram, ctrlAction_nil]
  | cons l p ih =>
    rw [ctrlProgram, List.flatMap_cons, run_append, ctrlLayer_cleanPrefix]
    change run (ctrlProgram p) _ = _
    rw [ih, ctrlAction_cons]

theorem ctrlProgram_compact_cleanPrefix {W : ℕ} (p : Program (Fin W)) (φ : Ket (Fin (W + 1))) :
    run (Inverse.compact (ctrlProgram p)) (cleanPrefix (ctrlFits W) φ) =
      cleanPrefix (ctrlFits W) (ctrlAction (Inverse.compact p) φ) := by
  have hfwd := ctrlProgram_cleanPrefix p (ctrlAction (Inverse.compact p) φ)
  rw [ctrlAction_cancel_right] at hfwd
  rw [← hfwd, Inverse.compact_cancel]

/-! ## Section 2: `CircuitCode` Transformation & Strict-Logspace `emitControlledProgram` -/

def toffoliSerialCode (a b t : ℕ) : List GateCode :=
  [.H t, .cnot a b, .S a, .cnot t b, .cnot b a, .cnot b t,
   .T a, .T b, .T t, .S b, .cnot t a, .T a, .cnot b t, .S t,
   .cnot a b, .S b, .cnot t a, .T a, .T b, .T t, .H t]

def ctrlActionCode (W : ℕ) : GateCode → GateCode
  | .H q => .fanout (2 * W + 1 + q) []
  | .S q => .S (2 * W + 1 + q)
  | .T q => .T (2 * W + 1 + q)
  | .cnot c t => .cnot (2 * W + 1 + c) t
  | .fanout c ts => .fanout (2 * W + 1 + c) ts

def ctrlCopyCode (W : ℕ) : GateCode :=
  .fanout W ((List.range W).map (fun j => W + 1 + j))

def ctrlInteriorGateCode (W : ℕ) (t : Fin 61) (g : GateCode) : GateCode :=
  let a := primary g
  let b := W + 1 + a
  let aux := 2 * W + 1 + a
  if h1 : t.val < 21 then
    (toffoliSerialCode a b aux)[t.val]'(by simp [toffoliSerialCode]; omega)
  else if t.val = 21 then
    ctrlActionCode W g
  else if h2 : t.val < 43 then
    (toffoliSerialCode a b aux)[t.val - 22]'(by simp [toffoliSerialCode]; omega)
  else
    match g with
    | .H q =>
      if t.val < 50 then
        let u := t.val - 43
        if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
      else if t.val = 50 then
        .cnot (W + 1 + q) q
      else
        let u := t.val - 51
        if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q
    | _ => .fanout a []

def ctrlClockCode (W : ℕ) (row : List GateCode) : List (List GateCode) :=
  [[ctrlCopyCode W]] ++ List.ofFn (fun t : Fin 61 => row.map (ctrlInteriorGateCode W t)) ++
    [[ctrlCopyCode W]]

def ctrlCode (c : CircuitCode) : CircuitCode :=
  ⟨ctrlWidth c.width, c.clocks.flatMap (ctrlClockCode c.width)⟩

private theorem decode_toffoliSerial {W : ℕ} (q : Fin W) (u : Fin 21) :
    let a := ctrlDataEmb W q
    let b := ctrlCopyWire q
    let aux := ctrlAuxWire q
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b, ctrlDataEmb, ctrlCopyWire] at this; omega
    have haa : a ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [a, aux, ctrlDataEmb, ctrlAuxWire] at this; omega
    have hba : b ≠ aux := by intro h; have := congrArg Fin.val h; dsimp [b, aux, ctrlCopyWire, ctrlAuxWire] at this; omega
    ((toffoliSerialCode q.val (W + 1 + q.val) (2 * W + 1 + q.val))[u.val]'(by
      simp [toffoliSerialCode])).decode (ctrlWidth W) =
      some ((toffoliSerial a b aux hab haa hba)[u.val]'(by rw [toffoliSerial_length]; exact u.isLt)) := by
  dsimp only
  have h1 : q.val < ctrlWidth W := by unfold ctrlWidth; omega
  have h2 : W + 1 + q.val < ctrlWidth W := by unfold ctrlWidth; omega
  have h3 : 2 * W + 1 + q.val < ctrlWidth W := by unfold ctrlWidth; omega
  have hne12 : (⟨q.val, h1⟩ : Fin (ctrlWidth W)) ≠ ⟨W + 1 + q.val, h2⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne21 : (⟨W + 1 + q.val, h2⟩ : Fin (ctrlWidth W)) ≠ ⟨q.val, h1⟩ := hne12.symm
  have hne13 : (⟨q.val, h1⟩ : Fin (ctrlWidth W)) ≠ ⟨2 * W + 1 + q.val, h3⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne31 : (⟨2 * W + 1 + q.val, h3⟩ : Fin (ctrlWidth W)) ≠ ⟨q.val, h1⟩ := hne13.symm
  have hne23 : (⟨W + 1 + q.val, h2⟩ : Fin (ctrlWidth W)) ≠ ⟨2 * W + 1 + q.val, h3⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne32 : (⟨2 * W + 1 + q.val, h3⟩ : Fin (ctrlWidth W)) ≠ ⟨W + 1 + q.val, h2⟩ := hne23.symm
  fin_cases u <;>
    simp [toffoliSerialCode, toffoliSerial, GateCode.decode, GateCode.decodeWire, h1, h2, h3,
      hne12, hne21, hne13, hne31, hne23, hne32, ctrlDataEmb, ctrlCopyWire, ctrlAuxWire]

private theorem primary_of_decode {W : ℕ} (gc : GateCode) (g : Gate (Fin W))
    (ok : gc.decode W = some g) : primary gc = (anchor g).val := by
  cases gc with
  | H j | S j | T j =>
    cases h : GateCode.decodeWire W j with
    | none => simp [GateCode.decode, h] at ok
    | some i =>
      simp [GateCode.decode, h] at ok; subst g
      simp only [GateCode.decodeWire] at h
      split at h
      · obtain rfl := Option.some.inj h; rfl
      · simp at h
  | cnot c t =>
    cases hc : GateCode.decodeWire W c with
    | none => simp [GateCode.decode, hc] at ok
    | some i =>
      cases ht : GateCode.decodeWire W t with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some j =>
        by_cases ne : i ≠ j
        · simp [GateCode.decode, hc, ht, ne] at ok; subst g
          simp only [GateCode.decodeWire] at hc
          split at hc
          · obtain rfl := Option.some.inj hc; rfl
          · simp at hc
        · simp [GateCode.decode, hc, ht, ne] at ok
  | fanout c ts =>
    cases hc : GateCode.decodeWire W c with
    | none => simp [GateCode.decode, hc] at ok
    | some i =>
      cases ht : ts.mapM (GateCode.decodeWire W) with
      | none => simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
      | some targets =>
        simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
        obtain ⟨_, rfl⟩ := ok
        simp only [GateCode.decodeWire] at hc
        split at hc
        · obtain rfl := Option.some.inj hc; rfl
        · simp at hc

private theorem mapM_decodeWire_ctrl {W : ℕ} (ts : List ℕ) (vs : List (Fin W))
    (h : ts.mapM (GateCode.decodeWire W) = some vs) :
    ts.mapM (GateCode.decodeWire (ctrlWidth W)) = some (vs.map (ctrlDataEmb W)) := by
  induction ts generalizing vs with
  | nil => simp at h; subst vs; rfl
  | cons a ts ih =>
    cases ha : GateCode.decodeWire W a with
    | none => simp [List.mapM_cons, ha] at h
    | some v =>
      cases hts : ts.mapM (GateCode.decodeWire W) with
      | none => simp [List.mapM_cons, ha, hts] at h
      | some ws =>
        simp [List.mapM_cons, ha, hts] at h; subst vs
        have hv : a < W := by
          simp only [GateCode.decodeWire] at ha; split at ha <;> simp_all
        have ha' : GateCode.decodeWire (ctrlWidth W) a = some (ctrlDataEmb W v) := by
          simp only [GateCode.decodeWire] at ha ⊢
          rw [dite_eq_left hv] at ha
          have hvw : a < ctrlWidth W := by unfold ctrlWidth; omega
          rw [dite_eq_left hvw]
          obtain rfl := Option.some.inj ha
          rfl
        simp [List.mapM_cons, ha', ih ws hts]

private theorem decode_ctrlActionCode {W : ℕ} (gc : GateCode) (g : Gate (Fin W))
    (ok : gc.decode W = some g) :
    (ctrlActionCode W gc).decode (ctrlWidth W) = some (ctrlActionGate g) := by
  cases gc with
  | H j | S j | T j =>
    cases h : GateCode.decodeWire W j with
    | none => simp [GateCode.decode, h] at ok
    | some i =>
      simp [GateCode.decode, h] at ok; subst g
      have hi : j < W := by simp only [GateCode.decodeWire] at h; split at h <;> simp_all
      have hij : i.val = j := by
        simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at h
        exact congrArg Fin.val h.symm
      have haux : 2 * W + 1 + j < ctrlWidth W := by unfold ctrlWidth; omega
      simp [ctrlActionCode, ctrlActionGate, GateCode.decode, GateCode.decodeWire, haux,
        ctrlAuxWire, hij]
  | cnot c t =>
    cases hc : GateCode.decodeWire W c with
    | none => simp [GateCode.decode, hc] at ok
    | some i =>
      cases ht : GateCode.decodeWire W t with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some j =>
        by_cases ne : i ≠ j
        · simp [GateCode.decode, hc, ht, ne] at ok; subst g
          have hi : c < W := by simp only [GateCode.decodeWire] at hc; split at hc <;> simp_all
          have hj : t < W := by simp only [GateCode.decodeWire] at ht; split at ht <;> simp_all
          have hic : i.val = c := by
            simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at hc
            exact congrArg Fin.val hc.symm
          have hjt : j.val = t := by
            simp only [GateCode.decodeWire, hj, dite_true, Option.some.injEq] at ht
            exact congrArg Fin.val ht.symm
          have haux : 2 * W + 1 + c < ctrlWidth W := by unfold ctrlWidth; omega
          have htw : t < ctrlWidth W := by unfold ctrlWidth; omega
          have hne' : (⟨2 * W + 1 + c, haux⟩ : Fin (ctrlWidth W)) ≠ ⟨t, htw⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [ctrlActionCode, ctrlActionGate, GateCode.decode, GateCode.decodeWire, haux, htw,
            hne', ctrlAuxWire, ctrlDataEmb, hic, hjt]
        · simp [GateCode.decode, hc, ht, ne] at ok
  | fanout c ts =>
    cases hc : GateCode.decodeWire W c with
    | none => simp [GateCode.decode, hc] at ok
    | some i =>
      cases ht : ts.mapM (GateCode.decodeWire W) with
      | none => simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
      | some targets =>
        simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
        obtain ⟨_, rfl⟩ := ok
        have hi : c < W := by simp only [GateCode.decodeWire] at hc; split at hc <;> simp_all
        have hic : i.val = c := by
          simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at hc
          exact congrArg Fin.val hc.symm
        have haux : 2 * W + 1 + c < ctrlWidth W := by unfold ctrlWidth; omega
        have hmap := mapM_decodeWire_ctrl ts targets ht
        have hfin : (targets.map (ctrlDataEmb W)).toFinset = targets.toFinset.map (ctrlDataEmb W) := by
          ext x; simp [List.mem_map, Finset.mem_map]
        have hnot : ctrlAuxWire i ∉ (targets.map (ctrlDataEmb W)).toFinset := by
          rw [hfin]; simp only [Finset.mem_map, not_exists, not_and]
          intro y _ h; have := congrArg Fin.val h; dsimp [ctrlAuxWire, ctrlDataEmb] at this; omega
        have hdecC : GateCode.decodeWire (ctrlWidth W) (2 * W + 1 + c) = some (ctrlAuxWire i) := by
          simp [GateCode.decodeWire, haux, ctrlAuxWire, hic]
        simp only [ctrlActionCode, GateCode.decode, Bind.bind, Option.bind, hdecC, hmap,
          dite_eq_left hnot]
        congr 1; simp only [ctrlActionGate, hfin]

private theorem decode_ctrlInteriorGateCode {W : ℕ} (t : Fin 61) (gc : GateCode) (g : Gate (Fin W))
    (ok : gc.decode W = some g) :
    (ctrlInteriorGateCode W t gc).decode (ctrlWidth W) = some (ctrlInteriorGate t g) := by
  have hp := primary_of_decode gc g ok
  unfold ctrlInteriorGateCode ctrlInteriorGate
  dsimp only
  by_cases h1 : t.val < 21
  · simp only [h1, ↓reduceDIte]
    rw [hp]; exact decode_toffoliSerial (anchor g) ⟨t.val, h1⟩
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : t.val = 21
    · simp only [h2, ↓reduceIte]
      exact decode_ctrlActionCode gc g ok
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t.val < 43
      · simp only [h3, ↓reduceDIte]
        rw [hp]; exact decode_toffoliSerial (anchor g) ⟨t.val - 22, by omega⟩
      · simp only [h3, ↓reduceDIte]
        cases gc with
        | H j =>
          cases h : GateCode.decodeWire W j with
          | none => simp [GateCode.decode, h] at ok
          | some i =>
            simp [GateCode.decode, h] at ok; subst g
            have hi : j < W := by simp only [GateCode.decodeWire] at h; split at h <;> simp_all
            have hij : i.val = j := by
              simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at h
              exact congrArg Fin.val h.symm
            have hjw : j < ctrlWidth W := by unfold ctrlWidth; omega
            have hbj : W + 1 + j < ctrlWidth W := by unfold ctrlWidth; omega
            rcases t with ⟨tv, htv_lt⟩
            simp only at h1 h2 h3 ⊢
            interval_cases tv <;>
              simp [hBasisGates, hBasisInvGates, GateCode.decode, GateCode.decodeWire,
                hjw, hbj, ctrlDataEmb, ctrlCopyWire, hij,
                show (⟨W + 1 + j, hbj⟩ : Fin (ctrlWidth W)) ≠ ⟨j, hjw⟩ by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega]
        | S j | T j =>
          cases h : GateCode.decodeWire W j with
          | none => simp [GateCode.decode, h] at ok
          | some i =>
            simp [GateCode.decode, h] at ok; subst g
            have hi : j < W := by simp only [GateCode.decodeWire] at h; split at h <;> simp_all
            have hij : i.val = j := by
              simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at h
              exact congrArg Fin.val h.symm
            have hjw : j < ctrlWidth W := by unfold ctrlWidth; omega
            simp [GateCode.decode, GateCode.decodeWire, hjw, primary, anchor, ctrlDataEmb, hij]
        | cnot c t' =>
          cases hc : GateCode.decodeWire W c with
          | none => simp [GateCode.decode, hc] at ok
          | some i =>
            cases ht : GateCode.decodeWire W t' with
            | none => simp [GateCode.decode, hc, ht] at ok
            | some j =>
              by_cases ne : i ≠ j
              · simp [GateCode.decode, hc, ht, ne] at ok; subst g
                have hi : c < W := by simp only [GateCode.decodeWire] at hc; split at hc <;> simp_all
                have hic : i.val = c := by
                  simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at hc
                  exact congrArg Fin.val hc.symm
                have hcw : c < ctrlWidth W := by unfold ctrlWidth; omega
                simp [GateCode.decode, GateCode.decodeWire, hcw, primary, anchor, ctrlDataEmb, hic]
              · simp [GateCode.decode, hc, ht, ne] at ok
        | fanout c ts =>
          cases hc : GateCode.decodeWire W c with
          | none => simp [GateCode.decode, hc] at ok
          | some i =>
            cases ht : ts.mapM (GateCode.decodeWire W) with
            | none => simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
            | some targets =>
              simp [GateCode.decode, Bind.bind, Option.bind, hc, ht] at ok
              obtain ⟨_, rfl⟩ := ok
              have hi : c < W := by simp only [GateCode.decodeWire] at hc; split at hc <;> simp_all
              have hic : i.val = c := by
                simp only [GateCode.decodeWire, hi, dite_true, Option.some.injEq] at hc
                exact congrArg Fin.val hc.symm
              have hcw : c < ctrlWidth W := by unfold ctrlWidth; omega
              simp [GateCode.decode, GateCode.decodeWire, hcw, primary, anchor, ctrlDataEmb, hic]

private theorem decode_ctrlCopyCode (W : ℕ) :
    decodeClock (ctrlWidth W) [ctrlCopyCode W] = some (ctrlCopyLayer W) := by
  have hmap : ((List.range W).map fun j => W + 1 + j).mapM (GateCode.decodeWire (ctrlWidth W)) =
      some ((List.finRange W).map ctrlCopyWire) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    have hrec : ∀ (js : List (Fin W)),
        (js.map fun q => W + 1 + q.val).mapM (GateCode.decodeWire (ctrlWidth W)) =
          some (js.map ctrlCopyWire) := by
      intro js
      induction js with
      | nil => rfl
      | cons q js ih =>
        have hq : W + 1 + q.val < ctrlWidth W := by unfold ctrlWidth; omega
        simp [List.map_cons, List.mapM_cons, GateCode.decodeWire, hq, ctrlCopyWire, ih]
    exact hrec (List.finRange W)
  have hfin : ((List.finRange W).map ctrlCopyWire).toFinset = Finset.univ.image ctrlCopyWire := by
    ext x; simp [List.mem_map, Finset.mem_image]
  have hsel : GateCode.decodeWire (ctrlWidth W) W = some (ctrlSelWire W) := by
    have hw : W < ctrlWidth W := by unfold ctrlWidth; omega
    simp [GateCode.decodeWire, ctrlSelWire, hw]
  have hnot : ctrlSelWire W ∉ ((List.finRange W).map ctrlCopyWire).toFinset := by
    rw [hfin]; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro q h; have := congrArg Fin.val h; dsimp [ctrlSelWire, ctrlCopyWire] at this; omega
  have hdec : (ctrlCopyCode W).decode (ctrlWidth W) =
      some (Gate.fanout (ctrlSelWire W) (Finset.univ.image ctrlCopyWire) (by rw [← hfin]; exact hnot)) := by
    simp only [ctrlCopyCode, GateCode.decode, Bind.bind, Option.bind, hsel, hmap, hfin]
    rw [dite_eq_left (by rw [← hfin]; exact hnot)]
  unfold decodeClock ctrlCopyLayer
  simp only [List.mapM_cons, List.mapM_nil, hdec, Bind.bind, Option.bind, Pure.pure, Option.pure_def,
    List.pairwise_singleton, ↓reduceDIte]

private theorem mapM_transform_ctrl {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (a : α → γ) (b : β → δ) (one : ∀ x y, f x = some y → g (a x) = some (b y))
    (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    (xs.map a).mapM g = some (ys.map b) := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at ok
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at ok
      | some zs =>
        simp [List.mapM_cons, hx, ht] at ok; subst ys
        simp [List.mapM_cons, one x y hx, ih zs ht]

private theorem mapM_flatMap_ctrl {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (a : α → List γ) (b : β → List δ) (one : ∀ x y, f x = some y → (a x).mapM g = some (b y))
    (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    (xs.flatMap a).mapM g = some (ys.flatMap b) := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at ok
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at ok
      | some zs =>
        simp [List.mapM_cons, hx, ht] at ok; subst ys
        simp [List.flatMap_cons, List.mapM_append, one x y hx, ih zs ht]

private theorem clock_gates_of_decode_ctrl {w : ℕ} (row : List GateCode) (q : Layer (Fin w))
    (ok : decodeClock w row = some q) : row.mapM (GateCode.decode w) = some q.gates := by
  unfold decodeClock at ok
  cases hs : row.mapM (GateCode.decode w) with
  | none => simp [hs] at ok
  | some gs =>
    simp only [hs] at ok
    change (if h : gs.Pairwise (fun g h => Disjoint g.support h.support) then
      some (⟨gs, h⟩ : Layer (Fin w)) else none) = some q at ok
    split at ok
    · obtain rfl := Option.some.inj ok; rfl
    · simp at ok

theorem ctrlCode_decode (c : CircuitCode) (p : Program (Fin c.width)) (valid : c.decode = some p) :
    (ctrlCode c).decode = some (ctrlProgram p) := by
  unfold CircuitCode.decode ctrlCode ctrlProgram
  apply mapM_flatMap_ctrl _ _ _ _ _ c.clocks p valid
  intro row l hrow
  have hgates := clock_gates_of_decode_ctrl row l hrow
  have hcopy := decode_ctrlCopyCode c.width
  have hint (t : Fin 61) :
      decodeClock (ctrlWidth c.width) (row.map (ctrlInteriorGateCode c.width t)) =
        some (ctrlInteriorLayer l t) := by
    unfold decodeClock ctrlInteriorLayer
    rw [mapM_transform_ctrl _ _ _ _ (decode_ctrlInteriorGateCode t) row l.gates hgates]
    simp only [Bind.bind, Option.bind]
    have hpw : List.Pairwise (fun g h => Disjoint g.support h.support)
        (l.gates.map (ctrlInteriorGate t)) :=
      List.pairwise_map.mpr (l.disjoint.imp fun h =>
        Disjoint.mono (ctrlInteriorGate_support t _) (ctrlInteriorGate_support t _)
          (ctrlExtSupport_disjoint h))
    rw [dite_eq_left hpw]
  have hofFn : (List.ofFn fun t : Fin 61 => row.map (ctrlInteriorGateCode c.width t)).mapM
      (decodeClock (ctrlWidth c.width)) = some (List.ofFn (ctrlInteriorLayer l)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    exact mapM_transform_ctrl (fun t => some t) _ _ _ (fun t _ h => by
      obtain rfl := Option.some.inj h; exact hint t) (List.finRange 61) (List.finRange 61)
      (by induction List.finRange 61 with | nil => rfl | cons a as ih => simp [ih])
  simp only [ctrlClockCode, ctrlLayer, List.mapM_append, List.mapM_cons, List.mapM_nil,
    hcopy, hofFn, Bind.bind, Option.bind, Pure.pure, Option.pure_def]

/-! ### Strict-logspace query emitter for `ctrlCode` -/

private def qC (n : ℕ) : Query := smallQuery n
private def qEq (x y yes no : Query) : Query := chooseEqQ x y yes no
private def qLt (x y yes no : Query) : Query := chooseLtQ x y yes no

private def ctrlSrcWidth (m : Transducer) : Query :=
  constQ (TerminalMergeReceiver.declaredCircuitWidth m)

private def ctrlOutWidth (m : Transducer) : Query :=
  addQ (mulQ (qC 3) (ctrlSrcWidth m)) (qC 1)

private def ctrlSrcClocks (m : Transducer) : Query :=
  .pullback clockCountQuery m.lengthQuery m.bitQuery

private def ctrlOutClocks (m : Transducer) : Query :=
  mulQ (ctrlSrcClocks m) (qC 63)

private def ctrlSrcClk (t : Query) : Query := divQ t (qC 63)
private def ctrlTick (t : Query) : Query := modQ t (qC 63)

private def ctrlSrcGates (m : Transducer) (t : Query) : Query :=
  gateCount 0 m (qC 0) (ctrlSrcClk t)

private def ctrlRowCount (m : Transducer) (t : Query) : Query :=
  qEq (ctrlTick t) (qC 0) (qC 1)
    (qEq (ctrlTick t) (qC 62) (qC 1) (ctrlSrcGates m t))

private def ctrlSrcField (m : Transducer) (t g f : Query) : Query :=
  fieldValue 0 m (qC 0) (ctrlSrcClk t) g f

private def ctrlSrcTag (m : Transducer) (t g : Query) : Query :=
  ctrlSrcField m t g (qC 0)

private def ctrlSrcPrim (m : Transducer) (t g : Query) : Query :=
  ctrlSrcField m t g (qC 1)

/-- Opcode of the `u`-th gate (`u < 21`) in `toffoliSerialCode`. -/
private def toffOpQ (u : Query) : Query :=
  qEq u (qC 0) (qC 0) (qEq u (qC 20) (qC 0)
  (qEq u (qC 2) (qC 1) (qEq u (qC 9) (qC 1) (qEq u (qC 13) (qC 1) (qEq u (qC 15) (qC 1)
  (qEq u (qC 6) (qC 2) (qEq u (qC 7) (qC 2) (qEq u (qC 8) (qC 2) (qEq u (qC 11) (qC 2)
  (qEq u (qC 17) (qC 2) (qEq u (qC 18) (qC 2) (qEq u (qC 19) (qC 2) (qC 3)))))))))))))

/-- Field 1 (primary wire) of `toffoliSerialCode a b aux` at step `u < 21`. -/
private def toffF1Q (u a b aux : Query) : Query :=
  qEq u (qC 0) aux (qEq u (qC 20) aux (qEq u (qC 3) aux (qEq u (qC 8) aux
  (qEq u (qC 10) aux (qEq u (qC 13) aux (qEq u (qC 16) aux (qEq u (qC 19) aux
  (qEq u (qC 4) b (qEq u (qC 5) b (qEq u (qC 7) b (qEq u (qC 9) b
  (qEq u (qC 12) b (qEq u (qC 15) b (qEq u (qC 18) b a))))))))))))))

/-- Field 2 (target wire, for CNOT steps) of `toffoliSerialCode a b aux` at step `u < 21`. -/
private def toffF2Q (u a b aux : Query) : Query :=
  qEq u (qC 1) b (qEq u (qC 3) b (qEq u (qC 14) b
  (qEq u (qC 5) aux (qEq u (qC 12) aux a))))

/-- Length of `toffoliSerialCode` gate at step `u < 21`: 3 if CNOT, else 2. -/
private def toffLenQ (u : Query) : Query :=
  qEq (toffOpQ u) (qC 3) (qC 3) (qC 2)

/-- Opcode for `hBasis` (`k ∈ [44..50]`) and `hBasisInv` (`k ∈ [52..61]`). -/
private def hBasisOpQ (k : Query) : Query :=
  qEq k (qC 47) (qC 0) (qEq k (qC 49) (qC 0) (qEq k (qC 55) (qC 0) (qEq k (qC 60) (qC 0)
  (qEq k (qC 48) (qC 2) (qEq k (qC 59) (qC 2) (qC 1))))))

private def ctrlGateLen (m : Transducer) (t g : Query) : Query :=
  let k := ctrlTick t
  let W := ctrlSrcWidth m
  let tag := ctrlSrcTag m t g
  qEq k (qC 0) (addQ (qC 3) W)
  (qEq k (qC 62) (addQ (qC 3) W)
  (qLt k (qC 22) (toffLenQ (subQ k (qC 1)))
  (qEq k (qC 22) (qEq tag (qC 0) (qC 3) (fieldCount 0 m (qC 0) (ctrlSrcClk t) g))
  (qLt k (qC 44) (toffLenQ (subQ k (qC 23)))
  (qEq tag (qC 0) (qEq k (qC 51) (qC 3) (qC 2)) (qC 3))))))

private def ctrlGateField (m : Transducer) (t g f : Query) : Query :=
  let k := ctrlTick t
  let W := ctrlSrcWidth m
  let tag := ctrlSrcTag m t g
  let a := ctrlSrcPrim m t g
  let b := addQ (addQ W (qC 1)) a
  let aux := addQ (addQ (mulQ (qC 2) W) (qC 1)) a
  let copyField := qEq f (qC 0) (qC 4) (qEq f (qC 1) W (qEq f (qC 2) W (addQ (addQ W (qC 1)) (subQ f (qC 3)))))
  let toffField (u : Query) := qEq f (qC 0) (toffOpQ u) (qEq f (qC 1) (toffF1Q u a b aux) (toffF2Q u a b aux))
  let actField := qEq tag (qC 0)
    (qEq f (qC 0) (qC 4) (qEq f (qC 1) aux (qC 0)))
    (qEq f (qC 1) aux (ctrlSrcField m t g f))
  let hadField := qEq tag (qC 0)
    (qEq k (qC 51)
      (qEq f (qC 0) (qC 3) (qEq f (qC 1) b a))
      (qEq f (qC 0) (hBasisOpQ k) a))
    (qEq f (qC 0) (qC 4) (qEq f (qC 1) a (qC 0)))
  qEq k (qC 0) copyField
  (qEq k (qC 62) copyField
  (qLt k (qC 22) (toffField (subQ k (qC 1)))
  (qEq k (qC 22) actField
  (qLt k (qC 44) (toffField (subQ k (qC 23))) hadField))))

private def ctrlByteCap (m : Transducer) : Query :=
  addQ (constQ m.lengthQuery) (qC 5)

private def ctrlStride (m : Transducer) : Query :=
  mulQ (qC 4) (ctrlByteCap m)

private def ctrlEmitClock (m : Transducer) : Transducer :=
  let d := (ctrlOutClocks m).outputDegree
  emitIndexedGateRow d (ctrlRowCount m (positionQuery d)) (ctrlByteCap m) (ctrlStride m)
    (ctrlGateLen m) (ctrlGateField m)

/-- Strict-logspace transducer lifting any validated native circuit on `Fin W`
to its controlled version `ctrlProgram p` on `Fin (3 * W + 1)`. -/
@[no_expose] def emitControlledProgram (m : Transducer) : Transducer :=
  (emitUnary (ctrlOutWidth m)).append (indexedRecordList (ctrlOutClocks m) (ctrlEmitClock m))

theorem emitControlledProgram_workspace (m : Transducer) :
    ∃ C, ∀ N, (emitControlledProgram m).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitControlledProgram m).workspaceBits_le⟩

private theorem toffoli_fields_match (u : Fin 21) (a b aux : ℕ) (aQ bQ auxQ uQ fQ : Query)
    (t : Input) (i : ℕ) (hu : uQ.eval t i = u.val) (ha : aQ.eval t i = a)
    (hb : bQ.eval t i = b) (haux : auxQ.eval t i = aux) :
    let g := (toffoliSerialCode a b aux)[u.val]'(by simp [toffoliSerialCode])
    (toffLenQ uQ).eval t i = (nativeGateFields g).length ∧
    ∀ k : Fin (nativeGateFields g).length, fQ.eval t i = k.val →
      (qEq fQ (qC 0) (toffOpQ uQ) (qEq fQ (qC 1) (toffF1Q uQ aQ bQ auxQ) (toffF2Q uQ aQ bQ auxQ))).eval t i =
        (nativeGateFields g)[k.val] := by
  fin_cases u <;> (
    constructor
    · simp [toffLenQ, toffOpQ, qEq, qC, chooseEqQ_eval, smallQuery_eval, hu, toffoliSerialCode,
        nativeGateFields, opcode, primary, extraFields]
    · rintro ⟨kv, hkv_lt⟩ hk
      simp only [toffoliSerialCode, nativeGateFields, opcode, primary, extraFields,
        List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons, List.length_nil] at hkv_lt hk ⊢
      interval_cases kv <;>
        simp [qEq, qC, toffOpQ, toffF1Q, toffF2Q, chooseEqQ_eval, smallQuery_eval,
          hu, ha, hb, haux, hk])

private theorem ctrl_width_lt_bits (c : CircuitCode) : c.width < c.bits.length := by
  simp only [CircuitCode.bits, List.length_append, putNat_length]; omega

private theorem toffoliSerialCode_len_le (a b aux : ℕ) (u : Fin 21) :
    (nativeGateFields ((toffoliSerialCode a b aux)[u.val]'(by simp [toffoliSerialCode]))).length ≤ 3 := by
  fin_cases u <;> simp [toffoliSerialCode, nativeGateFields, opcode, primary, extraFields]

private theorem toffoliSerialCode_field_lt (a b aux M : ℕ)
    (ha : a < M) (hb : b < M) (haux : aux < M) (h3 : 3 < M) (u : Fin 21) (f : ℕ)
    (hf : f ∈ nativeGateFields ((toffoliSerialCode a b aux)[u.val]'(by simp [toffoliSerialCode]))) :
    f < M := by
  fin_cases u <;> (
    simp [toffoliSerialCode, nativeGateFields, opcode, primary, extraFields] at hf
    rcases hf with rfl | rfl | rfl <;> omega)

private theorem toffLenQ_eval_eq (u : Fin 21) (a b aux : ℕ) (uQ : Query) (t : Input) (i : ℕ)
    (hu : uQ.eval t i = u.val) :
    (toffLenQ uQ).eval t i =
      (nativeGateFields ((toffoliSerialCode a b aux)[u.val]'(by simp [toffoliSerialCode]))).length := by
  fin_cases u <;>
    simp [toffLenQ, toffOpQ, qEq, qC, chooseEqQ_eval, smallQuery_eval, hu, toffoliSerialCode,
      nativeGateFields, opcode, primary, extraFields]

private theorem hBasis_fields_match (kv W q fv : ℕ) (h44 : 44 ≤ kv) (h62 : kv < 62)
    (kQ fQ aQ bQ : Query) (t : Input) (idx : ℕ)
    (hk : kQ.eval t idx = kv) (hf : fQ.eval t idx = fv)
    (ha : aQ.eval t idx = q) (hb : bQ.eval t idx = W + 1 + q)
    (g : GateCode)
    (hg : g = if kv - 1 < 50 then
        let u := kv - 1 - 43
        if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
      else if kv - 1 = 50 then
        .cnot (W + 1 + q) q
      else
        let u := kv - 1 - 51
        if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q)
    (hlt : fv < (nativeGateFields g).length) :
    (qEq kQ (qC 51)
      (qEq fQ (qC 0) (qC 3) (qEq fQ (qC 1) bQ aQ))
      (qEq fQ (qC 0) (hBasisOpQ kQ) aQ)).eval t idx =
    (nativeGateFields g)[fv] := by
  subst hg
  interval_cases kv <;> (
    simp [nativeGateFields, opcode, primary, extraFields] at hlt
    interval_cases fv <;>
      simp [hBasisOpQ, qEq, qC, chooseEqQ_eval, smallQuery_eval, hk, hf, ha, hb,
        nativeGateFields, opcode, primary, extraFields])

set_option maxHeartbeats 3000000 in
private theorem ctrl_emit_clock_output (m : Transducer) (t : Input) (c : CircuitCode)
    (out : m.output t = Input.ofList c.bits) (j : Fin c.clocks.length) (k : Fin 63)
    (fit : j.val * 63 + k.val < (t.length + 2) ^ (ctrlOutClocks m).outputDegree) :
    let row := c.clocks[j.val]
    let outRow := (ctrlClockCode c.width row)[k.val]'(by simp [ctrlClockCode])
    indexedOutput (ctrlOutClocks m).outputDegree (ctrlEmitClock m) t (j.val * 63 + k.val) =
      Input.ofList (putList putGate outRow) := by
  dsimp only
  let row := c.clocks[j.val]
  let outRow := (ctrlClockCode c.width row)[k.val]'(by simp [ctrlClockCode])
  let time := j.val * 63 + k.val
  let q := positionQuery (ctrlOutClocks m).outputDegree
  have src : indexedOutput 0 m t 0 = Input.ofList c.bits := by simpa using out
  have hW_eval (idx : ℕ) : (ctrlSrcWidth m).eval t idx = c.width := by
    rw [ctrlSrcWidth, constQ_eval]
    exact TerminalMergeReceiver.declaredCircuitWidth_coded m t c out 0
  have hcap_eval (idx : ℕ) : (ctrlByteCap m).eval t idx = c.bits.length + 5 := by
    have h : m.lengthQuery.eval t 0 = c.bits.length := congrArg Input.length out
    simp [ctrlByteCap, addQ_eval, constQ_eval, qC, smallQuery_eval, h]
  have hstride_eval (idx : ℕ) : (ctrlStride m).eval t idx = 4 * (c.bits.length + 5) := by
    simp [ctrlStride, mulQ_eval, qC, smallQuery_eval, hcap_eval]
  have hW_lt : c.width < c.bits.length := ctrl_width_lt_bits c
  have hclk_eval (tq : Query) (idx : ℕ) (ht : tq.eval t idx = time) :
      (ctrlSrcClk tq).eval t idx = j.val ∧ (ctrlTick tq).eval t idx = k.val := by
    simp only [ctrlSrcClk, ctrlTick, divQ_eval, modQ_eval, qC, smallQuery_eval, ht]
    exact ⟨by dsimp [time]; omega, by dsimp [time]; omega⟩
  have houtRow_copy (hk : k.val = 0 ∨ k.val = 62) : outRow = [ctrlCopyCode c.width] := by
    rcases hk with h0 | h62
    · simp [outRow, ctrlClockCode, h0]
    · simp [outRow, ctrlClockCode, h62]
  have houtRow_int (h1 : k.val ≠ 0) (h2 : k.val ≠ 62) :
      outRow = row.map (ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩) := by
    have hk_eq : k.val = (k.val - 1) + 1 := by omega
    have hlt : k.val - 1 < 61 := by omega
    have hmain : ∀ m (hm : m < 61),
        (ctrlClockCode c.width row)[m + 1]'(by simp [ctrlClockCode]; omega) =
          row.map (ctrlInteriorGateCode c.width ⟨m, hm⟩) := by
      intro m hm
      simp only [ctrlClockCode, List.singleton_append, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    simpa [outRow, ← hk_eq] using hmain (k.val - 1) hlt
  have hlenEq : (ctrlRowCount m q).eval t time = outRow.length := by
    obtain ⟨hc, hk⟩ := hclk_eval q time (positionQuery_eval _ _ _ fit)
    simp only [ctrlRowCount, qEq, qC, chooseEqQ_eval, smallQuery_eval, hk]
    by_cases h0 : k.val = 0
    · rw [ite_eq_left h0, houtRow_copy (Or.inl h0)]; rfl
    · rw [ite_eq_right h0]
      by_cases h62 : k.val = 62
      · rw [ite_eq_left h62, houtRow_copy (Or.inr h62)]; rfl
      · rw [ite_eq_right h62, houtRow_int h0 h62]
        have hg := gateCount_eval 0 m (qC 0) (ctrlSrcClk q) t c time 0 j
          (smallQuery_eval ..) hc (by simp) src
        change (gateCount 0 m (qC 0) (ctrlSrcClk q)).eval t time = _
        rw [hg]; simp [row]
  have bounded (s : Fin row.length) (f : Fin (nativeGateFields row[s.val]).length) :
      (nativeGateFields row[s.val])[f.val] < c.bits.length := originalField_lt c j s f
  have rawLen (s : Fin row.length) : (nativeGateFields row[s.val]).length ≤ c.bits.length :=
    (fieldSize c j s).le
  have hcopyFields : nativeGateFields (ctrlCopyCode c.width) =
      4 :: c.width :: c.width :: (List.range c.width).map (fun r => c.width + 1 + r) := by
    simp [nativeGateFields, ctrlCopyCode, opcode, primary, extraFields]
  unfold ctrlEmitClock
  refine emitIndexedGateRow_output _ _ _ _ _ _ _ _ fit outRow (c.bits.length + 5)
    hlenEq (hcap_eval time) (by rw [hstride_eval]; omega) ?_ ?_ ?_ ?_
  · -- room
    intro g hg
    by_cases h0 : k.val = 0 ∨ k.val = 62
    · rw [houtRow_copy h0, List.mem_singleton] at hg; subst hg
      rw [hcopyFields]; simp; omega
    · push Not at h0
      rw [houtRow_int h0.1 h0.2] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg0
      unfold ctrlInteriorGateCode
      dsimp only
      by_cases ha : k.val - 1 < 21
      · simp only [ha, ↓reduceDIte]
        have hle := toffoliSerialCode_len_le (primary row[s]) (c.width + 1 + primary row[s])
          (2 * c.width + 1 + primary row[s]) ⟨k.val - 1, ha⟩
        dsimp only at hle; omega
      · simp only [ha, ↓reduceDIte]
        by_cases hb : k.val - 1 = 21
        · simp only [hb, ↓reduceIte]
          cases hr : row[s] with
          | H q => simp only [ctrlActionCode, nativeGateFields, opcode, primary, extraFields, List.length_cons, List.length_nil]; omega
          | S q | T q => simp only [ctrlActionCode, nativeGateFields, opcode, primary, extraFields, List.length_cons, List.length_nil]; omega
          | cnot a b => simp only [ctrlActionCode, nativeGateFields, opcode, primary, extraFields, List.length_cons, List.length_nil]; omega
          | fanout a ts =>
            have := rawLen ⟨s, hs⟩
            simp only [hr, ctrlActionCode, nativeGateFields, opcode, primary, extraFields,
              List.length_cons] at this ⊢; omega
        · simp only [hb, ↓reduceIte]
          by_cases hc : k.val - 1 < 43
          · simp only [hc, ↓reduceDIte]
            have hle := toffoliSerialCode_len_le (primary row[s]) (c.width + 1 + primary row[s])
              (2 * c.width + 1 + primary row[s]) ⟨k.val - 1 - 22, by omega⟩
            dsimp only at hle; omega
          · simp only [hc, ↓reduceDIte]
            cases hr : row[s] with
            | H q =>
              dsimp only
              split_ifs <;> (simp only [nativeGateFields, opcode, primary, extraFields, List.length_cons, List.length_nil]; omega)
            | S _ | T _ | cnot _ _ | fanout _ _ =>
              simp only [nativeGateFields, opcode, primary, extraFields, List.length_cons, List.length_nil]; omega
  · -- small
    intro g hg f hf
    rw [hstride_eval]
    by_cases h0 : k.val = 0 ∨ k.val = 62
    · rw [houtRow_copy h0, List.mem_singleton] at hg; subst hg
      rw [hcopyFields] at hf
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hf
      rcases hf with rfl | rfl | rfl | ⟨r, hr, rfl⟩ <;> omega
    · push Not at h0
      rw [houtRow_int h0.1 h0.2] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg0
      have hprim_lt : primary row[s] < c.bits.length :=
        bounded ⟨s, hs⟩ ⟨1, by simp [nativeGateFields]⟩
      unfold ctrlInteriorGateCode at hf
      dsimp only at hf
      by_cases ha : k.val - 1 < 21
      · simp only [ha, ↓reduceDIte] at hf
        exact toffoliSerialCode_field_lt (primary row[s]) (c.width + 1 + primary row[s])
          (2 * c.width + 1 + primary row[s]) (4 * (c.bits.length + 5))
          (by omega) (by omega) (by omega) (by omega) ⟨k.val - 1, ha⟩ f hf
      · simp only [ha, ↓reduceDIte] at hf
        by_cases hb : k.val - 1 = 21
        · simp only [hb, ↓reduceIte] at hf
          cases hr : row[s] with
          | H q | S q | T q =>
            simp [hr, ctrlActionCode, nativeGateFields, opcode, primary, extraFields] at hf
            have hq : q < c.bits.length := by simpa [hr, primary] using hprim_lt
            rcases hf with rfl | rfl | rfl <;> omega
          | cnot a b =>
            simp [hr, ctrlActionCode, nativeGateFields, opcode, primary, extraFields] at hf
            have ha' : a < c.bits.length := by simpa [hr, primary] using hprim_lt
            have hb' : b < c.bits.length := by
              have := bounded ⟨s, hs⟩ ⟨2, by simp [hr, nativeGateFields, extraFields]⟩
              simpa [hr, nativeGateFields, extraFields] using this
            rcases hf with rfl | rfl | rfl <;> omega
          | fanout a ts =>
            simp only [hr, ctrlActionCode, nativeGateFields, opcode, primary, extraFields,
              List.mem_cons] at hf
            have ha' : a < c.bits.length := by simpa [hr, primary] using hprim_lt
            rcases hf with rfl | rfl | rfl | hf'
            · omega
            · omega
            · have hts_len := bounded ⟨s, hs⟩ ⟨2, by simp [hr, nativeGateFields, extraFields]⟩
              simp only [hr, nativeGateFields, extraFields, List.getElem_cons_succ, List.getElem_cons_zero] at hts_len
              omega
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf'
              have hmem := bounded ⟨s, hs⟩ ⟨idx + 3, by simp [hr, nativeGateFields, extraFields]; omega⟩
              simp only [hr, nativeGateFields, extraFields, List.getElem_cons_succ, List.getElem_cons_zero] at hmem
              omega
        · simp only [hb, ↓reduceIte] at hf
          by_cases hc : k.val - 1 < 43
          · simp only [hc, ↓reduceDIte] at hf
            exact toffoliSerialCode_field_lt (primary row[s]) (c.width + 1 + primary row[s])
              (2 * c.width + 1 + primary row[s]) (4 * (c.bits.length + 5))
              (by omega) (by omega) (by omega) (by omega) ⟨k.val - 1 - 22, by omega⟩ f hf
          · simp only [hc, ↓reduceDIte] at hf
            cases hr : row[s] with
            | H q =>
              have hq : q < c.bits.length := by simpa [hr, primary] using hprim_lt
              rw [hr] at hf
              split_ifs at hf <;>
                (simp only [nativeGateFields, opcode, primary, extraFields, List.mem_cons,
                  List.not_mem_nil, or_false] at hf;
                 rcases hf with rfl | rfl | rfl <;> omega)
            | S _ | T _ | cnot _ _ | fanout _ _ =>
              rw [hr] at hf hprim_lt
              simp only [nativeGateFields, opcode, primary, extraFields, List.mem_cons,
                List.not_mem_nil, or_false, List.length_nil] at hf hprim_lt
              rcases hf with rfl | rfl | rfl <;> omega
  · -- lengths
    intro g tq gq idx ht hg
    obtain ⟨hc, hk⟩ := hclk_eval tq idx ht
    by_cases h0 : k.val = 0 ∨ k.val = 62
    · have hout_eq : outRow[g.val] = ctrlCopyCode c.width := by
        have hlen1 : outRow.length = 1 := by rw [houtRow_copy h0]; rfl
        have hg0 : g.val = 0 := by omega
        simp [houtRow_copy h0, hg0]
      rw [hout_eq, hcopyFields]
      simp only [ctrlGateLen, qEq, qC, chooseEqQ_eval, addQ_eval, smallQuery_eval, hk, hW_eval]
      rcases h0 with h0 | h62
      · simp [h0]; omega
      · simp [h62]; omega
    · push Not at h0
      have hlen_out : outRow.length = row.length := by
        rw [houtRow_int h0.1 h0.2, List.length_map]
      have hglt : g.val < row.length := hlen_out ▸ g.isLt
      let s : Fin row.length := ⟨g.val, hglt⟩
      have hout_eq : outRow[g.val] = ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] := by
        simp [houtRow_int h0.1 h0.2, s]
      have htag : (ctrlSrcTag m tq gq).eval t idx = opcode row[s.val] :=
        fieldValue_eval 0 m (qC 0) (ctrlSrcClk tq) gq (qC 0) t c idx 0 j s
          ⟨0, by simp [nativeGateFields]⟩ (smallQuery_eval ..) hc hg (smallQuery_eval ..) (by simp) src
      have hfc : (fieldCount 0 m (smallQuery 0) (ctrlSrcClk tq) gq).eval t idx = (nativeGateFields row[s.val]).length :=
        fieldCount_eval 0 m (smallQuery 0) (ctrlSrcClk tq) gq t c idx 0 j s (smallQuery_eval ..) hc hg (by simp) src
      rw [hout_eq]
      simp only [ctrlGateLen, qEq, qLt, qC, chooseEqQ_eval, chooseLtQ_eval, smallQuery_eval, hk,
        h0.1, h0.2, ite_false]
      by_cases h1 : k.val < 22
      · rw [ite_eq_left h1]
        have hu : (subQ (ctrlTick tq) (smallQuery 1)).eval t idx = k.val - 1 := by
          simp [subQ_eval, smallQuery_eval, hk]
        dsimp only [ctrlInteriorGateCode]
        rw [dite_eq_left (show k.val - 1 < 21 by omega)]
        exact toffLenQ_eval_eq ⟨k.val - 1, by omega⟩ (primary row[s.val])
          (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val])
          (subQ (ctrlTick tq) (smallQuery 1)) t idx hu
      · rw [ite_eq_right h1]
        by_cases h2 : k.val = 22
        · rw [ite_eq_left h2]
          dsimp only [ctrlInteriorGateCode]
          rw [dite_eq_right (show ¬(k.val - 1 < 21) by omega),
            ite_eq_left (show k.val - 1 = 21 by omega), htag, hfc]
          cases row[s.val] <;> simp [ctrlActionCode, opcode, nativeGateFields, extraFields]
        · rw [ite_eq_right h2]
          by_cases h3 : k.val < 44
          · rw [ite_eq_left h3]
            have hu : (subQ (ctrlTick tq) (smallQuery 23)).eval t idx = k.val - 23 := by
              simp [subQ_eval, smallQuery_eval, hk]
            dsimp only [ctrlInteriorGateCode]
            rw [dite_eq_right (show ¬(k.val - 1 < 21) by omega),
              ite_eq_right (show k.val - 1 ≠ 21 by omega),
              dite_eq_left (show k.val - 1 < 43 by omega)]
            have heq : k.val - 1 - 22 = k.val - 23 := by omega
            simpa only [heq] using toffLenQ_eval_eq ⟨k.val - 23, by omega⟩ (primary row[s.val])
              (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val])
              (subQ (ctrlTick tq) (smallQuery 23)) t idx hu
          · rw [ite_eq_right h3]
            dsimp only [ctrlInteriorGateCode]
            rw [dite_eq_right (show ¬(k.val - 1 < 21) by omega),
              ite_eq_right (show k.val - 1 ≠ 21 by omega),
              dite_eq_right (show ¬(k.val - 1 < 43) by omega), htag]
            cases row[s.val] with
            | H q =>
              dsimp only
              by_cases h51 : k.val = 51
              · simp [opcode, h51, nativeGateFields, extraFields]
              · simp only [opcode, ite_true, h51, ite_false]
                have : k.val - 1 ≠ 50 := by omega
                split_ifs <;> simp [nativeGateFields, extraFields]
            | S _ | T _ | cnot _ _ | fanout _ _ =>
              simp [opcode, nativeGateFields, extraFields]
  · -- fields
    intro g f tq gq fq idx _ ht hg hf
    obtain ⟨hc, hk⟩ := hclk_eval tq idx ht
    by_cases h0 : k.val = 0 ∨ k.val = 62
    · have hout_eq : outRow[g.val] = ctrlCopyCode c.width := by
        have hlen1 : outRow.length = 1 := by rw [houtRow_copy h0]; rfl
        have hg0 : g.val = 0 := by omega
        simp [houtRow_copy h0, hg0]
      have hlen_f : (nativeGateFields outRow[g.val]).length = 3 + c.width := by
        rw [hout_eq, hcopyFields]; simp; omega
      have hf_lt : f.val < 3 + c.width := hlen_f ▸ f.isLt
      have hval : (nativeGateFields outRow[g.val])[f.val] =
          (nativeGateFields (ctrlCopyCode c.width))[f.val]'(by rw [hcopyFields]; simp; omega) := by
        simp only [hout_eq]
      rw [hval]
      dsimp only [ctrlGateField]
      simp only [qEq, qC, chooseEqQ_eval, addQ_eval, subQ_eval, smallQuery_eval, hk, hf, hW_eval]
      suffices hcopy_eq : (if f.val = 0 then 4 else if f.val = 1 then c.width else if f.val = 2 then c.width
          else c.width + 1 + (f.val - 3)) =
          (nativeGateFields (ctrlCopyCode c.width))[f.val]'(by rw [hcopyFields]; simp; omega) by
        rcases h0 with h0 | h62
        · rw [ite_eq_left h0]; exact hcopy_eq
        · rw [ite_eq_right (by omega), ite_eq_left h62]; exact hcopy_eq
      by_cases hf0 : f.val = 0
      · simp [hf0, hcopyFields]
      · by_cases hf1 : f.val = 1
        · simp [hf1, hcopyFields]
        · by_cases hf2 : f.val = 2
          · simp [hf2, hcopyFields]
          · simp only [hf0, hf1, hf2, ite_false]
            have hget : ∀ m (hm : m < 3 + c.width), m ≠ 0 → m ≠ 1 → m ≠ 2 →
                (nativeGateFields (ctrlCopyCode c.width))[m]'(by rw [hcopyFields]; simp; omega) =
                  c.width + 1 + (m - 3) := by
              intro m hm h0' h1' h2'
              rcases m with _ | _ | _ | m'
              · omega
              · omega
              · omega
              · simp [hcopyFields]
            exact (hget f.val hf_lt hf0 hf1 hf2).symm
    · push Not at h0
      have hlen_out : outRow.length = row.length := by
        rw [houtRow_int h0.1 h0.2, List.length_map]
      have hglt : g.val < row.length := hlen_out ▸ g.isLt
      let s : Fin row.length := ⟨g.val, hglt⟩
      have hout_eq : outRow[g.val] = ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] := by
        simp [houtRow_int h0.1 h0.2, s]
      have htag : (ctrlSrcTag m tq gq).eval t idx = opcode row[s.val] :=
        fieldValue_eval 0 m (qC 0) (ctrlSrcClk tq) gq (qC 0) t c idx 0 j s
          ⟨0, by simp [nativeGateFields]⟩ (smallQuery_eval ..) hc hg (smallQuery_eval ..) (by simp) src
      have hprim : (ctrlSrcPrim m tq gq).eval t idx = primary row[s.val] :=
        fieldValue_eval 0 m (qC 0) (ctrlSrcClk tq) gq (qC 1) t c idx 0 j s
          ⟨1, by simp [nativeGateFields]⟩ (smallQuery_eval ..) hc hg (smallQuery_eval ..) (by simp) src
      have hval : (nativeGateFields outRow[g.val])[f.val] =
          (nativeGateFields (ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val]))[f.val]'(by
            simpa [hout_eq] using f.isLt) := by
        simp only [hout_eq]
      rw [hval]
      dsimp only [ctrlGateField]
      have hqC (v : ℕ) : (qC v).eval t idx = v := smallQuery_eval v t idx
      rw [show (qEq (ctrlTick tq) (qC 0) _ _).eval t idx = _ from chooseEqQ_eval ..,
        hk, hqC, ite_eq_right h0.1,
        show (qEq (ctrlTick tq) (qC 62) _ _).eval t idx = _ from chooseEqQ_eval ..,
        hk, hqC, ite_eq_right h0.2]
      by_cases h1 : k.val < 22
      · rw [show (qLt (ctrlTick tq) (qC 22) _ _).eval t idx = _ from chooseLtQ_eval ..,
          hk, hqC, ite_eq_left h1]
        have hu : (subQ (ctrlTick tq) (qC 1)).eval t idx = k.val - 1 := by
          simp [subQ_eval, qC, smallQuery_eval, hk]
        have hb : (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq)).eval t idx =
            c.width + 1 + primary row[s.val] := by
          simp [addQ_eval, qC, smallQuery_eval, hW_eval, hprim]
        have haux : (addQ (addQ (mulQ (qC 2) (ctrlSrcWidth m)) (qC 1)) (ctrlSrcPrim m tq gq)).eval t idx =
            2 * c.width + 1 + primary row[s.val] := by
          simp [addQ_eval, mulQ_eval, qC, smallQuery_eval, hW_eval, hprim]
        have hsimp : ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] =
            (toffoliSerialCode (primary row[s.val]) (c.width + 1 + primary row[s.val])
              (2 * c.width + 1 + primary row[s.val]))[k.val - 1]'(by simp [toffoliSerialCode]; omega) := by
          dsimp only [ctrlInteriorGateCode]; rw [dite_eq_left (by omega)]
        have hlt_f : f.val < (nativeGateFields ((toffoliSerialCode (primary row[s.val])
            (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val]))[k.val - 1]'(by
              simp [toffoliSerialCode]; omega))).length := by
          simpa [hout_eq, hsimp] using f.isLt
        have htm := (toffoli_fields_match ⟨k.val - 1, by omega⟩ (primary row[s.val])
          (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val])
          (ctrlSrcPrim m tq gq) (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq))
          (addQ (addQ (mulQ (qC 2) (ctrlSrcWidth m)) (qC 1)) (ctrlSrcPrim m tq gq))
          (subQ (ctrlTick tq) (qC 1)) fq t idx hu hprim hb haux).2 ⟨f.val, hlt_f⟩ hf
        simpa only [hsimp] using htm
      · rw [show (qLt (ctrlTick tq) (qC 22) _ _).eval t idx = _ from chooseLtQ_eval ..,
          hk, hqC, ite_eq_right h1]
        by_cases h2 : k.val = 22
        · rw [show (qEq (ctrlTick tq) (qC 22) _ _).eval t idx = _ from chooseEqQ_eval ..,
            hk, hqC, ite_eq_left h2]
          have hsimp : ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] =
              ctrlActionCode c.width row[s.val] := by
            dsimp only [ctrlInteriorGateCode]
            rw [dite_eq_right (by omega), ite_eq_left (by omega)]
          have hlt_f : f.val < (nativeGateFields (ctrlActionCode c.width row[s.val])).length := by
            simpa [hout_eq, hsimp] using f.isLt
          have haux : (addQ (addQ (mulQ (smallQuery 2) (ctrlSrcWidth m)) (smallQuery 1)) (ctrlSrcPrim m tq gq)).eval t idx =
              2 * c.width + 1 + primary row[s.val] := by
            simp [addQ_eval, mulQ_eval, smallQuery_eval, hW_eval, hprim]
          simp only [hsimp, qEq, qC, chooseEqQ_eval, smallQuery_eval, htag, hf]
          by_cases hH : opcode row[s.val] = 0
          · obtain ⟨q, hr⟩ : ∃ q, row[s.val] = .H q := by
              cases h : row[s.val] <;> simp_all [opcode]
            have hqp : primary row[s.val] = q := by rw [hr]; rfl
            have hlt3 : f.val < 3 := by
              simpa [hr, ctrlActionCode, nativeGateFields, extraFields] using hlt_f
            have hcheck : ∀ m (hm : m < 3),
                (if m = 0 then 4 else if m = 1 then 2 * c.width + 1 + q else 0) =
                  (nativeGateFields (ctrlActionCode c.width (.H q)))[m]'(by
                    simp [ctrlActionCode, nativeGateFields, extraFields]; exact hm) := by
              intro m hm; interval_cases m <;> simp [ctrlActionCode, nativeGateFields, opcode, primary, extraFields]
            rw [ite_eq_left hH, haux, hqp]
            simpa only [hr] using hcheck f.val hlt3
          · rw [ite_eq_right hH]
            by_cases hf1 : f.val = 1
            · rw [ite_eq_left hf1, haux]
              have h1eq : ∀ (g : GateCode), opcode g ≠ 0 →
                  (nativeGateFields (ctrlActionCode c.width g))[1]'(by
                    cases g <;> simp [ctrlActionCode, nativeGateFields, extraFields]) =
                  2 * c.width + 1 + primary g := by
                intro g hg; cases g <;> simp_all [opcode, ctrlActionCode, nativeGateFields, primary]
              simpa only [hf1] using (h1eq row[s.val] hH).symm
            · rw [ite_eq_right hf1]
              have hlen_eq : (nativeGateFields (ctrlActionCode c.width row[s.val])).length =
                  (nativeGateFields row[s.val]).length := by
                cases h : row[s.val] <;> simp_all [opcode, ctrlActionCode, nativeGateFields, extraFields]
              have hf_old : f.val < (nativeGateFields row[s.val]).length := hlen_eq ▸ hlt_f
              have hsf := fieldValue_eval 0 m (qC 0) (ctrlSrcClk tq) gq fq t c idx 0 j s
                ⟨f.val, hf_old⟩ (smallQuery_eval ..) hc hg hf (by simp) src
              change (fieldValue 0 m (qC 0) (ctrlSrcClk tq) gq fq).eval t idx = _
              rw [hsf]
              have hsame : ∀ (g : GateCode), opcode g ≠ 0 →
                  ∀ m (hm1 : m < (nativeGateFields g).length)
                  (hm2 : m < (nativeGateFields (ctrlActionCode c.width g)).length),
                  m ≠ 1 → (nativeGateFields g)[m] =
                    (nativeGateFields (ctrlActionCode c.width g))[m] := by
                intro g hg m hm1 hm2 hmne
                rcases m with _ | _ | m'
                · cases g <;> simp_all [opcode, ctrlActionCode, nativeGateFields]
                · omega
                · cases g <;> simp_all [opcode, ctrlActionCode, nativeGateFields, extraFields]
              exact hsame row[s.val] hH f.val hf_old hlt_f hf1
        · rw [show (qEq (ctrlTick tq) (qC 22) _ _).eval t idx = _ from chooseEqQ_eval ..,
            hk, hqC, ite_eq_right h2]
          by_cases h3 : k.val < 44
          · rw [show (qLt (ctrlTick tq) (qC 44) _ _).eval t idx = _ from chooseLtQ_eval ..,
              hk, hqC, ite_eq_left h3]
            have hu : (subQ (ctrlTick tq) (qC 23)).eval t idx = k.val - 23 := by
              simp [subQ_eval, qC, smallQuery_eval, hk]
            have hb : (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq)).eval t idx =
                c.width + 1 + primary row[s.val] := by
              simp [addQ_eval, qC, smallQuery_eval, hW_eval, hprim]
            have haux : (addQ (addQ (mulQ (qC 2) (ctrlSrcWidth m)) (qC 1)) (ctrlSrcPrim m tq gq)).eval t idx =
                2 * c.width + 1 + primary row[s.val] := by
              simp [addQ_eval, mulQ_eval, qC, smallQuery_eval, hW_eval, hprim]
            have heq : k.val - 1 - 22 = k.val - 23 := by omega
            have hsimp : ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] =
                (toffoliSerialCode (primary row[s.val]) (c.width + 1 + primary row[s.val])
                  (2 * c.width + 1 + primary row[s.val]))[k.val - 23]'(by simp [toffoliSerialCode]; omega) := by
              dsimp only [ctrlInteriorGateCode]
              rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
              simp only [heq]
            have hlt_f : f.val < (nativeGateFields ((toffoliSerialCode (primary row[s.val])
                (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val]))[k.val - 23]'(by
                  simp [toffoliSerialCode]; omega))).length := by
              simpa [hout_eq, hsimp] using f.isLt
            have htm := (toffoli_fields_match ⟨k.val - 23, by omega⟩ (primary row[s.val])
              (c.width + 1 + primary row[s.val]) (2 * c.width + 1 + primary row[s.val])
              (ctrlSrcPrim m tq gq) (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq))
              (addQ (addQ (mulQ (qC 2) (ctrlSrcWidth m)) (qC 1)) (ctrlSrcPrim m tq gq))
              (subQ (ctrlTick tq) (qC 23)) fq t idx hu hprim hb haux).2 ⟨f.val, hlt_f⟩ hf
            simpa only [hsimp] using htm
          · rw [show (qLt (ctrlTick tq) (qC 44) _ _).eval t idx = _ from chooseLtQ_eval ..,
              hk, hqC, ite_eq_right h3]
            have hsimp : ctrlInteriorGateCode c.width ⟨k.val - 1, by omega⟩ row[s.val] =
                match row[s.val] with
                | .H q =>
                  if k.val - 1 < 50 then
                    let u := k.val - 1 - 43
                    if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
                  else if k.val - 1 = 50 then
                    .cnot (c.width + 1 + q) q
                  else
                    let u := k.val - 1 - 51
                    if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q
                | _ => .fanout (primary row[s.val]) [] := by
              dsimp only [ctrlInteriorGateCode]
              rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]
              rfl
            simp only [hsimp]
            have hb : (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq)).eval t idx =
                c.width + 1 + primary row[s.val] := by
              simp [addQ_eval, qC, smallQuery_eval, hW_eval, hprim]
            rw [show (qEq (ctrlSrcTag m tq gq) (qC 0) _ _).eval t idx = _ from chooseEqQ_eval ..,
              htag, hqC]
            by_cases hH : opcode row[s.val] = 0
            · obtain ⟨q, hr⟩ : ∃ q, row[s.val] = .H q := by
                cases h : row[s.val] <;> simp_all [opcode]
              have hqp : primary row[s.val] = q := by rw [hr]; rfl
              rw [ite_eq_left hH]
              have hlt_f : f.val < (nativeGateFields (if k.val - 1 < 50 then
                  let u := k.val - 1 - 43
                  if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
                else if k.val - 1 = 50 then .cnot (c.width + 1 + q) q
                else let u := k.val - 1 - 51
                  if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q)).length := by
                have hlen_eq : (nativeGateFields outRow[g.val]).length =
                    (nativeGateFields (if k.val - 1 < 50 then
                      let u := k.val - 1 - 43
                      if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
                    else if k.val - 1 = 50 then .cnot (c.width + 1 + q) q
                    else let u := k.val - 1 - 51
                      if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q)).length := by
                  rw [hout_eq, hsimp, hr]
                exact hlen_eq ▸ f.isLt
              simpa only [hr] using hBasis_fields_match k.val c.width q f.val (by omega) (by omega)
                (ctrlTick tq) fq (ctrlSrcPrim m tq gq)
                (addQ (addQ (ctrlSrcWidth m) (qC 1)) (ctrlSrcPrim m tq gq))
                t idx hk hf (hprim.trans hqp) (by rw [hb, hqp]) _ rfl hlt_f
            · rw [ite_eq_right hH]
              have hfan : (match row[s.val] with
                  | .H q =>
                    if k.val - 1 < 50 then
                      let u := k.val - 1 - 43
                      if u = 3 ∨ u = 5 then .H q else if u = 4 then .T q else .S q
                    else if k.val - 1 = 50 then .cnot (c.width + 1 + q) q
                    else let u := k.val - 1 - 51
                      if u = 3 ∨ u = 8 then .H q else if u = 7 then .T q else .S q
                  | _ => .fanout (primary row[s.val]) [] : GateCode) = .fanout (primary row[s.val]) [] := by
                cases h : row[s.val] <;> simp_all [opcode]
              have hlt3 : f.val < 3 := by
                have hlen_eq : (nativeGateFields outRow[g.val]).length = 3 := by
                  rw [hout_eq, hsimp, hfan]; simp [nativeGateFields, extraFields]
                exact hlen_eq ▸ f.isLt
              have hcheck : ∀ m (hm : m < 3),
                  (if m = 0 then 4 else if m = 1 then primary row[s.val] else 0) =
                    (nativeGateFields (.fanout (primary row[s.val]) []))[m]'(by
                      simp [nativeGateFields, extraFields]; exact hm) := by
                intro m hm; interval_cases m <;> simp [nativeGateFields, opcode, primary, extraFields]
              simpa only [hfan, qEq, qC, chooseEqQ_eval, smallQuery_eval, hf, hprim] using hcheck f.val hlt3

theorem emitControlledProgram_output (m : Transducer) (t : Input) (c : CircuitCode)
    (out : m.output t = Input.ofList c.bits) :
    (emitControlledProgram m).output t = Input.ofList (ctrlCode c).bits := by
  have hclk_cnt : (ctrlSrcClocks m).eval t 0 = c.clocks.length := by
    change clockCountQuery.eval (m.output t) 0 = _
    rw [out, clockCountQuery_eval]
  have hout_cnt : (ctrlOutClocks m).eval t 0 = c.clocks.length * 63 := by
    simp [ctrlOutClocks, mulQ_eval, qC, smallQuery_eval, hclk_cnt]
  have hout_w : (ctrlOutWidth m).eval t 0 = ctrlWidth c.width := by
    simp [ctrlOutWidth, ctrlWidth, addQ_eval, mulQ_eval, qC, smallQuery_eval, ctrlSrcWidth,
      constQ_eval, TerminalMergeReceiver.declaredCircuitWidth_coded m t c out 0]
  have hlen : (ctrlCode c).clocks.length = c.clocks.length * 63 := by
    simp [ctrlCode, ctrlClockCode, List.length_flatMap, Nat.mul_comm]
  have hpayload :
      (List.range (c.clocks.length * 63)).flatMap
        (fun i => (indexedOutput (ctrlOutClocks m).outputDegree (ctrlEmitClock m) t i).toList) =
      (ctrlCode c).clocks.flatMap (putList putGate) := by
    let F (i : Fin (c.clocks.length * 63)) :=
      (indexedOutput (ctrlOutClocks m).outputDegree (ctrlEmitClock m) t i.val).toList
    have every (j : Fin c.clocks.length) (k : Fin 63) :
        (indexedOutput (ctrlOutClocks m).outputDegree (ctrlEmitClock m) t (j.val * 63 + k.val)).toList =
          putList putGate ((ctrlClockCode c.width c.clocks[j.val])[k.val]'(by
            simp [ctrlClockCode])) := by
      have inside : j.val * 63 + k.val < c.clocks.length * 63 := by omega
      have cap : j.val * 63 + k.val < (t.length + 2) ^ (ctrlOutClocks m).outputDegree :=
        inside.trans (hout_cnt ▸ (ctrlOutClocks m).eval_lt t 0)
      rw [ctrl_emit_clock_output m t c out j k cap, Input.toList_ofList]
    have block (j : Fin c.clocks.length) :
        (List.ofFn fun k : Fin 63 => F ⟨j.val * 63 + k.val, by omega⟩).flatten =
          (ctrlClockCode c.width c.clocks[j.val]).flatMap (putList putGate) := by
      rw [List.flatMap_def]
      apply congrArg List.flatten
      apply List.ext_getElem (by simp [ctrlClockCode])
      intro k h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      exact every j ⟨k, by simpa using h1⟩
    calc
      _ = (List.ofFn F).flatten := by
        rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.ofFn_eq_map, List.flatMap_def]
      _ = (List.finRange c.clocks.length).flatMap (fun j =>
            (ctrlClockCode c.width c.clocks[j.val]).flatMap (putList putGate)) := by
        rw [List.ofFn_mul, List.flatten_flatten, List.ofFn_eq_map, List.map_map, ← List.flatMap_def]
        exact List.flatMap_congr fun j _ => block j
      _ = _ := by
        rw [ctrlCode, List.flatMap_assoc]
        have en : List.ofFn (fun j : Fin c.clocks.length => c.clocks[j.val]) = c.clocks := by
          apply List.ext_getElem (by simp); intro i _ _; simp
        conv_rhs => rw [← en, List.ofFn_eq_map, List.flatMap_map]
  rw [emitControlledProgram, Transducer.append_output, emitUnary_output, hout_w,
    indexedRecordList_output, hout_cnt, Input.append_ofList]
  unfold CircuitCode.bits
  rw [putList, hlen]
  change Input.ofList (putNat (ctrlWidth c.width) ++ (putNat (c.clocks.length * 63) ++ _)) = _
  rw [hpayload]; rfl

theorem emitControlledProgram_read (m : Transducer) (t : Input) {W : ℕ} (p : Program (Fin W))
    (hread : read (m.output t).toList = some ⟨W, p⟩) :
    read ((emitControlledProgram m).output t).toList = some ⟨ctrlWidth W, ctrlProgram p⟩ := by
  obtain ⟨clocks, hout, hdec⟩ := TerminalMergeReceiver.decodedWidthSource m t p hread
  rw [emitControlledProgram_output m t ⟨W, clocks⟩ hout, Input.toList_ofList, read_bits,
    ctrlCode_decode ⟨W, clocks⟩ p hdec]
  rfl

/-- Compiled constant-depth (`≤ H₀`) controlled program on `Fin V` (`W + 1 ≤ V`). -/
noncomputable def emitCompiledControlled (m : Transducer) : Transducer :=
  MainUniform.compileStep.comp (emitControlledProgram m)

theorem emitCompiledControlled_workspace (m : Transducer) :
    ∃ C, ∀ N, (emitCompiledControlled m).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitCompiledControlled m).workspaceBits_le⟩

theorem emitCompiledControlled_exact (m : Transducer) (t : Input) {W : ℕ} (p : Program (Fin W))
    (hread : read (m.output t).toList = some ⟨W, p⟩)
    (hdep : depth p ≤ H₀) :
    ∃ (V : ℕ) (fits : W + 1 ≤ V) (q : Program (Fin V)),
      read ((emitCompiledControlled m).output t).toList = some ⟨V, q⟩ ∧
      depth q ≤ H₀ ∧
      (∀ φ : Ket (Fin (W + 1)), run q (cleanPrefix fits φ) = cleanPrefix fits (ctrlAction p φ)) ∧
      (∀ φ : Ket (Fin (W + 1)),
        run (Inverse.compact q) (cleanPrefix fits φ) =
          cleanPrefix fits (ctrlAction (Inverse.compact p) φ)) := by
  have hctrl_read := emitControlledProgram_read m t p hread
  have hctrl_dep : depth (ctrlProgram p) ≤ MainUniform.stepDepthCap := by
    rw [ctrlProgram_depth]
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨V, fitsV, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted (ctrlProgram p) hctrl_read hctrl_dep
  have fits : W + 1 ≤ V := (ctrlFits W).trans fitsV
  have hread_comp : read ((emitCompiledControlled m).output t).toList = some ⟨V, q⟩ := by
    simpa [emitCompiledControlled, Transducer.comp_output, Transducer.compute] using hq_read
  have hfwd : ∀ φ : Ket (Fin (W + 1)),
      run q (cleanPrefix fits φ) = cleanPrefix fits (ctrlAction p φ) := by
    intro φ
    rw [← cleanPrefix_trans (ctrlFits W) fitsV, hq_act, ctrlProgram_cleanPrefix,
      cleanPrefix_trans (ctrlFits W) fitsV]
  have hinv : ∀ φ : Ket (Fin (W + 1)),
      run (Inverse.compact q) (cleanPrefix fits φ) =
        cleanPrefix fits (ctrlAction (Inverse.compact p) φ) := by
    intro φ
    have h1 := hfwd (ctrlAction (Inverse.compact p) φ)
    rw [ctrlAction_cancel_right] at h1
    rw [← h1, Inverse.compact_cancel]
  exact ⟨V, fits, q, hread_comp, hq_dep, hfwd, hinv⟩

/-! ## Section 3: Strict-Logspace Binary Averaging (`emitBinaryAverage`) -/

/-- Single `H` gate on wire `posQ` of a width-`W_Q` circuit. -/
@[no_expose] def emitSingleH (W_Q posQ : Query) : Transducer :=
  emitSingleGateClock W_Q (qC 1) (fun _ => qC 0) (fun _ => constQ posQ)

/-- Single `X = H S S H` gate on wire `posQ` of a width-`W_Q` circuit (4 clocks). -/
@[no_expose] def emitSingleX (W_Q posQ : Query) : Transducer :=
  emitMaskX W_Q (fun g => chooseEqQ g (constQ posQ) (qC 1) (qC 0))

private theorem emitSingleH_read (W_Q posQ : Query) (t : Input) {W pos : ℕ}
    (hW : W_Q.eval t 0 = W) (hpos : posQ.eval t 0 = pos) (hlt : pos < W) :
    ∃ p : Program (Fin W),
      read ((emitSingleH W_Q posQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 1 ∧
      ∀ ψ : Ket (Fin W), run p ψ = (Gate.H ⟨pos, hlt⟩).act ψ := by
  have h := emitSingleGateClock_read W_Q (qC 1) (fun _ => qC 0) (fun _ => constQ posQ) t
    (fun _ => 0) (fun _ => pos) hW (smallQuery_eval ..)
    (fun _ _ _ => smallQuery_eval ..)
    (fun _ _ _ => by rw [constQ_eval, hpos])
    (fun _ _ => hlt)
    (fun j1 j2 h1 h2 _ => by omega)
  refine ⟨_, h.1, rfl, fun ψ => ?_⟩
  simp [run_singleton, singleGate, sweep_cons, sweep_nil]

private theorem emitSingleX_read (W_Q posQ : Query) (t : Input) {W pos : ℕ}
    (hW : W_Q.eval t 0 = W) (hpos : posQ.eval t 0 = pos) (hlt : pos < W) :
    ∃ p : Program (Fin W),
      read ((emitSingleX W_Q posQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 4 ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x => ψ (Function.update x ⟨pos, hlt⟩ !(x ⟨pos, hlt⟩)) := by
  let mask : Fin W → Bool := fun j => decide (j.val = pos)
  obtain ⟨p, hread, hdep, _, hact⟩ := emitMaskX_read W_Q
    (fun g => chooseEqQ g (constQ posQ) (qC 1) (qC 0)) t mask hW
    (fun gQ i hlt' => by
      simp only [chooseEqQ_eval, constQ_eval, hpos, qC, smallQuery_eval, mask]
      by_cases he : gQ.eval t i = pos <;> simp [he])
  refine ⟨p, hread, hdep, fun ψ => ?_⟩
  funext x
  simp only [hact, Function.comp_apply]
  congr 1; funext j
  by_cases hj : j = ⟨pos, hlt⟩
  · subst hj; simp [maskFlipWord, mask]
  · have hne : j.val ≠ pos := fun h => hj (Fin.ext h)
    simp [maskFlipWord, mask, hne, Function.update_of_ne hj]

/-- Combine two constant-depth (`≤ H₀`) circuits `m0` and `m1` sharing data wires
`[0, dataW)` into a compiled (`depth ≤ H₀`) binary average `H c ++ ctrl(m0) ++ X c ++ ctrl(m1) ++ H c`.
On zero work and `c = 0`, its forward block is `(2⁻¹ : ℂ) • (B₀ + B₁)` and its
`Inverse.compact` block is `(2⁻¹ : ℂ) • (B₀† + B₁†)`. -/
noncomputable def emitBinaryAverage (dataWQ : Query) (m0 m1 : Transducer) : Transducer :=
  let c0 := emitCompiledControlled m0
  let c1 := emitCompiledControlled m1
  let W0 := constQ (TerminalMergeReceiver.declaredCircuitWidth m0)
  let W1 := constQ (TerminalMergeReceiver.declaredCircuitWidth m1)
  let V0 := constQ (TerminalMergeReceiver.declaredCircuitWidth c0)
  let V1 := constQ (TerminalMergeReceiver.declaredCircuitWidth c1)
  let dW := constQ dataWQ
  let d0 := subQ (subQ V0 dW) (smallQuery 1)
  let d1 := subQ (subQ V1 dW) (smallQuery 1)
  let Wraw := addQ (addQ (addQ dW (smallQuery 1)) d0) d1
  let port0 (q : Query) : Query :=
    chooseLtQ q dW q (chooseLtQ q W0 (addQ q (smallQuery 1)) (chooseEqQ q W0 dW q))
  let port1 (q : Query) : Query :=
    chooseLtQ q dW q (chooseLtQ q W1 (addQ (addQ q (smallQuery 1)) d0) (chooseEqQ q W1 dW (addQ q d0)))
  let r0 := routeCircuit c0 Wraw (clampWireQ Wraw port0)
  let r1 := routeCircuit c1 Wraw (clampWireQ Wraw port1)
  let hClk := emitSingleH Wraw dW
  let xClk := emitSingleX Wraw dW
  MainUniform.compileStep.comp (serialGen hClk (serialGen r0 (serialGen xClk (serialGen r1 hClk))))

theorem emitBinaryAverage_workspace (dataWQ : Query) (m0 m1 : Transducer) :
    ∃ C, ∀ N, (emitBinaryAverage dataWQ m0 m1).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitBinaryAverage dataWQ m0 m1).workspaceBits_le⟩

/-- Zero-work projection on `Fin W` keeping prefix `[0, d)` free and forcing `[d, W)` to `false`. -/
noncomputable def flatBlock {d W : ℕ} (fits : d ≤ W) (p : Program (Fin W)) (ψ : Ket (Fin d)) : Ket (Fin d) :=
  fun y => run p (cleanPrefix fits ψ) (fun i => if h : i.val < d then y ⟨i.val, h⟩ else false)

private theorem flatBlock_cleanPrefix {d W0 W1 : ℕ} (fits0 : d ≤ W0) (fits : W0 ≤ W1)
    (p0 : Program (Fin W0)) (p1 : Program (Fin W1))
    (hact : ∀ φ : Ket (Fin W0), run p1 (cleanPrefix fits φ) = cleanPrefix fits (run p0 φ))
    (ψ : Ket (Fin d)) :
    flatBlock (fits0.trans fits) p1 ψ = flatBlock fits0 p0 ψ := by
  funext y
  unfold flatBlock
  rw [← cleanPrefix_trans fits0 fits, hact, cleanPrefix_apply_iff]
  have hzero : ∀ i : Fin W1, W0 ≤ i.val →
      (if h : i.val < d then y ⟨i.val, h⟩ else false) = false := by
    intro i hi; rw [dite_eq_right (by omega)]
  rw [ite_eq_left hzero]

/-- Helper: action of a routed controlled circuit whose data is `[0, d)`, selector is `d`,
and private work+scratch occupies a disjoint band `[off, off + (V - d - 1))`. -/
private theorem routed_ctrl_action {d W V Wraw : ℕ}
    (hdW : d ≤ W) (hWV : W + 1 ≤ V) (e : Fin V ↪ Fin Wraw)
    (he_data_val : ∀ i : Fin d, (e ⟨i.val, by omega⟩).val = i.val)
    (he_sel_val : (e ⟨W, by omega⟩).val = d)
    (he_rest_gt : ∀ i : Fin V, d ≤ i.val → i.val ≠ W → d < (e i).val)
    (p : Program (Fin W)) (q : Program (Fin V))
    (hq : ∀ φ : Ket (Fin (W + 1)), run q (cleanPrefix hWV φ) = cleanPrefix hWV (ctrlAction p φ))
    (ψ : Ket (Fin Wraw))
    (hclean : ∀ x : Fin Wraw → Bool,
      (∃ i : Fin V, W + 1 ≤ i.val ∧ x (e i) = true) → ψ x = 0) :
    ∀ x : Fin Wraw → Bool,
      run (q.map (Layer.rename e)) ψ x =
        if x ⟨d, by rw [← he_sel_val]; exact (e ⟨W, by omega⟩).isLt⟩ then
          if (∀ i : Fin V, W + 1 ≤ i.val → x (e i) = false) then
            run p (fun y : Fin W → Bool =>
              ψ (fun j =>
                if h : ∃ i : Fin V, e i = j then
                  let i := Classical.choose h
                  if hi : i.val < W then y ⟨i.val, hi⟩
                  else if i.val = W then true
                  else false
                else x j))
              (fun k : Fin W => x (e ⟨k.val, by omega⟩))
          else 0
        else ψ x := by
  classical
  -- Extend `e` to an equivalence `Fin V ⊕ PlaceOut e ≃ Fin Wraw`
  let eqv := Manuscript.Pair.placeEquiv e
  have hprog : q.map (Layer.rename e) = Manuscript.Pair.placeProg e q := by
    unfold Manuscript.Pair.placeProg
    rw [Manuscript.Pair.parallel_nil_eq, List.map_map]
    apply List.map_congr_left
    intro l _
    cases l with
    | mk gs dis =>
      simp only [Function.comp_apply, Layer.rename, List.map_map]
      congr 1; apply List.map_congr_left; intro g _
      cases g with
      | H _ | S _ | T _ | cnot _ _ _ => simp [Gate.rename, eqv]
      | fanout c ts h =>
        simp only [Gate.rename]
        congr 1; ext z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Function.Embedding.inl_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨.inl a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [hprog]
  intro x
  -- Slice along complement `PlaceOut e`
  let spec : Manuscript.Pair.PlaceOut e → Bool := fun j => x j.1
  let χ : Ket (Fin V ⊕ Manuscript.Pair.PlaceOut e) := relabel eqv.symm ψ
  have hre : relabel eqv χ = ψ := by funext w; simp [χ, relabel, Function.comp_def]
  have hslice_eq : Spectator.slice χ spec =
      cleanPrefix hWV (fun u : Fin (W + 1) → Bool =>
        ψ (fun j =>
          if h : ∃ i : Fin V, e i = j then
            let i := Classical.choose h
            if hi : i.val < W + 1 then u ⟨i.val, hi⟩ else false
          else x j)) := by
    funext v
    by_cases hv : ∀ i : Fin V, W + 1 ≤ i.val → v i = false
    · simp only [cleanPrefix_apply_iff, ite_eq_left hv, Spectator.slice, χ, relabel, Function.comp_def]
      congr 1; funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        have hex : ∃ i' : Fin V, e i' = e i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := e.injective (Classical.choose_spec hex)
        have heqv : eqv.symm (e i) = Sum.inl i := eqv.symm_apply_eq.mpr rfl
        rw [heqv, Sum.elim_inl, dite_eq_left hex, hch]
        by_cases hi : i.val < W + 1
        · rw [dite_eq_left hi]
        · rw [dite_eq_right hi, hv i (by omega)]
      · have hnex : ¬ ∃ i' : Fin V, e i' = j := hj
        have heqv : eqv.symm j = Sum.inr ⟨j, hj⟩ := eqv.symm_apply_eq.mpr rfl
        rw [heqv, Sum.elim_inr, dite_eq_right hnex]
    · simp only [cleanPrefix_apply_iff, ite_eq_right hv, Spectator.slice, χ, relabel, Function.comp_def]
      push_neg at hv
      obtain ⟨i, hi, hvi⟩ := hv
      have hviT : v i = true := by cases h : v i <;> simp_all
      apply hclean
      refine ⟨i, hi, ?_⟩
      have heqv : eqv.symm (e i) = Sum.inl i := eqv.symm_apply_eq.mpr rfl
      rw [heqv, Sum.elim_inl]; exact hviT
  have hrun_slice := congrFun (Spectator.parallel_slice q χ spec) (x ∘ e)
  have hword : Sum.elim (x ∘ e) spec ∘ eqv.symm = x := by
    funext j
    obtain ⟨a, rfl⟩ := eqv.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases a with i | i <;> rfl
  have hstep : run (Manuscript.Pair.placeProg e q) ψ x =
      run q (Spectator.slice χ spec) (x ∘ e) := by
    rw [← hre, Manuscript.Pair.placeProg, rename_run, ← hword]
    simp only [relabel, Function.comp_apply]
    have hcomp : (Sum.elim (x ∘ e) spec ∘ eqv.symm) ∘ eqv = Sum.elim (x ∘ e) spec := by
      funext a; simp [Function.comp_def]
    have hcomp2 : (Sum.elim (x ∘ e) spec ∘ eqv.symm) ∘ e = x ∘ e := by
      funext i
      have heqv : eqv.symm (e i) = Sum.inl i := eqv.symm_apply_eq.mpr rfl
      simp [Function.comp_def, heqv]
    rw [hcomp, hcomp2]
    exact hrun_slice
  rw [hstep, hslice_eq, hq]
  have hsel_eq : (x ∘ e) ⟨W, by omega⟩ =
      x ⟨d, by rw [← he_sel_val]; exact (e ⟨W, by omega⟩).isLt⟩ := by
    change x (e ⟨W, by omega⟩) = _
    congr 1; exact Fin.ext he_sel_val
  by_cases hclean_x : ∀ i : Fin V, W + 1 ≤ i.val → x (e i) = false
  · simp only [cleanPrefix_apply_iff, Function.comp_apply, ctrlAction]
    rw [ite_eq_left hclean_x]
    change (if x (e ⟨W, by omega⟩) = true then _ else _) = _
    rw [show x (e ⟨W, by omega⟩) = x ⟨d, by rw [← he_sel_val]; exact (e ⟨W, by omega⟩).isLt⟩ from hsel_eq]
    by_cases hsel : x ⟨d, by rw [← he_sel_val]; exact (e ⟨W, by omega⟩).isLt⟩ = true
    · rw [ite_eq_left hsel, ite_eq_left hsel, ite_eq_left hclean_x]
      congr 1; funext y; congr 1; funext j
      by_cases hex : ∃ i : Fin V, e i = j
      · rw [dite_eq_left hex, dite_eq_left hex]
        set i := Classical.choose hex
        by_cases hiW : i.val < W
        · simp [snocBool, hiW, show i.val < W + 1 by omega]
        · by_cases hiEq : i.val = W
          · simp [snocBool, hiW, hiEq, show i.val < W + 1 by omega]
          · simp [show ¬(i.val < W + 1) by omega, hiW, hiEq]
      · rw [dite_eq_right hex, dite_eq_right hex]
    · rw [ite_eq_right hsel, ite_eq_right hsel]
      congr 1; funext j
      by_cases hex : ∃ i : Fin V, e i = j
      · rw [dite_eq_left hex]
        set i := Classical.choose hex
        have hei : e i = j := Classical.choose_spec hex
        by_cases hi : i.val < W + 1
        · rw [dite_eq_left hi, ← hei]
        · rw [dite_eq_right hi, ← hei, hclean_x i (by omega)]
      · rw [dite_eq_right hex]
  · simp only [cleanPrefix_apply_iff, Function.comp_apply, hclean_x, ite_false]
    by_cases hsel : x ⟨d, by rw [← he_sel_val]; exact (e ⟨W, by omega⟩).isLt⟩ = true
    · simp [hsel, hclean_x]
    · rw [ite_eq_right hsel]
      push_neg at hclean_x
      obtain ⟨i, hi, hne⟩ := hclean_x
      have ht : x (e i) = true := by cases h : x (e i) <;> simp_all
      exact (hclean x ⟨i, hi, ht⟩).symm

private theorem binaryAverage_core {d W0 W1 V0 V1 Wraw : ℕ}
    (hd0 : d ≤ W0) (hd1 : d ≤ W1)
    (hWV0 : W0 + 1 ≤ V0) (hWV1 : W1 + 1 ≤ V1)
    (hd_lt : d < Wraw)
    (e0 : Fin V0 ↪ Fin Wraw) (e1 : Fin V1 ↪ Fin Wraw)
    (he0_data : ∀ i : Fin d, (e0 ⟨i.val, by omega⟩).val = i.val)
    (he0_sel : (e0 ⟨W0, by omega⟩).val = d)
    (he0_rest : ∀ i : Fin V0, d ≤ i.val → i.val ≠ W0 → d < (e0 i).val)
    (he1_data : ∀ i : Fin d, (e1 ⟨i.val, by omega⟩).val = i.val)
    (he1_sel : (e1 ⟨W1, by omega⟩).val = d)
    (he1_rest : ∀ i : Fin V1, d ≤ i.val → i.val ≠ W1 → d < (e1 i).val)
    (hdisj : ∀ (i0 : Fin V0) (i1 : Fin V1),
      d ≤ i0.val → i0.val ≠ W0 → d ≤ i1.val → i1.val ≠ W1 → e0 i0 ≠ e1 i1)
    (pH pX : Program (Fin Wraw))
    (hpH_act : ∀ ψ : Ket (Fin Wraw), run pH ψ = (Gate.H ⟨d, hd_lt⟩).act ψ)
    (hpX_act : ∀ ψ : Ket (Fin Wraw), run pX ψ = fun x => ψ (Function.update x ⟨d, hd_lt⟩ !(x ⟨d, hd_lt⟩)))
    (a0 : Program (Fin W0)) (a1 : Program (Fin W1))
    (b0 : Program (Fin V0)) (b1 : Program (Fin V1))
    (hb0 : ∀ φ : Ket (Fin (W0 + 1)), run b0 (cleanPrefix hWV0 φ) = cleanPrefix hWV0 (ctrlAction a0 φ))
    (hb1 : ∀ φ : Ket (Fin (W1 + 1)), run b1 (cleanPrefix hWV1 φ) = cleanPrefix hWV1 (ctrlAction a1 φ))
    (ψ : Ket (Fin d)) :
    flatBlock (show d ≤ Wraw by omega)
      (pH ++ b0.map (Layer.rename e0) ++ pX ++ b1.map (Layer.rename e1) ++ pH) ψ =
    (2⁻¹ : ℂ) • (flatBlock hd0 a0 ψ + flatBlock hd1 a1 ψ) := by
  let cWire : Fin Wraw := ⟨d, hd_lt⟩
  let fitsRaw : d ≤ Wraw := by omega
  -- Step 1: after first `pH`
  let s1 : Ket (Fin Wraw) := run pH (cleanPrefix fitsRaw ψ)
  have hs1 (x : Fin Wraw → Bool) :
      s1 x = if ∀ j : Fin Wraw, d < j.val → x j = false then
        Slots.scale * ψ (fun i : Fin d => x ⟨i.val, by omega⟩) else 0 := by
    dsimp only [s1]; rw [hpH_act]; simp only [Gate.act, Slots.H, cleanPrefix_apply_iff]
    have hcond (v : Bool) : (∀ i : Fin Wraw, d ≤ i.val → Function.update x cWire v i = false) ↔
        (v = false ∧ ∀ j : Fin Wraw, d < j.val → x j = false) := by
      constructor
      · intro h
        refine ⟨by simpa [cWire] using h cWire le_rfl, fun j hj => ?_⟩
        have hne : j ≠ cWire := fun heq => by have := congrArg Fin.val heq; dsimp [cWire] at this; omega
        simpa [Function.update_of_ne hne] using h j (by omega)
      · rintro ⟨rfl, h⟩ i hi
        by_cases hic : i = cWire
        · subst hic; simp
        · have hgt : d < i.val := by have : i.val ≠ d := fun h' => hic (Fin.ext h'); omega
          simpa [Function.update_of_ne hic] using h i hgt
    have hnt : ¬ (∀ i : Fin Wraw, d ≤ i.val → Function.update x cWire true i = false) :=
      fun h => by have := ((hcond true).mp h).1; cases this
    by_cases hgt : ∀ j : Fin Wraw, d < j.val → x j = false
    · rw [ite_eq_left hgt, ite_eq_left ((hcond false).mpr ⟨rfl, hgt⟩), ite_eq_right hnt]
      have hproj : (fun i : Fin d => Function.update x cWire false ⟨i.val, by omega⟩) =
          (fun i : Fin d => x ⟨i.val, by omega⟩) := by
        funext i; apply Function.update_of_ne; intro h; have := congrArg Fin.val h; dsimp [cWire] at this; omega
      rw [hproj]; cases x cWire <;> simp
    · rw [ite_eq_right hgt, ite_eq_right (fun h => hgt ((hcond false).mp h).2), ite_eq_right hnt]
      cases x cWire <;> simp
  -- Step 2: after `b0.map (Layer.rename e0)`
  let s2 : Ket (Fin Wraw) := run (b0.map (Layer.rename e0)) s1
  have hs1_clean0 : ∀ x : Fin Wraw → Bool, (∃ i : Fin V0, W0 + 1 ≤ i.val ∧ x (e0 i) = true) → s1 x = 0 := by
    intro x ⟨i, hi, hxi⟩
    rw [hs1, ite_eq_right]
    intro hall
    have hgt : d < (e0 i).val := he0_rest i (by omega) (by omega)
    have := hall (e0 i) hgt; simp_all
  have hs2 (x : Fin Wraw → Bool) :
      s2 x =
      if x cWire then
        if (∀ j : Fin Wraw, d < j.val → (∀ i : Fin V0, e0 i ≠ j) → x j = false) ∧
           (∀ i : Fin V0, W0 + 1 ≤ i.val → x (e0 i) = false) then
          Slots.scale * run a0 (cleanPrefix hd0 ψ) (fun k : Fin W0 => x (e0 ⟨k.val, by omega⟩))
        else 0
      else s1 x := by
    dsimp only [s2]
    rw [routed_ctrl_action hd0 hWV0 e0 he0_data he0_sel he0_rest
      a0 b0 hb0 s1 hs1_clean0 x]
    by_cases hsel : x cWire = true
    · rw [ite_eq_left hsel, ite_eq_left hsel]
      by_cases hsc : ∀ i : Fin V0, W0 + 1 ≤ i.val → x (e0 i) = false
      · rw [ite_eq_left hsc]
        by_cases hout : ∀ j : Fin Wraw, d < j.val → (∀ i : Fin V0, e0 i ≠ j) → x j = false
        · rw [ite_eq_left ⟨hout, hsc⟩]
          have hfn : (fun y : Fin W0 → Bool =>
              s1 (fun j =>
                if h : ∃ i : Fin V0, e0 i = j then
                  let i := Classical.choose h
                  if hi : i.val < W0 then y ⟨i.val, hi⟩
                  else if i.val = W0 then true
                  else false
                else x j)) = Slots.scale • cleanPrefix hd0 ψ := by
            funext y
            rw [hs1, Pi.smul_apply, smul_eq_mul, cleanPrefix_apply_iff]
            have hcond : (∀ j : Fin Wraw, d < j.val →
                (if h : ∃ i : Fin V0, e0 i = j then
                  let i := Classical.choose h
                  if hi : i.val < W0 then y ⟨i.val, hi⟩
                  else if i.val = W0 then true
                  else false
                else x j) = false) ↔ (∀ k : Fin W0, d ≤ k.val → y k = false) := by
              constructor
              · intro hall k hk
                let ik : Fin V0 := ⟨k.val, by omega⟩
                have hgt : d < (e0 ik).val := he0_rest ik hk (by dsimp [ik]; omega)
                have hstep := hall (e0 ik) hgt
                have hex : ∃ i : Fin V0, e0 i = e0 ik := ⟨ik, rfl⟩
                have hch : Classical.choose hex = ik := e0.injective (Classical.choose_spec hex)
                rw [dite_eq_left hex, hch, dite_eq_left k.isLt] at hstep
                exact hstep
              · intro hy j hj
                by_cases hex : ∃ i : Fin V0, e0 i = j
                · rw [dite_eq_left hex]
                  set i := Classical.choose hex
                  have hei : e0 i = j := Classical.choose_spec hex
                  by_cases hiW : i.val < W0
                  · rw [dite_eq_left hiW]
                    have hge : d ≤ i.val := by
                      by_contra hlt; push Not at hlt
                      have := he0_data ⟨i.val, hlt⟩
                      rw [hei] at this; omega
                    exact hy ⟨i.val, hiW⟩ hge
                  · have hneW : i.val ≠ W0 := by
                      intro heq; have : i = ⟨W0, by omega⟩ := Fin.ext heq
                      rw [this] at hei; have := he0_sel; rw [hei] at this; omega
                    rw [dite_eq_right hiW, ite_eq_right hneW]
                · rw [dite_eq_right hex]
                  exact hout j hj (fun i hi => hex ⟨i, hi⟩)
            by_cases hy : ∀ k : Fin W0, d ≤ k.val → y k = false
            · rw [ite_eq_left (hcond.mpr hy), ite_eq_left hy]
              apply congrArg (Slots.scale * ·)
              apply congrArg ψ
              funext i
              have hex : ∃ idx : Fin V0, e0 idx = ⟨i.val, by omega⟩ :=
                ⟨⟨i.val, by omega⟩, Fin.ext (he0_data i)⟩
              have hch : Classical.choose hex = ⟨i.val, by omega⟩ :=
                e0.injective ((Classical.choose_spec hex).trans (Fin.ext (he0_data i)).symm)
              rw [dite_eq_left hex, hch]; dsimp only; rw [dite_eq_left (by omega)]
            · rw [ite_eq_right (mt hcond.mp hy), ite_eq_right hy, mul_zero]
          rw [hfn, ← linearRun_apply, map_smul, Pi.smul_apply, smul_eq_mul, linearRun_apply]
        · rw [ite_eq_right (fun h => hout h.1)]
          have hzero_in : (fun y : Fin W0 → Bool =>
              s1 (fun j =>
                if h : ∃ i : Fin V0, e0 i = j then
                  let i := Classical.choose h
                  if hi : i.val < W0 then y ⟨i.val, hi⟩
                  else if i.val = W0 then true
                  else false
                else x j)) = 0 := by
            funext y; change s1 _ = 0; rw [hs1, ite_eq_right]
            intro hall; apply hout; intro j hj hno
            have hnex : ¬ ∃ i : Fin V0, e0 i = j := fun ⟨i, hi⟩ => hno i hi
            have hstep := hall j hj
            rwa [dite_eq_right hnex] at hstep
          rw [hzero_in, ← linearRun_apply, map_zero]; rfl
      · rw [ite_eq_right hsc, ite_eq_right (fun h => hsc h.2)]
    · rw [ite_eq_right hsel, ite_eq_right hsel]
  -- Step 3: after `pX` (flips `cWire`)
  let s3 : Ket (Fin Wraw) := run pX s2
  have hs3 (x : Fin Wraw → Bool) : s3 x = s2 (Function.update x cWire !(x cWire)) := by
    dsimp only [s3]; rw [hpX_act]
  -- Step 4: after `b1.map (Layer.rename e1)`
  let s4 : Ket (Fin Wraw) := run (b1.map (Layer.rename e1)) s3
  have hs3_clean1 : ∀ x : Fin Wraw → Bool, (∃ i : Fin V1, W1 + 1 ≤ i.val ∧ x (e1 i) = true) → s3 x = 0 := by
    intro x ⟨i, hi, hxi⟩
    have hgt1 : d < (e1 i).val := he1_rest i (by omega) (by omega)
    have hne_c : e1 i ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
    have hno0 : ∀ i0 : Fin V0, e0 i0 ≠ e1 i := by
      intro i0 heq
      by_cases hid : i0.val < d
      · have := he0_data ⟨i0.val, hid⟩; rw [heq] at this; omega
      · by_cases hiw : i0.val = W0
        · have : i0 = ⟨W0, by omega⟩ := Fin.ext hiw
          rw [this] at heq; have := he0_sel; rw [heq] at this; omega
        · exact hdisj i0 i (by omega) hiw (by omega) (by omega) heq
    rw [hs3, hs2]
    by_cases hsel : x cWire = true
    · simp only [hsel, Function.update_self, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hs1, ite_eq_right]
      intro hall; have := hall (e1 i) hgt1
      rw [Function.update_of_ne hne_c, hxi] at this; exact Bool.noConfusion this
    · have hselF : x cWire = false := by cases h : x cWire <;> simp_all
      simp only [hselF, Function.update_self, Bool.not_false, ite_true]
      rw [ite_eq_right]
      rintro ⟨hout, _⟩; have := hout (e1 i) hgt1 hno0
      rw [Function.update_of_ne hne_c, hxi] at this; exact Bool.noConfusion this
  -- Step 5: final `pH` at zero-work test word `zy`
  funext y
  unfold flatBlock
  let zy : Fin Wraw → Bool := fun i => if h : i.val < d then y ⟨i.val, h⟩ else false
  have hzy_c : zy cWire = false := by simp [zy, cWire]
  have hzy_gt (j : Fin Wraw) (hj : d < j.val) : zy j = false := by
    simp [zy, show ¬(j.val < d) by omega]
  have hrun_full : run (pH ++ b0.map (Layer.rename e0) ++ pX ++ b1.map (Layer.rename e1) ++ pH)
      (cleanPrefix fitsRaw ψ) zy =
      Slots.scale * (s4 (Function.update zy cWire false) + s4 (Function.update zy cWire true)) := by
    rw [run_append, run_append, run_append, run_append]
    change run pH s4 zy = _
    rw [hpH_act]; simp only [Gate.act, Slots.H]
    change Slots.scale * (s4 (Function.update zy cWire false) +
      Slots.phase (zy cWire) * s4 (Function.update zy cWire true)) = _
    rw [hzy_c]; simp [Slots.phase]
  rw [hrun_full]
  -- Evaluate `s4` at `cWire = false` (the `a0` branch)
  have hs4_false : s4 (Function.update zy cWire false) = Slots.scale * flatBlock hd0 a0 ψ y := by
    have hupd_eq : Function.update zy cWire false = zy := by
      rw [← hzy_c]; exact Function.update_eq_self cWire zy
    rw [hupd_eq]
    dsimp only [s4]
    rw [routed_ctrl_action hd1 hWV1 e1 he1_data he1_sel he1_rest a1 b1 hb1 s3 hs3_clean1 zy]
    rw [show zy ⟨d, by rw [← he1_sel]; exact (e1 ⟨W1, by omega⟩).isLt⟩ = false from hzy_c,
      ite_eq_right (by decide)]
    rw [hs3, hs2]
    simp only [Function.update_self, hzy_c, Bool.not_false, ite_true]
    have hcond_zy : (∀ j : Fin Wraw, d < j.val → (∀ i : Fin V0, e0 i ≠ j) → Function.update zy cWire true j = false) ∧
        (∀ i : Fin V0, W0 + 1 ≤ i.val → Function.update zy cWire true (e0 i) = false) := by
      constructor
      · intro j hj _
        have hne : j ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
        rw [Function.update_of_ne hne]; exact hzy_gt j hj
      · intro i hi
        have hgt : d < (e0 i).val := he0_rest i (by omega) (by omega)
        have hne : e0 i ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
        rw [Function.update_of_ne hne]; exact hzy_gt (e0 i) hgt
    rw [ite_eq_left hcond_zy]
    dsimp only [flatBlock]
    apply congrArg (Slots.scale * ·)
    apply congrArg (run a0 (cleanPrefix hd0 ψ))
    funext k
    by_cases hk : k.val < d
    · have hek : e0 ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := Fin.ext (he0_data ⟨k.val, hk⟩)
      have hne : (⟨k.val, by omega⟩ : Fin Wraw) ≠ cWire := fun h => by
        have := congrArg Fin.val h; dsimp [cWire] at this; omega
      rw [hek, Function.update_of_ne hne]
    · have hgt : d < (e0 ⟨k.val, by omega⟩).val := he0_rest ⟨k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne : e0 ⟨k.val, by omega⟩ ≠ cWire := fun h => by
        have := congrArg Fin.val h; dsimp [cWire] at this; omega
      rw [Function.update_of_ne hne, hzy_gt _ hgt, dite_eq_right hk]
  -- Evaluate `s4` at `cWire = true` (the `a1` branch)
  have hs4_true : s4 (Function.update zy cWire true) = Slots.scale * flatBlock hd1 a1 ψ y := by
    let zt := Function.update zy cWire true
    dsimp only [s4]
    rw [routed_ctrl_action hd1 hWV1 e1 he1_data he1_sel he1_rest a1 b1 hb1 s3 hs3_clean1 zt]
    have hzt_c : zt ⟨d, by rw [← he1_sel]; exact (e1 ⟨W1, by omega⟩).isLt⟩ = true := by
      change Function.update zy cWire true cWire = true; simp
    have hzt_sc : ∀ i : Fin V1, W1 + 1 ≤ i.val → zt (e1 i) = false := by
      intro i hi
      have hgt : d < (e1 i).val := he1_rest i (by omega) (by omega)
      have hne : e1 i ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
      dsimp [zt]; rw [Function.update_of_ne hne]; exact hzy_gt (e1 i) hgt
    rw [ite_eq_left hzt_c, ite_eq_left hzt_sc]
    have hfn1 : (fun w : Fin W1 → Bool =>
        s3 (fun j =>
          if h : ∃ i : Fin V1, e1 i = j then
            let i := Classical.choose h
            if hi : i.val < W1 then w ⟨i.val, hi⟩
            else if i.val = W1 then true
            else false
          else zt j)) = Slots.scale • cleanPrefix hd1 ψ := by
      funext w
      rw [hs3, hs2]
      have hupd_c : (fun j =>
          if h : ∃ i : Fin V1, e1 i = j then
            let i := Classical.choose h
            if hi : i.val < W1 then w ⟨i.val, hi⟩
            else if i.val = W1 then true
            else false
          else zt j) cWire = true := by
        dsimp only
        have hex : ∃ i : Fin V1, e1 i = cWire := ⟨⟨W1, by omega⟩, Fin.ext he1_sel⟩
        have hch : Classical.choose hex = ⟨W1, by omega⟩ :=
          e1.injective ((Classical.choose_spec hex).trans (Fin.ext he1_sel).symm)
        rw [dite_eq_left hex, hch]; dsimp only; rw [dite_eq_right (by omega), ite_eq_left rfl]
      simp only [Function.update_self, hupd_c, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hs1, Pi.smul_apply, smul_eq_mul, cleanPrefix_apply_iff]
      have hcond1 : (∀ j : Fin Wraw, d < j.val →
          Function.update (fun j =>
            if h : ∃ i : Fin V1, e1 i = j then
              let i := Classical.choose h
              if hi : i.val < W1 then w ⟨i.val, hi⟩
              else if i.val = W1 then true
              else false
            else zt j) cWire false j = false) ↔ (∀ k : Fin W1, d ≤ k.val → w k = false) := by
        constructor
        · intro hall k hk
          let ik : Fin V1 := ⟨k.val, by omega⟩
          have hgt : d < (e1 ik).val := he1_rest ik hk (by dsimp [ik]; omega)
          have hne : e1 ik ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
          have hstep := hall (e1 ik) hgt
          rw [Function.update_of_ne hne] at hstep
          have hex : ∃ i : Fin V1, e1 i = e1 ik := ⟨ik, rfl⟩
          have hch : Classical.choose hex = ik := e1.injective (Classical.choose_spec hex)
          rw [dite_eq_left hex, hch, dite_eq_left k.isLt] at hstep
          exact hstep
        · intro hw j hj
          have hne : j ≠ cWire := fun h => by have := congrArg Fin.val h; dsimp [cWire] at this; omega
          rw [Function.update_of_ne hne]
          by_cases hex : ∃ i : Fin V1, e1 i = j
          · rw [dite_eq_left hex]
            set i := Classical.choose hex
            have hei : e1 i = j := Classical.choose_spec hex
            by_cases hiW : i.val < W1
            · rw [dite_eq_left hiW]
              have hge : d ≤ i.val := by
                by_contra hlt; push Not at hlt
                have := he1_data ⟨i.val, hlt⟩; rw [hei] at this; omega
              exact hw ⟨i.val, hiW⟩ hge
            · have hneW : i.val ≠ W1 := by
                intro heq; have : i = ⟨W1, by omega⟩ := Fin.ext heq
                rw [this] at hei; have := he1_sel; rw [hei] at this; omega
              rw [dite_eq_right hiW, ite_eq_right hneW]
          · rw [dite_eq_right hex]; dsimp [zt]; rw [Function.update_of_ne hne]; exact hzy_gt j hj
      by_cases hw : ∀ k : Fin W1, d ≤ k.val → w k = false
      · rw [ite_eq_left (hcond1.mpr hw), ite_eq_left hw]
        apply congrArg (Slots.scale * ·)
        apply congrArg ψ
        funext i
        have hne : (⟨i.val, by omega⟩ : Fin Wraw) ≠ cWire := fun h => by
          have := congrArg Fin.val h; dsimp [cWire] at this; omega
        rw [Function.update_of_ne hne]
        have hex : ∃ idx : Fin V1, e1 idx = ⟨i.val, by omega⟩ :=
          ⟨⟨i.val, by omega⟩, Fin.ext (he1_data i)⟩
        have hch : Classical.choose hex = ⟨i.val, by omega⟩ :=
          e1.injective ((Classical.choose_spec hex).trans (Fin.ext (he1_data i)).symm)
        rw [dite_eq_left hex, hch]; dsimp only; rw [dite_eq_left (by omega)]
      · rw [ite_eq_right (mt hcond1.mp hw), ite_eq_right hw, mul_zero]
    rw [hfn1, ← linearRun_apply, map_smul, Pi.smul_apply, smul_eq_mul, linearRun_apply]
    dsimp only [flatBlock]
    apply congrArg (Slots.scale * ·)
    apply congrArg (run a1 (cleanPrefix hd1 ψ))
    funext k
    by_cases hk : k.val < d
    · have hek : e1 ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := Fin.ext (he1_data ⟨k.val, hk⟩)
      have hne : (⟨k.val, by omega⟩ : Fin Wraw) ≠ cWire := fun h => by
        have := congrArg Fin.val h; dsimp [cWire] at this; omega
      rw [hek]; dsimp [zt]; rw [Function.update_of_ne hne]
    · have hgt : d < (e1 ⟨k.val, by omega⟩).val := he1_rest ⟨k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne : e1 ⟨k.val, by omega⟩ ≠ cWire := fun h => by
        have := congrArg Fin.val h; dsimp [cWire] at this; omega
      dsimp [zt]; rw [Function.update_of_ne hne, hzy_gt _ hgt, dite_eq_right hk]
  rw [hs4_false, hs4_true]
  have hsc : Slots.scale * Slots.scale = (2⁻¹ : ℂ) := by
    rw [Slots.scale_sq, one_div]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← mul_add, ← mul_assoc, hsc]
  rfl

private theorem run_compact_rename_fin {V W : ℕ} (e : Fin V ↪ Fin W) (r : Program (Fin V)) (φ : Ket (Fin W)) :
    run (Inverse.compact (r.map (Layer.rename e))) φ = run ((Inverse.compact r).map (Layer.rename e)) φ := by
  have hcancel : run (r.map (Layer.rename e)) (run ((Inverse.compact r).map (Layer.rename e)) φ) = φ := by
    let eqv := Manuscript.Pair.placeEquiv e
    have hplace (u : Program (Fin V)) : u.map (Layer.rename e) = Manuscript.Pair.placeProg e u := by
      unfold Manuscript.Pair.placeProg
      rw [Manuscript.Pair.parallel_nil_eq, List.map_map]; apply List.map_congr_left; intro l _
      cases l with | mk gs dis =>
        simp only [Function.comp_apply, Layer.rename, List.map_map]
        congr 1; apply List.map_congr_left; intro g _
        cases g with
        | H _ | S _ | T _ | cnot _ _ _ => simp [Gate.rename, eqv]
        | fanout c ts h =>
          simp only [Gate.rename]; congr 1; ext z
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, Function.Embedding.inl_apply]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨.inl a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩⟩
    rw [hplace r, hplace (Inverse.compact r)]
    let ψ' := relabel eqv.symm φ
    have hre : relabel eqv ψ' = φ := by funext w; simp [ψ', relabel, Function.comp_def]
    rw [← hre]
    have hrun1 (u : Program (Fin V)) (χ : Ket (Fin V ⊕ Manuscript.Pair.PlaceOut e)) :
        run (Manuscript.Pair.placeProg e u) (relabel eqv χ) =
          relabel eqv (run (parallel u ([] : Program (Manuscript.Pair.PlaceOut e))) χ) :=
      rename_run eqv _ χ
    rw [hrun1, hrun1]
    congr 1
    funext z
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by funext i; cases i <;> rfl
    rw [hz]
    change Spectator.slice (run (parallel r []) (run (parallel (Inverse.compact r) []) ψ')) (z ∘ Sum.inr) (z ∘ Sum.inl) = _
    rw [Spectator.parallel_slice, Spectator.parallel_slice, compact_cancel_right]
    rfl
  simpa [Inverse.compact_cancel] using (congrArg (run (Inverse.compact (r.map (Layer.rename e)))) hcancel).symm

theorem emitBinaryAverage_exact (dataWQ : Query) (m0 m1 : Transducer) (t : Input)
    {d W0 W1 : ℕ} {p0 : Program (Fin W0)} {p1 : Program (Fin W1)}
    (hd : dataWQ.eval t 0 = d)
    (h0_read : read (m0.output t).toList = some ⟨W0, p0⟩) (h0_dep : depth p0 ≤ H₀) (hd0 : d ≤ W0)
    (h1_read : read (m1.output t).toList = some ⟨W1, p1⟩) (h1_dep : depth p1 ≤ H₀) (hd1 : d ≤ W1) :
    ∃ (W : ℕ) (fits : d ≤ W) (q : Program (Fin W)),
      read ((emitBinaryAverage dataWQ m0 m1).output t).toList = some ⟨W, q⟩ ∧
      depth q ≤ H₀ ∧
      (∀ ψ : Ket (Fin d),
        flatBlock fits q ψ = (2⁻¹ : ℂ) • (flatBlock hd0 p0 ψ + flatBlock hd1 p1 ψ)) ∧
      (∀ ψ : Ket (Fin d),
        flatBlock fits (Inverse.compact q) ψ =
          (2⁻¹ : ℂ) • (flatBlock hd0 (Inverse.compact p0) ψ +
            flatBlock hd1 (Inverse.compact p1) ψ)) := by
  let c0 := emitCompiledControlled m0
  let c1 := emitCompiledControlled m1
  obtain ⟨V0, hWV0, q0, hq0_read, hq0_dep, hq0_fwd, hq0_inv⟩ :=
    emitCompiledControlled_exact m0 t p0 h0_read h0_dep
  obtain ⟨V1, hWV1, q1, hq1_read, hq1_dep, hq1_fwd, hq1_inv⟩ :=
    emitCompiledControlled_exact m1 t p1 h1_read h1_dep
  obtain ⟨cl0, hbytes0, _⟩ := decodedWidthSource m0 t p0 h0_read
  obtain ⟨cl1, hbytes1, _⟩ := decodedWidthSource m1 t p1 h1_read
  obtain ⟨clq0, hbytesq0, _⟩ := decodedWidthSource c0 t q0 hq0_read
  obtain ⟨clq1, hbytesq1, _⟩ := decodedWidthSource c1 t q1 hq1_read
  have hW0_eval (i : ℕ) : (constQ (TerminalMergeReceiver.declaredCircuitWidth m0)).eval t i = W0 := by
    rw [constQ_eval]; exact declaredCircuitWidth_coded _ t ⟨W0, cl0⟩ hbytes0 0
  have hW1_eval (i : ℕ) : (constQ (TerminalMergeReceiver.declaredCircuitWidth m1)).eval t i = W1 := by
    rw [constQ_eval]; exact declaredCircuitWidth_coded _ t ⟨W1, cl1⟩ hbytes1 0
  have hV0_eval (i : ℕ) : (constQ (TerminalMergeReceiver.declaredCircuitWidth c0)).eval t i = V0 := by
    rw [constQ_eval]; exact declaredCircuitWidth_coded _ t ⟨V0, clq0⟩ hbytesq0 0
  have hV1_eval (i : ℕ) : (constQ (TerminalMergeReceiver.declaredCircuitWidth c1)).eval t i = V1 := by
    rw [constQ_eval]; exact declaredCircuitWidth_coded _ t ⟨V1, clq1⟩ hbytesq1 0
  let d0 := V0 - d - 1
  let d1 := V1 - d - 1
  let Wraw := d + 1 + d0 + d1
  let W0_Q := constQ (TerminalMergeReceiver.declaredCircuitWidth m0)
  let W1_Q := constQ (TerminalMergeReceiver.declaredCircuitWidth m1)
  let V0_Q := constQ (TerminalMergeReceiver.declaredCircuitWidth c0)
  let V1_Q := constQ (TerminalMergeReceiver.declaredCircuitWidth c1)
  let dW_Q := constQ dataWQ
  let d0_Q := subQ (subQ V0_Q dW_Q) (smallQuery 1)
  let d1_Q := subQ (subQ V1_Q dW_Q) (smallQuery 1)
  let Wraw_Q := addQ (addQ (addQ dW_Q (smallQuery 1)) d0_Q) d1_Q
  have hWraw_eval_i (idx : ℕ) : Wraw_Q.eval t idx = Wraw := by
    simp [Wraw_Q, d0_Q, d1_Q, dW_Q, V0_Q, V1_Q, addQ_eval, subQ_eval, constQ_eval, smallQuery_eval,
      hd, hV0_eval, hV1_eval, Wraw, d0, d1]
  have hWraw_eval : Wraw_Q.eval t 0 = Wraw := hWraw_eval_i 0
  have hd_lt_raw : d < Wraw := by dsimp [Wraw]; omega
  let e0 : Fin V0 ↪ Fin Wraw :=
    ⟨fun i => ⟨if i.val < d then i.val else if i.val < W0 then i.val + 1 else if i.val = W0 then d else i.val,
        by dsimp [Wraw, d0]; split_ifs <;> omega⟩,
     by intro a b h; have hv := congrArg Fin.val h; dsimp at hv; apply Fin.ext; split_ifs at hv <;> omega⟩
  let e1 : Fin V1 ↪ Fin Wraw :=
    ⟨fun i => ⟨if i.val < d then i.val else if i.val < W1 then i.val + 1 + d0 else if i.val = W1 then d else i.val + d0,
        by dsimp [Wraw, d0, d1]; split_ifs <;> omega⟩,
     by intro a b h; have hv := congrArg Fin.val h; dsimp at hv; apply Fin.ext; split_ifs at hv <;> omega⟩
  let port0 (q : Query) : Query :=
    chooseLtQ q dW_Q q (chooseLtQ q W0_Q (addQ q (smallQuery 1)) (chooseEqQ q W0_Q dW_Q q))
  let port1 (q : Query) : Query :=
    chooseLtQ q dW_Q q (chooseLtQ q W1_Q (addQ (addQ q (smallQuery 1)) d0_Q) (chooseEqQ q W1_Q dW_Q (addQ q d0_Q)))
  have ⟨hr0_read, _⟩ := routeCircuit_read_of_read c0 Wraw_Q (clampWireQ Wraw_Q port0) t
    (fun v => let r := if v < d then v else if v < W0 then v + 1 else if v = W0 then d else v; if r < Wraw then r else 0)
    q0 e0 hq0_read hWraw_eval_i
    (fun q idx => by
      simp only [clampWireQ, port0, dW_Q, W0_Q, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, constQ_eval,
        smallQuery_eval, hd, hW0_eval, hWraw_eval_i])
    (fun v => by have hlt := (e0 v).isLt; dsimp [e0] at hlt ⊢; exact ite_eq_left hlt)
    (fun v => clamp_le _ Wraw)
  have ⟨hr1_read, _⟩ := routeCircuit_read_of_read c1 Wraw_Q (clampWireQ Wraw_Q port1) t
    (fun v => let r := if v < d then v else if v < W1 then v + 1 + d0 else if v = W1 then d else v + d0; if r < Wraw then r else 0)
    q1 e1 hq1_read hWraw_eval_i
    (fun q idx => by
      simp only [clampWireQ, port1, dW_Q, W1_Q, d0_Q, V0_Q, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval,
        constQ_eval, smallQuery_eval, hd, hW1_eval, hV0_eval, hWraw_eval_i, d0])
    (fun v => by have hlt := (e1 v).isLt; dsimp [e1] at hlt ⊢; exact ite_eq_left hlt)
    (fun v => clamp_le _ Wraw)
  obtain ⟨pH, hpH_read, hpH_dep, hpH_act⟩ :=
    emitSingleH_read Wraw_Q dW_Q t hWraw_eval (by rw [constQ_eval, hd]) hd_lt_raw
  obtain ⟨pX, hpX_read, hpX_dep, hpX_act⟩ :=
    emitSingleX_read Wraw_Q dW_Q t hWraw_eval (by rw [constQ_eval, hd]) hd_lt_raw
  let pRaw : Program (Fin Wraw) :=
    pH ++ q0.map (Layer.rename e0) ++ pX ++ q1.map (Layer.rename e1) ++ pH
  have hraw_read : read ((serialGen (emitSingleH Wraw_Q dW_Q)
      (serialGen (routeCircuit c0 Wraw_Q (clampWireQ Wraw_Q port0))
        (serialGen (emitSingleX Wraw_Q dW_Q)
          (serialGen (routeCircuit c1 Wraw_Q (clampWireQ Wraw_Q port1))
            (emitSingleH Wraw_Q dW_Q))))).output t).toList = some ⟨Wraw, pRaw⟩ := by
    have h4 := serialGen_read _ _ t Wraw (q1.map (Layer.rename e1)) pH hr1_read hpH_read
    have h3 := serialGen_read _ _ t Wraw pX _ hpX_read h4
    have h2 := serialGen_read _ _ t Wraw (q0.map (Layer.rename e0)) _ hr0_read h3
    have h1 := serialGen_read _ _ t Wraw pH _ hpH_read h2
    simpa only [pRaw, List.append_assoc] using h1
  have hraw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd_r0 : depth (q0.map (Layer.rename e0)) ≤ H₀ := by simpa [depth] using hq0_dep
    have hd_r1 : depth (q1.map (Layer.rename e1)) ≤ H₀ := by simpa [depth] using hq1_dep
    have hsum : depth pRaw = depth pH + depth (q0.map (Layer.rename e0)) +
        depth pX + depth (q1.map (Layer.rename e1)) + depth pH := by
      simp [pRaw, depth, Nat.add_assoc]
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsW, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hraw_read hraw_dep
  have hread_avg : read ((emitBinaryAverage dataWQ m0 m1).output t).toList = some ⟨W, q⟩ := by
    simpa [emitBinaryAverage, Transducer.comp_output, Transducer.compute] using hq_read
  have he0_data (i : Fin d) : (e0 ⟨i.val, by omega⟩).val = i.val := by simp [e0, i.isLt]
  have he0_sel : (e0 ⟨W0, by omega⟩).val = d := by simp [e0, show ¬(W0 < d) by omega]
  have he0_rest (i : Fin V0) (hd_i : d ≤ i.val) (hnw : i.val ≠ W0) : d < (e0 i).val := by
    dsimp [e0]; split_ifs <;> omega
  have he0_band (i : Fin V0) (hd_i : d ≤ i.val) (hnw : i.val ≠ W0) : (e0 i).val < d + 1 + d0 := by
    dsimp [e0, d0]; split_ifs <;> omega
  have he1_data (i : Fin d) : (e1 ⟨i.val, by omega⟩).val = i.val := by simp [e1, i.isLt]
  have he1_sel : (e1 ⟨W1, by omega⟩).val = d := by simp [e1, show ¬(W1 < d) by omega]
  have he1_band (i : Fin V1) (hd_i : d ≤ i.val) (hnw : i.val ≠ W1) : d + 1 + d0 ≤ (e1 i).val := by
    dsimp [e1, d0]; split_ifs <;> omega
  have he1_rest (i : Fin V1) (hd_i : d ≤ i.val) (hnw : i.val ≠ W1) : d < (e1 i).val :=
    lt_of_lt_of_le (by omega) (he1_band i hd_i hnw)
  have hdisj (i0 : Fin V0) (i1 : Fin V1) (h0d : d ≤ i0.val) (h0w : i0.val ≠ W0)
      (h1d : d ≤ i1.val) (h1w : i1.val ≠ W1) : e0 i0 ≠ e1 i1 := by
    intro heq
    have hlt := he0_band i0 h0d h0w
    have hge := he1_band i1 h1d h1w
    rw [heq] at hlt; omega
  have hfwd_raw : ∀ ψ : Ket (Fin d),
      flatBlock (show d ≤ Wraw by omega) pRaw ψ =
        (2⁻¹ : ℂ) • (flatBlock hd0 p0 ψ + flatBlock hd1 p1 ψ) :=
    binaryAverage_core hd0 hd1 hWV0 hWV1 hd_lt_raw e0 e1 he0_data he0_sel he0_rest
      he1_data he1_sel he1_rest hdisj pH pX hpH_act hpX_act p0 p1 q0 q1 hq0_fwd hq1_fwd
  have hinv_raw : ∀ ψ : Ket (Fin d),
      flatBlock (show d ≤ Wraw by omega) (Inverse.compact pRaw) ψ =
        (2⁻¹ : ℂ) • (flatBlock hd0 (Inverse.compact p0) ψ +
          flatBlock hd1 (Inverse.compact p1) ψ) := by
    have hHp : ∀ φ : Ket (Fin Wraw), run (Inverse.compact pH) φ = run pH φ := by
      intro φ
      have hinv2 : run pH (run pH φ) = φ := by rw [hpH_act, hpH_act, h2_act]
      simpa [Inverse.compact_cancel] using (congrArg (run (Inverse.compact pH)) hinv2).symm
    have hXp : ∀ φ : Ket (Fin Wraw), run (Inverse.compact pX) φ = run pX φ := by
      intro φ
      have hinv2 : run pX (run pX φ) = φ := by
        rw [hpX_act, hpX_act]; funext x; simp [Function.update_idem]
      simpa [Inverse.compact_cancel] using (congrArg (run (Inverse.compact pX)) hinv2).symm
    have hinv_eq : ∀ φ : Ket (Fin Wraw),
        run (Inverse.compact pRaw) φ =
        run (pH ++ (Inverse.compact q1).map (Layer.rename e1) ++ pX ++
          (Inverse.compact q0).map (Layer.rename e0) ++ pH) φ := by
      intro φ
      simp only [pRaw, Inverse.compact_append, run_append, hHp, hXp, run_compact_rename_fin]
    intro ψ
    have hsw := binaryAverage_core hd1 hd0 hWV1 hWV0 hd_lt_raw e1 e0 he1_data he1_sel he1_rest
      he0_data he0_sel he0_rest (fun i1 i0 h1d h1w h0d h0w h => hdisj i0 i1 h0d h0w h1d h1w h.symm)
      pH pX hpH_act hpX_act (Inverse.compact p1) (Inverse.compact p0)
      (Inverse.compact q1) (Inverse.compact q0) hq1_inv hq0_inv ψ
    have heq_fb : flatBlock (show d ≤ Wraw by omega) (Inverse.compact pRaw) ψ =
        flatBlock (show d ≤ Wraw by omega)
          (pH ++ (Inverse.compact q1).map (Layer.rename e1) ++ pX ++
            (Inverse.compact q0).map (Layer.rename e0) ++ pH) ψ := by
      funext y; simp only [flatBlock, hinv_eq]
    rw [heq_fb, hsw, add_comm]
  have hq_inv : ∀ φ : Ket (Fin Wraw),
      run (Inverse.compact q) (cleanPrefix fitsW φ) =
        cleanPrefix fitsW (run (Inverse.compact pRaw) φ) :=
    inverseCompact_cleanPrefix_of_forward fitsW pRaw q hq_act
  refine ⟨W, (show d ≤ Wraw by omega).trans fitsW, q, hread_avg, hq_dep, ?_, ?_⟩
  · intro ψ
    rw [flatBlock_cleanPrefix (show d ≤ Wraw by omega) fitsW pRaw q hq_act ψ, hfwd_raw]
  · intro ψ
    rw [flatBlock_cleanPrefix (show d ≤ Wraw by omega) fitsW (Inverse.compact pRaw)
      (Inverse.compact q) hq_inv ψ, hinv_raw]

/-! ## Section 4: Strict-Logspace Work-Zero Reflection (`emitWorkZeroReflection`) -/

/-- Exact reflection on `Fin (d + w)` multiplying by `-1` iff all `w` work wires `[d, d+w)` are `false`. -/
def flatWorkZeroRefl (d w : ℕ) (φ : Ket (Fin (d + w))) : Ket (Fin (d + w)) :=
  fun x => if ∀ j : Fin w, x ⟨d + j.val, by omega⟩ = false then -φ x else φ x

/-- Single `S` gate on wire `posQ` of a width-`W_Q` circuit. -/
@[no_expose] def emitSingleS (W_Q posQ : Query) : Transducer :=
  emitSingleGateClock W_Q (qC 1) (fun _ => qC 1) (fun _ => constQ posQ)

private theorem emitSingleS_read (W_Q posQ : Query) (t : Input) {W pos : ℕ}
    (hW : W_Q.eval t 0 = W) (hpos : posQ.eval t 0 = pos) (hlt : pos < W) :
    ∃ p : Program (Fin W),
      read ((emitSingleS W_Q posQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 1 ∧
      ∀ ψ : Ket (Fin W), run p ψ = (Gate.S ⟨pos, hlt⟩).act ψ := by
  have h := emitSingleGateClock_read W_Q (qC 1) (fun _ => qC 1) (fun _ => constQ posQ) t
    (fun _ => 1) (fun _ => pos) hW (smallQuery_eval ..)
    (fun _ _ _ => smallQuery_eval ..)
    (fun _ _ _ => by rw [constQ_eval, hpos])
    (fun _ _ => hlt)
    (fun j1 j2 h1 h2 _ => by omega)
  refine ⟨_, h.1, rfl, fun ψ => ?_⟩
  simp [run_singleton, singleGate, sweep_cons, sweep_nil]

/-- Strict-logspace constant-depth (`≤ H₀`) work-zero reflection on `[dataW, dataW + workW)`. -/
noncomputable def emitWorkZeroReflection (dataWQ workWQ : Query) : Transducer :=
  let mZT := emitZeroTest workWQ
  let Wzt := constQ (TerminalMergeReceiver.declaredCircuitWidth mZT)
  let dW := constQ dataWQ
  let wW := constQ workWQ
  let Wraw := addQ dW Wzt
  let flagPos := addQ dW wW
  let rZT := routeCircuit mZT Wraw (clampWireQ Wraw (fun q => addQ dW q))
  let sClk := emitSingleS Wraw flagPos
  MainUniform.compileStep.comp (serialGen rZT (serialGen sClk (serialGen sClk rZT)))

theorem emitWorkZeroReflection_workspace (dataWQ workWQ : Query) :
    ∃ C, ∀ N, (emitWorkZeroReflection dataWQ workWQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitWorkZeroReflection dataWQ workWQ).workspaceBits_le⟩

theorem emitWorkZeroReflection_exact (dataWQ workWQ : Query) (t : Input) {d w : ℕ}
    (hd : dataWQ.eval t 0 = d) (hw : workWQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : d + w ≤ W) (r : Program (Fin W)),
      read ((emitWorkZeroReflection dataWQ workWQ).output t).toList = some ⟨W, r⟩ ∧
      depth r ≤ H₀ ∧
      ∀ φ : Ket (Fin (d + w)),
        run r (cleanPrefix fits φ) = cleanPrefix fits (flatWorkZeroRefl d w φ) := by
  let mZT := emitZeroTest workWQ
  obtain ⟨Wzt, hzt_fits, pZT, hzt_read, hzt_dep, _, hzt_act⟩ := emitZeroTest_exact workWQ t hw
  obtain ⟨clzt, hbyteszt, _⟩ := decodedWidthSource mZT t pZT hzt_read
  have hWzt_eval (i : ℕ) : (constQ (TerminalMergeReceiver.declaredCircuitWidth mZT)).eval t i = Wzt := by
    rw [constQ_eval]; exact declaredCircuitWidth_coded _ t ⟨Wzt, clzt⟩ hbyteszt 0
  let Wraw := d + Wzt
  let Wraw_Q := addQ (constQ dataWQ) (constQ (TerminalMergeReceiver.declaredCircuitWidth mZT))
  have hWraw_eval (i : ℕ) : Wraw_Q.eval t i = Wraw := by
    simp [Wraw_Q, addQ_eval, constQ_eval, hd, hWzt_eval, Wraw]
  let eZT : Fin Wzt ↪ Fin Wraw :=
    ⟨fun q => ⟨d + q.val, by dsimp [Wraw]; omega⟩,
     fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have ⟨hrZT_read, _⟩ := routeCircuit_read_of_read mZT Wraw_Q (clampWireQ Wraw_Q (fun q => addQ (constQ dataWQ) q)) t
    (fun v => if d + v < Wraw then d + v else 0) pZT eZT hzt_read hWraw_eval
    (fun q idx => by
      simp only [clampWireQ, chooseLtQ_eval, addQ_eval, constQ_eval, hd, hWraw_eval, smallQuery_eval])
    (fun v => by dsimp [eZT]; rw [ite_eq_left (by dsimp [Wraw]; omega)])
    (fun v => clamp_le _ Wraw)
  have hflag_lt : d + w < Wraw := by dsimp [Wraw]; omega
  obtain ⟨pS, hpS_read, hpS_dep, hpS_act⟩ := emitSingleS_read Wraw_Q (addQ (constQ dataWQ) (constQ workWQ)) t
    (hWraw_eval 0) (by simp [addQ_eval, constQ_eval, hd, hw]) hflag_lt
  let pRaw : Program (Fin Wraw) :=
    pZT.map (Layer.rename eZT) ++ pS ++ pS ++ pZT.map (Layer.rename eZT)
  have hraw_read : read ((serialGen (routeCircuit mZT Wraw_Q (clampWireQ Wraw_Q (fun q => addQ (constQ dataWQ) q)))
      (serialGen (emitSingleS Wraw_Q (addQ (constQ dataWQ) (constQ workWQ)))
        (serialGen (emitSingleS Wraw_Q (addQ (constQ dataWQ) (constQ workWQ)))
          (routeCircuit mZT Wraw_Q (clampWireQ Wraw_Q (fun q => addQ (constQ dataWQ) q)))))).output t).toList =
      some ⟨Wraw, pRaw⟩ := by
    have h3 := serialGen_read _ _ t Wraw pS _ hpS_read hrZT_read
    have h2 := serialGen_read _ _ t Wraw pS _ hpS_read h3
    have h1 := serialGen_read _ _ t Wraw (pZT.map (Layer.rename eZT)) _ hrZT_read h2
    simpa only [pRaw, List.append_assoc] using h1
  have hraw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd_r : depth (pZT.map (Layer.rename eZT)) ≤ H₀ := by simpa [depth] using hzt_dep
    have hsum : depth pRaw = depth (pZT.map (Layer.rename eZT)) + depth pS + depth pS +
        depth (pZT.map (Layer.rename eZT)) := by simp [pRaw, depth, Nat.add_assoc]
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsW, r, hr_read, hr_dep, _, hr_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hraw_read hraw_dep
  have hread_refl : read ((emitWorkZeroReflection dataWQ workWQ).output t).toList = some ⟨W, r⟩ := by
    simpa [emitWorkZeroReflection, Transducer.comp_output, Transducer.compute] using hr_read
  have fitsRaw : d + w ≤ Wraw := by dsimp [Wraw]; omega
  -- Action of `pZT.map (Layer.rename eZT)` on `Fin Wraw` via `placed_cleanPrefix_perm`
  let fZT : (Fin Wraw → Bool) → (Fin Wraw → Bool) :=
    placedInvolutive hzt_fits eZT (zeroTestWord w)
  have hact_ZT : ∀ χ : Ket (Fin Wraw),
      (∀ x, (∃ i : Fin Wzt, w + 1 ≤ i.val ∧ x (eZT i) = true) → χ x = 0) →
      run (pZT.map (Layer.rename eZT)) χ = χ ∘ fZT := by
    intro χ hclean
    exact placed_cleanPrefix_perm hzt_fits eZT pZT (zeroTestWord w) hzt_act χ hclean
  have hfZT_at_flag (x : Fin Wraw → Bool) :
      fZT x ⟨d + w, hflag_lt⟩ =
        xor (x ⟨d + w, hflag_lt⟩) (decide (∀ j : Fin w, x ⟨d + j.val, by omega⟩ = false)) := by
    have h1 := placedInvolutive_at_data hzt_fits eZT (zeroTestWord w) x ⟨w, Nat.lt_succ_self w⟩
    change fZT x (eZT ⟨w, by omega⟩) = _ at h1
    rw [show eZT ⟨w, by omega⟩ = ⟨d + w, hflag_lt⟩ from rfl] at h1
    rw [h1]
    simp only [zeroTestWord, Function.update_self]
    apply congrArg₂ xor rfl
    exact decide_eq_decide.mpr Iff.rfl
  have hraw_act : ∀ φ : Ket (Fin (d + w)),
      run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (flatWorkZeroRefl d w φ) := by
    intro φ
    have hclean0 : ∀ x : Fin Wraw → Bool,
        (∃ i : Fin Wzt, w + 1 ≤ i.val ∧ x (eZT i) = true) → cleanPrefix fitsRaw φ x = 0 := by
      intro x ⟨i, hi, hxi⟩
      rw [cleanPrefix_apply_iff, ite_eq_right]
      intro hall; have := hall (eZT i) (by dsimp [eZT]; omega); simp_all
    have hstep1 : run (pZT.map (Layer.rename eZT)) (cleanPrefix fitsRaw φ) =
        cleanPrefix fitsRaw φ ∘ fZT := hact_ZT _ hclean0
    have hZ_act : ∀ ψ : Ket (Fin Wraw), run (pS ++ pS) ψ =
        fun x => if x ⟨d + w, hflag_lt⟩ then -ψ x else ψ x := by
      intro ψ; rw [run_append, hpS_act, hpS_act]; funext x
      cases h : x ⟨d + w, hflag_lt⟩ <;> simp [Gate.act, h, ← mul_assoc]
    let mid : Ket (Fin Wraw) := fun x =>
      if x ⟨d + w, hflag_lt⟩ then -(cleanPrefix fitsRaw φ (fZT x)) else cleanPrefix fitsRaw φ (fZT x)
    have hclean_mid : ∀ x : Fin Wraw → Bool,
        (∃ i : Fin Wzt, w + 1 ≤ i.val ∧ x (eZT i) = true) → mid x = 0 := by
      intro x ⟨i, hi, hxi⟩
      have hfsc : fZT x (eZT i) = true := by
        dsimp only [fZT]
        rw [placedInvolutive_at_scratch hzt_fits eZT (zeroTestWord w) x i hi]; exact hxi
      have hz : cleanPrefix fitsRaw φ (fZT x) = 0 := hclean0 (fZT x) ⟨i, hi, hfsc⟩
      dsimp only [mid]; rw [hz]; split_ifs <;> simp
    have hraw_run : run pRaw (cleanPrefix fitsRaw φ) = mid ∘ fZT := by
      dsimp only [pRaw]
      rw [run_append, List.append_assoc, run_append, hstep1, hZ_act]
      exact hact_ZT mid hclean_mid
    rw [hraw_run]
    funext x
    have hinv_f : fZT (fZT x) = x :=
      placedInvolutive_involutive hzt_fits eZT (zeroTestWord_involutive w) x
    change (if fZT x ⟨d + w, hflag_lt⟩ then -(cleanPrefix fitsRaw φ (fZT (fZT x)))
      else cleanPrefix fitsRaw φ (fZT (fZT x))) = _
    rw [hinv_f, hfZT_at_flag]
    by_cases hclean_x : ∀ i : Fin Wraw, d + w ≤ i.val → x i = false
    · have hfx0 : x ⟨d + w, hflag_lt⟩ = false := hclean_x ⟨d + w, hflag_lt⟩ le_rfl
      rw [hfx0, Bool.false_xor, cleanPrefix_apply_iff, cleanPrefix_apply_iff,
        ite_eq_left hclean_x, ite_eq_left hclean_x]
      dsimp only [flatWorkZeroRefl]
      by_cases hall : ∀ j : Fin w, x ⟨d + j.val, by omega⟩ = false
      · simp [hall]
      · simp [hall]
    · simp only [cleanPrefix_apply_iff, ite_eq_right hclean_x, ite_self, neg_zero]
  refine ⟨W, fitsRaw.trans fitsW, r, hread_refl, hr_dep, fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsW, hr_act, hraw_act, cleanPrefix_trans fitsRaw fitsW]

end DepthReduction.Uniform.CatalyticQFTUniform
