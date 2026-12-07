module

public import DepthReduction.Circuit
public import DepthReduction.Manuscript.Main
public import DepthReduction.Efficient.Direct99Envelopes
public import DepthReduction.Efficient.Direct144Envelopes
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates

/-! # Cslib Quantum Circuit Bridge for `DepthReduction`

Connects `DepthReduction.Circuit` (`{H, S, T, CNOT, fanout}` programs acting on `Ket (Fin n)`)
to `cslib-frontier`'s `Cslib.Quantum` (`Qubits n`, `Gate`, `PlacedGate`, `Circuit.eval`), and
restates `Manuscript.main`, `Efficient.direct_144_envelopes`, and `Efficient.direct_99_envelopes`
directly over `Cslib.Quantum.Qubits` and `Cslib.Quantum.Circuit.eval`. -/

@[expose] public section

namespace DepthReductionCslib

open DepthReduction Circuit
open scoped BigOperators

/-! ## Section 1: State-space bridge `Ket (Fin n) ↔ Cslib.Quantum.Qubits n` -/

/-- Canonical embedding of a `DepthReduction.Circuit.Ket (Fin n)` into `Cslib.Quantum.Qubits n`. -/
def toQubits {n : ℕ} (ψ : Ket (Fin n)) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 ψ

/-- Clean zero-ancilla extension `|ψ⟩ ⊗ |0^a⟩` directly on `Cslib.Quantum.Qubits`. -/
noncomputable def cleanEmbed (n a : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Qubits (n + a) :=
  WithLp.toLp 2 fun x =>
    if ∀ j : Fin a, x (Fin.natAdd n j) = false then
      ψ.ofLp (fun i => x (Fin.castAdd a i))
    else 0

/-- Clean implementation of a unitary equivalence `U` on `Cslib.Quantum.Qubits n` by a
`Cslib.Quantum.Circuit (n + a)` using `a` zero-initialized ancilla qubits restored to `|0^a⟩`,
up to a single global phase `ζ` with `‖ζ‖ = 1`. -/
def CslibClean (n a : ℕ) (C : Cslib.Quantum.Circuit (n + a))
    (U : Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ ψ : Cslib.Quantum.Qubits n,
    Cslib.Quantum.Circuit.eval C (cleanEmbed n a ψ) = ζ • cleanEmbed n a (U ψ)

/-! ## Section 2: Gate-by-gate semantic equivalence `Gate (Fin n) → Cslib.Quantum.Circuit n` -/

/-- Single-qubit `S = T²` phase gate `diag(1, i)` in `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseS : Cslib.Quantum.Gate 1 :=
  Cslib.Quantum.Gate.phaseT * Cslib.Quantum.Gate.phaseT

theorem eighthRoot_eq_exp :
    eighthRoot = Complex.exp (Complex.I * (Real.pi / 4)) := by
  have hcast : ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 4 := by push_cast; rfl
  rw [mul_comm, Complex.exp_mul_I, ← hcast, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [eighthRoot, Slots.scale]
  push_cast
  ring

theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  have hmul : (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Cslib.Quantum.Gate.phaseT : Matrix _ _ ℂ) * (Cslib.Quantum.Gate.phaseT : Matrix _ _ ℂ) :=
    rfl
  rw [hmul, Matrix.mul_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ, (∑ z : Fin 1 → Bool, f z) =
      f (fun _ => false) + f (fun _ => true) := fun f => by
    have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
      congr 1; funext i; rw [Fin.eq_zero i]; rfl)
    rw [h, Fintype.sum_bool, add_comm]
  rw [hsum]
  have hexp2 : Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * (Real.pi / 4 : ℂ) + Complex.I * (Real.pi / 4 : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [Cslib.Quantum.Gate.phaseT_apply, hy, hx, hexp2]

/-- Wire embedding for a single qubit `q : Fin n`. -/
def singleWire {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

@[simp] theorem singleWire_apply {n : ℕ} (q : Fin n) (i : Fin 1) : singleWire q i = q := rfl

/-- Wire embedding for a pair of distinct qubits `c ≠ t : Fin n`. -/
def pairWire {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

@[simp] theorem pairWire_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : pairWire c t h 0 = c := rfl
@[simp] theorem pairWire_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : pairWire c t h 1 = t := rfl

/-- Translate a `DepthReduction.Circuit.Gate (Fin n)` into a `Cslib.Quantum.Circuit n`
(expanding `fanout c qs` into its commuting list of `Cslib.Quantum.Gate.cnot` gates). -/
noncomputable def gateToCslib {n : ℕ} : Gate (Fin n) → Cslib.Quantum.Circuit n
  | .H q => [⟨1, Cslib.Quantum.Gate.hadamard, singleWire q⟩]
  | .S q => [⟨1, phaseS, singleWire q⟩]
  | .T q => [⟨1, Cslib.Quantum.Gate.phaseT, singleWire q⟩]
  | .cnot c t h => [⟨2, Cslib.Quantum.Gate.cnot, pairWire c t h⟩]
  | .fanout c qs hc =>
      qs.toList.pmap
        (fun t (ht : t ∈ qs) =>
          Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot
            (pairWire c t (fun h => hc (h ▸ ht))))
        (fun _ ht => Finset.mem_toList.mp ht)

/-- Translate a `DepthReduction.Circuit.Layer (Fin n)` into a `Cslib.Quantum.Circuit n`. -/
noncomputable def layerToCslib {n : ℕ} (l : Layer (Fin n)) : Cslib.Quantum.Circuit n :=
  l.gates.flatMap gateToCslib

/-- Translate a `DepthReduction.Circuit.Program (Fin n)` into a `Cslib.Quantum.Circuit n`. -/
noncomputable def programToCslib {n : ℕ} (p : Program (Fin n)) : Cslib.Quantum.Circuit n :=
  p.flatMap layerToCslib

private theorem sum_update_single {n : ℕ} (q : Fin n) (y : Fin n → Bool) (f : (Fin n → Bool) → ℂ) :
    (∑ z : Fin n → Bool, if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j then f z else 0) =
      f (Function.update y q false) + f (Function.update y q true) := by
  have hcond (z : Fin n → Bool) :
      (∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j) ↔
        z = Function.update y q false ∨ z = Function.update y q true := by
    constructor
    · intro h
      cases hz : z q
      · left; funext j
        by_cases hj : j = q
        · subst hj; simp [hz]
        · simp [Function.update_of_ne hj]
          exact (h j (by rintro ⟨i, hi⟩; exact hj hi.symm)).symm
      · right; funext j
        by_cases hj : j = q
        · subst hj; simp [hz]
        · simp [Function.update_of_ne hj]
          exact (h j (by rintro ⟨i, hi⟩; exact hj hi.symm)).symm
    · rintro (rfl | rfl) j hj
      · have hne : j ≠ q := fun h => hj ⟨0, h.symm⟩
        simp [Function.update_of_ne hne]
      · have hne : j ≠ q := fun h => hj ⟨0, h.symm⟩
        simp [Function.update_of_ne hne]
  have hne_upd : Function.update y q false ≠ Function.update y q true := fun h => by
    have := congrFun h q; simp at this
  have hrew : (∑ z : Fin n → Bool,
        if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j then f z else 0) =
      ∑ z : Fin n → Bool,
        if z ∈ ({Function.update y q false, Function.update y q true} : Finset (Fin n → Bool))
        then f z else 0 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    exact if_congr (by rw [hcond z]; simp) rfl rfl
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne_upd]

private theorem eval_single_hadamard {n : ℕ} (q : Fin n) (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.PlacedGate.eval ⟨1, Cslib.Quantum.Gate.hadamard, singleWire q⟩ ψ).ofLp =
      (Gate.H q).act ψ.ofLp := by
  funext y
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.PlacedGate.matrix_apply]
  have hmul : (∑ z : Fin n → Bool,
        (if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j then
          (Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ) (y ∘ singleWire q) (z ∘ singleWire q)
        else 0) * ψ.ofLp z) =
      ∑ z : Fin n → Bool,
        if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j then
          (Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ) (y ∘ singleWire q) (z ∘ singleWire q) * ψ.ofLp z
        else 0 := by
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [hmul, sum_update_single]
  have hscale_real : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    rw [inv_eq_one_div, div_eq_div_iff h2 (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hscale : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = Slots.scale := by
    rw [hscale_real]; simp only [Slots.scale]; push_cast; rfl
  simp only [Cslib.Quantum.Gate.hadamard_apply, Function.comp_apply, singleWire_apply,
    Function.update_self, Gate.act, Slots.H, Slots.phase, hscale]
  cases hy : y q <;> simp <;> ring

private theorem eval_single_diag {n : ℕ} (q : Fin n) (U : Cslib.Quantum.Gate 1) (α : ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix _ _ ℂ) y x = if y 0 = x 0 then (if x 0 then α else 1) else 0)
    (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.PlacedGate.eval ⟨1, U, singleWire q⟩ ψ).ofLp =
      fun x => (if x q then α else 1) * ψ.ofLp x := by
  funext y
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.PlacedGate.matrix_apply]
  have hterm (z : Fin n → Bool) :
      (if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j then
        (U : Matrix _ _ ℂ) (y ∘ singleWire q) (z ∘ singleWire q)
      else 0) * ψ.ofLp z =
      if z = y then (if y q then α else 1) * ψ.ofLp y else 0 := by
    by_cases hzy : z = y
    · subst hzy
      simp only [hU, Function.comp_apply, singleWire_apply, implies_true, ↓reduceIte]
      rfl
    · rw [ite_eq_right hzy]
      by_cases hoff : ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = z j
      · rw [ite_eq_left hoff, hU]
        have hq : y q ≠ z q := by
          intro hq
          apply hzy
          funext j
          by_cases hj : j = q
          · subst hj; exact hq.symm
          · exact (hoff j (by rintro ⟨i, hi⟩; exact hj hi.symm)).symm
        simp [hq]
      · rw [ite_eq_right hoff, zero_mul]
  simp_rw [hterm]
  simp

private theorem eval_single_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.PlacedGate.eval ⟨2, Cslib.Quantum.Gate.cnot, pairWire c t h⟩ ψ).ofLp =
      (Gate.cnot c t h).act ψ.ofLp := by
  funext y
  have hket (x : Fin n → Bool) :
      Cslib.Quantum.PlacedGate.eval ⟨2, Cslib.Quantum.Gate.cnot, pairWire c t h⟩
        (Cslib.Quantum.ket x) = Cslib.Quantum.ket (flipTargets c {t} x) := by
    dsimp only [Cslib.Quantum.Gate.cnot, Cslib.Quantum.Gate.ofInvolutive]
    rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
    congr 1
    apply (Cslib.Quantum.splitEquiv (pairWire c t h)).injective
    rw [Equiv.apply_symm_apply]
    ext
    · rename_i i
      fin_cases i
      · simp [Cslib.Quantum.splitEquiv_apply_fst, Function.Involutive.toPerm,
          flipTargets, h]
      · simp [Cslib.Quantum.splitEquiv_apply_fst, Function.Involutive.toPerm,
          flipTargets]
    · rename_i j
      have hjt : j.1 ≠ t := fun h1 => j.2 ⟨1, h1.symm⟩
      simp [Cslib.Quantum.splitEquiv_apply_snd, flipTargets, hjt]
  exact Cslib.Quantum.PlacedGate.eval_apply_of_involutive
    ⟨2, Cslib.Quantum.Gate.cnot, pairWire c t h⟩
    (flipTargets_twice c {t} (by simpa using h)) hket ψ y

private theorem eval_fanout_list {n : ℕ} (c : Fin n) :
    ∀ (ts : List (Fin n)), ts.Nodup → ∀ (hc : ∀ t ∈ ts, c ≠ t) (ψ : Cslib.Quantum.Qubits n),
      (Cslib.Quantum.Circuit.eval
        (ts.pmap (fun t ht => Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c t ht)) hc) ψ).ofLp =
        fun x => ψ.ofLp (flipTargets c ts.toFinset x)
  | [], _, _, ψ => by
      funext x
      simp only [List.pmap_nil, Cslib.Quantum.Circuit.eval_nil, List.toFinset_nil]
      apply congrArg ψ.ofLp; funext j; simp [flipTargets]
  | t :: ts, hnd, hc, ψ => by
      rw [List.nodup_cons] at hnd
      have hne : c ≠ t := hc t (by simp)
      have hc' : ∀ u ∈ ts, c ≠ u := fun u hu => hc u (by simp [hu])
      have hpmap :
          (t :: ts).pmap (fun u hu => Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c u hu)) hc =
            Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c t hne) ::
              ts.pmap (fun u hu => Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c u hu)) hc' := rfl
      rw [hpmap, Cslib.Quantum.Circuit.eval_cons, eval_fanout_list c ts hnd.2 hc',
        eval_single_cnot c t hne]
      funext x
      simp only [Gate.act]
      apply congrArg ψ.ofLp
      funext j
      by_cases hjt : j = t
      · subst hjt
        have hnot : j ∉ ts.toFinset := by simpa using hnd.1
        have hnotc : c ∉ ts.toFinset := by
          simp only [List.mem_toFinset]
          intro hcm; exact hc' c hcm rfl
        simp [flipTargets, hnot, hnotc]
      · simp [flipTargets, hjt]

/-- Exact gate-level semantic agreement between `DepthReduction.Circuit.Gate.act` and
`Cslib.Quantum.Circuit.eval ∘ gateToCslib`. -/
theorem eval_gateToCslib {n : ℕ} (g : Gate (Fin n)) (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.Circuit.eval (gateToCslib g) ψ).ofLp = g.act ψ.ofLp := by
  cases g with
  | H q =>
      simp only [gateToCslib, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      exact eval_single_hadamard q ψ
  | S q =>
      simp only [gateToCslib, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      exact eval_single_diag q phaseS Complex.I phaseS_apply ψ
  | T q =>
      simp only [gateToCslib, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      rw [eval_single_diag q Cslib.Quantum.Gate.phaseT _ Cslib.Quantum.Gate.phaseT_apply ψ]
      funext x; simp [Gate.act, eighthRoot_eq_exp]
  | cnot c t h =>
      simp only [gateToCslib, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      exact eval_single_cnot c t h ψ
  | fanout c qs hc =>
      dsimp only [gateToCslib]
      have hhc : ∀ t ∈ qs.toList, c ≠ t := fun t ht h => hc (h ▸ Finset.mem_toList.mp ht)
      have h1 := eval_fanout_list c qs.toList qs.nodup_toList hhc ψ
      have hpmap :
          qs.toList.pmap
            (fun t (ht : t ∈ qs) =>
              Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot
                (pairWire c t (fun h => hc (h ▸ ht))))
            (fun _ ht => Finset.mem_toList.mp ht) =
          qs.toList.pmap
            (fun t ht => Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c t ht))
            hhc := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [pairWire]
      rw [hpmap, h1]
      funext x
      simp [Gate.act]

private theorem eval_gates_flatMap {n : ℕ} (gs : List (Gate (Fin n)))
    (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.Circuit.eval (gs.flatMap gateToCslib) ψ).ofLp =
      gs.foldl (fun v g => g.act v) ψ.ofLp := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
      rw [List.flatMap_cons, Cslib.Quantum.Circuit.eval_append, List.foldl_cons, ih,
        eval_gateToCslib]

/-- Exact program-level semantic agreement between `DepthReduction.Circuit.run` and
`Cslib.Quantum.Circuit.eval ∘ programToCslib`. -/
theorem eval_programToCslib {n : ℕ} (p : Program (Fin n)) (ψ : Cslib.Quantum.Qubits n) :
    (Cslib.Quantum.Circuit.eval (programToCslib p) ψ).ofLp = run p ψ.ofLp := by
  unfold programToCslib run
  induction p generalizing ψ with
  | nil => simp
  | cons l ls ih =>
      rw [List.flatMap_cons, Cslib.Quantum.Circuit.eval_append, List.foldl_cons, ih]
      exact congrArg (List.foldl (fun state layer => layer.gates.foldl (fun v g => g.act v) state) · ls)
        (eval_gates_flatMap l.gates ψ)

/-! ## Section 3: Reverse bridge from layered `Cslib.Quantum` Clifford+T circuits -/

/-- The standard Clifford+T gate set `{H, S, T, CNOT}` expressed in `Cslib.Quantum.Gate`. -/
noncomputable def cliffordTBasis : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨1, Cslib.Quantum.Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨1, Cslib.Quantum.Gate.phaseT⟩,
    ⟨2, Cslib.Quantum.Gate.cnot⟩}

/-- Support wire set of a `Cslib.Quantum.PlacedGate n`. -/
def placedGateSupport {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- A layered Clifford+T circuit stated purely in `Cslib.Quantum`: each layer consists of
pairwise disjoint-support `Cslib.Quantum.PlacedGate n`s from `cliffordTBasis`. -/
structure CslibLayeredCliffordT (n : ℕ) where
  layers : List (Cslib.Quantum.Circuit n)
  over_basis : ∀ l ∈ layers, l.IsOver cliffordTBasis
  disjoint : ∀ l ∈ layers, l.Pairwise (fun g h => Disjoint (placedGateSupport g) (placedGateSupport h))

/-- Flattened `Cslib.Quantum.Circuit n` of a layered Clifford+T circuit. -/
def CslibLayeredCliffordT.toCircuit {n : ℕ} (L : CslibLayeredCliffordT n) :
    Cslib.Quantum.Circuit n :=
  L.layers.flatten

/-- Depth (number of parallel layers) of a layered Clifford+T circuit. -/
def CslibLayeredCliffordT.depth {n : ℕ} (L : CslibLayeredCliffordT n) : ℕ :=
  L.layers.length

private theorem ofCslibCliffordTGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n)
    (hg : ⟨g.arity, g.gate⟩ ∈ cliffordTBasis) :
    ∃ g' : Gate (Fin n), Seed.ordinary g' ∧ g'.support = placedGateSupport g ∧
      ∀ ψ : Cslib.Quantum.Qubits n, g'.act ψ.ofLp = (g.eval ψ).ofLp := by
  rcases g with ⟨k, U, w⟩
  simp only [cliffordTBasis, Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.inj_iff] at hg
  rcases hg with ⟨rfl, hU⟩ | ⟨rfl, hU⟩ | ⟨rfl, hU⟩ | ⟨rfl, hU⟩
  · cases eq_of_heq hU
    refine ⟨Gate.H (w 0), trivial, ?_, fun ψ => ?_⟩
    · ext j; simp [Gate.support, placedGateSupport]
    · have hw : w = singleWire (w 0) := by ext i; rw [Fin.eq_zero i]; rfl
      conv_rhs => rw [hw]
      exact (eval_single_hadamard (w 0) ψ).symm
  · cases eq_of_heq hU
    refine ⟨Gate.S (w 0), trivial, ?_, fun ψ => ?_⟩
    · ext j; simp [Gate.support, placedGateSupport]
    · have hw : w = singleWire (w 0) := by ext i; rw [Fin.eq_zero i]; rfl
      conv_rhs => rw [hw]
      exact (eval_single_diag (w 0) phaseS Complex.I phaseS_apply ψ).symm
  · cases eq_of_heq hU
    refine ⟨Gate.T (w 0), trivial, ?_, fun ψ => ?_⟩
    · ext j; simp [Gate.support, placedGateSupport]
    · have hw : w = singleWire (w 0) := by ext i; rw [Fin.eq_zero i]; rfl
      conv_rhs => rw [hw]
      rw [eval_single_diag (w 0) Cslib.Quantum.Gate.phaseT _ Cslib.Quantum.Gate.phaseT_apply ψ]
      funext x; simp [Gate.act, eighthRoot_eq_exp]
  · cases eq_of_heq hU
    have hne : w 0 ≠ w 1 := fun h => by
      have := w.injective h; exact absurd this (by decide)
    refine ⟨Gate.cnot (w 0) (w 1) hne, trivial, ?_, fun ψ => ?_⟩
    · ext j; simp [Gate.support, placedGateSupport, Fin.exists_fin_two, eq_comm]
    · have hw : w = pairWire (w 0) (w 1) hne := by
        ext i; fin_cases i <;> rfl
      conv_rhs => rw [hw]
      exact (eval_single_cnot (w 0) (w 1) hne ψ).symm

private theorem ofCslibLayer {n : ℕ} (l : Cslib.Quantum.Circuit n)
    (hl : l.IsOver cliffordTBasis)
    (hdisj : l.Pairwise (fun g h => Disjoint (placedGateSupport g) (placedGateSupport h))) :
    ∃ l' : Layer (Fin n), (∀ g ∈ l'.gates, Seed.ordinary g) ∧
      ∀ ψ : Cslib.Quantum.Qubits n,
        l'.gates.foldl (fun v g => g.act v) ψ.ofLp = (Cslib.Quantum.Circuit.eval l ψ).ofLp := by
  have hrec : ∀ (gs : Cslib.Quantum.Circuit n),
      gs.IsOver cliffordTBasis →
      gs.Pairwise (fun g h => Disjoint (placedGateSupport g) (placedGateSupport h)) →
      ∃ gs' : List (Gate (Fin n)),
        (∀ g ∈ gs', Seed.ordinary g) ∧
        gs'.Pairwise (fun g h => Disjoint g.support h.support) ∧
        (∀ g' ∈ gs', ∃ g ∈ gs, g'.support = placedGateSupport g) ∧
        (∀ ψ : Cslib.Quantum.Qubits n,
          gs'.foldl (fun v g => g.act v) ψ.ofLp = (Cslib.Quantum.Circuit.eval gs ψ).ofLp) := by
    intro gs
    induction gs with
    | nil =>
        intro _ _
        exact ⟨[], by simp, .nil, by simp, fun ψ => by simp⟩
    | cons g rest ih =>
        intro hover hpw
        rw [List.pairwise_cons] at hpw
        obtain ⟨g', hord, hsupp, hact⟩ := ofCslibCliffordTGate g (hover g (by simp))
        obtain ⟨rest', hord_r, hpw_r, hmem_r, hact_r⟩ :=
          ih (fun x hx => hover x (by simp [hx])) hpw.2
        refine ⟨g' :: rest', ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hord
          · exact hord_r x hx
        · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw_r⟩
          obtain ⟨gx, hgx, hxs⟩ := hmem_r x hx
          rw [hsupp, hxs]
          exact hpw.1 gx hgx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨g, by simp, hsupp⟩
          · obtain ⟨gx, hgx, hxs⟩ := hmem_r x hx
            exact ⟨gx, by simp [hgx], hxs⟩
        · intro ψ
          rw [List.foldl_cons, Cslib.Quantum.Circuit.eval_cons, hact ψ]
          exact hact_r (g.eval ψ)
  obtain ⟨gs', hord, hpw, _, hact⟩ := hrec l hl hdisj
  exact ⟨⟨gs', hpw⟩, hord, hact⟩

/-- Every layered Clifford+T circuit in `Cslib.Quantum` converts to an ordinary
`DepthReduction.Circuit.Program (Fin n)` of the same depth and exact same unitary action. -/
theorem ofCslibLayeredCliffordT {n : ℕ} (L : CslibLayeredCliffordT n) :
    ∃ p : Program (Fin n),
      (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) ∧
      p.length = L.depth ∧
      ∀ ψ : Cslib.Quantum.Qubits n,
        run p ψ.ofLp = (Cslib.Quantum.Circuit.eval L.toCircuit ψ).ofLp := by
  have hrec : ∀ (ls : List (Cslib.Quantum.Circuit n)),
      (∀ l ∈ ls, l.IsOver cliffordTBasis) →
      (∀ l ∈ ls, l.Pairwise (fun g h => Disjoint (placedGateSupport g) (placedGateSupport h))) →
      ∃ p : Program (Fin n),
        (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) ∧
        p.length = ls.length ∧
        ∀ ψ : Cslib.Quantum.Qubits n,
          run p ψ.ofLp = (Cslib.Quantum.Circuit.eval ls.flatten ψ).ofLp := by
    intro ls
    induction ls with
    | nil =>
        intro _ _
        exact ⟨[], by simp, rfl, fun ψ => by simp [run]⟩
    | cons l rest ih =>
        intro hover hdisj
        obtain ⟨l', hord, hact⟩ :=
          ofCslibLayer l (hover l (by simp)) (hdisj l (by simp))
        obtain ⟨p', hord_p, hlen_p, hact_p⟩ :=
          ih (fun x hx => hover x (by simp [hx])) (fun x hx => hdisj x (by simp [hx]))
        refine ⟨l' :: p', ?_, by simp [hlen_p], fun ψ => ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hord
          · exact hord_p x hx
        · change run p' (l'.gates.foldl (fun v g => g.act v) ψ.ofLp) = _
          rw [hact ψ, hact_p, List.flatten_cons, Cslib.Quantum.Circuit.eval_append]
  exact hrec L.layers L.over_basis L.disjoint

/-! ## Section 4: Transporting `Paper.implementsWithin` to `CslibClean` on `Cslib.Quantum.Qubits` -/

/-- Running a renamed program on a relabeled ket equals relabeling the output ket. -/
theorem run_rename_equiv {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (p : Program A) (ψ : Ket A) :
    run (p.map (Layer.rename e.toEmbedding)) (relabel e ψ) = relabel e (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
      change run (ls.map (Layer.rename e.toEmbedding))
        (sweep (l.gates.map (Gate.rename e.toEmbedding)) (relabel e ψ)) = _
      rw [rename_sweep, ih]
      rfl

/-- Reindex a clean `DepthReduction` implementation on `Fin n ⊕ R.Wire` to `Fin (n + card R.Wire)`
and certify `CslibClean` directly for `programToCslib`. -/
theorem cslibClean_of_implementsWithin {n D W : ℕ} {p : Program (Fin n)}
    {U : Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n}
    (hpU : ∀ ψ : Cslib.Quantum.Qubits n, run p ψ.ofLp = (U ψ).ofLp)
    (himp : Paper.implementsWithin p D W) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CslibClean n a (programToCslib q) U ∧
      depth q ≤ D ∧
      n + a ≤ W := by
  obtain ⟨R, c, ⟨ζ, hζ, hclean⟩, hdep, hwidth⟩ := himp
  let a := Fintype.card R.Wire
  let e : (Fin n ⊕ R.Wire) ≃ Fin (n + a) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin R.Wire)).trans finSumFinEquiv
  let q : Program (Fin (n + a)) := c.map (Layer.rename e.toEmbedding)
  have hrelabel_gen (χ : Cslib.Quantum.Qubits n) :
      (cleanEmbed n a χ).ofLp = relabel e (cleanInput χ.ofLp) := by
    funext x
    simp only [cleanEmbed, relabel, cleanInput, Function.comp_apply]
    have hiff : (∀ j : Fin a, x (Fin.natAdd n j) = false) ↔
        (∀ w : R.Wire, x (e (.inr w)) = false) := by
      constructor
      · intro h w
        have he : e (.inr w) = Fin.natAdd n (Fintype.equivFin R.Wire w) := by
          simp [e, finSumFinEquiv_apply_right]
        rw [he]; exact h _
      · intro h j
        have h1 := h ((Fintype.equivFin R.Wire).symm j)
        have he : e (.inr ((Fintype.equivFin R.Wire).symm j)) = Fin.natAdd n j := by
          simp [e, finSumFinEquiv_apply_right]
        rwa [he] at h1
    by_cases hc : ∀ j : Fin a, x (Fin.natAdd n j) = false
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      apply congrArg χ.ofLp; funext i
      have he : e (.inl i) = Fin.castAdd a i := by
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
          finSumFinEquiv_apply_left]
        rfl
      simp only [Function.comp_apply, he]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
  refine ⟨a, q, ⟨ζ, hζ, fun ψ => ?_⟩, by simpa [q, depth] using hdep, ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [eval_programToCslib, hrelabel_gen ψ, run_rename_equiv, hclean ψ.ofLp, hpU ψ]
    funext x
    rw [WithLp.ofLp_smul, Pi.smul_apply, hrelabel_gen (U ψ)]
    rfl
  · simpa [a, Fintype.card_sum, Fintype.card_fin] using hwidth

/-! ## Section 5: Headline `Cslib.Quantum` Depth-Reduction Theorems -/

/-- **`Manuscript.main` (ordinary clause) over `Cslib.Quantum`**:
every depth-`D` layered Clifford+T circuit `L` over `{hadamard, phaseS, phaseT, cnot}` in
`Cslib.Quantum` has an exact clean constant-depth (`≤ Manuscript.depthBound`) fanout
implementation whose `programToCslib` realizes `L.toCircuit.eval` on `Cslib.Quantum.Qubits`
with width `poly(n, D) · 2^(O((D+1)²))`. -/
theorem manuscript_main_cslib {n : ℕ} (L : CslibLayeredCliffordT n) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CslibClean n a (programToCslib q) (Cslib.Quantum.Circuit.eval L.toCircuit) ∧
      depth q ≤ Manuscript.depthBound ∧
      n + a ≤ Manuscript.Assembly.ordinaryPolynomial n L.depth *
        2 ^ (Manuscript.Assembly.ordinaryExponent * (L.depth + 1) ^ 2) := by
  obtain ⟨p, hord, hlen, hact⟩ := ofCslibLayeredCliffordT L
  have himp := Manuscript.main.1 n p hord
  rw [hlen] at himp
  exact cslibClean_of_implementsWithin hact himp

/-- **`Efficient.direct_144_envelopes` (ordinary clause) over `Cslib.Quantum`**:
clean fanout depth `≤ min L.depth 144` directly on `Cslib.Quantum.Circuit.eval`. -/
theorem direct_144_cslib {n : ℕ} (L : CslibLayeredCliffordT n) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CslibClean n a (programToCslib q) (Cslib.Quantum.Circuit.eval L.toCircuit) ∧
      depth q ≤ min L.depth 144 ∧
      n + a ≤ Efficient.poly144 n L.depth * 2 ^ (Efficient.exp144 * (L.depth + 1) ^ 2) := by
  obtain ⟨p, hord, hlen, hact⟩ := ofCslibLayeredCliffordT L
  have himp := Efficient.direct_144_envelopes.1 n p hord
  rw [hlen] at himp
  exact cslibClean_of_implementsWithin hact himp

/-- **`Efficient.direct_99_envelopes` (ordinary clause) over `Cslib.Quantum`**:
clean fanout depth `≤ min L.depth 99` directly on `Cslib.Quantum.Circuit.eval` with
closed-form `poly(n, D) · 2^(O((D+1)²))` width. -/
theorem direct_99_cslib {n : ℕ} (L : CslibLayeredCliffordT n) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CslibClean n a (programToCslib q) (Cslib.Quantum.Circuit.eval L.toCircuit) ∧
      depth q ≤ min L.depth 99 ∧
      n + a ≤ Efficient.poly99Const * ((n + 1) * (L.depth + 1)) ^ Efficient.poly99Exp *
        2 ^ (Efficient.ordExp99 * (L.depth + 1) ^ 2) := by
  obtain ⟨p, hord, hlen, hact⟩ := ofCslibLayeredCliffordT L
  have himp := Efficient.direct_99_envelopes.1 n p hord
  rw [hlen] at himp
  exact cslibClean_of_implementsWithin hact himp

/-! ## Section 6: Reversible XOR-Oracle Unitaries & General Clean Transport -/

/-- Action of `Cslib.Quantum.Gate.ofInvolutive` on amplitudes. -/
theorem unitaryEquiv_ofInvolutive_apply {k : ℕ} (g : (Fin k → Bool) → (Fin k → Bool))
    (hg : Function.Involutive g) (ψ : Cslib.Quantum.Qubits k) :
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.Gate.ofInvolutive g hg) ψ).ofLp =
      fun y => ψ.ofLp (g y) := by
  funext y
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.Gate.ofInvolutive, Cslib.Quantum.Gate.ofPerm_apply,
    Function.Involutive.toPerm, Equiv.coe_fn_mk]
  have hiff (x : Fin k → Bool) : y = g x ↔ x = g y :=
    ⟨fun h => by rw [h, hg x], fun h => by rw [h, hg y]⟩
  simp [hiff]

/-- Multi-bit classical XOR oracle map `|x, y⟩ ↦ |x, y ⊕ f(x)⟩` on `Fin (r + n) → Bool`. -/
def xorOracleMultiMap {r n : ℕ} (f : (Fin r → Bool) → (Fin n → Bool))
    (z : Fin (r + n) → Bool) : Fin (r + n) → Bool :=
  fun q =>
    match finSumFinEquiv.symm q with
    | .inl i => z (Fin.castAdd n i)
    | .inr j => xor (z (Fin.natAdd r j)) (f (fun i => z (Fin.castAdd n i)) j)

theorem xorOracleMultiMap_involutive {r n : ℕ} (f : (Fin r → Bool) → (Fin n → Bool)) :
    Function.Involutive (xorOracleMultiMap f) := by
  intro z
  funext q
  dsimp only [xorOracleMultiMap]
  have hleft : (fun i : Fin r =>
      match finSumFinEquiv.symm (Fin.castAdd n i) with
      | .inl i' => z (Fin.castAdd n i')
      | .inr j => xor (z (Fin.natAdd r j)) (f (fun i' => z (Fin.castAdd n i')) j)) =
      fun i : Fin r => z (Fin.castAdd n i) := by
    funext i
    have hsym : finSumFinEquiv.symm (Fin.castAdd n i) = .inl i := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left]
    rw [hsym]
  cases hq : finSumFinEquiv.symm q with
  | inl i =>
    dsimp only
    have hq' : q = Fin.castAdd n i := by
      have := congrArg finSumFinEquiv hq
      simpa [finSumFinEquiv_apply_left] using this
    have hsym : finSumFinEquiv.symm (Fin.castAdd n i) = .inl i := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
    rw [hsym, hq']
  | inr j =>
    dsimp only
    have hq' : q = Fin.natAdd r j := by
      have := congrArg finSumFinEquiv hq
      simpa [finSumFinEquiv_apply_right] using this
    have hsym : finSumFinEquiv.symm (Fin.natAdd r j) = .inr j := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
    rw [hleft, hsym, hq']
    dsimp only
    cases z (Fin.natAdd r j) <;> cases f (fun i => z (Fin.castAdd n i)) j <;> rfl

/-- Multi-bit quantum XOR oracle unitary `|x, y⟩ ↦ |x, y ⊕ f(x)⟩` on `Cslib.Quantum.Qubits (r + n)`. -/
noncomputable def xorOracleMultiUnitary {r n : ℕ} (f : (Fin r → Bool) → (Fin n → Bool)) :
    Cslib.Quantum.Qubits (r + n) ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (r + n) :=
  Cslib.Quantum.unitaryEquiv
    (Cslib.Quantum.Gate.ofInvolutive (xorOracleMultiMap f) (xorOracleMultiMap_involutive f))

/-- Single-bit quantum XOR oracle unitary `|x, y⟩ ↦ |x, y ⊕ f(x)⟩` on `Cslib.Quantum.Qubits (n + 1)`. -/
noncomputable def xorOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Cslib.Quantum.Qubits (n + 1) ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (n + 1) :=
  xorOracleMultiUnitary (fun x (_ : Fin 1) => f x)

/-- Transport any `DepthReduction.Clean` circuit implementing `T` on logical wires `L` across a
logical wire equivalence `eL : L ≃ Fin k` to a `CslibClean` certificate on `Cslib.Quantum.Qubits`. -/
theorem cslibClean_of_clean_equiv {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}
    (eL : L ≃ Fin k) {R : Paper.Composition.Register} {c : Program (L ⊕ R.Wire)}
    {T : Ket L → Ket L} {U : Cslib.Quantum.Qubits k ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits k}
    (hclean : Clean c T)
    (hTU : ∀ ψ : Cslib.Quantum.Qubits k, relabel eL (T (relabel eL.symm ψ.ofLp)) = (U ψ).ofLp) :
    let a := Fintype.card R.Wire
    let e : (L ⊕ R.Wire) ≃ Fin (k + a) :=
      (Equiv.sumCongr eL (Fintype.equivFin R.Wire)).trans finSumFinEquiv
    CslibClean k a (programToCslib (c.map (Layer.rename e.toEmbedding))) U := by
  obtain ⟨ζ, hζ, hc⟩ := hclean
  intro a e
  have hrelabel_gen (χ : Cslib.Quantum.Qubits k) :
      (cleanEmbed k a χ).ofLp = relabel e (cleanInput (relabel eL.symm χ.ofLp)) := by
    funext x
    simp only [cleanEmbed, relabel, cleanInput, Function.comp_apply]
    have hiff : (∀ j : Fin a, x (Fin.natAdd k j) = false) ↔
        (∀ w : R.Wire, x (e (.inr w)) = false) := by
      constructor
      · intro h w
        have he : e (.inr w) = Fin.natAdd k (Fintype.equivFin R.Wire w) := by
          simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_right]
        rw [he]; exact h _
      · intro h j
        have h1 := h ((Fintype.equivFin R.Wire).symm j)
        have he : e (.inr ((Fintype.equivFin R.Wire).symm j)) = Fin.natAdd k j := by
          simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
            Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        rwa [he] at h1
    by_cases hanc : ∀ j : Fin a, x (Fin.natAdd k j) = false
    · rw [ite_eq_left hanc, ite_eq_left (hiff.mp hanc)]
      apply congrArg χ.ofLp; funext i
      have he : e (.inl (eL.symm i)) = Fin.castAdd a i := by
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
        rfl
      simp only [Function.comp_apply, he]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc (hiff.mpr h))]
  refine ⟨ζ, hζ, fun ψ => ?_⟩
  apply WithLp.ofLp_injective 2
  rw [eval_programToCslib, hrelabel_gen ψ, run_rename_equiv, hc (relabel eL.symm ψ.ofLp)]
  funext x
  rw [WithLp.ofLp_smul, Pi.smul_apply]
  have hT : T (relabel eL.symm ψ.ofLp) = relabel eL.symm (U ψ).ofLp := by
    rw [← hTU ψ]
    funext w
    simp only [relabel]
    apply congrArg (T (relabel eL.symm ψ.ofLp))
    funext l
    simp
  rw [hT, hrelabel_gen (U ψ)]
  rfl

end DepthReductionCslib
