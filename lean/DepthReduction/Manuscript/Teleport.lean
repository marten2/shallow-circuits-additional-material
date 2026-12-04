module

public import DepthReduction.LayeredToffoli
public import DepthReduction.NativeChoi
public import DepthReduction.Spectator
public import DepthReduction.Teleportation

/-! # Gate teleportation and the shared ports (lem:gate-teleport, lem:shared-port)

Formalization of `lem:gate-teleport` (teleportation.tex, sec:flatten) and of
`lem:shared-port` together with the `X`-basis erasure rule of
`sec:shared-port` (counting.tex), as exact branch identities on unnormalised
amplitude functions, with an arbitrary spectator register throughout.

Conventions.

* A ket on wires `W` is an amplitude function `Ket W = (W → Bool) → ℂ`.
  Projecting a coherent measurement onto an outcome means reading the
  amplitude at the record values left on the record wires.
* The single-wire statements of `lem:shared-port` are written in *kernel
  form*: a state of one live wire entangled with an arbitrary spectator is a
  map `ψ : Bool → V` (`ψ x` is the spectator component of `|x⟩`), where `V`
  is any complex vector space, for instance `V = Ket S`. A bra on two wires
  is contracted coefficientwise; Bell bras have real coefficients, so no
  complex conjugation is involved.
* The Bell bra is `Teleportation.bra α β x a = ⟨Φ_{αβ}|x,a⟩
  = 2^{-1/2} (-1)^{βx} [a = x ⊕ α]` (`bra_eq`), exactly as in
  `lem:shared-port`.
* `X^α Z^β ψ` means `Z^β` first, then `X^α`.

Main results.

* `gate_teleport` (lem:gate-teleport): for any native program `U` on `k`
  wires and any input entangled with a spectator register, the branch of the
  coherent Bell measurement with outcome `P = X^μ Z^ν` is exactly
  `2^{-k} (U ⊗ I) (P ⊗ I) Ψ`.
* `shared_port_bell` (lem:shared-port(a)) and `shared_port_hop`
  (lem:shared-port(b)) in kernel form.
* `omegaPrep_act`: the native program `omegaPrep` prepares `Ω` on fresh
  wires (`|+⟩_{B1}|+⟩_{post}|0⟩_{pre}`, then CNOT `B1 → pre`, then the hop
  `CZ`, compiled as `czLayers`); `bellPrep_act` likewise for `|Φ⟩`.
* `bellMeasure_branch`: the coherent Bell measurement (CNOT then H, as in
  sec:plan) produces the bras `⟨Φ_{αβ}|`, for arbitrary other wires;
  `eraseLayer_branch`: `H` then readout produces `⟨e_X|`.
* `braContract_linear`, `fanCopy_xOp`: the closing remarks of
  `lem:shared-port` (operations on the work wires commute with the Bell
  projection; fanout copies inherit the `X` flip).
* `bell_teleport_register`: `lem:gate-teleport` with `U = I`.
* `erase_hop`, `erase_xPre`, `erase_zPre`, `xBra_z`: the `X`-basis erasure
  rule of `sec:shared-port`.
* `hop_circuit` and `hop_erase_circuit`: end-to-end native circuits with a
  spectator realizing lem:shared-port(b) and the erasure rule; `bell_circuit`
  realizes lem:shared-port(a).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Teleport

open DepthReduction.Circuit
open DepthReduction.Slots (scale phase scale_sq)

/-! ## Single-wire operators in kernel form -/

section Kernel

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `X^α` on one wire. -/
def xOp (α : Bool) (ψ : Bool → V) : Bool → V := fun w => ψ (xor w α)

/-- `Z^β` on one wire. -/
noncomputable def zOp (β : Bool) (ψ : Bool → V) : Bool → V := fun w => phase (β && w) • ψ w

/-- The Hadamard on one wire, `(Hψ)(b) = 2^{-1/2} Σ_x (-1)^{xb} ψ(x)`. -/
noncomputable def hadamard (ψ : Bool → V) : Bool → V :=
  fun b => scale • ∑ x : Bool, phase (x && b) • ψ x

/-- The Bell bra of `lem:shared-port`:
`⟨Φ_{αβ}|x,a⟩ = 2^{-1/2} (-1)^{βx} [a = x ⊕ α]`. -/
theorem bra_eq (α β x a : Bool) :
    Teleportation.bra α β x a = if a = xor x α then scale * phase (β && x) else 0 := by
  cases α <;> cases β <;> cases x <;> cases a <;> simp [Teleportation.bra]

/-- The Bell pair `|Φ⟩ = 2^{-1/2} Σ_a |a⟩_B |a⟩_W`. -/
noncomputable def bellPair (a w : Bool) : ℂ := if a = w then scale else 0

/-- The state `|ψ⟩_x |Φ⟩_{B,W}` as a kernel in `(x, B, W)`. -/
noncomputable def bellIn (ψ : Bool → V) (x a w : Bool) : V := bellPair a w • ψ x

/-- Contract `⟨Φ_{αβ}|_{x,B}` with a kernel in `(x, B, rest)`. -/
noncomputable def braContract {R : Type*} (α β : Bool) (Θ : Bool → Bool → R → V) : R → V :=
  fun r => ∑ x : Bool, ∑ a : Bool, Teleportation.bra α β x a • Θ x a r

/-- **lem:shared-port(a)** (Bell teleportation of `Y_0`, `Y_2`):
`⟨Φ_{αβ}|_{x,B} |ψ⟩_x |Φ⟩_{B,W} = ½ X_W^α Z_W^β |ψ⟩_W`, for an arbitrary
spectator (`V`). -/
theorem shared_port_bell (α β : Bool) (ψ : Bool → V) :
    braContract α β (bellIn ψ) = (1 / 2 : ℂ) • xOp α (zOp β ψ) := by
  funext w
  have h2 : scale * scale = 1 / 2 := scale_sq
  cases α <;> cases β <;> cases w <;>
    simp [braContract, bellIn, bellPair, xOp, zOp, Teleportation.bra, phase, smul_smul, h2]

/-- The final clause of `lem:shared-port`: any operation `L` on the work
wires (a linear map on the remaining kernel variables) commutes with the
Bell projection on `(x, B)`. -/
theorem braContract_linear {R R' : Type*} (α β : Bool) (L : (R → V) →ₗ[ℂ] (R' → V))
    (Θ : Bool → Bool → R → V) :
    braContract α β (fun x a => L (Θ x a)) = L (braContract α β Θ) := by
  have h : braContract α β Θ = ∑ x : Bool, ∑ a : Bool, Teleportation.bra α β x a • Θ x a := by
    funext r; simp [braContract, Finset.sum_apply]
  rw [h]
  funext r
  simp [braContract, map_smul]

/-- Fanning out a computational-basis copy of a work wire: `|w⟩ ↦ |w⟩|w⟩`. -/
noncomputable def fanCopy (φ : Bool → V) : Bool → Bool → V := fun w c => if c = w then φ w else 0

omit [Module ℂ V] in
/-- The final clause of `lem:shared-port`: a fanout copy of a flipped work
wire is the flipped copy, each copy carrying the same `X^α`. -/
theorem fanCopy_xOp (α : Bool) (φ : Bool → V) :
    fanCopy (xOp α φ) = fun w c => fanCopy φ (xor w α) (xor c α) := by
  funext w c
  cases α <;> cases w <;> cases c <;> simp [fanCopy, xOp]

/-! ### The hop: `Ω` and the copy isometry `V` -/

/-- The coefficients of `|Ω⟩ = ½ Σ_{a,b} (-1)^{ab} |a⟩_{B1} |b⟩_{post} |a⟩_{pre}`,
as a function of `(B1, post, pre)`. -/
noncomputable def omega (a b c : Bool) : ℂ := if c = a then (1 / 2 : ℂ) * phase (a && b) else 0

/-- The state `|ψ⟩_x |Ω⟩` as a kernel in `(x, B1, post, pre)`. -/
noncomputable def hopIn (ψ : Bool → V) (x a b c : Bool) : V := omega a b c • ψ x

/-- The isometry `V|x⟩ = 2^{-1/2} Σ_b (-1)^{xb} |b⟩_{post} |x⟩_{pre}`, as a
two-wire kernel in `(post, pre)`. -/
noncomputable def hopIso (ψ : Bool → V) (b c : Bool) : V := (scale * phase (c && b)) • ψ c

/-- `X^α` on `W_1^{pre}`. -/
def xPre (α : Bool) (Φ : Bool → Bool → V) : Bool → Bool → V := fun b c => Φ b (xor c α)

/-- `X^β` on `W_1^{post}`. -/
def xPost (β : Bool) (Φ : Bool → Bool → V) : Bool → Bool → V := fun b c => Φ (xor b β) c

/-- `Z^α` on `W_1^{post}`. -/
noncomputable def zPost (α : Bool) (Φ : Bool → Bool → V) : Bool → Bool → V :=
  fun b c => phase (α && b) • Φ b c

/-- `Z^m` on `W_1^{pre}`. -/
noncomputable def zPre (m : Bool) (Φ : Bool → Bool → V) : Bool → Bool → V :=
  fun b c => phase (m && c) • Φ b c

/-- `V` copies the live value onto `W_1^{pre}` and applies the Hadamard onto
`W_1^{post}`. -/
theorem hopIso_eq (ψ : Bool → V) (b c : Bool) :
    hopIso ψ b c = scale • phase (c && b) • ψ c := by
  simp [hopIso, smul_smul]

/-- The branch `⟨Φ_{αβ}|_{x,B1} |ψ⟩_x |Ω⟩`, a kernel in `(post, pre)`. -/
noncomputable def hopBranch (α β : Bool) (ψ : Bool → V) (b c : Bool) : V :=
  ∑ x : Bool, ∑ a : Bool, Teleportation.bra α β x a • hopIn ψ x a b c

/-- **lem:shared-port(b)** (gate teleportation through the hop, `Y_1`):
`⟨Φ_{αβ}|_{x,B1} |ψ⟩_x |Ω⟩ = (-1)^{αβ}/2 · (X_{post}^β Z_{post}^α ⊗ X_{pre}^α) V|ψ⟩`,
for an arbitrary spectator (`V`). Both sides are kernels in `(post, pre)`. -/
theorem shared_port_hop (α β : Bool) (ψ : Bool → V) :
    hopBranch α β ψ = (phase (α && β) * (1 / 2 : ℂ)) • xPost β (zPost α (xPre α (hopIso ψ))) := by
  funext b c
  cases α <;> cases β <;> cases b <;> cases c <;>
    simp [hopBranch, hopIn, omega, hopIso, xPost, zPost, xPre, Teleportation.bra, phase, smul_smul] <;>
    ring_nf

/-! ### The `X`-basis erasure of `W_1^{pre}` -/

/-- `⟨e_X|c⟩ = ⟨e|H|c⟩ = 2^{-1/2} (-1)^{ec}`. -/
noncomputable def xBra (e c : Bool) : ℂ := scale * phase (e && c)

/-- Project `W_1^{pre}` (the second variable) onto `⟨e_X|`. -/
noncomputable def erasePre (e : Bool) (Φ : Bool → Bool → V) : Bool → V :=
  fun b => ∑ c : Bool, xBra e c • Φ b c

/-- `H Z^e = X^e H`. -/
theorem hadamard_zOp (e : Bool) (ψ : Bool → V) : hadamard (zOp e ψ) = xOp e (hadamard ψ) := by
  funext b
  cases e <;> cases b <;> simp [hadamard, zOp, xOp, phase]

/-- **Erasure rule (sec:shared-port).** Projecting `W_1^{pre}` of `V|ψ⟩`
onto `⟨e_X|` multiplies `|x⟩_{pre}` by `2^{-1/2}(-1)^{ex}`, i.e. acts as
`Z^e` before the hop: the result is `2^{-1/2} H Z^e ψ` on `W_1^{post}`. -/
theorem erase_hop_z (e : Bool) (ψ : Bool → V) :
    erasePre e (hopIso ψ) = scale • hadamard (zOp e ψ) := by
  funext b
  cases e <;> cases b <;> simp [erasePre, xBra, hopIso, hadamard, zOp, phase, smul_smul]

/-- **Erasure rule (sec:shared-port).** The same branch is `2^{-1/2} X^e H ψ`:
the erasure flips `W_1^{post}` by `X^e`. -/
theorem erase_hop (e : Bool) (ψ : Bool → V) :
    erasePre e (hopIso ψ) = scale • xOp e (hadamard ψ) := by
  rw [erase_hop_z, hadamard_zOp]

/-- Erasure rule of sec:shared-port: `⟨e_X| Z^m = ⟨(e ⊕ m)_X|`, coefficientwise. -/
theorem xBra_z (e m c : Bool) : xBra e c * phase (m && c) = xBra (xor e m) c := by
  cases e <;> cases m <;> cases c <;> simp [xBra, phase]

/-- Erasure rule of sec:shared-port: `⟨e_X| Z^m = ⟨(e ⊕ m)_X|` on `W_1^{pre}`. -/
theorem erase_zPre (e m : Bool) (Φ : Bool → Bool → V) :
    erasePre e (zPre m Φ) = erasePre (xor e m) Φ := by
  funext b
  simp only [erasePre, zPre, smul_smul, xBra_z]

/-- `⟨e_X| X^α = (-1)^{eα} ⟨e_X|` on `W_1^{pre}` (the branch sign `(-1)^{eα_1}`). -/
theorem erase_xPre (e α : Bool) (Φ : Bool → Bool → V) :
    erasePre e (xPre α Φ) = phase (e && α) • erasePre e Φ := by
  funext b
  cases e <;> cases α <;> simp [erasePre, xPre, xBra, phase, smul_smul] <;> abel

theorem erase_xPost (e β : Bool) (Φ : Bool → Bool → V) :
    erasePre e (xPost β Φ) = xOp β (erasePre e Φ) := rfl

theorem erase_zPost (e α : Bool) (Φ : Bool → Bool → V) :
    erasePre e (zPost α Φ) = zOp α (erasePre e Φ) := by
  funext b
  simp [erasePre, zPost, zOp, smul_smul, mul_comm]

/-- **lem:shared-port(b) followed by the erasure of `W_1^{pre}`.** With Bell
outcome `(α, β)` and erasure outcome `e`, the live input arrives on
`W_1^{post}` as `H ψ` with Pauli frame `X^{β ⊕ e} Z^α` and the scalar
`(-1)^{αβ} 2^{-3/2}` (the branch sign `(-1)^{eα}` cancels against moving
`X^e` past `Z^α`). -/
theorem shared_port_hop_erase (α β e : Bool) (ψ : Bool → V) :
    erasePre e (hopBranch α β ψ) =
      (phase (α && β) * (1 / 2 : ℂ) * scale) • xOp (xor β e) (zOp α (hadamard ψ)) := by
  funext b
  cases α <;> cases β <;> cases e <;> cases b <;>
    simp [erasePre, hopBranch, hopIn, omega, xBra, hadamard, xOp, zOp, Teleportation.bra, phase,
      smul_smul] <;>
    ring_nf <;> abel

end Kernel

/-! ## Native circuits on arbitrary ambient wires

All wires of the ambient type `W` other than the named ones are spectators;
the statements hold for every amplitude function. -/

section Circuits

variable {W : Type*} [DecidableEq W]

/-- The coherent Bell measurement of sec:plan on the wires `(u, v)`: CNOT
`u → v`, then `H` on `u`. The record on `u` is the `X`-basis bit `β`, the
record on `v` is the parity bit `α`. -/
def bellMeasure (u v : W) (h : u ≠ v) : Program W :=
  [⟨[.cnot u v h], by simp⟩, ⟨[.H u], by simp⟩]

theorem bellMeasure_depth (u v : W) (h : u ≠ v) : depth (bellMeasure u v h) = 2 := rfl

/-- **The coherent Bell measurement (sec:plan) produces the Bell bras of
lem:shared-port.** Projecting
the records of `bellMeasure u v` onto `(β, α) = (y u, y v)` contracts
`⟨Φ_{αβ}|_{u,v}` with the input, leaving every other wire untouched. -/
theorem bellMeasure_branch (u v : W) (h : u ≠ v) (Ψ : Ket W) (y : W → Bool) :
    run (bellMeasure u v h) Ψ y = ∑ x : Bool, ∑ a : Bool,
      Teleportation.bra (y v) (y u) x a * Ψ (Function.update (Function.update y u x) v a) := by
  have flip (b : Bool) : flipTargets u {v} (Function.update y u b) =
      Function.update (Function.update y u b) v (xor (y v) b) := by
    funext j
    by_cases hj : j = v
    · subst hj; simp [flipTargets, Function.update_of_ne (Ne.symm h)]
    · simp [flipTargets, hj]
  simp only [bellMeasure, run_cons, run_nil, sweep_cons, sweep_nil, Gate.act, Slots.H, flip,
    Fintype.sum_bool, Teleportation.bra]
  cases y u <;> cases y v <;> simp [phase] <;> ring

/-- The wire `q` is fresh (in `|0⟩`) in `Ψ`. -/
def Fresh (Ψ : Ket W) (q : W) : Prop := ∀ y : W → Bool, y q = true → Ψ y = 0

/-- Preparation of `|Ω⟩` on `(B1, post, pre)` from fresh wires, as in
sec:shared-port: `|+⟩_{B1} |+⟩_{post} |0⟩_{pre}`, then CNOT `B1 → pre`, then the
hop `CZ(B1, post)`. The native gate set has no `CZ`; it is
`LayeredToffoli.czLayers` (`H · CNOT · H` on `post`, three layers). -/
def omegaPrep (B1 post pre : W) (h1 : B1 ≠ post) (h2 : B1 ≠ pre) : Program W :=
  [⟨[.H B1, .H post], by simp [Gate.support, h1]⟩, ⟨[.cnot B1 pre h2], by simp⟩] ++ czLayers B1 post h1

theorem omegaPrep_depth (B1 post pre : W) (h1 : B1 ≠ post) (h2 : B1 ≠ pre) :
    depth (omegaPrep B1 post pre h1 h2) = 5 := rfl

/-- Zero the three resource wires of a basis word. -/
def zero3 (B1 post pre : W) (y : W → Bool) : W → Bool :=
  Function.update (Function.update (Function.update y B1 false) post false) pre false

/-- **Preparation of `Ω` (sec:shared-port, before lem:shared-port).** On fresh wires `(B1, post, pre)` the program
`omegaPrep` multiplies the input by the coefficients of
`|Ω⟩ = ½ Σ_{a,b} (-1)^{ab} |a⟩_{B1} |b⟩_{post} |a⟩_{pre}`, whatever the other
wires carry. -/
theorem omegaPrep_act (B1 post pre : W) (h1 : B1 ≠ post) (h2 : B1 ≠ pre) (h3 : post ≠ pre)
    (Ψ : Ket W) (f1 : Fresh Ψ B1) (f2 : Fresh Ψ post) (f3 : Fresh Ψ pre) (y : W → Bool) :
    run (omegaPrep B1 post pre h1 h2) Ψ y = omega (y B1) (y post) (y pre) * Ψ (zero3 B1 post pre y) := by
  rw [omegaPrep, run_append, czLayers_act]
  set z := flipTargets B1 {pre} y with hz
  have zB : z B1 = y B1 := by simp [hz, flipTargets, h2]
  have zP : z post = y post := by simp [hz, flipTargets, h3]
  have zQ : z pre = xor (y pre) (y B1) := by simp [hz, flipTargets]
  have k1 (b : Bool) : Ψ (Function.update (Function.update z post b) B1 true) = 0 :=
    f1 _ (by simp)
  have k2 (a : Bool) : Ψ (Function.update (Function.update z post true) B1 a) = 0 :=
    f2 _ (by simp [Function.update_of_ne (Ne.symm h1)])
  have step : run [⟨[.H B1, .H post], by simp [Gate.support, h1]⟩, ⟨[.cnot B1 pre h2], by simp⟩] Ψ y =
      scale * scale * Ψ (Function.update (Function.update z post false) B1 false) := by
    simp only [run_cons, run_nil, sweep_cons, sweep_nil, Gate.act, Slots.H, ← hz]
    simp only [k1, k2]
    ring
  rw [step, scale_sq]
  by_cases e : y pre = y B1
  · have hpt : Function.update (Function.update z post false) B1 false = zero3 B1 post pre y := by
      funext j
      by_cases jB : j = B1
      · subst jB; simp [zero3, Function.update_of_ne h1, Function.update_of_ne h2]
      by_cases jP : j = post
      · subst jP; simp [zero3, Function.update_of_ne h3, jB]
      by_cases jQ : j = pre
      · subst jQ; simp [zero3, jB, jP, zQ, e]
      · simp [zero3, jB, jP, jQ, hz, flipTargets]
    rw [hpt]; simp only [omega, e, ite_true]; ring
  · have zero : Ψ (Function.update (Function.update z post false) B1 false) = 0 := by
      apply f3
      rw [Function.update_of_ne (Ne.symm h2), Function.update_of_ne (Ne.symm h3), zQ]
      cases hp : y pre <;> cases hb : y B1 <;> simp_all
    rw [zero]; simp only [omega, e, ite_false]; ring

/-! ### End-to-end: gate teleportation through the hop -/

/-- Prepare `Ω` on fresh `(B1, post, pre)`, then Bell-measure the live wire
`x` against `B1` coherently. -/
def hopCircuit (x B1 post pre : W) (hx1 : x ≠ B1) (h1 : B1 ≠ post) (h2 : B1 ≠ pre) : Program W :=
  omegaPrep B1 post pre h1 h2 ++ bellMeasure x B1 hx1

/-- The live input as a single-wire kernel: the amplitude of `|v⟩_x`, with the
resource wires zeroed and every spectator wire fixed to its value in `y`. -/
def live (x B1 post pre : W) (Ψ : Ket W) (y : W → Bool) : Bool → ℂ :=
  fun v => Ψ (Function.update (zero3 B1 post pre y) x v)

theorem hop_circuit_branch (x B1 post pre : W) (hx1 : x ≠ B1) (hx2 : x ≠ post) (hx3 : x ≠ pre)
    (h1 : B1 ≠ post) (h2 : B1 ≠ pre) (h3 : post ≠ pre)
    (Ψ : Ket W) (f1 : Fresh Ψ B1) (f2 : Fresh Ψ post) (f3 : Fresh Ψ pre) (y : W → Bool) :
    run (hopCircuit x B1 post pre hx1 h1 h2) Ψ y =
      hopBranch (y B1) (y x) (live x B1 post pre Ψ y) (y post) (y pre) := by
  have hpt (v a : Bool) : zero3 B1 post pre (Function.update (Function.update y x v) B1 a) =
      Function.update (zero3 B1 post pre y) x v := by
    funext j
    simp only [zero3, Function.update_apply]
    split_ifs <;> simp_all
  rw [hopCircuit, run_append, bellMeasure_branch]
  simp only [omegaPrep_act B1 post pre h1 h2 h3 Ψ f1 f2 f3, hpt, Function.update_self,
    Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm hx2), Function.update_of_ne (Ne.symm hx3), hopBranch, hopIn,
    live, smul_eq_mul]

/-- **lem:shared-port(b), native circuit with spectators.** Prepare `Ω` on
fresh wires and Bell-measure the live wire `x` against `B1`. On the records
`β = y x`, `α = y B1` the branch on `(W_1^{post}, W_1^{pre})` is
`(-1)^{αβ}/2 · (X_{post}^β Z_{post}^α ⊗ X_{pre}^α) V ψ`, where `ψ` is the live
input with the spectator wires (all wires of `W` other than the four named
ones) fixed as in `y`. -/
theorem hop_circuit (x B1 post pre : W) (hx1 : x ≠ B1) (hx2 : x ≠ post) (hx3 : x ≠ pre)
    (h1 : B1 ≠ post) (h2 : B1 ≠ pre) (h3 : post ≠ pre)
    (Ψ : Ket W) (f1 : Fresh Ψ B1) (f2 : Fresh Ψ post) (f3 : Fresh Ψ pre) (y : W → Bool) :
    run (hopCircuit x B1 post pre hx1 h1 h2) Ψ y =
      ((phase (y B1 && y x) * (1 / 2 : ℂ)) •
        xPost (y x) (zPost (y B1) (xPre (y B1) (hopIso (live x B1 post pre Ψ y))))) (y post) (y pre) := by
  rw [hop_circuit_branch x B1 post pre hx1 hx2 hx3 h1 h2 h3 Ψ f1 f2 f3, shared_port_hop]

/-- The `X`-basis erasure `M_X` of `W_1^{pre}` (sec:shared-port): `H` on
`pre`, then computational readout. -/
def eraseLayer (pre : W) : Layer W := ⟨[.H pre], by simp⟩

/-- Projecting the record of `eraseLayer q` onto `e = y q` contracts `⟨e_X|_q`. -/
theorem eraseLayer_branch (q : W) (Ψ : Ket W) (y : W → Bool) :
    run [eraseLayer q] Ψ y = ∑ c : Bool, xBra (y q) c * Ψ (Function.update y q c) := by
  simp [eraseLayer, run_cons, sweep_cons, Gate.act, Slots.H, xBra, phase]
  split_ifs <;> ring

/-- **lem:shared-port(b) followed by the erasure `M_X` of `W_1^{pre}`, native
circuit with spectators.** On the records `β = y x`, `α = y B1`, `e = y pre`,
the branch on `W_1^{post}` is `(-1)^{αβ} 2^{-3/2} X^{β ⊕ e} Z^α H ψ`. -/
theorem hop_erase_circuit (x B1 post pre : W) (hx1 : x ≠ B1) (hx2 : x ≠ post) (hx3 : x ≠ pre)
    (h1 : B1 ≠ post) (h2 : B1 ≠ pre) (h3 : post ≠ pre)
    (Ψ : Ket W) (f1 : Fresh Ψ B1) (f2 : Fresh Ψ post) (f3 : Fresh Ψ pre) (y : W → Bool) :
    run (hopCircuit x B1 post pre hx1 h1 h2 ++ [eraseLayer pre]) Ψ y =
      ((phase (y B1 && y x) * (1 / 2 : ℂ) * scale) •
        xOp (xor (y x) (y pre)) (zOp (y B1) (hadamard (live x B1 post pre Ψ y)))) (y post) := by
  have hlive (c : Bool) : live x B1 post pre Ψ (Function.update y pre c) = live x B1 post pre Ψ y := by
    funext v
    simp only [live, zero3]
    congr 1; funext j; simp only [Function.update_apply]
    split_ifs <;> simp_all
  rw [run_append, eraseLayer_branch]
  simp only [hop_circuit_branch x B1 post pre hx1 hx2 hx3 h1 h2 h3 Ψ f1 f2 f3, hlive,
    Function.update_self, Function.update_of_ne h2, Function.update_of_ne hx3,
    Function.update_of_ne h3]
  rw [← shared_port_hop_erase]
  simp [erasePre, smul_eq_mul]

/-! ### End-to-end: Bell teleportation -/

/-- Preparation of the Bell pair `|Φ⟩_{B,W}` on fresh wires (sec:shared-port):
`|+⟩_B`, then CNOT `B → W`. -/
def bellPrep (B Wt : W) (hB : B ≠ Wt) : Program W :=
  [⟨[.H B], by simp⟩, ⟨[.cnot B Wt hB], by simp⟩]

/-- On fresh wires `(B, W)`, `bellPrep` multiplies the input by the
coefficients of `|Φ⟩ = 2^{-1/2} Σ_a |a⟩_B |a⟩_W`. -/
theorem bellPrep_act (B Wt : W) (hB : B ≠ Wt) (Ψ : Ket W) (fB : Fresh Ψ B) (fW : Fresh Ψ Wt)
    (y : W → Bool) :
    run (bellPrep B Wt hB) Ψ y =
      bellPair (y B) (y Wt) * Ψ (Function.update (Function.update y B false) Wt false) := by
  set z := flipTargets B {Wt} y with hz
  have zW : z Wt = xor (y Wt) (y B) := by simp [hz, flipTargets]
  have step : run (bellPrep B Wt hB) Ψ y = scale * Ψ (Function.update z B false) := by
    simp only [bellPrep, run_cons, run_nil, sweep_cons, sweep_nil, Gate.act, Slots.H, ← hz]
    rw [fB (Function.update z B true) (by simp)]
    ring
  rw [step]
  by_cases e : y B = y Wt
  · have hpt : Function.update z B false = Function.update (Function.update y B false) Wt false := by
      funext j
      simp only [Function.update_apply, hz, flipTargets, Finset.mem_singleton]
      split_ifs <;> simp_all
    rw [hpt]; simp [bellPair, e]
  · have zero : Ψ (Function.update z B false) = 0 := by
      apply fW
      rw [Function.update_of_ne (Ne.symm hB), zW]
      cases hp : y Wt <;> cases hb : y B <;> simp_all
    rw [zero]; simp [bellPair, e]

/-- Prepare the Bell pair `|Φ⟩_{B,W}` on fresh wires, then Bell-measure the
live wire `x` against `B`. -/
def bellCircuit (x B Wt : W) (hx : x ≠ B) (hB : B ≠ Wt) : Program W :=
  bellPrep B Wt hB ++ bellMeasure x B hx

/-- **lem:shared-port(a), native circuit with spectators.** On the records
`β = y x`, `α = y B` the branch on `W_j` is `½ X^α Z^β ψ`, where `ψ` is the
live input with the resource wires zeroed and every spectator wire (all
wires of `W` other than `x, B, W_j`) fixed as in `y`. -/
theorem bell_circuit (x B Wt : W) (hx : x ≠ B) (hxW : x ≠ Wt) (hB : B ≠ Wt)
    (Ψ : Ket W) (fB : Fresh Ψ B) (fW : Fresh Ψ Wt) (y : W → Bool) :
    run (bellCircuit x B Wt hx hB) Ψ y =
      ((1 / 2 : ℂ) • xOp (y B) (zOp (y x)
        (fun v => Ψ (Function.update (Function.update (Function.update y B false) Wt false) x v)))) (y Wt) := by
  have hpt (v a : Bool) :
      Function.update (Function.update (Function.update (Function.update y x v) B a) B false) Wt false =
        Function.update (Function.update (Function.update y B false) Wt false) x v := by
    funext j
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  rw [bellCircuit, run_append, bellMeasure_branch]
  simp only [bellPrep_act B Wt hB Ψ fB fW, hpt, Function.update_self, Function.update_of_ne (Ne.symm hB),
    Function.update_of_ne (Ne.symm hxW)]
  have k := congrFun (shared_port_bell (y B) (y x)
    (fun v => Ψ (Function.update (Function.update (Function.update y B false) Wt false) x v))) (y Wt)
  rw [← k]
  simp only [braContract, bellIn, smul_eq_mul]

end Circuits

/-! ## lem:gate-teleport on `k` wires with a spectator register -/

section GateTeleport

open Seed.Native

variable {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

/-- `X^μ` on the data register `Fin n` of `Fin n ⊕ S` (identity on the spectator). -/
def pauliX (μ : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) : Ket (Fin n ⊕ S) :=
  fun y => Ψ (Sum.elim (fun i => xor (y (.inl i)) (μ i)) (y ∘ Sum.inr))

/-- `Z^ν` on the data register `Fin n` of `Fin n ⊕ S` (identity on the spectator). -/
noncomputable def pauliZ (ν : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) : Ket (Fin n ⊕ S) :=
  fun y => (∏ i, phase (ν i && y (.inl i))) * Ψ y

/-- The input of the teleportation: the data register `Fin n` (first block of
`Triple n`) entangled with the spectator `S`, both Choi halves in `|0⟩`. -/
noncomputable def gateInput (Ψ : Ket (Fin n ⊕ S)) : Ket (Triple n ⊕ S) := fun y => by
  classical exact
    (if (∀ i, y (.inl (.inl (.inr i))) = false) ∧ (∀ i, y (.inl (.inr i)) = false) then
      Ψ (Sum.elim (fun i => y (.inl (.inl (.inl i)))) (y ∘ Sum.inr)) else 0)

/-- The branch of the coherent Bell measurement with records `ν` (the
`X`-basis bits on the data wires) and `μ` (the parity bits on the first Choi
half), as a ket on the output half and the spectator. The circuit
`teleportRegister p` prepares the Choi state `(I ⊗ U)|Φ^+⟩^{⊗n}`
(`choiProgram`, `choi_prepare`), then runs CNOT data → first half and `H` on
the data wires. -/
noncomputable def gateBranch (p : Program (Fin n)) (μ ν : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) :
    Ket (Fin n ⊕ S) := fun w =>
  run (parallel (teleportRegister p) ([] : Program S)) (gateInput Ψ)
    (Sum.elim (Sum.elim (Sum.elim ν μ) (w ∘ Sum.inl)) (w ∘ Sum.inr))

omit [Fintype S] [DecidableEq S] in
private theorem slice_gateInput (Ψ : Ket (Fin n ⊕ S)) (s : S → Bool) :
    Spectator.slice (gateInput Ψ) s = tripleInput (Spectator.slice Ψ s) := by
  funext Y
  simp only [Spectator.slice, gateInput, tripleInput, relabel, tensor, NativeBank.basis]
  have e1 : (Y ∘ ⇑(Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm) ∘ Sum.inl = fun i => Y (.inl (.inl i)) := rfl
  have e2 : ((Y ∘ ⇑(Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm) ∘ Sum.inr = fun _ => false) ↔
      (∀ i, Y (.inl (.inr i)) = false) ∧ ∀ i, Y (.inr i) = false := by
    constructor
    · intro h; exact ⟨fun i => congrFun h (.inl i), fun i => congrFun h (.inr i)⟩
    · rintro ⟨h1, h2⟩; funext j; cases j with
      | inl i => exact h1 i
      | inr i => exact h2 i
  simp only [Sum.elim_inl, Sum.elim_comp_inr, e1]
  by_cases h : (∀ i, Y (.inl (.inr i)) = false) ∧ ∀ i, Y (.inr i) = false
  · have h' := e2.mpr h
    simp only [h', h]; simp
  · have h' := mt e2.mp h
    simp only [h', h]; simp

omit [Fintype S] [DecidableEq S] in
private theorem slice_pauli (μ ν : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) (s : S → Bool) :
    Spectator.slice (pauliX μ (pauliZ ν Ψ)) s = bellInput μ ν (Spectator.slice Ψ s) := by
  funext v
  simp only [Spectator.slice, pauliX, pauliZ, bellInput, character, Sum.elim_inl]
  rw [Sum.elim_comp_inr]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]

/-- **lem:gate-teleport** (Gottesman–Chuang), exact branch identity. Let `U`
be any native program `p` on `k = n` wires and let the input `Ψ` on the data
register be entangled with an arbitrary spectator register `S`. Prepare the
Choi state `(I ⊗ U)|Φ^+⟩^{⊗n}` and Bell-measure each data wire with the
matching wire of the first half (CNOT then `H`, as in sec:plan). On outcome
`P = X^μ Z^ν` (`μ` the parity records, `ν` the `X`-basis records) the second
half carries exactly `2^{-n} (U ⊗ I_S)(P ⊗ I_S) Ψ`.

Deviation: the paper states the result "up to global phase" and uses the
Bell vectors `(X^x Z^z ⊗ I)|Φ^+⟩`; for the coherent measurement (CNOT then
`H`) the projected bras are `⟨Φ_{μν}|` of `lem:shared-port`, and the result
is exact with no phase. The normalization `2^{-n}` is explicit. -/
theorem gate_teleport (p : Program (Fin n)) (μ ν : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) :
    gateBranch p μ ν Ψ = ((1 / 2 : ℂ) ^ n) • run (parallel p ([] : Program S)) (pauliX μ (pauliZ ν Ψ)) := by
  funext w
  have recover : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
  have lhs := congrFun (Spectator.parallel_slice (teleportRegister p) (gateInput Ψ) (w ∘ Sum.inr))
    (Sum.elim (Sum.elim ν μ) (w ∘ Sum.inl))
  have rhs := congrFun (Spectator.parallel_slice p (pauliX μ (pauliZ ν Ψ)) (w ∘ Sum.inr)) (w ∘ Sum.inl)
  simp only [Spectator.slice] at lhs rhs
  rw [recover] at rhs
  simp only [gateBranch, Pi.smul_apply, smul_eq_mul, lhs, rhs]
  rw [slice_gateInput, slice_pauli, teleport_action]
  have hs : scale ^ (2 * n) = (1 / 2 : ℂ) ^ n := by rw [pow_mul, sq, scale_sq]
  simp [hs]

/-- `lem:gate-teleport` with `U = I` (the empty program): Bell teleportation of
an `n`-wire register, `2^{-n} X^μ Z^ν Ψ`; for `n = 1` this is the circuit form
of lem:shared-port(a). -/
theorem bell_teleport_register (μ ν : Fin n → Bool) (Ψ : Ket (Fin n ⊕ S)) :
    gateBranch [] μ ν Ψ = ((1 / 2 : ℂ) ^ n) • pauliX μ (pauliZ ν Ψ) := by
  rw [gate_teleport]; rfl

end GateTeleport

end DepthReduction.Manuscript.Teleport
