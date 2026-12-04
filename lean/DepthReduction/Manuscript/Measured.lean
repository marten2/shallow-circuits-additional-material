module

public import DepthReduction.Manuscript.Basic
public import DepthReduction.Manuscript.RailSwap
public import DepthReduction.Manuscript.TGadget

/-! # The measured gadgets (`sec:mbqc`, `sec:t-measured`, `app:frame-rule`)

Formalization of the expository, *measured* gadgets of the manuscript
(arXiv v1, `teleportation.tex` and `appendix.tex`).

* `measuredRailSwap`: the rail swap of `eq:rail-swap`. Inputs `A, B` hold a
  two-qubit state (entangled with arbitrary other wires), six fresh vertices
  `A', B', m₁, …, m₄` are prepared in `|+⟩`, `CZ` is applied along
  `A - m₁ - A'`, `A - m₂ - B'`, `B - m₃ - A'`, `B - m₄ - B'`, and `A, B` and the
  four bridges are measured: `A, B` in `X`, and for `x = 0` the bridges
  `m₁, m₄` in `X` and `m₂, m₃` in `Z`, for `x = 1` the other way round.
  A measurement is the projection onto the outcome bra: `⟨s|` (computational
  basis, `zBra`) or `⟨s|H` (Hadamard basis, `xBra`).
* `measuredRailSwap_pauli` (`eq:rail-swap`): every output receives
  `X^{s_br} Z^{s_in + t₁ + t₂}`, with the input state routed straight
  (`x = 0`) or crossed (`x = 1`), up to the record-only amplitude
  `2^{-3} (-1)^{σ}`.
* `tMeasured_output` (`lem:t-measured`, Step 2): two measured rail swaps
  (glued output-to-input, `Glued`) switched on `x` around a fixed `S†` on
  rail `B` output `2^{-6} κ X^{a₁+a₂} Z^{c₁+c₂+a₁x} S†^{x}` on the live state
  and a basis state `|d⟩` on the dummy rail, with a record-only unit `κ`.
* `tMeasured_frame` (`lem:t-measured`): with the input
  `T X^{x₀} Z^{z₀} X^{f_X} Z^{f_Z} φ` (the output of the `T` teleportation,
  Step 1) the gadget outputs `X^{f_X'} Z^{f_Z'} T φ` with
  `f_X' = f_X + x₀ + a₁ + a₂`, `f_Z' = f_Z + z₀ + c₁ + c₂ + a₁ x`.
* `app:frame-rule`: the expanded byproducts `a₁, c₁, a₂, c₂`, the cancellation
  `a₁ x = x s^{(1)}_{m₂}`, the final form of `f_X', f_Z'`, and the degree-two
  claim of `lem:t-measured` as explicit `Bank.Poly` polynomials of degree `≤ 2`.

Conventions. Kets are amplitude functions `Ket W = (W → Bool) → ℂ` and all
identities hold for arbitrary unnormalised kets, with arbitrary spectator
wires (references, earlier records). A gadget is placed on the wires by an
embedding `v : Vtx ↪ W`. `pauliXZ w a c` is `X^a Z^c` on wire `w` (`Z^c`
first). A bra on wire `q` produces a ket that no longer depends on the value
of wire `q`; the remaining wires carry the (unnormalised) post-measurement
state, whose norm squared is the outcome probability. `ind w e χ` is
`|e⟩_w ⊗ χ`.

Deviations from the paper. The graph phase `∏ CZ` is the Boolean phase
operator `NativeBank.action (edges v)` (implemented by `cor:parallel-phases`),
not a list of native gates; measurements are bras, not gates. The record-only
scalars, which the paper leaves implicit ("up to an outcome-dependent global
phase"), are explicit: `2^{-3} (-1)^{σ}` per rail swap and `2^{-6} κ` for the
`T` gadget. The `T` teleportation (Step 1, `lem:gate-teleport`) is not
re-derived: `tMeasured_frame` starts from the state it leaves. The resource
counts of `lem:t-measured` (`O(1)` fresh qubits, one adaptive round) are not
formalized beyond the fact that the gadget uses the fourteen vertices of two
glued rail swaps and that `x` enters only through the measurement bases.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Measured

open DepthReduction.Circuit DepthReduction.Bank
open DepthReduction.Slots (scale phase scale_sq)
open DepthReduction.Manuscript.RailSwap
open DepthReduction.Manuscript.TGadget (omegaBar omegaBar_mul)

/-- The eight vertices of the rail swap graph: inputs `A, B`, bridges
`m₁, …, m₄`, outputs `A', B'`. -/
inductive Vtx
  | A
  | B
  | m1
  | m2
  | m3
  | m4
  | A'
  | B'
  deriving DecidableEq, Repr

section Bras

variable {W : Type*} [DecidableEq W]

/-- The computational-basis bra `⟨s|_q` (a `Z` measurement of wire `q` with
outcome `s`): `(⟨s|_q ψ)(y) = ψ(y[q ↦ s])`. -/
def zBra (q : W) (s : Bool) (ψ : Ket W) : Ket W := fun y => ψ (Function.update y q s)

/-- The Hadamard-basis bra `⟨s|_q H_q` (an `X` measurement of wire `q` with
outcome `s`, `s = 0` for `|+⟩`):
`(⟨s|H ψ)(y) = 2^{-1/2} Σ_b (-1)^{s b} ψ(y[q ↦ b])`. -/
noncomputable def xBra (q : W) (s : Bool) (ψ : Ket W) : Ket W := fun y =>
  scale * (ψ (Function.update y q false) + phase s * ψ (Function.update y q true))

/-- The bra of a single-qubit Pauli measurement: `X` basis when `isX`,
`Z` basis otherwise. -/
noncomputable def bra (q : W) (isX s : Bool) : Ket W → Ket W :=
  if isX then xBra q s else zBra q s

end Bras

section RailSwapDef

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The measurement basis of the measured vertices (`true` = `X`):
`A, B` in `X`; for `x = 0`, `m₁, m₄` in `X` and `m₂, m₃` in `Z`; for `x = 1`
the roles are swapped. -/
def basisX (x : Bool) : Vtx → Bool
  | .A => true
  | .B => true
  | .m1 => !x
  | .m2 => x
  | .m3 => x
  | .m4 => !x
  | .A' => false
  | .B' => false

/-- The graph of the rail swap:
`A - m₁ - A'`, `A - m₂ - B'`, `B - m₃ - A'`, `B - m₄ - B'`, as the quadratic
phase polynomial `Σ_{uv ∈ E} y_u y_v` (one `CZ` per edge). -/
def edges (v : Vtx ↪ W) : Poly W :=
  [[v .A, v .m1], [v .m1, v .A'], [v .A, v .m2], [v .m2, v .B'],
    [v .B, v .m3], [v .m3, v .A'], [v .B, v .m4], [v .m4, v .B']]

/-- The six fresh vertices, initialised in `|0⟩` and prepared in `|+⟩`. -/
def fresh (v : Vtx ↪ W) : List W := [v .m1, v .m2, v .m3, v .m4, v .A', v .B']

/-- The six single-qubit measurements of the rail swap with switch bit `x`
and outcomes `o`: `A, B` in `X`, the bridges in the bases `basisX x`. -/
noncomputable def measure (v : Vtx ↪ W) (x : Bool) (o : Vtx → Bool) (Φ : Ket W) : Ket W :=
  bra (v .A) (basisX x .A) (o .A) (bra (v .B) (basisX x .B) (o .B)
    (bra (v .m1) (basisX x .m1) (o .m1) (bra (v .m2) (basisX x .m2) (o .m2)
      (bra (v .m3) (basisX x .m3) (o .m3) (bra (v .m4) (basisX x .m4) (o .m4) Φ)))))

/-- The measured rail swap of `eq:rail-swap`: Hadamards on the six fresh
vertices (`H|0⟩ = |+⟩`), the graph phase `∏_{uv ∈ E} CZ_{uv} = (-1)^{edges}`,
and the six Pauli measurements projected onto the outcomes `o`. -/
noncomputable def measuredRailSwap (v : Vtx ↪ W) (x : Bool) (o : Vtx → Bool) (ψ : Ket W) :
    Ket W :=
  measure v x o (NativeBank.action (edges v) (run (hLayer (fresh v)) ψ))

end RailSwapDef

section Routing

/-- The input vertex of rail `J`. -/
def inVtx : Rail → Vtx
  | .A => .A
  | .B => .B

/-- The output vertex of rail `J`. -/
def outVtx : Rail → Vtx
  | .A => .A'
  | .B => .B'

/-- The input rail routed to the output of rail `J`: straight for `x = 0`,
crossed for `x = 1`. -/
def source (x : Bool) (J : Rail) : Rail := if x then J.other else J

/-- The `X`-measured bridge on the path into the output of rail `J`:
`A - m₁ - A'`, `B - m₄ - B'` for `x = 0`; `B - m₃ - A'`, `A - m₂ - B'` for `x = 1`. -/
def bridge (x : Bool) : Rail → Vtx
  | .A => if x then .m3 else .m1
  | .B => if x then .m2 else .m4

/-- The first `Z`-measured (cut) bridge: `m₂` for `x = 0`, `m₁` for `x = 1`. -/
def cut1 (x : Bool) : Vtx := if x then .m1 else .m2

/-- The second `Z`-measured (cut) bridge: `m₃` for `x = 0`, `m₄` for `x = 1`. -/
def cut2 (x : Bool) : Vtx := if x then .m4 else .m3

/-- The `X` exponent `s_br` of `eq:rail-swap` at the output of rail `J`. -/
def xExp (x : Bool) (o : Vtx → Bool) (J : Rail) : Bool := o (bridge x J)

/-- The `Z` exponent `s_in + t₁ + t₂` of `eq:rail-swap` at the output of rail `J`. -/
def zExp (x : Bool) (o : Vtx → Bool) (J : Rail) : Bool :=
  xor (o (inVtx (source x J))) (xor (o (cut1 x)) (o (cut2 x)))

/-- The record-only sign `(-1)^{σ}` of the measured rail swap. -/
def recSign (x : Bool) (o : Vtx → Bool) : Bool :=
  if x then xor (o .m3 && o .m1) (o .m2 && o .m4) else xor (o .m1 && o .m3) (o .m4 && o .m2)

end Routing

section RailSwapProof

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The configuration with `(a, b)` on the inputs `A, B`, the fresh vertices
cleared, and `y` elsewhere (the outputs `A', B'` are cleared as well). -/
def loadIn (v : Vtx ↪ W) (y : W → Bool) (a b : Bool) : W → Bool := fun w =>
  if w = v .A then a else if w = v .B then b else if w ∈ fresh v then false else y w

/-- The input pair moved onto the outputs: `(transport ψ)(y) = ψ(y')` where
`y'` carries `(y_{A'}, y_{B'})` on `(A, B)` and `0` on the fresh vertices. -/
def transport (v : Vtx ↪ W) (ψ : Ket W) : Ket W := fun y =>
  ψ (loadIn v y (y (v .A')) (y (v .B')))

/-- `SWAP^x` on the outputs. -/
def swapIf (v : Vtx ↪ W) (x : Bool) (φ : Ket W) : Ket W :=
  if x then swapWires (v .A') (v .B') φ else φ

omit [Fintype W] in
theorem loadIn_update (v : Vtx ↪ W) (y : W → Bool) (i : Vtx) (c a b : Bool) :
    loadIn v (Function.update y (v i) c) a b = loadIn v y a b := by
  funext w
  by_cases hw : w = v i
  · subst hw
    cases i <;> simp [loadIn, fresh]
  · simp [loadIn, Function.update_of_ne hw]

omit [Fintype W] in
theorem clear_fresh (v : Vtx ↪ W) (z : W → Bool) :
    clear (fresh v) z = loadIn v z (z (v .A)) (z (v .B)) := by
  have inj := v.injective
  funext w
  by_cases hA : w = v .A
  · subst hA; simp [clear, loadIn, fresh, inj.eq_iff]
  by_cases hB : w = v .B
  · subst hB; simp [clear, loadIn, fresh, inj.eq_iff]
  simp [clear, loadIn, hA, hB]

omit [DecidableEq W] [Fintype W] in
theorem fresh_nodup (v : Vtx ↪ W) : (fresh v).Nodup := by
  have inj := v.injective
  simp [fresh, inj.eq_iff]

/-- The prepared graph state, pointwise. -/
theorem prep_apply (v : Vtx ↪ W) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ q ∈ fresh v, y q = true) → ψ y = 0) (z : W → Bool) :
    NativeBank.action (edges v) (run (hLayer (fresh v)) ψ) z =
      phase (eval (edges v) z) * (scale ^ 6 * ψ (loadIn v z (z (v .A)) (z (v .B)))) := by
  rw [NativeBank.action, run_hLayer _ (fresh_nodup v), sweep_fresh _ (fresh_nodup v) ψ hψ,
    clear_fresh]
  rfl

theorem scale_ten : scale ^ 10 * 4 = (1 / 8 : ℂ) := by
  rw [show scale ^ 10 = (scale * scale) ^ 5 by ring, scale_sq]; norm_num

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `eq:rail-swap`: the measured rail swap. For every input state `ψ` whose
two-qubit part sits on `(A, B)` — possibly entangled with any other wires —
and whose six fresh vertices are `|0⟩`, and for every switch bit `x` and
every outcome vector `o` of the six measurements, the post-measurement state
is
`2^{-3} (-1)^{σ} (X^{s_br} Z^{s_in + t₁ + t₂} ⊗ X^{s_br} Z^{s_in + t₁ + t₂}) SWAP^x ψ`
on the outputs `(A', B')`: each output receives `X` to the outcome of the
`X`-measured bridge on its path (`xExp`) and `Z` to the outcome of the input
routed to it plus the two `Z`-measured (cut) bridges (`zExp`). The scalar
`2^{-3} (-1)^{σ}` depends only on the records. -/
theorem measuredRailSwap_pauli (v : Vtx ↪ W) (x : Bool) (o : Vtx → Bool) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ q ∈ fresh v, y q = true) → ψ y = 0) :
    measuredRailSwap v x o ψ = ((1 / 8 : ℂ) * phase (recSign x o)) •
      pauliXZ (v .A') (fun _ => xExp x o .A) (fun _ => zExp x o .A)
        (pauliXZ (v .B') (fun _ => xExp x o .B) (fun _ => zExp x o .B)
          (swapIf v x (transport v ψ))) := by
  have inj := v.injective
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← scale_ten]
  cases x
  all_goals
    simp only [measuredRailSwap, measure, bra, basisX, xBra, zBra, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [prep_apply v ψ hψ, loadIn_update]
    simp only [pauliXZ, swapIf, swapWires, transport, loadIn_update, xExp, zExp, recSign, bridge,
      cut1, cut2, source, inVtx, Rail.other, Bool.false_eq_true, ↓reduceIte]
    simp only [Function.update_apply, inj.eq_iff, reduceCtorEq, ↓reduceIte, edges, eval,
      List.foldr, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, Function.update_self]
    generalize o .A = sA
    generalize o .B = sB
    generalize o .m1 = s1
    generalize o .m2 = s2
    generalize o .m3 = s3
    generalize o .m4 = s4
    generalize y (v .A') = p
    generalize y (v .B') = q
    cases sA <;> cases sB <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases p <;>
      cases q <;>
      simp only [phase, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring

end RailSwapProof

section Ops

variable {W : Type*} [DecidableEq W]

/-- `|e⟩_w ⊗ ⟨0|_w χ`: the ket equal to `χ` (read with wire `w` cleared) on
the configurations with `y_w = e`, and `0` elsewhere. When `χ` does not
depend on wire `w`, this is the product of `|e⟩` on `w` with `χ` on the
other wires. -/
def ind (w : W) (e : Bool) (χ : Ket W) : Ket W := fun y =>
  if y w = e then χ (Function.update y w false) else 0

theorem pauliXZ_smul (w : W) (a c : Bool) (k : ℂ) (φ : Ket W) :
    pauliXZ w (fun _ => a) (fun _ => c) (k • φ) = k • pauliXZ w (fun _ => a) (fun _ => c) φ := by
  funext y; simp only [pauliXZ, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq W] in
theorem sDagAt_smul (w : W) (x : Bool) (k : ℂ) (φ : Ket W) :
    sDagAt w (fun _ => x) (k • φ) = k • sDagAt w (fun _ => x) φ := by
  funext y; simp only [sDagAt, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq W] in
theorem tAt_smul (w : W) (k : ℂ) (φ : Ket W) : tAt w (k • φ) = k • tAt w φ := by
  funext y; simp only [tAt, Pi.smul_apply, smul_eq_mul]; ring

theorem ind_smul (w : W) (e : Bool) (k : ℂ) (χ : Ket W) : ind w e (k • χ) = k • ind w e χ := by
  funext y; simp only [ind, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem swapWires_smul (u u' : W) (k : ℂ) (φ : Ket W) :
    swapWires u u' (k • φ) = k • swapWires u u' φ := rfl

/-- `X^{a₂} Z^{c₂} X^{a₁} Z^{c₁} = (-1)^{a₁ c₂} X^{a₁+a₂} Z^{c₁+c₂}` on one wire. -/
theorem pauliXZ_pauliXZ (w : W) (a₁ c₁ a₂ c₂ : Bool) (φ : Ket W) :
    pauliXZ w (fun _ => a₂) (fun _ => c₂) (pauliXZ w (fun _ => a₁) (fun _ => c₁) φ) =
      phase (a₁ && c₂) • pauliXZ w (fun _ => xor a₁ a₂) (fun _ => xor c₁ c₂) φ := by
  funext y
  simp only [pauliXZ, Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_idem]
  cases y w <;> cases a₁ <;> cases c₁ <;> cases a₂ <;> cases c₂ <;> simp [phase]

/-- Paulis on different wires commute. -/
theorem pauliXZ_comm {w w' : W} (h : w ≠ w') (a c a' c' : Bool) (φ : Ket W) :
    pauliXZ w (fun _ => a) (fun _ => c) (pauliXZ w' (fun _ => a') (fun _ => c') φ) =
      pauliXZ w' (fun _ => a') (fun _ => c') (pauliXZ w (fun _ => a) (fun _ => c) φ) := by
  funext y
  simp only [pauliXZ, Function.update_of_ne h, Function.update_of_ne h.symm,
    Function.update_comm h]
  ring

/-- `S† X^a Z^c = (-i)^a X^a Z^{c+a} S†` on one wire. -/
theorem sDag_pauliXZ (w : W) (a c : Bool) (φ : Ket W) :
    sDagAt w (fun _ => true) (pauliXZ w (fun _ => a) (fun _ => c) φ) =
      negI a • pauliXZ w (fun _ => a) (fun _ => xor c a) (sDagAt w (fun _ => true) φ) := by
  funext y
  simp only [pauliXZ, sDagAt, Pi.smul_apply, smul_eq_mul, Function.update_self, Bool.true_and]
  cases y w <;> cases a <;> cases c <;> simp [phase, negI] <;> ring_nf <;> simp [Complex.I_sq]

theorem sDag_pauliXZ_ne {w w' : W} (h : w ≠ w') (x a c : Bool) (φ : Ket W) :
    sDagAt w (fun _ => x) (pauliXZ w' (fun _ => a) (fun _ => c) φ) =
      pauliXZ w' (fun _ => a) (fun _ => c) (sDagAt w (fun _ => x) φ) := by
  funext y
  simp only [pauliXZ, sDagAt, Function.update_of_ne h]
  ring

theorem pauliXZ_ind (w : W) (a c e : Bool) (χ : Ket W) :
    pauliXZ w (fun _ => a) (fun _ => c) (ind w e χ) = phase (c && e) • ind w (xor e a) χ := by
  funext y
  simp only [pauliXZ, ind, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_idem]
  cases y w <;> cases a <;> cases e <;> simp

theorem sDag_ind (w : W) (e : Bool) (χ : Ket W) :
    sDagAt w (fun _ => true) (ind w e χ) = negI e • ind w e χ := by
  funext y
  simp only [sDagAt, ind, Pi.smul_apply, smul_eq_mul, Bool.true_and]
  split_ifs with h <;> simp [h]

theorem pauliXZ_ind_ne {w w' : W} (h : w' ≠ w) (a c e : Bool) (χ : Ket W) :
    pauliXZ w' (fun _ => a) (fun _ => c) (ind w e χ) =
      ind w e (pauliXZ w' (fun _ => a) (fun _ => c) χ) := by
  funext y
  by_cases hy : y w = e <;>
    simp [pauliXZ, ind, hy, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h]

theorem sDag_ind_ne {w w' : W} (h : w' ≠ w) (x e : Bool) (χ : Ket W) :
    sDagAt w' (fun _ => x) (ind w e χ) = ind w e (sDagAt w' (fun _ => x) χ) := by
  funext y
  by_cases hy : y w = e <;> simp [sDagAt, ind, hy, Function.update_of_ne h]

theorem update_swap_eq {u u' : W} (h : u ≠ u') (y : W → Bool) (b : Bool) :
    Function.update (Function.update (Function.update y u (y u')) u' (y u)) u b =
      Function.update (Function.update (Function.update y u' b) u b) u' (y u) := by
  funext w
  by_cases h1 : w = u' <;> by_cases h2 : w = u <;> simp_all

theorem swapWires_pauliXZ {u u' : W} (h : u ≠ u') (a c : Bool) (φ : Ket W) :
    swapWires u u' (pauliXZ u (fun _ => a) (fun _ => c) φ) =
      pauliXZ u' (fun _ => a) (fun _ => c) (swapWires u u' φ) := by
  funext y
  simp only [swapWires, pauliXZ, Function.update_self, Function.update_of_ne h]
  rw [update_swap_eq h]

theorem swapWires_pauliXZ' {u u' : W} (h : u ≠ u') (a c : Bool) (φ : Ket W) :
    swapWires u u' (pauliXZ u' (fun _ => a) (fun _ => c) φ) =
      pauliXZ u (fun _ => a) (fun _ => c) (swapWires u u' φ) := by
  funext y
  simp only [swapWires, pauliXZ, Function.update_self, Function.update_of_ne h.symm,
    Function.update_idem]

theorem swapWires_sDag' {u u' : W} (φ : Ket W) :
    swapWires u u' (sDagAt u' (fun _ => true) φ) = sDagAt u (fun _ => true) (swapWires u u' φ) := by
  funext y
  simp only [swapWires, sDagAt, Function.update_self]

theorem swapWires_twice {u u' : W} (h : u ≠ u') (φ : Ket W) :
    swapWires u u' (swapWires u u' φ) = φ := by
  funext y
  simp only [swapWires, Function.update_self, Function.update_of_ne h]
  congr 1
  funext w
  by_cases h1 : w = u' <;> by_cases h2 : w = u <;> simp_all

end Ops

section Transport

variable {W : Type*} [DecidableEq W]

theorem loadIn_A (v : Vtx ↪ W) (y : W → Bool) (a b : Bool) : loadIn v y a b (v .A) = a := by
  simp [loadIn]

theorem loadIn_B (v : Vtx ↪ W) (y : W → Bool) (a b : Bool) : loadIn v y a b (v .B) = b := by
  have inj := v.injective
  simp [loadIn, inj.eq_iff]

theorem loadIn_update_A (v : Vtx ↪ W) (y : W → Bool) (a b r : Bool) :
    Function.update (loadIn v y a b) (v .A) r = loadIn v y r b := by
  funext w
  by_cases hw : w = v .A
  · subst hw; simp [loadIn]
  · simp [loadIn, hw]

theorem loadIn_update_B (v : Vtx ↪ W) (y : W → Bool) (a b r : Bool) :
    Function.update (loadIn v y a b) (v .B) r = loadIn v y a r := by
  have inj := v.injective
  funext w
  by_cases hw : w = v .B
  · subst hw; simp [loadIn, inj.eq_iff]
  · simp [loadIn, hw]

theorem loadIn_apply_out (v : Vtx ↪ W) {w : W} (hw : ∀ i, v i ≠ w) (y : W → Bool) (a b : Bool) :
    loadIn v y a b w = y w := by
  have hw' : ∀ i, w ≠ v i := fun i h => hw i h.symm
  simp [loadIn, fresh, hw']

theorem transport_smul (v : Vtx ↪ W) (k : ℂ) (φ : Ket W) :
    transport v (k • φ) = k • transport v φ := rfl

theorem transport_pauliXZ_A (v : Vtx ↪ W) (a c : Bool) (φ : Ket W) :
    transport v (pauliXZ (v .A) (fun _ => a) (fun _ => c) φ) =
      pauliXZ (v .A') (fun _ => a) (fun _ => c) (transport v φ) := by
  have inj := v.injective
  funext y
  simp [transport, pauliXZ, loadIn_A, loadIn_update_A, loadIn_update,
    inj.eq_iff]

theorem transport_pauliXZ_B (v : Vtx ↪ W) (a c : Bool) (φ : Ket W) :
    transport v (pauliXZ (v .B) (fun _ => a) (fun _ => c) φ) =
      pauliXZ (v .B') (fun _ => a) (fun _ => c) (transport v φ) := by
  have inj := v.injective
  funext y
  simp [transport, pauliXZ, loadIn_B, loadIn_update_B, loadIn_update,
    inj.eq_iff]

theorem transport_sDag_B (v : Vtx ↪ W) (φ : Ket W) :
    transport v (sDagAt (v .B) (fun _ => true) φ) =
      sDagAt (v .B') (fun _ => true) (transport v φ) := by
  funext y
  simp [transport, sDagAt, loadIn_B]

theorem transport_swap (v : Vtx ↪ W) (φ : Ket W) :
    transport v (swapWires (v .A) (v .B) φ) = swapWires (v .A') (v .B') (transport v φ) := by
  have inj := v.injective
  funext y
  simp [transport, swapWires, loadIn_A, loadIn_B, loadIn_update_A, loadIn_update_B,
    loadIn_update, inj.eq_iff]

end Transport

section TMeasured

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Two placements of the rail swap graph glued output-to-input: the outputs
`A', B'` of the first swap are the inputs `A, B` of the second, and the two
graphs share no other vertex. -/
structure Glued (v₁ v₂ : Vtx ↪ W) : Prop where
  hA : v₂ .A = v₁ .A'
  hB : v₂ .B = v₁ .B'
  disj : ∀ i j, j ≠ .A → j ≠ .B → v₁ i ≠ v₂ j

/-- The measured `T`-correction gadget, Step 2 (`sec:t-measured`,
`fig:t-measured`): the measured rail swap with bit `x` (outcomes `o₁`), the
fixed gate `S†` on rail `B` (the vertex `B'` of the first swap, the input `B`
of the second), and the measured rail swap with bit `x` again (outcomes `o₂`). -/
noncomputable def tMeasured (v₁ v₂ : Vtx ↪ W) (x : Bool) (o₁ o₂ : Vtx → Bool) (ψ : Ket W) :
    Ket W :=
  measuredRailSwap v₂ x o₂ (sDagAt (v₁ .B') (fun _ => true) (measuredRailSwap v₁ x o₁ ψ))

/-- The live state moved from the input `A` of the first swap to the output
`A'` of the second swap, all other gadget vertices cleared:
`(live ψ)(y) = ψ(y')` where `y'` carries `y_{A''}` on `A` and `0` on every
other vertex of both swaps (and `y` elsewhere). -/
def live (v₁ v₂ : Vtx ↪ W) (ψ : Ket W) : Ket W := fun y =>
  ψ (loadIn v₁ (loadIn v₂ y false false) (y (v₂ .A')) false)

/-- The output rail of the first swap that carries the live state:
`A'` for `x = 0`, `B'` for `x = 1`. -/
def liveRail (x : Bool) : Rail := if x then .B else .A

/-- `a₁`: the `X` byproduct of the first swap on the live state. -/
def aOne (x : Bool) (o₁ : Vtx → Bool) : Bool := xExp x o₁ (liveRail x)

/-- `c₁`: the `Z` byproduct of the first swap on the live state. -/
def cOne (x : Bool) (o₁ : Vtx → Bool) : Bool := zExp x o₁ (liveRail x)

/-- `a₂`: the `X` byproduct of the second swap on the live state (output `A'`). -/
def aTwo (x : Bool) (o₂ : Vtx → Bool) : Bool := xExp x o₂ .A

/-- `c₂`: the `Z` byproduct of the second swap on the live state (output `A'`). -/
def cTwo (x : Bool) (o₂ : Vtx → Bool) : Bool := zExp x o₂ .A

/-- The final dummy bit `d`: the dummy `|0⟩` leaves the gadget as `|d⟩`. -/
def dOut (x : Bool) (o₁ o₂ : Vtx → Bool) : Bool :=
  xor (xExp x o₁ (liveRail x).other) (xExp x o₂ .B)

/-- The record-only phase of the measured `T` gadget (Step 2). -/
noncomputable def kappa (x : Bool) (o₁ o₂ : Vtx → Bool) : ℂ :=
  phase (recSign x o₁) * phase (recSign x o₂) * negI (xExp x o₁ .B) *
    phase (aOne x o₁ && cTwo x o₂) * phase (xExp x o₁ (liveRail x).other && zExp x o₂ .B)

theorem norm_negI (b : Bool) : ‖negI b‖ = 1 := by cases b <;> simp [negI]

theorem norm_phase (b : Bool) : ‖phase b‖ = 1 := by cases b <;> simp [phase]

theorem norm_kappa (x : Bool) (o₁ o₂ : Vtx → Bool) : ‖kappa x o₁ o₂‖ = 1 := by
  simp [kappa, norm_phase, norm_negI]

omit [DecidableEq W] [Fintype W] in
theorem sDag_false (w : W) (φ : Ket W) : sDagAt w (fun _ => false) φ = φ := by
  funext y; simp [sDagAt, negI]

omit [Fintype W] in
theorem loadIn_eq_update (v : Vtx ↪ W) (y : W → Bool) (a b : Bool) :
    loadIn v y a b =
      Function.update (Function.update (loadIn v y false false) (v .A) a) (v .B) b := by
  rw [loadIn_update_A, loadIn_update_B]

omit [Fintype W] in
theorem transport_transport {v₁ v₂ : Vtx ↪ W} (g : Glued v₁ v₂) (ψ : Ket W)
    (hψB : ∀ y : W → Bool, y (v₁ .B) = true → ψ y = 0) :
    transport v₂ (transport v₁ ψ) = ind (v₂ .B') false (live v₁ v₂ ψ) := by
  have inj := v₂.injective
  funext y
  simp only [transport, ind, live, ← g.hA, ← g.hB, loadIn_A, loadIn_B, loadIn_update]
  rw [loadIn_eq_update v₂ y, g.hA, g.hB, loadIn_update, loadIn_update]
  have hAB : v₂ .A' ≠ v₂ .B' := fun h => by simpa using inj h
  rw [Function.update_of_ne hAB]
  cases hb : y (v₂ .B')
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hψB _ (loadIn_B _ _ _ _)

omit [DecidableEq W] [Fintype W] in
theorem tm_fresh_left {v₁ v₂ : Vtx ↪ W} (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ i, i ≠ Vtx.A ∧ y (v₁ i) = true) ∨ (∃ j, y (v₂ j) = true) → ψ y = 0) :
    ∀ y : W → Bool, (∃ q ∈ fresh v₁, y q = true) → ψ y = 0 := by
  rintro y ⟨q, hq, hy⟩
  apply hψ
  left
  simp only [fresh, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, hy⟩

theorem msw_zero (v : Vtx ↪ W) (x : Bool) (o : Vtx → Bool) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ q ∈ fresh v, y q = true) → ψ y = 0) {w : W} (hw : ∀ i, v i ≠ w)
    (hz : ∀ y : W → Bool, y w = true → ψ y = 0) (y : W → Bool) (hy : y w = true) :
    measuredRailSwap v x o ψ y = 0 := by
  have key : ∀ a b, ψ (loadIn v y a b) = 0 := fun a b =>
    hz _ (by rw [loadIn_apply_out v hw]; exact hy)
  rw [measuredRailSwap_pauli v x o ψ hψ]
  cases x <;>
    simp [pauliXZ, swapIf, swapWires, transport, loadIn_update, key]

/-- `lem:t-measured`, Step 2 (`sec:t-measured`, `fig:t-measured`): two measured
rail swaps switched on the same bit `x` around a fixed `S†` on rail `B`.
Let the input `ψ` carry the live qubit on the vertex `A` of the first swap
(entangled with arbitrary other wires) and `|0⟩` on all other vertices of the
two swaps (the dummy `|0⟩` on rail `B` and the fresh vertices). Then for every
pair of outcome vectors `(o₁, o₂)` the post-measurement state is
`2^{-6} κ · (X^{a₁+a₂} Z^{c₁+c₂+a₁x} S†^{x} ψ_live on A'') ⊗ |d⟩ on B''`,
where `(a_k, c_k)` is the byproduct `eq:rail-swap` of rail swap `k` on the
live state (`aOne, cOne, aTwo, cTwo`), `A'', B''` are the outputs of the second
swap, `d = dOut x o₁ o₂`, and `κ = kappa x o₁ o₂` is a unit complex number
that depends only on the records. -/
theorem tMeasured_output {v₁ v₂ : Vtx ↪ W} (g : Glued v₁ v₂) (x : Bool) (o₁ o₂ : Vtx → Bool)
    (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ i, i ≠ Vtx.A ∧ y (v₁ i) = true) ∨ (∃ j, y (v₂ j) = true) →
      ψ y = 0) :
    tMeasured v₁ v₂ x o₁ o₂ ψ = ((1 / 64 : ℂ) * kappa x o₁ o₂) •
      ind (v₂ .B') (dOut x o₁ o₂)
        (pauliXZ (v₂ .A') (fun _ => xor (aOne x o₁) (aTwo x o₂))
          (fun _ => xor (xor (cOne x o₁) (cTwo x o₂)) (aOne x o₁ && x))
          (sDagAt (v₂ .A') (fun _ => x) (live v₁ v₂ ψ))) := by
  have inj₂ := v₂.injective
  have hψ1 := tm_fresh_left ψ hψ
  have hψB : ∀ y : W → Bool, y (v₁ .B) = true → ψ y = 0 :=
    fun y hy => hψ y (Or.inl ⟨.B, by decide, hy⟩)
  have hΦ : ∀ y : W → Bool, (∃ q ∈ fresh v₂, y q = true) →
      sDagAt (v₁ .B') (fun _ => true) (measuredRailSwap v₁ x o₁ ψ) y = 0 := by
    rintro y ⟨q, hq, hy⟩
    simp only [sDagAt]
    simp only [fresh, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [msw_zero v₁ x o₁ ψ hψ1 (fun i => g.disj i _ (by decide) (by decide))
        (fun y hy => hψ y (Or.inr ⟨_, hy⟩)) y hy, mul_zero]
  have hAB : v₂ .A' ≠ v₂ .B' := fun h => by simpa using inj₂ h
  have hBA : v₂ .B' ≠ v₂ .A' := fun h => by simpa using inj₂ h
  have hab : v₂ .A ≠ v₂ .B := fun h => by simpa using inj₂ h
  unfold tMeasured
  rw [measuredRailSwap_pauli v₂ x o₂ _ hΦ, measuredRailSwap_pauli v₁ x o₁ ψ hψ1]
  cases x
  · simp only [swapIf, Bool.false_eq_true, ↓reduceIte, ← g.hA, ← g.hB]
    simp only [sDagAt_smul, pauliXZ_smul, transport_smul, ind_smul, smul_smul,
      transport_sDag_B, transport_pauliXZ_A, transport_pauliXZ_B,
      transport_transport g ψ hψB, pauliXZ_ind, sDag_ind, pauliXZ_ind_ne hAB,
      pauliXZ_pauliXZ, sDag_false]
    simp only [kappa, dOut, aOne, aTwo, cOne, cTwo, liveRail, Rail.other, Bool.false_eq_true,
      ↓reduceIte, Bool.false_xor, Bool.and_false, Bool.xor_false]
    generalize recSign false o₁ = r₁
    generalize recSign false o₂ = r₂
    generalize xExp false o₁ .A = α₁
    generalize xExp false o₁ .B = α₂
    generalize xExp false o₂ .A = β₁
    generalize xExp false o₂ .B = β₂
    generalize zExp false o₂ .A = δ₁
    generalize zExp false o₂ .B = δ₂
    congr 1
    rw [Bool.and_comm δ₂ α₂]
    simp only [phase, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [swapIf, ↓reduceIte, ← g.hA, ← g.hB]
    simp only [sDagAt_smul, pauliXZ_smul, transport_smul, ind_smul, smul_smul,
      transport_sDag_B, transport_pauliXZ_A, transport_pauliXZ_B, transport_swap,
      swapWires_smul, swapWires_sDag', swapWires_pauliXZ hAB, swapWires_pauliXZ' hAB,
      swapWires_twice hAB,
      transport_transport g ψ hψB, pauliXZ_ind, pauliXZ_ind_ne hAB, sDag_ind_ne hAB,
      pauliXZ_pauliXZ, sDag_pauliXZ]
    simp only [kappa, dOut, aOne, aTwo, cOne, cTwo, liveRail, Rail.other, ↓reduceIte,
      Bool.false_xor, Bool.and_false, Bool.and_true]
    generalize recSign true o₁ = r₁
    generalize recSign true o₂ = r₂
    generalize xExp true o₁ .A = α₁
    generalize xExp true o₁ .B = α₂
    generalize xExp true o₂ .A = β₁
    generalize xExp true o₂ .B = β₂
    generalize zExp true o₁ .B = γ₂
    generalize zExp true o₂ .A = δ₁
    generalize zExp true o₂ .B = δ₂
    rw [Bool.xor_right_comm γ₂ α₂ δ₁]
    congr 1
    rw [Bool.and_comm δ₂ α₁]
    simp only [phase, Bool.false_eq_true, ↓reduceIte]
    ring

theorem norm_eighthRoot : ‖eighthRoot‖ = 1 := by
  have h : ‖eighthRoot‖ ^ 2 = 1 := by rw [← norm_pow, root_sq, Complex.norm_I]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem norm_omegaBar : ‖omegaBar‖ = 1 := by
  simp [omegaBar, norm_eighthRoot]

omit [Fintype W] in
theorem live_smul (v₁ v₂ : Vtx ↪ W) (k : ℂ) (φ : Ket W) :
    live v₁ v₂ (k • φ) = k • live v₁ v₂ φ := rfl

omit [Fintype W] in
theorem live_pauliXZ (v₁ v₂ : Vtx ↪ W) (a c : Bool) (φ : Ket W) :
    live v₁ v₂ (pauliXZ (v₁ .A) (fun _ => a) (fun _ => c) φ) =
      pauliXZ (v₂ .A') (fun _ => a) (fun _ => c) (live v₁ v₂ φ) := by
  funext y
  simp [live, pauliXZ, loadIn_A, loadIn_update_A, loadIn_update]

omit [Fintype W] in
theorem live_tAt (v₁ v₂ : Vtx ↪ W) (φ : Ket W) :
    live v₁ v₂ (tAt (v₁ .A) φ) = tAt (v₂ .A') (live v₁ v₂ φ) := by
  funext y
  simp [live, tAt, loadIn_A]

omit [Fintype W] in
/-- `S†^x T X^x Z^z = e^{-iπx/4} X^x Z^z T` on one wire (Step 1 of
`sec:t-measured`), with `e^{-iπ/4} = omegaBar`. -/
theorem sDag_tAt_pauliXZ (w : W) (x z : Bool) (φ : Ket W) :
    sDagAt w (fun _ => x) (tAt w (pauliXZ w (fun _ => x) (fun _ => z) φ)) =
      (if x then omegaBar else 1) • pauliXZ w (fun _ => x) (fun _ => z) (tAt w φ) := by
  have h := omegaBar_mul
  funext y
  simp only [sDagAt, tAt, pauliXZ, Pi.smul_apply, smul_eq_mul, Function.update_self]
  have h2 : omegaBar = -Complex.I * eighthRoot := rfl
  cases x <;> cases hy : y w <;> cases z <;> simp [negI, phase] <;>
    first
    | rw [← mul_assoc, h, one_mul]
    | (rw [h2]; ring)

/-- The incoming frame `x = x₀ + f_X` on which both rail swaps switch. -/
def xTot (fX x0 : Bool) : Bool := xor x0 fX

/-- The outgoing `X` frame of `lem:t-measured`: `f_X' = f_X + x₀ + a₁ + a₂`. -/
def fXnew (fX x0 : Bool) (o₁ o₂ : Vtx → Bool) : Bool :=
  xor (xor (xor fX x0) (aOne (xTot fX x0) o₁)) (aTwo (xTot fX x0) o₂)

/-- The outgoing `Z` frame of `lem:t-measured`:
`f_Z' = f_Z + z₀ + c₁ + c₂ + a₁ x`. -/
def fZnew (fX fZ x0 z0 : Bool) (o₁ o₂ : Vtx → Bool) : Bool :=
  xor (xor (xor (xor fZ z0) (cOne (xTot fX x0) o₁)) (cTwo (xTot fX x0) o₂))
    (aOne (xTot fX x0) o₁ && xTot fX x0)

/-- The record-only phase of the full measured `T` gadget: `κ` of Step 2,
the sign `(-1)^{z₀ f_X}` of Step 1, `e^{-iπx/4}`, and the sign of reordering
`X^a Z^c X^x Z^z`. -/
noncomputable def kappaT (fX x0 z0 : Bool) (o₁ o₂ : Vtx → Bool) : ℂ :=
  kappa (xTot fX x0) o₁ o₂ * phase (fX && z0) * (if xTot fX x0 then omegaBar else 1) *
    phase (xTot fX x0 &&
      xor (xor (cOne (xTot fX x0) o₁) (cTwo (xTot fX x0) o₂)) (aOne (xTot fX x0) o₁ && xTot fX x0))

theorem norm_kappaT (fX x0 z0 : Bool) (o₁ o₂ : Vtx → Bool) :
    ‖kappaT fX x0 z0 o₁ o₂‖ = 1 := by
  unfold kappaT
  split_ifs <;> simp [norm_kappa, norm_phase, norm_omegaBar]

omit [DecidableEq W] [Fintype W] in
theorem glued_ne_A {v₁ v₂ : Vtx ↪ W} (g : Glued v₁ v₂) (j : Vtx) : v₂ j ≠ v₁ .A := by
  have inj := v₁.injective
  cases j
  · rw [g.hA]; intro h; simpa using inj h
  · rw [g.hB]; intro h; simpa using inj h
  all_goals exact fun h => g.disj _ _ (by decide) (by decide) h.symm

/-- `lem:t-measured`. Let the live qubit enter with Pauli frame
`(f_X, f_Z)`, i.e. as `X^{f_X} Z^{f_Z} φ` on the vertex `A` of the first
swap (entangled with arbitrary other wires; all other gadget vertices
`|0⟩`), and let the gate teleportation through `T` (`lem:gate-teleport`)
with Bell outcome `(x₀, z₀)` have left `T X^{x₀} Z^{z₀} X^{f_X} Z^{f_Z} φ`.
Then the two measured rail swaps switched on `x = x₀ + f_X` around the fixed
`S†` on rail `B` output, for every pair of outcome vectors `(o₁, o₂)`,
`2^{-6} κ · (X^{f_X'} Z^{f_Z'} T φ on A'') ⊗ |d⟩ on B''` with
`f_X' = f_X + x₀ + a₁ + a₂` and `f_Z' = f_Z + z₀ + c₁ + c₂ + a₁ x`
(`fXnew`, `fZnew`), where `(a_k, c_k)` is the byproduct `eq:rail-swap` of rail
swap `k` on the live state, and `κ = kappaT …` (`‖κ‖ = 1`, `norm_kappaT`)
depends only on the records, not on `φ`.

Deviation: the `T` teleportation itself (Step 1) is not re-derived here; the
input is the state it leaves, as given by `lem:gate-teleport`. -/
theorem tMeasured_frame {v₁ v₂ : Vtx ↪ W} (g : Glued v₁ v₂) (fX fZ x0 z0 : Bool)
    (o₁ o₂ : Vtx → Bool) (φ : Ket W)
    (hφ : ∀ y : W → Bool, (∃ i, i ≠ Vtx.A ∧ y (v₁ i) = true) ∨ (∃ j, y (v₂ j) = true) →
      φ y = 0) :
    tMeasured v₁ v₂ (xTot fX x0) o₁ o₂
        (tAt (v₁ .A) (pauliXZ (v₁ .A) (fun _ => x0) (fun _ => z0)
          (pauliXZ (v₁ .A) (fun _ => fX) (fun _ => fZ) φ))) =
      ((1 / 64 : ℂ) * kappaT fX x0 z0 o₁ o₂) •
        ind (v₂ .B') (dOut (xTot fX x0) o₁ o₂)
          (pauliXZ (v₂ .A') (fun _ => fXnew fX x0 o₁ o₂) (fun _ => fZnew fX fZ x0 z0 o₁ o₂)
            (tAt (v₂ .A') (live v₁ v₂ φ))) := by
  have inj₁ := v₁.injective
  have hin : ∀ y : W → Bool,
      (∃ i, i ≠ Vtx.A ∧ y (v₁ i) = true) ∨ (∃ j, y (v₂ j) = true) →
      tAt (v₁ .A) (pauliXZ (v₁ .A) (fun _ => x0) (fun _ => z0)
        (pauliXZ (v₁ .A) (fun _ => fX) (fun _ => fZ) φ)) y = 0 := by
    intro y hy
    simp only [tAt, pauliXZ, Function.update_idem, Function.update_self]
    rw [hφ, mul_zero, mul_zero, mul_zero]
    rcases hy with ⟨i, hi, hy⟩ | ⟨j, hy⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      rw [Function.update_of_ne (fun h => hi (inj₁ h))]; exact hy
    · exact Or.inr ⟨j, by rw [Function.update_of_ne (glued_ne_A g j)]; exact hy⟩
  rw [tMeasured_output g _ o₁ o₂ _ hin, pauliXZ_pauliXZ, tAt_smul, live_smul, live_tAt,
    live_pauliXZ, sDagAt_smul, pauliXZ_smul, ind_smul, smul_smul]
  rw [show xor fX x0 = xTot fX x0 from Bool.xor_comm _ _, sDag_tAt_pauliXZ, pauliXZ_smul,
    ind_smul, smul_smul, pauliXZ_pauliXZ, ind_smul, smul_smul]
  congr 1
  · simp only [kappaT]
    ring
  · simp only [fXnew, fZnew, xTot]
    congr 3
    · funext _
      generalize aOne (xor x0 fX) o₁ = a
      generalize aTwo (xor x0 fX) o₂ = b
      cases x0 <;> cases fX <;> cases a <;> cases b <;> rfl
    · funext _
      generalize aOne (xor x0 fX) o₁ = a
      generalize cOne (xor x0 fX) o₁ = c
      generalize cTwo (xor x0 fX) o₂ = d
      cases x0 <;> cases fX <;> cases a <;> cases c <;> cases d <;> cases fZ <;> cases z0 <;> rfl

end TMeasured

section FrameRule

/-- `eq:rail-swap`, "written uniformly in `x`": a selected outcome is
`s_sel = s₀ + x (s₀ + s₁)`. -/
theorem select_eq (x s₀ s₁ : Bool) : (if x then s₁ else s₀) = xor s₀ (x && xor s₀ s₁) := by
  cases x <;> cases s₀ <;> cases s₁ <;> rfl

/-- `eq:rail-swap`: the `X` byproduct at every output, uniformly in `x`, has
degree at most two in `x` and the outcomes. -/
theorem xExp_uniform (x : Bool) (o : Vtx → Bool) (J : Rail) :
    xExp x o J = xor (o (bridge false J)) (x && xor (o (bridge false J)) (o (bridge true J))) := by
  cases J <;> cases x <;> simp [xExp, bridge]

/-- `eq:rail-swap`: the `Z` byproduct at every output, uniformly in `x`. -/
theorem zExp_uniform (x : Bool) (o : Vtx → Bool) (J : Rail) :
    zExp x o J = xor (zExp false o J) (x && xor (zExp false o J) (zExp true o J)) := by
  cases x <;> simp

/-- `app:frame-rule`, swap 1 (live state on `A`; `A - m₁ - A'` for `x = 0`,
`A - m₂ - B'` for `x = 1`):
`a₁ = s^{(1)}_{m₁} + x (s^{(1)}_{m₁} + s^{(1)}_{m₂})`. -/
theorem aOne_expand (x : Bool) (o : Vtx → Bool) :
    aOne x o = xor (o .m1) (x && xor (o .m1) (o .m2)) := by
  cases x <;> simp [aOne, xExp, liveRail, bridge]

/-- `app:frame-rule`, swap 1:
`c₁ = s^{(1)}_A + s^{(1)}_{m₂} + s^{(1)}_{m₃} + x (s^{(1)}_{m₁} + s^{(1)}_{m₂} + s^{(1)}_{m₃} + s^{(1)}_{m₄})`. -/
theorem cOne_expand (x : Bool) (o : Vtx → Bool) :
    cOne x o = xor (xor (xor (o .A) (o .m2)) (o .m3))
      (x && xor (xor (xor (o .m1) (o .m2)) (o .m3)) (o .m4)) := by
  cases x <;> simp only [cOne, zExp, liveRail, source, inVtx, cut1, cut2, Rail.other,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.xor_false]
  all_goals
    generalize o .A = a; generalize o .m1 = b; generalize o .m2 = c; generalize o .m3 = d
    generalize o .m4 = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- `app:frame-rule`, swap 2 (`A - m₁ - A'` for `x = 0`, `B - m₃ - A'` for
`x = 1`): `a₂ = s^{(2)}_{m₁} + x (s^{(2)}_{m₁} + s^{(2)}_{m₃})`. -/
theorem aTwo_expand (x : Bool) (o : Vtx → Bool) :
    aTwo x o = xor (o .m1) (x && xor (o .m1) (o .m3)) := by
  cases x <;> simp [aTwo, xExp, bridge]

/-- `app:frame-rule`, swap 2:
`c₂ = s^{(2)}_A + s^{(2)}_{m₂} + s^{(2)}_{m₃} + x (s^{(2)}_A + s^{(2)}_B + s^{(2)}_{m₁} + s^{(2)}_{m₂} + s^{(2)}_{m₃} + s^{(2)}_{m₄})`. -/
theorem cTwo_expand (x : Bool) (o : Vtx → Bool) :
    cTwo x o = xor (xor (xor (o .A) (o .m2)) (o .m3))
      (x && xor (xor (xor (xor (xor (o .A) (o .B)) (o .m1)) (o .m2)) (o .m3)) (o .m4)) := by
  cases x <;> simp only [cTwo, zExp, source, inVtx, cut1, cut2, Rail.other,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.xor_false]
  all_goals
    generalize o .A = a; generalize o .B = a'; generalize o .m1 = b; generalize o .m2 = c
    generalize o .m3 = d; generalize o .m4 = e
    cases a <;> cases a' <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- `app:frame-rule`, "The two sources of `x` in `f_Z'`": since `x² = x`,
`a₁ x = x s^{(1)}_{m₂}`. -/
theorem aOne_mul_x (x : Bool) (o : Vtx → Bool) : (aOne x o && x) = (x && o .m2) := by
  rw [aOne_expand]
  cases x <;> cases o .m1 <;> cases o .m2 <;> rfl

/-- The variables of the frame update: the incoming frame `(f_X, f_Z)`, the
Bell outcome `(x₀, z₀)`, and the outcomes `s^{(k)}_v` of the measured vertices
`v` of rail swap `k ∈ {1, 2}` (`k = 0, 1` here). -/
inductive FVar
  | fX
  | fZ
  | x0
  | z0
  | s (k : Fin 2) (v : Vtx)
  deriving DecidableEq

/-- The outcomes of rail swap `k` under a valuation `ρ`. -/
def outcomes (ρ : FVar → Bool) (k : Fin 2) : Vtx → Bool := fun v => ρ (.s k v)

/-- `app:frame-rule`, final form of `f_X'` as a polynomial over `𝔽₂`:
`f_X + x₀ + s^{(1)}_{m₁} + s^{(2)}_{m₁}
  + (x₀ + f_X)(s^{(1)}_{m₁} + s^{(1)}_{m₂} + s^{(2)}_{m₁} + s^{(2)}_{m₃})`. -/
def fXPoly : Poly FVar :=
  [[.fX], [.x0], [.s 0 .m1], [.s 1 .m1]] ++
    mul [[.x0], [.fX]] [[.s 0 .m1], [.s 0 .m2], [.s 1 .m1], [.s 1 .m3]]

/-- `app:frame-rule`, final form of `f_Z'` as a polynomial over `𝔽₂`:
`f_Z + z₀ + s^{(1)}_A + s^{(1)}_{m₂} + s^{(1)}_{m₃} + s^{(2)}_A + s^{(2)}_{m₂} + s^{(2)}_{m₃}
  + (x₀ + f_X)(s^{(1)}_{m₁} + s^{(1)}_{m₃} + s^{(1)}_{m₄} + s^{(2)}_A + s^{(2)}_B
     + s^{(2)}_{m₁} + s^{(2)}_{m₂} + s^{(2)}_{m₃} + s^{(2)}_{m₄})`. -/
def fZPoly : Poly FVar :=
  [[.fZ], [.z0], [.s 0 .A], [.s 0 .m2], [.s 0 .m3], [.s 1 .A], [.s 1 .m2], [.s 1 .m3]] ++
    mul [[.x0], [.fX]]
      [[.s 0 .m1], [.s 0 .m3], [.s 0 .m4], [.s 1 .A], [.s 1 .B], [.s 1 .m1], [.s 1 .m2],
        [.s 1 .m3], [.s 1 .m4]]

/-- `app:frame-rule`, "Final form" of `f_X'`: substituting the expanded
byproducts and `x = x₀ + f_X` into `f_X' = f_X + x₀ + a₁ + a₂` gives
`fXPoly`. -/
theorem eval_fXPoly (ρ : FVar → Bool) :
    eval fXPoly ρ = fXnew (ρ .fX) (ρ .x0) (outcomes ρ 0) (outcomes ρ 1) := by
  simp only [fXPoly, fXnew, xTot, aOne_expand, aTwo_expand, outcomes, eval_add, eval_mul]
  simp only [eval, List.foldr, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false]
  generalize ρ .fX = f; generalize ρ .x0 = x
  generalize ρ (.s 0 .m1) = a; generalize ρ (.s 0 .m2) = b
  generalize ρ (.s 1 .m1) = c; generalize ρ (.s 1 .m3) = d
  cases f <;> cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `app:frame-rule`, "Final form" of `f_Z'`: substituting the expanded
byproducts, `x = x₀ + f_X` and the cancellation `a₁ x = x s^{(1)}_{m₂}` into
`f_Z' = f_Z + z₀ + c₁ + c₂ + a₁ x` gives `fZPoly`. -/
theorem eval_fZPoly (ρ : FVar → Bool) :
    eval fZPoly ρ =
      fZnew (ρ .fX) (ρ .fZ) (ρ .x0) (ρ .z0) (outcomes ρ 0) (outcomes ρ 1) := by
  simp only [fZPoly, fZnew, xTot, aOne_mul_x, cOne_expand, cTwo_expand, outcomes, eval_add,
    eval_mul]
  simp only [eval, List.foldr, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false]
  generalize ρ .fX = f; generalize ρ .x0 = x; generalize ρ .fZ = fz; generalize ρ .z0 = z
  generalize ρ (.s 0 .A) = a₀; generalize ρ (.s 0 .m1) = a₁; generalize ρ (.s 0 .m2) = a₂
  generalize ρ (.s 0 .m3) = a₃; generalize ρ (.s 0 .m4) = a₄
  generalize ρ (.s 1 .A) = b₀; generalize ρ (.s 1 .B) = b₅; generalize ρ (.s 1 .m1) = b₁
  generalize ρ (.s 1 .m2) = b₂; generalize ρ (.s 1 .m3) = b₃; generalize ρ (.s 1 .m4) = b₄
  revert f x fz z a₀ a₁ a₂ a₃ a₄ b₀ b₅ b₁ b₂ b₃ b₄
  decide

/-- `lem:t-measured`, degree claim: `f_X'` has degree at most `2` over `𝔽₂`
in `(f_X, f_Z, x₀, z₀)` and the rail-swap outcomes. -/
theorem degree_fXPoly : degreeLE fXPoly 2 := by
  unfold degreeLE fXPoly; decide

/-- `lem:t-measured`, degree claim: `f_Z'` has degree at most `2`. -/
theorem degree_fZPoly : degreeLE fZPoly 2 := by
  unfold degreeLE fZPoly; decide

/-- `lem:t-measured`, degree claim, as stated: each of `f_X', f_Z'` is a
polynomial function of degree at most `2` over `𝔽₂` of the incoming frame,
the Bell outcome, and the rail-swap outcomes. -/
theorem frame_degree_two :
    (∃ p : Poly FVar, degreeLE p 2 ∧
        ∀ ρ, eval p ρ = fXnew (ρ .fX) (ρ .x0) (outcomes ρ 0) (outcomes ρ 1)) ∧
      (∃ p : Poly FVar, degreeLE p 2 ∧
        ∀ ρ, eval p ρ = fZnew (ρ .fX) (ρ .fZ) (ρ .x0) (ρ .z0) (outcomes ρ 0) (outcomes ρ 1)) :=
  ⟨⟨fXPoly, degree_fXPoly, eval_fXPoly⟩, ⟨fZPoly, degree_fZPoly, eval_fZPoly⟩⟩

end FrameRule

end DepthReduction.Manuscript.Measured
