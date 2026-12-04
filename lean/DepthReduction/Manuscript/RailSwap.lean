module

public import DepthReduction.Manuscript.Basic

/-! # The coherent rail swap (`sec:coherent`, `app:coherent-rail-swap`)

Formalization of the graph-state rail swap of the manuscript
(arXiv v1, `construction.tex` §`sec:coherent` and
`appendix.tex` §`app:coherent-rail-swap`).

* Edge polynomials as `Bank.Poly`: the straight graph `G₀`, the crossed graph
  `G₁`, and the switch graph `G_sw = (y_A + y_B)(y_{A'} + y_{B'})`, with the
  identity `G₀ + G₁ = G_sw` (`switch_identity`) and the toggle
  `G₀ + x G_sw = G_x` (`toggle`).
* The coherent rail swap on three columns `k = 0, 1, 2` of two vertices
  `A_k, B_k`, placed on an arbitrary wire type `W` (spectators included) by an
  embedding `v : Fin 3 × Rail ↪ W`: Hadamards on the fresh columns `1, 2`
  (`H|0⟩ = |+⟩`), the Boolean phase `(-1)^{R}` (`NativeBank.action`), and
  readout Hadamards on columns `0, 1` whose values stay on the wires as the
  records. The switch coefficient `x` may be any Boolean polynomial `f` of
  wires outside the gadget (the coherent version).
* `railSwap_pauli`: in the branch with records `r = (r_{A₀}, r_{B₀}, r_{A₁}, r_{B₁})`
  the output on `(A₂, B₂)` is `¼ (X^{r_{A₁}}Z^{r_{A₀}} ⊗ X^{r_{B₁}}Z^{r_{B₀}})|ψ⟩` for
  `x = 0` and `¼ (X^{r_{A₁}}Z^{r_{B₀}} ⊗ X^{r_{B₁}}Z^{r_{A₀}}) SWAP |ψ⟩` for
  `x = 1`, for any input entangled with any spectator register.

Conventions. Kets are amplitude functions (`Ket W = (W → Bool) → ℂ`).
`pauliXZ w a c` is the operator `X^a Z^c` on wire `w` (first `Z^c`, then
`X^a`), with exponents given as functions of the basis configuration, so that
a Pauli controlled by record wires is the same object as a classical one.
-/

@[expose] public section

namespace DepthReduction.Manuscript.RailSwap

open DepthReduction.Circuit DepthReduction.Bank
open DepthReduction.Slots (scale phase scale_sq)

/-- The two rails `A` and `B`. -/
inductive Rail
  | A
  | B
  deriving DecidableEq, Repr

instance : Fintype Rail := ⟨{.A, .B}, fun i => by cases i <;> simp⟩

namespace Rail

/-- The other rail. -/
def other : Rail → Rail
  | A => B
  | B => A

@[simp] theorem other_A : other A = B := rfl
@[simp] theorem other_B : other B = A := rfl

end Rail

section Graph

variable {α : Type*}

/-- The straight hop graph `G₀(y) = y_A y_{A'} + y_B y_{B'}`. -/
def straight (a b a' b' : α) : Poly α := [[a, a'], [b, b']]

/-- The crossed hop graph `G₁(y) = y_A y_{B'} + y_B y_{A'}`. -/
def crossed (a b a' b' : α) : Poly α := [[a, b'], [b, a']]

/-- The switch graph `G_sw(y) = (y_A + y_B)(y_{A'} + y_{B'})`, the complete
bipartite graph `K_{2,2}` across the hop, as a product of two linear forms. -/
def switchGraph (a b a' b' : α) : Poly α := mul (lit a ++ lit b) (lit a' ++ lit b')

/-- The constant polynomial `x ∈ 𝔽₂` (the empty monomial when `x = 1`). -/
def const (x : Bool) : Poly α := if x then [[]] else []

@[simp] theorem eval_straight (a b a' b' : α) (y : α → Bool) :
    eval (straight a b a' b') y = xor (y a && y a') (y b && y b') := by
  simp [straight, eval]

@[simp] theorem eval_crossed (a b a' b' : α) (y : α → Bool) :
    eval (crossed a b a' b') y = xor (y a && y b') (y b && y a') := by
  simp [crossed, eval]

@[simp] theorem eval_switchGraph (a b a' b' : α) (y : α → Bool) :
    eval (switchGraph a b a' b') y = (xor (y a) (y b) && xor (y a') (y b')) := by
  simp [switchGraph, eval_mul, eval_add, eval_lit]

@[simp] theorem eval_const (x : Bool) (y : α → Bool) : eval (const x : Poly α) y = x := by
  cases x <;> simp [const, eval]

/-- `sec:coherent`, the switch graph: `G₀(y) + G₁(y) = G_sw(y) = (y_A + y_B)(y_{A'} + y_{B'})`,
as an identity of `Bank.Poly` evaluations over `𝔽₂`. -/
theorem switch_identity (a b a' b' : α) (y : α → Bool) :
    eval (straight a b a' b' ++ crossed a b a' b') y = eval (switchGraph a b a' b') y := by
  simp only [eval_add, eval_straight, eval_crossed, eval_switchGraph]
  cases y a <;> cases y b <;> cases y a' <;> cases y b' <;> rfl

/-- `sec:coherent`, edge toggling (`fig:edge-toggle`): the phase
`(-1)^{G₀ + x G_sw}` is the straight graph for `x = 0` and the crossed graph
for `x = 1`. -/
theorem toggle (a b a' b' : α) (x : Bool) (y : α → Bool) :
    eval (straight a b a' b' ++ mul (const x) (switchGraph a b a' b')) y =
      eval (if x then crossed a b a' b' else straight a b a' b') y := by
  cases x
  · simp [eval_add, eval_mul]
  · simp only [eval_add, eval_mul, eval_const, Bool.true_and, ← switch_identity, ↓reduceIte]
    cases eval (straight a b a' b') y <;> cases eval (crossed a b a' b') y <;> rfl

end Graph

section Wires

variable {W : Type*} [DecidableEq W]

theorem act_H_apply (q : W) (ψ : Ket W) (x : W → Bool) :
    (Gate.H q).act ψ x =
      scale * (ψ (Function.update x q false) + phase (x q) * ψ (Function.update x q true)) := rfl

/-- Clear the wires of `l` to `0`. -/
def clear (l : List W) (x : W → Bool) : W → Bool := fun w => if w ∈ l then false else x w

/-- Hadamards on fresh wires (`H|0⟩ = |+⟩`). -/
theorem sweep_fresh (l : List W) (nd : l.Nodup) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ q ∈ l, y q = true) → ψ y = 0) (x : W → Bool) :
    sweep (l.map Gate.H) ψ x = scale ^ l.length * ψ (clear l x) := by
  induction l generalizing ψ x with
  | nil =>
    have : clear [] x = x := funext fun w => by simp [clear]
    simp [this]
  | cons q l ih =>
    have hq : q ∉ l := (List.nodup_cons.mp nd).1
    rw [List.map_cons, sweep_cons]
    have top (y : W → Bool) : ψ (Function.update y q true) = 0 :=
      hψ (Function.update y q true) ⟨q, by simp, by simp⟩
    have fresh : ∀ y : W → Bool, (∃ q' ∈ l, y q' = true) → (Gate.H q).act ψ y = 0 := by
      intro y ⟨q', hq', hy⟩
      have hne : q' ≠ q := fun e => hq (e ▸ hq')
      rw [act_H_apply, top, hψ (Function.update y q false)
        ⟨q', by simp [hq'], by rw [Function.update_of_ne hne]; exact hy⟩]
      ring
    rw [ih (List.nodup_cons.mp nd).2 _ fresh, act_H_apply, top]
    have : Function.update (clear l x) q false = clear (q :: l) x := by
      funext w
      by_cases h : w = q
      · subst h; simp [clear]
      · simp [clear, h]
    rw [this, List.length_cons, pow_succ]
    ring

/-- Four Hadamard readouts on distinct wires, in kernel form. -/
theorem sweep_four (a b c d : W) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (Φ : Ket W) (z : W → Bool) :
    sweep ([a, b, c, d].map Gate.H) Φ z =
      (1 / 4 : ℂ) * ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
        phase (z a && b₁) * phase (z b && b₂) * phase (z c && b₃) * phase (z d && b₄) *
          Φ (Function.update (Function.update (Function.update (Function.update z d b₄) c b₃)
            b b₂) a b₁) := by
  have h4 : (1 / 4 : ℂ) = scale ^ 4 := by
    rw [show scale ^ 4 = (scale * scale) ^ 2 by ring, scale_sq]; norm_num
  simp only [List.map_cons, List.map_nil, sweep_cons, sweep_nil, act_H_apply,
    Fintype.sum_bool, Function.update_of_ne hab, Function.update_of_ne hac,
    Function.update_of_ne had, Function.update_of_ne hbc, Function.update_of_ne hbd,
    Function.update_of_ne hcd, Bool.and_true, Bool.and_false]
  rw [h4]
  simp only [phase, Bool.false_eq_true, ↓reduceIte]
  ring

end Wires

section Paulis

variable {W : Type*} [DecidableEq W]

/-- The Pauli `X^a Z^c` on wire `w` (`Z^c` first, then `X^a`):
`(X^a Z^c φ)(y) = (-1)^{c·(y_w + a)} φ(y + a e_w)`.
The exponents are functions of the basis configuration `y`; when they do not
read `w`, this is the Pauli controlled by the wires they read (for instance a
Pauli whose exponents are record bits). -/
def pauliXZ (w : W) (a c : (W → Bool) → Bool) (φ : Ket W) : Ket W := fun y =>
  phase (c y && xor (y w) (a y)) * φ (Function.update y w (xor (y w) (a y)))

/-- The two-qubit `SWAP` of the wires `u, u'`. -/
def swapWires (u u' : W) (φ : Ket W) : Ket W := fun y =>
  φ (Function.update (Function.update y u (y u')) u' (y u))

/-- `(-i)^b`, the eigenvalue of `S†` on `|b⟩`. -/
noncomputable def negI (b : Bool) : ℂ := if b then -Complex.I else 1

/-- The gate `S†^{x}` on wire `w`, with `x` a function of the configuration
(an `x`-controlled `S†` when `x` does not read `w`):
`(S†^x φ)(y) = (-i)^{x·y_w} φ(y)`. -/
noncomputable def sDagAt (w : W) (x : (W → Bool) → Bool) (φ : Ket W) : Ket W := fun y =>
  negI (x y && y w) * φ y

/-- The gate `T` on wire `w`: `(T φ)(y) = ω^{y_w} φ(y)`, `ω = e^{iπ/4}` (`eighthRoot`). -/
noncomputable def tAt (w : W) (φ : Ket W) : Ket W := fun y =>
  (if y w then eighthRoot else 1) * φ y

theorem tAt_eq_act (w : W) (φ : Ket W) : tAt w φ = (Gate.T w).act φ := rfl

/-- `S³ = S†` on the native gate set: three `S` gates on `w` act as `sDagAt w 1`. -/
theorem sweep_sss (w : W) (φ : Ket W) :
    sweep [Gate.S w, Gate.S w, Gate.S w] φ = sDagAt w (fun _ => true) φ := by
  funext y
  simp only [sweep_cons, sweep_nil, Gate.act, sDagAt, negI, Bool.true_and]
  cases y w
  · simp
  · simp only [↓reduceIte]
    rw [← mul_assoc, ← mul_assoc, show Complex.I * Complex.I * Complex.I = -Complex.I by
      rw [Complex.I_mul_I]; ring]

end Paulis

section Layers

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- One native layer of Hadamards on the wires of `l`. -/
noncomputable def hLayer (l : List W) : Program W :=
  [TerminalChain.boundary (fun w => decide (w ∈ l))]

theorem depth_hLayer (l : List W) : depth (hLayer l) = 1 := rfl

theorem run_hLayer (l : List W) (nd : l.Nodup) (ψ : Ket W) :
    run (hLayer l) ψ = sweep (l.map Gate.H) ψ := by
  rw [hLayer, boundary_sweep, sweep_hadamards _ nd]

end Layers

set_option linter.unusedSimpArgs false in
/-- The Boolean sum behind the coherent rail swap: summing the two
column-`1` records out of the phase `R` forces column `0` to the routed
values. -/
theorem hop_sum (p q u₁ u₂ w₁ w₂ x : Bool) (g : Bool → Bool → ℂ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
      phase (p && b₁) * phase (q && b₂) * phase (u₁ && b₃) * phase (u₂ && b₄) *
        (phase (b₁ && b₃ ^^ b₂ && b₄ ^^ x && ((b₁ ^^ b₂) && (b₃ ^^ b₄)) ^^
          (b₃ && w₁ ^^ b₄ && w₂)) * (1 / 4 * g b₁ b₂)) =
      phase (p && (if x then u₂ ^^ w₂ else u₁ ^^ w₁)) *
        phase (q && (if x then u₁ ^^ w₁ else u₂ ^^ w₂)) *
          g (if x then u₂ ^^ w₂ else u₁ ^^ w₁) (if x then u₁ ^^ w₁ else u₂ ^^ w₂) := by
  simp only [Fintype.sum_bool]
  cases p <;> cases q <;> cases x <;> cases u₁ <;> cases u₂ <;> cases w₁ <;> cases w₂ <;>
    simp only [phase, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.xor_true,
      Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> ring

section Swap

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The wires `A_k, B_k, A_{k'}, B_{k'}` of the columns `k, k'` of a
three-column rail swap placed on the wires `W` by `v`. -/
def cols (v : Fin 3 × Rail ↪ W) (k k' : Fin 3) : List W :=
  [v (k, .A), v (k, .B), v (k', .A), v (k', .B)]

/-- The Boolean phase `R(x,y)` of `app:coherent-rail-swap`, with the switch
coefficient `x` replaced by a Boolean polynomial `f`:
the straight hop `0 → 1`, plus `f · G_sw` on the hop `0 → 1`, plus the
straight hop `1 → 2`. -/
def hopPoly (v : Fin 3 × Rail ↪ W) (f : Poly W) : Poly W :=
  straight (v (0, .A)) (v (0, .B)) (v (1, .A)) (v (1, .B)) ++
    mul f (switchGraph (v (0, .A)) (v (0, .B)) (v (1, .A)) (v (1, .B))) ++
    straight (v (1, .A)) (v (1, .B)) (v (2, .A)) (v (2, .B))

/-- The coherent rail swap of `app:coherent-rail-swap` as an operator:
Hadamards on columns `1, 2` (fresh vertices `H|0⟩ = |+⟩`), the Boolean
phase `(-1)^{R}`, then the readout Hadamards on columns `0, 1`, whose values
stay on the wires as the records. -/
noncomputable def railSwap (v : Fin 3 × Rail ↪ W) (f : Poly W) (ψ : Ket W) : Ket W :=
  run (hLayer (cols v 0 1)) (NativeBank.action (hopPoly v f) (run (hLayer (cols v 1 2)) ψ))

/-- The value routed to the column-`0` vertex of rail `J`: the parity
`y_{J'_1} + y_{J'_2}` with `J' = J` (straight, `x = 0`) or the other rail
(crossed, `x = 1`). -/
def feed (v : Fin 3 × Rail ↪ W) (x : Bool) (z : W → Bool) (J : Rail) : Bool :=
  xor (z (v (1, if x then J.other else J))) (z (v (2, if x then J.other else J)))

/-- Column `0` set to `(p, q)`, columns `1, 2` cleared. -/
def pullWith (v : Fin 3 × Rail ↪ W) (z : W → Bool) (p q : Bool) : W → Bool := fun w =>
  if w = v (0, .A) then p else if w = v (0, .B) then q else clear (cols v 1 2) z w

/-- The input configuration that feeds the output configuration `z`. -/
def pull (v : Fin 3 × Rail ↪ W) (x : Bool) (z : W → Bool) : W → Bool :=
  pullWith v z (feed v x z .A) (feed v x z .B)

theorem cols_nodup (v : Fin 3 × Rail ↪ W) {k k' : Fin 3} (h : k ≠ k') : (cols v k k').Nodup := by
  simp [cols, v.injective.eq_iff, h, h.symm]

/-- Pointwise action of the coherent rail swap (`app:coherent-rail-swap`)
on any state that is fresh (`|0⟩`) on columns `1, 2`, for any switch
polynomial `f` that reads none of the gadget's wires: with `x = f(z)`,
`(railSwap ψ)(z) = ¼ (-1)^{z_{A_0} feed_A + z_{B_0} feed_B} ψ(pull z)`. -/
theorem railSwap_apply (v : Fin 3 × Rail ↪ W) (f : Poly W) (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w)
    (ψ : Ket W) (hψ : ∀ y : W → Bool, (∃ q ∈ cols v 1 2, y q = true) → ψ y = 0)
    (z : W → Bool) :
    railSwap v f ψ z =
      (1 / 4 : ℂ) * phase (z (v (0, .A)) && feed v (eval f z) z .A) *
        phase (z (v (0, .B)) && feed v (eval f z) z .B) * ψ (pull v (eval f z) z) := by
  have inj := v.injective
  have h4 : scale ^ 4 = (1 / 4 : ℂ) := by
    rw [show scale ^ 4 = (scale * scale) ^ 2 by ring, scale_sq]; norm_num
  have hfz : ∀ (y : W → Bool) (i : Fin 3 × Rail) (b : Bool),
      eval f (Function.update y (v i) b) = eval f y := by
    intro y i b
    apply readsOutside_eval (fun w => decide (w = v i)) f
    · intro t ht w hw; simpa using (hf t ht w hw i).symm
    · intro w hw
      have : w ≠ v i := by simpa using hw
      simp [Function.update_of_ne this]
  have hclr : ∀ b₁ b₂ b₃ b₄ : Bool,
      clear (cols v 1 2) (Function.update (Function.update (Function.update
        (Function.update z (v (1, .B)) b₄) (v (1, .A)) b₃) (v (0, .B)) b₂) (v (0, .A)) b₁) =
        pullWith v z b₁ b₂ := by
    intro b₁ b₂ b₃ b₄
    funext w
    simp only [clear, pullWith, cols, Function.update_apply, List.mem_cons, List.not_mem_nil]
    by_cases e0A : w = v (0, .A)
    · subst e0A; simp [inj.eq_iff]
    by_cases e0B : w = v (0, .B)
    · subst e0B; simp [inj.eq_iff]
    by_cases e1A : w = v (1, .A)
    · subst e1A; simp [inj.eq_iff]
    by_cases e1B : w = v (1, .B)
    · subst e1B; simp [inj.eq_iff]
    simp [e0A, e0B, e1A, e1B]
  unfold railSwap
  rw [run_hLayer _ (cols_nodup v (by decide)), cols,
    sweep_four _ _ _ _ (by simp [inj.eq_iff]) (by simp [inj.eq_iff]) (by simp [inj.eq_iff])
      (by simp [inj.eq_iff]) (by simp [inj.eq_iff]) (by simp [inj.eq_iff])]
  simp only [NativeBank.action, run_hLayer _ (cols_nodup v (by decide : (1 : Fin 3) ≠ 2)),
    sweep_fresh _ (cols_nodup v (by decide : (1 : Fin 3) ≠ 2)) ψ hψ, hclr, h4]
  simp only [show (cols v 1 2).length = 4 from rfl, h4, hopPoly, eval_add, eval_mul,
    eval_straight, eval_switchGraph, hfz, Function.update_apply, inj.eq_iff, Prod.mk.injEq,
    Fin.reduceEq, reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, Fin.isValue]
  rw [hop_sum]
  cases eval f z <;> simp [pull, feed] <;> ring

/-- Moving column `0` to column `2`: `(transport ψ)(y) = ψ(y')` where `y'`
carries `(y_{A₂}, y_{B₂})` on column `0` and `0` on columns `1, 2`. This is the
input two-qubit state, still entangled with all other wires, placed on the
output vertices `(A₂, B₂)`. -/
def transport (v : Fin 3 × Rail ↪ W) (ψ : Ket W) : Ket W := fun y =>
  ψ (pullWith v y (y (v (2, .A))) (y (v (2, .B))))

theorem pullWith_update (v : Fin 3 × Rail ↪ W) (y : W → Bool) {k : Fin 3} (hk : k ≠ 0)
    (J : Rail) (b p q : Bool) :
    pullWith v (Function.update y (v (k, J)) b) p q = pullWith v y p q := by
  have inj := v.injective
  funext w
  by_cases hw : w = v (k, J)
  · subst hw
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl <;> cases J <;> simp [pullWith, clear, cols, inj.eq_iff]
  · simp only [pullWith, clear, Function.update_of_ne hw]

/-- `app:coherent-rail-swap`, Pauli form, coherent version. For every input
`ψ` that is fresh (`|0⟩`) on columns `1, 2` — the two-qubit input on
`(A₀, B₀)` may be entangled with any spectator wires, including the wires
read by `f` — and every switch polynomial `f` reading none of the six
vertices, the output in the branch with records
`r = (r_{A₀}, r_{B₀}, r_{A₁}, r_{B₁})` (the values of columns `0, 1`) and switch
value `x = f(y)` is
* `x = 0`: `¼ (X^{r_{A₁}} Z^{r_{A₀}} ⊗ X^{r_{B₁}} Z^{r_{B₀}}) |ψ⟩` on `(A₂, B₂)`;
* `x = 1`: `¼ (X^{r_{A₁}} Z^{r_{B₀}} ⊗ X^{r_{B₁}} Z^{r_{A₀}}) SWAP |ψ⟩` on `(A₂, B₂)`.
The record-only scalar of the paper is the constant `¼ = 2^{-2}` (the
normalisation of the four readout Hadamards). The Paulis are controlled by
the record wires, so this is an identity of kets in every branch at once. -/
theorem railSwap_pauli (v : Fin 3 × Rail ↪ W) (f : Poly W) (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w)
    (ψ : Ket W) (hψ : ∀ y : W → Bool, (∃ q ∈ cols v 1 2, y q = true) → ψ y = 0)
    (z : W → Bool) :
    railSwap v f ψ z = (1 / 4 : ℂ) *
      (if eval f z then
        pauliXZ (v (2, .A)) (fun y => y (v (1, .A))) (fun y => y (v (0, .B)))
          (pauliXZ (v (2, .B)) (fun y => y (v (1, .B))) (fun y => y (v (0, .A)))
            (swapWires (v (2, .A)) (v (2, .B)) (transport v ψ)))
      else
        pauliXZ (v (2, .A)) (fun y => y (v (1, .A))) (fun y => y (v (0, .A)))
          (pauliXZ (v (2, .B)) (fun y => y (v (1, .B))) (fun y => y (v (0, .B)))
            (transport v ψ))) z := by
  have inj := v.injective
  rw [railSwap_apply v f hf ψ hψ]
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  cases eval f z <;>
    simp [pauliXZ, swapWires, transport, pull, feed, pullWith_update v _ h2,
      Function.update_apply, inj.eq_iff, Bool.xor_comm] <;> ring

/-- `app:coherent-rail-swap` for a classical switch bit `x` (`f = x`
constant): the statement of the appendix verbatim, branch by branch. -/
theorem railSwap_classical (v : Fin 3 × Rail ↪ W) (x : Bool) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ q ∈ cols v 1 2, y q = true) → ψ y = 0) (z : W → Bool) :
    railSwap v (const x) ψ z = (1 / 4 : ℂ) *
      (if x then
        pauliXZ (v (2, .A)) (fun y => y (v (1, .A))) (fun y => y (v (0, .B)))
          (pauliXZ (v (2, .B)) (fun y => y (v (1, .B))) (fun y => y (v (0, .A)))
            (swapWires (v (2, .A)) (v (2, .B)) (transport v ψ)))
      else
        pauliXZ (v (2, .A)) (fun y => y (v (1, .A))) (fun y => y (v (0, .A)))
          (pauliXZ (v (2, .B)) (fun y => y (v (1, .B))) (fun y => y (v (0, .B)))
            (transport v ψ))) z := by
  rw [railSwap_pauli v _ (by cases x <;> simp [const]) ψ hψ z, eval_const]

end Swap

end DepthReduction.Manuscript.RailSwap
