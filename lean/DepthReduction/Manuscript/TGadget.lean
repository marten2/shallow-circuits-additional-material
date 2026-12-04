module

public import DepthReduction.Manuscript.RailSwap
public import DepthReduction.Teleportation

/-! # The coherent `T` correction (`sec:hdh`, `lem:coherent-gadget`)

Formalization of the five-column Hadamard–diagonal–Hadamard gadget of the
manuscript (arXiv v1, `construction.tex` §`sec:hdh` and
`lem:coherent-gadget`).

The gadget lives on columns `k = 0, …, 4` of two vertices `(A_k, B_k)`, placed
on an arbitrary wire type `W` by an embedding `v : Fin 5 × Rail ↪ W`; all other
wires of `W` (earlier records `R`, references, spectators) are untouched. The
circuit is
`U = H_{cols 0–3} · D_sw · (-1)^{Q₀} · S†_{B₂} · H_{cols 1–4}`, with

* `Q₀(y) = Σ_{k=0}^{3} (y_{A_k} y_{A_{k+1}} + y_{B_k} y_{B_{k+1}})` (`q0`),
* `D_sw = (-1)^{f · G_sw}`, `G_sw = Σ_{k∈{0,2}} (y_{A_k}+y_{B_k})(y_{A_{k+1}}+y_{B_{k+1}})`
  (`gsw`), where the switch bit is a Boolean polynomial `f` (the incoming
  frame `f_X(R)`) of wires outside the gadget; a classical bit `x` is the
  constant polynomial `const x`,
* `S† = S³` on `B₂` (three native `S` gates).

Main results.

* `gadget_factor`: `U` is two coherent rail swaps (columns `0 → 2` and
  `2 → 4`) with `S†` on `B₂` in between (`app:coherent-rail-swap`, last
  paragraph).
* `coherent_gadget`: `lem:coherent-gadget` (b),(d) for an arbitrary input
  (live qubit on `A₀`, entangled with anything, dummy `|0⟩` on `B₀`, fresh
  columns `1–4`): the output is `β(r) · (X^{a} Z^{c} S†^{x} ψ on A₄) ⊗ |d⟩ on B₄`
  with the byproducts of the paper, `d = r_{B₁}+r_{B₃}+x(r_{A₁}+r_{B₁})` and
  `β(r) = (1/16)(-i)^{r_{B₁}}(-1)^{r_{A₁}r_{A₂}+r_{B₁}r_{B₂}}`.
* `gadget_classical`: the same branch by branch for a classical `x` and a
  record `r ∈ 𝔽₂^8`.
* `frame_update`: for the input `T X^{f_X} Z^{f_Z} ψ` the output is
  `β' · X^{f_X'} Z^{f_Z'} T ψ ⊗ |d⟩`, with the paper's `f_X', f_Z'` and a
  branch scalar `β'` independent of `ψ` (it contains `e^{-iπ f_X/4}`).
* Degrees (`lem:coherent-gadget` (a),(c)) as `Bank.degreeLE` facts, and the
  cross-check of the frame polynomials against `Bank.seedFrame` and
  `Teleportation.frameX / frameZ`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.TGadget

open DepthReduction.Circuit DepthReduction.Bank
open DepthReduction.Slots (scale phase scale_sq)
open DepthReduction.Manuscript.RailSwap

section Embedding

/-- Columns `k, k+1, k+2` of the five-column gadget as a three-column rail swap. -/
def shiftCol (k : ℕ) (hk : k ≤ 2) : Fin 3 × Rail ↪ Fin 5 × Rail where
  toFun p := (⟨p.1.val + k, by omega⟩, p.2)
  inj' := by
    intro p q h
    simp only [Prod.mk.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext (Fin.ext h.1) h.2

variable {W : Type*}

/-- The rail swap on columns `k, k+1, k+2` of the gadget placed by `v`. -/
def sub (v : Fin 5 × Rail ↪ W) (k : ℕ) (hk : k ≤ 2) : Fin 3 × Rail ↪ W :=
  (shiftCol k hk).trans v

/-- The first rail swap: columns `0 → 2`. -/
abbrev lo (v : Fin 5 × Rail ↪ W) : Fin 3 × Rail ↪ W := sub v 0 (by omega)

/-- The second rail swap: columns `2 → 4`. -/
abbrev hi (v : Fin 5 × Rail ↪ W) : Fin 3 × Rail ↪ W := sub v 2 (by omega)

variable (v : Fin 5 × Rail ↪ W) (J : Rail)

@[simp] theorem lo_0 : lo v (0, J) = v (0, J) := rfl
@[simp] theorem lo_1 : lo v (1, J) = v (1, J) := rfl
@[simp] theorem lo_2 : lo v (2, J) = v (2, J) := rfl
@[simp] theorem hi_0 : hi v (0, J) = v (2, J) := rfl
@[simp] theorem hi_1 : hi v (1, J) = v (3, J) := rfl
@[simp] theorem hi_2 : hi v (2, J) = v (4, J) := rfl

end Embedding

variable {W : Type*} [DecidableEq W] [Fintype W]

section Circuit

/-- The wires of the listed columns, rail `A` before rail `B`. -/
def colWires (v : Fin 5 × Rail ↪ W) (ks : List (Fin 5)) : List W :=
  ks.flatMap fun k => [v (k, .A), v (k, .B)]

/-- The straight-rail phase `Q₀(y) = Σ_{k=0}^{3} (y_{A_k} y_{A_{k+1}} + y_{B_k} y_{B_{k+1}})`. -/
def q0 (v : Fin 5 × Rail ↪ W) : Poly W :=
  straight (v (0, .A)) (v (0, .B)) (v (1, .A)) (v (1, .B)) ++
    straight (v (1, .A)) (v (1, .B)) (v (2, .A)) (v (2, .B)) ++
    straight (v (2, .A)) (v (2, .B)) (v (3, .A)) (v (3, .B)) ++
    straight (v (3, .A)) (v (3, .B)) (v (4, .A)) (v (4, .B))

/-- The two switch graphs `G_sw = Σ_{k∈{0,2}} (y_{A_k}+y_{B_k})(y_{A_{k+1}}+y_{B_{k+1}})`. -/
def gsw (v : Fin 5 × Rail ↪ W) : Poly W :=
  switchGraph (v (0, .A)) (v (0, .B)) (v (1, .A)) (v (1, .B)) ++
    switchGraph (v (2, .A)) (v (2, .B)) (v (3, .A)) (v (3, .B))

/-- `S† = S³` on wire `w`, as a native program of depth `3`. -/
def sDagger (w : W) : Program W := serial [Gate.S w, Gate.S w, Gate.S w]

theorem depth_sDagger (w : W) : depth (sDagger w) = 3 := rfl

theorem run_sDagger (w : W) (φ : Ket W) : run (sDagger w) φ = sDagAt w (fun _ => true) φ := by
  rw [sDagger, run_serial, sweep_sss]

/-- The coherent `T`-correction gadget of `sec:hdh` / `lem:coherent-gadget`:
`U = H_{cols 0–3} · D_sw · (-1)^{Q₀} · S†_{B₂} · H_{cols 1–4}` with
`D_sw = (-1)^{f · G_sw}`. The Hadamard layers and `S† = S³` are native
programs (`hLayer`, `sDagger`); the Boolean phases are the diagonal operators
`NativeBank.action` (implemented cleanly by `NativeBank.compile`,
`cor:parallel-phases`). The values of columns `0–3` after the last
Hadamards are the records `r`. -/
noncomputable def gadget (v : Fin 5 × Rail ↪ W) (f : Poly W) (ψ : Ket W) : Ket W :=
  run (hLayer (colWires v [0, 1, 2, 3]))
    (NativeBank.action (mul f (gsw v))
      (NativeBank.action (q0 v)
        (run (sDagger (v (2, .B)))
          (run (hLayer (colWires v [1, 2, 3, 4])) ψ))))

end Circuit

section Commute

/-- A Hadamard commutes with a diagonal operator that does not read its wire. -/
theorem act_H_diag (q : W) (c : (W → Bool) → ℂ) (hc : ∀ x b, c (Function.update x q b) = c x)
    (ψ : Ket W) : (Gate.H q).act (diagOp c ψ) = diagOp c ((Gate.H q).act ψ) := by
  funext x
  simp only [act_H_apply, diagOp, hc]
  ring

theorem sweep_H_diag (l : List W) (c : (W → Bool) → ℂ)
    (hc : ∀ x, ∀ q ∈ l, ∀ b, c (Function.update x q b) = c x) (ψ : Ket W) :
    sweep (l.map Gate.H) (diagOp c ψ) = diagOp c (sweep (l.map Gate.H) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, sweep_cons, sweep_cons,
      act_H_diag q c (fun x b => hc x q (by simp) b),
      ih (fun x q' hq' b => hc x q' (by simp [hq']) b)]

theorem hLayer_diag (l : List W) (nd : l.Nodup) (c : (W → Bool) → ℂ)
    (hc : ∀ x, ∀ q ∈ l, ∀ b, c (Function.update x q b) = c x) (ψ : Ket W) :
    run (hLayer l) (diagOp c ψ) = diagOp c (run (hLayer l) ψ) := by
  rw [run_hLayer l nd, run_hLayer l nd, sweep_H_diag l c hc]

theorem hLayer_congr {l l' : List W} (h : ∀ w, w ∈ l ↔ w ∈ l') : hLayer l = hLayer l' := by
  simp only [hLayer, h]

theorem hLayer_append (l₁ l₂ : List W) (nd : (l₁ ++ l₂).Nodup) (ψ : Ket W) :
    run (hLayer l₂) (run (hLayer l₁) ψ) = run (hLayer (l₁ ++ l₂)) ψ := by
  rw [run_hLayer _ (List.nodup_append.mp nd).2.1, run_hLayer _ (List.nodup_append.mp nd).1,
    run_hLayer _ nd, List.map_append, sweep_append]

end Commute

section Factor

variable (v : Fin 5 × Rail ↪ W)

/-- A polynomial reading none of the gadget's wires is unchanged by updating one. -/
theorem eval_update_gadget {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w)
    (y : W → Bool) (i : Fin 5 × Rail) (b : Bool) :
    eval f (Function.update y (v i) b) = eval f y := by
  apply readsOutside_eval (fun w => decide (w = v i)) f
  · intro t ht w hw; simpa using (hf t ht w hw i).symm
  · intro w hw
    have : w ≠ v i := by simpa using hw
    simp [Function.update_of_ne this]

theorem hf_sub {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (k : ℕ) (hk : k ≤ 2) :
    ∀ t ∈ f, ∀ w ∈ t, ∀ i, sub v k hk i ≠ w :=
  fun t ht w hw i => hf t ht w hw _

theorem hLayer_action (l : List W) (nd : l.Nodup) (p : Poly W)
    (hp : ∀ x, ∀ q ∈ l, ∀ b, eval p (Function.update x q b) = eval p x) (ψ : Ket W) :
    run (hLayer l) (NativeBank.action p ψ) = NativeBank.action p (run (hLayer l) ψ) :=
  hLayer_diag l nd (fun x => phase (eval p x)) (fun x q hq b => by rw [hp x q hq b]) ψ

theorem hLayer_sDag (l : List W) (nd : l.Nodup) (w : W) (hw : w ∉ l) (ψ : Ket W) :
    run (hLayer l) (sDagAt w (fun _ => true) ψ) = sDagAt w (fun _ => true) (run (hLayer l) ψ) :=
  hLayer_diag l nd (fun y => negI (true && y w)) (fun x q hq b => by
    have : w ≠ q := fun e => hw (e ▸ hq)
    simp [Function.update_of_ne this]) ψ

/-- The Boolean phase of the gadget is two copies of the rail-swap phase `R`:
`f·(s₀₁ + s₂₃) + (q₀₁ + q₁₂ + q₂₃ + q₃₄) = R(2→4) + R(0→2)`. -/
theorem eval_key (f q₁ q₂ q₃ q₄ s₁ s₂ : Poly W) (y : W → Bool) :
    xor (eval (mul f (s₁ ++ s₂)) y) (eval (q₁ ++ q₂ ++ q₃ ++ q₄) y) =
      xor (eval (q₃ ++ mul f s₂ ++ q₄) y) (eval (q₁ ++ mul f s₁ ++ q₂) y) := by
  simp only [eval_add, eval_mul]
  generalize eval f y = a
  generalize eval q₁ y = b₁
  generalize eval q₂ y = b₂
  generalize eval q₃ y = b₃
  generalize eval q₄ y = b₄
  generalize eval s₁ y = c₁
  generalize eval s₂ y = c₂
  revert a b₁ b₂ b₃ b₄ c₁ c₂
  decide

/-- `app:coherent-rail-swap` (last paragraph): the full gadget is two coherent
rail swaps, on columns `0 → 2` and `2 → 4`, with `S†` on `B₂` in between.
The Hadamards of different columns and the diagonal pieces that do not read
them commute. -/
theorem gadget_factor (f : Poly W) (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (ψ : Ket W) :
    gadget v f ψ =
      railSwap (hi v) f (sDagAt (v (2, .B)) (fun _ => true) (railSwap (lo v) f ψ)) := by
  have inj := v.injective
  have hfu := eval_update_gadget v hf
  have e01 : cols (lo v) 0 1 = [v (0, .A), v (0, .B), v (1, .A), v (1, .B)] := rfl
  have e12 : cols (lo v) 1 2 = [v (1, .A), v (1, .B), v (2, .A), v (2, .B)] := rfl
  have e23 : cols (hi v) 0 1 = [v (2, .A), v (2, .B), v (3, .A), v (3, .B)] := rfl
  have e34 : cols (hi v) 1 2 = [v (3, .A), v (3, .B), v (4, .A), v (4, .B)] := rfl
  have nd : ∀ l : List (Fin 5 × Rail), l.Nodup → (l.map v).Nodup :=
    fun l h => h.map inj
  have nd01 : [v (0, .A), v (0, .B), v (1, .A), v (1, .B)].Nodup :=
    nd [(0, .A), (0, .B), (1, .A), (1, .B)] (by decide)
  have nd34 : [v (3, .A), v (3, .B), v (4, .A), v (4, .B)].Nodup :=
    nd [(3, .A), (3, .B), (4, .A), (4, .B)] (by decide)
  -- the Hadamards of columns 3, 4 move to the start
  have s1 : ∀ X, run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)])
      (sDagAt (v (2, .B)) (fun _ => true) X) = sDagAt (v (2, .B)) (fun _ => true)
        (run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)]) X) :=
    hLayer_sDag _ nd34 _ (by simp [inj.eq_iff])
  have s2 : ∀ X, run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)])
      (run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]) X) =
      run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)])
        (run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)]) X) := by
    intro X
    rw [hLayer_append [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]
        [v (3, .A), v (3, .B), v (4, .A), v (4, .B)]
        (nd [(0, .A), (0, .B), (1, .A), (1, .B), (3, .A), (3, .B), (4, .A), (4, .B)] (by decide)),
      hLayer_append [v (3, .A), v (3, .B), v (4, .A), v (4, .B)]
        [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]
        (nd [(3, .A), (3, .B), (4, .A), (4, .B), (0, .A), (0, .B), (1, .A), (1, .B)] (by decide)),
      hLayer_congr (fun w => List.perm_append_comm.mem_iff)]
  have s3 : ∀ X, run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)])
      (NativeBank.action (hopPoly (lo v) f) X) = NativeBank.action (hopPoly (lo v) f)
        (run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)]) X) := by
    refine hLayer_action _ nd34 _ ?_
    intro x q hq b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp [hopPoly, eval_add, eval_mul, hfu, Function.update_apply, inj.eq_iff]
  have s4 : ∀ X, run (hLayer [v (3, .A), v (3, .B), v (4, .A), v (4, .B)])
      (run (hLayer [v (1, .A), v (1, .B), v (2, .A), v (2, .B)]) X) =
      run (hLayer (colWires v [1, 2, 3, 4])) X := fun X =>
    hLayer_append [v (1, .A), v (1, .B), v (2, .A), v (2, .B)]
      [v (3, .A), v (3, .B), v (4, .A), v (4, .B)] (nd [(1, .A), (1, .B), (2, .A), (2, .B), (3, .A), (3, .B), (4, .A),
        (4, .B)] (by decide)) X
  -- the Hadamards of columns 0, 1 move to the end
  have s5 : ∀ X, sDagAt (v (2, .B)) (fun _ => true)
      (run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]) X) =
      run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)])
        (sDagAt (v (2, .B)) (fun _ => true) X) :=
    fun X => (hLayer_sDag _ nd01 _ (by simp [inj.eq_iff]) X).symm
  have s6 : ∀ X, NativeBank.action (hopPoly (hi v) f)
      (run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]) X) =
      run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)])
        (NativeBank.action (hopPoly (hi v) f) X) := by
    intro X
    refine (hLayer_action _ nd01 _ ?_ X).symm
    intro x q hq b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp [hopPoly, eval_add, eval_mul, hfu, Function.update_apply, inj.eq_iff]
  have s7 : ∀ X, run (hLayer [v (2, .A), v (2, .B), v (3, .A), v (3, .B)])
      (run (hLayer [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]) X) =
      run (hLayer (colWires v [0, 1, 2, 3])) X := fun X =>
    hLayer_append [v (0, .A), v (0, .B), v (1, .A), v (1, .B)]
      [v (2, .A), v (2, .B), v (3, .A), v (3, .B)] (nd [(0, .A), (0, .B), (1, .A), (1, .B), (2, .A), (2, .B), (3, .A),
        (3, .B)] (by decide)) X
  unfold railSwap
  rw [e01, e12, e23, e34, s1, s2, s3, s4, s5, s6, s7]
  unfold gadget
  congr 1
  funext y
  have key : phase (eval (mul f (gsw v)) y) * phase (eval (q0 v) y) =
      phase (eval (hopPoly (hi v) f) y) * phase (eval (hopPoly (lo v) f) y) := by
    rw [← phase_xor, ← phase_xor]
    exact congrArg phase (eval_key f _ _ _ _ _ _ y)
  simp only [NativeBank.action, sDagAt, run_sDagger]
  linear_combination (negI (true && y (v (2, .B))) *
    run (hLayer (colWires v [1, 2, 3, 4])) ψ y) * key

end Factor

section Output

variable (v : Fin 5 × Rail ↪ W)

/-- The configuration that agrees with `z` off the gadget, carries `(p, q)` on
column `0` and `0` on every other gadget vertex. -/
def load (z : W → Bool) (p q : Bool) : W → Bool := fun w =>
  if w = v (0, .A) then p else if w = v (0, .B) then q else if ∃ i, v i = w then false else z w

/-- The input moved to the output vertices: the live qubit of `ψ` (on `A₀`) is
placed on `A₄`, and the dummy output `B₄` is the basis state `|d⟩`; all other
wires of `W` (spectators, earlier records, references) keep their values.
The gadget's other vertices are ignored: their values are the records that
label the branch. -/
def relocate (d : (W → Bool) → Bool) (ψ : Ket W) : Ket W := fun y =>
  if y (v (4, .B)) = d y then ψ (load v y (y (v (4, .A))) false) else 0

/-- The `X` byproduct `a = a₁ + a₂ = r_{A₁} + r_{A₃} + x (r_{A₁} + r_{B₁})`. -/
def aPoly (f : Poly W) : Poly W :=
  lit (v (1, .A)) ++ lit (v (3, .A)) ++ mul f (lit (v (1, .A)) ++ lit (v (1, .B)))

/-- The `Z` byproduct `c = c₁ + c₂ + a₁ x = r_{A₀} + r_{A₂} + x (r_{B₁} + r_{A₂} + r_{B₂})`. -/
def cPoly (f : Poly W) : Poly W :=
  lit (v (0, .A)) ++ lit (v (2, .A)) ++ mul f (lit (v (1, .B)) ++ lit (v (2, .A)) ++ lit (v (2, .B)))

/-- The dummy output `d = r_{B₁} + r_{B₃} + x (r_{A₁} + r_{B₁})`. -/
def dPoly (f : Poly W) : Poly W :=
  lit (v (1, .B)) ++ lit (v (3, .B)) ++ mul f (lit (v (1, .A)) ++ lit (v (1, .B)))

/-- The branch amplitude `β(r) = (1/16) (-i)^{r_{B₁}} (-1)^{r_{A₁} r_{A₂} + r_{B₁} r_{B₂}}`;
it depends only on the records (and not on `x`). -/
noncomputable def beta (y : W → Bool) : ℂ :=
  (1 / 16 : ℂ) * negI (y (v (1, .B))) *
    phase (xor (y (v (1, .A)) && y (v (2, .A))) (y (v (1, .B)) && y (v (2, .B))))

/-- `β` depends only on the records `r` (columns `0–3`): two branches with the
same records have the same amplitude. -/
theorem beta_eq_of_records (y y' : W → Bool)
    (h : ∀ k : Fin 4, ∀ J, y (v (Fin.castSucc k, J)) = y' (v (Fin.castSucc k, J))) :
    beta v y = beta v y' := by
  have e1A : y (v (1, .A)) = y' (v (1, .A)) := h 1 .A
  have e1B : y (v (1, .B)) = y' (v (1, .B)) := h 1 .B
  have e2A : y (v (2, .A)) = y' (v (2, .A)) := h 2 .A
  have e2B : y (v (2, .B)) = y' (v (2, .B)) := h 2 .B
  simp only [beta, e1A, e1B, e2A, e2B]

/-- The column-`0` values routed from the output configuration `z`. -/
def routeA (x : Bool) (z : W → Bool) : Bool :=
  if x then xor (z (v (1, .B))) (xor (z (v (3, .A))) (z (v (4, .A))))
  else xor (z (v (1, .A))) (xor (z (v (3, .A))) (z (v (4, .A))))

def routeB (x : Bool) (z : W → Bool) : Bool :=
  if x then xor (z (v (1, .A))) (xor (z (v (3, .B))) (z (v (4, .B))))
  else xor (z (v (1, .B))) (xor (z (v (3, .B))) (z (v (4, .B))))

theorem pull_pull (x : Bool) (z : W → Bool) :
    pull (lo v) x (pull (hi v) x z) = load v z (routeA v x z) (routeB v x z) := by
  have inj := v.injective
  funext w
  by_cases hw : ∃ i, v i = w
  · obtain ⟨⟨k, J⟩, rfl⟩ := hw
    fin_cases k <;> cases J <;> cases x <;>
      simp [pull, pullWith, feed, clear, cols, load, routeA, routeB, inj.eq_iff]
  · have hne : ∀ i, w ≠ v i := fun i h => hw ⟨i, h.symm⟩
    simp [pull, pullWith, clear, cols, load, hne, hw]

/-- A polynomial reading none of the gadget's wires only sees the values off the gadget. -/
theorem eval_off_gadget {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (y y' : W → Bool)
    (h : ∀ w, (¬∃ i, v i = w) → y w = y' w) : eval f y = eval f y' := by
  apply readsOutside_eval (fun w => decide (∃ i, v i = w)) f
  · intro t ht w hw
    simpa using fun i => hf t ht w hw i
  · intro w hw
    exact h w (by simpa using hw)

theorem load_update (z : W → Bool) (i : Fin 5 × Rail) (b p q : Bool) :
    load v (Function.update z (v i) b) p q = load v z p q := by
  funext w
  by_cases hw : ∃ i, v i = w
  · simp [load, hw]
  · have hne : w ≠ v i := fun h => hw ⟨i, h.symm⟩
    simp [load, hw, Function.update_of_ne hne]

set_option maxHeartbeats 4000000 in
/-- The branch scalar for `x = 0` (finite check over the record bits). -/
theorem scalar_false (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Bool) (Ψ : Bool → Bool → ℂ)
    (hΨ : ∀ p, Ψ p true = 0) :
    1 / 4 * phase (a₂ && (a₃ ^^ a₄)) * phase (b₂ && (b₃ ^^ b₄)) *
      (negI (b₃ ^^ b₄) *
        (1 / 4 * phase (a₀ && (a₁ ^^ (a₃ ^^ a₄))) * phase (b₀ && (b₁ ^^ (b₃ ^^ b₄))) *
          Ψ (a₁ ^^ (a₃ ^^ a₄)) (b₁ ^^ (b₃ ^^ b₄)))) =
    1 / 16 * negI b₁ * phase (a₁ && a₂ ^^ b₁ && b₂) *
      (phase ((a₀ ^^ a₂ ^^ false && (b₁ ^^ a₂ ^^ b₂)) && (a₄ ^^ (a₁ ^^ a₃ ^^ false && (a₁ ^^ b₁)))) *
        (negI (false && (a₄ ^^ (a₁ ^^ a₃ ^^ false && (a₁ ^^ b₁)))) *
          if b₄ = (b₁ ^^ b₃ ^^ false && (a₁ ^^ b₁)) then
            Ψ (a₄ ^^ (a₁ ^^ a₃ ^^ false && (a₁ ^^ b₁))) false else 0)) := by
  cases b₁ <;> cases b₃ <;> cases b₄ <;> simp [hΨ] <;>
    cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases a₄ <;>
    simp [phase, negI] <;> ring

set_option maxHeartbeats 4000000 in
/-- The branch scalar for `x = 1` (finite check over the record bits). -/
theorem scalar_true (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Bool) (Ψ : Bool → Bool → ℂ)
    (hΨ : ∀ p, Ψ p true = 0) :
    1 / 4 * phase (a₂ && (b₃ ^^ b₄)) * phase (b₂ && (a₃ ^^ a₄)) *
      (negI (a₃ ^^ a₄) *
        (1 / 4 * phase (a₀ && (b₁ ^^ (a₃ ^^ a₄))) * phase (b₀ && (a₁ ^^ (b₃ ^^ b₄))) *
          Ψ (b₁ ^^ (a₃ ^^ a₄)) (a₁ ^^ (b₃ ^^ b₄)))) =
    1 / 16 * negI b₁ * phase (a₁ && a₂ ^^ b₁ && b₂) *
      (phase ((a₀ ^^ a₂ ^^ (b₁ ^^ a₂ ^^ b₂)) && (a₄ ^^ (a₁ ^^ a₃ ^^ (a₁ ^^ b₁)))) *
        (negI (a₄ ^^ (a₁ ^^ a₃ ^^ (a₁ ^^ b₁))) *
          if b₄ = (b₁ ^^ b₃ ^^ (a₁ ^^ b₁)) then Ψ (a₄ ^^ (a₁ ^^ a₃ ^^ (a₁ ^^ b₁))) false else 0)) := by
  cases a₁ <;> cases b₃ <;> cases b₄ <;> simp [hΨ] <;>
    cases a₀ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases a₄ <;>
    simp [phase, negI] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- `lem:coherent-gadget` (b) and (d), coherent version. Let `f` (the incoming
frame bit `f_X(R)`) be any Boolean polynomial reading none of the gadget's
wires, and let the input `ψ` carry the live qubit on `A₀`, possibly entangled
with any other wires of `W` (earlier records `R`, a reference), the dummy
`|0⟩` on `B₀` and fresh `|0⟩` on columns `1–4`. Then, for every output basis
configuration `z` (records `r` = the values of columns `0–3`, switch value
`x = f(R)`), the output amplitude is
`β(r) · ⟨z| (X^{a} Z^{c} S†^{x} ψ on A₄) ⊗ |d⟩ on B₄`, with
`a = r_{A₁} + r_{A₃} + x(r_{A₁}+r_{B₁})` (`aPoly`),
`c = r_{A₀} + r_{A₂} + x(r_{B₁}+r_{A₂}+r_{B₂})` (`cPoly`),
`d = r_{B₁} + r_{B₃} + x(r_{A₁}+r_{B₁})` (`dPoly`), and
`β(r) = (1/16)(-i)^{r_{B₁}}(-1)^{r_{A₁}r_{A₂}+r_{B₁}r_{B₂}}` (`beta`), which depends
only on the records and not on `ψ` (nor on `x`).
This is the superposed statement: every branch `(R, r)` is covered at once,
with `x`, `a`, `c`, `d` evaluated on that branch.
Deviation: `a, c` are the total byproducts `a₁ + a₂`, `c₁ + c₂ + a₁x` of the
paper's proof (the `S†` commutation `S† X^{a₁} = (-i)^{a₁} X^{a₁} Z^{a₁} S†` is
already absorbed); the incoming frame is added in `frame_update`. -/
theorem coherent_gadget (f : Poly W) (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) → ψ y = 0) (z : W → Bool) :
    gadget v f ψ z =
      beta v z * pauliXZ (v (4, .A)) (eval (aPoly v f)) (eval (cPoly v f))
        (sDagAt (v (4, .A)) (eval f) (relocate v (eval (dPoly v f)) ψ)) z := by
  have inj := v.injective
  have hfu := eval_update_gadget v hf
  have hψ₁ : ∀ y : W → Bool, (∃ q ∈ cols (lo v) 1 2, y q = true) → ψ y = 0 := by
    rintro y ⟨q, hq, hy⟩
    simp only [cols, lo_1, lo_2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [hψ y ⟨_, by decide, hy⟩, hψ y ⟨_, by decide, hy⟩, hψ y ⟨_, by decide, hy⟩,
      hψ y ⟨_, by decide, hy⟩]
  have hφ : ∀ y : W → Bool, (∃ q ∈ cols (hi v) 1 2, y q = true) →
      sDagAt (v (2, .B)) (fun _ => true) (railSwap (lo v) f ψ) y = 0 := by
    rintro y ⟨q, hq, hy⟩
    simp only [sDagAt, railSwap_apply (lo v) f (hf_sub v hf 0 _) ψ hψ₁]
    simp only [cols, hi_1, hi_2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hψ _ ⟨if q = v (3, .A) then (3, .A) else if q = v (3, .B) then (3, .B) else
        if q = v (4, .A) then (4, .A) else (4, .B), ?_, ?_⟩, mul_zero, mul_zero]
    · rcases hq with rfl | rfl | rfl | rfl <;> simp [inj.eq_iff]
    · rcases hq with rfl | rfl | rfl | rfl <;>
        simpa [pull, pullWith, clear, cols, inj.eq_iff] using hy
  rw [gadget_factor v f hf, railSwap_apply (hi v) f (hf_sub v hf 2 _) _ hφ]
  simp only [sDagAt]
  rw [railSwap_apply (lo v) f (hf_sub v hf 0 _) ψ hψ₁]
  have hpf : eval f (pull (hi v) (eval f z) z) = eval f z := by
    apply eval_off_gadget v hf
    intro w hw
    have hne : ∀ i, w ≠ v i := fun i h => hw ⟨i, h.symm⟩
    simp [pull, pullWith, clear, cols, hne]
  rw [hpf, pull_pull]
  simp only [pauliXZ, sDagAt, relocate, beta, aPoly, cPoly, dPoly, eval_add, eval_mul, eval_lit,
    hfu, load_update]
  generalize eval f z = x
  have hΨ0 : ∀ p, ψ (load v z p true) = 0 := fun p =>
    hψ _ ⟨(0, .B), by decide, by simp [load, inj.eq_iff]⟩
  generalize hΨdef : (fun p q => ψ (load v z p q)) = Ψ
  have hΨ' : ∀ p q, ψ (load v z p q) = Ψ p q := fun p q => by rw [← hΨdef]
  have hΨ : ∀ p, Ψ p true = 0 := fun p => (hΨ' p true) ▸ hΨ0 p
  cases x <;> simp only [routeA, routeB, feed, pull, pullWith, clear, cols, lo_0, lo_1, lo_2, hi_0,
    hi_1, hi_2, Rail.other_A, Rail.other_B, Function.update_apply, inj.eq_iff, hΨ', Prod.mk.injEq,
    reduceCtorEq, Fin.reduceEq, false_and, and_false, and_self, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false, or_self, Bool.true_and, Bool.false_eq_true, Fin.isValue] <;>
  generalize z (v (0, .A)) = a₀ <;> generalize z (v (0, .B)) = b₀ <;>
  generalize z (v (1, .A)) = a₁ <;> generalize z (v (1, .B)) = b₁ <;>
  generalize z (v (2, .A)) = a₂ <;> generalize z (v (2, .B)) = b₂ <;>
  generalize z (v (3, .A)) = a₃ <;> generalize z (v (3, .B)) = b₃ <;>
  generalize z (v (4, .A)) = a₄ <;> generalize z (v (4, .B)) = b₄
  · exact scalar_false a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ Ψ hΨ
  · exact scalar_true a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ Ψ hΨ

/-- `lem:coherent-gadget` for a classical switch bit `x` (`f = const x`),
branch by branch: for every record `r ∈ 𝔽₂^8` (`r (k, J) = r_{J_k}`, `k = 0..3`)
and every output configuration `z` carrying the records `r` on columns `0–3`,
the projected output is `β(r) · (X^{a(x,r)} Z^{c(x,r)} S†^{x} ψ on A₄) ⊗ |d(x,r)⟩ on B₄`. -/
theorem gadget_classical (x : Bool) (ψ : Ket W)
    (hψ : ∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) → ψ y = 0)
    (r : Fin 4 × Rail → Bool) (z : W → Bool) (hz : ∀ k J, z (v (Fin.castSucc k, J)) = r (k, J)) :
    gadget v (const x) ψ z =
      (1 / 16 : ℂ) * negI (r (1, .B)) * phase (xor (r (1, .A) && r (2, .A)) (r (1, .B) && r (2, .B))) *
        pauliXZ (v (4, .A))
          (fun _ => xor (xor (r (1, .A)) (r (3, .A))) (x && xor (r (1, .A)) (r (1, .B))))
          (fun _ => xor (xor (r (0, .A)) (r (2, .A))) (x && xor (xor (r (1, .B)) (r (2, .A))) (r (2, .B))))
          (sDagAt (v (4, .A)) (fun _ => x)
            (relocate v (fun _ => xor (xor (r (1, .B)) (r (3, .B))) (x && xor (r (1, .A)) (r (1, .B))))
              ψ)) z := by
  have inj := v.injective
  rw [coherent_gadget v (const x) (by cases x <;> simp [const]) ψ hψ z]
  have e0A : z (v (0, .A)) = r (0, .A) := hz 0 .A
  have e1A : z (v (1, .A)) = r (1, .A) := hz 1 .A
  have e1B : z (v (1, .B)) = r (1, .B) := hz 1 .B
  have e2A : z (v (2, .A)) = r (2, .A) := hz 2 .A
  have e2B : z (v (2, .B)) = r (2, .B) := hz 2 .B
  have e3A : z (v (3, .A)) = r (3, .A) := hz 3 .A
  have e3B : z (v (3, .B)) = r (3, .B) := hz 3 .B
  simp only [pauliXZ, sDagAt, relocate, beta, aPoly, cPoly, dPoly, eval_add, eval_mul, eval_lit,
    eval_const, Function.update_apply, inj.eq_iff, Prod.mk.injEq, reduceCtorEq, Fin.reduceEq,
    false_and, and_false, ↓reduceIte, e0A, e1A, e1B, e2A, e2B, e3A, e3B]

/-- `e^{-iπ/4} = -i ω` with `ω = e^{iπ/4}` (`eighthRoot`). -/
noncomputable def omegaBar : ℂ := -Complex.I * eighthRoot

/-- `S† T X = e^{-iπ/4} X T`, the identity behind `S†^x T X^x = e^{-iπx/4} X^x T`. -/
theorem omegaBar_mul : omegaBar * eighthRoot = 1 := by
  rw [omegaBar, mul_assoc, ← sq, root_sq, neg_mul, Complex.I_mul_I, neg_neg]

/-- The outgoing frame `f_X' = f_X + r_{A₁} + r_{A₃} + f_X (r_{A₁} + r_{B₁})`. -/
def fXnew (fX : Poly W) : Poly W := fX ++ aPoly v fX

/-- The outgoing frame `f_Z' = f_Z + r_{A₀} + r_{A₂} + f_X (r_{B₁} + r_{A₂} + r_{B₂})`. -/
def fZnew (fX fZ : Poly W) : Poly W := fZ ++ cPoly v fX

/-- The branch amplitude of `frame_update`:
`β_{R,r} = β(r) · e^{-iπ f_X(R)/4} · (-1)^{c(R,r) f_X(R)}`. It depends only on
`(R, r)` and never on `ψ`. -/
noncomputable def betaT (fX : Poly W) (y : W → Bool) : ℂ :=
  beta v y * (if eval fX y then omegaBar else 1) * phase (eval (cPoly v fX) y && eval fX y)

theorem eval_load {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (z : W → Bool) (p q : Bool) :
    eval f (load v z p q) = eval f z := by
  apply eval_off_gadget v hf
  intro w hw
  have hne : ∀ i, w ≠ v i := fun i h => hw ⟨i, h.symm⟩
  simp [load, hne, hw]

theorem load_update_A0 (z : W → Bool) (p q b : Bool) :
    Function.update (load v z p q) (v (0, .A)) b = load v z b q := by
  have inj := v.injective
  funext w
  by_cases hw : w = v (0, .A)
  · subst hw; simp [load]
  · simp [load, hw, Function.update_of_ne hw]

theorem eval_aPoly_update {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (y : W → Bool)
    (b : Bool) : eval (aPoly v f) (Function.update y (v (4, .A)) b) = eval (aPoly v f) y := by
  have inj := v.injective
  simp [aPoly, eval_add, eval_mul, eval_lit, eval_update_gadget v hf, Function.update_apply,
    inj.eq_iff]

theorem eval_cPoly_update {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (y : W → Bool)
    (b : Bool) : eval (cPoly v f) (Function.update y (v (4, .A)) b) = eval (cPoly v f) y := by
  have inj := v.injective
  simp [cPoly, eval_add, eval_mul, eval_lit, eval_update_gadget v hf, Function.update_apply,
    inj.eq_iff]

theorem eval_dPoly_update {f : Poly W} (hf : ∀ t ∈ f, ∀ w ∈ t, ∀ i, v i ≠ w) (y : W → Bool)
    (b : Bool) : eval (dPoly v f) (Function.update y (v (4, .A)) b) = eval (dPoly v f) y := by
  have inj := v.injective
  simp [dPoly, eval_add, eval_mul, eval_lit, eval_update_gadget v hf, Function.update_apply,
    inj.eq_iff]

set_option maxHeartbeats 1000000 in
/-- The single-qubit identity behind `frame_update` (finite check):
`X^a Z^c S†^x T X^x Z^{f_Z} = e^{-iπx/4} (-1)^{cx} X^{a+x} Z^{c+f_Z} T`, read on
the amplitudes. -/
theorem frame_scalar (β : ℂ) (x fz a c u b d : Bool) (Φ : Bool → ℂ) :
    β * (phase (c && (u ^^ a)) *
        (negI (x && (u ^^ a)) *
          if b = d then
            (if (u ^^ a) = true then eighthRoot else 1) *
              (phase (fz && (u ^^ a ^^ x)) * Φ (u ^^ a ^^ x))
          else 0)) =
      (β * if x = true then omegaBar else 1) * phase (c && x) *
        (phase ((fz ^^ c) && (u ^^ (x ^^ a))) *
          ((if (u ^^ (x ^^ a)) = true then eighthRoot else 1) *
            if b = d then Φ (u ^^ (x ^^ a)) else 0)) := by
  have h := omegaBar_mul
  have h2 : omegaBar = -Complex.I * eighthRoot := rfl
  cases x <;> cases fz <;> cases a <;> cases c <;> cases u <;> by_cases hb : b = d <;>
    simp [hb, phase, negI] <;>
    first | ring1 | (rw [h]; ring1) | (simp only [h2]; ring1) |
      (simp only [h2]; ring_nf; (try simp only [root_sq]); (try ring_nf);
        (try simp only [Complex.I_sq]); (try ring_nf); done)

/-- `lem:coherent-gadget` (b),(d), frame form. Let the incoming Pauli frame
`(f_X, f_Z)` be Boolean polynomials of the earlier records (wires outside the
gadget), and let the input be `T X^{f_X} Z^{f_Z} φ` on `A₀` (the live qubit
possibly entangled with `R` and a reference), with the dummy `|0⟩` on `B₀` and
fresh columns `1–4`. The gadget run with switch polynomial `f_X` outputs, in
every branch `(R, r)`,
`β_{R,r} · (X^{f_X'} Z^{f_Z'} T φ on A₄) ⊗ |d(f_X, r)⟩ on B₄` with
`f_X' = f_X + r_{A₁} + r_{A₃} + f_X(r_{A₁}+r_{B₁})`,
`f_Z' = f_Z + r_{A₀} + r_{A₂} + f_X(r_{B₁}+r_{A₂}+r_{B₂})`,
`d = r_{B₁} + r_{B₃} + f_X(r_{A₁}+r_{B₁})`, and `β_{R,r}` (`betaT`, containing
`e^{-iπ f_X/4}`) independent of `φ`. -/
theorem frame_update (fX fZ : Poly W) (hfX : ∀ t ∈ fX, ∀ w ∈ t, ∀ i, v i ≠ w)
    (hfZ : ∀ t ∈ fZ, ∀ w ∈ t, ∀ i, v i ≠ w) (φ : Ket W)
    (hφ : ∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) → φ y = 0) (z : W → Bool) :
    gadget v fX (tAt (v (0, .A)) (pauliXZ (v (0, .A)) (eval fX) (eval fZ) φ)) z =
      betaT v fX z * pauliXZ (v (4, .A)) (eval (fXnew v fX)) (eval (fZnew v fX fZ))
        (tAt (v (4, .A)) (relocate v (eval (dPoly v fX)) φ)) z := by
  have inj := v.injective
  have hin : ∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) →
      tAt (v (0, .A)) (pauliXZ (v (0, .A)) (eval fX) (eval fZ) φ) y = 0 := by
    rintro y ⟨i, hi, hy⟩
    have hne : v i ≠ v (0, .A) := fun h => hi (inj h)
    simp only [tAt, pauliXZ]
    rw [hφ _ ⟨i, hi, by rw [Function.update_of_ne hne]; exact hy⟩, mul_zero, mul_zero]
  rw [coherent_gadget v fX hfX _ hin z]
  simp only [pauliXZ, sDagAt, relocate, tAt, betaT, fXnew, fZnew, eval_add,
    eval_aPoly_update v hfX, eval_cPoly_update v hfX, eval_dPoly_update v hfX,
    eval_update_gadget v hfX, eval_update_gadget v hfZ, load_update, eval_load v hfX,
    eval_load v hfZ, load_update_A0, Function.update_self]
  generalize hΦ : (fun p => φ (load v z p false)) = Φ
  have hΦ' : ∀ p, φ (load v z p false) = Φ p := fun p => by rw [← hΦ]
  simp only [hΦ']
  have hl : ∀ p q, load v z p q (v (0, .A)) = p := fun p q => by simp [load]
  have hB : (v (4, .B)) ≠ v (4, .A) := fun h => by simpa using inj h
  simp only [hl, Function.update_of_ne hB]
  exact frame_scalar _ _ _ _ _ _ _ _ Φ

end Output

section Degree

variable (v : Fin 5 × Rail ↪ W)

theorem degree_switchGraph (a b a' b' : W) : degreeLE (switchGraph a b a' b') 2 :=
  degree_mul (degree_add (degree_lit a) (degree_lit b)) (degree_add (degree_lit a') (degree_lit b'))

theorem degree_gsw : degreeLE (gsw v) 2 :=
  degree_add (degree_switchGraph _ _ _ _) (degree_switchGraph _ _ _ _)

/-- `lem:coherent-gadget` (a): `D_sw = (-1)^{f_X(R) G_sw}` is a Boolean phase of
degree at most `δ + 2` when `deg f_X ≤ δ`. -/
theorem degree_dsw {f : Poly W} {δ : ℕ} (hf : degreeLE f δ) : degreeLE (mul f (gsw v)) (δ + 2) :=
  degree_mul hf (degree_gsw v)

/-- `lem:coherent-gadget` (a): `D_sw` touches only the wires read by `f_X`
(the earlier records `R`) and columns `0` to `3`. -/
theorem dsw_support (f : Poly W) :
    ∀ t ∈ mul f (gsw v), ∀ w ∈ t, (∃ t' ∈ f, w ∈ t') ∨ w ∈ colWires v [0, 1, 2, 3] := by
  intro t ht w hw
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hw with h1 | h1
  · exact Or.inl ⟨u, hu, h1⟩
  · right
    simp only [gsw, switchGraph, mul, lit, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [colWires, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 <;> rcases h1 with rfl | rfl <;>
      simp

/-- `lem:coherent-gadget` (c): the outgoing frame has degree at most `δ + 1`
when the incoming frame has degree at most `δ`. -/
theorem degree_frame {fX fZ : Poly W} {δ : ℕ} (hX : degreeLE fX δ) (hZ : degreeLE fZ δ) :
    degreeLE (fXnew v fX) (δ + 1) ∧ degreeLE (fZnew v fX fZ) (δ + 1) := by
  have l : ∀ w : W, degreeLE (lit w) (δ + 1) := fun w => degree_mono (degree_lit w) (by omega)
  constructor
  · exact degree_add (degree_mono hX (by omega)) (degree_add (degree_add (l _) (l _))
      (degree_mul hX (degree_add (degree_lit _) (degree_lit _))))
  · exact degree_add (degree_mono hZ (by omega)) (degree_add (degree_add (l _) (l _))
      (degree_mul hX (degree_add (degree_add (degree_lit _) (degree_lit _)) (degree_lit _))))

/-- The dummy bit has degree at most `δ + 1`. -/
theorem degree_dPoly {f : Poly W} {δ : ℕ} (hf : degreeLE f δ) : degreeLE (dPoly v f) (δ + 1) :=
  degree_add (degree_add (degree_mono (degree_lit _) (by omega)) (degree_mono (degree_lit _)
    (by omega))) (degree_mul hf (degree_add (degree_lit _) (degree_lit _)))

end Degree

section CrossCheck

variable (v : Fin 5 × Rail ↪ W)

/-- Cross-check with the existing frame algebra: for an incoming frame given by
single wires `x, z` (the frame bits as literals), the outgoing frame of
`lem:coherent-gadget` is `Bank.seedFrame` with `fA0 = r_{A₀}`, `fB0 = r_{A₁}`,
`fB1 = r_{B₁}`, `lA0 = r_{A₂}`, `lA1 = r_{B₂}`, `lB0 = r_{A₃}`. -/
theorem frame_eq_seedFrame (x zz : W) (y : W → Bool) :
    eval (fXnew v (lit x)) y =
        eval (seedFrame x zz (v (0, .A)) (v (1, .A)) (v (1, .B)) (v (2, .A)) (v (2, .B))
          (v (3, .A))).1 y ∧
      eval (fZnew v (lit x) (lit zz)) y =
        eval (seedFrame x zz (v (0, .A)) (v (1, .A)) (v (1, .B)) (v (2, .A)) (v (2, .B))
          (v (3, .A))).2 y := by
  simp only [fXnew, fZnew, aPoly, cPoly, seedFrame, select, eval_add, eval_mul, eval_lit]
  constructor <;> cases y x <;> cases y zz <;> cases y (v (0, .A)) <;> cases y (v (1, .A)) <;>
    cases y (v (1, .B)) <;> cases y (v (2, .A)) <;> cases y (v (2, .B)) <;> cases y (v (3, .A)) <;>
    rfl

/-- Cross-check with `Teleportation.frameX / frameZ`, reading the eight records
as the two rail-swap records `⟨r_{A₀}, r_{B₀}, r_{A₁}, r_{B₁}⟩` and
`⟨r_{A₂}, r_{B₂}, r_{A₃}, r_{B₃}⟩`. -/
theorem frame_eq_teleportation (x zz : W) (y : W → Bool) :
    eval (fXnew v (lit x)) y =
        Teleportation.frameX (y x)
          ⟨y (v (0, .A)), y (v (0, .B)), y (v (1, .A)), y (v (1, .B))⟩
          ⟨y (v (2, .A)), y (v (2, .B)), y (v (3, .A)), y (v (3, .B))⟩ ∧
      eval (fZnew v (lit x) (lit zz)) y =
        Teleportation.frameZ (y x) (y zz)
          ⟨y (v (0, .A)), y (v (0, .B)), y (v (1, .A)), y (v (1, .B))⟩
          ⟨y (v (2, .A)), y (v (2, .B)), y (v (3, .A)), y (v (3, .B))⟩ := by
  simp only [fXnew, fZnew, aPoly, cPoly, Teleportation.frameX, Teleportation.frameZ, eval_add,
    eval_mul, eval_lit]
  constructor <;> cases y x <;> cases y zz <;> cases y (v (0, .A)) <;> cases y (v (1, .A)) <;>
    cases y (v (1, .B)) <;> cases y (v (2, .A)) <;> cases y (v (2, .B)) <;> cases y (v (3, .A)) <;>
    rfl

end CrossCheck

end DepthReduction.Manuscript.TGadget
