module

public import DepthReduction.Manuscript.Relay.Wires
public import DepthReduction.SeedBranch
public import DepthReduction.Manuscript.Relay.Commute

/-! # The coherent `T` correction inside the relayed chain

Adapter between the paper's five-column gadget (`Manuscript/TGadget.lean`,
`sec:hdh`, `lem:coherent-gadget`) and the seed polynomials of the relayed
chain (`Seed.frame`, `Seed.switchPhase`; `Relay/Chain.lean`)

* `gadgetRot σ`: the gadget of `lem:coherent-gadget` for a `T` (`σ = T`,
  `S†` on `B₂`) or a `T†` gate (`σ = invT`, `S` on `B₂`, `construction.tex`,
  "using `S_{B_2}` in place of `S†_{B_2}` for any `T†` gate");
  `gadgetRot_T`: for `T` it is `TGadget.gadget`.
* `frame_update_rot`: `lem:coherent-gadget` (b),(d) for both signs, with the
  rotation `rotAt σ` (`T` or `T† = T^7`) and a branch amplitude depending only
  on the records and the incoming `f_X`; the frame update is the same for both
  signs. The `T†` case is the complex conjugate (`cj`) of the `T` case
  (`TGadget.frame_update`): Hadamards, Boolean phases and Paulis are real,
  `S†` becomes `S` and `T` becomes `T† = T^7`, and `β` is conjugated.
* `seedVal`: a configuration of all wires read on the seed names of the chain.
* `switch_paper`, `frame_paper_X`, `frame_paper_Z`, `frame_paper_id`: the seed
  polynomials evaluate to the gadget's `G_sw`, `f_X'`, `f_Z'` under the vertex
  map `vG` (column `c`, rail `J` ↦ `Seed.Wire.bell j q (colBits c) (J = B)`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

/-! ## The gadget for `T` and `T†` -/

section Gadget

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The fixed phase on `B₂`: `S† = S³` for a `T` gate, `S` for a `T†` gate. -/
def b2Prog (σ : Seed.Rotation) (w : W) : Program W :=
  if σ = .invT then [⟨[Gate.S w], by simp⟩] else sDagger w

/-- The coherent correction of `lem:coherent-gadget` for the rotation `σ`:
`U = H_{cols 0–3} · D_sw · (-1)^{Q₀} · P_{B₂} · H_{cols 1–4}` with
`P = S†` for `T` and `P = S` for `T†`. -/
def gadgetRot (σ : Seed.Rotation) (v : Fin 5 × Rail ↪ W) (f : Poly W) (ψ : Ket W) : Ket W :=
  run (hLayer (colWires v [0, 1, 2, 3]))
    (NativeBank.action (mul f (gsw v))
      (NativeBank.action (q0 v)
        (run (b2Prog σ (v (2, .B)))
          (run (hLayer (colWires v [1, 2, 3, 4])) ψ))))

theorem gadgetRot_T (v : Fin 5 × Rail ↪ W) (f : Poly W) (ψ : Ket W) :
    gadgetRot .T v f ψ = gadget v f ψ := by
  simp [gadgetRot, gadget, b2Prog]

/-- The rotation `σ` (`T`: `ω^{y_w}`, `T†`: `ω^{7 y_w}`) on wire `w`. -/
def rotAt (σ : Seed.Rotation) (w : W) (φ : Ket W) : Ket W := fun y =>
  Seed.rotWeight σ (y w) * φ y

omit [DecidableEq W] [Fintype W] in
theorem rotAt_T (w : W) (φ : Ket W) : rotAt .T w φ = tAt w φ := by
  funext y
  simp only [rotAt, tAt]
  cases y w
  · simp [Source.rotWeight_false]
  · rw [Source.rotWeight_T]; simp

/-! ### Complex conjugation

The `T†` gadget is the complex conjugate of the `T` gadget: the Hadamards,
Boolean phases and Paulis are real, `S†` becomes `S` and `T` becomes
`T† = T^7`. -/

/-- Complex conjugation of a ket in the computational basis. -/
def cj (φ : Ket W) : Ket W := fun y => star (φ y)

omit [DecidableEq W] [Fintype W] in
theorem cj_cj (φ : Ket W) : cj (cj φ) = φ := by
  funext y; simp [cj]

theorem star_scale : star Slots.scale = Slots.scale := by
  simp [Slots.scale, Complex.conj_ofReal]

theorem star_phase (b : Bool) : star (Slots.phase b) = Slots.phase b := by
  cases b <;> simp [Slots.phase]

theorem star_eighthRoot : star eighthRoot = eighthRoot ^ 7 := by
  have h7 : eighthRoot ^ 7 = (eighthRoot ^ 2) ^ 3 * eighthRoot := by ring
  rw [h7, root_sq]
  simp only [eighthRoot, star_mul', star_scale, star_add, star_one, Complex.star_def,
    Complex.conj_I]
  have : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  rw [this]
  linear_combination Slots.scale * Complex.I_sq

omit [Fintype W] in
theorem sweep_H_cj (l : List W) (φ : Ket W) :
    sweep (l.map Gate.H) (cj φ) = cj (sweep (l.map Gate.H) φ) := by
  induction l generalizing φ with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, sweep_cons, sweep_cons, ← ih]
    congr 1
    funext x
    simp only [Gate.act, cj, Slots.H, star_mul', star_add, star_scale, star_phase]

theorem hLayer_cj (l : List W) (φ : Ket W) :
    run (hLayer l) (cj φ) = cj (run (hLayer l) φ) :=
  sweep_H_cj _ φ

omit [DecidableEq W] [Fintype W] in
theorem action_cj (p : Poly W) (φ : Ket W) :
    NativeBank.action p (cj φ) = cj (NativeBank.action p φ) := by
  funext y; simp only [NativeBank.action, cj, star_mul', star_phase]

theorem s_cj (w : W) (φ : Ket W) :
    run (b2Prog .invT w) (cj φ) = cj (run (sDagger w) φ) := by
  rw [run_sDagger]
  funext y
  simp only [b2Prog, ite_true, run, List.foldl, Gate.act, cj, sDagAt, negI, Bool.true_and]
  cases y w <;> simp

omit [DecidableEq W] [Fintype W] in
theorem rotAt_invT_cj (w : W) (φ : Ket W) : rotAt .invT w (cj φ) = cj (tAt w φ) := by
  funext y
  simp only [rotAt, tAt, cj, star_mul']
  cases y w
  · simp [Source.rotWeight_false]
  · simp [Source.rotWeight_invT, star_eighthRoot]

omit [Fintype W] in
theorem pauliXZ_cj (w : W) (a c : (W → Bool) → Bool) (φ : Ket W) :
    pauliXZ w a c (cj φ) = cj (pauliXZ w a c φ) := by
  funext y; simp only [pauliXZ, cj, star_mul', star_phase]

omit [Fintype W] in
theorem relocate_cj (v : Fin 5 × Rail ↪ W) (d : (W → Bool) → Bool) (φ : Ket W) :
    relocate v d (cj φ) = cj (relocate v d φ) := by
  funext y; simp only [relocate, cj]; split <;> simp

theorem gadget_invT_cj (v : Fin 5 × Rail ↪ W) (f : Poly W) (φ : Ket W) :
    gadgetRot .invT v f (cj φ) = cj (gadget v f φ) := by
  simp only [gadgetRot, gadget, hLayer_cj, s_cj, action_cj]

/-- `lem:coherent-gadget` (b),(d) for a `T` or `T†` gate: on the input
`σ X^{f_X} Z^{f_Z} φ` (live qubit on `A₀`, dummy `|0⟩` on `B₀`, fresh columns
`1–4`), the gadget switched on `f_X` outputs
`β · X^{f_X'} Z^{f_Z'} σ φ` on `A₄` and the dummy `|d⟩` on `B₄`, where the
branch amplitude `β` depends only on the records (columns `0–3`) and the
wires of `f_X`, never on `φ`. The frame update is the same for `T` and `T†`. -/
theorem frame_update_rot (v : Fin 5 × Rail ↪ W) (σ : Seed.Rotation) (hσ : σ ≠ .identity)
    (fX fZ : Poly W) (hfX : ∀ t ∈ fX, ∀ w ∈ t, ∀ i, v i ≠ w)
    (hfZ : ∀ t ∈ fZ, ∀ w ∈ t, ∀ i, v i ≠ w) :
    ∃ β : (W → Bool) → ℂ,
      (∀ y y' : W → Bool, (∀ k : Fin 4, ∀ J, y (v (k.castSucc, J)) = y' (v (k.castSucc, J))) →
        (∀ t ∈ fX, ∀ w ∈ t, y w = y' w) → β y = β y') ∧
      ∀ φ : Ket W, (∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) → φ y = 0) →
        ∀ z, gadgetRot σ v fX (rotAt σ (v (0, .A)) (pauliXZ (v (0, .A)) (eval fX) (eval fZ) φ)) z =
          β z * pauliXZ (v (4, .A)) (eval (fXnew v fX)) (eval (fZnew v fX fZ))
            (rotAt σ (v (4, .A)) (relocate v (eval (dPoly v fX)) φ)) z := by
  cases σ with
  | identity => exact absurd rfl hσ
  | T =>
    refine ⟨betaT v fX, ?_, ?_⟩
    · intro y y' hr hf
      have hfx : eval fX y = eval fX y' := eval_congr fX y y' hf
      have e0A : y (v (0, .A)) = y' (v (0, .A)) := hr 0 .A
      have e1A : y (v (1, .A)) = y' (v (1, .A)) := hr 1 .A
      have e1B : y (v (1, .B)) = y' (v (1, .B)) := hr 1 .B
      have e2A : y (v (2, .A)) = y' (v (2, .A)) := hr 2 .A
      have e2B : y (v (2, .B)) = y' (v (2, .B)) := hr 2 .B
      simp only [betaT, beta, cPoly, eval_add, eval_mul, eval_lit, hfx, e0A, e1A, e1B, e2A, e2B]
    · intro φ hφ z
      rw [rotAt_T, rotAt_T, gadgetRot_T]
      exact frame_update v fX fZ hfX hfZ φ hφ z
  | invT =>
    refine ⟨fun y => star (betaT v fX y), ?_, ?_⟩
    · intro y y' hr hf
      have hfx : eval fX y = eval fX y' := eval_congr fX y y' hf
      have e0A : y (v (0, .A)) = y' (v (0, .A)) := hr 0 .A
      have e1A : y (v (1, .A)) = y' (v (1, .A)) := hr 1 .A
      have e1B : y (v (1, .B)) = y' (v (1, .B)) := hr 1 .B
      have e2A : y (v (2, .A)) = y' (v (2, .A)) := hr 2 .A
      have e2B : y (v (2, .B)) = y' (v (2, .B)) := hr 2 .B
      simp only [betaT, beta, cPoly, eval_add, eval_mul, eval_lit, hfx, e0A, e1A, e1B, e2A, e2B]
    · intro φ hφ z
      have hφ' : ∀ y : W → Bool, (∃ i, i ≠ (0, .A) ∧ y (v i) = true) → cj φ y = 0 := by
        intro y hy; simp [cj, hφ y hy]
      have key := frame_update v fX fZ hfX hfZ (cj φ) hφ' z
      conv_lhs => rw [← cj_cj φ, pauliXZ_cj, rotAt_invT_cj, gadget_invT_cj]
      conv_rhs => rw [← cj_cj (relocate v _ φ), ← relocate_cj, rotAt_invT_cj, pauliXZ_cj]
      simp only [cj] at key ⊢
      rw [key, star_mul']

end Gadget

/-! ## Seed names of the gadget -/

section Seed

variable {N : ℕ} (S : Source N)

/-- A configuration of all wires, read on the seed names of the chain
register (seed names outside the register read `0`). -/
def seedVal (x : Glob S → Bool) (w : Seed.Wire N) : Bool :=
  haveI := Classical.dec
  if h : w ∈ (relayChain S).wires then x (.inl ((chainEquiv S).symm ⟨w, h⟩)) else false

theorem seedVal_toWire (x : Glob S → Bool) (c : ChainWire S) :
    seedVal S x (ChainWire.toWire S c) = x (.inl c) := by
  have h : ChainWire.toWire S c ∈ (relayChain S).wires := (wires_iff S _).mpr ⟨c, rfl⟩
  simp only [seedVal, h, ↓reduceDIte]
  congr 2
  rw [Equiv.symm_apply_eq]
  rfl

/-- Block `j` of the relayed chain (`D_{j+1}`), the default (no rotations, no
transfers) past the end. -/
def blockAt (j : ℕ) : Seed.Layer N :=
  S.blocks.getD j ⟨fun _ => .identity, fun _ => []⟩

theorem blockAt_rotation (j : ℕ) : (blockAt S j).rotation = rot S j := by
  unfold blockAt rot
  by_cases hj : j < S.tDepth
  · have hb : j < S.blocks.length := by rw [S.blocks_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some, blocks_rotation_lt S ⟨j, hj⟩ hb,
      List.getElem?_eq_getElem (show j < S.stages.length from hj)]
    rfl
  · rw [List.getElem?_eq_none (show S.stages.length ≤ j by unfold Source.tDepth at hj; omega)]
    by_cases hd : j = S.tDepth
    · subst hd
      have hb : S.tDepth < S.blocks.length := by rw [S.blocks_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      funext q
      exact blocks_getLast_rotation S _ (by rw [List.getLast?_eq_getElem?]; simp [S.blocks_length]) q
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [S.blocks_length]; omega)]
      rfl


theorem seedVal_vertex (g : S.TSite) (c : Fin 4) (r : Bool) (x : Glob S → Bool) :
    seedVal S x (.bell g.1.val g.2.1 (colBits c).1 (colBits c).2 r) = x (gVertex S g c r) :=
  seedVal_toWire S x (.inr (.inr (g, c, r)))

theorem seedVal_write (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) (x : Glob S → Bool) :
    seedVal S x (.write j.val i) = x (gWrite S j i) :=
  seedVal_toWire S x (.inr (.inl (j, i)))

theorem seedVal_source (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) (x : Glob S → Bool) :
    seedVal S x (.source j.val i) = x (gSource S j i) :=
  seedVal_toWire S x (.inl (j, i))

theorem vG_lt (g : S.TSite) (c : Fin 4) (J : Rail) :
    vG S g (c.castSucc, J) = gVertex S g c (railBit J) := by
  simp [vG, sV, Fin.castSucc]

theorem seedVal_A0 (g : S.TSite) (x : Glob S → Bool) : ∀ r, seedVal S x (.bell g.1.val g.2.1 false true r) = x (gVertex S g 0 r) := fun r => seedVal_vertex S g 0 r x
theorem seedVal_c1 (g : S.TSite) (x : Glob S → Bool) : ∀ r, seedVal S x (.bell g.1.val g.2.1 false false r) = x (gVertex S g 1 r) := fun r => seedVal_vertex S g 1 r x
theorem seedVal_c2 (g : S.TSite) (x : Glob S → Bool) : ∀ r, seedVal S x (.bell g.1.val g.2.1 true true r) = x (gVertex S g 2 r) := fun r => seedVal_vertex S g 2 r x
theorem seedVal_c3 (g : S.TSite) (x : Glob S → Bool) : ∀ r, seedVal S x (.bell g.1.val g.2.1 true false r) = x (gVertex S g 3 r) := fun r => seedVal_vertex S g 3 r x

theorem vG_0 (g : S.TSite) (J : Rail) : vG S g (0, J) = gVertex S g 0 (railBit J) := vG_lt S g 0 J
theorem vG_1 (g : S.TSite) (J : Rail) : vG S g (1, J) = gVertex S g 1 (railBit J) := vG_lt S g 1 J
theorem vG_2 (g : S.TSite) (J : Rail) : vG S g (2, J) = gVertex S g 2 (railBit J) := vG_lt S g 2 J
theorem vG_3 (g : S.TSite) (J : Rail) : vG S g (3, J) = gVertex S g 3 (railBit J) := vG_lt S g 3 J

/-- The switch graphs of site `g` in the seed polynomials are the gadget's
`G_sw` (`sec:coherent`). -/
theorem switch_paper (g : S.TSite) (x : Glob S → Bool) :
    eval (Seed.switchPhase g.1.val g.2.1) (seedVal S x) = eval (gsw (vG S g)) x := by
  rw [Seed.switchPhase_eval]
  simp only [Seed.stationGraph, gsw, eval_add, eval_switchGraph, vG_0, vG_1, vG_2, vG_3, railBit,
    seedVal_A0, seedVal_c1, seedVal_c2, seedVal_c3]
  simp only [Readout.graph, Bool.not_false, Bool.not_true]
  generalize x (gVertex S g 0 false) = a0
  generalize x (gVertex S g 0 true) = b0
  generalize x (gVertex S g 1 false) = a1
  generalize x (gVertex S g 1 true) = b1
  generalize x (gVertex S g 2 false) = a2
  generalize x (gVertex S g 2 true) = b2
  generalize x (gVertex S g 3 false) = a3
  generalize x (gVertex S g 3 true) = b3
  revert a0 b0 a1 b1 a2 b2 a3 b3
  decide


/-- `lem:coherent-gadget` (b) in seed form, `X` part: the outgoing frame of a
rotated qubit is `f_X' = v^X + r_{A₁} + r_{A₃} + v^X (r_{A₁} + r_{B₁})`, with
the incoming label `v^X` read from `t_{j+1}`. -/
theorem frame_paper_X (g : S.TSite) (x : Glob S → Bool) :
    eval (Seed.frame (blockAt S g.1.val) g.1.val (g.2.1, .X)) (seedVal S x) =
      eval (fXnew (vG S g) (lit (gWrite S g.1.castSucc (g.2.1, .X)))) x := by
  have hr : (blockAt S g.1.val).rotation g.2.1 ≠ .identity := by
    rw [blockAt_rotation, rot_fin]; exact g.2.2
  have key : Seed.frame (blockAt S g.1.val) g.1.val (g.2.1, .X) = (seedFrame (Seed.Wire.write g.1.val (g.2.1, .X)) (Seed.Wire.write g.1.val (g.2.1, .Z))
      (.bell g.1.val g.2.1 false true false) (.bell g.1.val g.2.1 false false false) (.bell g.1.val g.2.1 false false true)
      (.bell g.1.val g.2.1 true true false) (.bell g.1.val g.2.1 true true true) (.bell g.1.val g.2.1 true false false)).1 := by
    unfold Seed.frame
    revert hr
    cases (blockAt S g.1.val).rotation g.2.1 <;> simp
  rw [key]
  simp only [seedFrame, fXnew, aPoly, eval_add, eval_select, eval_lit, eval_mul, vG_0, vG_1, vG_2, vG_3, railBit,
    seedVal_A0, seedVal_c1, seedVal_c2, seedVal_c3]
  rw [show g.1.val = (g.1.castSucc : Fin (S.tDepth + 1)).val from rfl, seedVal_write]
  generalize x (gWrite S g.fst.castSucc (↑g.snd, Seed.Axis.X)) = t
  generalize x (gVertex S g 1 false) = a1
  generalize x (gVertex S g 1 true) = b1
  generalize x (gVertex S g 3 false) = a3
  revert t a1 b1 a3
  decide

/-- `lem:coherent-gadget` (b) in seed form, `Z` part:
`f_Z' = v^Z + r_{A₀} + r_{A₂} + v^X (r_{B₁} + r_{A₂} + r_{B₂})`. -/
theorem frame_paper_Z (g : S.TSite) (x : Glob S → Bool) :
    eval (Seed.frame (blockAt S g.1.val) g.1.val (g.2.1, .Z)) (seedVal S x) =
      eval (fZnew (vG S g) (lit (gWrite S g.1.castSucc (g.2.1, .X)))
        (lit (gWrite S g.1.castSucc (g.2.1, .Z)))) x := by
  have hr : (blockAt S g.1.val).rotation g.2.1 ≠ .identity := by
    rw [blockAt_rotation, rot_fin]; exact g.2.2
  have key : Seed.frame (blockAt S g.1.val) g.1.val (g.2.1, .Z) = (seedFrame (Seed.Wire.write g.1.val (g.2.1, .X)) (Seed.Wire.write g.1.val (g.2.1, .Z))
      (.bell g.1.val g.2.1 false true false) (.bell g.1.val g.2.1 false false false) (.bell g.1.val g.2.1 false false true)
      (.bell g.1.val g.2.1 true true false) (.bell g.1.val g.2.1 true true true) (.bell g.1.val g.2.1 true false false)).2 := by
    unfold Seed.frame
    revert hr
    cases (blockAt S g.1.val).rotation g.2.1 <;> simp
  rw [key]
  simp only [seedFrame, fZnew, cPoly, eval_add, eval_select, eval_lit, eval_mul, vG_0, vG_1, vG_2, vG_3, railBit,
    seedVal_A0, seedVal_c1, seedVal_c2, seedVal_c3]
  rw [show g.1.val = (g.1.castSucc : Fin (S.tDepth + 1)).val from rfl, seedVal_write]
  simp only [seedVal_write]
  generalize x (gWrite S g.fst.castSucc (↑g.snd, Seed.Axis.X)) = t
  generalize x (gWrite S g.fst.castSucc (↑g.snd, Seed.Axis.Z)) = u
  generalize x (gVertex S g 0 false) = a0
  generalize x (gVertex S g 1 true) = b1
  generalize x (gVertex S g 2 false) = a2
  generalize x (gVertex S g 2 true) = b2
  revert t u a0 b1 a2 b2
  decide

/-- On a qubit without a `T` gate the outgoing frame is the incoming label:
`f_j = v_j`. -/
theorem frame_paper_id (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) (hq : rot S j i.1 = .identity)
    (x : Glob S → Bool) :
    eval (Seed.frame (blockAt S j) j i) (seedVal S x) = x (gWrite S j i) := by
  have key : Seed.frame (blockAt S j) j i = lit (Seed.Wire.write j.val i) := by
    unfold Seed.frame
    rw [blockAt_rotation, hq]
  rw [key, eval_lit, seedVal_write]

end Seed

end DepthReduction.Manuscript.Relay

end
