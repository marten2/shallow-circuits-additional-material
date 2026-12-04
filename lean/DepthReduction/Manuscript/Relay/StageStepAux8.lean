module

public import DepthReduction.Manuscript.Relay.StageStepAux7

/-! # The state before the gadgets of one stage

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): after the Bell connections and the
native shift of stage `j` the state is the input layers
`σ X^{a_X} Z^{a_Z}` of the stage's gadgets applied to `phiG`
(`before_inOp`), the form taken by `gadgets_apply`.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget
open Seed.Native (Word bellBits character bellInput)

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

section Before

variable (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)

/-- The configuration before the native shift of stage `j`. -/
def srcShiftJ (y : Glob S → Bool) : Glob S → Bool :=
  glue (srcEmb S j) y (fun i => xor (y (gSource S j i)) (rvJ S j y i))

theorem srcShiftJ_off (y : Glob S → Bool) {w : Glob S} (hw : ∀ i, w ≠ gSource S j i) :
    srcShiftJ S j y w = y w := by
  unfold srcShiftJ
  rw [glue_off]
  rintro ⟨i, rfl⟩
  exact hw i rfl

theorem srcShiftJ_src (y : Glob S → Bool) (i : Seed.Coord N) :
    srcShiftJ S j y (gSource S j i) = xor (y (gSource S j i)) (rvJ S j y i) :=
  glue_apply (srcEmb S j) y _ i

/-- The native shift parities of stage `j` after its Bell connections. -/
theorem rows_bell {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (y : Glob S → Bool) :
    run (rowsStage S j) (run (bellStage S j) (phi0 S j hj γ ρ)) y =
      if ∀ e, y (gPort S j e) = false then
        run (bellStage S j) (phi0 S j hj γ ρ) (srcShiftJ S j y) else 0 := by
  classical
  refine rowsStage_apply S j _ ?_ y
  rintro y' ⟨e, he⟩
  rw [bell_closed S j hj hγ ρ y']
  have hn : ¬ ((∀ i, y' (gSource S j i) = false) ∧ ∀ e, y' (gPort S j e) = false) := fun h => by
    rw [h.2 e] at he; exact absurd he (by simp)
  unfold Cst
  rw [if_neg hn]
  ring

/-- The sign bookkeeping of the `T`-teleports: the record phases of the
teleports and of `P_{M v}` on the teleported qubits are the input layers
`σ X^{a_X} Z^{a_Z}` up to a record sign. -/
theorem hsign (y : Glob S → Bool) (hs : ∀ i, y (gSource S j i) = rvJ S j y i) :
    (∏ r : Rot S j, Tg S j y r) *
      Seed.signWeight (Seed.rowBits (MJ S j) (vJ S j y)) (oJ S j y) =
    (∏ r : Rot S j, inC (vG S (site S r)) (siteRotation S (site S r)) (fA S j (r.1, .X))
        (fA S j (r.1, .Z)) y) *
      (∏ r : Rot S j, (Slots.scale * Slots.scale *
        Slots.phase (eval (fA S j (r.1, .Z)) y && Seed.rowBits (MJ S j) (vJ S j y) (r.1, .X)))) *
      gclean S j y *
      Seed.signWeight (Vu S j y) (fun q => if h : rot S j q ≠ .identity then
        xor (y (a0 S j ⟨q, h⟩)) (eval (fA S j (q, .X)) y) else y (gChoiOut S j q)) := by
  classical
  have hfA := eval_fA_shift S j y hs
  unfold gclean
  rw [← prod_indicator]
  simp only [Seed.signWeight, prod_rot S j]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : rot S j q ≠ .identity
  · simp only [dif_pos h, Vu, oJ, if_pos h, if_neg (not_not.mpr h)]
    unfold Tg inC
    simp only [hfA]
    unfold bT
    simp only [dif_pos h]
    unfold cJ
    simp only [a0]
    generalize y (vG S (site S ⟨q, h⟩) (0, .A)) = A
    generalize y (gTIn S (site S ⟨q, h⟩)) = t
    generalize y (gChoiOut S j q) = c
    generalize Seed.rowBits (MJ S j) (vJ S j y) (q, .Z) = w
    generalize Seed.rowBits (MJ S j) (vJ S j y) (q, .X) = wx
    by_cases hc : CleanR S j y ⟨q, h⟩
    · simp only [hc, ite_true]
      cases A <;> cases t <;> cases c <;> cases w <;> cases wx <;> simp [Slots.phase] <;> ring
    · simp only [hc, ite_false]; ring
  · simp only [dif_neg h, Vu, oJ, if_neg h, mul_one, one_mul]
    rw [hfA]
    unfold bT
    simp only [dif_neg h, Bool.xor_false]

/-! ## Congruences -/

theorem KJ_congr {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') {y y' : Glob S → Bool}
    (h : ∀ w, (∀ r : Rot S j, w ≠ a0 S j r) → y w = y' w) : KJ S j γ y = KJ S j γ y' := by
  classical
  have hb : ∀ b, y (bitWire S j b) = y' (bitWire S j b) := fun b =>
    h _ fun r e => a0_ne_bitWire S j r b e.symm
  have hμ : muJ S j y = muJ S j y' := funext fun q => hb (.inl (q, .X))
  have hν : nuJ S j y = nuJ S j y' := funext fun q => hb (.inl (q, .Z))
  have hP : ∀ w, Processed S j w → y w = y' w := fun w hw =>
    h w fun r e => processed_ne_vG S j hw r (0, .A) e.symm
  have hf : frameAt S j y = frameAt S j y' := frameAt_congr S j y y' hP
  have hv : vJ S j y = vJ S j y' := by unfold vJ; rw [hμ, hν, hf]
  have hrv : rvJ S j y = rvJ S j y' := by
    funext i; unfold rvJ; congr 1; funext b; exact hb b
  have hA : ∀ i, eval (fA S j i) y = eval (fA S j i) y' := fun i =>
    eval_congr' _ fun w hw => h w fun r e =>
      fA_off_vertex S j i hw (site S r) (site_fst S r) (0, .A) e.symm
  have hp : ∀ e, y (gPort S j e) = y' (gPort S j e) := fun e =>
    h _ fun r e' => vG_ne_port S _ _ j e e'.symm
  have hs : ∀ i, y (gSource S j i) = y' (gSource S j i) := fun i =>
    h _ fun r e' => vG_ne_source S _ _ j i e'.symm
  have hw : ∀ a, y (gChoi S j (.inr a)) = y' (gChoi S j (.inr a)) := fun a =>
    h _ fun r e' => eG_ne_gChoi S (site S r) (gv (0, .A)) j (.inr a) e'.symm
  unfold KJ
  rw [hγ y y' hP, hμ, hν, hf, hv, hrv]
  simp only [hA, hp, hs, hw]

/-- P3 (b): after the Bell connections and the native shift of stage `j`, the
state is the gadget input layers `σ X^{a_X} Z^{a_Z}` applied to `phiG`. -/
theorem before_inOp {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N)) :
    run (rowsStage S j) (run (bellStage S j) (phi0 S j hj γ ρ)) =
      (sitesL S j).foldr (fun r φ => inOp (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z)) φ) (phiG S j hj γ ρ) := by
  classical
  funext y
  have hfold : (sitesL S j).foldr (fun r φ => inOp (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z)) φ) (phiG S j hj γ ρ) =
      (sitesL S j).foldr (fun r φ => Mono (inC (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z))) (inπ (vG S (site S r)) (fA S j (r.1, .X))) φ)
        (phiG S j hj γ ρ) := by
    simp only [inOp_eq]
  have hdisj : ∀ i ∈ sitesL S j, ∀ k ∈ sitesL S j, i ≠ k → ∀ w, w = a0 S j i →
      ¬ inR (vG S (site S k)) (fA S j (k.1, .X)) (fA S j (k.1, .Z)) w := by
    rintro i - k - hik w rfl (h | h | h)
    · exact vG_disj S (fun e => hik (site_injective S e)) _ _ h
    · exact fA_off_vertex S j _ h (site S i) (site_fst S i) _ rfl
    · exact fA_off_vertex S j _ h (site S i) (site_fst S i) _ rfl
  obtain ⟨z, hz1, hz2, hz3⟩ := monoFold (sitesL S j) (fun r w => w = a0 S j r)
    (fun r => inR (vG S (site S r)) (fA S j (r.1, .X)) (fA S j (r.1, .Z)))
    (fun r => inC (vG S (site S r)) (siteRotation S (site S r)) (fA S j (r.1, .X))
      (fA S j (r.1, .Z)))
    (fun r => inπ (vG S (site S r)) (fA S j (r.1, .X)))
    (fun r _ => inOp_local _ _ _ _) (sitesL_nodup S j) hdisj (phiG S j hj γ ρ) y
  rw [hfold, hz3, sitesL, Finset.prod_map_toList]
  -- the configuration `z` of the input layers
  have za0 : ∀ r : Rot S j, z (a0 S j r) = xor (y (a0 S j r)) (eval (fA S j (r.1, .X)) y) := by
    intro r
    rw [hz1 r (mem_sitesL S r) _ rfl]
    simp [inπ]
  have zoff : ∀ w, (∀ r : Rot S j, w ≠ a0 S j r) → z w = y w := fun w hw =>
    hz2 w fun r _ h => hw r h
  have hKz : KJ S j γ z = KJ S j γ y := KJ_congr S j hγ zoff
  have hgz : gclean S j z = gclean S j y := by
    unfold gclean CleanR
    congr 1
    simp only [eq_iff_iff]
    refine forall_congr' fun r => forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [zoff]
    intro r' e
    by_cases hr : r = r'
    · subst hr
      exact hp ((vG S (site S r)).injective e)
    · exact vG_disj S (fun e' => hr (site_injective S e')) _ _ e
  have hpz : pendingAmp S (nxt S j hj) z = pendingAmp S (nxt S j hj) y :=
    pendingAmp_congr S _ fun w hw => zoff w fun r e =>
      pending_nxt_ne_vG S j hj hw r (0, .A) e.symm
  have hVz : Vu S j z = Vu S j y := by
    funext i
    unfold Vu
    rw [eval_congr' _ fun w hw => zoff w fun r e =>
      fA_off_vertex S j i hw (site S r) (site_fst S r) (0, .A) e.symm]
  have hℓ : (fun q => z (liveW S j q)) = fun q => if h : rot S j q ≠ .identity then
      xor (y (a0 S j ⟨q, h⟩)) (eval (fA S j (q, .X)) y) else y (gChoiOut S j q) := by
    funext q
    unfold liveW
    split_ifs with h
    · exact za0 _
    · exact zoff _ fun r e => eG_ne_gChoi S (site S r) (gv (0, .A)) j _ e.symm
  unfold phiG
  rw [hKz, hgz, hpz, hVz, hℓ]
  -- the left-hand side
  rw [rows_bell S j hj hγ ρ y]
  by_cases hp : ∀ e, y (gPort S j e) = false
  swap
  · rw [if_neg hp]
    unfold KJ
    rw [if_neg hp]
    ring
  rw [if_pos hp, bell_closed S j hj hγ ρ (srcShiftJ S j y)]
  set u := srcShiftJ S j y
  have hu : ∀ w, (∀ i, w ≠ gSource S j i) → u w = y w := fun w hw => srcShiftJ_off S j y hw
  have hPu : ∀ w, Processed S j w → u w = y w := fun w hw =>
    hu w fun i e => processed_ne_source S j hw i e.symm
  have hμ : muJ S j u = muJ S j y := funext fun q => hu _ fun i e =>
    src_ne_choi S j i j _ e.symm
  have hν : nuJ S j u = nuJ S j y := funext fun q => hu _ fun i e =>
    entry_ne_inl S j q _ e
  have hf : frameAt S j u = frameAt S j y := frameAt_congr S j u y hPu
  have hv : vJ S j u = vJ S j y := by unfold vJ; rw [hμ, hν, hf]
  have hvert : ∀ (r : Rot S j) p, u (vG S (site S r) p) = y (vG S (site S r) p) := fun r p =>
    hu _ fun i e => vG_ne_source S _ p j i e
  have htin : ∀ r : Rot S j, u (gTIn S (site S r)) = y (gTIn S (site S r)) := fun r =>
    hu _ fun i e => src_ne_tIn S j i _ e.symm
  have hco : ∀ q, u (gChoiOut S j q) = y (gChoiOut S j q) := fun q =>
    hu _ fun i e => src_ne_choi S j i j _ e.symm
  have hcJ : cJ S j u = cJ S j y := by
    funext r; unfold cJ; rw [hvert, htin]
  have ho : oJ S j u = oJ S j y := by
    funext q; unfold oJ; rw [hcJ, hco]
  have hTg : ∀ r, Tg S j u r = Tg S j y r := by
    intro r
    unfold Tg CleanR
    simp only [hvert, hcJ, hco, a0]
    congr
  have hγu : γ u = γ y := hγ u y hPu
  have hwk : ∀ a, u (gChoi S j (.inr a)) = y (gChoi S j (.inr a)) := fun a =>
    hu _ fun i e => src_ne_choi S j i j _ e.symm
  have hpend : pendingAmp S (nxt S j hj) u = pendingAmp S (nxt S j hj) y :=
    pendingAmp_congr S _ fun w hw => hu w fun i e => pending_nxt_ne_source S j hj hw i e.symm
  have hInd : ((∀ i, u (gSource S j i) = false) ∧ ∀ e, u (gPort S j e) = false) ↔
      ∀ i, y (gSource S j i) = rvJ S j y i := by
    have hpu : ∀ e, u (gPort S j e) = false := fun e => by
      rw [hu _ fun i e' => by simp [gPort, sPort, gSource, sSource, siteToGlob] at e']
      exact hp e
    simp only [hpu, implies_true, and_true]
    refine forall_congr' fun i => ?_
    rw [show u (gSource S j i) = _ from srcShiftJ_src S j y i]
    cases y (gSource S j i) <;> cases rvJ S j y i <;> simp
  unfold Cst
  rw [hγu, hpend, hμ, hν, hf, hv, ho, if_congr hInd rfl rfl]
  simp only [hwk, hTg]
  by_cases hs : ∀ i, y (gSource S j i) = rvJ S j y i
  swap
  · rw [if_neg hs]
    unfold KJ
    rw [if_neg hs]
    ring
  rw [if_pos hs]
  have hfA := eval_fA_shift S j y hs
  have harg : Seed.shiftedBits (Seed.rowBits (MJ S j) (vJ S j y)) (oJ S j y) =
      Seed.shiftedBits (Vu S j y) (fun q => if h : rot S j q ≠ .identity then
        xor (y (a0 S j ⟨q, h⟩)) (eval (fA S j (q, .X)) y) else y (gChoiOut S j q)) := by
    funext q
    unfold Seed.shiftedBits oJ Vu
    by_cases h : rot S j q ≠ .identity
    · simp only [dif_pos h, if_pos h, hfA]
      unfold bT cJ
      simp only [dif_pos h, a0]
      cases y (vG S (site S ⟨q, h⟩) (0, .A)) <;> cases y (gTIn S (site S ⟨q, h⟩)) <;>
        cases Seed.rowBits (MJ S j) (vJ S j y) (q, .X) <;> rfl
    · simp only [dif_neg h, if_neg h, hfA]
      unfold bT
      simp only [dif_neg h, Bool.xor_false]
  have hsg := hsign S j y hs
  unfold Seed.pauliAct
  rw [harg]
  unfold KJ
  rw [if_pos hp, if_pos hs]
  linear_combination (γ y * choiPhase S j *
      (if ∀ a, y (gChoi S j (.inr a)) = false then 1 else 0) * Slots.scale ^ N *
      (∏ _i : Seed.Coord N, Slots.scale) * pendingAmp S (nxt S j hj) y *
      (∏ _q : Fin N, Slots.scale) * character (muJ S j y) (nuJ S j y) *
      (∏ i, Slots.phase (frameAt S j y (i, .Z) && bellBits (muJ S j y) (nuJ S j y) (i, .X))) *
      etaJ S j (vJ S j y) *
      run (S.cliff j) ρ (Seed.shiftedBits (Vu S j y) (fun q => if h : rot S j q ≠ .identity then
        xor (y (a0 S j ⟨q, h⟩)) (eval (fA S j (q, .X)) y) else y (gChoiOut S j q)))) * hsg

end Before

end DepthReduction.Manuscript.Relay

end
