module

public import DepthReduction.Manuscript.Relay.StageStepAux11

/-! # One stage of the relayed seed pass (P3)

`stage_step`: one stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`) preserves the amplitude invariant `Inv`
of `Relay/Stage.lean`: gate teleportation through `Choi(C_{j+1})`, the
`T`-teleports of the rotated qubits, the native shift `s_{j+1}`, the label
write and the five-column gadgets of `D_{j+1}` (`frame_update_rot`), and the
readout `H_{Y_{j+1}}`. `inv_upTo`: the invariant before every stage `k ≤ d`.

**Proof of `stage_step`** (the pieces are in `Relay/StageStepAux2.lean` to
`Relay/StageStepAux11.lean`):
1. the gadget preparations of the sites of stage `j` in `pendingAmp j` are the
   heads `H_{cols 1–4}`, `S^∓_{B₂}`, `(-1)^{Q₀}` applied to the bare `T`-Choi
   states (`pendingAmp_split`, `inv_heads`); they commute with the Bell
   connections and the native shift (`heads_before`), and
   `H_{Y_{j+1}} D_{j+1}` regroups as `H_t · (-1)^{Σ a_i t_i} · ∏_q gadgetRot`
   (`stepGlob_split`, from `bank_split`);
2. the Bell connections contract the live register with `Choi(C_{j+1})` and
   the `T`-Choi states (`bell_closed`: `choi_contract`, `bell_pauli`,
   `pauli_product`, `Spread.transport`, `tChoi_amp`); after the native shift
   the label polynomial is the full incoming frame `a = M_{j+1}(b ⊕ f_j) + b^T`
   (`eval_fA_shift`), and the state is the gadget input layers
   `σ X^{a_X} Z^{a_Z}` applied to a state with clean gadget columns
   (`before_inOp`);
3. all gadgets at once: `gadgets_apply_unif` (`frame_update_rot`), with the
   output layers in closed form (`outClosed`);
4. the label write contracts with the `|+⟩` targets (`label_write`), and the
   outgoing frame is `frameAt (j+1)` by `frame_paper_X`, `frame_paper_Z`,
   `frame_paper_id` (`final_frame`); `prefixRun_succ`. The new coefficient
   reads only the records of the stages `≤ j` (`procN_*`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-- The state after the gadgets of stage `j` does not read the label targets
`t_{j+1}`. -/
theorem after_gadgets_off_write (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)
    {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (B : (Glob S → Bool) → ℂ)
    (hB : ∀ y y' : Glob S → Bool,
      (∀ k ∈ sitesL S j, ∀ c : Fin 4, ∀ J, y (vG S (site S k) (c.castSucc, J)) =
        y' (vG S (site S k) (c.castSucc, J))) →
      (∀ k ∈ sitesL S j, ∀ w, polyW (fA S j (k.1, .X)) w → y w = y' w) → B y = B y')
    (y y' : Glob S → Bool) (h : ∀ w, w ∉ Set.range (writeEmb S j) → y w = y' w) :
    B y * (sitesL S j).foldr (fun r φ => outOp (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z)) φ) (phiG S j hj γ ρ) y =
      B y' * (sitesL S j).foldr (fun r φ => outOp (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z)) φ) (phiG S j hj γ ρ) y' := by
  classical
  have hv : ∀ (r : Rot S j) p, y (vG S (site S r) p) = y' (vG S (site S r) p) := fun r p =>
    h _ (by rintro ⟨i, e⟩; exact vG_ne_write S _ p j i e.symm)
  have hfa : ∀ i w, polyW (fA S j i) w → y w = y' w := fun i w hw =>
    h _ (by rintro ⟨i', e⟩; exact fA_off_write S j i hw i' e.symm)
  have hR : ∀ r : Rot S j, ∀ w, outR (vG S (site S r)) (fA S j (r.1, .X)) (fA S j (r.1, .Z)) w →
      y w = y' w := by
    rintro r w (⟨p, rfl⟩ | hw | hw)
    · exact hv r p
    · exact hfa _ w hw
    · exact hfa _ w hw
  rw [outClosed S j hj hγ ρ y, outClosed S j hj hγ ρ y']
  have e1 : B y = B y' := hB y y' (fun k _ c J => hv k _) (fun k _ w hw => hfa _ w hw)
  have e2 : ∀ r : Rot S j, outC (vG S (site S r)) (siteRotation S (site S r)) (fA S j (r.1, .X))
      (fA S j (r.1, .Z)) y = outC (vG S (site S r)) (siteRotation S (site S r))
      (fA S j (r.1, .X)) (fA S j (r.1, .Z)) y' := fun r =>
    (outOp_local _ _ _ _).coef y y' (hR r)
  have e3 : KJ S j γ y = KJ S j γ y' := KJ_congr_of S j hγ fun w hw =>
    h w (by rintro ⟨i, e⟩; exact readK_ne_write S j hw i e.symm)
  have e4 : pendingAmp S (nxt S j hj) y = pendingAmp S (nxt S j hj) y' :=
    pendingAmp_congr S _ fun w hw => h w (by
      rintro ⟨i, rfl⟩
      obtain ⟨k, hk, hle⟩ := hw
      change some j.val = some k at hk
      cases hk; simp [nxt] at hle)
  have e5 : Vu S j y = Vu S j y' := by
    funext i; unfold Vu; rw [eval_congr' _ fun w hw => hfa i w hw]
  have e6 : liveOut S j y = liveOut S j y' := by
    funext q
    unfold liveOut outAJ
    split_ifs with hq
    · exact outA_congr _ _ _ (hR ⟨q, hq⟩)
    · exact h _ (by rintro ⟨i, e⟩; simp [writeEmb, gWrite, sWrite, gChoiOut, sChoiOut, sChoi,
        siteToGlob] at e)
  rw [e1, e3, e4, e5, e6]
  simp only [e2]

/-- P3: one stage `j < d` (gate teleportation through `Choi(C_{j+1})`, the
`T`-teleport, the native shift `s_{j+1}`, the label write and the gadgets of
`D_{j+1}`, the readout `H_{Y_{j+1}}`) preserves the invariant. -/
theorem stage_step (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)
    {Φ : Ket (Fin N) → Ket (Glob S)} (h : Inv S j Φ) :
    Inv S ⟨j.val + 1, by omega⟩ (fun ψ => stageGlob S j (Φ ψ)) := by
  classical
  change Inv S (nxt S j hj) _
  obtain ⟨γ, hγ, hΦ⟩ := h
  obtain ⟨h1, h2, h3⟩ := outFold_hyps S j
  obtain ⟨B, hB, hGA⟩ := gadgets_apply_unif (fun r => vG S (site S r))
    (fun r => siteRotation S (site S r)) (fun r => fA S j (r.1, .X)) (fun r => fA S j (r.1, .Z))
    (sitesL S j) (sitesL_nodup S j) (fun r _ => rot_site S j r) h1 h2 h3
  refine ⟨fun x => (∏ i, (2 * Slots.scale *
      (if x (gWrite S j i) = eval (fA S j i) x then 1 else 0))) * B x * KJ S j γ x * Dm S j x,
    ?_, fun ψ x => ?_⟩
  · -- the coefficient reads only the records processed before stage `j + 1`
    intro x x' hx
    have hv : ∀ (r : Rot S j) (k : Fin 5) (J : RailSwap.Rail), k.val < 4 →
        x (vG S (site S r) (k, J)) = x' (vG S (site S r) (k, J)) := by
      intro r k J hk
      have := hx _ (procN_vertex S j hj r ⟨k.val, hk⟩ J)
      rwa [show (⟨k.val, hk⟩ : Fin 4).castSucc = k from Fin.ext rfl] at this
    have hA : ∀ i, eval (fA S j i) x = eval (fA S j i) x' := fun i =>
      eval_congr' _ fun w hw => hx w (procN_fA S j hj hw)
    have hW : ∀ i, x (gWrite S j i) = x' (gWrite S j i) := fun i => hx _ (procN_write S j hj i)
    have hBx : B x = B x' := hB x x' (fun k _ c J => hx _ (procN_vertex S j hj k c J))
      (fun k _ w hw => hx w (procN_fA S j hj hw))
    have hK : KJ S j γ x = KJ S j γ x' := KJ_congr_of S j hγ fun w hw =>
      hx w (procN_readK S j hj hw)
    have hD : Dm S j x = Dm S j x' := by
      unfold Dm
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hx _ (procN_B4 S j hj r)]
      have e0 := hv r 0 .A (by decide)
      have e1 := hv r 1 .A (by decide)
      have e2 := hv r 1 .B (by decide)
      have e3 := hv r 2 .A (by decide)
      have e4 := hv r 2 .B (by decide)
      have e5 := hv r 3 .A (by decide)
      have e6 := hv r 3 .B (by decide)
      simp only [eval_dPoly, eval_fZnew, eval_fXnew, hA, e0, e1, e2, e3, e4, e5, e6]
    simp only [hA, hW, hBx, hK, hD]
  · -- the amplitude
    set ρ := prefixRun S j ψ
    have hΦψ := inv_heads S j hj hγ ρ (Φ ψ) (hΦ ψ)
    have hφ : ∀ y, (∃ k ∈ sitesL S j, ∃ p, p ≠ (0, .A) ∧ y (vG S (site S k) p) = true) →
        phiG S j hj γ ρ y = 0 := by
      rintro y ⟨k, -, p, hp, hy⟩
      unfold phiG gclean
      rw [if_neg (fun hc => by rw [hc k p hp] at hy; exact absurd hy (by simp))]
      ring
    unfold stageGlob
    beta_reduce
    rw [beforeStage, run_append, hΦψ, heads_before, stepGlob_split, before_inOp S j hj hγ ρ,
      hGA _ hφ, label_write S j _ (after_gadgets_off_write S j hj hγ ρ B hB) x]
    rw [outClosed S j hj hγ ρ x]
    by_cases hw : ∀ i, x (gWrite S j i) = eval (fA S j i) x
    · have hcl : S.cliff j = (S.stage ⟨j.val, hj⟩).clifford := by
        unfold Source.cliff; rw [dif_pos hj]
      rw [show (nxt S j hj : ℕ) = (⟨j.val, hj⟩ : Fin S.tDepth).val + 1 from rfl,
        prefixRun_succ S ⟨j.val, hj⟩ ψ, hcl]
      have hf := final_frame S j hj x hw (run (S.stage ⟨j.val, hj⟩).clifford ρ)
      linear_combination ((∏ i, (2 * Slots.scale *
        (if x (gWrite S j i) = eval (fA S j i) x then 1 else 0))) * B x * KJ S j γ x *
          pendingAmp S (nxt S j hj) x) * hf
    · have h0 : (∏ i, (2 * Slots.scale *
          (if x (gWrite S j i) = eval (fA S j i) x then (1 : ℂ) else 0))) = 0 := by
        push_neg at hw
        obtain ⟨i, hi⟩ := hw
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; ring)
      rw [h0]
      ring

/-- The invariant before every stage `k ≤ d`. -/
theorem inv_upTo (k : ℕ) (hk : k ≤ S.tDepth) :
    Inv S ⟨k, by omega⟩ (fun ψ => stagesUpTo S k (initGlob S ψ)) := by
  induction k with
  | zero => simpa [stagesUpTo] using init S
  | succ k ih =>
    have h := stage_step S ⟨k, by omega⟩ (by simpa using hk) (ih (by omega))
    have e : ∀ Φ, stagesUpTo S (k + 1) Φ = stageGlob S ⟨k, by omega⟩ (stagesUpTo S k Φ) := by
      intro Φ
      simp only [stagesUpTo]
      rw [List.take_add_one, List.foldl_append,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
      rfl
    simpa only [e] using h

end DepthReduction.Manuscript.Relay

end
