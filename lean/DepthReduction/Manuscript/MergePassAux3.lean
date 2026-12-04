module

public import DepthReduction.Manuscript.MergePassAuxV

/-! # The stage induction of the merge pass (`lem:pass-compose`(d))

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:pass-compose`
section 10, proof of `merge_branches`, steps 2–4). The invariant `Inv` and
its ingredients are defined in `Manuscript.MergePassAux2`; initialization is
proved in `Manuscript.MergePassAuxInit`.

* `inv_init`: the input `|x⟩ ⊗ P|0⟩_R` satisfies `Inv 0`;
* `inv_step`: stage `J` maps `Inv J` to `Inv (J+1)`;
* `inv_upTo`: `Inv k` after the stages `0, …, k-1`;
* `final_branches`: from `Inv n`, the final block, its cut and the output
  swaps give the transcript form of `lem:pass-compose`(d) (proved, from
  `Manuscript.MergePassAuxF`: `final_amp` (label write `write_fam`),
  `run_outSwaps`/`outPerm_live`/`outPerm_finRd` (the swaps), `frame_eq`
  (the frame after the last stage is the frame of the axes `mergeAxes`)).

## Proof of `inv_step` (stage `J`, pair `P = pairData c J`)

Write `stageOp J = H_{y2Set J} ∘ H_{cutSet J} ∘ D_J ∘ 𝓑^{(J)}` and fix the
output word `z`; assume `γ z ≠ 0` (else both sides vanish), so `Supp J z`.
The ingredients are named in brackets (files `MergePassAuxS`, `AuxT`,
`AuxU`, `AuxV`); `stage_formula` assembles items 2–6.
1. *Factoring.* `pend J = pairAmp J · ∏_{t^{ret}_{J-1}} 2^{-1/2} · pend (J+1)`
   (`pend_succ`); `γ · pend (J+1)` reads only wires the stage never touches,
   so it factors out of every gate (`freeOn_mul`).
2. *Slicing.* `H_{y2Set}`, `H_{cutSet}` leave `Processed J` alone, so at `z`
   the input of `H_{cutSet}` is read on the slice of `z` (`LocOn.congr`):
   the frame `frameAt J z` and `σ_z = prevRec J z` become constants and
   `D_J` is, on the slice, `D_comb(σ_z)` read at the positions of pair `J`
   with copied wires through their parities (`eval_dCombSym`,
   `eval_evalPrev_congr`: `D_comb(σ)` reads `σ` only through `a_in`), times
   the retired-frame writer with `f^{ret}` fixed (`retF`).
3. *Encoding.* `pairAmp J` is `2^{-Σk/2}` times the prepared state read at
   the heads with the heads replaced by the group parities (`pairAmp_enc`,
   groups `fam`); the Bell measurements commute with the encoding
   (`freeOn_comp`), and `D_comb` reads the encoded heads.
4. *Copy collapse.* `H_{cutSet} = H_{t^{ret}_{J-1}} H_{grpSet}`
   (`cutSet_split`, `boundary_or`); `H_{grpSet}` on the encoded state gives
   `[copies agree]` times `H_read` on the heads (`copy_collapse` with
   `fam_range`, `fam_heads`), whence `CopiesOK J`.
5. *Terminal targets.* `H` on `t^{ret}_{J-1}` after the writer, on the `|+⟩`
   targets, gives `[t^{ret} = f^{ret}]` (`write_fam`, `retF_eq`), whence
   `RetOK (J-1)`.
6. *`lem:general-merge` and hand-off.* On the decoded state (`chiDec`),
   `stage_core` (from `gm_named`, `logEmb`, `logical_pull`) gives
   `coef(σ_z, τ) · P_out(σ_z, τ)` of `D_{2J+2} H_{Y_{2J+1}} D_{2J+1}` at the
   live positions after stage `J`, with `LabOK J` on `coef ≠ 0`; `handoff`
   (`y2Set_live`, `frOut_swap`, `Frame.boundary_frame'`) completes step
   `2J+1` of the old chain (`logicalAt_succ`) with the frame `frameAt (J+1) z`.
7. *New coefficient.* `γ' = γ · [t^{ret} ok] · [copies ok] · coef · sign`,
   reading only `Processed (J+1)`, with `Supp (J+1)` on its support.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

section Invariant

variable {s}

/-- **Initialization**: the input `|x⟩ ⊗ P|0⟩_R` satisfies the invariant
before stage `0`. -/
theorem inv_init : Inv s 0 (initKet s.chain s.spectators.Wire) := init_inv s

/-- **One stage** (design §10, step 2): stage `J` preserves the invariant. -/
theorem inv_step (h : IsHD s.chain) (hro : NoReadOnly s.chain) (J : Fin (nPairs s.chain))
    {Φ : (s.old.Wire → Bool) → Ket (Wl s.chain s.spectators.Wire)} (hΦ : Inv s J Φ) :
    Inv s (J.1 + 1) (fun x => stageOp s.chain s.spectators.Wire J (Φ x)) := by
  obtain ⟨d⟩ := hΦ
  -- the sign of the hand-off
  let sgn : (Wl s.chain s.spectators.Wire → Bool) → ℂ := fun z =>
    Slots.phase (dot (fun b => cutL s.chain s.spectators.Wire (2 * J.1 + 2) b &&
      (frOut h J (frameAt s.spectators.Wire J.1 z) (prevRec J J.2 z) (recView J z)).x b)
      (frOut h J (frameAt s.spectators.Wire J.1 z) (prevRec J J.2 z) (recView J z)).z)
  let γ' : (Wl s.chain s.spectators.Wire → Bool) → ℂ := fun z =>
    d.γ z * (retInd s.spectators.Wire J z * (copInd s.spectators.Wire J z *
      (gmCoef s.spectators.Wire h hro J (prevRec J J.2 z) (recView J z) * sgn z)))
  refine ⟨⟨γ', ?_, ?_, ?_⟩⟩
  · -- the new coefficient reads only the transcript wires of the stages `≤ J`
    intro z z' hz
    have hz0 : ∀ w, Processed J.1 w → z w = z' w := fun w hw => hz w (Or.inl hw)
    have e1 := d.reads z z' hz0
    have e2 := retInd_reads J z z' hz
    have e3 := copInd_reads J z z' hz
    have e4 := prevRec_congr J.2 hz0
    have e5 := recView_congr (K := J) hz
    have e6 := frameAt_congr hz0
    simp only [γ', sgn, e1, e2, e3, e4, e5, e6]
  · -- the support
    intro z hz
    have hγ : d.γ z ≠ 0 := fun e => hz (by simp [γ', e])
    have hR : retInd s.spectators.Wire J z ≠ 0 := fun e => hz (by simp [γ', e])
    have hCp : copInd s.spectators.Wire J z ≠ 0 := fun e => hz (by simp [γ', e])
    have hc : gmCoef s.spectators.Wire h hro J (prevRec J J.2 z) (recView J z) ≠ 0 :=
      fun e => hz (by simp [γ', e])
    have hS := d.supp z hγ
    refine ⟨hS, fun hJ => ⟨copInd_ok J z hCp, lab_ok h hro J z hc, fun h0 => ?_⟩⟩
    have hS' : Supp (J.1 - 1 + 1) z := by rw [show J.1 - 1 + 1 = J.1 by omega]; exact hS
    exact retInd_ok J z hR h0 (hS'.2 (by omega)).1
  · -- the amplitude
    intro x z
    have hsplit : Φ x = fun w => (d.γ w * pend (J.1 + 1) w) * (pairAmp J w *
        (retScale (c := s.chain) J.1 * (frameAt s.spectators.Wire J.1 w).act (logicalAt s J.1 x)
          (fun b => w (live s.spectators.Wire J.1 b)))) := by
      funext w
      rw [d.amp, pend_succ]
      unfold retScale
      ring
    rw [hsplit, stageOp_mul J _ (fun x' x'' hx => by
      rw [d.reads x' x'' fun w hw => hx w (processed_not_touch h J hw), pend_noRead J x' x'' hx])]
    by_cases hγ : d.γ z = 0
    · simp [γ', hγ]
    · have hS := d.supp z hγ
      have hC : J.1 ≠ 0 → CopiesOK (J.1 - 1) z := fun hJ => by
        have hS' : Supp (J.1 - 1 + 1) z := by rw [show J.1 - 1 + 1 = J.1 by omega]; exact hS
        exact (hS'.2 (by omega)).1
      beta_reduce
      rw [stage_formula h hro J z hC, logicalAt_succ s h J.1 x]
      simp only [γ', sgn]
      rw [show logOp s.chain s.spectators.Wire (2 * J.1 + 1)
          (logOp s.chain s.spectators.Wire (2 * J.1) (logicalAt s J.1 x)) =
        run [boundary (cutL s.chain s.spectators.Wire (2 * J.1 + 2))]
          (logMid s.chain s.spectators.Wire J.1 (logicalAt s J.1 x)) from rfl]
      ring

/-- The invariant after the stages `0, …, k-1`. -/
theorem inv_upTo (h : IsHD s.chain) (hro : NoReadOnly s.chain) (k : ℕ) (hk : k ≤ nPairs s.chain) :
    Inv s k (fun x => stagesUpTo s.chain s.spectators.Wire k
      (initKet s.chain s.spectators.Wire x)) := by
  induction k with
  | zero => exact inv_init
  | succ k ih =>
    have := inv_step h hro ⟨k, by omega⟩ (ih (by omega))
    simpa only [stagesUpTo_succ s.chain s.spectators.Wire ⟨k, by omega⟩] using this

/-- **The final step** (design §10, steps 3–4): after all stages, the final
block, its cut and the output swaps leave, on every transcript `r` of the
fresh register, the ordered frame word of `mergeAxes` read off `r` applied to
`c_r · V|x⟩`. -/
theorem final_branches (h : IsHD s.chain)
    {Φ : (s.old.Wire → Bool) → Ket (Wl s.chain s.spectators.Wire)}
    (hΦ : Inv s (nPairs s.chain) Φ) (r : Res s.chain → Bool) :
    ∃ cr : ℂ, ∀ x, ExtractionClifford.slice
        (run (outSwaps s.chain s.spectators.Wire) (finalOp s.chain s.spectators.Wire (Φ x))) r =
      ExtractionClifford.word (mergeAxes s.chain s.spectators.Wire) r
        (cr • execute s.steps (NativeBank.basis x)) := by
  obtain ⟨d⟩ := hΦ
  obtain ⟨G, hGr, hGs, hGa⟩ := final_amp (logicalAt s (nPairs s.chain)) d.γ d.reads d.supp d.amp
  obtain ⟨σ, hσ, hw⟩ := word_frame (mergeAxes s.chain s.spectators.Wire) r
  have hσ0 : σ ≠ 0 := fun e => by rw [e, norm_zero] at hσ; exact zero_ne_one hσ
  set π := outPerm s.chain s.spectators.Wire
  let z0 : Wl s.chain s.spectators.Wire → Bool := Sum.elim (fun _ => false) r
  refine ⟨G (z0 ∘ π) * σ⁻¹, fun x => ?_⟩
  have hlog : execute s.steps (NativeBank.basis x) = logicalAt s (nPairs s.chain) x := by
    unfold logicalAt
    rw [List.take_of_length_le]
    simp only [RoundState.steps, List.length_map, ActiveChain.steps_length, nPairs]
    omega
  rw [hw, hlog]
  funext y
  set zy : Wl s.chain s.spectators.Wire → Bool := Sum.elim y r
  have hfin : ∀ w, FinRd s.chain s.spectators.Wire w → (zy ∘ π) w = (z0 ∘ π) w := by
    intro w hw
    obtain ⟨q, hq⟩ := outPerm_finRd h hw
    change Sum.elim y r (outPerm s.chain s.spectators.Wire w) =
      Sum.elim (fun _ => false) r (outPerm s.chain s.spectators.Wire w)
    rw [hq]
    rfl
  have hG : G (zy ∘ π) = G (z0 ∘ π) := hGr _ _ hfin
  have hF : frameAt s.spectators.Wire (nPairs s.chain) (zy ∘ π) =
      frameAt s.spectators.Wire (nPairs s.chain) (z0 ∘ π) :=
    frameAt_congr fun w hw => hfin w (Or.inl hw)
  have hL : (fun a => (zy ∘ π) (live s.spectators.Wire (nPairs s.chain) a)) = y := by
    funext a
    simp only [Function.comp_apply, π, outPerm_live h a, zy, Sum.elim_inl]
  have e1 : ExtractionClifford.slice
      (run (outSwaps s.chain s.spectators.Wire) (finalOp s.chain s.spectators.Wire (Φ x))) r y =
      G (z0 ∘ π) * (frameAt s.spectators.Wire (nPairs s.chain) (z0 ∘ π)).act
        (logicalAt s (nPairs s.chain) x) y := by
    simp only [ExtractionClifford.slice]
    rw [run_outSwaps]
    change finalOp s.chain s.spectators.Wire (Φ x) (zy ∘ π) = _
    rw [hGa, hG, hF]
    congr 1
    rw [show (fun a => (zy ∘ π) (live s.spectators.Wire (nPairs s.chain) a)) = y from hL]
  rw [e1]
  by_cases h0 : G (z0 ∘ π) = 0
  · simp only [h0, zero_mul, zero_smul, Pi.smul_apply, smul_eq_mul]
    simp [Frame.act_apply]
  · obtain ⟨hS, hR⟩ := hGs _ h0
    rw [frame_eq h z0 hS hR]
    have hr : z0 ∘ Sum.inr = r := rfl
    rw [hr, Frame.act_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

end Invariant

end

end DepthReduction.Manuscript.Merge
