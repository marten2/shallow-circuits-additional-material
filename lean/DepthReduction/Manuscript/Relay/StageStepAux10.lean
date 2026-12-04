module

public import DepthReduction.Manuscript.Relay.StageStepAux9

/-! # The state after the gadgets of one stage

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): the output layers of the gadgets
applied to `phiG` in closed form (`outClosed`): the live qubits of the rotated
sites are read on `A₄ ⊕ f_X'` with the phases `X^{f_X'} Z^{f_Z'} σ` and the
dummies on `B₄`, the unrotated ones on the output half of the Choi state with
the frame `a`; and which wires the coefficient `KJ` reads (`ReadK`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget
open Seed.Native (Word bellBits character bellInput)

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

section After

variable (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)

/-- The wires read by the coefficient `KJ`. -/
def ReadK (w : Glob S) : Prop :=
  (∃ e, w = gPort S j e) ∨ (∃ i, w = gSource S j i) ∨ (∃ b, w = bitWire S j b) ∨
    Processed S j w ∨ (∃ a, w = gChoi S j (.inr a)) ∨ (∃ i, polyW (fA S j i) w)

theorem KJ_congr_of {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') {y y' : Glob S → Bool}
    (h : ∀ w, ReadK S j w → y w = y' w) : KJ S j γ y = KJ S j γ y' := by
  classical
  have hb : ∀ b, y (bitWire S j b) = y' (bitWire S j b) := fun b =>
    h _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
  have hμ : muJ S j y = muJ S j y' := funext fun q => hb (.inl (q, .X))
  have hν : nuJ S j y = nuJ S j y' := funext fun q => hb (.inl (q, .Z))
  have hP : ∀ w, Processed S j w → y w = y' w := fun w hw =>
    h w (Or.inr (Or.inr (Or.inr (Or.inl hw))))
  have hf : frameAt S j y = frameAt S j y' := frameAt_congr S j y y' hP
  have hv : vJ S j y = vJ S j y' := by unfold vJ; rw [hμ, hν, hf]
  have hrv : rvJ S j y = rvJ S j y' := by
    funext i; unfold rvJ; congr 1; funext b; exact hb b
  have hA : ∀ i, eval (fA S j i) y = eval (fA S j i) y' := fun i =>
    eval_congr' _ fun w hw => h w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hw⟩)))))
  have hp : ∀ e, y (gPort S j e) = y' (gPort S j e) := fun e => h _ (Or.inl ⟨e, rfl⟩)
  have hs : ∀ i, y (gSource S j i) = y' (gSource S j i) := fun i =>
    h _ (Or.inr (Or.inl ⟨i, rfl⟩))
  have hw : ∀ a, y (gChoi S j (.inr a)) = y' (gChoi S j (.inr a)) := fun a =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))
  unfold KJ
  rw [hγ y y' hP, hμ, hν, hf, hv, hrv]
  simp only [hA, hp, hs, hw]

theorem readK_ne_vG {w : Glob S} (hw : ReadK S j w) (r : Rot S j) (p : Fin 5 × Rail) :
    vG S (site S r) p ≠ w := by
  rcases hw with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩ | hw | ⟨a, rfl⟩ | ⟨i, hw⟩
  · exact vG_ne_port S _ p j e
  · exact vG_ne_source S _ p j i
  · exact vG_ne_bitWire S j _ (site_fst S r) b p
  · exact processed_ne_vG S j hw r p
  · exact eG_ne_gChoi S (site S r) (gv p) j (.inr a)
  · exact fA_off_vertex S j i hw (site S r) (site_fst S r) p

theorem readK_ne_write {w : Glob S} (hw : ReadK S j w) (i' : Seed.Coord N) :
    w ≠ gWrite S j i' := by
  rcases hw with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩ | hw | ⟨a, rfl⟩ | ⟨i, hw⟩
  · simp [gPort, sPort, gWrite, sWrite, siteToGlob]
  · simp [gSource, sSource, gWrite, sWrite, siteToGlob]
  · exact bitWire_ne_write S j j b i'
  · rintro rfl
    exact not_processed_of_stage S (stageOf_gWrite S j i') le_rfl hw
  · simp [gChoi, sChoi, gWrite, sWrite, siteToGlob]
  · exact fA_off_write S j i hw i'

/-- The output configuration of the gadget of a rotated qubit: `A₄ ⊕ f_X'`. -/
def outAJ (y : Glob S → Bool) (r : Rot S j) : Bool :=
  outA (vG S (site S r)) (fA S j (r.1, .X)) y

/-- The live configuration after the gadgets of stage `j`. -/
def liveOut (y : Glob S → Bool) (q : Fin N) : Bool :=
  if h : rot S j q ≠ .identity then outAJ S j y ⟨q, h⟩ else y (gChoiOut S j q)

theorem outFold_hyps :
    (∀ i ∈ sitesL S j, ∀ k ∈ sitesL S j, i ≠ k → ∀ p p',
        vG S (site S i) p ≠ vG S (site S k) p') ∧
      (∀ i ∈ sitesL S j, ∀ k ∈ sitesL S j, ∀ w, polyW (fA S j (i.1, .X)) w → ∀ p,
        vG S (site S k) p ≠ w) ∧
      (∀ i ∈ sitesL S j, ∀ k ∈ sitesL S j, ∀ w, polyW (fA S j (i.1, .Z)) w → ∀ p,
        vG S (site S k) p ≠ w) :=
  ⟨fun i _ k _ hik p p' => vG_disj S (fun e => hik (site_injective S e)) p p',
    fun i _ k _ w hw p => fA_off_vertex S j _ hw (site S k) (site_fst S k) p,
    fun i _ k _ w hw p => fA_off_vertex S j _ hw (site S k) (site_fst S k) p⟩

/-- P3 (d): the output layers of the gadgets of stage `j` applied to `phiG`. -/
theorem outClosed {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (y : Glob S → Bool) :
    (sitesL S j).foldr (fun r φ => outOp (vG S (site S r)) (siteRotation S (site S r))
        (fA S j (r.1, .X)) (fA S j (r.1, .Z)) φ) (phiG S j hj γ ρ) y =
      (∏ r : Rot S j, outC (vG S (site S r)) (siteRotation S (site S r)) (fA S j (r.1, .X))
          (fA S j (r.1, .Z)) y) *
        KJ S j γ y * pendingAmp S (nxt S j hj) y *
        Seed.pauliAct (Vu S j y) (run (S.cliff j) ρ) (liveOut S j y) := by
  classical
  obtain ⟨h1, h2, h3⟩ := outFold_hyps S j
  obtain ⟨z, hz1, hz2, hz3⟩ := outFold_apply (fun r => vG S (site S r))
    (fun r => siteRotation S (site S r)) (fun r => fA S j (r.1, .X)) (fun r => fA S j (r.1, .Z))
    (sitesL S j) (sitesL_nodup S j) h1 h2 h3 (phiG S j hj γ ρ) y
  rw [hz3, sitesL, Finset.prod_map_toList]
  have zoff : ∀ w, (∀ (r : Rot S j) p, vG S (site S r) p ≠ w) → z w = y w := fun w hw =>
    hz2 w fun r _ p => hw r p
  have hK : KJ S j γ z = KJ S j γ y := KJ_congr_of S j hγ fun w hw =>
    zoff w fun r p => readK_ne_vG S j hw r p
  have hg : gclean S j z = 1 := by
    unfold gclean CleanR
    rw [if_pos]
    intro r p hp
    rw [hz1 r (mem_sitesL S r) p, if_neg hp]
  have hpz : pendingAmp S (nxt S j hj) z = pendingAmp S (nxt S j hj) y :=
    pendingAmp_congr S _ fun w hw => zoff w fun r p => pending_nxt_ne_vG S j hj hw r p
  have hVz : Vu S j z = Vu S j y := by
    funext i
    unfold Vu
    rw [eval_congr' _ fun w hw => zoff w fun r p =>
      fA_off_vertex S j i hw (site S r) (site_fst S r) p]
  have hℓ : (fun q => z (liveW S j q)) = liveOut S j y := by
    funext q
    unfold liveW liveOut
    split_ifs with h
    · rw [hz1 _ (mem_sitesL S _) (0, .A), if_pos rfl]; rfl
    · exact zoff _ fun r p e => eG_ne_gChoi S (site S r) (gv p) j _ e
  unfold phiG
  rw [hK, hg, hpz, hVz, hℓ]
  ring

end After

end DepthReduction.Manuscript.Relay

end
