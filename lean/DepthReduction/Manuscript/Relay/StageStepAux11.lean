module

public import DepthReduction.Manuscript.Relay.StageStepAux10

/-! # The records of one stage and the outgoing frame

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)):

* `entry_nxt`: the live wires entering stage `j + 1` (`A₄` of the rotated
  qubits' sites, the output half of `Choi(C_{j+1})` otherwise);
* `procN_*`: the records of stage `j` (Bell records, native shift, label
  targets, gadget columns `0–3`, dummies `B₄`, label polynomial wires) are
  processed before stage `j + 1`;
* `frameN_X`, `frameN_Z`, `frameN_id`: once the labels `a` are written into
  `t_{j+1}`, the outgoing frame `f_{j+1}` (`frameAt (j+1)`) is the gadget
  frame update `f_X'`, `f_Z'` of `lem:coherent-gadget`(b) on the rotated
  qubits and `a` on the others (`frame_paper_X`, `frame_paper_Z`,
  `frame_paper_id`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

section Records

variable (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth)

theorem vG_four_A (g : S.TSite) : vG S g (4, .A) = gCol4 S g false := by
  simp [vG, sV, railBit]

theorem vG_four_B (g : S.TSite) : vG S g (4, .B) = gCol4 S g true := by
  simp [vG, sV, railBit]

theorem entry_nxt (q : Fin N) :
    entry S (nxt S j hj) q = if h : rot S j q ≠ .identity then vG S (site S ⟨q, h⟩) (4, .A)
      else gChoiOut S j q := by
  unfold entry
  rw [dif_neg (by simp [nxt])]
  split_ifs with h1 h2 h2
  · rw [vG_four_A]; rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem stage_entry_nxt (q : Fin N) : stageOf S (entry S (nxt S j hj) q) = some j.val := by
  rw [entry_nxt]
  split_ifs with h
  · rw [stageOf_vG]; rfl
  · rfl

theorem procN {w : Glob S} (hs : stageOf S w = none ∨ ∃ k ≤ j.val, stageOf S w = some k)
    (he : ∀ q, w ≠ entry S (nxt S j hj) q) : Processed S (nxt S j hj) w := by
  refine ⟨?_, he⟩
  rintro ⟨k, hk, hle⟩
  rcases hs with h | ⟨k', hk', h⟩ <;> rw [h] at hk <;> cases hk
  simp [nxt] at hle; omega

theorem procN_of_processed {w : Glob S} (hw : Processed S j w) : Processed S (nxt S j hj) w := by
  refine ⟨fun ⟨k, hk, hle⟩ => hw.1 ⟨k, hk, by simp [nxt] at hle; omega⟩, fun q e => ?_⟩
  subst e
  exact hw.1 ⟨j.val, stage_entry_nxt S j hj q, le_rfl⟩

theorem inl_ne_entry (c : ChainWire S) (q : Fin N) : (.inl c : Glob S) ≠ entry S (nxt S j hj) q :=
  fun e => entry_ne_inl S _ q c e.symm

theorem procN_write (i : Seed.Coord N) : Processed S (nxt S j hj) (gWrite S j i) :=
  procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q => inl_ne_entry S j hj _ q

theorem procN_vertex (r : Rot S j) (c : Fin 4) (J : Rail) :
    Processed S (nxt S j hj) (vG S (site S r) (c.castSucc, J)) := by
  rw [vG_lt]
  exact procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q => inl_ne_entry S j hj _ q

theorem procN_B4 (r : Rot S j) : Processed S (nxt S j hj) (vG S (site S r) (4, .B)) := by
  refine procN S j hj (Or.inr ⟨j.val, le_rfl, by rw [stageOf_vG]; rfl⟩) fun q e => ?_
  rw [entry_nxt] at e
  split_ifs at e with h
  · rw [vG_four_B, vG_four_A] at e
    simp [gCol4, sCol4, siteToGlob] at e
  · rw [vG_four_B] at e
    simp [gCol4, sCol4, gChoiOut, sChoiOut, sChoi, siteToGlob] at e

theorem procN_fA {i : Seed.Coord N} {w : Glob S} (hw : polyW (fA S j i) w) :
    Processed S (nxt S j hj) w := by
  obtain ⟨c, rfl, t, ht, hct⟩ := polyW_liftPoly S _ w hw
  refine procN S j hj ?_ fun q => inl_ne_entry S j hj _ q
  right
  simp only [labelPoly, List.mem_append, lit, List.mem_singleton] at ht
  rcases ht with rfl | ht
  · rcases c with ⟨k, i'⟩ | ⟨k, i'⟩ | ⟨g, c', r'⟩ <;> simp [ChainWire.toWire] at hct
    exact ⟨k.val, by omega, rfl⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
    have := (prevAt_zero_props S.blocks j k).2 t ht _ hct
    rcases c with ⟨k', i'⟩ | ⟨k', i'⟩ | ⟨g, c', r'⟩ <;>
      simp [ChainWire.toWire, Seed.cut] at this
    · exact ⟨k'.val, by omega, rfl⟩
    · exact ⟨g.1.val, by omega, rfl⟩

theorem procN_readK {w : Glob S} (hw : ReadK S j w) : Processed S (nxt S j hj) w := by
  rcases hw with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩ | hw | ⟨a, rfl⟩ | ⟨i, hw⟩
  · refine procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q e' => ?_
    exact entry_ne_port S _ j q e e'.symm
  · exact procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q => inl_ne_entry S j hj _ q
  · rcases bitWire_entry_or_pending S j b with ⟨q, hq⟩ | hp
    · rw [hq]
      refine procN S j hj ?_ fun q' e => ?_
      · rcases stageOf_entry S j q with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, Nat.sub_le _ _, h⟩
      · have h1 := stage_entry_nxt S j hj q'
        rw [← e] at h1
        rcases stageOf_entry S j q with h | ⟨h, h0⟩ <;> rw [h] at h1
        · simp at h1
        · simp at h1; omega
    · rcases b with ⟨q, _ | _⟩ | ⟨r, _ | _⟩
      · refine procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q' e => ?_
        rw [entry_nxt] at e
        split_ifs at e with h
        · rw [vG_four_A] at e
          simp [bitWire, gChoiIn, sChoiIn, sChoi, gCol4, sCol4, siteToGlob] at e
        · simp [bitWire, gChoiIn, sChoiIn, sChoi, gChoiOut, sChoiOut, siteToGlob] at e
      · exact absurd hp (not_pending_entry S j q)
      · refine procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q' e => ?_
        rw [entry_nxt] at e
        split_ifs at e with h
        · rw [vG_four_A] at e
          simp [bitWire, gTIn, sTIn, gCol4, sCol4, siteToGlob] at e
        · simp [bitWire, gTIn, sTIn, gChoiOut, sChoiOut, sChoi, siteToGlob] at e
      · refine procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q' e => ?_
        rw [entry_nxt] at e
        split_ifs at e with h
        · rw [vG_four_A] at e
          simp [bitWire, gChoiOut, sChoiOut, sChoi, gCol4, sCol4, siteToGlob] at e
        · simp only [bitWire, gChoiOut, sChoiOut, sChoi, siteToGlob, Function.Embedding.coeFn_mk,
            Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
          exact h (e ▸ r.2)
  · exact procN_of_processed S j hj hw
  · refine procN S j hj (Or.inr ⟨j.val, le_rfl, rfl⟩) fun q e => ?_
    rw [entry_nxt] at e
    split_ifs at e with h
    · rw [vG_four_A] at e
      simp [gChoi, sChoi, gCol4, sCol4, siteToGlob] at e
    · simp [gChoi, sChoi, gChoiOut, sChoiOut, siteToGlob] at e
  · exact procN_fA S j hj hw

/-! ## The outgoing frame -/

theorem frameAt_nxt (x : Glob S → Bool) (i : Seed.Coord N) :
    frameAt S (nxt S j hj) x i = eval (Seed.frame (blockAt S j) j i) (seedVal S x) := by
  have hl : j.val < S.blocks.length := by rw [S.blocks_length]; omega
  unfold frameAt
  rw [show ((nxt S j hj : Fin (S.tDepth + 1)) : ℕ) = j.val + 1 from rfl,
    prevAt_zero_succ S.blocks j.val hl]
  congr 2
  unfold blockAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

theorem castSucc_site (r : Rot S j) : (site S r).1.castSucc = j := Fin.ext rfl

theorem frameN_X (x : Glob S → Bool) (hw : ∀ i, x (gWrite S j i) = eval (fA S j i) x)
    (r : Rot S j) :
    frameAt S (nxt S j hj) x (r.1, .X) = eval (fXnew (vG S (site S r)) (fA S j (r.1, .X))) x := by
  rw [frameAt_nxt]
  have h := frame_paper_X S (site S r) x
  rw [castSucc_site] at h
  simp only [site_fst, site_snd] at h
  rw [h, eval_fXnew, eval_fXnew, eval_lit, hw]

theorem frameN_Z (x : Glob S → Bool) (hw : ∀ i, x (gWrite S j i) = eval (fA S j i) x)
    (r : Rot S j) :
    frameAt S (nxt S j hj) x (r.1, .Z) =
      eval (fZnew (vG S (site S r)) (fA S j (r.1, .X)) (fA S j (r.1, .Z))) x := by
  rw [frameAt_nxt]
  have h := frame_paper_Z S (site S r) x
  rw [castSucc_site] at h
  simp only [site_fst, site_snd] at h
  rw [h, eval_fZnew, eval_fZnew, eval_lit, eval_lit, hw, hw]

theorem frameN_id (x : Glob S → Bool) (hw : ∀ i, x (gWrite S j i) = eval (fA S j i) x)
    (i : Seed.Coord N) (h : rot S j i.1 = .identity) :
    frameAt S (nxt S j hj) x i = eval (fA S j i) x := by
  rw [frameAt_nxt, frame_paper_id S j i h x, hw]

/-! ## The live register after the stage -/

/-- The dummy outputs and the record sign of the gadgets of stage `j`. -/
def Dm (x : Glob S → Bool) : ℂ :=
  ∏ r : Rot S j, ((if x (vG S (site S r) (4, .B)) =
      eval (dPoly (vG S (site S r)) (fA S j (r.1, .X))) x then 1 else 0) *
    Slots.phase (eval (fZnew (vG S (site S r)) (fA S j (r.1, .X)) (fA S j (r.1, .Z))) x &&
      eval (fXnew (vG S (site S r)) (fA S j (r.1, .X))) x))

theorem rot_stage (q : Fin N) : (S.stage ⟨j.val, hj⟩).rot q = rot S j q := (rot_fin S ⟨j.val, hj⟩ q).symm

/-- P3 (e): after the label write, the live register entering stage `j + 1`
carries `P_{f_{j+1}} T_{j+1} C_{j+1} ρ`, up to the dummies and a record sign. -/
theorem final_frame (x : Glob S → Bool) (hw : ∀ i, x (gWrite S j i) = eval (fA S j i) x)
    (ψ0 : Ket (Fin N)) :
    (∏ r : Rot S j, outC (vG S (site S r)) (siteRotation S (site S r)) (fA S j (r.1, .X))
        (fA S j (r.1, .Z)) x) * Seed.pauliAct (Vu S j x) ψ0 (liveOut S j x) =
      Dm S j x * Seed.pauliAct (frameAt S (nxt S j hj) x)
        (Source.rotate (S.stage ⟨j.val, hj⟩).rot ψ0) (fun q => x (entry S (nxt S j hj) q)) := by
  classical
  have harg : Seed.shiftedBits (Vu S j x) (liveOut S j x) =
      Seed.shiftedBits (frameAt S (nxt S j hj) x) (fun q => x (entry S (nxt S j hj) q)) := by
    funext q
    unfold Seed.shiftedBits liveOut Vu
    dsimp only
    rw [entry_nxt]
    by_cases h : rot S j q ≠ .identity
    · rw [dif_pos h, if_pos h, dif_pos h, frameN_X S j hj x hw ⟨q, h⟩, Bool.xor_false]
      rfl
    · rw [dif_neg h, if_neg h, dif_neg h, frameN_id S j hj x hw (q, .X) (not_not.mp h)]
  unfold Seed.pauliAct Source.rotate
  rw [← harg]
  unfold Seed.signWeight Dm
  simp only [prod_rot S j]
  have hrw : ∀ q, Seed.rotWeight ((S.stage ⟨j.val, hj⟩).rot q)
      (Seed.shiftedBits (Vu S j x) (liveOut S j x) q) =
      if h : rot S j q ≠ .identity then
        Seed.rotWeight (siteRotation S (site S ⟨q, h⟩)) (outAJ S j x ⟨q, h⟩) else 1 := by
    intro q
    by_cases h : rot S j q ≠ .identity
    · rw [dif_pos h]
      unfold Seed.shiftedBits liveOut Vu
      rw [dif_pos h, if_pos h, Bool.xor_false]
      rfl
    · rw [dif_neg h, rot_stage, not_not.mp h, Source.rotWeight_identity]
  simp only [hrw]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [entry_nxt]
  by_cases h : rot S j q ≠ .identity
  · simp only [dif_pos h]
    unfold Vu liveOut
    rw [if_pos h, dif_pos h, frameN_Z S j hj x hw ⟨q, h⟩]
    unfold outC outAJ outA
    by_cases hd : x (vG S (site S ⟨q, h⟩) (4, .B)) =
      eval (dPoly (vG S (site S ⟨q, h⟩)) (fA S j (q, .X))) x
    · simp only [hd, ite_true]
      generalize eval (fZnew (vG S (site S ⟨q, h⟩)) (fA S j (q, .X)) (fA S j (q, .Z))) x = Z
      generalize eval (fXnew (vG S (site S ⟨q, h⟩)) (fA S j (q, .X))) x = X
      generalize x (vG S (site S ⟨q, h⟩) (4, .A)) = a
      cases Z <;> cases X <;> cases a <;> simp [Slots.phase] <;> ring
    · simp only [hd, ite_false]
      ring
  · simp only [dif_neg h]
    unfold Vu liveOut
    rw [if_neg h, dif_neg h, frameN_id S j hj x hw (q, .Z) (not_not.mp h)]
    ring

end Records

end DepthReduction.Manuscript.Relay

end
