module

public import DepthReduction.Manuscript.Relay.StageStepAux8

/-! # The gadgets and the label write of one stage

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`), (e)):

* `gadgets_apply_unif`: `gadgets_apply` (`Relay/GadgetMulti.lean`,
  `lem:coherent-gadget` (b),(d) for all sites of a block) with a branch
  amplitude `B` chosen independently of the input state (the proof is the
  same; `B` is the product of the `β`s of `frame_update_rot`);
* `outFold_apply`: the output layers in closed form;
* `label_write`: `H_{t_{j+1}} (-1)^{Σ_i a_i t_i}` on `|+⟩` targets writes the
  labels `a` into `t_{j+1}` (`Seed.bank_write` without switches).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

section Multi

variable {W : Type} [DecidableEq W] [Fintype W]
variable {ι : Type} (v : ι → (Fin 5 × Rail ↪ W)) (σ : ι → Seed.Rotation) (fX fZ : ι → Poly W)

theorem gadgets_apply_unif (L : List ι) (nd : L.Nodup) (hσ : ∀ i ∈ L, σ i ≠ .identity)
    (hdisj : ∀ i ∈ L, ∀ k ∈ L, i ≠ k → ∀ p p', v i p ≠ v k p')
    (hX : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fX i) w → ∀ p, v k p ≠ w)
    (hZ : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fZ i) w → ∀ p, v k p ≠ w)
    :
    ∃ B : (W → Bool) → ℂ,
      (∀ y y' : W → Bool,
        (∀ k ∈ L, ∀ c : Fin 4, ∀ J, y (v k (c.castSucc, J)) = y' (v k (c.castSucc, J))) →
        (∀ k ∈ L, ∀ w, polyW (fX k) w → y w = y' w) → B y = B y') ∧
      ∀ φ : Ket W, (∀ y, (∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ y (v k p) = true) → φ y = 0) →
      L.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ)
          (L.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) φ) =
        fun z => B z * L.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) φ z := by
  induction L with
  | nil =>
    refine ⟨fun _ => 1, fun _ _ _ _ => rfl, fun φ _ => ?_⟩
    funext z; simp
  | cons i L ih =>
    have hiL : i ∉ L := (List.nodup_cons.mp nd).1
    have ndL : L.Nodup := (List.nodup_cons.mp nd).2
    have mi : i ∈ i :: L := List.mem_cons_self ..
    have mL : ∀ k ∈ L, k ∈ i :: L := fun k hk => List.mem_cons_of_mem _ hk
    have hne : ∀ k ∈ L, i ≠ k := fun k hk e => hiL (e ▸ hk)
    obtain ⟨β, hβ, hfu⟩ := frame_update_rot (v i) (σ i) (hσ i mi) (fX i) (fZ i)
      (fun t ht w hw p => hX i mi i mi w ⟨t, ht, hw⟩ p)
      (fun t ht w hw p => hZ i mi i mi w ⟨t, ht, hw⟩ p)
    obtain ⟨B', hB', hrest⟩ := ih ndL (fun k hk => hσ k (mL k hk))
      (fun a ha b hb => hdisj a (mL a ha) b (mL b hb)) (fun a ha b hb => hX a (mL a ha) b (mL b hb))
      (fun a ha b hb => hZ a (mL a ha) b (mL b hb))
    refine ⟨fun z => β z * B' z, ?_, fun φ hφ => ?_⟩
    · intro y y' hr hf
      dsimp only
      rw [hβ y y' (fun c J => hr i mi c J) (fun t ht w hw => hf i mi w ⟨t, ht, hw⟩),
        hB' y y' (fun k hk => hr k (mL k hk)) (fun k hk => hf k (mL k hk))]
    -- the first gadget
    set φ' := L.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) φ with hφ'
    have hv' : ∀ y, (∃ p, p ≠ (0, .A) ∧ y (v i p) = true) → φ' y = 0 := by
      intro y ⟨p, hp, hy⟩
      refine inFold_vanish v σ fX fZ L (fun w => ∃ p, p ≠ (0, .A) ∧ v i p = w) ?_ ?_ y
        ⟨_, ⟨p, hp, rfl⟩, hy⟩
      · rintro k hk w ⟨p, -, rfl⟩
        exact hdisj i mi k (mL k hk) (hne k hk) p _
      · rintro y ⟨w, ⟨p, hp, rfl⟩, hy⟩
        exact hφ y ⟨i, mi, p, hp, hy⟩
    have h1 : gadgetRot (σ i) (v i) (fX i) (inOp (v i) (σ i) (fX i) (fZ i) φ') =
        diagOp β (outOp (v i) (σ i) (fX i) (fZ i) φ') := by
      funext z; exact hfu φ' hv' z
    -- the phase `β` commutes with the other gadgets
    have h2 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        M.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ) (diagOp β Ψ) =
          diagOp β (M.foldl (fun Ψ i => gadgetRot (σ i) (v i) (fX i) Ψ) Ψ) := by
      intro M hM
      induction M with
      | nil => intro Ψ; rfl
      | cons k M ihM =>
        intro Ψ
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        rw [gadgetRot_diag (σ k) (v k) (fX k) β ?_ Ψ,
          ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk'))]
        intro x x' hx
        apply hβ
        · intro c J
          exact hx _ fun ⟨p, hp⟩ => hdisj i mi k (mL k hk) (hne k hk) _ p hp.symm
        · intro t ht w hw
          exact hx _ fun ⟨p, hp⟩ => hX i mi k (mL k hk) w ⟨t, ht, hw⟩ p hp
    -- the output layer of `i` commutes with the input layers of the others
    have h3 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        outOp (v i) (σ i) (fX i) (fZ i) (M.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) Ψ) =
          M.foldr (fun i φ => inOp (v i) (σ i) (fX i) (fZ i) φ) (outOp (v i) (σ i) (fX i) (fZ i) Ψ) := by
      intro M hM Ψ
      induction M with
      | nil => rfl
      | cons k M ihM =>
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldr_cons]
        rw [out_in_comm v σ fX fZ i k (hdisj i mi k (mL k hk) (hne k hk))
          (hX i mi k (mL k hk)) (hZ i mi k (mL k hk)) (hX k (mL k hk) i mi) (hZ k (mL k hk) i mi)
          (hX i mi i mi), ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk'))]
    have h4 : ∀ (M : List ι), (∀ k ∈ M, k ∈ L) → ∀ Ψ : Ket W,
        M.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) (outOp (v i) (σ i) (fX i) (fZ i) Ψ) =
          outOp (v i) (σ i) (fX i) (fZ i) (M.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) Ψ) := by
      intro M hM Ψ
      induction M with
      | nil => rfl
      | cons k M ihM =>
        have hk := hM k (List.mem_cons_self ..)
        simp only [List.foldr_cons]
        rw [ihM (fun k' hk' => hM k' (List.mem_cons_of_mem _ hk')),
          out_out_comm v σ fX fZ i k (hdisj i mi k (mL k hk) (hne k hk))
            (hX i mi k (mL k hk)) (hZ i mi k (mL k hk)) (hX k (mL k hk) i mi)
            (hZ k (mL k hk) i mi) (hX i mi i mi) (hX k (mL k hk) k (mL k hk))]
    -- the remaining gadgets, by induction
    have hφo : ∀ y, (∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ y (v k p) = true) →
        outOp (v i) (σ i) (fX i) (fZ i) φ y = 0 := by
      rw [outOp_eq _ _ _ _ (hX i mi i mi)]
      intro y ⟨k, hk, p, hp, hy⟩
      refine mono_vanish (outOp_local (v i) (σ i) (fX i) (fZ i))
        (fun w => ∃ k ∈ L, ∃ p, p ≠ (0, .A) ∧ v k p = w) ?_ ?_ y ⟨_, ⟨k, hk, p, hp, rfl⟩, hy⟩
      · rintro w ⟨k, hk, p, -, rfl⟩ ⟨p', hp'⟩
        exact hdisj i mi k (mL k hk) (hne k hk) p' p hp'
      · rintro y ⟨w, ⟨k, hk, p, hp, rfl⟩, hy⟩
        exact hφ y ⟨k, mL k hk, p, hp, hy⟩
    simp only [List.foldl_cons, List.foldr_cons]
    rw [← hφ', h1, h2 L (fun _ h => h), hφ', h3 L (fun _ h => h), hrest _ hφo,
      h4 L (fun _ h => h)]
    funext z
    simp only [diagOp]
    ring

theorem outπ_vertex (v : Fin 5 × Rail ↪ W) (f : Poly W) (y : W → Bool) (p : Fin 5 × Rail) :
    outπ v f y (v p) = if p = (0, .A) then outA v f y else false := by
  unfold outπ load
  by_cases h : p = (0, .A)
  · subst h; simp
  · have h1 : v p ≠ v (0, .A) := fun e => h (v.injective e)
    rw [if_neg h1, if_neg h]
    by_cases h2 : p = (0, .B)
    · subst h2; simp
    · have h3 : v p ≠ v (0, .B) := fun e => h2 (v.injective e)
      rw [if_neg h3, if_pos ⟨p, rfl⟩]

/-- The output layers of several gadgets in closed form. -/
theorem outFold_apply (L : List ι) (nd : L.Nodup)
    (hdisj : ∀ i ∈ L, ∀ k ∈ L, i ≠ k → ∀ p p', v i p ≠ v k p')
    (hX : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fX i) w → ∀ p, v k p ≠ w)
    (hZ : ∀ i ∈ L, ∀ k ∈ L, ∀ w, polyW (fZ i) w → ∀ p, v k p ≠ w)
    (φ : Ket W) (y : W → Bool) :
    ∃ z : W → Bool, (∀ i ∈ L, ∀ p, z (v i p) = if p = (0, .A) then outA (v i) (fX i) y else false) ∧
      (∀ w, (∀ i ∈ L, ∀ p, v i p ≠ w) → z w = y w) ∧
      L.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) φ y =
        (L.map fun i => outC (v i) (σ i) (fX i) (fZ i) y).prod * φ z := by
  have hfold : L.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) φ =
      L.foldr (fun i φ => Mono (outC (v i) (σ i) (fX i) (fZ i)) (outπ (v i) (fX i)) φ) φ := by
    have : ∀ M : List ι, (∀ i ∈ M, i ∈ L) → M.foldr (fun i φ => outOp (v i) (σ i) (fX i) (fZ i) φ) φ =
        M.foldr (fun i φ => Mono (outC (v i) (σ i) (fX i) (fZ i)) (outπ (v i) (fX i)) φ) φ := by
      intro M hM
      induction M with
      | nil => rfl
      | cons k M ih =>
        simp only [List.foldr_cons]
        have hk := hM k (List.mem_cons_self ..)
        rw [ih (fun i hi => hM i (List.mem_cons_of_mem _ hi)), outOp_eq _ _ _ _ (hX k hk k hk)]
    exact this L (fun _ h => h)
  obtain ⟨z, hz1, hz2, hz3⟩ := monoFold L (fun i w => ∃ p, v i p = w) (fun i => outR (v i) (fX i) (fZ i))
    (fun i => outC (v i) (σ i) (fX i) (fZ i)) (fun i => outπ (v i) (fX i))
    (fun i _ => outOp_local _ _ _ _) nd (by
      rintro i hi k hk hik w ⟨p, rfl⟩ (⟨p', h⟩ | h | h)
      · exact hdisj i hi k hk hik p p' h.symm
      · exact hX k hk i hi _ h p rfl
      · exact hZ k hk i hi _ h p rfl) φ y
  refine ⟨z, fun i hi p => ?_, fun w hw => hz2 w fun i hi ⟨p, hp⟩ => hw i hi p hp, ?_⟩
  · rw [hz1 i hi _ ⟨p, rfl⟩, outπ_vertex]
  · rw [hfold, hz3]

end Multi

section Write

variable {N : ℕ} (S : Source N)

theorem fA_off_write (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) {w : Glob S}
    (hw : polyW (fA S j i) w) (i' : Seed.Coord N) : w ≠ gWrite S j i' := by
  rintro rfl
  obtain ⟨c, hc, t, ht, hct⟩ := polyW_liftPoly S _ _ hw
  cases hc
  simp only [labelPoly, List.mem_append, lit, List.mem_singleton] at ht
  rcases ht with rfl | ht
  · simp [ChainWire.toWire] at hct
  · obtain ⟨u, hu, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
    have := (prevAt_zero_props S.blocks j k).2 t ht _ hct
    simp [ChainWire.toWire, Seed.cut] at this

theorem write_bit_sum (c f : Bool) :
    ∑ b : Bool, Slots.scale * Slots.phase (c && b) * Slots.phase (f && b) =
      2 * Slots.scale * (if c = f then 1 else 0) := by
  cases c <;> cases f <;> simp [Slots.phase] <;> ring

/-- P3 (e): `H_{t_{j+1}} (-1)^{Σ_i a_i t_i}` on a state that does not read the
label targets writes the labels `a` into `t_{j+1}` (`Seed.bank_write`
without switches). -/
theorem label_write (j : Fin (S.tDepth + 1)) (Ψ : Ket (Glob S))
    (hΨ : ∀ y y', (∀ w, w ∉ Set.range (writeEmb S j) → y w = y' w) → Ψ y = Ψ y')
    (x : Glob S → Bool) :
    run (hLayer (writesL S j)) (diagOp (Dw S j) Ψ) x =
      (∏ i, (2 * Slots.scale * (if x (gWrite S j i) = eval (fA S j i) x then 1 else 0))) * Ψ x := by
  classical
  have nd : (writesL S j).Nodup := (Finset.nodup_toList _).map (writeEmb S j).injective
  rw [run_hLayer _ nd, sweep_hadamards _ nd]
  have hs : ∀ w, decide (w ∈ writesL S j) = true ↔ w ∈ Set.range (writeEmb S j) := by
    intro w
    simp only [writesL, decide_eq_true_eq, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, Set.mem_range]
  beta_reduce
  rw [hKernel_sum (writeEmb S j) _ hs x]
  have hterm : ∀ a : Seed.Coord N → Bool,
      (∏ i, Slots.scale * Slots.phase (x (writeEmb S j i) && a i)) *
        diagOp (Dw S j) Ψ (glue (writeEmb S j) x a) =
      (∏ i, Slots.scale * Slots.phase (x (gWrite S j i) && a i) *
        Slots.phase (eval (fA S j i) x && a i)) * Ψ x := by
    intro a
    have hg : ∀ w, w ∉ Set.range (writeEmb S j) → glue (writeEmb S j) x a w = x w :=
      fun w hw => glue_off _ _ _ hw
    simp only [diagOp]
    rw [hΨ _ x hg]
    unfold Dw
    have hD : ∀ i, Slots.phase (eval (fA S j i) (glue (writeEmb S j) x a) &&
        glue (writeEmb S j) x a (gWrite S j i)) = Slots.phase (eval (fA S j i) x && a i) := by
      intro i
      rw [eval_congr' _ fun w hw => hg w (by
        rintro ⟨i', rfl⟩; exact fA_off_write S j i hw i' rfl)]
      rw [show gWrite S j i = writeEmb S j i from rfl, glue_apply]
    simp only [hD, Finset.prod_mul_distrib]
    have hwe : ∀ i, writeEmb S j i = gWrite S j i := fun _ => rfl
    simp only [hwe]
    ring
  simp only [hterm]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i b => Slots.scale *
    Slots.phase (x (gWrite S j i) && b) * Slots.phase (eval (fA S j i) x && b))]
  simp only [write_bit_sum]

end Write

end DepthReduction.Manuscript.Relay

end
