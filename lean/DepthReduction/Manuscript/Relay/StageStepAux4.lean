module

public import DepthReduction.Manuscript.Relay.StageStepAux3

/-! # The chain step of one stage, regrouped site by site

For a stage `j` of the relayed seed pass (`lem:relayed`, `construction.tex`,
`sec:compose`, `sec:relay`)):
the step `H_{Y_{j+1}} D_{j+1}` after the gadget heads is
`H_{t_{j+1}} · (-1)^{Σ_i a_i t_i} · ∏_q gadgetRot_q`, the label write and the
coherent `T` corrections of `lem:coherent-gadget` (`stepGlob_split`):

* `cutG_iff`: `Y_{j+1}` is the label targets and gadget columns `0–3` of the
  stage's sites;
* `fA_off_vertex`: the label polynomials read no gadget vertex of the stage;
* `stepGlob_split`: the regrouping (`hLayer_append`, `bank_split`,
  `run_diag_comm`, `foldl_interleave`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## The wires of `Y_{j+1}` -/

/-- The label targets `t_{j+1}`, listed. -/
def writesL (j : Fin (S.tDepth + 1)) : List (Glob S) :=
  (Finset.univ : Finset (Seed.Coord N)).toList.map (writeEmb S j)

/-- The gadget columns `0–3` of the sites of stage `j`, listed. -/
def vertL (j : ℕ) : List (Glob S) :=
  (sitesL S j).flatMap fun r => colWires (vG S (site S r)) [0, 1, 2, 3]

theorem mem_colWires03 (g : S.TSite) (w : Glob S) :
    w ∈ colWires (vG S g) [0, 1, 2, 3] ↔ ∃ c : Fin 4, ∃ r, w = gVertex S g c r := by
  simp only [colWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, vG_0, vG_1, vG_2, vG_3, railBit]
  constructor
  · rintro (h | h | h | h | h | h | h | h) <;> exact ⟨_, _, h⟩
  · rintro ⟨c, r, rfl⟩
    fin_cases c <;> cases r <;> simp

theorem site_of_fst {j : ℕ} (g : S.TSite) (hg : g.1.val = j) : ∃ r : Rot S j, site S r = g := by
  obtain ⟨⟨k, hk⟩, q, hq⟩ := g
  simp only at hg
  subst hg
  exact ⟨⟨q, by rw [rot_fin S ⟨k, hk⟩]; exact hq⟩, rfl⟩

theorem mem_vertL (j : ℕ) (w : Glob S) :
    w ∈ vertL S j ↔ ∃ g : S.TSite, g.1.val = j ∧ ∃ c : Fin 4, ∃ r, w = gVertex S g c r := by
  simp only [vertL, List.mem_flatMap, mem_colWires03]
  constructor
  · rintro ⟨r, -, c, b, rfl⟩
    exact ⟨site S r, site_fst S r, c, b, rfl⟩
  · rintro ⟨g, hg, c, b, rfl⟩
    obtain ⟨r, rfl⟩ := site_of_fst S g hg
    exact ⟨r, mem_sitesL S r, c, b, rfl⟩

/-- `Y_{j+1}` on all names: the label targets and the gadget columns `0–3` of
the sites of stage `j`. -/
theorem cutG_iff (j : Fin (S.tDepth + 1)) (w : Glob S) :
    cutG S j w = true ↔ w ∈ writesL S j ++ vertL S j := by
  rw [List.mem_append, mem_vertL]
  have hw : ∀ w, w ∈ writesL S j ↔ ∃ i, w = gWrite S j i := by
    intro w
    simp only [writesL, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [hw]
  have hj := j.isLt
  rcases w with ((⟨k, i⟩ | ⟨k, i⟩ | ⟨g, c, r⟩)) | v
  · simp [cutG, relayCut, ChainWire.toWire, Seed.cut, gWrite, sWrite, gVertex, sVertex, siteToGlob]
  · simp only [cutG, relayCut, ChainWire.toWire, Seed.cut, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h, -⟩
      left
      refine ⟨i, ?_⟩
      have : k = j := Fin.ext (by omega)
      subst this; rfl
    · rintro (⟨i', hi⟩ | ⟨g, -, c, b, hb⟩)
      · simp only [gWrite, sWrite, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inl,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hi
        rw [hi.1]; omega
      · simp [gVertex, sVertex, siteToGlob] at hb
  · simp only [cutG, relayCut, ChainWire.toWire, Seed.cut, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have := g.1.isLt
    constructor
    · rintro ⟨h, -⟩
      right
      exact ⟨g, by omega, c, r, rfl⟩
    · rintro (⟨i', hi⟩ | ⟨g', hg', c', b, hb⟩)
      · simp [gWrite, sWrite, siteToGlob] at hi
      · simp only [gVertex, sVertex, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inl,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
        rw [hb.1]; omega
  · simp only [cutG, Bool.false_eq_true, false_iff, not_or, not_exists]
    refine ⟨fun i h => ?_, fun g ⟨_, c, b, h⟩ => ?_⟩
    · simp [gWrite, sWrite, siteToGlob] at h
    · simp [gVertex, sVertex, siteToGlob] at h

theorem colWires03_nodup : (colWires gv [0, 1, 2, 3]).Nodup := by decide

theorem writesL_vertL_nodup (j : Fin (S.tDepth + 1)) : (writesL S j ++ vertL S j).Nodup := by
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map (writeEmb S j).injective, ?_, ?_⟩
  · unfold vertL
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [colWires_vG]; exact colWires03_nodup.map (eG S _).injective
    · refine (sitesL_nodup S j).imp ?_
      intro a b hab w ha hb
      simp only [colWires_vG] at ha hb
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u', -, h⟩ := List.mem_map.mp hb
      exact eG_disj S (fun e => hab (site_injective S e).symm) u' u h
  · intro a ha b hb e
    subst e
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨g, -, c, r, h⟩ := (mem_vertL S j _).mp hb
    simp [writeEmb, gWrite, sWrite, gVertex, sVertex, siteToGlob] at h

/-- The chain step `H_{Y_{j+1}} D_{j+1}` as a Hadamard layer after a diagonal. -/
theorem stepGlob_run (j : Fin (S.tDepth + 1)) (Ψ : Ket (Glob S)) :
    stepGlob S j Ψ = run (hLayer (writesL S j ++ vertL S j))
      (diagOp (fun y => Slots.phase (eval (bankPoly S j) (seedVal S y))) Ψ) := by
  classical
  funext x
  rw [stepGlob_apply S j j.isLt Ψ x, run_hLayer _ (writesL_vertL_nodup S j),
    sweep_hadamards _ (writesL_vertL_nodup S j)]
  have hk : cutG S j = fun w => decide (w ∈ writesL S j ++ vertL S j) := by
    funext w
    by_cases h : w ∈ writesL S j ++ vertL S j
    · simp only [h, decide_true]; exact (cutG_iff S j w).mpr h
    · simp only [h, decide_false]
      cases hc : cutG S j w
      · rfl
      · exact absurd ((cutG_iff S j w).mp hc) h
  rw [hk]
  rfl

theorem hLayer_flatMap {W ι : Type} [DecidableEq W] [Fintype W] (L : List ι) (f : ι → List W)
    (nd : (L.flatMap f).Nodup) (X : Ket W) :
    run (hLayer (L.flatMap f)) X = L.foldl (fun Ψ r => run (hLayer (f r)) Ψ) X := by
  induction L generalizing X with
  | nil =>
    simp only [List.flatMap_nil, List.foldl_nil]
    rw [run_hLayer _ List.nodup_nil]; rfl
  | cons r L ih =>
    rw [List.flatMap_cons] at nd ⊢
    rw [List.foldl_cons, ← ih (List.nodup_append.mp nd).2.1, hLayer_append _ _ nd]

/-! ## The label polynomials read no gadget vertex of the stage -/

theorem fA_off_vertex (j : ℕ) (i : Seed.Coord N) {w : Glob S} (hw : polyW (fA S j i) w)
    (g : S.TSite) (hg : g.1.val = j) (p : Fin 5 × Rail) : vG S g p ≠ w := by
  intro e
  obtain ⟨c, hc, t, ht, hct⟩ := polyW_liftPoly S _ w hw
  subst e
  rcases vG_cases S g p with ⟨c', r, h⟩ | ⟨r, h⟩ <;> rw [h] at hc
  · cases hc
    simp only [labelPoly, List.mem_append, lit, List.mem_singleton] at ht
    rcases ht with rfl | ht
    · simp [ChainWire.toWire] at hct
    · obtain ⟨u, hu, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
      have := (prevAt_zero_props S.blocks j k).2 t ht _ hct
      simp [ChainWire.toWire, Seed.cut, hg] at this
  · simp [gCol4, sCol4, siteToGlob] at hc

theorem gsw_vertex {W : Type} (v : Fin 5 × Rail ↪ W) {t : List W} (ht : t ∈ gsw v) {w : W}
    (hw : w ∈ t) : ∃ i, v i = w := by
  revert t w
  simp [gsw, switchGraph, mul, lit]

theorem mem_mul_wire {α : Type*} {p q : Poly α} {t : List α} (ht : t ∈ mul p q) {w : α}
    (hw : w ∈ t) : (∃ u ∈ p, w ∈ u) ∨ (∃ u ∈ q, w ∈ u) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul_poly ht
  rcases List.mem_append.mp hw with h | h
  · exact Or.inl ⟨u, hu, h⟩
  · exact Or.inr ⟨v, hv, h⟩

/-! ## The regrouping -/

theorem vG_disj {g g' : S.TSite} (h : g ≠ g') (p p' : Fin 5 × Rail) : vG S g p ≠ vG S g' p' :=
  eG_disj S h (gv p) (gv p')

/-- The label write `(-1)^{Σ_i a_i t_i}` of `D_{j+1}`. -/
def Dw (j : Fin (S.tDepth + 1)) (y : Glob S → Bool) : ℂ :=
  ∏ i, Slots.phase (eval (fA S j i) y && y (gWrite S j i))

/-- The gadget switch `(-1)^{a_{(q,X)} G_sw,q}` of a rotated qubit of stage `j`. -/
def dswP (j : ℕ) (r : Rot S j) : Poly (Glob S) := mul (fA S j (r.1, .X)) (gsw (vG S (site S r)))

theorem foldl_action {W ι : Type} (L : List ι) (p : ι → Poly W) (Ψ : Ket W) (y : W → Bool) :
    L.foldl (fun Ψ r => NativeBank.action (p r) Ψ) Ψ y =
      (L.map fun r => Slots.phase (eval (p r) y)).prod * Ψ y := by
  induction L generalizing Ψ with
  | nil => simp
  | cons r L ih =>
    rw [List.foldl_cons, ih]
    simp only [NativeBank.action, List.map_cons, List.prod_cons]
    ring

theorem diag_bank (j : Fin (S.tDepth + 1)) (Ψ : Ket (Glob S)) :
    diagOp (fun y => Slots.phase (eval (bankPoly S j) (seedVal S y))) Ψ =
      diagOp (Dw S j) ((sitesL S j).foldl (fun Ψ r => NativeBank.action (dswP S j r) Ψ) Ψ) := by
  funext y
  simp only [diagOp]
  rw [foldl_action, bank_split, sitesL, Finset.prod_map_toList]
  simp only [dswP, eval_mul, Dw]
  ring

theorem Dw_congr (j : Fin (S.tDepth + 1)) {x x' : Glob S → Bool}
    (h : ∀ w, ((∃ i, polyW (fA S j i) w) ∨ ∃ i, w = gWrite S j i) → x w = x' w) :
    Dw S j x = Dw S j x' := by
  unfold Dw
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_congr' _ fun w hw => h w (Or.inl ⟨i, hw⟩), h _ (Or.inr ⟨i, rfl⟩)]

theorem hcols_Dw (j : Fin (S.tDepth + 1)) (r : Rot S j) (Z : Ket (Glob S)) :
    run (hLayer (colWires (vG S (site S r)) [0, 1, 2, 3])) (diagOp (Dw S j) Z) =
      diagOp (Dw S j) (run (hLayer (colWires (vG S (site S r)) [0, 1, 2, 3])) Z) := by
  apply run_diag_comm
  intro x x' hx
  apply Dw_congr
  rintro w (⟨i, hw⟩ | ⟨i, rfl⟩) <;> apply hx <;> intro ht <;>
    obtain ⟨p, hp⟩ := mem_colWires (touches_hLayer _ ht)
  · exact fA_off_vertex S j i hw (site S r) (site_fst S r) p hp
  · exact vG_ne_write S _ p j i hp

theorem dsw_H_comm (j : Fin (S.tDepth + 1)) (a b : Rot S j) (hab : a ≠ b) (Z : Ket (Glob S)) :
    NativeBank.action (dswP S j a) (run (hLayer (colWires (vG S (site S b)) [0, 1, 2, 3])) Z) =
      run (hLayer (colWires (vG S (site S b)) [0, 1, 2, 3])) (NativeBank.action (dswP S j a) Z) := by
  apply action_run_comm
  intro t ht w hw hT
  obtain ⟨p, hp⟩ := mem_colWires (touches_hLayer _ hT)
  rcases mem_mul_wire ht hw with ⟨u, hu, hwu⟩ | ⟨u, hu, hwu⟩
  · exact fA_off_vertex S j _ ⟨u, hu, hwu⟩ (site S b) (site_fst S b) p hp
  · obtain ⟨p', rfl⟩ := gsw_vertex _ hu hwu
    exact vG_disj S (fun e => hab (site_injective S e).symm) _ _ hp

theorem headOp_H_comm (j : Fin (S.tDepth + 1)) (a b : Rot S j) (hab : a ≠ b) (Z : Ket (Glob S)) :
    headOp S (site S a) (run (hLayer (colWires (vG S (site S b)) [0, 1, 2, 3])) Z) =
      run (hLayer (colWires (vG S (site S b)) [0, 1, 2, 3])) (headOp S (site S a) Z) := by
  apply headOp_comm
  intro p hT
  obtain ⟨p', hp'⟩ := mem_colWires (touches_hLayer _ hT)
  exact vG_disj S (fun e => hab (site_injective S e).symm) _ _ hp'

theorem headOp_dsw_comm (j : Fin (S.tDepth + 1)) (a b : Rot S j) (hab : a ≠ b) (Z : Ket (Glob S)) :
    headOp S (site S a) (NativeBank.action (dswP S j b) Z) =
      NativeBank.action (dswP S j b) (headOp S (site S a) Z) := by
  apply headOp_action_comm
  intro t ht w hw i
  rcases mem_mul_wire ht hw with ⟨u, hu, hwu⟩ | ⟨u, hu, hwu⟩
  · exact fA_off_vertex S j _ ⟨u, hu, hwu⟩ (site S a) (site_fst S a) i
  · obtain ⟨p', rfl⟩ := gsw_vertex _ hu hwu
    exact vG_disj S (fun e => hab (site_injective S e)) _ _

/-- P3 (c): the chain step of stage `j` after the gadget heads is the label
write `H_{t_{j+1}} (-1)^{Σ a_i t_i}` after the coherent corrections
`gadgetRot` of all sites of the stage. -/
theorem stepGlob_split (j : Fin (S.tDepth + 1)) (X : Ket (Glob S)) :
    stepGlob S j ((sitesL S j).foldl (fun Ψ r => headOp S (site S r) Ψ) X) =
      run (hLayer (writesL S j)) (diagOp (Dw S j) ((sitesL S j).foldl
        (fun Ψ r => gadgetRot (siteRotation S (site S r)) (vG S (site S r)) (fA S j (r.1, .X)) Ψ)
          X)) := by
  have nd := writesL_vertL_nodup S j
  have nd' : (vertL S j ++ writesL S j).Nodup := List.nodup_append_comm.mp nd
  rw [stepGlob_run, hLayer_congr (l' := vertL S j ++ writesL S j) (fun w => by
    simp only [List.mem_append]; exact or_comm), ← hLayer_append _ _ nd', diag_bank]
  have ndv : (vertL S j).Nodup := (List.nodup_append.mp nd).2.1
  unfold vertL at ndv ⊢
  rw [hLayer_flatMap _ _ ndv]
  congr 1
  rw [foldl_comm_past (diagOp (Dw S j))
    (fun r Ψ => run (hLayer (colWires (vG S (site S r)) [0, 1, 2, 3])) Ψ) _
    (fun r _ y => (hcols_Dw S j r y).symm)]
  congr 1
  rw [foldl_interleave (· ≠ ·) (fun r Ψ => NativeBank.action (dswP S j r) Ψ)
    (fun r Ψ => run (hLayer (colWires (vG S (site S r)) [0, 1, 2, 3])) Ψ) _ (sitesL_nodup S j)
    (fun a _ b _ hba y => dsw_H_comm S j a b (Ne.symm hba) y)]
  rw [foldl_interleave (· ≠ ·) (fun r Ψ => headOp S (site S r) Ψ)
    (fun r Ψ => run (hLayer (colWires (vG S (site S r)) [0, 1, 2, 3]))
      (NativeBank.action (dswP S j r) Ψ)) _ (sitesL_nodup S j)
    (fun a _ b _ hba y => by
      rw [headOp_H_comm S j a b (Ne.symm hba), headOp_dsw_comm S j a b (Ne.symm hba)])]
  rfl

end DepthReduction.Manuscript.Relay

end
