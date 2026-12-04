module

public import DepthReduction.Manuscript.GeneralMergeAux8

/-! # The branch amplitude of a pair in closed form (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`). On the support `w_lab = α_0 ⊕ a_in(σ)`, the
branch amplitude of `branch_amp` is evaluated: the sum over the label targets
gives `1` (K10, `t_sum`), and what remains is a sum over the pre-erasure
values `p` of `W_1^{pre}` of a product of one factor per wire (`LW`), the gates
`(-1)^{D_1(u)}` on the input `u = x ⊕ a_in` of the teleportation and
`(-1)^{D_2(y ⊕ s)}` on the outputs shifted by `shift2`, and the input
`Ψ(u)` (`branch_formula`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

section Vals

variable (σ : P.Prev → Bool) (τ : P.Rec → Bool) (yo : P.Y → Bool)

/-- The value of the prepared wire of `a` on the branch: the pre-erasure value
`p` of `W_1^{pre}` on `Y_1`, the output elsewhere. -/
def inp (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) : Bool :=
  if h : P.side a = .y1 then p ⟨a, h⟩ else yo a

/-- The teleported input `u = x ⊕ a_in`, `x = w ⊕ α`. -/
def uIn (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) : Bool :=
  xor (xor (P.inp yo p a) (P.recEval τ (.port a))) (eval (P.aIn a) σ)

/-- The label of the wire `a` in the `κ_1` sites: `α ⊕ a_in` on `Y_0`, `α`
elsewhere. -/
def labA (a : P.Y) : Bool :=
  if P.side a = .y0 then xor (P.recEval τ (.port a)) (eval (P.aIn a) σ) else P.recEval τ (.port a)

/-- The shift of the wire `a` in the gates of `D_2` (`shift2`). -/
noncomputable def shA (a : P.Y) : Bool :=
  match h : P.side a with
  | .y1 => xor (P.recEval τ (.data a)) (xor (P.recEval τ (.pre ⟨a, h⟩))
      (eval (P.m1At a) (P.recEval τ)))
  | .y2 => P.recEval τ (.port a)
  | .y0 => false

/-- The factor of the wire `a` in the branch amplitude. -/
noncomputable def LW (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) : ℂ :=
  (if h : P.side a = .y1 then hFactor true (P.recEval τ (.pre ⟨a, h⟩)) (p ⟨a, h⟩) else 1) *
    (scale * phase (P.recEval τ (.data a) && xor (P.inp yo p a) (P.recEval τ (.port a))) *
      (if h : P.side a = .y1 then (1 / 2 : ℂ) * phase (p ⟨a, h⟩ && yo a) else scale)) *
    phase (eval (P.cIn a) σ && P.uIn σ τ yo p a) *
    phase (eval (P.m1At a) (P.recEval τ) && P.inp yo p a) *
    phase (eval (P.m2At a) (P.recEval τ) && yo a)

end Vals

/-- The sign of the constant monomials of `D_1`. -/
noncomputable def c1 : ℂ := ∏ _i : {i : Fin P.D1.length // ¬ P.D1.get i ≠ []}, phase true

/-- The sign of the constant monomials of `D_2`. -/
noncomputable def c2 : ℂ := ∏ _i : {i : Fin P.D2.length // ¬ P.D2.get i ≠ []}, phase true

/-- The coefficient of the branch: the inner catalysts, the `κ_1` sites, the
`κ_2` groups and the constant monomials. -/
noncomputable def coefL (σ : P.Prev → Bool) (τ : P.Rec → Bool) : ℂ :=
  P.innerC (P.DY (P.recEval τ)) *
    (∏ i : P.T1, Sites.siteCoef (P.k1_pos i) (P.v1 σ i (P.recEval τ))
      (fun w => P.recEval τ (.outer1 i w))) *
    (∏ i : P.T2, P.grpCoefK i (P.recEval τ)) * P.c1 * P.c2

/-! ## The branch word -/

section Branch

variable (σ : P.Prev → Bool) (τ : P.Rec → Bool) (yo : P.Y → Bool)
  (p : {a : P.Y // P.side a = .y1} → Bool) (t : {a : P.Y // P.side a = .y0} → Bool)

/-- The word of the branch at the pre-Hadamard values `p` of `W_1^{pre}` and `t`
of `W_lab`. -/
noncomputable abbrev Zv : PairWire P → Bool :=
  mergeE P.embPL (P.assemble yo τ) (Sum.elim p t)

theorem zv_pre (a : {a : P.Y // P.side a = .y1}) : P.Zv τ yo p t (.pre a) = p a :=
  mergeE_e P.embPL_injective _ _ (.inl a)

theorem zv_lab (a : {a : P.Y // P.side a = .y0}) : P.Zv τ yo p t (.lab a) = t a :=
  mergeE_e P.embPL_injective _ _ (.inr a)

theorem zv_other (w : PairWire P) (hw : w.isPL = false) :
    P.Zv τ yo p t w = P.assemble yo τ w := by
  refine mergeE_out _ _ _ _ fun f hf => ?_
  subst hf
  rcases f with a | a <;> exact absurd hw (by simp [embPL, PairWire.isPL])

theorem zv_rec (w : PairWire P) (hw : w.isPL = false) (hw' : w.workY = none) :
    P.Zv τ yo p t w = P.recEval τ w := by
  rw [zv_other _ _ _ _ _ _ hw, assemble_nonwork _ _ _ _ hw']

theorem zv_work (a : P.Y) : P.Zv τ yo p t (.work a) = yo a :=
  P.zv_other τ yo p t _ rfl

theorem zv_prepIn (a : P.Y) : P.Zv τ yo p t (P.prepIn a) = P.inp yo p a := by
  by_cases h : P.side a = .y1
  · rw [P.prepIn_y1 a h, zv_pre]; simp [inp, h]
  · rw [P.prepIn_ne a h, zv_work]; simp [inp, h]

theorem teleCoefA_zv {E : Type} (eE : E → Bool) (a : P.Y) :
    P.teleCoefA (Sum.elim (P.Zv τ yo p t) eE) a =
      scale * phase (P.recEval τ (.data a) && xor (P.inp yo p a) (P.recEval τ (.port a))) *
        (if h : P.side a = .y1 then (1 / 2 : ℂ) * phase (p ⟨a, h⟩ && yo a) else scale) := by
  simp only [teleCoefA, inVal, Sum.elim_inl, zv_prepIn, zv_pre, zv_work,
    P.zv_rec τ yo p t (.data a) rfl rfl, P.zv_rec τ yo p t (.port a) rfl rfl]

end Branch

/-- The incoming frame on the teleported input. -/
theorem frameIn_act {E : Type} [Fintype E] (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E))
    (x : P.Y → Bool) (eE : E → Bool) :
    ((P.frameIn σ).lift.act Ψ) (Sum.elim x eE) =
      (∏ a, phase (eval (P.cIn a) σ && xor (x a) (eval (P.aIn a) σ))) *
        Ψ (Sum.elim (fun a => xor (x a) (eval (P.aIn a) σ)) eE) := by
  have hx : xorShift (Frame.lift (E := E) (P.frameIn σ)).x (Sum.elim x eE) =
      Sum.elim (fun a => xor (x a) (eval (P.aIn a) σ)) eE := by
    funext w; rcases w with a | e <;> simp [xorShift, Frame.lift, frameIn]
  rw [Frame.act_apply, hx, phase_dot, Fintype.prod_sum_type]
  simp [Frame.lift, frameIn, phase]

/-! ## The catalyst factors on the branch -/

section Members

variable (σ : P.Prev → Bool) (τ : P.Rec → Bool) (yo : P.Y → Bool)

theorem uIn_eq (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) :
    P.uIn σ τ yo p a = xor (P.inp yo p a) (P.labA σ τ a) := by
  unfold uIn labA
  by_cases h : P.side a = .y0
  · simp [h, Bool.xor_assoc]
  · simp [h, (hP.aIn_off a h).1, eval]

theorem v1_lab (i : P.T1) (q : Fin (P.k1 i)) :
    P.v1 σ i (P.recEval τ) q = P.labA σ τ (P.wire1 i q) := by
  unfold v1 labA
  by_cases h : P.side (P.wire1 i q) = .y0
  · rw [P.labelVal1_y0 i q h]; simp only [h, ite_true]
    simp [v0, eval_add, eval_lit, eval_rename, Function.comp_def]
  · rw [P.labelVal1_ne i q h]; simp only [h, ite_false]
    simp [eval_lit]

theorem shift2_eq (i : P.T2) (q : Fin (P.k2 i)) :
    P.shift2 i (P.recEval τ) q = P.shA τ (P.wire2 i q) := by
  unfold shift2 shA
  split <;> split <;> simp_all

theorem c1_sq : P.c1 * P.c1 = 1 := by
  rw [c1, ← Finset.prod_mul_distrib]; simp [phase]

theorem c2_sq : P.c2 * P.c2 = 1 := by
  rw [c2, ← Finset.prod_mul_distrib]; simp [phase]

/-- The gates of the monomials of `D_1` multiply out to `(-1)^{D_1(u)}`. -/
theorem gates1 (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool)
    (t : {a : P.Y // P.side a = .y0} → Bool) :
    ∏ i : P.T1, phase (decide (∀ q, xor (P.Zv τ yo p t (P.prepWire1 i q))
        (P.v1 σ i (P.recEval τ) q) = true)) =
      P.c1 * phase (eval P.D1 (P.uIn σ τ yo p)) := by
  have h : phase (eval P.D1 (P.uIn σ τ yo p)) = P.c1 * ∏ i : P.T1,
      phase (decide (∀ q : Fin (P.k1 i), P.uIn σ τ yo p (P.wire1 i q) = true)) :=
    phase_eval_split P.D1 (P.uIn σ τ yo p)
  have e : ∀ i : P.T1, ∀ q, xor (P.Zv τ yo p t (P.prepWire1 i q)) (P.v1 σ i (P.recEval τ) q) =
      P.uIn σ τ yo p (P.wire1 i q) := by
    intro i q
    rw [prepWire1_eq, zv_prepIn, v1_lab, P.uIn_eq σ τ yo hP]
  simp only [e]
  rw [h, ← mul_assoc, c1_sq, one_mul]

/-- The gates of the monomials of `D_2` multiply out to `(-1)^{D_2(y ⊕ s)}`. -/
theorem gates2 (p : {a : P.Y // P.side a = .y1} → Bool) (t : {a : P.Y // P.side a = .y0} → Bool) :
    ∏ i : P.T2, phase (decide (∀ q, xor (P.Zv τ yo p t (P.prepWire2 i q))
        (P.shift2 i (P.recEval τ) q) = true)) =
      P.c2 * phase (eval P.D2 fun a => xor (yo a) (P.shA τ a)) := by
  have h : phase (eval P.D2 fun a => xor (yo a) (P.shA τ a)) = P.c2 * ∏ i : P.T2,
      phase (decide (∀ q : Fin (P.k2 i), xor (yo (P.wire2 i q)) (P.shA τ (P.wire2 i q)) = true)) :=
    phase_eval_split P.D2 fun a => xor (yo a) (P.shA τ a)
  have e : ∀ i : P.T2, ∀ q, xor (P.Zv τ yo p t (P.prepWire2 i q)) (P.shift2 i (P.recEval τ) q) =
      xor (yo (P.wire2 i q)) (P.shA τ (P.wire2 i q)) := by
    intro i q
    rw [prepWire2, zv_work, shift2_eq]
  simp only [e]
  rw [h, ← mul_assoc, c2_sq, one_mul]

/-- **The catalyst factors** of the branch (GM-5, GM-7, G6). -/
theorem members_eq (hP : P.WF) (hs : P.LabSupp σ τ) (p : {a : P.Y // P.side a = .y1} → Bool)
    (t : {a : P.Y // P.side a = .y0} → Bool) :
    ∏ g, P.memOut σ (P.DY (P.recEval τ)) g (P.Zv τ yo p t) (famRes P.embOut (P.Zv τ yo p t) g) =
      (∏ i : P.T1, Sites.siteCoef (P.k1_pos i) (P.v1 σ i (P.recEval τ))
          (fun w => P.recEval τ (.outer1 i w))) *
        (∏ i : P.T2, P.grpCoefK i (P.recEval τ)) * P.c1 * P.c2 *
        (phase (eval P.D1 (P.uIn σ τ yo p)) * phase (eval P.D2 fun a => xor (yo a) (P.shA τ a)) *
          (∏ a, phase (eval (P.m1At a) (P.recEval τ) && P.inp yo p a)) *
          ∏ a, phase (eval (P.m2At a) (P.recEval τ) && yo a)) := by
  set Zv := P.Zv τ yo p t with hZv
  have hres1 : ∀ i, famRes P.embOut Zv (.inl i) = fun w => P.recEval τ (.outer1 i w) := fun i =>
    funext fun w => P.zv_rec τ yo p t _ rfl rfl
  have hres2 : ∀ i, famRes P.embOut Zv (.inr i) = fun w => P.recEval τ (.outer2 i w) := fun i =>
    funext fun w => P.zv_rec τ yo p t _ rfl rfl
  have hv1 : ∀ i, P.v1 σ i Zv = P.v1 σ i (P.recEval τ) := fun i =>
    P.v1_congr σ i fun a => P.zv_rec τ yo p t _ rfl rfl
  have hT1 : ∀ i : P.T1, P.memOut σ (P.DY (P.recEval τ)) (.inl i) Zv (famRes P.embOut Zv (.inl i)) =
      Sites.siteCoef (P.k1_pos i) (P.v1 σ i (P.recEval τ)) (fun w => P.recEval τ (.outer1 i w)) *
        phase (decide (∀ q, xor (Zv (P.prepWire1 i q)) (P.v1 σ i (P.recEval τ) q) = true)) *
        ∏ T, phase (eval (P.m1 i T) (P.recEval τ) &&
          CatalystSplitting.parity (fun q => Zv (P.prepWire1 i q)) T.1) := by
    intro i
    rw [hres1, memOut_inl, hv1]
    exact P.kappaOne_pair i (P.recEval τ) σ (fun q =>
      (P.labelVal1_supp σ τ hs i q (P.recEval τ) fun a => rfl).symm) _
  have hT2 : ∀ i : P.T2, P.memOut σ (P.DY (P.recEval τ)) (.inr i) Zv (famRes P.embOut Zv (.inr i)) =
      P.grpCoefK i (P.recEval τ) *
        phase (decide (∀ q, xor (Zv (P.prepWire2 i q)) (P.shift2 i (P.recEval τ) q) = true)) *
        ∏ S, phase (eval (P.m2 i S) (P.recEval τ) &&
          CatalystSplitting.parity (fun q => Zv (P.prepWire2 i q)) S.1) := by
    intro i
    rw [hres2, memOut_inr]
    exact P.kappaTwo_pair i (P.recEval τ) Zv
  have hz2 : ∀ i : P.T2, (fun q => Zv (P.prepWire2 i q)) = fun q => yo (P.wire2 i q) := fun i =>
    funext fun q => P.zv_work τ yo p t _
  rw [Fintype.prod_sum_type]
  simp only [hT1, hT2, Finset.prod_mul_distrib, hz2, frame1_prod, frame2_prod]
  rw [hZv, P.gates1 σ τ yo hP p t, P.gates2 τ yo p t]
  simp only [zv_prepIn]
  ring

end Members

/-! ## The sums over `W_lab` and `W_1^{pre}` -/

omit P in
theorem prod_subtype_dite {Y : Type*} [Fintype Y] (q : Y → Prop) [DecidablePred q]
    (g : {a // q a} → ℂ) : ∏ f, g f = ∏ a, (if h : q a then g ⟨a, h⟩ else 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ q]
  have h2 : ∏ a ∈ Finset.univ.filter (fun a => ¬ q a), (if h : q a then g ⟨a, h⟩ else 1) = 1 :=
    Finset.prod_eq_one fun a ha => by simp [(Finset.mem_filter.1 ha).2]
  rw [h2, mul_one]
  rw [Finset.prod_subtype (p := q) (Finset.univ.filter q) (by simp)
    (fun a => if h : q a then g ⟨a, h⟩ else 1)]
  refine Finset.prod_congr rfl fun f _ => ?_
  simp [f.2]

theorem labW_eq (σ : P.Prev → Bool) (τ : P.Rec → Bool) (yo : P.Y → Bool)
    (p : {a : P.Y // P.side a = .y1} → Bool) (t : {a : P.Y // P.side a = .y0} → Bool) :
    phase (eval P.labWrite (Sum.elim (P.Zv τ yo p t) σ)) =
      ∏ a : {a : P.Y // P.side a = .y0}, phase (P.labA σ τ a.1 && t a) := by
  rw [labWrite, phase_eval_sum, List.map_map, Finset.prod_map_toList]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, eval_mul, v0, eval_add, eval_lit, Sum.elim_inl, eval_rename,
    Function.comp_def, Sum.elim_inr, zv_lab, P.zv_rec τ yo p t (.port a.1) rfl rfl, labA, a.2]
  rfl

theorem t_sum (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ) :
    scale ^ Fintype.card {a : P.Y // P.side a = .y0} *
      ∑ t : {a : P.Y // P.side a = .y0} → Bool, ∏ a, (hFactor true (P.recEval τ (.lab a)) (t a) *
        phase (P.labA σ τ a.1 && t a)) = 1 := by
  rw [← Fintype.prod_sum (fun a b => hFactor true (P.recEval τ (.lab a)) b *
    phase (P.labA σ τ a.1 && b))]
  have h : ∀ a : {a : P.Y // P.side a = .y0}, ∑ b, hFactor true (P.recEval τ (.lab a)) b *
      phase (P.labA σ τ a.1 && b) = 2 * scale := by
    intro a
    have hl : P.labA σ τ a.1 = P.recEval τ (.lab a) := by
      simp only [labA, a.2, ite_true]; exact (hs a.1 a.2).symm
    rw [hl, Fintype.sum_bool]
    cases P.recEval τ (.lab a) <;> simp [hFactor, phase] <;> ring
  simp only [h, Finset.prod_const, Finset.card_univ, ← mul_pow]
  have : scale * (2 * scale) = 1 := by linear_combination 2 * scale_sq
  rw [this, one_pow]

theorem inVal_zv {E : Type} (τ : P.Rec → Bool) (yo : P.Y → Bool)
    (p : {a : P.Y // P.side a = .y1} → Bool) (t : {a : P.Y // P.side a = .y0} → Bool) (eE : E → Bool) :
    P.inVal (Sum.elim (P.Zv τ yo p t) eE) = fun a => xor (P.inp yo p a) (P.recEval τ (.port a)) := by
  funext a
  simp only [inVal, Sum.elim_inl, zv_prepIn, P.zv_rec τ yo p t (.port a) rfl rfl]

/-- One term of the branch sum, in closed form. -/
theorem summand_eq (hP : P.WF) (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ)
    {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (yo : P.Y → Bool) (eE : E → Bool)
    (p : {a : P.Y // P.side a = .y1} → Bool) (t : {a : P.Y // P.side a = .y0} → Bool) :
    (∏ f, hFactor true (P.assemble yo τ (P.embPL f)) (Sum.elim p t f)) *
      famKet P.embOut (fun y' => phase (eval P.labWrite (Sum.elim y' σ)) *
          (P.innerC (P.DY (P.recEval τ)) * P.ncPart ((P.frameIn σ).lift.act Ψ) eE y'))
        (P.memOut σ (P.DY (P.recEval τ))) (P.Zv τ yo p t) =
      P.coefL σ τ * ((∏ a, P.LW σ τ yo p a) * phase (eval P.D1 (P.uIn σ τ yo p)) *
        phase (eval P.D2 fun a => xor (yo a) (P.shA τ a)) * Ψ (Sum.elim (P.uIn σ τ yo p) eE)) *
      (scale ^ Fintype.card {a : P.Y // P.side a = .y0} *
        ∏ a : {a : P.Y // P.side a = .y0}, (hFactor true (P.recEval τ (.lab a)) (t a) *
          phase (P.labA σ τ a.1 && t a))) := by
  rw [famKet_apply, P.members_eq σ τ yo hP hs p t, labW_eq, ncPart, inVal_zv, frameIn_act]
  have hF : (∏ f, hFactor true (P.assemble yo τ (P.embPL f)) (Sum.elim p t f)) =
      (∏ a, (if h : P.side a = .y1 then hFactor true (P.recEval τ (.pre ⟨a, h⟩)) (p ⟨a, h⟩) else 1)) *
        ∏ a : {a : P.Y // P.side a = .y0}, hFactor true (P.recEval τ (.lab a)) (t a) := by
    rw [Fintype.prod_sum_type, prod_subtype_dite]
    rfl
  have hT : ∀ a, P.teleCoefA (Sum.elim (P.Zv τ yo p t) eE) a =
      scale * phase (P.recEval τ (.data a) && xor (P.inp yo p a) (P.recEval τ (.port a))) *
        (if h : P.side a = .y1 then (1 / 2 : ℂ) * phase (p ⟨a, h⟩ && yo a) else scale) :=
    P.teleCoefA_zv τ yo p t eE
  simp only [hF, hT]
  have hu : (fun a => xor (xor (P.inp yo p a) (P.recEval τ (.port a))) (eval (P.aIn a) σ)) =
      P.uIn σ τ yo p := rfl
  rw [hu]
  simp only [LW, coefL, Finset.prod_mul_distrib, uIn]
  ring

/-- **The branch amplitude in closed form** (on the support of
`lem:general-merge`): after the sum over the label targets (K10), a sum over
the pre-erasure values `p` of `W_1^{pre}`. -/
theorem branch_formula (hP : P.WF) (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ)
    {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (y : P.Y ⊕ E → Bool) :
    P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) y =
      P.coefL σ τ * ∑ p : {a : P.Y // P.side a = .y1} → Bool,
        (∏ a, P.LW σ τ (fun a => y (.inl a)) p a) *
          phase (eval P.D1 (P.uIn σ τ (fun a => y (.inl a)) p)) *
          phase (eval P.D2 fun a => xor (y (.inl a)) (P.shA τ a)) *
          Ψ (Sum.elim (P.uIn σ τ (fun a => y (.inl a)) p) fun e => y (.inr e)) := by
  rw [branch_amp, P.DZ_eq σ τ hs]
  have hsplit : ∀ F : (P.PLIdx → Bool) → ℂ, ∑ v, F v = ∑ p, ∑ t, F (Sum.elim p t) := fun F => by
    rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  simp only [summand_eq P hP σ τ hs]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [P.t_sum σ τ hs, mul_one]

end PairData

end DepthReduction.Manuscript.Pair
