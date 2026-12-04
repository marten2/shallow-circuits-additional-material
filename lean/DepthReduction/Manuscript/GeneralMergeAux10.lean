module

public import DepthReduction.Manuscript.GeneralMergeAux9

/-! # The pair identity on the support (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`). The right-hand side
`P_out(σ, τ) (D_2 H_{Y_1} D_1 Ψ)` is written as a sum over the values `u_1` of
`Y_1` before `H_{Y_1}` (`rhs_formula`); with `u_1 = p ⊕ α_1` (the hop through
`|Ω⟩` and the erasure, K7) every wire contributes the same factor to both
sides up to a constant `KW` depending only on `(σ, τ)` (`LW_eq`), which gives
the identity on the support `w_lab = α_0 ⊕ a_in(σ)` (`general_merge_supp`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-! ## The values on each side -/

section Sides

variable (σ : P.Prev → Bool) (τ : P.Rec → Bool)

theorem frameOutX_y0 (a : P.Y) (h : P.side a = .y0) :
    P.frameOutX σ τ a = xor (P.recEval τ (.port a)) (eval (P.aIn a) σ) := by
  unfold frameOutX; split <;> simp_all

theorem frameOutX_y1 (a : P.Y) (h : P.side a = .y1) :
    P.frameOutX σ τ a = xor (P.recEval τ (.data a)) (xor (P.recEval τ (.pre ⟨a, h⟩))
      (eval (P.m1At a) (P.recEval τ))) := by
  unfold frameOutX; split <;> simp_all

theorem frameOutX_y2 (a : P.Y) (h : P.side a = .y2) :
    P.frameOutX σ τ a = P.recEval τ (.port a) := by
  unfold frameOutX; split <;> simp_all

theorem frameOutZ_y0 (a : P.Y) (h : P.side a = .y0) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.data a)) (xor (eval (P.cIn a) σ)
      (eval (P.m1At a) (P.recEval τ))) := by
  unfold frameOutZ; split <;> simp_all

theorem frameOutZ_y1 (a : P.Y) (h : P.side a = .y1) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.port a)) (eval (P.m2At a) (P.recEval τ)) := by
  unfold frameOutZ; split <;> simp_all

theorem frameOutZ_y2 (a : P.Y) (h : P.side a = .y2) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.data a)) (eval (P.m2At a) (P.recEval τ)) := by
  unfold frameOutZ; split <;> simp_all

theorem shA_y1 (a : P.Y) (h : P.side a = .y1) :
    P.shA τ a = xor (P.recEval τ (.data a)) (xor (P.recEval τ (.pre ⟨a, h⟩))
      (eval (P.m1At a) (P.recEval τ))) := by
  unfold shA; split <;> simp_all

theorem shA_y2 (a : P.Y) (h : P.side a = .y2) : P.shA τ a = P.recEval τ (.port a) := by
  unfold shA; split <;> simp_all

theorem m1At_y2 (hP : P.WF) (a : P.Y) (h : P.side a = .y2) (Y : PairWire P → Bool) :
    eval (P.m1At a) Y = false := by
  have he : (Finset.univ : Finset (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i) × Fin (P.k1 i))).filter
      (fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire1 x.1 x.2.2 = a) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
    have hm : P.wire1 x.1 x.2.2 ∈ P.D1.get x.1.1 := List.get_mem _ _
    exact hP.d1 _ (List.get_mem _ _) _ hm (hx.2 ▸ h)
  rw [m1At, he, Finset.toList_empty]
  rfl

theorem m2At_y0 (hP : P.WF) (a : P.Y) (h : P.side a = .y0) (Y : PairWire P → Bool) :
    eval (P.m2At a) Y = false := by
  have he : (Finset.univ : Finset (Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i) × Fin (P.k2 i))).filter
      (fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire2 x.1 x.2.2 = a) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
    have hm : P.wire2 x.1 x.2.2 ∈ P.D2.get x.1.1 := List.get_mem _ _
    exact hP.d2 _ (List.get_mem _ _) _ hm (hx.2 ▸ h)
  rw [m2At, he, Finset.toList_empty]
  rfl

end Sides

/-! ## The right-hand side -/

section RHS

variable (σ : P.Prev → Bool) (τ : P.Rec → Bool) (yo : P.Y → Bool)

/-- The input word of `H_{Y_1}` on the right-hand side: `u_1` on `Y_1`, the
outputs shifted by `P_out` elsewhere. -/
noncomputable def W (u1 : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) : Bool :=
  if h : P.side a = .y1 then u1 ⟨a, h⟩ else xor (yo a) (P.frameOutX σ τ a)

/-- The factor of the wire `a` on the right-hand side: the `Z` part of `P_out`
and the kernel of `H_{Y_1}`. -/
noncomputable def RW (u1 : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) : ℂ :=
  phase (P.frameOutZ σ τ a && xor (yo a) (P.frameOutX σ τ a)) *
    (if h : P.side a = .y1 then hFactor true (xor (yo a) (P.frameOutX σ τ a)) (u1 ⟨a, h⟩) else 1)

/-- The constant factor of the wire `a`. -/
noncomputable def KW (a : P.Y) : ℂ :=
  match h : P.side a with
  | .y0 => scale ^ 2 * phase (xor (P.recEval τ (.data a) && eval (P.aIn a) σ)
      (eval (P.m1At a) (P.recEval τ) && xor (P.recEval τ (.port a)) (eval (P.aIn a) σ)))
  | .y1 => scale / 2 * phase (xor (P.recEval τ (.port a) && P.recEval τ (.data a))
      (eval (P.m2At a) (P.recEval τ) && xor (P.recEval τ (.data a))
        (xor (P.recEval τ (.pre ⟨a, h⟩)) (eval (P.m1At a) (P.recEval τ)))))
  | .y2 => scale ^ 2 * phase (eval (P.m2At a) (P.recEval τ) && P.recEval τ (.port a))

/-- The values before `H_{Y_1}` matching the pre-erasure values `p`:
`u_1 = p ⊕ α_1`. -/
def u1Of (p : {a : P.Y // P.side a = .y1} → Bool) : {a : P.Y // P.side a = .y1} → Bool :=
  fun f => xor (p f) (P.recEval τ (.port f.1))

theorem LW_eq_y0 (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y)
    (h : P.side a = .y0) : P.LW σ τ yo p a = P.KW σ τ a * P.RW σ τ yo (P.u1Of τ p) a := by
  have h1 : P.side a ≠ .y1 := by rw [h]; decide
  have hK : P.KW σ τ a = scale ^ 2 * phase (xor (P.recEval τ (.data a) && eval (P.aIn a) σ)
      (eval (P.m1At a) (P.recEval τ) && xor (P.recEval τ (.port a)) (eval (P.aIn a) σ))) := by
    unfold KW; split <;> simp_all
  rw [hK]
  simp only [LW, RW, uIn, inp, h1, dite_false, P.frameOutX_y0 σ τ a h, P.frameOutZ_y0 σ τ a h,
    P.m2At_y0 hP a h]
  generalize yo a = yv
  generalize P.recEval τ (.data a) = β
  generalize P.recEval τ (.port a) = α
  generalize eval (P.aIn a) σ = A
  generalize eval (P.cIn a) σ = c
  generalize eval (P.m1At a) (P.recEval τ) = m
  cases yv <;> cases β <;> cases α <;> cases A <;> cases c <;> cases m <;>
    simp [phase] <;> ring

theorem LW_eq_y1 (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y)
    (h : P.side a = .y1) : P.LW σ τ yo p a = P.KW σ τ a * P.RW σ τ yo (P.u1Of τ p) a := by
  have h0 : P.side a ≠ .y0 := by rw [h]; decide
  have hK : P.KW σ τ a = scale / 2 * phase (xor (P.recEval τ (.port a) && P.recEval τ (.data a))
      (eval (P.m2At a) (P.recEval τ) && xor (P.recEval τ (.data a))
        (xor (P.recEval τ (.pre ⟨a, h⟩)) (eval (P.m1At a) (P.recEval τ))))) := by
    unfold KW; split <;> simp_all
  rw [hK]
  simp only [LW, RW, uIn, inp, h, dite_true, P.frameOutX_y1 σ τ a h, P.frameOutZ_y1 σ τ a h,
    (hP.aIn_off a h0).1, (hP.aIn_off a h0).2, u1Of, hFactor, ite_true]
  have he : eval ([] : Poly P.Prev) σ = false := rfl
  rw [he]
  generalize yo a = yv
  generalize P.recEval τ (.data a) = β
  generalize P.recEval τ (.port a) = α
  generalize P.recEval τ (.pre ⟨a, h⟩) = e
  generalize p ⟨a, h⟩ = pv
  generalize eval (P.m1At a) (P.recEval τ) = m
  generalize eval (P.m2At a) (P.recEval τ) = n
  cases yv <;> cases β <;> cases α <;> cases e <;> cases pv <;> cases m <;> cases n <;>
    simp [phase] <;> ring

theorem LW_eq_y2 (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y)
    (h : P.side a = .y2) : P.LW σ τ yo p a = P.KW σ τ a * P.RW σ τ yo (P.u1Of τ p) a := by
  have h0 : P.side a ≠ .y0 := by rw [h]; decide
  have h1 : P.side a ≠ .y1 := by rw [h]; decide
  have hK : P.KW σ τ a = scale ^ 2 * phase (eval (P.m2At a) (P.recEval τ) && P.recEval τ (.port a)) := by
    unfold KW; split <;> simp_all
  rw [hK]
  simp only [LW, RW, uIn, inp, h1, dite_false, P.frameOutX_y2 σ τ a h, P.frameOutZ_y2 σ τ a h,
    (hP.aIn_off a h0).1, (hP.aIn_off a h0).2, P.m1At_y2 hP a h]
  have he : eval ([] : Poly P.Prev) σ = false := rfl
  rw [he]
  generalize yo a = yv
  generalize P.recEval τ (.data a) = β
  generalize P.recEval τ (.port a) = α
  generalize eval (P.m2At a) (P.recEval τ) = n
  cases yv <;> cases β <;> cases α <;> cases n <;> simp [phase] <;> ring

/-- **Wire by wire** (K7, G6): with `u_1 = p ⊕ α_1`, every wire contributes to
the branch the factor of the right-hand side times a constant `KW`. -/
theorem LW_eq (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) (a : P.Y) :
    P.LW σ τ yo p a = P.KW σ τ a * P.RW σ τ yo (P.u1Of τ p) a := by
  rcases h : P.side a with _ | _ | _
  · exact P.LW_eq_y0 σ τ yo hP p a h
  · exact P.LW_eq_y1 σ τ yo hP p a h
  · exact P.LW_eq_y2 σ τ yo hP p a h

theorem uIn_eq_W (hP : P.WF) (p : {a : P.Y // P.side a = .y1} → Bool) :
    P.uIn σ τ yo p = P.W σ τ yo (P.u1Of τ p) := by
  funext a
  rcases h : P.side a with _ | _ | _
  · have h1 : P.side a ≠ .y1 := by rw [h]; decide
    simp only [uIn, inp, W, h1, dite_false, P.frameOutX_y0 σ τ a h, Bool.xor_assoc]
  · have h0 : P.side a ≠ .y0 := by rw [h]; decide
    simp only [uIn, inp, W, h, dite_true, u1Of, (hP.aIn_off a h0).1]
    exact Bool.xor_false _
  · have h0 : P.side a ≠ .y0 := by rw [h]; decide
    have h1 : P.side a ≠ .y1 := by rw [h]; decide
    simp only [uIn, inp, W, h1, dite_false, P.frameOutX_y2 σ τ a h, (hP.aIn_off a h0).1]
    exact Bool.xor_false _

theorem D2_eq (hP : P.WF) :
    eval P.D2 (fun a => xor (yo a) (P.shA τ a)) =
      eval P.D2 (fun a => xor (yo a) (P.frameOutX σ τ a)) := by
  apply eval_congr
  intro t ht a ha
  have h0 := hP.d2 t ht a ha
  rcases h : P.side a with _ | _ | _
  · exact absurd h h0
  · rw [P.shA_y1 τ a h, P.frameOutX_y1 σ τ a h]
  · rw [P.shA_y2 τ a h, P.frameOutX_y2 σ τ a h]

/-- **The right-hand side** `P_out(σ, τ) (D_2 H_{Y_1} D_1 Ψ)` as a sum over the
values `u_1` of `Y_1` before `H_{Y_1}`. -/
theorem rhs_formula {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E))
    (y : P.Y ⊕ E → Bool) :
    (P.frameOut σ τ).lift.act (P.logical Ψ) y =
      phase (eval P.D2 fun a => xor (y (.inl a)) (P.frameOutX σ τ a)) *
        ∑ u1 : {a : P.Y // P.side a = .y1} → Bool,
          (∏ a, P.RW σ τ (fun a => y (.inl a)) u1 a) *
            phase (eval P.D1 (P.W σ τ (fun a => y (.inl a)) u1)) *
            Ψ (Sum.elim (P.W σ τ (fun a => y (.inl a)) u1) fun e => y (.inr e)) := by
  set yo : P.Y → Bool := fun a => y (.inl a) with hyo
  set eE : E → Bool := fun e => y (.inr e) with heE
  have hy : xorShift (Frame.lift (E := E) (P.frameOut σ τ)).x y =
      Sum.elim (fun a => xor (yo a) (P.frameOutX σ τ a)) eE := by
    funext w; rcases w with a | e <;> simp [xorShift, Frame.lift, frameOut, yo, eE]
  set e1 : {a : P.Y // P.side a = .y1} → P.Y ⊕ E := fun f => .inl f.1 with he1
  have he1i : Function.Injective e1 := fun f g h => Subtype.ext (Sum.inl_injective h)
  have hmerge : ∀ u1, mergeE e1 (Sum.elim (fun a => xor (yo a) (P.frameOutX σ τ a)) eE) u1 =
      Sum.elim (P.W σ τ yo u1) eE := by
    intro u1
    funext w
    rcases w with a | e
    · by_cases h : P.side a = .y1
      · rw [show (Sum.inl a : P.Y ⊕ E) = e1 ⟨a, h⟩ from rfl, mergeE_e he1i]
        show u1 ⟨a, h⟩ = P.W σ τ yo u1 a
        simp [W, h]
      · rw [mergeE_out]
        · simp [W, h]
        · intro f hf
          exact h (Sum.inl_injective hf ▸ f.2)
    · rw [mergeE_out]
      · rfl
      · intro f hf; cases hf
  rw [Frame.act_apply, hy, logical]
  simp only [action_eq_phaseOp, phaseOp, eval_rename]
  rw [boundary_sweep]
  simp only
  rw [sum_hKernel_fam he1i]
  · simp only [hmerge, eval_rename]
    rw [phase_dot, Fintype.prod_sum_type]
    have hE : ∏ e : E, phase ((Frame.lift (E := E) (P.frameOut σ τ)).z (.inr e) &&
        Sum.elim (fun a => xor (yo a) (P.frameOutX σ τ a)) eE (.inr e)) = 1 := by
      simp [Frame.lift, phase]
    rw [hE, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    simp only [phaseOp, eval_rename, Sum.elim_comp_inl]
    have hk : (∏ f, hFactor ((Sum.elim (fun a => decide (P.side a = .y1)) fun _ => false) (e1 f))
        ((Sum.elim (fun a => xor (yo a) (P.frameOutX σ τ a)) eE) (e1 f)) (u1 f)) =
        ∏ a, (if h : P.side a = .y1 then hFactor true (xor (yo a) (P.frameOutX σ τ a)) (u1 ⟨a, h⟩)
          else 1) := by
      rw [prod_subtype_dite]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases h : P.side a = .y1 <;> simp [h, e1]
    rw [hk]
    simp only [RW, Finset.prod_mul_distrib]
    have hz : ∀ a, (Frame.lift (E := E) (P.frameOut σ τ)).z (.inl a) = P.frameOutZ σ τ a := fun a => rfl
    simp only [hz, Sum.elim_inl, Function.comp_def]
    ring
  · intro w hw
    rcases w with a | e
    · exact ⟨⟨a, by simpa using hw⟩, rfl⟩
    · exact absurd hw (by simp)

/-- The constant `c_{τ|σ}` of `lem:general-merge` on the support. -/
noncomputable def coefS (σ : P.Prev → Bool) (τ : P.Rec → Bool) : ℂ :=
  P.coefL σ τ * ∏ a, P.KW σ τ a

/-- **`lem:general-merge` on the support** `w_lab = α_0 ⊕ a_in(σ)`. -/
theorem general_merge_supp (hP : P.WF) (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ)
    {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (y : P.Y ⊕ E → Bool) :
    P.branch τ (P.circuit σ ((P.frameIn σ).lift.act Ψ)) y =
      P.coefS σ τ * (P.frameOut σ τ).lift.act (P.logical Ψ) y := by
  rw [P.branch_formula hP σ τ hs, P.rhs_formula σ τ]
  simp only [P.LW_eq σ τ _ hP, Finset.prod_mul_distrib, P.uIn_eq_W σ τ _ hP, P.D2_eq σ τ _ hP]
  have hinv : Function.Involutive (P.u1Of τ) := fun p => by
    funext f; simp [u1Of]
  have hre : ∀ G : ({a : P.Y // P.side a = .y1} → Bool) → ℂ,
      ∑ p, G (P.u1Of τ p) = ∑ u1, G u1 := fun G =>
    Fintype.sum_equiv hinv.toPerm _ _ (fun p => rfl)
  rw [hre (fun u1 => (∏ a, P.KW σ τ a) *
      (∏ a, P.RW σ τ (fun a => y (.inl a)) u1 a) *
      phase (eval P.D1 (P.W σ τ (fun a => y (.inl a)) u1)) *
      phase (eval P.D2 fun a => xor (y (.inl a)) (P.frameOutX σ τ a)) *
      Ψ (Sum.elim (P.W σ τ (fun a => y (.inl a)) u1) fun e => y (.inr e)))]
  rw [coefS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  ring

end RHS

end PairData

end DepthReduction.Manuscript.Pair
