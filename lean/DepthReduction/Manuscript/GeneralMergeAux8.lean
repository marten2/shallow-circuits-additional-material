module

public import DepthReduction.Manuscript.GeneralMergeAux7

/-! # The catalyst factors of a branch, evaluated (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `sec:catalyst`,
`sec:stage2`, `lem:general-merge`).
On a branch whose label targets hold `w_lab = α_0 ⊕ a_in(σ)` (the support of
`lem:general-merge`), the literal values read by the operators are the values
`grpLv` on the transcript (`DZ_eq`), and the factors of `branch_amp` are:
* a monomial of `D_1`: the label-only site (`kappaOne_pair`): its gate on the
  prepared bits shifted by the labels and the frame `m_1`;
* a monomial of `D_2`: `κ_2` after its Bell-basis family (`kappaTwo_pair`):
  its gate on the work wires shifted by `shift2` and the frame `m_2`.
The gates multiply out to `D_1` and `D_2` (`phase_eval_D`) and the frames to
`∏_a (-1)^{m_1^{(a)} z_a}`, `∏_a (-1)^{m_2^{(a)} z_a}` (`frame1_prod`,
`frame2_prod`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-! ## The transcript on the branch -/

theorem assemble_nonwork (out : P.Y → Bool) (τ : P.Rec → Bool) (w : PairWire P)
    (hw : w.workY = none) : P.assemble out τ w = P.recEval τ w := by
  cases w <;> first | rfl | simp [PairWire.workY] at hw

/-- The support of `lem:general-merge`: the label targets hold `α_0 ⊕ a_in(σ)`. -/
def LabSupp (σ : P.Prev → Bool) (τ : P.Rec → Bool) : Prop :=
  ∀ (a : P.Y) (ha : P.side a = .y0),
    P.recEval τ (.lab ⟨a, ha⟩) = xor (P.recEval τ (.port a)) (eval (P.aIn a) σ)

theorem labelLit1_y0 (i : P.T1) (p : Fin (P.k1 i)) (h : P.side (P.wire1 i p) = .y0) :
    P.labelLit1 i p = .lab ⟨_, h⟩ := by
  unfold labelLit1; split <;> simp_all

theorem labelLit1_ne (i : P.T1) (p : Fin (P.k1 i)) (h : P.side (P.wire1 i p) ≠ .y0) :
    P.labelLit1 i p = .port (P.wire1 i p) := by
  unfold labelLit1; split <;> simp_all

theorem labelVal1_y0 (i : P.T1) (p : Fin (P.k1 i)) (h : P.side (P.wire1 i p) = .y0) :
    P.labelVal1 i p = P.v0 (P.wire1 i p) := by
  unfold labelVal1; split <;> simp_all

theorem labelVal1_ne (i : P.T1) (p : Fin (P.k1 i)) (h : P.side (P.wire1 i p) ≠ .y0) :
    P.labelVal1 i p = lit (.inl (.port (P.wire1 i p))) := by
  unfold labelVal1; split <;> simp_all

theorem labelVal1_supp (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ)
    (i : P.T1) (p : Fin (P.k1 i)) (x : PairWire P → Bool)
    (hx : ∀ a, x (.port a) = P.recEval τ (.port a)) :
    eval (P.labelVal1 i p) (Sum.elim x σ) = P.recEval τ (P.labelLit1 i p) := by
  by_cases h : P.side (P.wire1 i p) = .y0
  · rw [P.labelVal1_y0 i p h, P.labelLit1_y0 i p h, hs _ h]
    simp only [v0, eval_add, eval_lit, Sum.elim_inl, eval_rename, Function.comp_def,
      Sum.elim_inr, hx]
  · rw [P.labelVal1_ne i p h, P.labelLit1_ne i p h]
    simp [eval_lit, hx]

theorem slotVal_supp (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ)
    (out : P.Y → Bool) (l : Lit P) (q : Fin l.t) :
    P.slotVal (P.assemble out τ) σ (P.assemble out τ) (l.slots q) =
      P.recEval τ (l.slots q).wire := by
  have hnw : ∀ w : PairWire P, w.workY = none → P.assemble out τ w = P.recEval τ w :=
    P.assemble_nonwork out τ
  cases l with
  | beta1 a =>
    simp only [Lit.slots, slotVal, Slot.wire, eval_lit, Sum.elim_inl]; exact hnw _ rfl
  | erase a => simp only [Lit.slots, slotVal, Slot.wire]; exact hnw _ rfl
  | alpha2 a =>
    simp only [Lit.slots, slotVal, Slot.wire, eval_lit, Sum.elim_inl]; exact hnw _ rfl
  | pair i1 T u => fin_cases q <;> exact hnw _ rfl
  | edge i1 T u v p =>
    fin_cases q
    · exact hnw _ rfl
    · exact hnw _ rfl
    · exact P.labelVal1_supp σ τ hs i1 p _ fun a => hnw _ rfl

/-- The inner data of the transcript. -/
noncomputable def DY (Y : PairWire P → Bool) : InnerData P := ⟨fun i => P.grpLv i Y, fun i => P.grpβ i Y⟩

theorem DZ_eq (σ : P.Prev → Bool) (τ : P.Rec → Bool) (hs : P.LabSupp σ τ) (out : P.Y → Bool) :
    P.DZ (P.assemble out τ) σ = P.DY (P.recEval τ) := by
  simp only [DZ, DY, InnerData.mk.injEq]
  constructor
  · funext i S r q
    exact P.slotVal_supp σ τ hs out _ q
  · funext i x r w
    exact P.assemble_nonwork out τ _ rfl

/-! ## The factors of the outer catalysts -/

theorem memOut_inl (σ : P.Prev → Bool) (D : InnerData P) (i : P.T1) (y : PairWire P → Bool)
    (β : CatalystSplitting.Reg (P.k1 i) → Bool) :
    P.memOut σ D (.inl i) y β =
      Sites.siteAmp (P.k1_pos i) (fun p => y (P.prepWire1 i p)) (P.v1 σ i y) β := by
  simp only [memOut, Sites.siteAmp]
  congr 1
  funext c
  simp only [diagOp, phaseOp, csOut, chiOut, mul_assoc]
  rfl

theorem memOut_inr (σ : P.Prev → Bool) (D : InnerData P) (i : P.T2) (y : PairWire P → Bool)
    (β : CatalystSplitting.Reg (P.k2 i) → Bool) :
    P.memOut σ D (.inr i) y β = (Popout.cat0 (P.k2_pos i)).RB (P.chiOut D (.inr i) y) β := rfl

/-- The coefficient of the `κ_2` group without its inner catalysts
(`grpCoef = innerCoef · grpCoefK`). -/
noncomputable def grpCoefK (i : P.T2) (y : PairWire P → Bool) : ℂ :=
  Kernels.rbSign (Popout.cat0 (P.k2_pos i)) (P.innerFrame i y) (fun w => y (.outer2 i w)) *
    ((∏ S, phase (eval (P.m2 i S) y && CatalystSplitting.parity (P.shift2 i y) S.1)) *
      (Popout.cat0 (P.k2_pos i)).RB (CatalystSplitting.kappa (P.k2 i))
        (Kernels.flipRB (Popout.cat0 (P.k2_pos i)) (P.innerFrame i y) (fun w => y (.outer2 i w))))

/-- **The `κ_2` group** (GM-4, GM-7) with the inner data of the transcript. -/
theorem kappaTwo_pair (i : P.T2) (Y : PairWire P → Bool) (y : PairWire P → Bool) :
    (Popout.cat0 (P.k2_pos i)).RB (P.chiOut (P.DY Y) (.inr i) y) (fun w => Y (.outer2 i w)) =
      P.grpCoefK i Y * phase (decide (∀ p, xor (y (P.prepWire2 i p)) (P.shift2 i Y p) = true)) *
        ∏ S, phase (eval (P.m2 i S) Y &&
          CatalystSplitting.parity (fun p => y (P.prepWire2 i p)) S.1) := by
  have hχ : P.chiOut (P.DY Y) (.inr i) y = run (Sites.bellInvL Sites.tj1 Sites.tj2 Sites.tj_ne
      (Sites.tauList (P.k2 i))) (phaseOp (Sites.famExp Sites.tj1 Sites.tj2
        (fun x => Sites.hShift (P.grpN i) (P.grpT i) (P.grpLv i Y) x.1)
        (Sites.δaT (P.grpN i) (P.grpT i) (P.grpLv i Y) (P.grpβ i Y))
        (Sites.δbT (P.grpN i) (P.grpT i) (P.grpLv i Y) (P.grpβ i Y)) (Sites.tauList (P.k2 i)))
      (run (Sites.bellL Sites.tj1 Sites.tj2 Sites.tj_ne (Sites.tauList (P.k2 i)))
        (Circuit.relabel (Sites.prepPerm (P.k2_pos i) fun p => y (P.prepWire2 i p))
          (CatalystSplitting.kappa (P.k2 i))))) := rfl
  rw [hχ, Sites.kappaTwo_amp (P.k2_pos i) _ (P.shift2 i Y) _ (P.hShift_eq i Y), ← P.innerFrame_eq i Y]
  have hm (S : CatalystSplitting.Subsets (P.k2 i)) :
      (Popout.catReg (P.k2_pos i) S).q0 (fun j => Kernels.flipRB (Popout.cat0 (P.k2_pos i))
        (P.innerFrame i Y) (fun w => Y (.outer2 i w)) (S, j)) = eval (P.m2 i S) Y :=
    (P.eval_m2 i S Y).symm
  simp only [hm, Popout.parity_xor, Bool.and_xor_distrib_left, Manuscript.phase_xor,
    Finset.prod_mul_distrib, grpCoefK]
  ring

/-! ## The gates multiply out to `D_1`, `D_2` -/

omit P in
theorem phase_eval_poly {α : Type*} (D : Poly α) (U : α → Bool) :
    phase (eval D U) = (D.map fun t => phase (t.all U)).prod := by
  induction D with
  | nil => simp [eval, phase]
  | cons t D ih => rw [eval_cons, phase_xor, ih, List.map_cons, List.prod_cons]

omit P in
/-- `(-1)^{D(U)}` as a product over the monomials: the nonconstant monomials
give their gates, the constant ones a fixed sign. -/
theorem phase_eval_split {α : Type*} (D : Poly α) (U : α → Bool) :
    phase (eval D U) = (∏ _i : {i : Fin D.length // ¬ D.get i ≠ []}, phase true) *
      ∏ i : {i : Fin D.length // D.get i ≠ []},
        phase (decide (∀ p : Fin (D.get i.1).length, U ((D.get i.1).get p) = true)) := by
  rw [phase_eval_poly, ← Fin.prod_univ_fun_getElem,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin D.length => D.get i ≠ []), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h : D.get i.1 = [] := not_not.mp i.2
    simp only [List.get_eq_getElem] at h
    simp [h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq, List.get_eq_getElem]
    constructor
    · intro h p
      exact h _ (List.getElem_mem _)
    · intro h x hx
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
      exact h ⟨p, hp⟩

/-! ## The frames multiply out to `m_1^{(a)}`, `m_2^{(a)}` -/

omit P in
theorem prod_phase_of_bZ {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → Bool) (g : κ → Bool)
    (h : ∑ i ∈ s, bZ (f i) = ∑ j ∈ t, bZ (g j)) :
    ∏ i ∈ s, phase (f i) = ∏ j ∈ t, phase (g j) := by
  rw [← Kernels.phase_bodd_toNat, ← Kernels.phase_bodd_toNat]
  congr 1
  apply bZ_inj
  rw [bZ_bodd, bZ_bodd]
  push_cast
  exact h

theorem prepWire1_eq (i : P.T1) (p : Fin (P.k1 i)) : P.prepWire1 i p = P.prepIn (P.wire1 i p) := by
  by_cases h : P.side (P.wire1 i p) = .y1
  · rw [P.prepIn_y1 _ h]; unfold prepWire1; split <;> simp_all
  · rw [P.prepIn_ne _ h]; unfold prepWire1; split <;> simp_all

omit P in
theorem sum_ite_and_eq {Y : Type*} [Fintype Y] [DecidableEq Y] (c : Prop) [Decidable c] (w : Y)
    (f : Y → ZMod 2) : ∑ a, (if c ∧ w = a then f a else 0) = if c then f w else 0 := by
  by_cases hc : c <;> simp [hc]

theorem frame1_prod (Y z : PairWire P → Bool) :
    ∏ i : P.T1, ∏ T : CatalystSplitting.Subsets (P.k1 i),
        phase (eval (P.m1 i T) Y && CatalystSplitting.parity (fun p => z (P.prepWire1 i p)) T.1) =
      ∏ a : P.Y, phase (eval (P.m1At a) Y && z (P.prepIn a)) := by
  rw [← Fintype.prod_sigma (fun x : (Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i)) =>
    phase (eval (P.m1 x.1 x.2) Y && CatalystSplitting.parity (fun p => z (P.prepWire1 x.1 p)) x.2.1))]
  apply prod_phase_of_bZ
  simp only [bZ_and, bZ_m1At, Finset.sum_mul, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_and_eq]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only
  rw [bZ_cparity, Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prepWire1_eq]

theorem bZ_m2At (a : P.Y) (y : PairWire P → Bool) :
    bZ (eval (P.m2At a) y) =
      ∑ x ∈ (Finset.univ : Finset (Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i) × Fin (P.k2 i))).filter
        (fun x => x.2.2 ∈ x.2.1.1 ∧ P.wire2 x.1 x.2.2 = a), bZ (eval (P.m2 x.1 x.2.1) y) := by
  rw [m2At, bZ_eval_sum, List.map_map, ← Finset.sum_map_toList]; rfl

theorem frame2_prod (Y : PairWire P → Bool) (z : P.Y → Bool) :
    ∏ i : P.T2, ∏ S : CatalystSplitting.Subsets (P.k2 i),
        phase (eval (P.m2 i S) Y && CatalystSplitting.parity (fun p => z (P.wire2 i p)) S.1) =
      ∏ a : P.Y, phase (eval (P.m2At a) Y && z a) := by
  rw [← Fintype.prod_sigma (fun x : (Σ i : P.T2, CatalystSplitting.Subsets (P.k2 i)) =>
    phase (eval (P.m2 x.1 x.2) Y && CatalystSplitting.parity (fun p => z (P.wire2 x.1 p)) x.2.1))]
  apply prod_phase_of_bZ
  simp only [bZ_and, bZ_m2At, Finset.sum_mul, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_and_eq]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  rw [bZ_cparity, Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]

end PairData

end DepthReduction.Manuscript.Pair
