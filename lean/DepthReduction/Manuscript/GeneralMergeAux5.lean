module

public import DepthReduction.Manuscript.GeneralMergeAux4

/-! # The inner catalysts of a pair, register by register (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `sec:stage2`(c),
`lem:general-merge`). After the reordering of
`Manuscript.GeneralMergeAux4`, the inner catalysts are processed as a family
of registers: the teleported state is a product over the catalysts
(`teleSlice_eq`), `U_outer` and `∏ U_Bell` never touch the inner catalysts,
and the inner swaps (controlled by the Bell-basis values of `κ_2`), `H_odd`,
the label switches, `(-1)^{q_0}` and the readout Hadamards act register by
register (`inner_family`): every inner catalyst ends in the state
`H (-1)^{Σ ℓ Δq} (-1)^{q_0} H_odd A^{p(a_τ, b_τ)} |κ⟩` of
`Sites.siteAmp`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-! ## Reading off a family -/

theorem offFamIn_of {α : Type*} {f : (PairWire P → Bool) → α}
    (h : ∀ x x', (∀ w, w.isInner = false → x w = x' w) → f x = f x') : OffFam P.embIn f := by
  intro x x' hx
  refine h x x' fun w hw => hx w fun a ha => ?_
  have := (P.embIn_range w).1 ⟨a, ha⟩
  rw [hw] at this
  exact Bool.false_ne_true this

theorem offFamOut_of {α : Type*} {f : (PairWire P → Bool) → α}
    (h : ∀ x x', (∀ w, w.isOuter = false → x w = x' w) → f x = f x') : OffFam P.embOut f := by
  intro x x' hx
  refine h x x' fun w hw => hx w fun a ha => ?_
  have := (P.embOut_range w).1 ⟨a, ha⟩
  rw [hw] at this
  exact Bool.false_ne_true this

/-- A program that never touches the inner catalysts keeps a ket that does not
read them. -/
theorem offFamIn_run (p : Program (PairWire P))
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isInner = false)
    {g : Ket (PairWire P)} (hg : ∀ x x', (∀ w, w.isInner = false → x w = x' w) → g x = g x') :
    ∀ x x', (∀ w, w.isInner = false → x w = x' w) → run p g x = run p g x' := by
  intro x x' hx
  have hF := FreeOn.ofRun (T := fun w : PairWire P => w.isInner) p hp
  have hm : SuppT (fun w : PairWire P => w.isInner) (fun w => xor (x w) (x' w)) := by
    intro w hw; simp [hx w hw]
  have e : x' = xorShift (fun w => xor (x w) (x' w)) x := by
    funext w; simp [xorShift]
  rw [e, ← hF.shift _ hm]
  congr 1
  funext y
  refine hg _ _ fun w hw => ?_
  simp [xorShift, hm w hw]

/-! ## The teleported state as a product over the catalysts -/

/-- The part of the teleported state on the wires other than the catalysts:
the teleportation coefficients, the input read at `x = w ⊕ α`, and the label
targets in `|+⟩`. -/
noncomputable def ncPart {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E))
    (e : E → Bool) (x : PairWire P → Bool) : ℂ :=
  (∏ a, P.teleCoefA (Sum.elim x e) a) * Ψ (Sum.elim (P.inVal (Sum.elim x e)) e) *
    scale ^ Fintype.card {a : P.Y // P.side a = .y0}

/-- The teleported state without the inner catalysts. -/
noncomputable def thetaOut {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E))
    (e : E → Bool) : Ket (PairWire P) :=
  famKet P.embOut (P.ncPart Ψ e) fun g _ => CatalystSplitting.kappa (P.kk g)

theorem teleSlice_eq {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (e : E → Bool) :
    P.teleSlice Ψ e =
      famKet P.embIn (P.thetaOut Ψ e) fun xi _ => CatalystSplitting.kappa (P.tOf xi + 2) := by
  funext x
  rw [teleSlice, teleState_eq]
  simp only [famKet_apply, thetaOut, ncPart, Fintype.prod_sum_type]
  have e1 : (∏ i, CatalystSplitting.kappa (P.k1 i) fun w =>
      (Sum.elim x e : PairWire P ⊕ E → Bool) (Sum.inl (PairWire.outer1 i w))) =
      ∏ a, CatalystSplitting.kappa (P.kk (Sum.inl a)) (famRes P.embOut x (Sum.inl a)) := rfl
  have e2 : (∏ i, CatalystSplitting.kappa (P.k2 i) fun w =>
      (Sum.elim x e : PairWire P ⊕ E → Bool) (Sum.inl (PairWire.outer2 i w))) =
      ∏ a, CatalystSplitting.kappa (P.kk (Sum.inr a)) (famRes P.embOut x (Sum.inr a)) := rfl
  have e3 : (∏ xi : P.InnerIdx, CatalystSplitting.kappa (P.tOf xi + 2) fun w =>
      (Sum.elim x e : PairWire P ⊕ E → Bool) (Sum.inl (P.kinWire xi w))) =
      ∏ xi, CatalystSplitting.kappa (P.tOf xi + 2) (famRes P.embIn x xi) := rfl
  have e4 : (fun e1 => (Sum.elim x e : PairWire P ⊕ E → Bool) (Sum.inr e1)) = e := rfl
  rw [e1, e2, e3, e4]
  ring

theorem ncPart_reads {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (e : E → Bool)
    (x x' : PairWire P → Bool) (h : ∀ w, (w.isInner || w.isOuter) = false → x w = x' w) :
    P.ncPart Ψ e x = P.ncPart Ψ e x' := by
  have hx : ∀ w, (w.isInner || w.isOuter) = false →
      (Sum.elim x e : PairWire P ⊕ E → Bool) (.inl w) = Sum.elim x' e (.inl w) := h
  simp only [ncPart, teleCoefA, inVal]
  have hp : ∀ a, P.prepIn a = .work a ∨ ∃ h, P.prepIn a = .pre ⟨a, h⟩ := by
    intro a
    by_cases ha : P.side a = .y1
    · exact Or.inr ⟨ha, P.prepIn_y1 a ha⟩
    · exact Or.inl (P.prepIn_ne a ha)
  have hin : ∀ a, x (P.prepIn a) = x' (P.prepIn a) := by
    intro a
    rcases hp a with h' | ⟨_, h'⟩ <;> rw [h'] <;> exact h _ rfl
  have hv : P.inVal (Sum.elim x e) = P.inVal (Sum.elim x' e) := by
    funext a; simp only [inVal, Sum.elim_inl]; rw [hin a, h (.port a) rfl]
  simp only [Sum.elim_inl]
  rw [hv]
  congr 2
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hin a, h (.data a) rfl, h (.port a) rfl]
  congr 1
  split
  · next ha => rw [h (.pre ⟨a, ha⟩) rfl, h (.work a) rfl]
  · rfl

theorem thetaOut_reads {E : Type} [Fintype E] [DecidableEq E] (Ψ : Ket (P.Y ⊕ E)) (e : E → Bool)
    (x x' : PairWire P → Bool) (h : ∀ w, w.isInner = false → x w = x' w) :
    P.thetaOut Ψ e x = P.thetaOut Ψ e x' := by
  have hk : ∀ g, famRes P.embOut x g = famRes P.embOut x' g := by
    intro g
    rcases g with i | i <;> funext a <;> exact h _ rfl
  have hn := P.ncPart_reads Ψ e x x' fun w hw => h w (by
    cases hi : w.isInner
    · rfl
    · rw [hi] at hw; exact absurd hw (by simp))
  simp only [thetaOut, famKet_apply, hk, hn]

/-! ## The inner catalysts as a family -/

/-- The prepared bits of an inner catalyst: the Bell-basis values `a_τ`, `b_τ`
of its swap pair (`Kernels.innerInputs`). -/
noncomputable def zInOf (xi : P.InnerIdx) (x : PairWire P → Bool) : Fin (P.tOf xi + 2) → Bool :=
  Sites.zIn (x (P.tauJ1 (P.tauOf xi))) (x (P.tauJ2 (P.tauOf xi)))

omit P in
theorem parity_zIn {t : ℕ} (a b : Bool) (S : Finset (Fin (t + 2))) :
    CatalystSplitting.parity (Sites.zIn a b) S =
      xor (decide ((0 : Fin (t + 2)) ∈ S) && a) (decide ((1 : Fin (t + 2)) ∈ S) && b) := by
  apply bZ_inj
  rw [bZ_cparity, bZ_xor, bZ_and, bZ_and, ← Finset.univ_inter S, ← Finset.sum_ite_mem,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : Sites.zIn (t := t) a b 0 = a := rfl
  have h1 : Sites.zIn (t := t) a b 1 = b := rfl
  have h2 : ∀ q : Fin t, Sites.zIn a b q.succ.succ = false := fun q => rfl
  simp only [Fin.succ_zero_eq_one, h0, h1, h2, Finset.univ_inter]
  by_cases hz : (0 : Fin (t + 2)) ∈ S <;> by_cases ho : (1 : Fin (t + 2)) ∈ S <;>
    simp [hz, ho, bZ]

/-- The inner swaps `A^{p(a_τ, b_τ)}` of an inner catalyst. -/
noncomputable def innerPerm (xi : P.InnerIdx) (x : PairWire P → Bool) :
    Equiv.Perm (CatalystSplitting.Reg (P.tOf xi + 2)) :=
  Sites.prepPerm (Kernels.inner_hk _) (P.zInOf xi x)

theorem innerSwMap_in (x : PairWire P → Bool) (xi : P.InnerIdx)
    (a : CatalystSplitting.Reg (P.tOf xi + 2)) :
    P.innerSwMap x (P.embIn ⟨xi, a⟩) = x (P.embIn ⟨xi, P.innerPerm xi x a⟩) := by
  obtain ⟨Sin, j⟩ := a
  obtain ⟨i, S, τ, r⟩ := xi
  simp only [embIn, kinWire, innerSwMap, innerPerm, Sites.prepPerm, Popout.combined,
    Popout.blockPerm_apply, zInOf, parity_zIn, innerCtrl]
  rfl

theorem innerSwMap_out (x : PairWire P → Bool) (w : PairWire P) (hw : w.isInner = false) :
    P.innerSwMap x w = x w := by
  cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isInner])

theorem outerSwMap_agree (x x' : PairWire P → Bool) (h : ∀ w, w.isInner = false → x w = x' w)
    (w : PairWire P) (hw : w.isInner = false) : P.outerSwMap x w = P.outerSwMap x' w := by
  cases w with
  | outer1 i a =>
    obtain ⟨T, j⟩ := a
    simp only [outerSwMap]
    have e : (fun p => x (P.prepWire1 i p)) = fun p => x' (P.prepWire1 i p) :=
      funext fun p => h _ (by unfold prepWire1; split <;> rfl)
    rw [e]; exact h _ rfl
  | outer2 i a =>
    obtain ⟨S, j⟩ := a
    simp only [outerSwMap]
    have e : (fun p => x (P.prepWire2 i p)) = fun p => x' (P.prepWire2 i p) :=
      funext fun p => h _ rfl
    rw [e]; exact h _ rfl
  | inner => exact absurd hw (by simp [PairWire.isInner])
  | _ => exact h _ hw

/-- The state of an inner catalyst at the end of the branch:
`H (-1)^{Σ ℓ Δq} (-1)^{q_0} H_odd A^{p(a_τ, b_τ)} |κ⟩` (`Sites.siteAmp`). -/
noncomputable def chiIn (Z : PairWire P → Bool) (σ : P.Prev → Bool) (xi : P.InnerIdx)
    (x : PairWire P → Bool) : Ket (CatalystSplitting.Reg (P.tOf xi + 2)) :=
  Register.hAll (diagOp (fun c => Sites.labelSw (Kernels.inner_hk _) (Sites.vIn (P.lvOp Z σ xi x)) c *
      phase ((Popout.cat0 (Kernels.inner_hk (P.tOf xi))).q0 c))
    ((Popout.cat0 (Kernels.inner_hk (P.tOf xi))).hOdd
      (Circuit.relabel (P.innerPerm xi x) (CatalystSplitting.kappa (P.tOf xi + 2)))))

theorem bellConj_not_inner :
    ∀ l ∈ P.bellConjProg, ∀ g ∈ l.gates, ∀ w ∈ g.support, w.isInner = false := by
  intro l hl g hg w hw
  obtain ⟨i, S, j, rfl⟩ := P.suppIn_bellConj l hl g hg w hw
  rfl

/-- **The inner catalysts, register by register** (`sec:stage2`(c), GM-3). -/
theorem inner_family {E : Type} [Fintype E] [DecidableEq E] (Z : PairWire P → Bool)
    (σ : P.Prev → Bool) (Ψ : Ket (P.Y ⊕ E)) (e : E → Bool) :
    run [TerminalChain.boundary fun w : PairWire P => w.isInner] (diagOp (P.PhIn Z σ)
        (run [TerminalChain.boundary P.oddIn]
          (P.innerSwOp (run P.bellConjProg (P.outerSwOp (P.teleSlice Ψ e)))))) =
      famKet P.embIn (run P.bellConjProg (P.outerSwOp (P.thetaOut Ψ e))) (P.chiIn Z σ) := by
  set κs : ∀ xi : P.InnerIdx, (PairWire P → Bool) → Ket (CatalystSplitting.Reg (P.tOf xi + 2)) :=
    fun xi _ => CatalystSplitting.kappa (P.tOf xi + 2) with hκs
  have hin_iff : ∀ w, (∃ a, P.embIn a = w) ↔ w.isInner = true := P.embIn_range
  have hnot : ∀ w, w.isInner = false → ∀ a, P.embIn a ≠ w := fun w hw a ha => by
    have := (hin_iff w).1 ⟨a, ha⟩; rw [hw] at this; exact Bool.false_ne_true this
  -- the reads of the state outside the inner catalysts
  have hθ : ∀ x x', (∀ w, w.isInner = false → x w = x' w) →
      P.outerSwOp (P.thetaOut Ψ e) x = P.outerSwOp (P.thetaOut Ψ e) x' := fun x x' h =>
    P.thetaOut_reads Ψ e _ _ fun w hw => P.outerSwMap_agree x x' h w hw
  have hg : OffFam P.embIn (run P.bellConjProg (P.outerSwOp (P.thetaOut Ψ e))) :=
    P.offFamIn_of (P.offFamIn_run _ P.bellConj_not_inner hθ)
  rw [teleSlice_eq]
  have h1 : P.outerSwOp (famKet P.embIn (P.thetaOut Ψ e) κs) =
      famKet P.embIn (P.outerSwOp (P.thetaOut Ψ e)) κs :=
    fam_permute_off P.outerSwMap (fun x a => rfl) _ _
  have h2 : run P.bellConjProg (famKet P.embIn (P.outerSwOp (P.thetaOut Ψ e)) κs) =
      famKet P.embIn (run P.bellConjProg (P.outerSwOp (P.thetaOut Ψ e))) κs :=
    fam_run_off _ (fun l hl g hg w hw => hnot w (P.bellConj_not_inner l hl g hg w hw)) _ _
  have h3 : P.innerSwOp (famKet P.embIn (run P.bellConjProg (P.outerSwOp (P.thetaOut Ψ e))) κs) =
      famKet P.embIn (run P.bellConjProg (P.outerSwOp (P.thetaOut Ψ e)))
        (fun xi x => Circuit.relabel (P.innerPerm xi x) (CatalystSplitting.kappa (P.tOf xi + 2))) :=
    fam_permute P.innerSwMap P.innerPerm (fun x w hw => P.innerSwMap_out x w (by
        cases hi : w.isInner
        · rfl
        · obtain ⟨a, ha⟩ := (hin_iff w).2 hi; exact absurd ha (hw a)))
      P.innerSwMap_in _ _ hg (fun xi => fun _ _ _ => rfl)
  have hperm : ∀ xi, OffFam P.embIn (P.innerPerm xi) := fun xi => P.offFamIn_of fun x x' h => by
    simp only [innerPerm, zInOf]
    rw [h _ rfl, h _ rfl]
  rw [h1, h2, h3, fam_boundary P.embIn_injective P.oddIn (fun w hw => (hin_iff w).2 (by
      cases w <;> first | rfl | exact absurd hw (by simp [oddIn, PairWire.isInner])))
    _ _ hg (fun xi x x' h => by simp only [hperm xi x x' h])]
  rw [fam_diag (P.PhIn Z σ) (fun _ => 1)
    (fun xi x c => Sites.labelSw (Kernels.inner_hk _) (Sites.vIn (P.lvOp Z σ xi x)) c *
      phase ((Popout.cat0 (Kernels.inner_hk (P.tOf xi))).q0 c)) (fun x => by simp only [one_mul]; rfl)]
  rw [fam_boundary P.embIn_injective (fun w : PairWire P => w.isInner)
    (fun w hw => (hin_iff w).2 hw)]
  · funext x
    simp only [famKet_apply, one_mul]
    rfl
  · intro x x' h
    simp only [hg x x' h]
  · intro xi x x' h
    have hlv : P.lvOp Z σ xi x = P.lvOp Z σ xi x' := P.lvOp_congr Z σ xi fun w hw => h w fun a ha => by
      subst ha; exact absurd hw (by simp [embIn, kinWire, PairWire.isDP])
    simp only [hlv, hperm xi x x' h]

end PairData

end DepthReduction.Manuscript.Pair
