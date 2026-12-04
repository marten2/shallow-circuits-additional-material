module

public import DepthReduction.Manuscript.GeneralMergeAux6

/-! # The branch amplitude of a pair as a product over the catalysts (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `lem:general-merge`). Putting together Stages A and B, the fixed
reads (G1), the reordering (G2) and the families of inner and outer
catalysts (G3): the branch of a pair at the transcript `τ` and the output
word `y` is a sum over the pre-Hadamard values `v` of `W_1^{pre}` and `W_lab`
of the Hadamard factors, the label write, the inner coefficients, the
teleportation part `ncPart` and one factor per outer catalyst (`branch_amp`).
For a monomial of `D_1` the factor is the label-only site `Sites.siteAmp`
(`memOut_inl`), for a monomial of `D_2` it is the fixed readout `R_B` of `κ_2`
after its Bell-basis family (`memOut_inr`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-- The literal values and outcomes of the inner catalysts on the transcript
`Z`: records and labels as read by the operators. -/
noncomputable def DZ (Z : PairWire P → Bool) (σ : P.Prev → Bool) : InnerData P where
  lv i S r q := P.slotVal Z σ Z (((P.hPrime i S).get r).slots q)
  β i x r w := Z (.inner i x.1 x.2 r w)

/-- The factor of an outer catalyst at the end of the branch. -/
noncomputable def memOut (σ : P.Prev → Bool) (D : InnerData P) (g : P.T1 ⊕ P.T2)
    (y : PairWire P → Bool) : Ket (CatalystSplitting.Reg (P.kk g)) :=
  Register.hAll (diagOp (P.csOut σ g y) ((Popout.cat0 (P.kk_pos g)).hOdd (P.chiOut D g y)))

theorem chiOut_offFam (D : InnerData P) (g : P.T1 ⊕ P.T2) : OffFam P.embOut (P.chiOut D g) := by
  intro x x' h
  rcases g with i | i
  · have e : (fun p => x (P.prepWire1 i p)) = fun p => x' (P.prepWire1 i p) :=
      funext fun p => h _ (P.embOut_out _ (by unfold prepWire1; split <;> rfl))
    exact congrArg (fun z => Circuit.relabel (Sites.prepPerm (P.k1_pos i) z)
      (CatalystSplitting.kappa (P.k1 i))) e
  · have e : (fun p => x (P.prepWire2 i p)) = fun p => x' (P.prepWire2 i p) :=
      funext fun p => h _ (P.embOut_out _ rfl)
    exact congrArg (fun z => run (Sites.bellInvL Sites.tj1 Sites.tj2 Sites.tj_ne
      (Sites.tauList (P.k2 i))) (phaseOp (Sites.famExp Sites.tj1 Sites.tj2
        (fun x => P.HBpw D ⟨i, x⟩) (fun x => P.DApw D ⟨i, x⟩) (fun x => P.DBpw D ⟨i, x⟩)
          (Sites.tauList (P.k2 i))) (run (Sites.bellL Sites.tj1 Sites.tj2 Sites.tj_ne
            (Sites.tauList (P.k2 i))) (Circuit.relabel (Sites.prepPerm (P.k2_pos i) z)
              (CatalystSplitting.kappa (P.k2 i)))))) e

/-- **The branch amplitude** of a pair as a sum over the pre-Hadamard values of
`W_1^{pre}` and `W_lab` of a product over the catalysts. -/
theorem branch_amp {E : Type} [Fintype E] [DecidableEq E] (σ : P.Prev → Bool)
    (τ : P.Rec → Bool) (Ψ : Ket (P.Y ⊕ E)) (y : P.Y ⊕ E → Bool) :
    P.branch τ (P.circuit σ Ψ) y =
      ∑ v : P.PLIdx → Bool,
        (∏ f, hFactor true (P.assemble (fun a => y (.inl a)) τ (P.embPL f)) (v f)) *
        famKet P.embOut (fun y' => phase (eval P.labWrite (Sum.elim y' σ)) *
            (P.innerC (P.DZ (P.assemble (fun a => y (.inl a)) τ) σ) *
              P.ncPart Ψ (fun e => y (.inr e)) y'))
          (P.memOut σ (P.DZ (P.assemble (fun a => y (.inl a)) τ) σ))
          (mergeE P.embPL (P.assemble (fun a => y (.inl a)) τ) v) := by
  set Z := P.assemble (fun a => y (.inl a)) τ with hZ
  set D := P.DZ Z σ with hD
  rw [branch_stageAB, stageAB_G1, hPL_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [hCat_reorder, inner_family]
  have hO : ∀ X : Ket (PairWire P), run [TerminalChain.boundary fun w : PairWire P => w.isOuter]
      (diagOp (P.PhOut σ) (run [TerminalChain.boundary P.oddOut] (run P.bellConjInvProg X))) =
      P.Oout σ X := fun X => rfl
  have hPLout : ∀ w : PairWire P, w.isPL = false → mergeE P.embPL Z v w = Z w := by
    intro w hw
    refine mergeE_out _ _ _ _ fun f hf => ?_
    subst hf
    rcases f with a | a <;> exact absurd hw (by simp [embPL, PairWire.isPL])
  rw [hO, P.Oout_slice Z σ (mergeE P.embPL Z v) D (fun xi => ?_) (fun xi => ?_)]
  · rw [Oout, bell_PW, bellState_eq, outer_family]
    · rfl
    · intro x x' h
      simp only
      rw [P.ncPart_reads _ _ x x' fun w hw => h w (P.embOut_out w (by
        cases hi : w.isOuter
        · rfl
        · rw [hi] at hw; exact absurd hw (by simp)))]
    · exact P.chiOut_offFam D
  · rw [P.lvOp_congr Z σ xi (y' := Z) fun w hw => hPLout w (by
      cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isDP]))]
    rfl
  · funext w
    exact hPLout _ rfl

end PairData

end DepthReduction.Manuscript.Pair
