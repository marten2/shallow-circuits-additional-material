module

public import DepthReduction.Manuscript.GeneralMergeAux5

/-! # The Bell-basis family and the outer catalysts of a pair (helper for `lem:general-merge`)

Helper for `Manuscript.GeneralMerge` (counting.tex, `sec:stage2`(b)–(d),
`lem:general-merge`). After the
inner catalysts have been processed register by register
(`Manuscript.GeneralMergeAux5`), the branch is read at a word `Z'` whose inner
catalysts, data and Bell ports are fixed: the inner catalysts then act on the
Bell-basis values of `κ_2` as the diagonal `∏_i innerProd_i` (`Oout_slice`),
`∏ U_Bell^† (·) ∏ U_Bell` turns it into the monomial operator of
`Sites.bellFamily_apply` (`bell_PW`), which splits over the monomials of
`D_2` (`famMap_PW_out`, `famSign_PW`), and the outer catalysts are processed
register by register (`outer_family`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

namespace PairData

variable (P : PairData)

/-! ## The swap pairs of `κ_2` on the pair wires -/

theorem mem_pairSet_tauPW (x : P.TauIdx) (w : PairWire P) :
    w ∈ Sites.pairSet P.tauJ1 P.tauJ2 x ↔
      ∃ u ∈ Sites.pairSet Sites.tj1 Sites.tj2 (⟨x.2.1, x.2.2⟩ : Sites.TauIdxK (P.k2 x.1)),
        w = .outer2 x.1 u := by
  simp only [Sites.pairSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ⟨u, hu | hu, rfl⟩ <;> subst hu
    · left; rfl
    · right; rfl

theorem tauPW_disjoint (a b : P.TauIdx) (hab : a ≠ b) :
    Disjoint (Sites.pairSet P.tauJ1 P.tauJ2 a) (Sites.pairSet P.tauJ1 P.tauJ2 b) := by
  obtain ⟨i, S, τ⟩ := a
  obtain ⟨i', S', τ'⟩ := b
  refine Set.disjoint_left.2 fun w ha hb => ?_
  obtain ⟨u, hu, rfl⟩ := (P.mem_pairSet_tauPW _ _).1 ha
  obtain ⟨u', hu', h⟩ := (P.mem_pairSet_tauPW _ _).1 hb
  cases h
  have hne : (⟨S, τ⟩ : Sites.TauIdxK (P.k2 i)) ≠ ⟨S', τ'⟩ := fun h => hab (by
    cases h; rfl)
  exact Set.disjoint_left.1 (Sites.tau_disjoint _ _ hne) hu hu'

/-- All swap pairs of `κ_2`, listed. -/
noncomputable abbrev tauL : List P.TauIdx := (Finset.univ : Finset P.TauIdx).toList

theorem tauPW_pairwise : P.tauL.Pairwise
    fun a b => Disjoint (Sites.pairSet P.tauJ1 P.tauJ2 a) (Sites.pairSet P.tauJ1 P.tauJ2 b) :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => P.tauPW_disjoint a b hab

/-! ## The inner catalysts read at the slice -/

theorem chiIn_apply (Z : PairWire P → Bool) (σ : P.Prev → Bool) (xi : P.InnerIdx)
    (x : PairWire P → Bool) (β : CatalystSplitting.Reg (P.tOf xi + 2) → Bool) :
    P.chiIn Z σ xi x β = Sites.siteAmp (Kernels.inner_hk (P.tOf xi)) (P.zInOf xi x)
      (Sites.vIn (P.lvOp Z σ xi x)) β := by
  simp only [chiIn, Sites.siteAmp, innerPerm]
  congr 1
  funext c
  simp only [diagOp, phaseOp, mul_assoc]

theorem prod_innerIdx (f : P.InnerIdx → ℂ) :
    ∏ xi, f xi = ∏ i : P.T2, ∏ x : Sites.TauIdxK (P.k2 i),
      ∏ r : Fin (P.hPrime i x.1).length, f ⟨i, x.1, x.2, r⟩ := by
  simp only [Fintype.prod_sigma]

variable {P}

/-- Constant literal values and outcomes of the inner catalysts, grouped by
monomial of `D_2` (the shapes of `grpLv`, `grpβ`). -/
structure InnerData (P : PairData) where
  lv : ∀ i : P.T2, ∀ S r, Fin (P.grpT i S r) → Bool
  β : ∀ i : P.T2, ∀ (x : Sites.TauIdxK (P.k2 i)) (r : Fin (P.grpN i x.1)),
    CatalystSplitting.Reg (P.grpT i x.1 r + 2) → Bool

variable (P)

/-- The inner catalysts as a diagonal on the Bell-basis values of `κ_2`. -/
noncomputable def innerDiag (D : InnerData P) (x : PairWire P → Bool) : ℂ :=
  ∏ i : P.T2, Sites.innerProd (P.grpN i) (P.grpT i) (D.lv i) (D.β i) fun w => x (.outer2 i w)

/-- The product of the coefficients of all inner catalysts. -/
noncomputable def innerC (D : InnerData P) : ℂ :=
  ∏ i : P.T2, Sites.innerCoef (P.grpN i) (P.grpT i) (D.lv i) (D.β i)

/-- `h'_S` of the swap pair. -/
noncomputable def HBpw (D : InnerData P) (x : P.TauIdx) : Bool :=
  Sites.hShift (P.grpN x.1) (P.grpT x.1) (D.lv x.1) x.2.1

/-- `δ_{a,τ}` of the swap pair. -/
noncomputable def DApw (D : InnerData P) (x : P.TauIdx) : Bool :=
  Sites.δaT (P.grpN x.1) (P.grpT x.1) (D.lv x.1) (D.β x.1) ⟨x.2.1, x.2.2⟩

/-- `δ_{b,τ}` of the swap pair. -/
noncomputable def DBpw (D : InnerData P) (x : P.TauIdx) : Bool :=
  Sites.δbT (P.grpN x.1) (P.grpT x.1) (D.lv x.1) (D.β x.1) ⟨x.2.1, x.2.2⟩

theorem slice_inner (Z : PairWire P → Bool) (σ : P.Prev → Bool) (Z' : PairWire P → Bool)
    (D : InnerData P) (hlv : ∀ xi : P.InnerIdx, P.lvOp Z σ xi Z' = D.lv xi.1 xi.2.1 xi.2.2.2)
    (hβ : ∀ xi : P.InnerIdx, famRes P.embIn Z' xi = D.β xi.1 ⟨xi.2.1, xi.2.2.1⟩ xi.2.2.2)
    (x : PairWire P → Bool) (hx : ∀ w, (w.isInner || w.isDP) = true → x w = Z' w) :
    ∏ xi, P.chiIn Z σ xi x (famRes P.embIn x xi) = P.innerDiag D x := by
  have hres : ∀ xi, famRes P.embIn x xi = famRes P.embIn Z' xi := fun xi => funext fun a =>
    hx _ (by simp [embIn, kinWire, PairWire.isInner])
  have hl : ∀ xi, P.lvOp Z σ xi x = P.lvOp Z σ xi Z' := fun xi =>
    P.lvOp_congr Z σ xi fun w hw => hx w (by simp [hw])
  rw [P.prod_innerIdx]
  unfold innerDiag
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Sites.innerProd
  refine Finset.prod_congr rfl fun xk _ => ?_
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [chiIn_apply, hres, hl, hlv, hβ]
  rfl

/-- The operators after the inner catalysts: `U_Bell^†`, `H_odd`, the outer
phases and the outer readout Hadamards. -/
noncomputable def Oout (σ : P.Prev → Bool) (X : Ket (PairWire P)) : Ket (PairWire P) :=
  run [TerminalChain.boundary fun w : PairWire P => w.isOuter]
    (diagOp (P.PhOut σ) (run [TerminalChain.boundary P.oddOut] (run P.bellConjInvProg X)))

theorem Oout_loc (σ : P.Prev → Bool) :
    LocOn (fun w : PairWire P => w.isInner || w.isDP) (P.Oout σ) := by
  have hb : ∀ s : PairWire P → Bool, (∀ w, s w = true → w.isOuter = true) →
      LocOn (fun w : PairWire P => w.isInner || w.isDP) (run [TerminalChain.boundary s]) := by
    intro s hs
    refine LocOn.ofFreeOn (FreeOn.ofRun _ fun l hl g hg w hw => ?_)
    simp only [List.mem_singleton] at hl
    subst hl
    obtain ⟨v, hv, rfl⟩ := mem_boundary_gates hg
    simp only [Gate.support, Finset.mem_singleton] at hw
    subst hw
    have := hs _ hv
    cases w <;> first | rfl | exact absurd this Bool.false_ne_true
  have h4 : LocOn (fun w : PairWire P => w.isInner || w.isDP) (run P.bellConjInvProg) := by
    refine LocOn.ofFreeOn (FreeOn.ofRun _ fun l hl g hg w hw => ?_)
    obtain ⟨i, S, j, rfl⟩ := P.suppIn_bellConjInv l hl g hg w hw
    rfl
  have h3 : LocOn (fun w : PairWire P => w.isInner || w.isDP)
      (fun X => run [TerminalChain.boundary P.oddOut] (run P.bellConjInvProg X)) :=
    LocOn.comp (hb _ fun w h => by
      cases w <;> first | rfl | exact absurd h (by simp [oddOut, PairWire.isOuter])) h4
  have h2 : LocOn (fun w : PairWire P => w.isInner || w.isDP)
      (fun X => diagOp (P.PhOut σ) (run [TerminalChain.boundary P.oddOut]
        (run P.bellConjInvProg X))) := LocOn.comp (LocOn.diag _ _) h3
  exact LocOn.comp (O₁ := run [TerminalChain.boundary fun w : PairWire P => w.isOuter])
    (hb _ fun w h => h) h2

/-- **The inner catalysts at the slice.** With the inner catalysts, data and
Bell ports read at `Z'`, the inner catalysts act as the diagonal `innerDiag`. -/
theorem Oout_slice (Z : PairWire P → Bool) (σ : P.Prev → Bool) (Z' : PairWire P → Bool)
    (D : InnerData P) (hlv : ∀ xi : P.InnerIdx, P.lvOp Z σ xi Z' = D.lv xi.1 xi.2.1 xi.2.2.2)
    (hβ : ∀ xi : P.InnerIdx, famRes P.embIn Z' xi = D.β xi.1 ⟨xi.2.1, xi.2.2.1⟩ xi.2.2.2)
    (Y : Ket (PairWire P)) :
    P.Oout σ (famKet P.embIn Y (P.chiIn Z σ)) Z' = P.Oout σ (diagOp (P.innerDiag D) Y) Z' := by
  refine (P.Oout_loc σ).congr Z' fun x hx => ?_
  rw [famKet_apply, diagOp, P.slice_inner Z σ Z' D hlv hβ x hx]
  ring

/-! ## `∏ U_Bell^† (·) ∏ U_Bell` on the pair wires -/

theorem innerDiag_eq (D : InnerData P) (x : PairWire P → Bool) :
    P.innerDiag D x = P.innerC D * phase (Sites.famExp P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D)
      (P.DBpw D) P.tauL x) := by
  simp only [innerDiag, Sites.innerProd_eq, Finset.prod_mul_distrib, innerC]
  congr 1
  rw [Sites.famExp, Sites.phase_foldr_xor, Finset.prod_map_toList, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Sites.famExp_eq_prod]
  rfl

/-- **The Bell-basis family on the pair wires** (`sec:stage2`(b),(c), GM-4). -/
theorem bell_PW (D : InnerData P) (Y : Ket (PairWire P)) :
    run P.bellConjInvProg (diagOp (P.innerDiag D) (run P.bellConjProg Y)) = fun y =>
      P.innerC D * (phase (Sites.famSign P.tauJ1 P.tauJ2 (P.DBpw D) P.tauL y) *
        Y (Sites.famMap P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D) P.tauL y)) := by
  have e : diagOp (P.innerDiag D) = fun ψ => P.innerC D • phaseOp (Sites.famExp P.tauJ1 P.tauJ2
      (P.HBpw D) (P.DApw D) (P.DBpw D) P.tauL) ψ := by
    funext ψ y
    simp only [diagOp, innerDiag_eq, phaseOp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, run_smul]
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Sites.bellFamily_apply P.tauJ1 P.tauJ2 P.tauJ1_ne_tauJ2 (P.HBpw D) (P.DApw D) (P.DBpw D)
    P.tauL P.tauPW_pairwise Y y

/-! ## The Bell-basis family splits over the monomials of `D_2` -/

theorem outer2_injective (i : P.T2) :
    Function.Injective (fun u : CatalystSplitting.Reg (P.k2 i) => (PairWire.outer2 i u : PairWire P)) :=
  fun a b h => by cases h; rfl

theorem famMap_PW_outer2 (D : InnerData P) (y : PairWire P → Bool) (i : P.T2)
    (u : CatalystSplitting.Reg (P.k2 i)) :
    Sites.famMap P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D) P.tauL y (.outer2 i u) =
      Sites.famMap Sites.tj1 Sites.tj2 (fun x => P.HBpw D ⟨i, x⟩) (fun x => P.DApw D ⟨i, x⟩)
        (Sites.tauList (P.k2 i)) (fun u => y (.outer2 i u)) u := by
  by_cases hu : ∃ xk : Sites.TauIdxK (P.k2 i), u ∈ Sites.pairSet Sites.tj1 Sites.tj2 xk
  · obtain ⟨xk, hxk⟩ := hu
    have hpw : (PairWire.outer2 i u : PairWire P) ∈ Sites.pairSet P.tauJ1 P.tauJ2 ⟨i, xk.1, xk.2⟩ :=
      (P.mem_pairSet_tauPW _ _).2 ⟨u, hxk, rfl⟩
    rw [Sites.famMap_in _ _ _ _ _ P.tauPW_pairwise ⟨i, xk.1, xk.2⟩ (by simp) y _ hpw,
      Sites.famMap_in _ _ _ _ _ Sites.tau_pairwise xk (by simp) _ u hxk]
    simp only [Sites.pairMap, Kernels.pairMask]
    have hinj := P.outer2_injective i
    have hsw : Equiv.swap (P.tauJ1 ⟨i, xk.1, xk.2⟩) (P.tauJ2 ⟨i, xk.1, xk.2⟩) (.outer2 i u) =
        .outer2 i (Equiv.swap (Sites.tj1 xk) (Sites.tj2 xk) u) :=
      hinj.swap_apply (Sites.tj1 xk) (Sites.tj2 xk) u
    have h1 : decide ((PairWire.outer2 i u : PairWire P) = P.tauJ1 ⟨i, xk.1, xk.2⟩) =
        decide (u = Sites.tj1 xk) := by
      simp only [decide_eq_decide]; exact hinj.eq_iff
    have h2 : decide ((PairWire.outer2 i u : PairWire P) = P.tauJ2 ⟨i, xk.1, xk.2⟩) =
        decide (u = Sites.tj2 xk) := by
      simp only [decide_eq_decide]; exact hinj.eq_iff
    rw [hsw, h1, h2]
  · push Not at hu
    rw [Sites.famMap_out _ _ _ _ _ _ _ fun x _ => hu x, Sites.famMap_out]
    intro x _ hx
    obtain ⟨u', hu', h⟩ := (P.mem_pairSet_tauPW x _).1 hx
    obtain ⟨i', S', τ'⟩ := x
    cases h
    exact hu _ hu'

theorem famMap_PW_out (D : InnerData P) (y : PairWire P → Bool) (w : PairWire P)
    (hw : ∀ i u, w ≠ .outer2 i u) :
    Sites.famMap P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D) P.tauL y w = y w := by
  rw [Sites.famMap_out]
  intro x _ hx
  obtain ⟨u, _, h⟩ := (P.mem_pairSet_tauPW x w).1 hx
  exact hw _ _ h

theorem famSign_PW (D : InnerData P) (y : PairWire P → Bool) :
    phase (Sites.famSign P.tauJ1 P.tauJ2 (P.DBpw D) P.tauL y) =
      ∏ i : P.T2, phase (Sites.famSign Sites.tj1 Sites.tj2 (fun x => P.DBpw D ⟨i, x⟩)
        (Sites.tauList (P.k2 i)) fun u => y (.outer2 i u)) := by
  rw [Sites.famSign, Sites.phase_foldr_xor, Finset.prod_map_toList, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Sites.famSign, Sites.phase_foldr_xor, Finset.prod_map_toList]
  rfl

/-- The state of an outer catalyst before `H_odd`: the prepared swaps
`A^{p(z)} |κ⟩` for `κ_1`, and for `κ_2` also the Bell-basis family of its inner
catalysts. -/
noncomputable def chiOut (D : InnerData P) :
    ∀ g : P.T1 ⊕ P.T2, (PairWire P → Bool) → Ket (CatalystSplitting.Reg (P.kk g))
  | .inl i => fun y => Circuit.relabel (Sites.prepPerm (P.k1_pos i) fun p => y (P.prepWire1 i p))
      (CatalystSplitting.kappa (P.k1 i))
  | .inr i => fun y => run (Sites.bellInvL Sites.tj1 Sites.tj2 Sites.tj_ne (Sites.tauList (P.k2 i)))
      (phaseOp (Sites.famExp Sites.tj1 Sites.tj2 (fun x => P.HBpw D ⟨i, x⟩)
          (fun x => P.DApw D ⟨i, x⟩) (fun x => P.DBpw D ⟨i, x⟩) (Sites.tauList (P.k2 i)))
        (run (Sites.bellL Sites.tj1 Sites.tj2 Sites.tj_ne (Sites.tauList (P.k2 i)))
          (Circuit.relabel (Sites.prepPerm (P.k2_pos i) fun p => y (P.prepWire2 i p))
            (CatalystSplitting.kappa (P.k2 i)))))

theorem outerSwMap_ncfix (y : PairWire P → Bool) (w : PairWire P) (hw : w.isOuter = false) :
    P.outerSwMap y w = y w := by
  cases w <;> first | rfl | exact absurd hw (by simp [PairWire.isOuter])

/-- **The outer catalysts as a family** after the Bell-basis family. -/
theorem bellState_eq {E : Type} [Fintype E] [DecidableEq E] (D : InnerData P)
    (Ψ : Ket (P.Y ⊕ E)) (e : E → Bool) :
    (fun y => P.innerC D * (phase (Sites.famSign P.tauJ1 P.tauJ2 (P.DBpw D) P.tauL y) *
        P.outerSwOp (P.thetaOut Ψ e) (Sites.famMap P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D) P.tauL y))) =
      famKet P.embOut (fun y => P.innerC D * P.ncPart Ψ e y) (P.chiOut D) := by
  funext y
  set F := Sites.famMap P.tauJ1 P.tauJ2 (P.HBpw D) (P.DApw D) P.tauL y with hF
  have hFo : ∀ w : PairWire P, (∀ i u, w ≠ .outer2 i u) → F w = y w :=
    fun w hw => P.famMap_PW_out D y w hw
  have hnc : P.ncPart Ψ e (P.outerSwMap F) = P.ncPart Ψ e y := by
    refine P.ncPart_reads Ψ e _ _ fun w hw => ?_
    have hwo : w.isOuter = false := by
      cases hi : w.isOuter
      · rfl
      · rw [hi] at hw; exact absurd hw (by simp)
    rw [P.outerSwMap_ncfix F w hwo, hFo w fun i u h => by subst h; exact absurd hwo (by simp [PairWire.isOuter])]
  have hp1 : ∀ i, (fun p => F (P.prepWire1 i p)) = fun p => y (P.prepWire1 i p) := fun i =>
    funext fun p => hFo _ fun i' u h => by unfold prepWire1 at h; split at h <;> cases h
  have hp2 : ∀ i, (fun p => F (P.prepWire2 i p)) = fun p => y (P.prepWire2 i p) := fun i =>
    funext fun p => hFo _ fun i' u h => by cases h
  have h1 : ∀ i : P.T1, famRes P.embOut (P.outerSwMap F) (.inl i) =
      (fun w => y (.outer1 i w)) ∘ Sites.prepPerm (P.k1_pos i) (fun p => y (P.prepWire1 i p)) := by
    intro i
    funext a
    obtain ⟨T, j⟩ := a
    simp only [famRes, embOut, outerSwMap, Function.comp_apply, Sites.prepPerm, Popout.combined,
      Popout.blockPerm_apply]
    rw [hp1 i]
    exact hFo _ fun i' u h => by cases h
  have h2 : ∀ i : P.T2, famRes P.embOut (P.outerSwMap F) (.inr i) =
      (fun u => Sites.famMap Sites.tj1 Sites.tj2 (fun x => P.HBpw D ⟨i, x⟩) (fun x => P.DApw D ⟨i, x⟩)
        (Sites.tauList (P.k2 i)) (fun u => y (.outer2 i u)) u) ∘
        Sites.prepPerm (P.k2_pos i) (fun p => y (P.prepWire2 i p)) := by
    intro i
    funext a
    obtain ⟨S, j⟩ := a
    simp only [famRes, embOut, outerSwMap, Function.comp_apply, Sites.prepPerm, Popout.combined,
      Popout.blockPerm_apply]
    rw [hp2 i, hF, P.famMap_PW_outer2]
    rfl
  have hχ2 : ∀ i : P.T2, P.chiOut D (.inr i) y (famRes P.embOut y (.inr i)) =
      phase (Sites.famSign Sites.tj1 Sites.tj2 (fun x => P.DBpw D ⟨i, x⟩)
        (Sites.tauList (P.k2 i)) fun u => y (.outer2 i u)) *
      CatalystSplitting.kappa (P.kk (.inr i)) (famRes P.embOut (P.outerSwMap F) (.inr i)) := by
    intro i
    rw [h2 i]
    exact Sites.bellFamily_apply _ _ _ _ _ _ _ Sites.tau_pairwise _ _
  simp only [outerSwOp, thetaOut, famKet_apply, hnc, Fintype.prod_sum_type, P.famSign_PW D y, hχ2]
  have hχ1 : ∀ i : P.T1, CatalystSplitting.kappa (P.kk (.inl i)) (famRes P.embOut (P.outerSwMap F) (.inl i)) =
      P.chiOut D (.inl i) y (famRes P.embOut y (.inl i)) := by
    intro i
    rw [h1 i]
    rfl
  simp only [hχ1, Finset.prod_mul_distrib]
  ring

/-! ## The outer catalysts as a family -/

/-- The phases on an outer catalyst: the label switches and `(-1)^{q_0}` for
`κ_1`, `(-1)^{q_0}` for `κ_2`. -/
noncomputable def csOut (σ : P.Prev → Bool) :
    ∀ g : P.T1 ⊕ P.T2, (PairWire P → Bool) → (CatalystSplitting.Reg (P.kk g) → Bool) → ℂ
  | .inl i => fun y c => Sites.labelSw (P.k1_pos i) (P.v1 σ i y) c *
      phase ((Popout.cat0 (P.k1_pos i)).q0 c)
  | .inr i => fun _ c => phase ((Popout.cat0 (P.k2_pos i)).q0 c)

theorem PhOut_fam (σ : P.Prev → Bool) (y : PairWire P → Bool) :
    P.PhOut σ y = phase (eval P.labWrite (Sum.elim y σ)) *
      ∏ g, P.csOut σ g y (famRes P.embOut y g) := by
  rw [PhOut, Fintype.prod_sum_type]
  rfl

theorem embOut_out (w : PairWire P) (hw : w.isOuter = false) : ∀ a, P.embOut a ≠ w :=
  fun a ha => by
    have := (P.embOut_range w).1 ⟨a, ha⟩
    rw [hw] at this; exact Bool.false_ne_true this

/-- **The outer catalysts, register by register** (GM-5, GM-7): `H_odd`, the
outer phases and the readout Hadamards act on every outer catalyst. -/
theorem outer_family (σ : P.Prev → Bool) (G : (PairWire P → Bool) → ℂ)
    (χ : ∀ g : P.T1 ⊕ P.T2, (PairWire P → Bool) → Ket (CatalystSplitting.Reg (P.kk g)))
    (hG : OffFam P.embOut G) (hχ : ∀ g, OffFam P.embOut (χ g)) :
    run [TerminalChain.boundary fun w : PairWire P => w.isOuter] (diagOp (P.PhOut σ)
        (run [TerminalChain.boundary P.oddOut] (famKet P.embOut G χ))) =
      famKet P.embOut (fun y => phase (eval P.labWrite (Sum.elim y σ)) * G y)
        (fun g y => Register.hAll (diagOp (P.csOut σ g y)
          ((Popout.cat0 (P.kk_pos g)).hOdd (χ g y)))) := by
  have hrange : ∀ w, (∃ a, P.embOut a = w) ↔ w.isOuter = true := P.embOut_range
  have hodd : ∀ g, (fun a => P.oddOut (P.embOut ⟨g, a⟩)) = (Popout.cat0 (P.kk_pos g)).odd := by
    intro g
    rcases g with i | i <;> funext a <;> obtain ⟨S, j⟩ := a <;> rfl
  have hall : ∀ g, (fun a => (P.embOut ⟨g, a⟩).isOuter) = fun _ => true := by
    intro g
    rcases g with i | i <;> rfl
  rw [fam_boundary P.embOut_injective P.oddOut (fun w hw => (hrange w).2 (by
    cases w <;> first | rfl | exact absurd hw (by simp [oddOut, PairWire.isOuter]))) G χ hG hχ]
  simp only [hodd]
  rw [fam_diag (P.PhOut σ) (fun y => phase (eval P.labWrite (Sum.elim y σ))) (P.csOut σ)
    (P.PhOut_fam σ)]
  have hv1 : ∀ i, OffFam P.embOut (P.v1 σ i) := fun i x x' h =>
    P.v1_congr σ i fun a => h _ (P.embOut_out _ rfl)
  rw [fam_boundary P.embOut_injective (fun w : PairWire P => w.isOuter) (fun w hw => (hrange w).2 hw)]
  · simp only [hall]
    rfl
  · intro x x' h
    simp only
    rw [hG x x' h, ReadsIn.eval_eq (P.labWrite_readsIn (s := fun w => !w.isOuter) (fun _ => rfl)
      (fun _ => rfl)) (fun w hw => h w (P.embOut_out w (by simpa using hw))) σ]
  · intro g x x' h
    rcases g with i | i
    · simp only [csOut, hv1 i x x' h, hχ (.inl i) x x' h]
    · simp only [csOut, hχ (.inr i) x x' h]

end PairData

end DepthReduction.Manuscript.Pair
