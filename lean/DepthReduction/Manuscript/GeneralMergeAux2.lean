module

public import DepthReduction.Manuscript.GeneralMergeAux

/-! # Catalyst sites in amplitude form (helper for `lem:general-merge`)

The per-register identities used in the proof of `lem:general-merge`
(counting.tex, `sec:catalyst`, `sec:stage2`, `sec:full-merge`), stated as
amplitudes with **classical** controls: once the output work wires, the
pre-erasure values of `W_1^{pre}` and the transcript are fixed, the branch
amplitude of a pair is a product over its catalyst groups (one per monomial
of `D_1`, one per monomial of `D_2` with its inner catalysts), and each group
is evaluated here.

* **Label-only site** (`siteAmp_eq`): `lem:popout` for one catalyst whose
  inputs are prepared bits `z_i` shifted by label bits `v_i`:
  `⟨β| H_κ (-1)^{Σ v Δq} (-1)^{q_0} H_odd A^{p(z)} |κ⟩ =
     c(v, β) (-1)^{∏ (z_i ⊕ v_i)} ∏_S (-1)^{m_S p_S(z)}`,
  `m_S = q_{0,S}(β) ⊕ g_S(v) Δq_S(β)` (from `Kernels.kappaOne_site`).
  For `PairData`: the `κ_1` site `PairData.kappaOne_pair` (GM-5), with the
  frame `m1`.
* **Inner catalyst** (`innerAmp_eq`, GM-3): prepared bits `a_τ, b_τ`, the
  literals as labels (after the record pop-out of Stage A the records are
  transcript constants): `c (-1)^{b_r a b ⊕ δ_a a ⊕ δ_b b}` (`pairExp`).
* **Bell-basis family** (`bellFamily_apply`, `bellFamily_tau`, GM-4): on
  pairwise disjoint swap pairs, `∏ U_Bell^† (-1)^{Σ_τ (h a b ⊕ δ_a a ⊕ δ_b b)}
  ∏ U_Bell` is `ψ ↦ X^{x} Z^{z} A^{h} ψ` (`Frame.act`, the swaps `A_S^{h_S}` of
  the catalyst and the labels `tauMask` of the pair through each wire).
* **`κ_2` with its inner catalysts** (`kappaTwo_amp`, `grpAmp_eq`, GM-7):
  with `h'_S = p_S(s)`, the readout `R_B` of `κ_2` returns the gate of `D_2`
  on `z ⊕ s`, the frame `∏_S (-1)^{q_{0,S}(β'') p_S(z ⊕ s)}` on the flipped
  outcome `β'' = flipRB β` (K5), and a coefficient.
* **The frame polynomials of `PairData`** match the kernels: `eval_xsh`,
  `eval_zsh` (`tauMask`), `eval_m2` (`m_{2,S} = q_{0,S}(flipRB β)`),
  `eval_mIn`, `eval_posShiftPoly`, `eval_δa`, `eval_δb`, `hShift_eq`
  (`hPrime_parity`), and the `κ_2` group with the data of `PairData`
  (`PairData.grpAmp_pair`, frame `m2`, coefficient `grpCoef`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair.Sites

open Circuit Slots SwitchedReadout

variable {k : ℕ}

/-! ## The label-only site -/

/-- The label switches `∏_S ∏_{i ∈ S} (-1)^{v_i Δq_S}` of one catalyst. -/
def labelSw (hk : 1 ≤ k) (v : Fin k → Bool) (c : CatalystSplitting.Reg k → Bool) : ℂ :=
  ∏ S, ∏ i ∈ S.1, phase (v i && (Popout.catReg hk S).dq (fun j => c (S, j)))

/-- The prepared swaps `∏_S A_S^{p_S(z)}` of one catalyst. -/
abbrev prepPerm (hk : 1 ≤ k) (z : Fin k → Bool) : Equiv.Perm (CatalystSplitting.Reg k) :=
  (Popout.cat hk fun S => CatalystSplitting.parity z S.1).A

/-- The amplitude of a label-only catalyst site at the outcome `β`:
`⟨β| H_κ (-1)^{Σ_S g_S Δq_S} (-1)^{q_0} H_odd ∏_S A_S^{p_S(z)} |κ⟩`. -/
noncomputable def siteAmp (hk : 1 ≤ k) (z v : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool) :
    ℂ :=
  Register.hAll (diagOp (labelSw hk v) (phaseOp (Popout.cat0 hk).q0 ((Popout.cat0 hk).hOdd
    (relabel (prepPerm hk z) (CatalystSplitting.kappa k))))) β

/-- The coefficient of a label-only site: the record-and-label sign times the
catalyst overlap `⟨β'|R_B|κ⟩` at the raw outcome `β' = A^{g} β`. It depends
on the labels and the outcome only. -/
noncomputable def siteCoef (hk : 1 ≤ k) (v : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool) :
    ℂ :=
  Popout.branchSign hk (Kernels.labelInputs id v) Kernels.noRec
      (Popout.bellString hk (Kernels.labelInputs id v) Kernels.noRec β) *
    (Popout.cat0 hk).RB (CatalystSplitting.kappa k)
      (Popout.bellString hk (Kernels.labelInputs id v) Kernels.noRec β)

/-- **Label-only site** (`lem:popout`, labels only): the catalyst returns the
gate `(-1)^{∏_i (z_i ⊕ v_i)}` on the prepared bits, with the frame
`∏_S (-1)^{m_S p_S(z)}` and a coefficient depending only on `v` and `β`. -/
theorem siteAmp_eq (hk : 1 ≤ k) (z v : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool) :
    siteAmp hk z v β = siteCoef hk v β * phase (decide (∀ i, xor (z i) (v i) = true)) *
      ∏ S, phase (Kernels.kappaOneParity hk v β S && CatalystSplitting.parity z S.1) := by
  have h := congrFun (Kernels.kappaOne_site hk (P := Fin k) id v β (ket z)) z
  have hL : Popout.branchOut Kernels.noRec β (Popout.labelPhase hk (Kernels.labelInputs id v)
      (Popout.prepStage hk (Kernels.labelInputs id v)
        (tensor (Kernels.inlKet (ket z)) (CatalystSplitting.kappa k)))) z = siteAmp hk z v β := by
    simp only [Popout.branchOut, siteAmp]
    congr 1
    funext c
    have e1 : Popout.sl (Popout.labelPhase hk (Kernels.labelInputs id v)
        (Popout.prepStage hk (Kernels.labelInputs id v)
          (tensor (Kernels.inlKet (ket z)) (CatalystSplitting.kappa k)))) z Kernels.noRec c =
        labelSw hk v c * Popout.sl (Popout.prepStage hk (Kernels.labelInputs id v)
          (tensor (Kernels.inlKet (ket z)) (CatalystSplitting.kappa k))) z Kernels.noRec c := rfl
    rw [e1, Popout.sl_prepStage, Popout.sl_tensor]
    have hz : Kernels.inlKet (ket z) (Sum.elim z Kernels.noRec) = 1 := by
      simp [Kernels.inlKet, ket]
    have hp : Popout.pS (Kernels.labelInputs id v) z = fun S => CatalystSplitting.parity z S.1 := by
      funext S
      rfl
    rw [hz, one_smul, hp]
    rfl
  rw [hL] at h
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, Kernels.zFrame_labelInputs, Kernels.labelGate, id]
  have hk1 : (ket z : Ket (Fin k)) z = 1 := by simp [ket]
  rw [hk1, mul_one]
  have hm : (∏ S : CatalystSplitting.Subsets k, ∏ i ∈ S.1,
      phase (Kernels.kappaOneParity hk v β S && z i)) =
      ∏ S, phase (Kernels.kappaOneParity hk v β S && CatalystSplitting.parity z S.1) := by
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [Bool.and_comm, Popout.phase_parity_and]
    exact Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
  rw [hm, siteCoef]
  ring

/-! ## A family of Bell-basis conjugations (`sec:stage2`(b),(c))

On a list of pairwise disjoint swap pairs `τ = (j₁ τ, j₂ τ)`, the inner
catalysts act in the Bell basis as the diagonal
`∏_τ (-1)^{h_τ a_τ b_τ} (-1)^{δ_{a,τ} a_τ} (-1)^{δ_{b,τ} b_τ}`. Conjugated back by
`∏_τ U_{Bell,τ}^†` this is `∏_τ SWAP_τ^{h_τ} (X X)^{δ_a} (Z Z)^{δ_b}`: a
monomial operator `ψ ↦ c(y) ψ(T y)` (`bellFamily_apply`). -/

section BellFamily

variable {W ι : Type*} [DecidableEq W] [DecidableEq ι]

/-- The phase exponent of one swap pair in the Bell basis. -/
def pairExp (hb δa δb : Bool) (a b : Bool) : Bool := xor (hb && a && b) (xor (δa && a) (δb && b))

/-- The basis map of `SWAP^{h} (XX)^{δ_a}` on one pair. -/
def pairMap (j1 j2 : W) (hb δa : Bool) (y : W → Bool) : W → Bool :=
  fun w => xor (if hb then y (Equiv.swap j1 j2 w) else y w) (Kernels.pairMask j1 j2 δa w)

/-- One Bell-basis conjugation in closed form:
`U_Bell^† (-1)^{h a b ⊕ δ_a a ⊕ δ_b b} U_Bell ψ (y) = (-1)^{δ_b (y_{j₁} ⊕ y_{j₂})} ψ(T y)`. -/
theorem pairConj_apply (j1 j2 : W) (h : j1 ≠ j2) (hb δa δb : Bool) (ψ : Ket W) (y : W → Bool) :
    run (Kernels.uBellInv j1 j2 h) (phaseOp (fun y => pairExp hb δa δb (y j1) (y j2))
        (run (Kernels.uBell j1 j2 h) ψ)) y =
      phase (δb && xor (y j1) (y j2)) * ψ (pairMap j1 j2 hb δa y) := by
  have e : (fun y : W → Bool => pairExp hb δa δb (y j1) (y j2)) =
      fun y => xor (hb && y j1 && y j2) (xor (δa && y j1) (δb && y j2)) := rfl
  rw [e, Kernels.bell_conj_phase_xor, Kernels.bellPauli_conj, Kernels.bellSwap_conj]
  have hm1 : Kernels.pairMask j1 j2 δa j1 = δa := by simp [Kernels.pairMask]
  have hm2 : Kernels.pairMask j1 j2 δa j2 = δa := by simp [Kernels.pairMask]
  cases hb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Circuit.relabel, xOp, permuteKet, phaseOp,
      xorShift, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hm1, hm2] <;>
    congr 2 <;> cases y j1 <;> cases y j2 <;> cases δa <;> cases δb <;> rfl

theorem uBell_suppIn (j1 j2 : W) (h : j1 ≠ j2) :
    Kernels.SuppIn (Kernels.uBell j1 j2 h) {j1, j2} := by
  intro l hl g hg w hw
  simp only [Kernels.uBell, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> simp

theorem uBellInv_suppIn (j1 j2 : W) (h : j1 ≠ j2) :
    Kernels.SuppIn (Kernels.uBellInv j1 j2 h) {j1, j2} := by
  intro l hl g hg w hw
  simp only [Kernels.uBellInv, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    subst hg <;> simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl <;> simp

/-- A phase reading only the wires outside `s` commutes with a program
supported in `s`. -/
theorem run_phaseOp_comm_of_suppIn {p : Program W} {s : Set W} (hp : Kernels.SuppIn p s)
    (f : (W → Bool) → Bool) (hf : ∀ x y : W → Bool, (∀ w, w ∉ s → x w = y w) → f x = f y)
    (ψ : Ket W) : run p (phaseOp f ψ) = phaseOp f (run p ψ) :=
  run_phaseOp_comm p f (fun l hl g hg x y hxy => hf x y fun w hw =>
    hxy w fun hg' => hw (hp l hl g hg w hg')) ψ

omit [DecidableEq W] in
theorem phaseOp_phaseOp (f g : (W → Bool) → Bool) (ψ : Ket W) :
    phaseOp f (phaseOp g ψ) = phaseOp (fun y => xor (f y) (g y)) ψ := by
  funext y
  simp only [phaseOp, Manuscript.phase_xor, mul_assoc]

variable (j1 j2 : ι → W) (hne : ∀ i, j1 i ≠ j2 i) (hb δa δb : ι → Bool)

/-- The wires of the swap pair `i`. -/
def pairSet (i : ι) : Set W := {j1 i, j2 i}

/-- `∏_τ U_{Bell,τ}` over a list of swap pairs. -/
def bellL (L : List ι) : Program W := L.flatMap fun i => Kernels.uBell (j1 i) (j2 i) (hne i)

/-- `∏_τ U_{Bell,τ}^†` over a list of swap pairs. -/
def bellInvL (L : List ι) : Program W := L.flatMap fun i => Kernels.uBellInv (j1 i) (j2 i) (hne i)

/-- The exponent `Σ_τ (h_τ a_τ b_τ ⊕ δ_{a,τ} a_τ ⊕ δ_{b,τ} b_τ)` of the inner
catalysts in the Bell basis. -/
def famExp (L : List ι) (y : W → Bool) : Bool :=
  L.foldr (fun i acc => xor (pairExp (hb i) (δa i) (δb i) (y (j1 i)) (y (j2 i))) acc) false

/-- The sign `∏_τ (-1)^{δ_{b,τ} (y_{j₁} ⊕ y_{j₂})}` of the conjugated family. -/
def famSign (L : List ι) (y : W → Bool) : Bool :=
  L.foldr (fun i acc => xor (δb i && xor (y (j1 i)) (y (j2 i))) acc) false

/-- The basis map of `∏_τ SWAP_τ^{h_τ} (X X)^{δ_{a,τ}}`. -/
def famMap : List ι → (W → Bool) → W → Bool
  | [], y => y
  | i :: L, y => pairMap (j1 i) (j2 i) (hb i) (δa i) (famMap L y)

omit [DecidableEq ι] in
theorem famMap_out (L : List ι) (y : W → Bool) (w : W) (hw : ∀ i ∈ L, w ∉ pairSet j1 j2 i) :
    famMap j1 j2 hb δa L y w = y w := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi := hw i (by simp)
    simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    simp only [famMap, pairMap, Kernels.pairMask, hi.1, hi.2, decide_false,
      Bool.or_false, Bool.and_false, Bool.xor_false]
    rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, ite_self]
    exact ih fun i' hi' => hw i' (List.mem_cons_of_mem _ hi')

omit [DecidableEq W] [DecidableEq ι] in
theorem famExp_reads (L : List ι) (x y : W → Bool)
    (h : ∀ w, (∃ i ∈ L, w ∈ pairSet j1 j2 i) → x w = y w) :
    famExp j1 j2 hb δa δb L x = famExp j1 j2 hb δa δb L y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [famExp, List.foldr_cons] at ih ⊢
    rw [h (j1 i) ⟨i, by simp, by simp [pairSet]⟩, h (j2 i) ⟨i, by simp, by simp [pairSet]⟩,
      ih fun w ⟨i', hi', hw⟩ => h w ⟨i', List.mem_cons_of_mem _ hi', hw⟩]

omit [DecidableEq ι] in
/-- On the wires of one of its pairs, the family map is that pair's map. -/
theorem famMap_in (L : List ι)
    (hS : L.Pairwise fun a b => Disjoint (pairSet j1 j2 a) (pairSet j1 j2 b))
    (i : ι) (hi : i ∈ L) (y : W → Bool) (w : W) (hw : w ∈ pairSet j1 j2 i) :
    famMap j1 j2 hb δa L y w = pairMap (j1 i) (j2 i) (hb i) (δa i) y w := by
  induction L with
  | nil => simp at hi
  | cons i' L ih =>
    obtain ⟨hiL, hL⟩ := List.pairwise_cons.1 hS
    rcases List.mem_cons.1 hi with rfl | hi'
    · have hsw : Equiv.swap (j1 i) (j2 i) w ∈ pairSet j1 j2 i := by
        simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        rcases hw with rfl | rfl <;> simp
      have hout (u : W) (hu : u ∈ pairSet j1 j2 i) : ∀ i'' ∈ L, u ∉ pairSet j1 j2 i'' :=
        fun i'' hi'' hu' => Set.disjoint_left.1 (hiL i'' hi'') hu hu'
      simp only [famMap, pairMap]
      rw [famMap_out _ _ _ _ _ _ _ (hout _ hsw), famMap_out _ _ _ _ _ _ _ (hout _ hw)]
    · have hwi' : w ∉ pairSet j1 j2 i' := fun h => Set.disjoint_left.1 (hiL i hi') h hw
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwi'
      simp only [famMap, pairMap, Kernels.pairMask, hwi'.1, hwi'.2, decide_false,
        Bool.or_false, Bool.and_false, Bool.xor_false]
      rw [Equiv.swap_apply_of_ne_of_ne hwi'.1 hwi'.2, ite_self]
      exact ih hL hi'

omit [DecidableEq ι] in
/-- **The Bell-basis family** (`sec:stage2`(b),(c)): on pairwise disjoint swap
pairs, `∏ U_Bell^† · (-1)^{Σ_τ (h a b ⊕ δ_a a ⊕ δ_b b)} · ∏ U_Bell` is the
monomial operator `ψ ↦ (-1)^{Σ_τ δ_b (y_{j₁} ⊕ y_{j₂})} ψ(T y)`, `T` the basis
map of `∏_τ SWAP_τ^{h_τ} (X X)^{δ_{a,τ}}`. -/
theorem bellFamily_apply (L : List ι)
    (hS : L.Pairwise fun a b => Disjoint (pairSet j1 j2 a) (pairSet j1 j2 b))
    (ψ : Ket W) (y : W → Bool) :
    run (bellInvL j1 j2 hne L) (phaseOp (famExp j1 j2 hb δa δb L) (run (bellL j1 j2 hne L) ψ)) y =
      phase (famSign j1 j2 δb L y) * ψ (famMap j1 j2 hb δa L y) := by
  induction L generalizing ψ with
  | nil => simp [bellInvL, bellL, famExp, famSign, famMap, phaseOp, phase]
  | cons i L ih =>
    obtain ⟨hiL, hL⟩ := List.pairwise_cons.1 hS
    have hsuppB : Kernels.SuppIn (bellL j1 j2 hne L) {w | ∃ i' ∈ L, w ∈ pairSet j1 j2 i'} :=
      Kernels.SuppIn.flatMap fun i' hi' => (uBell_suppIn _ _ _).mono fun w hw => ⟨i', hi', hw⟩
    have hsuppI : Kernels.SuppIn (bellInvL j1 j2 hne L) {w | ∃ i' ∈ L, w ∈ pairSet j1 j2 i'} :=
      Kernels.SuppIn.flatMap fun i' hi' => (uBellInv_suppIn _ _ _).mono fun w hw => ⟨i', hi', hw⟩
    have hdisj : Disjoint (pairSet j1 j2 i) {w | ∃ i' ∈ L, w ∈ pairSet j1 j2 i'} := by
      refine Set.disjoint_left.2 fun w hw ⟨i', hi', hw'⟩ => ?_
      exact Set.disjoint_left.1 (hiL i' hi') hw hw'
    have hout (w : W) (hw : w ∈ pairSet j1 j2 i) : ∀ i' ∈ L, w ∉ pairSet j1 j2 i' :=
      fun i' hi' hw' => Set.disjoint_left.1 hdisj hw ⟨i', hi', hw'⟩
    have h1 : j1 i ∈ pairSet j1 j2 i := by simp [pairSet]
    have h2 : j2 i ∈ pairSet j1 j2 i := by simp [pairSet]
    -- split the programs
    have eB : run (bellL j1 j2 hne (i :: L)) ψ =
        run (bellL j1 j2 hne L) (run (Kernels.uBell (j1 i) (j2 i) (hne i)) ψ) := by
      simp only [bellL, List.flatMap_cons, run_append]
    have eI (χ : Ket W) : run (bellInvL j1 j2 hne (i :: L)) χ =
        run (bellInvL j1 j2 hne L) (run (Kernels.uBellInv (j1 i) (j2 i) (hne i)) χ) := by
      simp only [bellInvL, List.flatMap_cons, run_append]
    have eE : famExp j1 j2 hb δa δb (i :: L) = fun y =>
        xor (pairExp (hb i) (δa i) (δb i) (y (j1 i)) (y (j2 i))) (famExp j1 j2 hb δa δb L y) := rfl
    rw [eB, eI, eE, ← phaseOp_phaseOp]
    -- the phase of `L` commutes with the conjugation of `i`
    have hEL : ∀ x y : W → Bool, (∀ w, w ∉ pairSet j1 j2 i → x w = y w) →
        famExp j1 j2 hb δa δb L x = famExp j1 j2 hb δa δb L y :=
      fun x y hxy => famExp_reads j1 j2 hb δa δb L x y fun w ⟨i', hi', hw⟩ =>
        hxy w fun hw' => Set.disjoint_left.1 hdisj hw' ⟨i', hi', hw⟩
    have hFi : ∀ x y : W → Bool, (∀ w, w ∉ {w | ∃ i' ∈ L, w ∈ pairSet j1 j2 i'} → x w = y w) →
        pairExp (hb i) (δa i) (δb i) (x (j1 i)) (x (j2 i)) =
          pairExp (hb i) (δa i) (δb i) (y (j1 i)) (y (j2 i)) := by
      intro x y hxy
      rw [hxy (j1 i) fun hw => Set.disjoint_left.1 hdisj h1 hw,
        hxy (j2 i) fun hw => Set.disjoint_left.1 hdisj h2 hw]
    have c1 : phaseOp (fun y => pairExp (hb i) (δa i) (δb i) (y (j1 i)) (y (j2 i)))
        (phaseOp (famExp j1 j2 hb δa δb L) (run (bellL j1 j2 hne L)
          (run (Kernels.uBell (j1 i) (j2 i) (hne i)) ψ))) =
        phaseOp (famExp j1 j2 hb δa δb L) (run (bellL j1 j2 hne L)
          (phaseOp (fun y => pairExp (hb i) (δa i) (δb i) (y (j1 i)) (y (j2 i)))
            (run (Kernels.uBell (j1 i) (j2 i) (hne i)) ψ))) := by
      rw [run_phaseOp_comm_of_suppIn hsuppB _ hFi]
      funext y
      simp only [phaseOp]
      ring
    rw [c1, run_phaseOp_comm_of_suppIn (uBellInv_suppIn _ _ _) _ hEL]
    have c2 (χ : Ket W) : run (Kernels.uBellInv (j1 i) (j2 i) (hne i)) (run (bellL j1 j2 hne L) χ) =
        run (bellL j1 j2 hne L) (run (Kernels.uBellInv (j1 i) (j2 i) (hne i)) χ) := by
      have := Kernels.run_comm_of_suppIn hsuppB (uBellInv_suppIn _ _ (hne i)) hdisj.symm χ
      simpa only [run_append] using this
    rw [c2, ih hL]
    have hm1 : famMap j1 j2 hb δa L y (j1 i) = y (j1 i) := famMap_out _ _ _ _ _ _ _ (hout _ h1)
    have hm2 : famMap j1 j2 hb δa L y (j2 i) = y (j2 i) := famMap_out _ _ _ _ _ _ _ (hout _ h2)
    rw [pairConj_apply, hm1, hm2]
    simp only [famSign, famMap, List.foldr_cons, Manuscript.phase_xor]
    ring

end BellFamily

/-! ## The swap pairs of the outer catalyst `κ_2` -/

section TauReg

variable {k : ℕ}

/-- The swap pairs `τ = (j, A_S j)`, `j < A_S j`, of `κ_S` (`sec:stage2`(b)). -/
abbrev TauK (k : ℕ) (S : CatalystSplitting.Subsets k) :=
  {j : ZMod (2 ^ k) // j.val < (CatalystSplitting.A_S S.1 j).val}

/-- The swap pairs of all registers `κ_S` of one catalyst. -/
abbrev TauIdxK (k : ℕ) := Σ S : CatalystSplitting.Subsets k, TauK k S

/-- The first wire `(S, j)` of a swap pair. -/
def tj1 (x : TauIdxK k) : CatalystSplitting.Reg k := (x.1, x.2.1)

/-- The second wire `(S, A_S j)` of a swap pair. -/
def tj2 (x : TauIdxK k) : CatalystSplitting.Reg k := (x.1, CatalystSplitting.A_S x.1.1 x.2.1)

theorem A_S_invol (S : Finset (Fin k)) (j : ZMod (2 ^ k)) :
    CatalystSplitting.A_S S (CatalystSplitting.A_S S j) = j :=
  DepthReduction.Catalyst.A_involution _ j

theorem tj_ne (x : TauIdxK k) : tj1 x ≠ tj2 x := by
  intro h
  have h2 : x.2.1 = CatalystSplitting.A_S x.1.1 x.2.1 := congrArg Prod.snd h
  have := x.2.2
  rw [← h2] at this
  exact lt_irrefl _ this

theorem tauIdx_ext {x y : TauIdxK k} (h1 : x.1 = y.1) (h2 : x.2.1 = (h1 ▸ y.2).1) : x = y := by
  obtain ⟨S, τ⟩ := x
  obtain ⟨S', τ'⟩ := y
  simp only at h1
  subst h1
  simp only at h2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))

/-- Two swap pairs sharing a wire are equal. -/
theorem tau_unique {S : CatalystSplitting.Subsets k} (τ τ' : TauK k S) (j : ZMod (2 ^ k))
    (h : τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j)
    (h' : τ'.1 = j ∨ CatalystSplitting.A_S S.1 τ'.1 = j) : τ = τ' := by
  have hτ := τ.2
  have hτ' := τ'.2
  apply Subtype.ext
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact h'.symm
  · exfalso
    rw [← h', A_S_invol] at hτ
    exact lt_asymm hτ hτ'
  · exfalso
    rw [h', A_S_invol] at hτ'
    exact lt_asymm hτ hτ'
  · have := congrArg (CatalystSplitting.A_S S.1) h'
    rw [A_S_invol, A_S_invol] at this
    exact this.symm

theorem mem_pairSet_tau (x : TauIdxK k) (w : CatalystSplitting.Reg k) :
    w ∈ pairSet tj1 tj2 x ↔ w.1 = x.1 ∧ (x.2.1 = w.2 ∨ CatalystSplitting.A_S x.1.1 x.2.1 = w.2) := by
  obtain ⟨S, j⟩ := w
  simp only [pairSet, tj1, tj2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, h | h⟩ <;> simp [h]

theorem tau_disjoint (a b : TauIdxK k) (hab : a ≠ b) :
    Disjoint (pairSet tj1 tj2 a) (pairSet tj1 tj2 b) := by
  refine Set.disjoint_left.2 fun w hwa hwb => hab ?_
  rw [mem_pairSet_tau] at hwa hwb
  obtain ⟨ha1, ha2⟩ := hwa
  obtain ⟨hb1, hb2⟩ := hwb
  obtain ⟨S, τ⟩ := a
  obtain ⟨S', τ'⟩ := b
  simp only at ha1 hb1 ha2 hb2
  subst ha1
  subst hb1
  rw [tau_unique τ τ' w.2 ha2 hb2]

theorem tau_pairwise :
    (Finset.univ : Finset (TauIdxK k)).toList.Pairwise
      fun a b => Disjoint (pairSet tj1 tj2 a) (pairSet tj1 tj2 b) :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => tau_disjoint a b hab

/-- The label of a swap-pair family on the wire `(S, j)`: the parity of the
labels `d_τ` of the pairs `τ ∋ j` of `κ_S` (at most one). -/
def tauMask (d : TauIdxK k → Bool) (w : CatalystSplitting.Reg k) : Bool :=
  Nat.bodd ((Finset.univ.filter fun τ : TauK k w.1 =>
    (τ.1 = w.2 ∨ CatalystSplitting.A_S w.1.1 τ.1 = w.2) ∧ d ⟨w.1, τ⟩ = true).card)

theorem tauMask_in (d : TauIdxK k → Bool) (x : TauIdxK k) (w : CatalystSplitting.Reg k)
    (hw : w ∈ pairSet tj1 tj2 x) : tauMask d w = d x := by
  rw [mem_pairSet_tau] at hw
  obtain ⟨S, j⟩ := w
  obtain ⟨S', τ⟩ := x
  obtain ⟨h1, h2⟩ := hw
  simp only at h1 h2
  subst h1
  unfold tauMask
  simp only
  cases hd : d ⟨S, τ⟩
  · rw [Finset.card_eq_zero.2]
    · rfl
    · refine Finset.filter_eq_empty_iff.2 fun τ' _ h => ?_
      rw [tau_unique τ' τ j h.1 h2] at h
      simp [hd] at h
  · rw [Finset.card_eq_one.2 ⟨τ, ?_⟩]
    · rfl
    · ext τ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h, -⟩; exact tau_unique τ' τ j h h2
      · rintro rfl; exact ⟨h2, hd⟩

theorem tauMask_out (d : TauIdxK k → Bool) (w : CatalystSplitting.Reg k)
    (hw : ∀ x, w ∉ pairSet tj1 tj2 x) : tauMask d w = false := by
  unfold tauMask
  rw [Finset.card_eq_zero.2]
  · rfl
  · refine Finset.filter_eq_empty_iff.2 fun τ _ h => hw ⟨w.1, τ⟩ ?_
    rw [mem_pairSet_tau]
    exact ⟨rfl, h.1⟩

/-- A wire of `κ_S` in no swap pair is a fixed point of `A_S`. -/
theorem A_S_fix_of_out (w : CatalystSplitting.Reg k) (hw : ∀ x, w ∉ pairSet tj1 tj2 x) :
    CatalystSplitting.A_S w.1.1 w.2 = w.2 := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h : w.2.val = (CatalystSplitting.A_S w.1.1 w.2).val =>
    hne (ZMod.val_injective _ h).symm) with h | h
  · exact hw ⟨w.1, ⟨w.2, h⟩⟩ ((mem_pairSet_tau _ _).2 ⟨rfl, Or.inl rfl⟩)
  · refine hw ⟨w.1, ⟨CatalystSplitting.A_S w.1.1 w.2, ?_⟩⟩
      ((mem_pairSet_tau _ _).2 ⟨rfl, Or.inr (A_S_invol _ _)⟩)
    rw [A_S_invol]
    exact h

end TauReg

/-! ## The Bell-basis family on `κ_2`: a Pauli frame after the swaps `A^{h}` -/

section KappaTwoFrame

variable {k : ℕ} (hk : 1 ≤ k)

theorem catA_pow_apply (S : CatalystSplitting.Subsets k) (b : Bool) (j : ZMod (2 ^ k)) :
    ((Popout.catReg hk S).A ^ b.toNat) j = if b then CatalystSplitting.A_S S.1 j else j := by
  cases b <;> simp [Popout.catReg_A_apply]

/-- The swap pairs of `κ_2`, listed. -/
noncomputable abbrev tauList (k : ℕ) : List (TauIdxK k) := (Finset.univ : Finset (TauIdxK k)).toList

theorem famMap_tau (h : CatalystSplitting.Subsets k → Bool) (δa : TauIdxK k → Bool)
    (y : CatalystSplitting.Reg k → Bool) (w : CatalystSplitting.Reg k) :
    famMap tj1 tj2 (fun x => h x.1) δa (tauList k) y w =
      xor (y ((Popout.cat hk h).A w)) (tauMask δa w) := by
  simp only [Popout.combined, Popout.blockPerm_apply, catA_pow_apply]
  by_cases hw : ∃ x, w ∈ pairSet tj1 tj2 x
  · obtain ⟨x, hx⟩ := hw
    rw [famMap_in _ _ _ _ _ tau_pairwise x (Finset.mem_toList.2 (Finset.mem_univ _)) y w hx,
      tauMask_in δa x w hx]
    obtain ⟨hx1, hx2⟩ := (mem_pairSet_tau x w).1 hx
    simp only [pairMap, Kernels.pairMask]
    have hm : (decide (w = tj1 x) || decide (w = tj2 x)) = true := by
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h <;> simp [h]
    rw [hm, Bool.and_true, ← hx1]
    congr 1
    cases hh : h w.1
    · rfl
    · simp only [hx1, ite_true]
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [tj1, tj2]
      · simp only [Equiv.swap_apply_right, tj1, tj2, A_S_invol]
  · push Not at hw
    rw [famMap_out _ _ _ _ _ _ _ fun x _ => hw x, tauMask_out δa w hw, A_S_fix_of_out w hw,
      Bool.xor_false, ite_self]

theorem phase_foldr_xor {α : Type*} (L : List α) (g : α → Bool) :
    phase (L.foldr (fun i acc => xor (g i) acc) false) = (L.map fun i => phase (g i)).prod := by
  induction L with
  | nil => simp [phase]
  | cons i L ih => simp [Manuscript.phase_xor, ih]

theorem tauMask_A (d : TauIdxK k → Bool) (h : CatalystSplitting.Subsets k → Bool)
    (w : CatalystSplitting.Reg k) : tauMask d ((Popout.cat hk h).A w) = tauMask d w := by
  simp only [Popout.combined, Popout.blockPerm_apply, catA_pow_apply]
  cases h w.1
  · rfl
  · simp only [ite_true]
    by_cases hw : ∃ x, w ∈ pairSet tj1 tj2 x
    · obtain ⟨x, hx⟩ := hw
      have hx' : (w.1, CatalystSplitting.A_S w.1.1 w.2) ∈ pairSet tj1 tj2 x := by
        rw [mem_pairSet_tau] at hx ⊢
        obtain ⟨h1, h2⟩ := hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · right; rw [h2, h1]
        · left; rw [← h2, h1, A_S_invol]
      rw [tauMask_in d x _ hx', tauMask_in d x _ hx]
    · push Not at hw
      rw [A_S_fix_of_out w hw]

/-- **The Bell-basis family on `κ_2`** (`sec:stage2`(b),(c)): conjugating the
inner-catalyst diagonal back by `∏_τ U_{Bell,τ}^†` gives the swaps `A_S^{h_S}`
followed by the Pauli `X^{x} Z^{z}` (`Frame.act`), with `x`, `z` the labels
`δ_a`, `δ_b` of the pair through each wire (`tauMask`). -/
theorem bellFamily_tau (h : CatalystSplitting.Subsets k → Bool) (δa δb : TauIdxK k → Bool)
    (ψ : Ket (CatalystSplitting.Reg k)) :
    run (bellInvL tj1 tj2 tj_ne (tauList k))
        (phaseOp (famExp tj1 tj2 (fun x => h x.1) δa δb (tauList k))
          (run (bellL tj1 tj2 tj_ne (tauList k)) ψ)) =
      Frame.act ⟨tauMask δa, tauMask δb⟩ (Circuit.relabel (Popout.cat hk h).A ψ) := by
  funext y
  rw [bellFamily_apply _ _ _ _ _ _ _ tau_pairwise, Frame.act_apply]
  have hmap : famMap tj1 tj2 (fun x => h x.1) δa (tauList k) y =
      xorShift (tauMask δa) y ∘ (Popout.cat hk h).A := by
    funext w
    rw [famMap_tau hk, Function.comp_apply, xorShift, tauMask_A hk]
  simp only [Circuit.relabel]
  rw [hmap]
  congr 1
  -- the sign
  rw [famSign, phase_foldr_xor, Finset.prod_map_toList, phase_dot]
  set F : CatalystSplitting.Reg k → ℂ :=
    fun w => phase (tauMask δb w && xorShift (tauMask δa) y w) with hF
  have hU : ∏ w, F w = ∏ w ∈ Finset.univ.biUnion (fun x : TauIdxK k => {tj1 x, tj2 x}), F w := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
    have hw' : ∀ x, w ∉ pairSet tj1 tj2 x := by
      intro x hx
      apply hw
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨x, ?_⟩
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp
    simp [hF, tauMask_out δb w hw', phase]
  rw [hU, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_pair (tj_ne x)]
    have h1 : tj1 x ∈ pairSet tj1 tj2 x := by simp [pairSet]
    have h2 : tj2 x ∈ pairSet tj1 tj2 x := by simp [pairSet]
    simp only [hF, xorShift, tauMask_in _ x _ h1, tauMask_in _ x _ h2]
    cases δb x <;> cases δa x <;> cases y (tj1 x) <;> cases y (tj2 x) <;> simp [phase]
  · intro a _ b _ hab
    have hd := tau_disjoint a b hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have hwa' : w ∈ pairSet tj1 tj2 a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwa
      rcases hwa with rfl | rfl <;> simp [pairSet]
    have hwb' : w ∈ pairSet tj1 tj2 b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwb
      rcases hwb with rfl | rfl <;> simp [pairSet]
    exact Set.disjoint_left.1 hd hwa' hwb'

/-- **`κ_2` with its inner catalysts in the Bell basis** (`sec:stage2`(b)–(d),
GM-4 and GM-7). The outer catalyst of a gate of `D_2` after the prepared
swaps `A^{p(z)}`, the Bell-basis family of its inner catalysts (diagonal
`(-1)^{h_S a_τ b_τ ⊕ δ_a a_τ ⊕ δ_b b_τ}` on every swap pair), and the fixed
readout `R_B` at the outcome `β`: when the shifts satisfy
`h_S = p_S(s)` (`hPrime_parity`), it returns the gate `(-1)^{∏ (z_i ⊕ s_i)}`
with the frame `∏_S (-1)^{q_{0,S}(β'') p_S(z ⊕ s)}` read on the flipped outcome
`β'' = flipRB β` (the inner Pauli pushed into `R_B`, K5), times the sign of K5
and the overlap `⟨β''|R_B|κ⟩`. -/
theorem kappaTwo_amp (z s : Fin k → Bool) (h : CatalystSplitting.Subsets k → Bool)
    (hh : ∀ S, h S = CatalystSplitting.parity s S.1) (δa δb : TauIdxK k → Bool)
    (β : CatalystSplitting.Reg k → Bool) :
    (Popout.cat0 hk).RB (run (bellInvL tj1 tj2 tj_ne (tauList k))
        (phaseOp (famExp tj1 tj2 (fun x => h x.1) δa δb (tauList k))
          (run (bellL tj1 tj2 tj_ne (tauList k))
            (Circuit.relabel (prepPerm hk z) (CatalystSplitting.kappa k))))) β =
      Kernels.rbSign (Popout.cat0 hk) ⟨tauMask δa, tauMask δb⟩ β *
        ((∏ S, phase ((Popout.catReg hk S).q0
            (fun j => Kernels.flipRB (Popout.cat0 hk) ⟨tauMask δa, tauMask δb⟩ β (S, j)) &&
            CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1)) *
          phase (decide (∀ i, xor (z i) (s i) = true)) *
          (Popout.cat0 hk).RB (CatalystSplitting.kappa k)
            (Kernels.flipRB (Popout.cat0 hk) ⟨tauMask δa, tauMask δb⟩ β)) := by
  rw [bellFamily_tau hk, Kernels.pauli_into_RB]
  congr 1
  have hA : (Popout.cat hk h).A = Popout.blockPerm fun S =>
      (Popout.catReg hk S).A ^ (CatalystSplitting.parity s S.1).toNat := by
    have : h = fun S => CatalystSplitting.parity s S.1 := funext hh
    subst this
    rfl
  rw [hA]
  exact Kernels.kappaTwo_site hk z s _

end KappaTwoFrame

/-! ## The inner catalysts of `κ_2` as a diagonal (`sec:stage2`(c), GM-3)

An inner catalyst of the factor `b_r` on the swap pair `τ` has inputs
`(a_τ, b_τ, ℓ_1, …, ℓ_t)`: the two Bell-basis bits, prepared, and the
literals of `b_r` as labels (after the record pop-out of Stage A the records
are transcript constants). By `siteAmp_eq` its amplitude is
`c · (-1)^{b_r a b} (-1)^{δ_a a} (-1)^{δ_b b}`. -/

section Inner

variable {t : ℕ}

/-- The prepared bits of an inner catalyst: `a`, `b` at positions `0`, `1`. -/
def zIn (a b : Bool) : Fin (t + 2) → Bool := Fin.cons a (Fin.cons b fun _ => false)

/-- The label bits of an inner catalyst: the literal values at positions
`2, …, t+1`. -/
def vIn (lv : Fin t → Bool) : Fin (t + 2) → Bool := Fin.cons false (Fin.cons false lv)

/-- The `Z`-shift of the inner catalyst on its prepared position `n`:
`Σ_{S_in ∋ n} m_{S_in}`. -/
def innerShift (lv : Fin t → Bool) (β : CatalystSplitting.Reg (t + 2) → Bool) (n : Fin (t + 2)) :
    Bool :=
  Kernels.posShift (Kernels.kappaOneParity (Kernels.inner_hk t) (vIn lv) β) n

/-- **Inner catalyst site** (`sec:stage2`(c)): the amplitude is
`c(ℓ, β) (-1)^{a b ∏ ℓ} (-1)^{δ_a a} (-1)^{δ_b b}`. -/
theorem innerAmp_eq (lv : Fin t → Bool) (β : CatalystSplitting.Reg (t + 2) → Bool) (a b : Bool) :
    siteAmp (Kernels.inner_hk t) (zIn a b) (vIn lv) β =
      siteCoef (Kernels.inner_hk t) (vIn lv) β *
        phase (pairExp (decide (∀ q, lv q = true)) (innerShift lv β 0) (innerShift lv β 1) a b) := by
  rw [siteAmp_eq]
  have hg : decide (∀ i, xor (zIn a b i) (vIn lv i) = true) = (decide (∀ q, lv q = true) && a && b) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp [zIn, vIn]
    tauto
  have hf : (∏ S, phase (Kernels.kappaOneParity (Kernels.inner_hk t) (vIn lv) β S &&
      CatalystSplitting.parity (zIn a b) S.1)) =
      phase (innerShift lv β 0 && a) * phase (innerShift lv β 1 && b) := by
    have e (S : CatalystSplitting.Subsets (t + 2)) :
        phase (Kernels.kappaOneParity (Kernels.inner_hk t) (vIn lv) β S &&
          CatalystSplitting.parity (zIn a b) S.1) =
        ∏ i ∈ S.1, phase (Kernels.kappaOneParity (Kernels.inner_hk t) (vIn lv) β S && zIn a b i) := by
      rw [Bool.and_comm, Popout.phase_parity_and]
      exact Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    simp only [e]
    rw [Kernels.prod_subsets_phase, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [zIn, innerShift, phase, Fin.succ_zero_eq_one]
  rw [hg, hf, pairExp, Manuscript.phase_xor, Manuscript.phase_xor]
  ring

end Inner

/-! ## The outer catalyst `κ_2` together with its inner catalysts -/

section KappaTwoGroup

variable {k : ℕ} (hk : 1 ≤ k)

/-- The parity `Σ_r f_r (mod 2)` of a finite family of bits. -/
def bsum {ι : Type*} [Fintype ι] (f : ι → Bool) : Bool := Nat.bodd (∑ r, (f r).toNat)

theorem prod_phase_and {ι : Type*} [Fintype ι] (f : ι → Bool) (c : Bool) :
    ∏ r, phase (f r && c) = phase (bsum f && c) := by
  cases c
  · simp [phase]
  · simp only [Bool.and_true, bsum]
    exact (Kernels.phase_bodd_toNat _ _).symm

theorem prod_pairExp {ι : Type*} [Fintype ι] (hb δa δb : ι → Bool) (a b : Bool) :
    ∏ r, phase (pairExp (hb r) (δa r) (δb r) a b) =
      phase (pairExp (bsum hb) (bsum δa) (bsum δb) a b) := by
  have e (h d e : Bool) : phase (pairExp h d e a b) =
      phase (h && (a && b)) * phase (d && a) * phase (e && b) := by
    simp only [pairExp, Manuscript.phase_xor, Bool.and_assoc]
    ring
  simp only [e, Finset.prod_mul_distrib, prod_phase_and]

variable (n : CatalystSplitting.Subsets k → ℕ) (tt : ∀ S, Fin (n S) → ℕ)
  (lv : ∀ S r, Fin (tt S r) → Bool)
  (βin : ∀ (x : TauIdxK k) (r : Fin (n x.1)), CatalystSplitting.Reg (tt x.1 r + 2) → Bool)

/-- The amplitude of all inner catalysts of `κ_2` at the Bell-basis values
`c` of the swap pairs (one catalyst per pair `τ` and factor `r` of `h'_S`). -/
noncomputable def innerProd (c : CatalystSplitting.Reg k → Bool) : ℂ :=
  ∏ x : TauIdxK k, ∏ r : Fin (n x.1),
    siteAmp (Kernels.inner_hk _) (zIn (c (tj1 x)) (c (tj2 x))) (vIn (lv x.1 r)) (βin x r)

/-- The product of the coefficients of the inner catalysts. -/
noncomputable def innerCoef : ℂ :=
  ∏ x : TauIdxK k, ∏ r : Fin (n x.1), siteCoef (Kernels.inner_hk _) (vIn (lv x.1 r)) (βin x r)

/-- `h'_S = Σ_r b_r` (mod 2). -/
def hShift (S : CatalystSplitting.Subsets k) : Bool := bsum fun r : Fin (n S) => decide (∀ q, lv S r q = true)

/-- `δ_{a,τ} = Σ_r δ_{a,τ,r}` and `δ_{b,τ}`: the inner `Z`-shifts on `a_τ`, `b_τ`. -/
def δaT (x : TauIdxK k) : Bool := bsum fun r : Fin (n x.1) => innerShift (lv x.1 r) (βin x r) 0

def δbT (x : TauIdxK k) : Bool := bsum fun r : Fin (n x.1) => innerShift (lv x.1 r) (βin x r) 1

theorem famExp_eq_prod (c : CatalystSplitting.Reg k → Bool) (hb δa δb : TauIdxK k → Bool) :
    phase (famExp tj1 tj2 hb δa δb (tauList k) c) =
      ∏ x : TauIdxK k, phase (pairExp (hb x) (δa x) (δb x) (c (tj1 x)) (c (tj2 x))) := by
  rw [famExp, phase_foldr_xor, Finset.prod_map_toList]

/-- The inner catalysts act on the Bell-basis values of `κ_2` as the
diagonal `(-1)^{Σ_τ (h'_S a b ⊕ δ_a a ⊕ δ_b b)}`, times a coefficient. -/
theorem innerProd_eq (c : CatalystSplitting.Reg k → Bool) :
    innerProd n tt lv βin c = innerCoef n tt lv βin *
      phase (famExp tj1 tj2 (fun x => hShift n tt lv x.1) (δaT n tt lv βin) (δbT n tt lv βin)
        (tauList k) c) := by
  rw [famExp_eq_prod, innerProd, innerCoef, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [innerAmp_eq, Finset.prod_mul_distrib, prod_pairExp]
  rfl

/-- The amplitude of the outer catalyst `κ_2` of a gate of `D_2` with its inner
catalysts: the prepared swaps `A^{p(z)}`, `∏ U_Bell`, the inner catalysts
(as the diagonal `innerProd` of the Bell-basis values), `∏ U_Bell^†`, and the
fixed readout `R_B` at `β`. -/
noncomputable def grpAmp (z : Fin k → Bool) (β : CatalystSplitting.Reg k → Bool) : ℂ :=
  (Popout.cat0 hk).RB (run (bellInvL tj1 tj2 tj_ne (tauList k))
    (diagOp (innerProd n tt lv βin) (run (bellL tj1 tj2 tj_ne (tauList k))
      (Circuit.relabel (prepPerm hk z) (CatalystSplitting.kappa k))))) β

/-- **`κ_2` with its inner catalysts** (`sec:stage2`, GM-3, GM-4, GM-7): if
the inner factors realize the shift, `h'_S = p_S(s)` (`hPrime_parity`), the
group returns the gate `(-1)^{∏ (z_i ⊕ s_i)}` of `D_2` on the prepared bits
shifted by `s`, with the frame `∏_S (-1)^{q_{0,S}(β'') p_S(z ⊕ s)}` on the
flipped outcome `β''`, and a coefficient depending only on the literals and
the outcomes. -/
theorem grpAmp_eq (z s : Fin k → Bool)
    (hs : ∀ S, hShift n tt lv S = CatalystSplitting.parity s S.1) (β : CatalystSplitting.Reg k → Bool) :
    grpAmp hk n tt lv βin z β =
      innerCoef n tt lv βin *
        (Kernels.rbSign (Popout.cat0 hk) ⟨tauMask (δaT n tt lv βin), tauMask (δbT n tt lv βin)⟩ β *
          ((∏ S, phase ((Popout.catReg hk S).q0 (fun j => Kernels.flipRB (Popout.cat0 hk)
              ⟨tauMask (δaT n tt lv βin), tauMask (δbT n tt lv βin)⟩ β (S, j)) &&
              CatalystSplitting.parity (fun i => xor (z i) (s i)) S.1)) *
            phase (decide (∀ i, xor (z i) (s i) = true)) *
            (Popout.cat0 hk).RB (CatalystSplitting.kappa k)
              (Kernels.flipRB (Popout.cat0 hk)
                ⟨tauMask (δaT n tt lv βin), tauMask (δbT n tt lv βin)⟩ β))) := by
  have e : diagOp (innerProd n tt lv βin) = fun ψ => innerCoef n tt lv βin •
      phaseOp (famExp tj1 tj2 (fun x => hShift n tt lv x.1) (δaT n tt lv βin) (δbT n tt lv βin)
        (tauList k)) ψ := by
    funext ψ c
    simp only [diagOp, innerProd_eq, phaseOp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [grpAmp, e, Manuscript.run_smul, Popout.RB_smul, Pi.smul_apply, smul_eq_mul,
    kappaTwo_amp hk z s _ hs]

end KappaTwoGroup

/-! ## Diagonals read at the projected values (G1) -/

section Fixed

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Fixed reads (G1).** Before a Hadamard layer `H_s` evaluated at `Z`, a
diagonal may read every wire outside `s` at its final value `Z`: the kernel
`⟨Z|H_s|x⟩` vanishes unless `x = Z` off `s`. (In the branch of a pair this fixes
the records `κ_1`, `W_1^{pre}` read by `recPhase`, and the Bell labels read by
`D_orig`, to the transcript.) -/
theorem boundary_diag_congr (s : W → Bool) (c c' : (W → Bool) → ℂ) (Z : W → Bool)
    (h : ∀ x, (∀ w, s w = false → x w = Z w) → c x = c' x) (X : Ket W) :
    run [TerminalChain.boundary s] (diagOp c X) Z = run [TerminalChain.boundary s] (diagOp c' X) Z := by
  rw [boundary_sweep, boundary_sweep]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∀ w, s w = false → x w = Z w
  · simp only [diagOp, h x hx]
  · rw [hKernel_eq]
    simp [hx]

end Fixed

end Pair.Sites

namespace Pair

/-! ## The frame polynomials of `κ_2` (`PairData.xsh`, `PairData.zsh`, `PairData.m2`) -/

namespace PairData

open Circuit Bank Slots SwitchedReadout Sites

variable (P : PairData)

/-- `xsh` is the label `tauMask` of the swap-pair family `δ_a`. -/
theorem eval_xsh (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (j : ZMod (2 ^ P.k2 i))
    (y : PairWire P → Bool) :
    eval (P.xsh i S j) y = tauMask (fun x : TauIdxK (P.k2 i) => eval (P.δa ⟨i, x.1, x.2⟩) y) (S, j) := by
  apply bZ_inj
  rw [xsh, bZ_eval_sum, List.map_map, Finset.sum_map_toList, tauMask, bZ_bodd,
    Finset.natCast_card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Function.comp_apply]
  by_cases hc : (τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j)
  · simp only [hc, true_and, ite_true]
    cases eval (P.δa ⟨i, S, τ⟩) y <;> rfl
  · simp [hc]

/-- `zsh` is the label `tauMask` of the swap-pair family `δ_b`. -/
theorem eval_zsh (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (j : ZMod (2 ^ P.k2 i))
    (y : PairWire P → Bool) :
    eval (P.zsh i S j) y = tauMask (fun x : TauIdxK (P.k2 i) => eval (P.δb ⟨i, x.1, x.2⟩) y) (S, j) := by
  apply bZ_inj
  rw [zsh, bZ_eval_sum, List.map_map, Finset.sum_map_toList, tauMask, bZ_bodd,
    Finset.natCast_card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Function.comp_apply]
  by_cases hc : (τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j)
  · simp only [hc, true_and, ite_true]
    cases eval (P.δb ⟨i, S, τ⟩) y <;> rfl
  · simp [hc]

/-- The inner Pauli of the outer catalyst `κ_2` of the monomial `i` of `D_2`,
read on a wire assignment: `X^{xsh} Z^{zsh}`. -/
noncomputable def innerFrame (i : P.T2) (y : PairWire P → Bool) : Frame (CatalystSplitting.Reg (P.k2 i)) :=
  ⟨tauMask fun x : TauIdxK (P.k2 i) => eval (P.δa ⟨i, x.1, x.2⟩) y,
    tauMask fun x : TauIdxK (P.k2 i) => eval (P.δb ⟨i, x.1, x.2⟩) y⟩

/-- **`m_2` is the readout kernel on the flipped outcome** (`sec:stage2`(d)):
`m_{2,S} = q_{0,S}(β'')`, `β'' = flipRB β` the outcome of `κ_2` with the inner
Pauli pushed into `R_B` (`Kernels.pauli_into_RB`). -/
theorem eval_m2 (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (y : PairWire P → Bool) :
    eval (P.m2 i S) y = (P.catK2 i S).q0 (fun j => Kernels.flipRB (Popout.cat0 (P.k2_pos i))
      (P.innerFrame i y) (fun w => y (.outer2 i w)) (S, j)) := by
  apply bZ_inj
  rw [m2, bZ_eval_sum, List.map_map, SwitchedReadout.Register.q0, bZ_qEdges,
    SwitchedReadout.Register.matchEdges, Finset.sum_image (fun u _ v _ h => congrArg Prod.fst h),
    evens, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : Popout.oddBit (P.k2_pos i) u = false := (Finset.mem_filter.1 hu).2
  have h1 : (Popout.catReg (P.k2_pos i) S).odd u = false := hu'
  have h2 : (Popout.catReg (P.k2_pos i) S).odd ((P.catK2 i S).B u) = true := by
    rw [(P.catK2 i S).B_odd]
    simp [show (P.catK2 i S).odd u = false from hu']
  have hBB : (P.catK2 i S).B ((P.catK2 i S).B u) = u := (P.catK2 i S).B_invol u
  simp only [Function.comp_apply, eval_mul, bZ_and, eval_add, eval_lit, bZ_xor, Kernels.flipRB,
    Popout.combined, Popout.blockPerm_apply]
  have hB : (Popout.catReg (P.k2_pos i) S).B = (P.catK2 i S).B := rfl
  rw [hB, h1, h2, hBB]
  simp only [Bool.false_eq_true, ite_false, ite_true, innerFrame, eval_xsh, eval_zsh, k2coord, bZ_xor]
  ring

/-- The literal values of the factor of an inner catalyst, read on their wires
(records after their Hadamards, labels on single wires). -/
noncomputable def litVals (x : P.InnerIdx) (y : PairWire P → Bool) : Fin (P.tOf x) → Bool :=
  fun q => y ((P.litOf x).slots q).wire

omit P in
theorem parity_vIn {t : ℕ} (lv : Fin t → Bool) (S : Finset (Fin (t + 2))) :
    CatalystSplitting.parity (vIn lv) S =
      CatalystSplitting.parity lv (Finset.univ.filter fun q : Fin t => q.succ.succ ∈ S) := by
  apply bZ_inj
  rw [bZ_cparity, bZ_cparity, Finset.sum_filter]
  have e : ∑ p ∈ S, bZ (vIn lv p) = ∑ p, if p ∈ S then bZ (vIn lv p) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [vIn, bZ]

/-- `mIn` is the singlet parity of the inner catalyst (`Kernels.kappaOneParity`)
with the label bits `vIn` of its literals. -/
theorem eval_mIn (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2))
    (y : PairWire P → Bool) :
    eval (P.mIn x Sin) y = Kernels.kappaOneParity (Kernels.inner_hk (P.tOf x))
      (vIn (P.litVals x y)) (fun w => y (P.kinWire x w)) Sin := by
  rw [mIn, eval_add, eval_mul, eval_q0R, eval_dqR, eval_parityPoly, Kernels.kappaOneParity,
    parity_vIn]
  have e : ∀ l : List (Fin (P.litOf x).t),
      Junction.parity ((l.map fun q => ((P.litOf x).slots q).wire).map y) =
        Junction.parity (l.map (P.litVals x y)) := fun l => by
    rw [List.map_map]; rfl
  erw [e (P.litPos x Sin), litPos, parity_toList]
  rfl

/-! ### The data of the `κ_2` group of a monomial of `D_2` -/

/-- The number of factors of `h'_S`. -/
noncomputable abbrev grpN (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) : ℕ :=
  (P.hPrime i S).length

/-- The number of literals of a factor of `h'_S`. -/
noncomputable abbrev grpT (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) (r : Fin (P.grpN i S)) :
    ℕ := ((P.hPrime i S).get r).t

/-- The literal values of the factors of `h'_S`, read on a wire assignment. -/
noncomputable def grpLv (i : P.T2) (y : PairWire P → Bool) (S : CatalystSplitting.Subsets (P.k2 i))
    (r : Fin (P.grpN i S)) : Fin (P.grpT i S r) → Bool :=
  fun q => y (((P.hPrime i S).get r).slots q).wire

/-- The outcomes of the inner catalysts of the monomial `i` of `D_2`. -/
def grpβ (i : P.T2) (y : PairWire P → Bool) (x : TauIdxK (P.k2 i)) (r : Fin (P.grpN i x.1)) :
    CatalystSplitting.Reg (P.grpT i x.1 r + 2) → Bool :=
  fun w => y (.inner i x.1 x.2 r w)

theorem bZ_bsum {ι : Type*} [Fintype ι] (f : ι → Bool) : bZ (bsum f) = ∑ r, bZ (f r) := by
  rw [bsum, bZ_bodd]; push_cast; rfl

theorem bZ_posShift {n : ℕ} (m : CatalystSplitting.Subsets n → Bool) (j : Fin n) :
    bZ (Kernels.posShift m j) =
      ∑ Sin ∈ Finset.univ.filter (fun Sin : CatalystSplitting.Subsets n => j ∈ Sin.1), bZ (m Sin) := by
  rw [Kernels.posShift, bZ_bodd, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun Sin _ => ?_
  by_cases h : j ∈ Sin.1 <;> simp [h, bZ]

theorem eval_posShiftPoly (x : P.InnerIdx) (n : Fin (P.tOf x + 2)) (y : PairWire P → Bool) :
    eval (P.posShiftPoly x n) y = innerShift (P.litVals x y) (fun w => y (P.kinWire x w)) n := by
  apply bZ_inj
  rw [posShiftPoly, bZ_eval_sum, List.map_map, Finset.sum_map_toList, innerShift, bZ_posShift]
  refine Finset.sum_congr rfl fun Sin _ => ?_
  rw [Function.comp_apply, eval_mIn]

/-- `δ_a` of `PairData` is the inner `Z`-shift `δaT` of the group kernel. -/
theorem eval_δa (i : P.T2) (y : PairWire P → Bool) (x : TauIdxK (P.k2 i)) :
    eval (P.δa ⟨i, x.1, x.2⟩) y = δaT (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y) x := by
  apply bZ_inj
  rw [δa, bZ_eval_sum, List.map_map, Finset.sum_map_toList, δaT, bZ_bsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.comp_apply, eval_posShiftPoly]
  rfl

/-- `δ_b` of `PairData` is the inner `Z`-shift `δbT` of the group kernel. -/
theorem eval_δb (i : P.T2) (y : PairWire P → Bool) (x : TauIdxK (P.k2 i)) :
    eval (P.δb ⟨i, x.1, x.2⟩) y = δbT (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y) x := by
  apply bZ_inj
  rw [δb, bZ_eval_sum, List.map_map, Finset.sum_map_toList, δbT, bZ_bsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.comp_apply, eval_posShiftPoly]
  rfl

/-- The inner Pauli of `PairData` is the frame of the group kernel. -/
theorem innerFrame_eq (i : P.T2) (y : PairWire P → Bool) :
    P.innerFrame i y = ⟨tauMask (δaT (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y)),
      tauMask (δbT (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y))⟩ := by
  simp only [innerFrame, eval_δa, eval_δb]

/-- The factors of `h'_S` realize the shift (`hPrime_parity`), in the form
needed by `grpAmp_eq`. -/
theorem hShift_eq (i : P.T2) (y : PairWire P → Bool) (S : CatalystSplitting.Subsets (P.k2 i)) :
    hShift (P.grpN i) (P.grpT i) (P.grpLv i y) S = CatalystSplitting.parity (P.shift2 i y) S.1 := by
  rw [← P.hPrime_parity i S y]
  apply bZ_inj
  rw [hShift, bZ_bsum, bZ_parity, List.map_map, ← Fin.sum_univ_fun_getElem]
  rfl

/-- The coefficient of the `κ_2` group of the monomial `i` of `D_2`, read on the
transcript `y` (it never reads the output work wires). -/
noncomputable def grpCoef (i : P.T2) (y : PairWire P → Bool) : ℂ :=
  innerCoef (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y) *
    (Kernels.rbSign (Popout.cat0 (P.k2_pos i)) (P.innerFrame i y) (fun w => y (.outer2 i w)) *
      ((∏ S, phase (eval (P.m2 i S) y && CatalystSplitting.parity (P.shift2 i y) S.1)) *
        (Popout.cat0 (P.k2_pos i)).RB (CatalystSplitting.kappa (P.k2 i))
          (Kernels.flipRB (Popout.cat0 (P.k2_pos i)) (P.innerFrame i y) (fun w => y (.outer2 i w)))))

/-- **The `κ_2` group of a monomial of `D_2`** (GM-3, GM-4, GM-7), with the
data of `PairData`: on the prepared values `z` (the output work wires
`W_1^{post}`, `W_2`), the group returns the gate `(-1)^{∏_p (z_p ⊕ s_p)}` with the
shifts `s = shift2` (`β_1 ⊕ e ⊕ m_1^{(W_1)}` on `Y_1`, `α_2` on `Y_2`) and the
frame `∏_S (-1)^{m_{2,S} p_S(z)}`, times `grpCoef`. -/
theorem grpAmp_pair (i : P.T2) (y : PairWire P → Bool) (z : Fin (P.k2 i) → Bool) :
    grpAmp (P.k2_pos i) (P.grpN i) (P.grpT i) (P.grpLv i y) (P.grpβ i y) z
        (fun w => y (.outer2 i w)) =
      P.grpCoef i y * phase (decide (∀ p, xor (z p) (P.shift2 i y p) = true)) *
        ∏ S, phase (eval (P.m2 i S) y && CatalystSplitting.parity z S.1) := by
  rw [grpAmp_eq (P.k2_pos i) _ _ _ _ z (P.shift2 i y) (P.hShift_eq i y), ← P.innerFrame_eq i y]
  have hm (S : CatalystSplitting.Subsets (P.k2 i)) :
      (Popout.catReg (P.k2_pos i) S).q0 (fun j => Kernels.flipRB (Popout.cat0 (P.k2_pos i))
        (P.innerFrame i y) (fun w => y (.outer2 i w)) (S, j)) = eval (P.m2 i S) y :=
    (P.eval_m2 i S y).symm
  simp only [hm, Popout.parity_xor, Bool.and_xor_distrib_left, Manuscript.phase_xor,
    Finset.prod_mul_distrib, grpCoef]
  ring

/-- **The `κ_1` site of a monomial of `D_1`** (GM-5), with the data of
`PairData`: prepared values `z` (on `W_0`, `W_1^{pre}`), labels `v_p` the value
of `labelVal1` (`v_0 = α_0 ⊕ a_in` on `Y_0`, `α_1` on `Y_1`). When the label
wires `labelLit1` carry the labels (on `Y_0` this is the label-target support
`w_lab = v_0`, K10), the frame is `∏_T (-1)^{m_{1,T} p_T(z)}` with `m1` of
`PairData`. -/
theorem kappaOne_pair (i : P.T1) (y : PairWire P → Bool) (σ : P.Prev → Bool)
    (hlab : ∀ p, y (P.labelLit1 i p) = eval (P.labelVal1 i p) (Sum.elim y σ))
    (z : Fin (P.k1 i) → Bool) :
    siteAmp (P.k1_pos i) z (fun p => eval (P.labelVal1 i p) (Sum.elim y σ))
        (fun w => y (.outer1 i w)) =
      siteCoef (P.k1_pos i) (fun p => eval (P.labelVal1 i p) (Sum.elim y σ))
          (fun w => y (.outer1 i w)) *
        phase (decide (∀ p, xor (z p) (eval (P.labelVal1 i p) (Sum.elim y σ)) = true)) *
        ∏ T, phase (eval (P.m1 i T) y && CatalystSplitting.parity z T.1) := by
  rw [siteAmp_eq]
  have hv : (fun p => eval (P.labelVal1 i p) (Sum.elim y σ)) = fun p => y (P.labelLit1 i p) :=
    funext fun p => (hlab p).symm
  simp only [P.eval_m1, ← hv]

end PairData

end Pair

end DepthReduction.Manuscript
