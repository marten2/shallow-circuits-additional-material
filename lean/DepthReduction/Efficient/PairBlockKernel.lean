module

public import DepthReduction.Efficient.TrackC2BlockSpec
public import DepthReduction.Efficient.UnswitchedBridge
public import DepthReduction.Efficient.FamilyCircuitUtils
public import DepthReduction.Efficient.CliffordLinkState

/-! # Track C2 Pair Block quantum-circuit contraction kernel

Constructs the exact Clifford circuits, Pauli tables, wire-split equivalences,
polynomial-evaluation bridges, and exact quantum contraction theorem for a single
Track C2 Pair Block `B : TrackC2.PairBlock Y` merging two consecutive degree-≤-8
`RichStep Y` steps `B.st0, B.st1`:

1. `pairCPre`, `pairCPre_clifford`, `pairPrepKet`: post-factory Clifford circuit
   (`uBell` on left/right catalysts, `cKappa` + `CNOT` copy on left catalysts,
   `prepLink B.st0.boundary` + `H` + `CNOT` copy on `InPre → InPreCopy`,
   `prepChoi B.st1.boundary` on `OuterChoi`, `probeBankPrep` + `Scatter` from `Cat_R` to `Probes`)
   followed by the 1-T-clock cubic switch `B.pairSwitchPoly`.
2. `pairBefore`, `pairBefore_clifford`: pre-bank Clifford circuit (`cKappaInv ⊗ H` on
   `Cat_L ⊕ Copy_L`, `H ⊗ H` on `InPre ⊕ InPreCopy`, `Scatter` + `H(PortOut)` + `bellMeasure`
   on both halves), never touching `B.embOutPost`.
3. `pairBoundaryCore`, `pairBoundary`, `pairBoundaryCoreTable`, `pairBoundaryTable`, and
   `FixedOn` lemmas on all untouched wires.
4. `PairRest`, `pairCoreSplit`, `embOutPost` independence lemmas, and `eval_pairBankPoly_eq`.
5. `pairScalar` and `pairBlock_contract`: exact single-block contraction identity.
-/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.PairKernel

open Circuit NativeBank PolyAlg FamilyCirc UnswitchedBridge
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel map_clifford scatter_clifford)
open CliffordLink (PauliTable pauliXZ pauliX pauliZ bitDot charY phase_bitDot
  charY_comm charY_xor_left charY_xor_right charY_zero_left charY_zero_right charY_self_mul
  bitDot_comm bitDot_xor_left bitDot_xor_right bitDot_zero_left bitDot_zero_right
  pauliXZ_comp pauliXZ_zero
  lin lin_xor lin_zero lin_id lin_zeroMat bitDot_single_left bitDot_zero_left
  allHLayer allHLayer_clifford allHLayer_basis allHLayer_action allHLayer_vacuum
  cnotCopyLayer cnotCopyLayer_clifford cnotCopyLayer_action
  prepChoi prepChoi_clifford prepChoi_state
  prepLink prepLink_clifford prepLink_state
  bellMeasure bellMeasure_clifford bellMeasure_action
  probeBankPrep probeBankPrep_clifford probeBankSource probeBankCCZPoly probe4Exponent
  probeBank_circuit_exact diagOp diagOnPre clifford_hop_exact clifford_teleport_exact signFn)
open Pairing.RoundLayout (ChoiBits ParallelChoi parallelChoiState resourceKet)
open Catalyst Encoding SignResource
open UnswitchedCatalyst (uBell uBell_clifford cKappa cKappa_clifford cKappaInv cKappaInv_clifford
  cKappaZX cKappaZZ cKappaXX cKappaXZ matchingPairs transpositionPairs pairQuad q0 qA diagQA)

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

/-! ## 0. Elementary circuit, basis-extensionality, and parallel-family helpers -/

section Helpers

private theorem phase_inj_k {u v : Bool} (h : Slots.phase u = Slots.phase v) : u = v := by
  cases u <;> cases v <;> first | rfl | (simp [Slots.phase] at h; norm_num at h)

private theorem phase_xor_k (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_sq_k (u : Bool) : Slots.phase u * Slots.phase u = 1 := by
  cases u <;> norm_num [Slots.phase]

private theorem phase_foldr_xor_k {α : Type*} (ls : List α) (f : α → Bool) :
    Slots.phase (ls.foldr (fun x acc => xor (f x) acc) false) =
      (ls.map fun x => Slots.phase (f x)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons a ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor_k, ih]

private theorem ket_eq_sum_basis_k {X : Type} [Fintype X] [DecidableEq X] (ψ : Ket X) :
    ψ = ∑ x : X → Bool, ψ x • basis x := by
  funext z
  simp [basis, Finset.sum_apply, mul_ite]

private theorem run_eq_of_basis {X : Type} [Fintype X] [DecidableEq X]
    (p q : Program X) (h : ∀ x : X → Bool, run p (basis x) = run q (basis x)) (ψ : Ket X) :
    run p ψ = run q ψ := by
  conv_lhs => rw [ket_eq_sum_basis_k ψ, ← linearRun_apply, map_sum]
  conv_rhs => rw [ket_eq_sum_basis_k ψ, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply, h x]

private theorem nativeBank_action_eq_diagOp {X : Type} (p : Bank.Poly X) (ψ : Ket X) :
    NativeBank.action p ψ = diagOp (Bank.eval p) ψ := rfl

private theorem nativeBank_action_append {X : Type} (p q : Bank.Poly X) (ψ : Ket X) :
    NativeBank.action (p ++ q) ψ = NativeBank.action p (NativeBank.action q ψ) := by
  funext x
  simp only [NativeBank.action, Bank.eval_add, phase_xor_k]
  ring

private theorem diagOp_comm {X : Type} (f g : (X → Bool) → Bool) (ψ : Ket X) :
    diagOp f (diagOp g ψ) = diagOp g (diagOp f ψ) := by
  funext x
  simp only [diagOp]
  ring

private theorem diagOp_comp {X : Type} (f g : (X → Bool) → Bool) (ψ : Ket X) :
    diagOp f (diagOp g ψ) = diagOp (fun x => xor (f x) (g x)) ψ := by
  funext x
  simp only [diagOp, phase_xor_k]
  ring

private theorem relabel_basis_k {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  funext y
  have hiff : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h; funext b; simpa [Function.comp_apply] using congrFun h (e.symm b)
    · intro h; funext a; simpa [Function.comp_apply] using congrFun h (e a)
  by_cases h : y = x ∘ e.symm
  · simp only [relabel, basis, ite_eq_left (hiff.mpr h), ite_eq_left h]
  · simp only [relabel, basis, ite_eq_right (mt hiff.mp h), ite_eq_right h]

private theorem liftProgram_run_basis {A Rest W : Type}
    [DecidableEq A] [DecidableEq Rest] [Fintype Rest] [DecidableEq W]
    (e : A ⊕ Rest ≃ W) (p : Program A) (x y : W → Bool) :
    run (liftProgram e p) (basis x) y =
      if y ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr then
        run p (basis (x ∘ e ∘ Sum.inl)) (y ∘ e ∘ Sum.inl)
      else 0 := by
  rw [liftProgram_run_slice]
  have hslice : Spectator.slice (relabel e.symm (basis x)) (y ∘ e ∘ Sum.inr) =
      if y ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr then basis (x ∘ e ∘ Sum.inl) else 0 := by
    funext a
    have hiff : Sum.elim a (y ∘ e ∘ Sum.inr) ∘ e.symm = x ↔
        a = x ∘ e ∘ Sum.inl ∧ y ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr := by
      constructor
      · intro h
        refine ⟨funext fun a' => ?_, funext fun r' => ?_⟩
        · simpa [Function.comp_apply] using congrFun h (e (.inl a'))
        · simpa [Function.comp_apply] using congrFun h (e (.inr r'))
      · rintro ⟨ha, hr⟩
        funext w
        cases hw : e.symm w with
        | inl a' =>
          have he : w = e (.inl a') := by rw [← hw, Equiv.apply_symm_apply]
          simpa [he, Function.comp_apply] using congrFun ha a'
        | inr r' =>
          have he : w = e (.inr r') := by rw [← hw, Equiv.apply_symm_apply]
          simpa [he, Function.comp_apply] using congrFun hr r'
    by_cases hr : y ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr
    · by_cases ha : a = x ∘ e ∘ Sum.inl
      · simp only [Spectator.slice, relabel, basis, ite_eq_left (hiff.mpr ⟨ha, hr⟩),
          ite_eq_left hr, ite_eq_left ha]
      · simp only [Spectator.slice, relabel, basis, ite_eq_right (mt hiff.mp (fun h => ha h.1)),
          ite_eq_left hr, ite_eq_right ha]
    · simp only [Spectator.slice, relabel, basis, ite_eq_right (mt hiff.mp (fun h => hr h.2)),
        ite_eq_right hr, Pi.zero_apply]
  rw [hslice]
  by_cases hr : y ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr
  · simp [hr]
  · simp only [hr, ite_false]
    rw [← linearRun_apply, map_zero]
    rfl

private theorem liftProgram_comp_basis
    {A₁ R₁ A₂ R₂ W : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype R₁] [DecidableEq R₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype R₂] [DecidableEq R₂]
    [Fintype W] [DecidableEq W]
    (e₁ : A₁ ⊕ R₁ ≃ W) (e₂ : A₂ ⊕ R₂ ≃ W)
    (hdisj : ∀ a₁ a₂, e₁ (.inl a₁) ≠ e₂ (.inl a₂))
    (p₁ : Program A₁) (p₂ : Program A₂) (x y : W → Bool) :
    run (liftProgram e₁ p₁) (run (liftProgram e₂ p₂) (basis x)) y =
      if ∀ w : W, (∀ a₁, w ≠ e₁ (.inl a₁)) → (∀ a₂, w ≠ e₂ (.inl a₂)) → y w = x w then
        run p₁ (basis (x ∘ e₁ ∘ Sum.inl)) (y ∘ e₁ ∘ Sum.inl) *
          run p₂ (basis (x ∘ e₂ ∘ Sum.inl)) (y ∘ e₂ ∘ Sum.inl)
      else 0 := by
  have hlin : run (liftProgram e₁ p₁) (run (liftProgram e₂ p₂) (basis x)) y =
      ∑ z : W → Bool,
        run (liftProgram e₂ p₂) (basis x) z * run (liftProgram e₁ p₁) (basis z) y := by
    conv_lhs =>
      rw [ket_eq_sum_basis_k (run (liftProgram e₂ p₂) (basis x)), ← linearRun_apply, map_sum]
    simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  simp_rw [liftProgram_run_basis]
  let zMid : W → Bool := fun w =>
    match e₂.symm w with
    | .inl _ => y w
    | .inr _ => x w
  have hzMid_e1_inl : zMid ∘ e₁ ∘ Sum.inl = x ∘ e₁ ∘ Sum.inl := by
    funext a₁
    dsimp only [zMid, Function.comp_apply]
    cases h : e₂.symm (e₁ (.inl a₁)) with
    | inl a₂ =>
      exfalso
      exact hdisj a₁ a₂ (by rw [← Equiv.apply_symm_apply e₂ (e₁ (.inl a₁)), h])
    | inr r₂ => rfl
  have hzMid_e2_inl : zMid ∘ e₂ ∘ Sum.inl = y ∘ e₂ ∘ Sum.inl := by
    funext a₂
    simp [zMid, Function.comp_apply]
  have hzMid_e2_inr : zMid ∘ e₂ ∘ Sum.inr = x ∘ e₂ ∘ Sum.inr := by
    funext r₂
    simp [zMid, Function.comp_apply]
  by_cases hcond : ∀ w : W, (∀ a₁, w ≠ e₁ (.inl a₁)) → (∀ a₂, w ≠ e₂ (.inl a₂)) → y w = x w
  · rw [ite_eq_left hcond]
    have hzMid_e1_inr : y ∘ e₁ ∘ Sum.inr = zMid ∘ e₁ ∘ Sum.inr := by
      funext r₁
      dsimp only [zMid, Function.comp_apply]
      cases h : e₂.symm (e₁ (.inr r₁)) with
      | inl a₂ => rfl
      | inr r₂ =>
        apply hcond (e₁ (.inr r₁))
        · intro a₁ heq
          have := e₁.injective heq
          cases this
        · intro a₂ heq
          have := congrArg e₂.symm heq
          rw [h, Equiv.symm_apply_apply] at this
          cases this
    rw [Finset.sum_eq_single zMid]
    · rw [ite_eq_left hzMid_e2_inr, ite_eq_left hzMid_e1_inr, hzMid_e1_inl, hzMid_e2_inl, mul_comm]
    · intro z _ hzne
      by_cases h2 : z ∘ e₂ ∘ Sum.inr = x ∘ e₂ ∘ Sum.inr
      · by_cases h1 : y ∘ e₁ ∘ Sum.inr = z ∘ e₁ ∘ Sum.inr
        · exfalso
          apply hzne
          funext w
          dsimp only [zMid]
          cases hw2 : e₂.symm w with
          | inl a₂ =>
            cases hw1 : e₁.symm w with
            | inl a₁ =>
              exfalso
              exact hdisj a₁ a₂ (by
                have hA : e₁ (.inl a₁) = w := by rw [← hw1, Equiv.apply_symm_apply]
                have hB : e₂ (.inl a₂) = w := by rw [← hw2, Equiv.apply_symm_apply]
                exact hA.trans hB.symm)
            | inr r₁ =>
              have hw : w = e₁ (.inr r₁) := by rw [← hw1, Equiv.apply_symm_apply]
              simpa [hw, Function.comp_apply] using (congrFun h1 r₁).symm
          | inr r₂ =>
            have hw : w = e₂ (.inr r₂) := by rw [← hw2, Equiv.apply_symm_apply]
            simpa [hw, Function.comp_apply] using congrFun h2 r₂
        · simp [h1]
      · simp [h2]
    · simp
  · rw [ite_eq_right hcond]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h2 : z ∘ e₂ ∘ Sum.inr = x ∘ e₂ ∘ Sum.inr
    · by_cases h1 : y ∘ e₁ ∘ Sum.inr = z ∘ e₁ ∘ Sum.inr
      · exfalso
        apply hcond
        intro w hw1 hw2
        cases he1 : e₁.symm w with
        | inl a₁ =>
          exfalso; exact hw1 a₁ (by rw [← he1, Equiv.apply_symm_apply])
        | inr r₁ =>
          cases he2 : e₂.symm w with
          | inl a₂ =>
            exfalso; exact hw2 a₂ (by rw [← he2, Equiv.apply_symm_apply])
          | inr r₂ =>
            have hA : w = e₁ (.inr r₁) := by rw [← he1, Equiv.apply_symm_apply]
            have hB : w = e₂ (.inr r₂) := by rw [← he2, Equiv.apply_symm_apply]
            have hyz : y w = z w := by simpa [hA, Function.comp_apply] using congrFun h1 r₁
            have hzx : z w = x w := by simpa [hB, Function.comp_apply] using congrFun h2 r₂
            exact hyz.trans hzx
      · simp [h1]
    · simp [h2]

/-- Two lifted programs with disjoint active wire sets commute on every ket. -/
private theorem liftProgram_comm_of_disjoint
    {A₁ R₁ A₂ R₂ W : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype R₁] [DecidableEq R₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype R₂] [DecidableEq R₂]
    [Fintype W] [DecidableEq W]
    (e₁ : A₁ ⊕ R₁ ≃ W) (e₂ : A₂ ⊕ R₂ ≃ W)
    (hdisj : ∀ a₁ a₂, e₁ (.inl a₁) ≠ e₂ (.inl a₂))
    (p₁ : Program A₁) (p₂ : Program A₂) (ψ : Ket W) :
    run (liftProgram e₁ p₁) (run (liftProgram e₂ p₂) ψ) =
      run (liftProgram e₂ p₂) (run (liftProgram e₁ p₁) ψ) := by
  have hbasis (x : W → Bool) :
      run (liftProgram e₁ p₁) (run (liftProgram e₂ p₂) (basis x)) =
        run (liftProgram e₂ p₂) (run (liftProgram e₁ p₁) (basis x)) := by
    funext y
    rw [liftProgram_comp_basis e₁ e₂ hdisj,
      liftProgram_comp_basis e₂ e₁ (fun a₂ a₁ => (hdisj a₁ a₂).symm)]
    have hiff :
        (∀ w : W, (∀ a₁, w ≠ e₁ (.inl a₁)) → (∀ a₂, w ≠ e₂ (.inl a₂)) → y w = x w) ↔
        (∀ w : W, (∀ a₂, w ≠ e₂ (.inl a₂)) → (∀ a₁, w ≠ e₁ (.inl a₁)) → y w = x w) :=
      ⟨fun h w h2 h1 => h w h1 h2, fun h w h1 h2 => h w h2 h1⟩
    by_cases hc : ∀ w : W, (∀ a₁, w ≠ e₁ (.inl a₁)) → (∀ a₂, w ≠ e₂ (.inl a₂)) → y w = x w
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), mul_comm]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  conv_lhs =>
    rw [ket_eq_sum_basis_k ψ, ← linearRun_apply (liftProgram e₂ p₂), map_sum,
      ← linearRun_apply (liftProgram e₁ p₁), map_sum]
  conv_rhs =>
    rw [ket_eq_sum_basis_k ψ, ← linearRun_apply (liftProgram e₁ p₁), map_sum,
      ← linearRun_apply (liftProgram e₂ p₂), map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply, hbasis x]

/-- Fiberwise diagonal operator on a sigma register `(i : I) × W i`. -/
private def familyDiag {I : Type} [Fintype I] (W : I → Type)
    (d : (i : I) → (W i → Bool) → ℂ) (ψ : Ket ((i : I) × W i)) : Ket ((i : I) × W i) :=
  fun x => (∏ i : I, d i (fun w => x ⟨i, w⟩)) * ψ x

private theorem familyDiag_familyKet {I : Type} [Fintype I] (W : I → Type)
    (d : (i : I) → (W i → Bool) → ℂ) (ψ : (i : I) → Ket (W i)) :
    familyDiag W d (familyKet W ψ) = familyKet W (fun i w => d i w * ψ i w) := by
  funext x
  simp only [familyDiag, familyKet, Finset.prod_mul_distrib]

private theorem familyDiag_sum {I : Type} [Fintype I] (W : I → Type)
    (d : (i : I) → (W i → Bool) → ℂ) {ι : Type} (s : Finset ι) (f : ι → Ket ((i : I) × W i)) :
    familyDiag W d (∑ a ∈ s, f a) = ∑ a ∈ s, familyDiag W d (f a) := by
  funext x
  simp only [familyDiag, Finset.sum_apply, Finset.mul_sum]

private theorem familyDiag_smul {I : Type} [Fintype I] (W : I → Type)
    (d : (i : I) → (W i → Bool) → ℂ) (c : ℂ) (ψ : Ket ((i : I) × W i)) :
    familyDiag W d (c • ψ) = c • familyDiag W d ψ := by
  funext x
  simp only [familyDiag, Pi.smul_apply, smul_eq_mul]
  ring

/-- Simultaneous fiberwise `copyEncoder_UF_diagQA_exact` across a finite family of left catalyst rows. -/
private theorem family_copyEncoder_UF_diagQA
    {I : Type} [Fintype I] [DecidableEq I]
    (k : I → ℕ) (hk : ∀ i, 1 ≤ k i) (odd h : I → Bool)
    (g : (i : I) → Fin (2 ^ k i) → Bool)
    (ψ : Ket ((i : I) × (Fin (2 ^ k i) ⊕ Fin (2 ^ k i)))) :
    let W : I → Type := fun i => Fin (2 ^ k i) ⊕ Fin (2 ^ k i)
    let cKappaH : (i : I) → Program (W i) :=
      fun i => parallel (cKappa (k i) (odd i)) [allHLayer (Fin (2 ^ k i))]
    let cKappaInvH : (i : I) → Program (W i) :=
      fun i => parallel (cKappaInv (k i) (odd i)) [allHLayer (Fin (2 ^ k i))]
    let enc : (i : I) → Program (W i) :=
      fun i => parallel (cKappa (k i) (odd i)) ([] : Program (Fin (2 ^ k i))) ++
        [cnotCopyLayer (Fin (2 ^ k i))]
    let dTilde : (i : I) → (W i → Bool) → ℂ := fun i z =>
      if h i then
        Slots.phase (qA (k i) (odd i) fun u =>
          xor (z (.inl u))
            (bitDot (cKappaZX (k i) (odd i) u) (fun w => xor (z (.inr w)) (g i w))))
      else 1
    let dUF : (i : I) → (W i → Bool) → ℂ := fun i z =>
      ∏ w : Fin (2 ^ k i), Slots.phase (z (.inr w) && g i w)
    let dHome : (i : I) → (W i → Bool) → ℂ := fun i z =>
      if h i then Slots.phase (qA (k i) (odd i) (z ∘ Sum.inl)) else 1
    run (familyProgram W cKappaH)
      (familyDiag W dTilde
        (run (familyProgram W cKappaInvH)
          (familyDiag W dUF
            (run (familyProgram W enc) ψ)))) =
    familyDiag W dUF
      (run (familyProgram W enc)
        (familyDiag W dHome ψ)) := by
  intro W cKappaH cKappaInvH enc dTilde dUF dHome
  have hfiber (i : I) (φ : Ket (W i)) :
      run (cKappaH i)
        (fun z => dTilde i z *
          run (cKappaInvH i)
            (fun y => dUF i y * run (enc i) φ y) z) =
      fun z => dUF i z *
        run (enc i) (fun y => dHome i y * φ y) z := by
    let G : Fin (2 ^ k i) → (Unit → Bool) → Bool := fun w _ => g i w
    let liftU : Ket (W i) → Ket (Wire (k i) Unit) :=
      fun χ u => χ (u ∘ Sum.inl)
    have hmain := copyEncoder_UF_diagQA_exact (hk i) (odd i) (h i) G (liftU φ)
    have hpar (p : Program (W i)) (χ : Ket (W i)) :
        run (parallel p ([] : Program Unit)) (liftU χ) = liftU (run p χ) := by
      have hconst : liftU χ = tensor χ (fun _ : Unit → Bool => (1 : ℂ)) := by
        funext u; simp [liftU, tensor]
      rw [hconst, parallel_run, run_nil]
      funext u; simp [liftU, tensor]
    have hUF (χ : Ket (W i)) :
        ufCopyPhase G (liftU χ) = liftU (fun y => dUF i y * χ y) := by
      funext u; rfl
    have hTilde (χ : Ket (W i)) :
        tildeDiagQA (k i) (odd i) (h i) G (liftU χ) = liftU (fun z => dTilde i z * χ z) := by
      funext u
      simp only [tildeDiagQA, liftU, dTilde, tildeBit, qA, bitDot, G]
      cases h i <;> simp [Function.comp_apply]
    have hHome : (fun x : Wire (k i) Unit → Bool =>
        (if h i then Slots.phase (qA (k i) (odd i) (fun u => x (.inl (.inl u)))) else 1) *
          liftU φ x) = liftU (fun y => dHome i y * φ y) := by
      funext u; rfl
    rw [hHome] at hmain
    simp only [hpar, hUF, hTilde] at hmain
    funext z
    have hz := congrFun hmain (Sum.elim z (fun _ => false))
    simp only [liftU, enc, cKappaH, cKappaInvH, run_append, Sum.elim_comp_inl] at hz ⊢
    exact hz
  have hspan := ket_eq_sum_basis_k ψ
  conv_lhs =>
    rw [hspan, ← linearRun_apply (familyProgram W enc), map_sum, familyDiag_sum,
      ← linearRun_apply (familyProgram W cKappaInvH), map_sum, familyDiag_sum,
      ← linearRun_apply (familyProgram W cKappaH), map_sum]
  conv_rhs =>
    rw [hspan, familyDiag_sum, ← linearRun_apply (familyProgram W enc), map_sum, familyDiag_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, familyDiag_smul, linearRun_apply]
  congr 1
  rw [← familyKet_basis W x, familyProgram_run_ket, familyDiag_familyKet,
    familyProgram_run_ket, familyDiag_familyKet, familyProgram_run_ket,
    familyDiag_familyKet, familyProgram_run_ket, familyDiag_familyKet]
  congr 1
  funext i
  exact hfiber i (basis fun w => x ⟨i, w⟩)

/-- Parallel `allHLayer` across a sigma register equals a single `allHLayer` on the sigma type. -/
private theorem familyProgram_allH_eq {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (ψ : Ket ((i : I) × W i)) :
    run (familyProgram W (fun i => [allHLayer (W i)])) ψ =
      run [allHLayer ((i : I) × W i)] ψ := by
  apply run_eq_of_basis
  intro x
  rw [← familyKet_basis W x, familyProgram_run_ket]
  funext y
  rw [familyKet_basis W x]
  simp only [familyKet, run_singleton, allHLayer_basis, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
  congr 1
  unfold charY
  rw [Fintype.prod_sigma]

/-- `PauliTable` for `rowParallel k (fun m => cKappa (k + 1) (rowOdd m))`. -/
def rowParallelCKappaTable (k : ℕ) :
    PauliTable (SignResource.Rows k × Fin (2 ^ (k + 1)))
      (rowParallel k (fun m => cKappa (k + 1) (TrackC2.rowOdd m))) :=
  let t (m : SignResource.Rows k) := cKappaPauliTable (k + 1) (Nat.succ_pos k) (TrackC2.rowOdd m)
  let mkMat (M : (m : SignResource.Rows k) → Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Bool) :
      (SignResource.Rows k × Fin (2 ^ (k + 1))) →
      (SignResource.Rows k × Fin (2 ^ (k + 1))) → Bool :=
    fun ⟨m₁, u⟩ ⟨m₂, v⟩ => if m₁ = m₂ then M m₁ u v else false
  let g (a b : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool) : Bool :=
    (Finset.univ : Finset (SignResource.Rows k)).toList.foldr
      (fun m acc => xor
        (signFn (t m).A (t m).B (t m).U (t m).V (t m).sZ (t m).sX
          (fun v => a (m, v)) (fun v => b (m, v)))
        acc)
      false
  PauliTable.ofConj
    (mkMat fun m => (t m).A)
    (mkMat fun m => (t m).B)
    (mkMat fun m => (t m).U)
    (mkMat fun m => (t m).V)
    g fun a b ψ => by
    have lin_mkMat (M : (m : SignResource.Rows k) → Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Bool)
        (w : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool)
        (m : SignResource.Rows k) (u : Fin (2 ^ (k + 1))) :
        lin (mkMat M) w (m, u) = lin (M m) (fun v => w (m, v)) u :=
      phase_inj_k <| by
        rw [lin, lin, phase_bitDot, phase_bitDot, charY, charY, Fintype.prod_prod_type]
        rw [Finset.prod_eq_single m]
        · apply Finset.prod_congr rfl; intro v _; simp [mkMat]
        · intro m' _ hm'
          apply Finset.prod_eq_one; intro v _; simp [mkMat, Ne.symm hm', Slots.phase]
        · simp
    have hg_phase : Slots.phase (g a b) =
        ∏ m : SignResource.Rows k, Slots.phase
          (signFn (t m).A (t m).B (t m).U (t m).V (t m).sZ (t m).sX
            (fun v => a (m, v)) (fun v => b (m, v))) := by
      dsimp only [g]
      rw [phase_foldr_xor_k, Finset.prod_map_toList]
    have basis_prod (x : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool) :
        basis x = fun v => ∏ m : SignResource.Rows k, basis (fun j => x (m, j)) (fun j => v (m, j)) := by
      funext v
      by_cases h : v = x
      · subst h; simp [basis]
      · obtain ⟨⟨m₀, j₀⟩, hne⟩ : ∃ z, v z ≠ x z := by
          by_contra hall; push Not at hall; exact h (funext hall)
        have hne_m : (fun j => v (m₀, j)) ≠ (fun j => x (m₀, j)) :=
          fun heq => hne (congrFun heq j₀)
        rw [basis, ite_eq_right h]
        exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [basis, hne_m])).symm
    have hpauli_basis (x : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool) :
        run (rowParallel k fun m => cKappa (k + 1) (TrackC2.rowOdd m)) (pauliXZ a b (basis x)) =
          Slots.phase (g a b) •
            pauliXZ
              (fun p => xor (lin (mkMat fun m => (t m).U) a p) (lin (mkMat fun m => (t m).A) b p))
              (fun p => xor (lin (mkMat fun m => (t m).V) a p) (lin (mkMat fun m => (t m).B) b p))
              (run (rowParallel k fun m => cKappa (k + 1) (TrackC2.rowOdd m)) (basis x)) := by
      have hp : pauliXZ a b (basis x) =
          fun v => ∏ m : SignResource.Rows k,
            pauliXZ (fun j => a (m, j)) (fun j => b (m, j)) (basis fun j => x (m, j)) (fun j => v (m, j)) := by
        funext v
        rw [pauliXZ, basis_prod x, charY, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        rfl
      funext u
      rw [hp, rowParallel_prod, basis_prod x]
      simp only [Pi.smul_apply, smul_eq_mul, pauliXZ, rowParallel_prod, hg_phase, charY,
        Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro m _
      have hm := congrFun ((t m).conj (fun j => a (m, j)) (fun j => b (m, j))
        (basis fun j => x (m, j))) (fun j => u (m, j))
      simp only [Pi.smul_apply, smul_eq_mul, pauliXZ, charY] at hm
      rw [hm]
      simp only [lin_mkMat]
    have pauli_sum {ι : Type} (s : Finset ι) (u v : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool)
        (f : ι → Ket (SignResource.Rows k × Fin (2 ^ (k + 1)))) :
        pauliXZ u v (∑ i ∈ s, f i) = ∑ i ∈ s, pauliXZ u v (f i) := by
      funext z; simp [pauliXZ, Finset.sum_apply, Finset.mul_sum]
    have pauli_smul (u v : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool) (c : ℂ)
        (χ : Ket (SignResource.Rows k × Fin (2 ^ (k + 1)))) :
        pauliXZ u v (c • χ) = c • pauliXZ u v χ := by
      funext z; simp [pauliXZ, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    conv_lhs => rw [ket_eq_sum_basis_k ψ, pauli_sum, ← linearRun_apply, map_sum]
    conv_rhs => rw [ket_eq_sum_basis_k ψ, ← linearRun_apply, map_sum, pauli_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [pauli_smul, map_smul, linearRun_apply, smul_comm (Slots.phase (g a b)) (ψ x)]
    congr 1
    exact hpauli_basis x

end Helpers

/-! ## 1. Pair Block register splits, wire-isolation equivalences, and `embOutPost` independence -/

section SplitsAndIndependence

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-- Auxiliary register of a Pair Block (`B.PairCore = ParallelChoi B.catArity ⊕ PairAux B`). -/
abbrev PairAux : Type :=
  B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y)))

/-- All wires of `B.PairCore` except the outgoing `B.embOutPost` register `Y`. -/
abbrev PairRest : Type :=
  ParallelChoi B.catArity ⊕
    (B.LeftCatWire ⊕
      (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕
        ((B.ProbeIdx × Fin 4) ⊕ Y)))

instance pairRestDecEq : DecidableEq (PairRest B) := Classical.decEq _

/-- Split `B.PairCore` into `PairRest B ⊕ Y`, placing `B.embOutPost y` at `.inr y`. -/
def pairCoreSplit : PairRest B ⊕ Y ≃ B.PairCore where
  toFun
    | .inl (.inl c) => .inl c
    | .inl (.inr (.inl lw)) => .inr (.inl lw)
    | .inl (.inr (.inr (.inl il))) => .inr (.inr (.inl il))
    | .inl (.inr (.inr (.inr (.inl pr)))) => .inr (.inr (.inr (.inl pr)))
    | .inl (.inr (.inr (.inr (.inr op)))) => .inr (.inr (.inr (.inr (.inl op))))
    | .inr y => .inr (.inr (.inr (.inr (.inr y))))
  invFun
    | .inl c => .inl (.inl c)
    | .inr (.inl lw) => .inl (.inr (.inl lw))
    | .inr (.inr (.inl il)) => .inl (.inr (.inr (.inl il)))
    | .inr (.inr (.inr (.inl pr))) => .inl (.inr (.inr (.inr (.inl pr))))
    | .inr (.inr (.inr (.inr (.inl op)))) => .inl (.inr (.inr (.inr (.inr op))))
    | .inr (.inr (.inr (.inr (.inr y)))) => .inr y
  left_inv := by rintro ((c | (lw | (il | (pr | op)))) | y) <;> rfl
  right_inv := by rintro (c | (lw | (il | (pr | (op | y))))) <;> rfl

theorem pairCoreSplit_inr (y : Y) :
    pairCoreSplit B (.inr y) = B.embOutPost y := rfl

/-- Left catalyst row index `(i, m)`. -/
abbrev LeftRowIdx : Type := (i : B.I0) × SignResource.Rows (B.k0 i)

/-- Paired home-and-copy wire register `Cat_L(i, m) ⊕ Copy_L(i, m)` for a left catalyst row. -/
abbrev LeftRowPairWire (im : LeftRowIdx B) : Type :=
  Fin (2 ^ (B.k0 im.1 + 1)) ⊕ Fin (2 ^ (B.k0 im.1 + 1))

/-- All paired left catalyst rows and their copies. -/
abbrev LeftCatCopy : Type := (im : LeftRowIdx B) × LeftRowPairWire B im

/-- Complement of `LeftCatCopy B` inside `B.PairCore`. -/
abbrev LeftCatCopyRest : Type :=
  ((i : B.I0) × (Fin (B.k0 i + 1) ⊕ Fin (B.k0 i + 1))) ⊕
    (((j : B.I1) × ChoiBits (B.arity1 j)) ⊕
      (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y))))

/-- Canonical identity equivalence bridging `ParallelChoi B.catArity ⊕ PairAux B`
(with `instDecidableEqSum`) to `B.PairCore` (with `B.pairCoreDecEq`). -/
def pairCoreEquiv : (ParallelChoi B.catArity ⊕ PairAux B) ≃ B.PairCore :=
  Equiv.refl _

instance leftRowIdxDecEq : DecidableEq (LeftRowIdx B) := Classical.decEq _
instance leftCatCopyRestDecEq : DecidableEq (LeftCatCopyRest B) := Classical.decEq _

/-- Isolate `LeftCatCopy B` (`Cat_L` paired with `Copy_L`) inside `B.PairCore`. -/
def leftCatCopyEquiv : LeftCatCopy B ⊕ LeftCatCopyRest B ≃ B.PairCore where
  toFun
    | .inl ⟨⟨i, m⟩, .inl u⟩ => B.embCatL i m u
    | .inl ⟨⟨i, m⟩, .inr u⟩ => B.embCopyL ⟨i, m, u⟩
    | .inr (.inl ⟨i, p⟩) => .inl ⟨.inl i, .inl p⟩
    | .inr (.inr (.inl ⟨j, q⟩)) => .inl ⟨.inr j, q⟩
    | .inr (.inr (.inr a)) => .inr (.inr a)
  invFun
    | .inl ⟨.inl i, .inl p⟩ => .inr (.inl ⟨i, p⟩)
    | .inl ⟨.inl i, .inr (m, pos)⟩ => .inl ⟨⟨i, m⟩, .inl (rowFinEquiv (B.k0 i) pos)⟩
    | .inl ⟨.inr j, q⟩ => .inr (.inr (.inl ⟨j, q⟩))
    | .inr (.inl ⟨i, m, u⟩) => .inl ⟨⟨i, m⟩, .inr u⟩
    | .inr (.inr a) => .inr (.inr (.inr a))
  left_inv := by
    rintro (⟨⟨i, m⟩, u | u⟩ | (⟨i, p⟩ | (⟨j, q⟩ | a)))
    · show Sum.inl (⟨⟨i, m⟩, .inl (rowFinEquiv (B.k0 i) ((rowFinEquiv (B.k0 i)).symm u))⟩ : LeftCatCopy B) = _
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv := by
    rintro (⟨i | j, p | ⟨m, pos⟩⟩ | (⟨i, m, u⟩ | a))
    · rfl
    · show Sum.inl (⟨.inl i, .inr (m, (rowFinEquiv (B.k0 i)).symm (rowFinEquiv (B.k0 i) pos))⟩ : ParallelChoi B.catArity) = _
      rw [Equiv.symm_apply_apply]
    · rfl
    · rfl
    · rfl
    · rfl

/-- Complement of `InPre ⊕ InPreCopy` inside `B.PairCore`. -/
abbrev InPrePairRest : Type :=
  ParallelChoi B.catArity ⊕
    (B.LeftCatWire ⊕ ((Y ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y))))

instance inPrePairRestDecEq : DecidableEq (InPrePairRest B) := Classical.decEq _

/-- Isolate `InPre ⊕ InPreCopy` inside `B.PairCore`. -/
def inPrePairEquiv : (Y ⊕ Y) ⊕ InPrePairRest B ≃ B.PairCore where
  toFun
    | .inl (.inl y) => B.embInPre y
    | .inl (.inr y) => B.embInPreCopy y
    | .inr (.inl c) => .inl c
    | .inr (.inr (.inl lw)) => .inr (.inl lw)
    | .inr (.inr (.inr (.inl (.inl y)))) => B.embInPort y
    | .inr (.inr (.inr (.inl (.inr y)))) => B.embInPost y
    | .inr (.inr (.inr (.inr r))) => .inr (.inr (.inr r))
  invFun
    | .inl c => .inr (.inl c)
    | .inr (.inl lw) => .inr (.inr (.inl lw))
    | .inr (.inr (.inl (.inl (.inl y)))) => .inr (.inr (.inr (.inl (.inl y))))
    | .inr (.inr (.inl (.inl (.inr (.inl y))))) => .inl (.inl y)
    | .inr (.inr (.inl (.inl (.inr (.inr y))))) => .inr (.inr (.inr (.inl (.inr y))))
    | .inr (.inr (.inl (.inr y))) => .inl (.inr y)
    | .inr (.inr (.inr r)) => .inr (.inr (.inr (.inr r)))
  left_inv := by rintro ((y | y) | (c | (lw | ((y | y) | r)))) <;> rfl
  right_inv := by rintro (c | (lw | (((y | (y | y)) | y) | r))) <;> rfl

/-- Complement of `InnerLink` (`InPort ⊕ (InPre ⊕ InPost)`) inside `B.PairCore`. -/
abbrev InLinkRest : Type :=
  ParallelChoi B.catArity ⊕ (B.LeftCatWire ⊕ (Y ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y))))

instance inLinkRestDecEq : DecidableEq (InLinkRest B) := Classical.decEq _

/-- Isolate `InnerLink` (`InPort ⊕ (InPre ⊕ InPost)`) inside `B.PairCore`. -/
def inLinkEquiv : (Y ⊕ (Y ⊕ Y)) ⊕ InLinkRest B ≃ B.PairCore where
  toFun
    | .inl il => .inr (.inr (.inl (.inl il)))
    | .inr (.inl c) => .inl c
    | .inr (.inr (.inl lw)) => .inr (.inl lw)
    | .inr (.inr (.inr (.inl y))) => .inr (.inr (.inl (.inr y)))
    | .inr (.inr (.inr (.inr r))) => .inr (.inr (.inr r))
  invFun
    | .inl c => .inr (.inl c)
    | .inr (.inl lw) => .inr (.inr (.inl lw))
    | .inr (.inr (.inl (.inl il))) => .inl il
    | .inr (.inr (.inl (.inr y))) => .inr (.inr (.inr (.inl y)))
    | .inr (.inr (.inr r)) => .inr (.inr (.inr (.inr r)))
  left_inv := by rintro (il | (c | (lw | (y | r)))) <;> rfl
  right_inv := by rintro (c | (lw | ((il | y) | r))) <;> rfl

/-- Complement of `OuterChoi` (`OutPort ⊕ OutPost`) inside `B.PairCore`. -/
abbrev OutChoiRest : Type :=
  ParallelChoi B.catArity ⊕ (B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ (B.ProbeIdx × Fin 4)))

instance outChoiRestDecEq : DecidableEq (OutChoiRest B) := Classical.decEq _

/-- Isolate `OuterChoi` (`OutPort ⊕ OutPost`) inside `B.PairCore`. -/
def outChoiEquiv : (Y ⊕ Y) ⊕ OutChoiRest B ≃ B.PairCore where
  toFun
    | .inl oc => .inr (.inr (.inr (.inr oc)))
    | .inr (.inl c) => .inl c
    | .inr (.inr (.inl lw)) => .inr (.inl lw)
    | .inr (.inr (.inr (.inl il))) => .inr (.inr (.inl il))
    | .inr (.inr (.inr (.inr pr))) => .inr (.inr (.inr (.inl pr)))
  invFun
    | .inl c => .inr (.inl c)
    | .inr (.inl lw) => .inr (.inr (.inl lw))
    | .inr (.inr (.inl il)) => .inr (.inr (.inr (.inl il)))
    | .inr (.inr (.inr (.inl pr))) => .inr (.inr (.inr (.inr pr)))
    | .inr (.inr (.inr (.inr oc))) => .inl oc
  left_inv := by rintro (oc | (c | (lw | (il | pr)))) <;> rfl
  right_inv := by rintro (c | (lw | (il | (pr | oc)))) <;> rfl

/-- All wires of `B.PairCore` except `Probes` (`B.ProbeIdx × Fin 4`). -/
abbrev PairNoProbes : Type :=
  ParallelChoi B.catArity ⊕ (B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ (Y ⊕ Y)))

instance pairNoProbesDecEq : DecidableEq (PairNoProbes B) := Classical.decEq _

/-- Isolate `Probes` on the right of `PairNoProbes B ⊕ (B.ProbeIdx × Fin 4) ≃ B.PairCore`,
matching `CliffordLink.probeBank_circuit_exact`. -/
def probesEquiv : PairNoProbes B ⊕ (B.ProbeIdx × Fin 4) ≃ B.PairCore where
  toFun
    | .inl (.inl c) => .inl c
    | .inl (.inr (.inl lw)) => .inr (.inl lw)
    | .inl (.inr (.inr (.inl il))) => .inr (.inr (.inl il))
    | .inl (.inr (.inr (.inr oc))) => .inr (.inr (.inr (.inr oc)))
    | .inr pr => .inr (.inr (.inr (.inl pr)))
  invFun
    | .inl c => .inl (.inl c)
    | .inr (.inl lw) => .inl (.inr (.inl lw))
    | .inr (.inr (.inl il)) => .inl (.inr (.inr (.inl il)))
    | .inr (.inr (.inr (.inl pr))) => .inr pr
    | .inr (.inr (.inr (.inr oc))) => .inl (.inr (.inr (.inr oc)))
  left_inv := by rintro ((c | (lw | (il | oc))) | pr) <;> rfl
  right_inv := by rintro (c | (lw | (il | (pr | oc)))) <;> rfl

/-- Left `PortIn` wire index `(i, r)`. -/
abbrev LeftPortInWire : Type := (i : B.I0) × Fin (B.k0 i + 1)

/-- Complement of `Y ⊕ LeftPortInWire B` inside `Y ⊕ B.PairCore`. -/
abbrev LeftPortInRest : Type :=
  ((i : B.I0) × (Fin (B.k0 i + 1) ⊕ (SignResource.Rows (B.k0 i) × Position (B.k0 i)))) ⊕
    (((j : B.I1) × ChoiBits (B.arity1 j)) ⊕ PairAux B)

instance leftPortInWireDecEq : DecidableEq (LeftPortInWire B) := Classical.decEq _
instance leftPortInRestDecEq : DecidableEq (LeftPortInRest B) := Classical.decEq _

/-- Isolate `(Y_in, PortIn_L)` inside `Y ⊕ B.PairCore` for `Scatter Y → PortIn_L`. -/
def leftPortInEquiv : (Y ⊕ LeftPortInWire B) ⊕ LeftPortInRest B ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inl y
    | .inl (.inr ⟨i, r⟩) => .inr (B.embPortInL i r)
    | .inr (.inl ⟨i, .inl r⟩) => .inr (B.embPortOutL i r)
    | .inr (.inl ⟨i, .inr mp⟩) => .inr (.inl ⟨.inl i, .inr mp⟩)
    | .inr (.inr (.inl ⟨j, q⟩)) => .inr (.inl ⟨.inr j, q⟩)
    | .inr (.inr (.inr a)) => .inr (.inr a)
  invFun
    | .inl y => .inl (.inl y)
    | .inr (.inl ⟨.inl i, .inl (.inl r)⟩) => .inl (.inr ⟨i, r⟩)
    | .inr (.inl ⟨.inl i, .inl (.inr r)⟩) => .inr (.inl ⟨i, .inl r⟩)
    | .inr (.inl ⟨.inl i, .inr mp⟩) => .inr (.inl ⟨i, .inr mp⟩)
    | .inr (.inl ⟨.inr j, q⟩) => .inr (.inr (.inl ⟨j, q⟩))
    | .inr (.inr a) => .inr (.inr (.inr a))
  left_inv := by rintro ((y | ⟨i, r⟩) | (⟨i, r | mp⟩ | (⟨j, q⟩ | a))) <;> rfl
  right_inv := by rintro (y | (⟨i | j, (r | r) | mp⟩ | a)) <;> rfl

/-- Complement of `(Y_in, InPort)` inside `Y ⊕ B.PairCore`. -/
abbrev InBellRest : Type :=
  ParallelChoi B.catArity ⊕
    (B.LeftCatWire ⊕ (((Y ⊕ Y) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y))))

instance inBellRestDecEq : DecidableEq (InBellRest B) := Classical.decEq _

/-- Isolate `(Y_in, InPort)` inside `Y ⊕ B.PairCore` for `bellMeasure Y`. -/
def inBellEquiv : (Y ⊕ Y) ⊕ InBellRest B ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inl y
    | .inl (.inr y) => .inr (B.embInPort y)
    | .inr (.inl c) => .inr (.inl c)
    | .inr (.inr (.inl lw)) => .inr (.inr (.inl lw))
    | .inr (.inr (.inr (.inl (.inl pp)))) => .inr (.inr (.inr (.inl (.inl (.inr pp)))))
    | .inr (.inr (.inr (.inl (.inr y)))) => .inr (.inr (.inr (.inl (.inr y))))
    | .inr (.inr (.inr (.inr r))) => .inr (.inr (.inr (.inr r)))
  invFun
    | .inl y => .inl (.inl y)
    | .inr (.inl c) => .inr (.inl c)
    | .inr (.inr (.inl lw)) => .inr (.inr (.inl lw))
    | .inr (.inr (.inr (.inl (.inl (.inl y))))) => .inl (.inr y)
    | .inr (.inr (.inr (.inl (.inl (.inr pp))))) => .inr (.inr (.inr (.inl (.inl pp))))
    | .inr (.inr (.inr (.inl (.inr y)))) => .inr (.inr (.inr (.inl (.inr y))))
    | .inr (.inr (.inr (.inr r))) => .inr (.inr (.inr (.inr r)))
  left_inv := by rintro ((y | y) | (c | (lw | ((pp | y) | r)))) <;> rfl
  right_inv := by rintro (y | (c | (lw | (((y | pp) | y) | r)))) <;> rfl

/-- Right `PortIn` wire index `(j, r')`. -/
abbrev RightPortInWire : Type := (j : B.I1) × Fin (B.k1 j + 1)

/-- Complement of `(InPost, PortIn_R)` inside `Y ⊕ B.PairCore`. -/
abbrev RightPortInRest : Type :=
  Y ⊕ (((i : B.I0) × ChoiBits (B.arity0 i)) ⊕
    (((j : B.I1) × (Fin (B.k1 j + 1) ⊕ (SignResource.Rows (B.k1 j) × Position (B.k1 j)))) ⊕
      (B.LeftCatWire ⊕ (((Y ⊕ Y) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y))))))

instance rightPortInWireDecEq : DecidableEq (RightPortInWire B) := Classical.decEq _
instance rightPortInRestDecEq : DecidableEq (RightPortInRest B) := Classical.decEq _

/-- Isolate `(InPost, PortIn_R)` inside `Y ⊕ B.PairCore` for `Scatter InPost → PortIn_R`. -/
def rightPortInEquiv : (Y ⊕ RightPortInWire B) ⊕ RightPortInRest B ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inr (B.embInPost y)
    | .inl (.inr ⟨j, r'⟩) => .inr (B.embPortInR j r')
    | .inr (.inl y) => .inl y
    | .inr (.inr (.inl ⟨i, p⟩)) => .inr (.inl ⟨.inl i, p⟩)
    | .inr (.inr (.inr (.inl ⟨j, .inl r'⟩))) => .inr (B.embPortOutR j r')
    | .inr (.inr (.inr (.inl ⟨j, .inr mp⟩))) => .inr (.inl ⟨.inr j, .inr mp⟩)
    | .inr (.inr (.inr (.inr (.inl lw)))) => .inr (.inr (.inl lw))
    | .inr (.inr (.inr (.inr (.inr (.inl (.inl (.inl y))))))) => .inr (B.embInPort y)
    | .inr (.inr (.inr (.inr (.inr (.inl (.inl (.inr y))))))) => .inr (B.embInPre y)
    | .inr (.inr (.inr (.inr (.inr (.inl (.inr y)))))) => .inr (B.embInPreCopy y)
    | .inr (.inr (.inr (.inr (.inr (.inr r))))) => .inr (.inr (.inr (.inr r)))
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl ⟨.inl i, p⟩) => .inr (.inr (.inl ⟨i, p⟩))
    | .inr (.inl ⟨.inr j, .inl (.inl r')⟩) => .inl (.inr ⟨j, r'⟩)
    | .inr (.inl ⟨.inr j, .inl (.inr r')⟩) => .inr (.inr (.inr (.inl ⟨j, .inl r'⟩)))
    | .inr (.inl ⟨.inr j, .inr mp⟩) => .inr (.inr (.inr (.inl ⟨j, .inr mp⟩)))
    | .inr (.inr (.inl lw)) => .inr (.inr (.inr (.inr (.inl lw))))
    | .inr (.inr (.inr (.inl (.inl (.inl y))))) => .inr (.inr (.inr (.inr (.inr (.inl (.inl (.inl y)))))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inl y)))))) => .inr (.inr (.inr (.inr (.inr (.inl (.inl (.inr y)))))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inr y)))))) => .inl (.inl y)
    | .inr (.inr (.inr (.inl (.inr y)))) => .inr (.inr (.inr (.inr (.inr (.inl (.inr y))))))
    | .inr (.inr (.inr (.inr r))) => .inr (.inr (.inr (.inr (.inr (.inr r)))))
  left_inv := by
    rintro ((y | ⟨j, r'⟩) | (y | (⟨i, p⟩ | (⟨j, r' | mp⟩ | (lw | (((y | y) | y) | r)))))) <;> rfl
  right_inv := by
    rintro (y | (⟨i | j, (r' | r') | mp⟩ | (lw | (((y | (y | y)) | y) | r)))) <;> rfl

/-- Complement of `(InPost, OutPort)` inside `Y ⊕ B.PairCore`. -/
abbrev OutBellRest : Type :=
  Y ⊕ (ParallelChoi B.catArity ⊕
    (B.LeftCatWire ⊕ (((Y ⊕ Y) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ Y))))

instance outBellRestDecEq : DecidableEq (OutBellRest B) := Classical.decEq _

/-- Isolate `(InPost, OutPort)` inside `Y ⊕ B.PairCore` for `bellMeasure Y`. -/
def outBellEquiv : (Y ⊕ Y) ⊕ OutBellRest B ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inr (B.embInPost y)
    | .inl (.inr y) => .inr (B.embOutPort y)
    | .inr (.inl y) => .inl y
    | .inr (.inr (.inl c)) => .inr (.inl c)
    | .inr (.inr (.inr (.inl lw))) => .inr (.inr (.inl lw))
    | .inr (.inr (.inr (.inr (.inl (.inl (.inl y)))))) => .inr (B.embInPort y)
    | .inr (.inr (.inr (.inr (.inl (.inl (.inr y)))))) => .inr (B.embInPre y)
    | .inr (.inr (.inr (.inr (.inl (.inr y))))) => .inr (B.embInPreCopy y)
    | .inr (.inr (.inr (.inr (.inr (.inl pr))))) => .inr (.inr (.inr (.inr (.inl pr))))
    | .inr (.inr (.inr (.inr (.inr (.inr y))))) => .inr (B.embOutPost y)
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl c) => .inr (.inr (.inl c))
    | .inr (.inr (.inl lw)) => .inr (.inr (.inr (.inl lw)))
    | .inr (.inr (.inr (.inl (.inl (.inl y))))) => .inr (.inr (.inr (.inr (.inl (.inl (.inl y))))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inl y)))))) => .inr (.inr (.inr (.inr (.inl (.inl (.inr y))))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inr y)))))) => .inl (.inl y)
    | .inr (.inr (.inr (.inl (.inr y)))) => .inr (.inr (.inr (.inr (.inl (.inr y)))))
    | .inr (.inr (.inr (.inr (.inl pr)))) => .inr (.inr (.inr (.inr (.inr (.inl pr)))))
    | .inr (.inr (.inr (.inr (.inr (.inl y))))) => .inl (.inr y)
    | .inr (.inr (.inr (.inr (.inr (.inr y))))) => .inr (.inr (.inr (.inr (.inr (.inr y)))))
  left_inv := by
    rintro ((y | y) | (y | (c | (lw | (((y | y) | y) | (pr | y)))))) <;> rfl
  right_inv := by
    rintro (y | (c | (lw | (((y | (y | y)) | y) | (pr | (y | y)))))) <;> rfl

/-- Lift an equivalence `e : A ⊕ Rest ≃ B.PairCore` to `A ⊕ (Y ⊕ Rest) ≃ Y ⊕ B.PairCore`. -/
def liftYEquiv {A Rest : Type} (e : A ⊕ Rest ≃ B.PairCore) :
    A ⊕ (Y ⊕ Rest) ≃ Y ⊕ B.PairCore where
  toFun
    | .inl a => .inr (e (.inl a))
    | .inr (.inl y) => .inl y
    | .inr (.inr r) => .inr (e (.inr r))
  invFun
    | .inl y => .inr (.inl y)
    | .inr c => match e.symm c with
      | .inl a => .inl a
      | .inr r => .inr (.inr r)
  left_inv := by
    rintro (a | (y | r))
    · simp
    · rfl
    · simp
  right_inv := by
    rintro (y | c)
    · rfl
    · dsimp only
      cases h : e.symm c with
      | inl a =>
        dsimp only
        rw [← h, Equiv.apply_symm_apply]
      | inr r =>
        dsimp only
        rw [← h, Equiv.apply_symm_apply]

/-- Congruence lemma for `B.pairBankPoly` across arbitrary ambient registers `W₁, W₂`,
ignoring `B.embOutPost`. -/
theorem eval_pairBankPoly_congr {W₁ W₂ : Type}
    (inEmb₁ : B.PairCore → W₁) (yInEmb₁ : Y → W₁) (aIn₁ bIn₁ : Y → Bank.Poly W₁) (u₁ : W₁ → Bool)
    (inEmb₂ : B.PairCore → W₂) (yInEmb₂ : Y → W₂) (aIn₂ bIn₂ : Y → Bank.Poly W₂) (u₂ : W₂ → Bool)
    (hy : ∀ y : Y, u₁ (yInEmb₁ y) = u₂ (yInEmb₂ y))
    (hr : ∀ r : PairRest B, u₁ (inEmb₁ (pairCoreSplit B (.inl r))) = u₂ (inEmb₂ (pairCoreSplit B (.inl r))))
    (ha : ∀ y : Y, Bank.eval (aIn₁ y) u₁ = Bank.eval (aIn₂ y) u₂)
    (hb : ∀ y : Y, Bank.eval (bIn₁ y) u₁ = Bank.eval (bIn₂ y) u₂) :
    Bank.eval (B.pairBankPoly inEmb₁ yInEmb₁ aIn₁ bIn₁) u₁ =
      Bank.eval (B.pairBankPoly inEmb₂ yInEmb₂ aIn₂ bIn₂) u₂ := by
  have hPortInL (i : B.I0) (r : Fin (B.k0 i + 1)) :
      u₁ (inEmb₁ (B.embPortInL i r)) = u₂ (inEmb₂ (B.embPortInL i r)) :=
    hr (.inl ⟨.inl i, .inl (.inl r)⟩)
  have hPortOutL (i : B.I0) (r : Fin (B.k0 i + 1)) :
      u₁ (inEmb₁ (B.embPortOutL i r)) = u₂ (inEmb₂ (B.embPortOutL i r)) :=
    hr (.inl ⟨.inl i, .inl (.inr r)⟩)
  have hCatL (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) :
      u₁ (inEmb₁ (B.embCatL i m u)) = u₂ (inEmb₂ (B.embCatL i m u)) :=
    hr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)
  have hPortInR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
      u₁ (inEmb₁ (B.embPortInR j r')) = u₂ (inEmb₂ (B.embPortInR j r')) :=
    hr (.inl ⟨.inr j, .inl (.inl r')⟩)
  have hCatR (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (u : Fin (2 ^ (B.k1 j + 1))) :
      u₁ (inEmb₁ (B.embCatR j m' u)) = u₂ (inEmb₂ (B.embCatR j m' u)) :=
    hr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)
  have hCopyL (w : B.LeftCatWire) :
      u₁ (inEmb₁ (B.embCopyL w)) = u₂ (inEmb₂ (B.embCopyL w)) :=
    hr (.inr (.inl w))
  have hInPort (y : Y) : u₁ (inEmb₁ (B.embInPort y)) = u₂ (inEmb₂ (B.embInPort y)) :=
    hr (.inr (.inr (.inl (.inl (.inl y)))))
  have hInPre (y : Y) : u₁ (inEmb₁ (B.embInPre y)) = u₂ (inEmb₂ (B.embInPre y)) :=
    hr (.inr (.inr (.inl (.inl (.inr (.inl y))))))
  have hInPreCopy (y : Y) : u₁ (inEmb₁ (B.embInPreCopy y)) = u₂ (inEmb₂ (B.embInPreCopy y)) :=
    hr (.inr (.inr (.inl (.inr y))))
  have hProbe (p : B.ProbeIdx) (q : Fin 4) :
      u₁ (inEmb₁ (B.embProbe p q)) = u₂ (inEmb₂ (B.embProbe p q)) :=
    hr (.inr (.inr (.inr (.inl (p, q)))))
  have hfoldr {α : Type} (ls : List α) (f g : α → Bool) (h : ∀ a, f a = g a) :
      ls.foldr (fun a acc => xor (f a) acc) false = ls.foldr (fun a acc => xor (g a) acc) false := by
    induction ls with
    | nil => rfl
    | cons a ls ih => simp only [List.foldr_cons, h a, ih]
  have hTerm1 :
      Bank.eval (B.pairBankTerm1 inEmb₁ aIn₁) u₁ = Bank.eval (B.pairBankTerm1 inEmb₂ aIn₂) u₂ := by
    simp only [PairBlock.pairBankTerm1, eval_sum_map, eval_polyMul]
    apply hfoldr
    intro im
    congr 1
    · simp only [PairBlock.pairH1, eval_polyMaskParity, eval_polyXor, Bank.eval_lit, hPortInL, ha]
    · simp only [PairBlock.pairTildeBit, eval_polyQA]
      congr 1
      funext u
      rw [eval_polyTildeBit, eval_polyTildeBit, hCatL]
      congr 2
      funext w
      rw [hCopyL]
      congr 1
      simp only [PairBlock.pairProbeG, eval_sum_map, Bank.eval_add]
      apply hfoldr
      intro p
      congr 1 <;> (split_ifs <;> simp [Bank.eval, hProbe])
  have hTerm2 :
      Bank.eval (B.pairBankTerm2 inEmb₁ yInEmb₁ bIn₁) u₁ =
        Bank.eval (B.pairBankTerm2 inEmb₂ yInEmb₂ bIn₂) u₂ := by
    simp only [PairBlock.pairBankTerm2, eval_sum_map, eval_polyMul]
    apply hfoldr
    intro w
    congr 1
    · simp only [PairBlock.pairBCancel, Bank.eval_add, Bank.eval_lit, hb, hy, eval_sum_map]
      congr 1
      apply hfoldr
      intro ir
      split_ifs
      · simp only [Bank.eval_lit, hPortOutL]
      · rfl
    · simp only [PairBlock.pairInPreConj, Bank.eval_add, Bank.eval_lit, hInPre, hInPreCopy, eval_sum_map]
      congr 1
      apply hfoldr
      intro r
      split_ifs <;> simp [Bank.eval, hCatR]
  have hTerm3 :
      Bank.eval (B.pairBankTerm3 inEmb₁ aIn₁) u₁ = Bank.eval (B.pairBankTerm3 inEmb₂ aIn₂) u₂ := by
    simp only [PairBlock.pairBankTerm3, eval_sum_map, eval_polyMul]
    apply hfoldr
    intro jm
    congr 1
    · simp only [PairBlock.pairH2Known, eval_polyMaskParity, Bank.eval_add, Bank.eval_lit,
        eval_polyLin, hPortInR, ha, hInPort]
    · simp only [eval_polyQA, Bank.eval_lit, hCatR]
  simp only [PairBlock.pairBankPoly, Bank.eval_add, hTerm1, hTerm2, hTerm3]

/-- Ambient-to-local evaluation bridge for `B.pairBankPoly` (Deliverable 6). -/
theorem eval_pairBankPoly_eq {W_amb : Type}
    (inEmb : B.PairCore → W_amb) (yInEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb) (u : W_amb → Bool) :
    let aIn : Y → Bool := fun y => Bank.eval (aInPoly y) u
    let bIn : Y → Bool := fun y => Bank.eval (bInPoly y) u
    Bank.eval (B.pairBankPoly inEmb yInEmb aInPoly bInPoly) u =
      Bank.eval (B.pairBankPoly Sum.inr Sum.inl
          (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (Sum.elim (u ∘ yInEmb) (u ∘ inEmb)) :=
  eval_pairBankPoly_congr B inEmb yInEmb aInPoly bInPoly u
    Sum.inr Sum.inl (fun y => polyConst (Bank.eval (aInPoly y) u))
    (fun y => polyConst (Bank.eval (bInPoly y) u)) (Sum.elim (u ∘ yInEmb) (u ∘ inEmb))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => (eval_polyConst _ _).symm) (fun _ => (eval_polyConst _ _).symm)

/-- `B.pairBankPoly` is independent of `B.embOutPost` whenever `aIn, bIn` are. -/
theorem eval_pairBankPoly_indep_outPost {W_amb : Type}
    (inEmb : B.PairCore → W_amb) (yInEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) (u₁ u₂ : W_amb → Bool)
    (hy : ∀ y : Y, u₁ (yInEmb y) = u₂ (yInEmb y))
    (hr : ∀ r : PairRest B, u₁ (inEmb (pairCoreSplit B (.inl r))) = u₂ (inEmb (pairCoreSplit B (.inl r))))
    (ha : ∀ y : Y, Bank.eval (aIn y) u₁ = Bank.eval (aIn y) u₂)
    (hb : ∀ y : Y, Bank.eval (bIn y) u₁ = Bank.eval (bIn y) u₂) :
    Bank.eval (B.pairBankPoly inEmb yInEmb aIn bIn) u₁ =
      Bank.eval (B.pairBankPoly inEmb yInEmb aIn bIn) u₂ :=
  eval_pairBankPoly_congr B inEmb yInEmb aIn bIn u₁ inEmb yInEmb aIn bIn u₂ hy hr ha hb

private theorem eval_zCatL_indep_outPost (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r))) (y : Y) :
    Bank.eval (B.zCatL y) x₁ = Bank.eval (B.zCatL y) x₂ := by
  have hCatL (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) :
      x₁ (B.embCatL i m u) = x₂ (B.embCatL i m u) :=
    hr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)
  simp only [PairBlock.zCatL, eval_sum_map]
  generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    split_ifs
    · simp only [eval_polyQ0, Bank.eval_lit, hCatL]
    · rfl

private theorem eval_probeErr_indep_outPost (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r)))
    (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (v : Fin (2 ^ (B.k1 j + 1))) :
    Bank.eval (B.probeErr j m' v) x₁ = Bank.eval (B.probeErr j m' v) x₂ := by
  have hCopyL (w : B.LeftCatWire) : x₁ (B.embCopyL w) = x₂ (B.embCopyL w) := hr (.inr (.inl w))
  have hProbe (p : B.ProbeIdx) (q : Fin 4) : x₁ (B.embProbe p q) = x₂ (B.embProbe p q) :=
    hr (.inr (.inr (.inr (.inl (p, q)))))
  simp only [PairBlock.probeErr, eval_sum_map, Bank.eval_add]
  generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    congr 1
    · split_ifs
      · simp only [Bank.eval_add, Bank.eval_lit, hProbe]
        simp [Bank.eval, hCopyL, hProbe]
      · rfl
    · split_ifs
      · simp only [Bank.eval_add, Bank.eval_lit, hProbe]
        simp [Bank.eval, hCopyL, hProbe]
      · rfl

private theorem eval_zCatR_indep_outPost (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r))) (y : Y) :
    Bank.eval (B.zCatR y) x₁ = Bank.eval (B.zCatR y) x₂ := by
  have hCatR (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (u : Fin (2 ^ (B.k1 j + 1))) :
      x₁ (B.embCatR j m' u) = x₂ (B.embCatR j m' u) :=
    hr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)
  simp only [PairBlock.zCatR, eval_sum_map]
  generalize (Finset.univ : Finset ((j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1))).toList = ls
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    split_ifs
    · simp only [eval_polyQ0]
      congr 1
      funext v
      simp only [PairBlock.pairCatREff, Bank.eval_add, Bank.eval_lit, eval_polyLin,
        hCatR, eval_probeErr_indep_outPost B x₁ x₂ hr]
    · rfl

private theorem eval_portOutRSum_indep_outPost (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r))) (y : Y) :
    Bank.eval (B.portOutRSum y) x₁ = Bank.eval (B.portOutRSum y) x₂ := by
  have hPortOutR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
      x₁ (B.embPortOutR j r') = x₂ (B.embPortOutR j r') :=
    hr (.inl ⟨.inr j, .inl (.inr r')⟩)
  simp only [PairBlock.portOutRSum, eval_sum_map]
  generalize (Finset.univ : Finset ((j : B.I1) × Fin (B.k1 j + 1))).toList = ls
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    split_ifs
    · simp only [Bank.eval_lit, hPortOutR]
    · rfl

/-- `B.pairDeltaA` does not depend on `B.embOutPost`. -/
theorem eval_pairDeltaA_indep_outPost (y : Y) (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r))) :
    Bank.eval (B.pairDeltaA y) x₁ = Bank.eval (B.pairDeltaA y) x₂ := by
  have hInPort (z : Y) : x₁ (B.embInPort z) = x₂ (B.embInPort z) :=
    hr (.inr (.inr (.inl (.inl (.inl z)))))
  have hInPre (z : Y) : x₁ (B.embInPre z) = x₂ (B.embInPre z) :=
    hr (.inr (.inr (.inl (.inl (.inr (.inl z))))))
  have hInPost (z : Y) : x₁ (B.embInPost z) = x₂ (B.embInPost z) :=
    hr (.inr (.inr (.inl (.inl (.inr (.inr z))))))
  have hOutPort (z : Y) : x₁ (B.embOutPort z) = x₂ (B.embOutPort z) :=
    hr (.inr (.inr (.inr (.inr z))))
  simp only [PairBlock.pairDeltaA, PairBlock.deltaAMid, PairBlock.deltaBR, Bank.eval_add,
    eval_polyLin, Bank.eval_lit, hInPort, hInPre, hInPost, hOutPort,
    eval_zCatL_indep_outPost B x₁ x₂ hr, eval_zCatR_indep_outPost B x₁ x₂ hr,
    eval_portOutRSum_indep_outPost B x₁ x₂ hr]

/-- `B.pairDeltaB` does not depend on `B.embOutPost`. -/
theorem eval_pairDeltaB_indep_outPost (y : Y) (x₁ x₂ : B.PairCore → Bool)
    (hr : ∀ r : PairRest B, x₁ (pairCoreSplit B (.inl r)) = x₂ (pairCoreSplit B (.inl r))) :
    Bank.eval (B.pairDeltaB y) x₁ = Bank.eval (B.pairDeltaB y) x₂ := by
  have hInPort (z : Y) : x₁ (B.embInPort z) = x₂ (B.embInPort z) :=
    hr (.inr (.inr (.inl (.inl (.inl z)))))
  have hInPre (z : Y) : x₁ (B.embInPre z) = x₂ (B.embInPre z) :=
    hr (.inr (.inr (.inl (.inl (.inr (.inl z))))))
  have hInPost (z : Y) : x₁ (B.embInPost z) = x₂ (B.embInPost z) :=
    hr (.inr (.inr (.inl (.inl (.inr (.inr z))))))
  have hOutPort (z : Y) : x₁ (B.embOutPort z) = x₂ (B.embOutPort z) :=
    hr (.inr (.inr (.inr (.inr z))))
  simp only [PairBlock.pairDeltaB, PairBlock.deltaAMid, PairBlock.deltaBR, Bank.eval_add,
    eval_polyLin, Bank.eval_lit, hInPort, hInPre, hInPost, hOutPort,
    eval_zCatL_indep_outPost B x₁ x₂ hr, eval_zCatR_indep_outPost B x₁ x₂ hr,
    eval_portOutRSum_indep_outPost B x₁ x₂ hr]

end SplitsAndIndependence

/-! ## 2. Pair Block Clifford circuits (`pairCPre`, `pairBefore`, `pairBoundary`) and `PauliTable`s -/

section CircuitsAndTables

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-- Apply rowwise Clifford programs on the catalyst rows of a single arity-`k + 1` physical site. -/
def siteRowProg (k : ℕ) (progs : SignResource.Rows k → Program (Fin (2 ^ (k + 1)))) :
    Program (ChoiBits (k + 1)) :=
  (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) (rowParallel k progs)).map
    (Layer.rename (physEquiv k).symm.toEmbedding)

theorem siteRowProg_clifford (k : ℕ) (progs : SignResource.Rows k → Program (Fin (2 ^ (k + 1))))
    (h : ∀ m, IsClifford (progs m)) :
    IsClifford (siteRowProg k progs) :=
  map_clifford _ (clifford_parallel _ _ (by simp [IsClifford]) (rowParallel_clifford k progs h))

/-- Apply `allHLayer` to `PortOut` of a single arity-`k + 1` physical site. -/
def sitePortOutHProg (k : ℕ) : Program (ChoiBits (k + 1)) :=
  (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
    ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))).map
    (Layer.rename (physEquiv k).symm.toEmbedding)

theorem sitePortOutHProg_clifford (k : ℕ) : IsClifford (sitePortOutHProg k) :=
  map_clifford _ (clifford_parallel _ _
    (clifford_parallel _ _ (by simp [IsClifford]) allHLayer_clifford) (by simp [IsClifford]))

/-! ### 2.1 `pairCPre` and `pairPrepKet` -/

/-- Step 1 of `pairCPre`: apply `uBell` on every left and right catalyst row. -/
def pairCPreStep1 : Program B.PairCore :=
  liftProgram (pairCoreEquiv B)
    (familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
      match c with
      | .inl i => siteRowProg (B.k0 i) (fun m => uBell (B.k0 i + 1) (TrackC2.rowOdd m))
      | .inr j => siteRowProg (B.k1 j) (fun m' => uBell (B.k1 j + 1) (TrackC2.rowOdd m')))

/-- Step 2 of `pairCPre`: apply `cKappa` on `Cat_L(i, m)` followed by `CNOT` copy to `Copy_L(i, m)`. -/
def pairCPreStep2 : Program B.PairCore :=
  liftProgram (leftCatCopyEquiv B)
    (familyProgram (LeftRowPairWire B) fun im =>
      parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        ([] : Program (Fin (2 ^ (B.k0 im.1 + 1)))) ++
      [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

/-- Step 3a of `pairCPre`: prepare the 3-party inner link `prepLink B.st0.boundary`. -/
def pairCPreStep3Link : Program B.PairCore :=
  liftProgram (inLinkEquiv B) (prepLink B.st0.boundary)

/-- Step 3b of `pairCPre`: apply `H` on `InPre` followed by `CNOT` copy `InPre → InPreCopy`. -/
def pairCPreStep3Copy : Program B.PairCore :=
  liftProgram (inPrePairEquiv B)
    (parallel [allHLayer Y] ([] : Program Y) ++ [cnotCopyLayer Y])

/-- Step 3 of `pairCPre`: inner link preparation plus `InPre` Hadamard and copy to `InPreCopy`. -/
def pairCPreStep3 : Program B.PairCore :=
  pairCPreStep3Link B ++ pairCPreStep3Copy B

/-- Step 4 of `pairCPre`: prepare the 2-party outer Choi link `prepChoi B.st1.boundary`. -/
def pairCPreStep4 : Program B.PairCore :=
  liftProgram (outChoiEquiv B) (prepChoi B.st1.boundary)

/-- Source wire `aR` in `PairNoProbes B` for probe `p : B.ProbeIdx`. -/
def probeSrcA (p : B.ProbeIdx) : PairNoProbes B :=
  .inl ⟨.inr p.val.1.1, .inr (p.val.1.2.1, posOfFin (B.rightSwapPair p.val.1).1)⟩

/-- Source wire `bR` in `PairNoProbes B` for probe `p : B.ProbeIdx`. -/
def probeSrcB (p : B.ProbeIdx) : PairNoProbes B :=
  .inl ⟨.inr p.val.1.1, .inr (p.val.1.2.1, posOfFin (B.rightSwapPair p.val.1).2)⟩

/-- Control wire `c₀` in `PairNoProbes B` for probe `p : B.ProbeIdx`. -/
def probeCtrl0 (p : B.ProbeIdx) : PairNoProbes B :=
  .inr (.inl (B.leftQuadWire0 p.val.2))

/-- Control wire `c₁` in `PairNoProbes B` for probe `p : B.ProbeIdx`. -/
def probeCtrl1 (p : B.ProbeIdx) : PairNoProbes B :=
  .inr (.inl (B.leftQuadWire1 p.val.2))

/-- Step 5 of `pairCPre`: prepare all 4-qubit probes and load `(aR, bR)` via `Scatter.layer`. -/
def pairCPreStep5 : Program B.PairCore :=
  (parallel ([] : Program (PairNoProbes B)) (probeBankPrep B.ProbeIdx) ++
    [Scatter.layer (probeBankSource (probeSrcA B) (probeSrcB B))]).map
    (Layer.rename (probesEquiv B).toEmbedding)

/-- Complete post-factory pre-switch Clifford program `pairCPre B : Program B.PairCore`. -/
def pairCPre : Program B.PairCore :=
  pairCPreStep1 B ++ pairCPreStep2 B ++ pairCPreStep3 B ++ pairCPreStep4 B ++ pairCPreStep5 B

theorem pairCPreStep1_clifford : IsClifford (pairCPreStep1 B) :=
  liftProgram_clifford _ <|
    familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
      cases c with
      | inl i => exact siteRowProg_clifford _ _ fun m => uBell_clifford _ _
      | inr j => exact siteRowProg_clifford _ _ fun m' => uBell_clifford _ _

theorem pairCPreStep2_clifford : IsClifford (pairCPreStep2 B) :=
  liftProgram_clifford _ <| familyProgram_clifford (LeftRowPairWire B) _ fun im =>
    clifford_append
      (clifford_parallel _ _ (cKappa_clifford _ _) (by simp [IsClifford]))
      cnotCopyLayer_clifford

theorem pairCPreStep3Link_clifford : IsClifford (pairCPreStep3Link B) :=
  liftProgram_clifford _ (prepLink_clifford B.st0.boundary_clifford)

theorem pairCPreStep3Copy_clifford : IsClifford (pairCPreStep3Copy B) :=
  liftProgram_clifford _ (clifford_append
    (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford]))
    cnotCopyLayer_clifford)

theorem pairCPreStep3_clifford : IsClifford (pairCPreStep3 B) :=
  clifford_append (pairCPreStep3Link_clifford B) (pairCPreStep3Copy_clifford B)

theorem pairCPreStep4_clifford : IsClifford (pairCPreStep4 B) :=
  liftProgram_clifford _ (prepChoi_clifford B.st1.boundary_clifford)

theorem pairCPreStep5_clifford : IsClifford (pairCPreStep5 B) :=
  map_clifford _ <| clifford_append
    (clifford_parallel _ _ (by simp [IsClifford]) (probeBankPrep_clifford B.ProbeIdx))
    (scatter_clifford _)

theorem pairCPre_clifford : IsClifford (pairCPre B) :=
  clifford_append
    (clifford_append
      (clifford_append
        (clifford_append (pairCPreStep1_clifford B) (pairCPreStep2_clifford B))
        (pairCPreStep3_clifford B))
      (pairCPreStep4_clifford B))
    (pairCPreStep5_clifford B)

/-- Prepared Pair Block resource ket after `pairCPre B` and cubic switch `B.pairSwitchPoly`. -/
def pairPrepKet : Ket B.PairCore :=
  NativeBank.action B.pairSwitchPoly
    (run (pairCPre B) (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B))))

/-! ### 2.2 `pairBefore` (pre-bank Clifford program on `Y ⊕ B.PairCore`, never touching `embOutPost`) -/

/-- Step 1 of `pairBefore`: `cKappaInv` on `Cat_L(i, m)` and `allHLayer` on `Copy_L(i, m)`. -/
def pairBeforeStep1 : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftCatCopyEquiv B))
    (familyProgram (LeftRowPairWire B) fun im =>
      parallel (cKappaInv (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        [allHLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

/-- Step 2 of `pairBefore`: `allHLayer Y` on `InPre` and `allHLayer Y` on `InPreCopy`. -/
def pairBeforeStep2 : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (inPrePairEquiv B)) (parallel [allHLayer Y] [allHLayer Y])

/-- Scatter `Y_in → PortIn_L`. -/
def pairBeforeScatterL : Program (Y ⊕ B.PairCore) :=
  liftProgram (leftPortInEquiv B)
    [Scatter.layer (fun ir : LeftPortInWire B => some (B.var0 ir.1 ir.2))]

/-- Parallel `allHLayer` on `PortOut_L`. -/
def pairBeforePortOutHL : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (pairCoreEquiv B))
    (familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
      match c with
      | .inl i => sitePortOutHProg (B.k0 i)
      | .inr _ => [])

/-- Coherent Bell measurement on `(Y_in, InPort)`. -/
def pairBeforeBellL : Program (Y ⊕ B.PairCore) :=
  liftProgram (inBellEquiv B) (bellMeasure Y)

/-- Step 3 of `pairBefore`: `Scatter Y → PortIn_L`, `H(PortOut_L)`, `bellMeasure(Y, InPort)`. -/
def pairBeforeStep3 : Program (Y ⊕ B.PairCore) :=
  pairBeforeScatterL B ++ pairBeforePortOutHL B ++ pairBeforeBellL B

/-- Scatter `InPost → PortIn_R`. -/
def pairBeforeScatterR : Program (Y ⊕ B.PairCore) :=
  liftProgram (rightPortInEquiv B)
    [Scatter.layer (fun jr : RightPortInWire B => some (B.var1 jr.1 jr.2))]

/-- Parallel `allHLayer` on `PortOut_R`. -/
def pairBeforePortOutHR : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (pairCoreEquiv B))
    (familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
      match c with
      | .inl _ => []
      | .inr j => sitePortOutHProg (B.k1 j))

/-- Coherent Bell measurement on `(InPost, OutPort)`. -/
def pairBeforeBellR : Program (Y ⊕ B.PairCore) :=
  liftProgram (outBellEquiv B) (bellMeasure Y)

/-- Step 4 of `pairBefore`: `Scatter InPost → PortIn_R`, `H(PortOut_R)`, `bellMeasure(InPost, OutPort)`. -/
def pairBeforeStep4 : Program (Y ⊕ B.PairCore) :=
  pairBeforeScatterR B ++ pairBeforePortOutHR B ++ pairBeforeBellR B

/-- Complete pre-bank Clifford program `pairBefore B : Program (Y ⊕ B.PairCore)`. -/
def pairBefore : Program (Y ⊕ B.PairCore) :=
  pairBeforeStep1 B ++ pairBeforeStep2 B ++ pairBeforeStep3 B ++ pairBeforeStep4 B

theorem pairBeforeStep1_clifford : IsClifford (pairBeforeStep1 B) :=
  liftProgram_clifford _ <| familyProgram_clifford (LeftRowPairWire B) _ fun _ =>
    clifford_parallel _ _ (cKappaInv_clifford _ _) allHLayer_clifford

theorem pairBeforeStep2_clifford : IsClifford (pairBeforeStep2 B) :=
  liftProgram_clifford _ (clifford_parallel _ _ allHLayer_clifford allHLayer_clifford)

theorem pairBeforeStep3_clifford : IsClifford (pairBeforeStep3 B) :=
  clifford_append
    (clifford_append
      (liftProgram_clifford _ (scatter_clifford _))
      (liftProgram_clifford _ <|
        familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
          cases c with
          | inl i => exact sitePortOutHProg_clifford (B.k0 i)
          | inr _ => simp [IsClifford]))
    (liftProgram_clifford _ bellMeasure_clifford)

theorem pairBeforeStep4_clifford : IsClifford (pairBeforeStep4 B) :=
  clifford_append
    (clifford_append
      (liftProgram_clifford _ (scatter_clifford _))
      (liftProgram_clifford _ <|
        familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
          cases c with
          | inl _ => simp [IsClifford]
          | inr j => exact sitePortOutHProg_clifford (B.k1 j)))
    (liftProgram_clifford _ bellMeasure_clifford)

theorem pairBefore_clifford : IsClifford (pairBefore B) :=
  clifford_append
    (clifford_append
      (clifford_append (pairBeforeStep1_clifford B) (pairBeforeStep2_clifford B))
      (pairBeforeStep3_clifford B))
    (pairBeforeStep4_clifford B)

/-! ### 2.3 `pairBoundaryCore`, `pairBoundary`, `PauliTable`s, and `FixedOn` lemmas -/

/-- Equivalence placing `PairAux B` on the left of `B.PairCore`. -/
def pairCoreAuxEquiv : PairAux B ⊕ ParallelChoi B.catArity ≃ B.PairCore :=
  (Equiv.sumComm (PairAux B) (ParallelChoi B.catArity)).trans (pairCoreEquiv B)

/-- Post-bank boundary Clifford on `ParallelChoi B.catArity`: `cKappa` on every left and right catalyst row. -/
def pairBoundaryChoi : Program (ParallelChoi B.catArity) :=
  familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
    match c with
    | .inl i => siteRowProg (B.k0 i) (fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m))
    | .inr j => siteRowProg (B.k1 j) (fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))

/-- Post-bank boundary Clifford on `PairAux B`: `H` on `Copy_L`, `InPre`, `InPreCopy`, `Probes`;
identity elsewhere. -/
def pairBoundaryAux : Program (PairAux B) :=
  parallel [allHLayer B.LeftCatWire]
    (parallel
      (parallel
        (parallel ([] : Program Y) (parallel [allHLayer Y] ([] : Program Y)))
        [allHLayer Y])
      (parallel [allHLayer (B.ProbeIdx × Fin 4)] ([] : Program (Y ⊕ Y))))

/-- Post-bank boundary Clifford on `B.PairCore`. -/
def pairBoundaryCore : Program B.PairCore :=
  liftProgram (pairCoreEquiv B) (pairBoundaryChoi B) ++
    liftProgram (pairCoreAuxEquiv B) (pairBoundaryAux B)

/-- Post-bank boundary Clifford on `Y ⊕ B.PairCore` (identity on input `Y`). -/
def pairBoundary : Program (Y ⊕ B.PairCore) :=
  parallel ([] : Program Y) (pairBoundaryCore B)

theorem pairBoundaryChoi_clifford : IsClifford (pairBoundaryChoi B) :=
  familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
    cases c with
    | inl i => exact siteRowProg_clifford _ _ fun m => cKappa_clifford _ _
    | inr j => exact siteRowProg_clifford _ _ fun m' => cKappa_clifford _ _

theorem pairBoundaryAux_clifford : IsClifford (pairBoundaryAux B) :=
  clifford_parallel _ _ allHLayer_clifford
    (clifford_parallel _ _
      (clifford_parallel _ _
        (clifford_parallel _ _ (by simp [IsClifford])
          (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford])))
        allHLayer_clifford)
      (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford])))

theorem pairBoundaryCore_clifford : IsClifford (pairBoundaryCore B) :=
  clifford_append
    (liftProgram_clifford (pairCoreEquiv B) (pairBoundaryChoi_clifford B))
    (liftProgram_clifford (pairCoreAuxEquiv B) (pairBoundaryAux_clifford B))

theorem pairBoundary_clifford : IsClifford (pairBoundary B) :=
  clifford_parallel _ _ (by simp [IsClifford]) (pairBoundaryCore_clifford B)

/-- Local `PauliTable` for a single site's catalyst `cKappa` boundary program. -/
def siteCKappaTable (k : ℕ) :
    PauliTable (ChoiBits (k + 1))
      (siteRowProg k (fun m => cKappa (k + 1) (TrackC2.rowOdd m))) :=
  ((PauliTable.nil (Fin (k + 1) ⊕ Fin (k + 1))).parallel (rowParallelCKappaTable k)).rename
    (physEquiv k).symm

private theorem siteCKappaTable_fixedOn_inl (k : ℕ) (p : Fin (k + 1) ⊕ Fin (k + 1)) :
    FixedOn (siteCKappaTable k) (.inl p) :=
  rename_fixedOn (physEquiv k).symm (parallel_fixedOn_inl (nil_fixedOn _ p))

/-- Exact `PauliTable` for `pairBoundaryChoi B`. -/
def pairBoundaryChoiTable : PauliTable (ParallelChoi B.catArity) (pairBoundaryChoi B) :=
  familyProgram_pauliTable (W := fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
    match c with
    | .inl i => siteCKappaTable (B.k0 i)
    | .inr j => siteCKappaTable (B.k1 j)

/-- Exact `PauliTable` for `pairBoundaryAux B`. -/
def pairBoundaryAuxTable : PauliTable (PairAux B) (pairBoundaryAux B) :=
  (PauliTable.allH B.LeftCatWire).parallel
    ((((PauliTable.nil Y).parallel ((PauliTable.allH Y).parallel (PauliTable.nil Y))).parallel
      (PauliTable.allH Y)).parallel
      ((PauliTable.allH (B.ProbeIdx × Fin 4)).parallel (PauliTable.nil (Y ⊕ Y))))

/-- Exact `PauliTable` for `pairBoundaryCore B`. -/
def pairBoundaryCoreTable : PauliTable B.PairCore (pairBoundaryCore B) :=
  (liftProgram_pauliTable (pairCoreEquiv B) (pairBoundaryChoiTable B)).append
    (liftProgram_pauliTable (pairCoreAuxEquiv B) (pairBoundaryAuxTable B))

/-- Exact `PauliTable` for `pairBoundary B`. -/
def pairBoundaryTable : PauliTable (Y ⊕ B.PairCore) (pairBoundary B) :=
  (PauliTable.nil Y).parallel (pairBoundaryCoreTable B)

private theorem pairBoundaryCoreTable_fixedOn_aux {a : PairAux B}
    (h : FixedOn (pairBoundaryAuxTable B) a) :
    FixedOn (pairBoundaryCoreTable B) (.inr a) :=
  append_fixedOn
    (liftProgram_pauliTable_fixedOn (pairCoreEquiv B) (pairBoundaryChoiTable B) a)
    (liftProgram_pauliTable_fixedOn_inl (pairCoreAuxEquiv B) h)

private theorem pairBoundaryCoreTable_fixedOn_choi {c : ParallelChoi B.catArity}
    (h : FixedOn (pairBoundaryChoiTable B) c) :
    FixedOn (pairBoundaryCoreTable B) (.inl c) :=
  append_fixedOn
    (liftProgram_pauliTable_fixedOn_inl (pairCoreEquiv B) h)
    (liftProgram_pauliTable_fixedOn (pairCoreAuxEquiv B) (pairBoundaryAuxTable B) c)

theorem pairBoundaryCoreTable_fixedOn_outPost (y : Y) :
    FixedOn (pairBoundaryCoreTable B) (B.embOutPost y) :=
  pairBoundaryCoreTable_fixedOn_aux B <|
    parallel_fixedOn_inr <| parallel_fixedOn_inr <| parallel_fixedOn_inr (nil_fixedOn (Y ⊕ Y) (.inr y))

theorem pairBoundaryCoreTable_fixedOn_outPort (y : Y) :
    FixedOn (pairBoundaryCoreTable B) (B.embOutPort y) :=
  pairBoundaryCoreTable_fixedOn_aux B <|
    parallel_fixedOn_inr <| parallel_fixedOn_inr <| parallel_fixedOn_inr (nil_fixedOn (Y ⊕ Y) (.inl y))

theorem pairBoundaryCoreTable_fixedOn_inPort (y : Y) :
    FixedOn (pairBoundaryCoreTable B) (B.embInPort y) :=
  pairBoundaryCoreTable_fixedOn_aux B <|
    parallel_fixedOn_inr <| parallel_fixedOn_inl <| parallel_fixedOn_inl <|
      parallel_fixedOn_inl (nil_fixedOn Y y)

theorem pairBoundaryCoreTable_fixedOn_inPost (y : Y) :
    FixedOn (pairBoundaryCoreTable B) (B.embInPost y) :=
  pairBoundaryCoreTable_fixedOn_aux B <|
    parallel_fixedOn_inr <| parallel_fixedOn_inl <| parallel_fixedOn_inl <|
      parallel_fixedOn_inr <| parallel_fixedOn_inr (nil_fixedOn Y y)

theorem pairBoundaryCoreTable_fixedOn_portInL (i : B.I0) (r : Fin (B.k0 i + 1)) :
    FixedOn (pairBoundaryCoreTable B) (B.embPortInL i r) :=
  pairBoundaryCoreTable_fixedOn_choi B <| by
    unfold pairBoundaryChoiTable
    exact familyProgram_pauliTable_fixedOn _ (siteCKappaTable_fixedOn_inl (B.k0 i) (.inl r))

theorem pairBoundaryCoreTable_fixedOn_portOutL (i : B.I0) (r : Fin (B.k0 i + 1)) :
    FixedOn (pairBoundaryCoreTable B) (B.embPortOutL i r) :=
  pairBoundaryCoreTable_fixedOn_choi B <| by
    unfold pairBoundaryChoiTable
    exact familyProgram_pauliTable_fixedOn _ (siteCKappaTable_fixedOn_inl (B.k0 i) (.inr r))

theorem pairBoundaryCoreTable_fixedOn_portInR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
    FixedOn (pairBoundaryCoreTable B) (B.embPortInR j r') :=
  pairBoundaryCoreTable_fixedOn_choi B <| by
    unfold pairBoundaryChoiTable
    exact familyProgram_pauliTable_fixedOn _ (siteCKappaTable_fixedOn_inl (B.k1 j) (.inl r'))

theorem pairBoundaryCoreTable_fixedOn_portOutR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
    FixedOn (pairBoundaryCoreTable B) (B.embPortOutR j r') :=
  pairBoundaryCoreTable_fixedOn_choi B <| by
    unfold pairBoundaryChoiTable
    exact familyProgram_pauliTable_fixedOn _ (siteCKappaTable_fixedOn_inl (B.k1 j) (.inr r'))

theorem pairBoundaryTable_fixedOn_inl (y : Y) :
    FixedOn (pairBoundaryTable B) (.inl y) :=
  parallel_fixedOn_inl (nil_fixedOn Y y)

theorem pairBoundaryTable_fixedOn_outPost (y : Y) :
    FixedOn (pairBoundaryTable B) (.inr (B.embOutPost y)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_outPost B y)

theorem pairBoundaryTable_fixedOn_outPort (y : Y) :
    FixedOn (pairBoundaryTable B) (.inr (B.embOutPort y)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_outPort B y)

theorem pairBoundaryTable_fixedOn_inPort (y : Y) :
    FixedOn (pairBoundaryTable B) (.inr (B.embInPort y)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_inPort B y)

theorem pairBoundaryTable_fixedOn_inPost (y : Y) :
    FixedOn (pairBoundaryTable B) (.inr (B.embInPost y)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_inPost B y)

theorem pairBoundaryTable_fixedOn_portInL (i : B.I0) (r : Fin (B.k0 i + 1)) :
    FixedOn (pairBoundaryTable B) (.inr (B.embPortInL i r)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_portInL B i r)

theorem pairBoundaryTable_fixedOn_portOutL (i : B.I0) (r : Fin (B.k0 i + 1)) :
    FixedOn (pairBoundaryTable B) (.inr (B.embPortOutL i r)) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_portOutL B i r)

theorem pairBoundaryTable_fixedOn_portInR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
    FixedOn (pairBoundaryTable B) (.inr (B.embPortInR j r')) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_portInR B j r')

theorem pairBoundaryTable_fixedOn_portOutR (j : B.I1) (r' : Fin (B.k1 j + 1)) :
    FixedOn (pairBoundaryTable B) (.inr (B.embPortOutR j r')) :=
  parallel_fixedOn_inr (pairBoundaryCoreTable_fixedOn_portOutR B j r')

end CircuitsAndTables

/-! ## 3. Polynomial and Boolean evaluation bridges -/

section PolyBridges

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

private theorem maskPositions_nodup (n : ℕ) (m : BitMask n) :
    (SiteCompiler.maskPositions n m).Nodup :=
  (SiteCompiler.mask_sublist n m).nodup (List.nodup_finRange n)

private theorem mem_maskPositions_iff_maskIndicator (n : ℕ) (m : BitMask n) (r : Fin n) :
    r ∈ SiteCompiler.maskPositions n m ↔ maskIndicator n m r = true := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    rcases m with ⟨pick, rest⟩
    cases r using Fin.cases with
    | zero =>
      cases pick
      · simp [SiteCompiler.maskPositions, maskIndicator]
      · simp [SiteCompiler.maskPositions, maskIndicator]
    | succ j =>
      cases pick
      · simp [SiteCompiler.maskPositions, maskIndicator, ih rest j]
      · simp [SiteCompiler.maskPositions, maskIndicator, ih rest j]

private theorem controlWord_snd_xor (n : ℕ) (x y : Fin n → Bool) (m : BitMask n) :
    (controlWord n (fun r => xor (x r) (y r)) false false m).2 =
      xor (controlWord n x false false m).2 (controlWord n y false false m).2 := by
  simp only [controlWord_snd_eq_maskPositions]
  generalize SiteCompiler.maskPositions n m = ls
  induction ls with
  | nil => rfl
  | cons r ls ih =>
    simp only [List.foldr_cons, ih]
    cases x r <;> cases y r <;>
      cases ls.foldr (fun r acc => xor (x r) acc) false <;>
      cases ls.foldr (fun r acc => xor (y r) acc) false <;> rfl

private theorem prod_phase_monomials (p : Bank.Poly Y) (x : Y → Bool) :
    (∏ i : Fin p.length, Slots.phase ((p[i]).all x)) = Slots.phase (Bank.eval p x) := by
  induction p with
  | nil => simp [Bank.eval, Slots.phase]
  | cons t p ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    change Slots.phase (t.all x) * (∏ i : Fin p.length, Slots.phase ((p[i]).all x)) =
      Slots.phase (xor (t.all x) (Bank.eval p x))
    rw [ih, phase_xor_k]

private theorem list_ofFn_var0_all (i : B.I0) (x : Y → Bool) :
    (List.ofFn (x ∘ B.var0 i)).all id = (B.p0[i]).all x := by
  have heq : List.ofFn (x ∘ B.var0 i) = (B.p0[i]).map x := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, ← B.arity0_eq i]; rfl
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, PairBlock.var0]
  rw [heq, List.all_map]
  rfl

private theorem list_ofFn_var1_all (j : B.I1) (x : Y → Bool) :
    (List.ofFn (x ∘ B.var1 j)).all id = (B.p1[j]).all x := by
  have heq : List.ofFn (x ∘ B.var1 j) = (B.p1[j]).map x := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, ← B.arity1_eq j]; rfl
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, PairBlock.var1]
  rw [heq, List.all_map]
  rfl

private theorem prod_p0_phase (x : Y → Bool) :
    (∏ i : B.I0, Slots.phase ((List.ofFn (x ∘ B.var0 i)).all id)) =
      Slots.phase B.c0 * Slots.phase (Bank.eval B.st0.bank x) := by
  simp_rw [list_ofFn_var0_all, prod_phase_monomials]
  have hs := eval_polyStripEmpty B.st0.bank x
  change Bank.eval B.st0.bank x = xor B.c0 (Bank.eval B.p0 x) at hs
  rw [hs, phase_xor_k, ← mul_assoc, phase_sq_k, one_mul]

private theorem prod_p1_phase (x : Y → Bool) :
    (∏ j : B.I1, Slots.phase ((List.ofFn (x ∘ B.var1 j)).all id)) =
      Slots.phase B.c1 * Slots.phase (Bank.eval B.st1.bank x) := by
  simp_rw [list_ofFn_var1_all, prod_phase_monomials]
  have hs := eval_polyStripEmpty B.st1.bank x
  change Bank.eval B.st1.bank x = xor B.c1 (Bank.eval B.p1 x) at hs
  rw [hs, phase_xor_k, ← mul_assoc, phase_sq_k, one_mul]

/-- Left `PortOut` Z-kickback sum on wire `y`. -/
def portOutLSum (y : Y) : Bank.Poly B.PairCore :=
  polySum ((Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList.map fun ir =>
    if B.var0 ir.1 ir.2 = y then Bank.lit (B.embPortOutL ir.1 ir.2) else [])

private theorem eval_pairBCancel_eq (bIn β₀ : Y → Bool) (c : B.PairCore → Bool) (y : Y) :
    Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun z => polyConst (bIn z)) y) (Sum.elim β₀ c) =
      xor (xor (bIn y) (β₀ y)) (Bank.eval (portOutLSum B y) c) := by
  simp only [PairBlock.pairBCancel, portOutLSum, Bank.eval_add, eval_polyConst, Bank.eval_lit,
    Sum.elim_inl, eval_sum_map]
  congr 1
  generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
  induction ls with
  | nil => rfl
  | cons ir ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    split_ifs
    · simp only [Bank.eval_lit, Sum.elim_inr]
    · rfl

private theorem prod_portOutL_charY (c : B.PairCore → Bool) (x : Y → Bool) :
    (∏ i : B.I0, charY (fun r => c (B.embPortOutL i r)) (x ∘ B.var0 i)) =
      charY (fun y => Bank.eval (portOutLSum B y) c) x := by
  have hlhs :
      (∏ i : B.I0, charY (fun r => c (B.embPortOutL i r)) (x ∘ B.var0 i)) =
        ∏ ir : (i : B.I0) × Fin (B.k0 i + 1), Slots.phase (c (B.embPortOutL ir.1 ir.2) && x (B.var0 ir.1 ir.2)) := by
    rw [Fintype.prod_sigma]
    rfl
  rw [hlhs]
  unfold charY
  have hrhs (y : Y) :
      Slots.phase (Bank.eval (portOutLSum B y) c && x y) =
        ∏ ir : (i : B.I0) × Fin (B.k0 i + 1),
          if B.var0 ir.1 ir.2 = y then Slots.phase (c (B.embPortOutL ir.1 ir.2) && x y) else 1 := by
    cases hx : x y
    · simp [Slots.phase]
    · simp only [Bool.and_true, portOutLSum, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro ir _
      split_ifs
      · simp only [Bank.eval_lit]
      · simp [Bank.eval, Slots.phase]
  simp_rw [hrhs]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro ir _
  symm
  rw [Finset.prod_eq_single (B.var0 ir.1 ir.2)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private theorem prod_portOutR_charY (c : B.PairCore → Bool) (x : Y → Bool) :
    (∏ j : B.I1, charY (fun r' => c (B.embPortOutR j r')) (x ∘ B.var1 j)) =
      charY (fun y => Bank.eval (B.portOutRSum y) c) x := by
  have hlhs :
      (∏ j : B.I1, charY (fun r' => c (B.embPortOutR j r')) (x ∘ B.var1 j)) =
        ∏ jr : (j : B.I1) × Fin (B.k1 j + 1), Slots.phase (c (B.embPortOutR jr.1 jr.2) && x (B.var1 jr.1 jr.2)) := by
    rw [Fintype.prod_sigma]
    rfl
  rw [hlhs]
  unfold charY
  have hrhs (y : Y) :
      Slots.phase (Bank.eval (B.portOutRSum y) c && x y) =
        ∏ jr : (j : B.I1) × Fin (B.k1 j + 1),
          if B.var1 jr.1 jr.2 = y then Slots.phase (c (B.embPortOutR jr.1 jr.2) && x y) else 1 := by
    cases hx : x y
    · simp [Slots.phase]
    · simp only [Bool.and_true, PairBlock.portOutRSum, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro jr _
      split_ifs
      · simp only [Bank.eval_lit]
      · simp [Bank.eval, Slots.phase]
  simp_rw [hrhs]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro jr _
  symm
  rw [Finset.prod_eq_single (B.var1 jr.1 jr.2)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private theorem prod_wordLiveReadSign_eq_charY_zCatL (c : B.PairCore → Bool) (x : Y → Bool) :
    (∏ i : B.I0, wordLiveReadSign (B.k0 i) (x ∘ B.var0 i)
      (fun m => q0 (B.k0 i + 1) (fun u => c (B.embCatL i m u)))) =
      charY (fun y => Bank.eval (B.zCatL y) c) x := by
  have hlhs :
      (∏ i : B.I0, wordLiveReadSign (B.k0 i) (x ∘ B.var0 i)
        (fun m => q0 (B.k0 i + 1) (fun u => c (B.embCatL i m u)))) =
      ∏ imr : (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1),
        if imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
          Slots.phase (q0 (B.k0 imr.1 + 1) (fun u => c (B.embCatL imr.1 imr.2.1 u)) && x (B.var0 imr.1 imr.2.2))
        else 1 := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    rw [wordLiveReadSign_eq_charY, charY, Fintype.prod_prod_type, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro r _
    cases hx : x (B.var0 i r)
    · simp [Function.comp_apply, hx, Slots.phase]
    · simp only [Function.comp_apply, hx, Bool.and_true, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro m _
      have hmem := mem_maskPositions_iff_maskIndicator (B.k0 i + 1) m.val r
      by_cases hr : r ∈ SiteCompiler.maskPositions (B.k0 i + 1) m.val
      · rw [ite_eq_left hr, hmem.mp hr, Bool.and_true]
      · rw [ite_eq_right hr, Bool.eq_false_iff.mpr (mt hmem.mpr hr), Bool.and_false]
        rfl
  rw [hlhs]
  unfold charY
  have hrhs (y : Y) :
      Slots.phase (Bank.eval (B.zCatL y) c && x y) =
        ∏ imr : (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1),
          if B.var0 imr.1 imr.2.2 = y ∧
              imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
            Slots.phase (q0 (B.k0 imr.1 + 1) (fun u => c (B.embCatL imr.1 imr.2.1 u)) && x y)
          else 1 := by
    cases hx : x y
    · simp [Slots.phase]
    · simp only [Bool.and_true, PairBlock.zCatL, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro imr _
      split_ifs
      · simp only [eval_polyQ0, Bank.eval_lit]
      · simp [Bank.eval, Slots.phase]
  simp_rw [hrhs]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro imr _
  symm
  rw [Finset.prod_eq_single (B.var0 imr.1 imr.2.2)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private theorem prod_wordLiveReadSign_eq_charY_zCatR (c : B.PairCore → Bool) (x : Y → Bool) :
    (∏ j : B.I1, wordLiveReadSign (B.k1 j) (x ∘ B.var1 j)
      (fun m' => q0 (B.k1 j + 1)
        (fun v => xor (c (B.embCatR j m' v))
          (lin (cKappaA (B.k1 j + 1) (TrackC2.rowOdd m'))
            (fun w => Bank.eval (B.probeErr j m' w) c) v)))) =
      charY (fun y => Bank.eval (B.zCatR y) c) x := by
  have heff (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (v : Fin (2 ^ (B.k1 j + 1))) :
      Bank.eval (B.pairCatREff j m' v) c =
        xor (c (B.embCatR j m' v))
          (lin (cKappaA (B.k1 j + 1) (TrackC2.rowOdd m'))
            (fun w => Bank.eval (B.probeErr j m' w) c) v) := by
    simp only [PairBlock.pairCatREff, Bank.eval_add, Bank.eval_lit, eval_polyLin]
    rfl
  have hlhs :
      (∏ j : B.I1, wordLiveReadSign (B.k1 j) (x ∘ B.var1 j)
        (fun m' => q0 (B.k1 j + 1) (fun v => Bank.eval (B.pairCatREff j m' v) c))) =
      ∏ jmr : (j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1),
        if jmr.2.2 ∈ SiteCompiler.maskPositions (B.k1 jmr.1 + 1) jmr.2.1.val then
          Slots.phase (q0 (B.k1 jmr.1 + 1) (fun v => Bank.eval (B.pairCatREff jmr.1 jmr.2.1 v) c) &&
            x (B.var1 jmr.1 jmr.2.2))
        else 1 := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j _
    rw [wordLiveReadSign_eq_charY, charY, Fintype.prod_prod_type, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro r _
    cases hx : x (B.var1 j r)
    · simp [Function.comp_apply, hx, Slots.phase]
    · simp only [Function.comp_apply, hx, Bool.and_true, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro m' _
      have hmem := mem_maskPositions_iff_maskIndicator (B.k1 j + 1) m'.val r
      by_cases hr : r ∈ SiteCompiler.maskPositions (B.k1 j + 1) m'.val
      · rw [ite_eq_left hr, hmem.mp hr, Bool.and_true]
      · rw [ite_eq_right hr, Bool.eq_false_iff.mpr (mt hmem.mpr hr), Bool.and_false]
        rfl
  simp_rw [← heff]
  rw [hlhs]
  unfold charY
  have hrhs (y : Y) :
      Slots.phase (Bank.eval (B.zCatR y) c && x y) =
        ∏ jmr : (j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1),
          if B.var1 jmr.1 jmr.2.2 = y ∧
              jmr.2.2 ∈ SiteCompiler.maskPositions (B.k1 jmr.1 + 1) jmr.2.1.val then
            Slots.phase (q0 (B.k1 jmr.1 + 1) (fun v => Bank.eval (B.pairCatREff jmr.1 jmr.2.1 v) c) && x y)
          else 1 := by
    cases hx : x y
    · simp [Slots.phase]
    · simp only [Bool.and_true, PairBlock.zCatR, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro jmr _
      split_ifs
      · simp only [eval_polyQ0]
      · simp [Bank.eval, Slots.phase]
  simp_rw [hrhs]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro jmr _
  symm
  rw [Finset.prod_eq_single (B.var1 jmr.1 jmr.2.2)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private theorem eval_pairSwitchProbePoly_eq_probeBankCCZ (x : B.PairCore → Bool) :
    Bank.eval B.pairSwitchProbePoly x =
      Bank.eval (probeBankCCZPoly (probeCtrl0 B) (probeCtrl1 B)) (x ∘ probesEquiv B) := by
  unfold PairBlock.pairSwitchProbePoly probeBankCCZPoly
  generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rw [List.flatMap_cons, List.flatMap_cons, Bank.eval_add, Bank.eval_add, ih]
    rfl

private theorem phase_pairSwitchProbePoly_eq_leftCatUF (x : B.PairCore → Bool) :
    Slots.phase (Bank.eval B.pairSwitchProbePoly x) =
      ∏ im : LeftRowIdx B, ∏ w : Fin (2 ^ (B.k0 im.1 + 1)),
        Slots.phase (x (B.embCopyL ⟨im.1, im.2, w⟩) &&
          Bank.eval (B.pairProbeG id im.1 im.2 w) x) := by
  have hlhs :
      Slots.phase (Bank.eval B.pairSwitchProbePoly x) =
        ∏ p : B.ProbeIdx,
          Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) && x (B.embProbe p 0) && x (B.embProbe p 1)) *
            Slots.phase (x (B.embCopyL (B.leftQuadWire1 p.val.2)) && x (B.embProbe p 2) && x (B.embProbe p 3)) := by
    unfold PairBlock.pairSwitchProbePoly
    have go (ls : List B.ProbeIdx) :
        Slots.phase (Bank.eval (ls.flatMap fun p : B.ProbeIdx =>
          [[B.embCopyL (B.leftQuadWire0 p.val.2), B.embProbe p 0, B.embProbe p 1],
           [B.embCopyL (B.leftQuadWire1 p.val.2), B.embProbe p 2, B.embProbe p 3]]) x) =
          (ls.map fun p =>
            Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) && x (B.embProbe p 0) && x (B.embProbe p 1)) *
              Slots.phase (x (B.embCopyL (B.leftQuadWire1 p.val.2)) && x (B.embProbe p 2) && x (B.embProbe p 3))).prod := by
      induction ls with
      | nil => simp [Bank.eval, Slots.phase]
      | cons p ls ih =>
        rw [List.flatMap_cons, Bank.eval_add, phase_xor_k, ih, List.map_cons, List.prod_cons]
        congr 1
        simp only [Bank.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
          Bool.and_true, Bool.xor_false, phase_xor_k, Bool.and_assoc]
    rw [go, Finset.prod_map_toList]
  have hrhs_wire (lw : B.LeftCatWire) :
      Slots.phase (x (B.embCopyL lw) && Bank.eval (B.pairProbeG id lw.1 lw.2.1 lw.2.2) x) =
        ∏ p : B.ProbeIdx,
          (if B.leftQuadWire0 p.val.2 = lw then
            Slots.phase (x (B.embCopyL lw) && x (B.embProbe p 0) && x (B.embProbe p 1)) else 1) *
          (if B.leftQuadWire1 p.val.2 = lw then
            Slots.phase (x (B.embCopyL lw) && x (B.embProbe p 2) && x (B.embProbe p 3)) else 1) := by
    cases hxc : x (B.embCopyL lw)
    · simp [Slots.phase]
    · simp only [Bool.true_and, PairBlock.pairProbeG, eval_sum_map, Bank.eval_add,
        phase_foldr_xor_k, Finset.prod_map_toList, id_eq]
      apply Finset.prod_congr rfl
      intro p _
      rw [phase_xor_k]
      congr 1
      · split_ifs <;> simp [Bank.eval, Slots.phase]
      · split_ifs <;> simp [Bank.eval, Slots.phase]
  rw [hlhs]
  have hrhs_pack :
      (∏ im : LeftRowIdx B, ∏ w : Fin (2 ^ (B.k0 im.1 + 1)),
        Slots.phase (x (B.embCopyL ⟨im.1, im.2, w⟩) &&
          Bank.eval (B.pairProbeG id im.1 im.2 w) x)) =
      ∏ lw : B.LeftCatWire,
        Slots.phase (x (B.embCopyL lw) && Bank.eval (B.pairProbeG id lw.1 lw.2.1 lw.2.2) x) := by
    let eW : ((im : LeftRowIdx B) × Fin (2 ^ (B.k0 im.1 + 1))) ≃ B.LeftCatWire :=
      ⟨fun ⟨⟨i, m⟩, w⟩ => ⟨i, m, w⟩, fun ⟨i, m, w⟩ => ⟨⟨i, m⟩, w⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    rw [← Equiv.prod_comp eW]
    symm
    rw [Fintype.prod_sigma]
    rfl
  rw [hrhs_pack]
  simp_rw [hrhs_wire]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  rw [Finset.prod_mul_distrib, Finset.prod_eq_single (B.leftQuadWire0 p.val.2),
    Finset.prod_eq_single (B.leftQuadWire1 p.val.2)]
  · simp
  · intro lw _ hne; simp [Ne.symm hne]
  · simp
  · intro lw _ hne; simp [Ne.symm hne]
  · simp

/-- Probe-free quadratic shift `G_inPre(w)` on `InPreCopy w` from `pairSwitchInPrePoly`. -/
def inPreG (w : Y) (x : B.PairCore → Bool) : Bool :=
  Bank.eval (polySum (Finset.univ.toList.map fun r : B.RightSwapTerm =>
    if B.inPreActive r.1 r.2.1 w then
      [[B.embCatR r.1 r.2.1 (B.rightSwapPair r).1, B.embCatR r.1 r.2.1 (B.rightSwapPair r).2]]
    else [])) x

private theorem phase_pairSwitchInPrePoly_eq_inPreUF (x : B.PairCore → Bool) :
    Slots.phase (Bank.eval B.pairSwitchInPrePoly x) =
      ∏ w : Y, Slots.phase (x (B.embInPreCopy w) && inPreG B w x) := by
  have hlhs :
      Slots.phase (Bank.eval B.pairSwitchInPrePoly x) =
        ∏ rw : B.RightSwapTerm × Y,
          if B.inPreActive rw.1.1 rw.1.2.1 rw.2 then
            Slots.phase (x (B.embInPreCopy rw.2) &&
              x (B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).1) &&
              x (B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).2))
          else 1 := by
    unfold PairBlock.pairSwitchInPrePoly
    have go (ls : List (B.RightSwapTerm × Y)) :
        Slots.phase (Bank.eval (ls.flatMap fun rw =>
          if B.inPreActive rw.1.1 rw.1.2.1 rw.2 then
            [[B.embInPreCopy rw.2,
              B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).1,
              B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).2]]
          else []) x) =
          (ls.map fun rw =>
            if B.inPreActive rw.1.1 rw.1.2.1 rw.2 then
              Slots.phase (x (B.embInPreCopy rw.2) &&
                x (B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).1) &&
                x (B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).2))
            else 1).prod := by
      induction ls with
      | nil => simp [Bank.eval, Slots.phase]
      | cons rw ls ih =>
        rw [List.flatMap_cons, Bank.eval_add, phase_xor_k, ih, List.map_cons, List.prod_cons]
        congr 1
        split_ifs
        · simp [Bank.eval, Bool.and_assoc]
        · simp [Bank.eval, Slots.phase]
    rw [go, Finset.prod_map_toList]
  rw [hlhs, Fintype.prod_prod_type, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro w _
  cases hxw : x (B.embInPreCopy w)
  · simp [hxw, Slots.phase]
  · simp only [hxw, Bool.true_and, inPreG, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
    apply Finset.prod_congr rfl
    intro r _
    split_ifs <;> simp [Bank.eval, Slots.phase]

private theorem phase_pairBankTerm1 (aIn β₀ : Y → Bool) (x : B.PairCore → Bool) :
    Slots.phase (Bank.eval (B.pairBankTerm1 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ x)) =
      ∏ im : LeftRowIdx B,
        if (controlWord (B.k0 im.1 + 1)
            (flipWord (fun r => x (B.embPortInL im.1 r)) (aIn ∘ B.var0 im.1)) false false im.2.val).2 then
          Slots.phase (qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) fun u =>
            xor (x (B.embCatL im.1 im.2 u))
              (bitDot (cKappaZX (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) u)
                (fun w => xor (x (B.embCopyL ⟨im.1, im.2, w⟩)) (Bank.eval (B.pairProbeG id im.1 im.2 w) x))))
        else 1 := by
  simp only [PairBlock.pairBankTerm1, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro im _
  rw [eval_polyMul]
  have hh1 :
      Bank.eval (B.pairH1 Sum.inr (fun y => polyConst (aIn y)) im.1 im.2) (Sum.elim β₀ x) =
        (controlWord (B.k0 im.1 + 1)
          (flipWord (fun r => x (B.embPortInL im.1 r)) (aIn ∘ B.var0 im.1)) false false im.2.val).2 := by
    simp only [PairBlock.pairH1, eval_polyMaskParity, eval_polyXor, Bank.eval_lit, eval_polyConst]
    rfl
  have hG (w : Fin (2 ^ (B.k0 im.1 + 1))) :
      Bank.eval (B.pairProbeG Sum.inr im.1 im.2 w) (Sum.elim β₀ x) =
        Bank.eval (B.pairProbeG id im.1 im.2 w) x := by
    simp only [PairBlock.pairProbeG, eval_sum_map, Bank.eval_add]
    generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1
      congr 1 <;> (split_ifs <;> simp [Bank.eval])
  have hqa :
      Bank.eval (polyQA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) (B.pairTildeBit Sum.inr im.1 im.2)) (Sum.elim β₀ x) =
        qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) fun u =>
          xor (x (B.embCatL im.1 im.2 u))
            (bitDot (cKappaZX (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) u)
              (fun w => xor (x (B.embCopyL ⟨im.1, im.2, w⟩)) (Bank.eval (B.pairProbeG id im.1 im.2 w) x))) := by
    rw [eval_polyQA]
    congr 1
    funext u
    simp only [PairBlock.pairTildeBit, eval_polyTildeBit, Sum.elim_inr, hG]
  rw [hh1, hqa]
  cases (controlWord (B.k0 im.1 + 1)
      (flipWord (fun r => x (B.embPortInL im.1 r)) (aIn ∘ B.var0 im.1)) false false im.2.val).2 <;>
    simp [Slots.phase]

private theorem phase_pairBankTerm2 (bIn β₀ : Y → Bool) (x : B.PairCore → Bool) :
    Slots.phase (Bank.eval (B.pairBankTerm2 Sum.inr Sum.inl (fun y => polyConst (bIn y))) (Sum.elim β₀ x)) =
      ∏ w : Y,
        Slots.phase (Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) (Sum.elim β₀ x) &&
          xor (x (B.embInPre w)) (xor (x (B.embInPreCopy w)) (inPreG B w x))) := by
  simp only [PairBlock.pairBankTerm2, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro w _
  rw [eval_polyMul]
  congr 2
  simp only [PairBlock.pairInPreConj, Bank.eval_add, Bank.eval_lit, Sum.elim_inr, Bool.xor_assoc]
  congr 2
  simp only [inPreG, eval_sum_map]
  generalize (Finset.univ : Finset B.RightSwapTerm).toList = ls
  induction ls with
  | nil => rfl
  | cons r ls ih =>
    simp only [List.foldr_cons, ih]
    congr 1
    split_ifs <;> simp [Bank.eval]

private theorem phase_pairBankTerm3 (aIn β₀ : Y → Bool) (x : B.PairCore → Bool) :
    Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ x)) =
      ∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
        if (controlWord (B.k1 j + 1)
            (fun r' => xor (x (B.embPortInR j r'))
              (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) (B.var1 j r')))
            false false m'.val).2 then
          Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => x (B.embCatR j m' u)))
        else 1 := by
  simp only [PairBlock.pairBankTerm3, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList,
    Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro m' _
  rw [eval_polyMul]
  have hh2 :
      Bank.eval (B.pairH2Known Sum.inr (fun y => polyConst (aIn y)) j m') (Sum.elim β₀ x) =
        (controlWord (B.k1 j + 1)
          (fun r' => xor (x (B.embPortInR j r'))
            (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) (B.var1 j r')))
          false false m'.val).2 := by
    simp only [PairBlock.pairH2Known, eval_polyMaskParity, Bank.eval_add, Bank.eval_lit,
      eval_polyLin, eval_polyConst, Sum.elim_inr]
  have hqa :
      Bank.eval (polyQA (B.k1 j + 1) (TrackC2.rowOdd m')
        (fun u => Bank.lit (Sum.inr (B.embCatR j m' u)))) (Sum.elim β₀ x) =
        qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => x (B.embCatR j m' u)) := by
    simp only [eval_polyQA, Bank.eval_lit, Sum.elim_inr]
  rw [hh2, hqa]
  cases (controlWord (B.k1 j + 1)
      (fun r' => xor (x (B.embPortInR j r'))
        (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) (B.var1 j r')))
      false false m'.val).2 <;> simp [Slots.phase]

private theorem embCatR_injective
    {j₁ j₂ : B.I1} {m₁ : SignResource.Rows (B.k1 j₁)} {m₂ : SignResource.Rows (B.k1 j₂)}
    {u₁ : Fin (2 ^ (B.k1 j₁ + 1))} {u₂ : Fin (2 ^ (B.k1 j₂ + 1))}
    (h : B.embCatR j₁ m₁ u₁ = B.embCatR j₂ m₂ u₂) :
    (⟨j₁, m₁, u₁⟩ : (j : B.I1) × SignResource.Rows (B.k1 j) × Fin (2 ^ (B.k1 j + 1))) =
      ⟨j₂, m₂, u₂⟩ := by
  have h1 : (⟨Sum.inr j₁, Sum.inr (m₁, posOfFin u₁)⟩ : ParallelChoi B.catArity) =
      ⟨Sum.inr j₂, Sum.inr (m₂, posOfFin u₂)⟩ := Sum.inl.inj h
  have hj : j₁ = j₂ := Sum.inr.inj (congrArg Sigma.fst h1)
  subst hj
  have h2 : (Sum.inr (m₁, posOfFin u₁) : ChoiBits (B.catArity (.inr j₁))) =
      Sum.inr (m₂, posOfFin u₂) := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  have h3 := Prod.mk.inj (Sum.inr.inj h2)
  have hu : u₁ = u₂ := posOfFin_injective (B.k1 j₁) h3.2
  rw [h3.1, hu]

private theorem prod_phase_pairQuad {A : Type} (ps : List (A × A)) (f : A → Bool) :
    (∏ idx : Fin ps.length, Slots.phase (f (ps[idx]).1 && f (ps[idx]).2)) =
      Slots.phase (pairQuad ps f) := by
  induction ps with
  | nil => simp [pairQuad, Slots.phase]
  | cons p ps ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    change Slots.phase (f p.1 && f p.2) *
        (∏ idx : Fin ps.length, Slots.phase (f (ps[idx]).1 && f (ps[idx]).2)) =
      Slots.phase (xor (f p.1 && f p.2) (pairQuad ps f))
    rw [ih, phase_xor_k]

/-- Master right-side phase assembly: combines `Term3`, `pairSwitchInPrePoly`, and all 4-qubit
probe exponents (under `Copy_L = Cat_L` and `InPreCopy = InPre`) into the exact probe scalar
times `siteDiagAndErr` on every right catalyst row `(j, m')`. -/
private theorem right_diag_assembly (aIn β₀ : Y → Bool) (x : B.PairCore → Bool)
    (hCopy : ∀ w : B.LeftCatWire, x (B.embCopyL w) = x (B.embCatL w.1 w.2.1 w.2.2))
    (hInPre : ∀ y : Y, x (B.embInPreCopy y) = x (B.embInPre y)) :
    let aMid : Y → Bool := fun y =>
      xor (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) y)
        (lin B.st0.table.A (fun z => xor (Bank.eval (B.zCatL z) x) (x (B.embInPre z))) y)
    Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ x)) *
      Slots.phase (Bank.eval B.pairSwitchInPrePoly x) *
      (∏ p : B.ProbeIdx,
        Slots.phase (probe4Exponent
          (x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1))
          (x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))
          (x (B.embCopyL (B.leftQuadWire0 p.val.2)))
          (x (B.embCopyL (B.leftQuadWire1 p.val.2)))
          (x (B.embProbe p 0)) (x (B.embProbe p 1)) (x (B.embProbe p 2)) (x (B.embProbe p 3)))) =
    (∏ p : B.ProbeIdx, Slots.phase (x (B.embProbe p 1) && x (B.embProbe p 2))) *
      ∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
        (if (controlWord (B.k1 j + 1) (flipWord (fun r' => x (B.embPortInR j r')) (aMid ∘ B.var1 j))
            false false m'.val).2 then
          Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => x (B.embCatR j m' u)))
        else 1) *
        charY (fun v => Bank.eval (B.probeErr j m' v) x) (fun u => x (B.embCatR j m' u)) := by
  intro aMid
  -- 1. Split the probe4Exponent product into (quadratic) * (linear Z-error) * (scalar f0 && f1)
  have hprobe_split :
      (∏ p : B.ProbeIdx,
        Slots.phase (probe4Exponent
          (x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1))
          (x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))
          (x (B.embCopyL (B.leftQuadWire0 p.val.2)))
          (x (B.embCopyL (B.leftQuadWire1 p.val.2)))
          (x (B.embProbe p 0)) (x (B.embProbe p 1)) (x (B.embProbe p 2)) (x (B.embProbe p 3)))) =
      (∏ p : B.ProbeIdx,
        Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
          x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) *
      (∏ p : B.ProbeIdx,
        Slots.phase (xor (x (B.embProbe p 0)) (x (B.embCopyL (B.leftQuadWire0 p.val.2)) && x (B.embProbe p 2)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1)) *
        Slots.phase (xor (x (B.embProbe p 3)) (x (B.embCopyL (B.leftQuadWire1 p.val.2)) && x (B.embProbe p 1)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) *
      (∏ p : B.ProbeIdx, Slots.phase (x (B.embProbe p 1) && x (B.embProbe p 2))) := by
    simp only [probe4Exponent, phase_xor_k, Finset.prod_mul_distrib]
    ring
  -- 2. Match linear Z-error on Cat_R with `B.probeErr`
  have herr_eq :
      (∏ p : B.ProbeIdx,
        Slots.phase (xor (x (B.embProbe p 0)) (x (B.embCopyL (B.leftQuadWire0 p.val.2)) && x (B.embProbe p 2)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1)) *
        Slots.phase (xor (x (B.embProbe p 3)) (x (B.embCopyL (B.leftQuadWire1 p.val.2)) && x (B.embProbe p 1)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) =
      ∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
        charY (fun v => Bank.eval (B.probeErr j m' v) x) (fun u => x (B.embCatR j m' u)) := by
    let WireR := (j : B.I1) × SignResource.Rows (B.k1 j) × Fin (2 ^ (B.k1 j + 1))
    have hrhs_wire (w : WireR) :
        Slots.phase (Bank.eval (B.probeErr w.1 w.2.1 w.2.2) x && x (B.embCatR w.1 w.2.1 w.2.2)) =
          ∏ p : B.ProbeIdx,
            (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1 = B.embCatR w.1 w.2.1 w.2.2 then
              Slots.phase (xor (x (B.embProbe p 0)) (x (B.embCopyL (B.leftQuadWire0 p.val.2)) && x (B.embProbe p 2)) &&
                x (B.embCatR w.1 w.2.1 w.2.2)) else 1) *
            (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2 = B.embCatR w.1 w.2.1 w.2.2 then
              Slots.phase (xor (x (B.embProbe p 3)) (x (B.embCopyL (B.leftQuadWire1 p.val.2)) && x (B.embProbe p 1)) &&
                x (B.embCatR w.1 w.2.1 w.2.2)) else 1) := by
      cases hxw : x (B.embCatR w.1 w.2.1 w.2.2)
      · simp [Slots.phase]
      · simp only [Bool.and_true, PairBlock.probeErr, eval_sum_map, Bank.eval_add,
          phase_foldr_xor_k, Finset.prod_map_toList]
        apply Finset.prod_congr rfl
        intro p _
        rw [phase_xor_k]
        congr 1
        · split_ifs
          · simp only [Bank.eval_add, Bank.eval_lit]
            simp [Bank.eval]
          · simp [Bank.eval, Slots.phase]
        · split_ifs
          · simp only [Bank.eval_add, Bank.eval_lit]
            simp [Bank.eval]
          · simp [Bank.eval, Slots.phase]
    symm
    have hpack :
        (∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
          charY (fun v => Bank.eval (B.probeErr j m' v) x) (fun u => x (B.embCatR j m' u))) =
        ∏ w : WireR, Slots.phase (Bank.eval (B.probeErr w.1 w.2.1 w.2.2) x && x (B.embCatR w.1 w.2.1 w.2.2)) := by
      simp only [charY, WireR, Fintype.prod_sigma, Fintype.prod_prod_type]
    rw [hpack]
    simp_rw [hrhs_wire]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p _
    rw [Finset.prod_mul_distrib]
    congr 1
    · let w1 : WireR := ⟨p.val.1.1, p.val.1.2.1, (B.rightSwapPair p.val.1).1⟩
      rw [Finset.prod_eq_single w1]
      · simp [w1]
      · intro w _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (embCatR_injective B heq).symm
      · simp
    · let w2 : WireR := ⟨p.val.1.1, p.val.1.2.1, (B.rightSwapPair p.val.1).2⟩
      rw [Finset.prod_eq_single w2]
      · simp [w2]
      · intro w _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (embCatR_injective B heq).symm
      · simp
  -- 3. Combine probe quadratic + pairSwitchInPrePoly = unknown control parity for every right catalyst row
  let h2Unk (j : B.I1) (m' : SignResource.Rows (B.k1 j)) : Bool :=
    (controlWord (B.k1 j + 1)
      (fun r' => lin B.st0.table.A
        (fun z => xor (Bank.eval (B.zCatL z) x) (x (B.embInPre z))) (B.var1 j r'))
      false false m'.val).2
  have hprobe_quad_eq :
      (∏ p : B.ProbeIdx,
        Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
          x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
          x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) =
      ∏ r : B.RightSwapTerm,
        Slots.phase ((controlWord (B.k1 r.1 + 1)
          (fun r' => lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))
          false false r.2.1.val).2 &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) := by
    have hsub :
        (∏ p : B.ProbeIdx,
          Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
            x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
            x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
            x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) =
        ∏ pq : B.RightSwapTerm × B.LeftQuadTerm,
          if B.probeActive pq.1 pq.2 = true then
            Slots.phase (x (B.embCopyL (B.leftQuadWire0 pq.2)) &&
              x (B.embCopyL (B.leftQuadWire1 pq.2)) &&
              x (B.embCatR pq.1.1 pq.1.2.1 (B.rightSwapPair pq.1).1) &&
              x (B.embCatR pq.1.1 pq.1.2.1 (B.rightSwapPair pq.1).2))
          else 1 := by
      rw [← Finset.prod_filter]
      exact (Finset.prod_subtype (p := fun pq : B.RightSwapTerm × B.LeftQuadTerm => B.probeActive pq.1 pq.2 = true)
        (Finset.univ.filter fun pq : B.RightSwapTerm × B.LeftQuadTerm => B.probeActive pq.1 pq.2 = true)
        (fun pq => by simp)
        (fun pq => Slots.phase (x (B.embCopyL (B.leftQuadWire0 pq.2)) &&
          x (B.embCopyL (B.leftQuadWire1 pq.2)) &&
          x (B.embCatR pq.1.1 pq.1.2.1 (B.rightSwapPair pq.1).1) &&
          x (B.embCatR pq.1.1 pq.1.2.1 (B.rightSwapPair pq.1).2)))).symm
    rw [hsub, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro r _
    cases hab : x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
        x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)
    · simp [Bool.and_assoc, hab, Slots.phase]
    · have htrue : ∀ q : B.LeftQuadTerm,
          (if B.probeActive r q = true then
            Slots.phase (x (B.embCopyL (B.leftQuadWire0 q)) &&
              x (B.embCopyL (B.leftQuadWire1 q)) &&
              x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
              x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2))
          else 1) =
          if B.probeActive r q = true then
            Slots.phase (x (B.embCatL q.1 q.2.1 (B.leftQuadPair q).1) &&
              x (B.embCatL q.1 q.2.1 (B.leftQuadPair q).2))
          else 1 := by
        intro q
        split_ifs
        · rw [Bool.and_assoc, hab, Bool.and_true, hCopy, hCopy]; rfl
        · rfl
      simp_rw [htrue]
      rw [Bool.and_assoc, hab, Bool.and_true]
      -- Group `q = ⟨i, m, idx⟩`, factor `q0`, expand `probeActive_eq_inPreActive_foldr`, then group by `y : Y`
      have hgroup :
          (∏ q : B.LeftQuadTerm,
            if B.probeActive r q = true then
              Slots.phase (x (B.embCatL q.1 q.2.1 (B.leftQuadPair q).1) &&
                x (B.embCatL q.1 q.2.1 (B.leftQuadPair q).2))
            else 1) =
          ∏ im : LeftRowIdx B,
            if (SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false = true then
              Slots.phase (q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u)))
            else 1 := by
        rw [Fintype.prod_sigma, Fintype.prod_sigma]
        apply Finset.prod_congr rfl
        intro i _
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro m _
        have hpa (idx : Fin (matchingPairs (B.k0 i + 1)).length) :
            B.probeActive r ⟨i, m, idx⟩ =
              (SiteCompiler.maskPositions (B.k0 i + 1) m.val).foldr
                (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 i r0)) acc) false :=
          B.probeActive_eq_inPreActive_foldr r ⟨i, m, idx⟩
        simp_rw [hpa]
        split_ifs
        · exact prod_phase_pairQuad (matchingPairs (B.k0 i + 1)) (fun u => x (B.embCatL i m u))
        · simp
      rw [hgroup]
      -- Expand `maskPositions` foldr into `∏ r0` and swap to `∏ y : Y`
      have hmask_prod :
          (∏ im : LeftRowIdx B,
            if (SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false = true then
              Slots.phase (q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u)))
            else 1) =
          ∏ y : Y, Slots.phase (B.inPreActive r.1 r.2.1 y && Bank.eval (B.zCatL y) x) := by
        have hinner (im : LeftRowIdx B) :
            (if (SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false = true then
              Slots.phase (q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u)))
            else 1) =
            ∏ r0 : Fin (B.k0 im.1 + 1),
              if r0 ∈ SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val then
                Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0) &&
                  q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u)))
              else 1 := by
          cases hq0 : q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u))
          · simp [Slots.phase]
          · simp only [Bool.and_true]
            have hite :
                (if (SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                    (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false = true then
                  Slots.phase true else 1) =
                Slots.phase ((SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                  (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false) := by
              cases (SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val).foldr
                (fun r0 acc => xor (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) acc) false <;>
                simp [Slots.phase]
            rw [hite, phase_foldr_xor_k]
            have hnd := maskPositions_nodup (B.k0 im.1 + 1) im.2.val
            have hnodup_prod : ∀ (ls : List (Fin (B.k0 im.1 + 1))), ls.Nodup →
                (ls.map fun r0 => Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0))).prod =
                  ∏ r0 : Fin (B.k0 im.1 + 1),
                    if r0 ∈ ls then Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) else 1 := by
              intro ls nd
              induction ls with
              | nil => simp
              | cons a ls ih =>
                obtain ⟨hnot, htail⟩ := List.nodup_cons.mp nd
                rw [List.map_cons, List.prod_cons, ih htail]
                symm
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
                simp only [List.mem_cons, true_or, ite_true]
                congr 1
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun r0 => if r0 ∈ ls then Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0)) else 1)
                  (Finset.mem_univ a)]
                simp only [hnot, ite_false, one_mul]
                apply Finset.prod_congr rfl
                intro b hb
                simp [Finset.ne_of_mem_erase hb]
            exact hnodup_prod _ hnd
        simp_rw [hinner]
        have hpack :
            (∏ im : LeftRowIdx B, ∏ r0 : Fin (B.k0 im.1 + 1),
              if r0 ∈ SiteCompiler.maskPositions (B.k0 im.1 + 1) im.2.val then
                Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 im.1 r0) &&
                  q0 (B.k0 im.1 + 1) (fun u => x (B.embCatL im.1 im.2 u)))
              else 1) =
            ∏ imr : (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1),
              if imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
                Slots.phase (B.inPreActive r.1 r.2.1 (B.var0 imr.1 imr.2.2) &&
                  q0 (B.k0 imr.1 + 1) (fun u => x (B.embCatL imr.1 imr.2.1 u)))
              else 1 := by
          simp only [LeftRowIdx, Fintype.prod_sigma, Fintype.prod_prod_type]
        rw [hpack]
        have hrhs_y (y : Y) :
            Slots.phase (B.inPreActive r.1 r.2.1 y && Bank.eval (B.zCatL y) x) =
              ∏ imr : (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1),
                if B.var0 imr.1 imr.2.2 = y ∧
                    imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
                  Slots.phase (B.inPreActive r.1 r.2.1 y &&
                    q0 (B.k0 imr.1 + 1) (fun u => x (B.embCatL imr.1 imr.2.1 u)))
                else 1 := by
          cases hact : B.inPreActive r.1 r.2.1 y
          · simp [Slots.phase]
          · simp only [Bool.true_and, PairBlock.zCatL, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
            apply Finset.prod_congr rfl
            intro imr _
            split_ifs
            · simp only [eval_polyQ0, Bank.eval_lit]
            · simp [Bank.eval, Slots.phase]
        simp_rw [hrhs_y]
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro imr _
        symm
        rw [Finset.prod_eq_single (B.var0 imr.1 imr.2.2)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      rw [hmask_prod]
      -- Expand `inPreActive` into `controlWord ... (lin st0.table.A zCatL ∘ var1)`
      rw [controlWord_snd_eq_maskPositions, phase_foldr_xor_k]
      have hlin_y (y : Y) :
          Slots.phase (B.inPreActive r.1 r.2.1 y && Bank.eval (B.zCatL y) x) =
            ((SiteCompiler.maskPositions (B.k1 r.1 + 1) r.2.1.val).map fun r' =>
              Slots.phase (B.st0.table.A (B.var1 r.1 r') y && Bank.eval (B.zCatL y) x)).prod := by
        cases hz : Bank.eval (B.zCatL y) x
        · simp [Slots.phase]
        · simp only [Bool.and_true, PairBlock.inPreActive, phase_foldr_xor_k]
      simp_rw [hlin_y]
      have hswap_list : ∀ (ls : List (Fin (B.k1 r.1 + 1))),
          (∏ y : Y, (ls.map fun r' => Slots.phase (B.st0.table.A (B.var1 r.1 r') y && Bank.eval (B.zCatL y) x)).prod) =
            (ls.map fun r' => Slots.phase (lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))).prod := by
        intro ls
        induction ls with
        | nil => simp
        | cons r' ls ih =>
          simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib, ih]
          congr 1
          rw [lin, phase_bitDot, charY]
      exact hswap_list _
  have hswInPre_eq :
      Slots.phase (Bank.eval B.pairSwitchInPrePoly x) =
        ∏ r : B.RightSwapTerm,
          Slots.phase ((controlWord (B.k1 r.1 + 1)
            (fun r' => lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))
            false false r.2.1.val).2 &&
            x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
            x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) := by
    rw [phase_pairSwitchInPrePoly_eq_inPreUF]
    have hexpand (w : Y) :
        Slots.phase (x (B.embInPreCopy w) && inPreG B w x) =
          ∏ r : B.RightSwapTerm,
            Slots.phase (B.inPreActive r.1 r.2.1 w && x (B.embInPre w) &&
              x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
              x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) := by
      rw [hInPre w]
      cases hxw : x (B.embInPre w)
      · simp [Slots.phase]
      · simp only [Bool.true_and, Bool.and_true, inPreG, eval_sum_map, phase_foldr_xor_k, Finset.prod_map_toList]
        apply Finset.prod_congr rfl
        intro r _
        split_ifs with hact
        · simp [hact, Bank.eval]
        · simp [Bool.eq_false_iff.mpr hact, Bank.eval, Slots.phase]
    simp_rw [hexpand]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro r _
    cases hab : x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
        x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)
    · simp [Bool.and_assoc, hab, Slots.phase]
    · have ht : ∀ w : Y,
          Slots.phase (B.inPreActive r.1 r.2.1 w && x (B.embInPre w) &&
            x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
            x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) =
          Slots.phase (B.inPreActive r.1 r.2.1 w && x (B.embInPre w)) := by
        intro w; rw [Bool.and_assoc, hab, Bool.and_true]
      simp_rw [ht]
      rw [Bool.and_assoc, hab, Bool.and_true, controlWord_snd_eq_maskPositions, phase_foldr_xor_k]
      have hlin_y (w : Y) :
          Slots.phase (B.inPreActive r.1 r.2.1 w && x (B.embInPre w)) =
            ((SiteCompiler.maskPositions (B.k1 r.1 + 1) r.2.1.val).map fun r' =>
              Slots.phase (B.st0.table.A (B.var1 r.1 r') w && x (B.embInPre w))).prod := by
        cases hxw : x (B.embInPre w)
        · simp [Slots.phase]
        · simp only [Bool.and_true, PairBlock.inPreActive, phase_foldr_xor_k]
      simp_rw [hlin_y]
      have hswap_list : ∀ (ls : List (Fin (B.k1 r.1 + 1))),
          (∏ w : Y, (ls.map fun r' => Slots.phase (B.st0.table.A (B.var1 r.1 r') w && x (B.embInPre w))).prod) =
            (ls.map fun r' => Slots.phase (lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))).prod := by
        intro ls
        induction ls with
        | nil => simp
        | cons r' ls ih =>
          simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib, ih]
          congr 1
          rw [lin, phase_bitDot, charY]
      exact hswap_list _
  -- 4. Combine Term3 * hswInPre_eq * hprobe_quad_eq across all `(j, m')`
  have hunk_prod :
      Slots.phase (Bank.eval B.pairSwitchInPrePoly x) *
        (∏ p : B.ProbeIdx,
          Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
            x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
            x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
            x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) =
      ∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
        if h2Unk j m' then
          Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => x (B.embCatR j m' u)))
        else 1 := by
    rw [hswInPre_eq, hprobe_quad_eq, ← Finset.prod_mul_distrib]
    have hmerge (r : B.RightSwapTerm) :
        Slots.phase ((controlWord (B.k1 r.1 + 1)
          (fun r' => lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))
          false false r.2.1.val).2 &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) *
        Slots.phase ((controlWord (B.k1 r.1 + 1)
          (fun r' => lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))
          false false r.2.1.val).2 &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
          x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)) =
        if h2Unk r.1 r.2.1 then
          Slots.phase (x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) &&
            x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2))
        else 1 := by
      have hlin_xor :
          (fun r' => lin B.st0.table.A
            (fun z => xor (Bank.eval (B.zCatL z) x) (x (B.embInPre z))) (B.var1 r.1 r')) =
          (fun r' => xor
            (lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))
            (lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))) := by
        funext r'; exact congrFun (lin_xor _ _ _) _
      have hunk_eq : h2Unk r.1 r.2.1 =
          xor (controlWord (B.k1 r.1 + 1)
            (fun r' => lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))
            false false r.2.1.val).2
            (controlWord (B.k1 r.1 + 1)
            (fun r' => lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))
            false false r.2.1.val).2 := by
        dsimp only [h2Unk]
        rw [hlin_xor, controlWord_snd_xor]
      rw [hunk_eq]
      cases (controlWord (B.k1 r.1 + 1)
          (fun r' => lin B.st0.table.A (fun z => x (B.embInPre z)) (B.var1 r.1 r'))
          false false r.2.1.val).2 <;>
        cases (controlWord (B.k1 r.1 + 1)
          (fun r' => lin B.st0.table.A (fun z => Bank.eval (B.zCatL z) x) (B.var1 r.1 r'))
          false false r.2.1.val).2 <;>
        cases x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1) <;>
        cases x (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2) <;>
        norm_num [Slots.phase]
    simp_rw [hmerge]
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro m' _
    cases hu : h2Unk j m'
    · simp [hu]
    · simp only [hu, ite_true]
      exact prod_phase_pairQuad (transpositionPairs (B.k1 j + 1) (TrackC2.rowOdd m'))
        (fun u => x (B.embCatR j m' u))
  -- 5. Put everything together
  rw [hprobe_split, herr_eq]
  have hrearr :
      Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ x)) *
        Slots.phase (Bank.eval B.pairSwitchInPrePoly x) *
        ((∏ p : B.ProbeIdx,
            Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
              x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
              x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
              x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))) *
          (∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
            charY (fun v => Bank.eval (B.probeErr j m' v) x) (fun u => x (B.embCatR j m' u))) *
          (∏ p : B.ProbeIdx, Slots.phase (x (B.embProbe p 1) && x (B.embProbe p 2)))) =
      (∏ p : B.ProbeIdx, Slots.phase (x (B.embProbe p 1) && x (B.embProbe p 2))) *
        ((Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ x)) *
          (Slots.phase (Bank.eval B.pairSwitchInPrePoly x) *
            ∏ p : B.ProbeIdx,
              Slots.phase (x (B.embCopyL (B.leftQuadWire0 p.val.2)) &&
                x (B.embCopyL (B.leftQuadWire1 p.val.2)) &&
                x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1) &&
                x (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2)))) *
          (∏ j : B.I1, ∏ m' : SignResource.Rows (B.k1 j),
            charY (fun v => Bank.eval (B.probeErr j m' v) x) (fun u => x (B.embCatR j m' u)))) := by
    ring
  rw [hrearr, hunk_prod, phase_pairBankTerm3]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro m' _
  congr 1
  have htot :
      (controlWord (B.k1 j + 1) (flipWord (fun r' => x (B.embPortInR j r')) (aMid ∘ B.var1 j))
        false false m'.val).2 =
      xor
        (controlWord (B.k1 j + 1)
          (fun r' => xor (x (B.embPortInR j r'))
            (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) (B.var1 j r')))
          false false m'.val).2
        (h2Unk j m') := by
    dsimp only [h2Unk]
    rw [← controlWord_snd_xor]
    congr 2
    funext r'
    simp only [flipWord, Function.comp_apply, aMid, Bool.xor_assoc]
  rw [htot]
  cases (controlWord (B.k1 j + 1)
      (fun r' => xor (x (B.embPortInR j r'))
        (lin B.st0.table.U (fun z => xor (aIn z) (x (B.embInPort z))) (B.var1 j r')))
      false false m'.val).2 <;>
    cases h2Unk j m' <;>
    cases qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => x (B.embCatR j m' u)) <;>
    norm_num [Slots.phase]

end PolyBridges

/-! ## 4. Exact Pair Block quantum-circuit contraction (`pairScalar`, `pairBlock_contract`) -/

section ContractionPartA

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-! ### 4.1 `uBell`-first site contraction helper -/

private theorem parallel_nil_run_right_eval {A C : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] (p : Program C) (φ : Ket (A ⊕ C)) (x : A ⊕ C → Bool) :
    run (parallel ([] : Program A) p) φ x =
      run p (Spectator.rightSlice φ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by funext i; cases i <;> rfl
  conv_lhs => rw [hx]
  exact congrFun (Spectator.parallel_right_slice p φ (x ∘ Sum.inl)) (x ∘ Sum.inr)

private theorem parallel_nil_run_left_eval {A C : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] (p : Program A) (φ : Ket (A ⊕ C)) (x : A ⊕ C → Bool) :
    run (parallel p ([] : Program C)) φ x =
      run p (Spectator.slice φ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by funext i; cases i <;> rfl
  conv_lhs => rw [hx]
  exact congrFun (Spectator.parallel_slice p φ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem site_contract_ubell_first (k : ℕ) (x off μ d : Fin (k + 1) → Bool)
    (err β' : SignResource.Rows k → Fin (2 ^ (k + 1)) → Bool) :
    let init := relabel (physEquiv k) (Factory.siteState (Pairing.RoundLayout.codedFactoryAmplitude k))
    let afterUBell := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => uBell (k + 1) (TrackC2.rowOdd m))) init
    let afterShift := sitePortInShift k (flipWord x off) afterUBell
    let afterPortOut := run (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
      ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))) afterShift
    let afterDiag := siteDiagAndErr k off μ err afterPortOut
    let afterCKappa := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => cKappa (k + 1) (TrackC2.rowOdd m))) afterDiag
    afterCKappa (Sum.elim (Sum.elim μ d) (Function.uncurry β')) =
      siteScalar k off μ d err β' *
        Slots.phase ((List.ofFn x).all id) *
        wordLiveReadSign k x (fun m =>
          q0 (k + 1) (fun v => xor (β' m v) (lin (cKappaA (k + 1) (TrackC2.rowOdd m)) (err m) v))) *
        charY d x := by
  intro init afterUBell afterShift afterPortOut afterDiag afterCKappa
  let Pcat : Program (SignResource.Rows k × Fin (2 ^ (k + 1))) :=
    rowParallel k fun m => uBell (k + 1) (TrackC2.rowOdd m)
  let Pport : Program (Fin (k + 1) ⊕ Fin (k + 1)) :=
    parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))]
  have hshift_comm (φ : Ket (SiteWire k)) :
      sitePortInShift k (flipWord x off) (run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat) φ) =
        run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat)
          (sitePortInShift k (flipWord x off) φ) := by
    funext w
    rw [sitePortInShift, parallel_nil_run_right_eval, parallel_nil_run_right_eval]
    rfl
  have hcomm_port_cat (φ : Ket (SiteWire k)) :
      run (parallel Pport ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1)))))
          (run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat) φ) =
        run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat)
          (run (parallel Pport ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))) φ) := by
    have h := liftProgram_comm_of_disjoint
      (Equiv.refl (SiteWire k)) (Equiv.sumComm (SignResource.Rows k × Fin (2 ^ (k + 1))) (Fin (k + 1) ⊕ Fin (k + 1)))
      (by rintro a₁ a₂ h; cases h) Pport Pcat φ
    have h1 (χ : Ket (SiteWire k)) :
        run (liftProgram (Equiv.refl (SiteWire k)) Pport) χ =
          run (parallel Pport ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))) χ := by
      funext w
      rw [liftProgram_run_slice, parallel_nil_run_left_eval]
      rfl
    have h2 (χ : Ket (SiteWire k)) :
        run (liftProgram (Equiv.sumComm (SignResource.Rows k × Fin (2 ^ (k + 1))) (Fin (k + 1) ⊕ Fin (k + 1))) Pcat) χ =
          run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat) χ := by
      funext w
      rw [liftProgram_run_slice, parallel_nil_run_right_eval]
      have hsc :
          Spectator.slice
            (relabel (Equiv.sumComm (SignResource.Rows k × Fin (2 ^ (k + 1))) (Fin (k + 1) ⊕ Fin (k + 1))).symm χ)
            (w ∘ (Equiv.sumComm (SignResource.Rows k × Fin (2 ^ (k + 1))) (Fin (k + 1) ⊕ Fin (k + 1))) ∘ Sum.inr) =
            Spectator.rightSlice χ (w ∘ Sum.inl) := by
        funext u
        simp only [Spectator.slice, Spectator.rightSlice, relabel]
        apply congrArg χ
        funext z
        cases z <;> rfl
      rw [hsc]
      rfl
    simpa only [h1, h2] using h
  have hport_eq :
      afterPortOut =
        run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) Pcat)
          (run (parallel Pport ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1)))))
            (sitePortInShift k (flipWord x off) init)) := by
    dsimp only [afterPortOut, afterShift, afterUBell]
    rw [hshift_comm, hcomm_port_cat]
  have hodd : (fun m : SignResource.Rows k => UnswitchedBridge.rowOdd k m) =
      (fun m : SignResource.Rows k => TrackC2.rowOdd m) := rfl
  have hmain := siteState_unswitched_contract_word k x off μ d err β'
  simpa only [afterCKappa, afterDiag, hport_eq, Pcat, Pport, init, hodd] using hmain

/-! ### 4.2 Additional wire-isolation equivalences and atomic lifted programs -/

private theorem run_parallel_nil_liftProgram {A Rest : Type}
    [DecidableEq A] [Fintype Rest] [DecidableEq Rest]
    (e : A ⊕ Rest ≃ B.PairCore) (p : Program A) (ψ : Ket (Y ⊕ B.PairCore)) :
    run (parallel ([] : Program Y) (liftProgram e p)) ψ =
      run (liftProgram (liftYEquiv B e) p) ψ := by
  funext v
  rw [parallel_nil_run_right_eval, liftProgram_run_slice, liftProgram_run_slice]
  have hsc :
      Spectator.slice (relabel e.symm (Spectator.rightSlice ψ (v ∘ Sum.inl))) ((v ∘ Sum.inr) ∘ e ∘ Sum.inr) =
        Spectator.slice (relabel (liftYEquiv B e).symm ψ) (v ∘ liftYEquiv B e ∘ Sum.inr) := by
    funext a
    simp only [Spectator.slice, Spectator.rightSlice, relabel]
    apply congrArg ψ
    funext z
    cases z with
    | inl y => rfl
    | inr c =>
      simp only [Function.comp_apply, Sum.elim_inr, liftYEquiv, Equiv.coe_fn_symm_mk]
      cases h : e.symm c <;> simp
  rw [hsc]
  rfl

/-- All left physical sites `(i : B.I0) × ChoiBits (B.k0 i + 1)`. -/
private abbrev LeftSites : Type := (i : B.I0) × ChoiBits (B.k0 i + 1)

/-- Complement of `LeftSites B` inside `B.PairCore`. -/
private abbrev LeftSitesRest : Type :=
  ((j : B.I1) × ChoiBits (B.k1 j + 1)) ⊕ PairAux B

private instance leftSitesRestDecEq : DecidableEq (LeftSitesRest B) := Classical.decEq _

private def leftSitesEquiv : LeftSites B ⊕ LeftSitesRest B ≃ B.PairCore where
  toFun
    | .inl ⟨i, p⟩ => .inl ⟨.inl i, p⟩
    | .inr (.inl ⟨j, q⟩) => .inl ⟨.inr j, q⟩
    | .inr (.inr a) => .inr a
  invFun
    | .inl ⟨.inl i, p⟩ => .inl ⟨i, p⟩
    | .inl ⟨.inr j, q⟩ => .inr (.inl ⟨j, q⟩)
    | .inr a => .inr (.inr a)
  left_inv := by rintro (⟨i, p⟩ | (⟨j, q⟩ | a)) <;> rfl
  right_inv := by rintro (⟨i | j, p⟩ | a) <;> rfl

/-- All right physical sites `(j : B.I1) × ChoiBits (B.k1 j + 1)`. -/
private abbrev RightSites : Type := (j : B.I1) × ChoiBits (B.k1 j + 1)

/-- Complement of `RightSites B` inside `B.PairCore`. -/
private abbrev RightSitesRest : Type :=
  LeftSites B ⊕ PairAux B

private instance rightSitesRestDecEq : DecidableEq (RightSitesRest B) := Classical.decEq _

private def rightSitesEquiv : RightSites B ⊕ RightSitesRest B ≃ B.PairCore where
  toFun
    | .inl ⟨j, q⟩ => .inl ⟨.inr j, q⟩
    | .inr (.inl ⟨i, p⟩) => .inl ⟨.inl i, p⟩
    | .inr (.inr a) => .inr a
  invFun
    | .inl ⟨.inl i, p⟩ => .inr (.inl ⟨i, p⟩)
    | .inl ⟨.inr j, q⟩ => .inl ⟨j, q⟩
    | .inr a => .inr (.inr a)
  left_inv := by rintro (⟨j, q⟩ | (⟨i, p⟩ | a)) <;> rfl
  right_inv := by rintro (⟨i | j, p⟩ | a) <;> rfl

/-- Right catalyst row index `(j, m')`. -/
private abbrev RightRowIdx : Type := (j : B.I1) × SignResource.Rows (B.k1 j)

/-- All right catalyst wires `(jm : RightRowIdx B) × Fin (2 ^ (B.k1 jm.1 + 1))`. -/
private abbrev RightCat : Type := (jm : RightRowIdx B) × Fin (2 ^ (B.k1 jm.1 + 1))

/-- Complement of `RightCat B ⊕ (B.ProbeIdx × Fin 4)` inside `B.PairCore`. -/
private abbrev CatRProbesRest : Type :=
  LeftSites B ⊕
    (((j : B.I1) × (Fin (B.k1 j + 1) ⊕ Fin (B.k1 j + 1))) ⊕
      (B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ (Y ⊕ Y))))

private instance catRProbesRestDecEq : DecidableEq (CatRProbesRest B) := Classical.decEq _

private def catRProbesEquiv :
    (RightCat B ⊕ (B.ProbeIdx × Fin 4)) ⊕ CatRProbesRest B ≃ B.PairCore where
  toFun
    | .inl (.inl ⟨⟨j, m'⟩, u⟩) => B.embCatR j m' u
    | .inl (.inr pr) => .inr (.inr (.inr (.inl pr)))
    | .inr (.inl ⟨i, p⟩) => .inl ⟨.inl i, p⟩
    | .inr (.inr (.inl ⟨j, p⟩)) => .inl ⟨.inr j, .inl p⟩
    | .inr (.inr (.inr (.inl lw))) => .inr (.inl lw)
    | .inr (.inr (.inr (.inr (.inl il)))) => .inr (.inr (.inl il))
    | .inr (.inr (.inr (.inr (.inr oc)))) => .inr (.inr (.inr (.inr oc)))
  invFun
    | .inl ⟨.inl i, p⟩ => .inr (.inl ⟨i, p⟩)
    | .inl ⟨.inr j, .inl p⟩ => .inr (.inr (.inl ⟨j, p⟩))
    | .inl ⟨.inr j, .inr (m', pos)⟩ => .inl (.inl ⟨⟨j, m'⟩, rowFinEquiv (B.k1 j) pos⟩)
    | .inr (.inl lw) => .inr (.inr (.inr (.inl lw)))
    | .inr (.inr (.inl il)) => .inr (.inr (.inr (.inr (.inl il))))
    | .inr (.inr (.inr (.inl pr))) => .inl (.inr pr)
    | .inr (.inr (.inr (.inr oc))) => .inr (.inr (.inr (.inr (.inr oc))))
  left_inv := by
    rintro ((⟨⟨j, m'⟩, u⟩ | pr) | (⟨i, p⟩ | (⟨j, p⟩ | (lw | (il | oc)))))
    · show Sum.inl (Sum.inl (⟨⟨j, m'⟩, rowFinEquiv (B.k1 j) ((rowFinEquiv (B.k1 j)).symm u)⟩ : RightCat B)) = _
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv := by
    rintro (⟨i | j, p | ⟨m', pos⟩⟩ | (lw | (il | (pr | oc))))
    · rfl
    · rfl
    · rfl
    · show Sum.inl (⟨.inr j, .inr (m', (rowFinEquiv (B.k1 j)).symm (rowFinEquiv (B.k1 j) pos))⟩ : ParallelChoi B.catArity) = _
      rw [Equiv.symm_apply_apply]
    · rfl
    · rfl
    · rfl
    · rfl

/-- Left `PortOut` wire index `(i, r)`. -/
private abbrev LeftPortOutWire : Type := (i : B.I0) × Fin (B.k0 i + 1)

/-- Complement of `LeftPortOutWire B` inside `B.PairCore`. -/
private abbrev LeftPortOutRest : Type :=
  ((i : B.I0) × (Fin (B.k0 i + 1) ⊕ (SignResource.Rows (B.k0 i) × Position (B.k0 i)))) ⊕
    (RightSites B ⊕ PairAux B)

private instance leftPortOutRestDecEq : DecidableEq (LeftPortOutRest B) := Classical.decEq _

private def leftPortOutEquiv : LeftPortOutWire B ⊕ LeftPortOutRest B ≃ B.PairCore where
  toFun
    | .inl ⟨i, r⟩ => B.embPortOutL i r
    | .inr (.inl ⟨i, .inl r⟩) => B.embPortInL i r
    | .inr (.inl ⟨i, .inr mp⟩) => .inl ⟨.inl i, .inr mp⟩
    | .inr (.inr (.inl ⟨j, q⟩)) => .inl ⟨.inr j, q⟩
    | .inr (.inr (.inr a)) => .inr a
  invFun
    | .inl ⟨.inl i, .inl (.inl r)⟩ => .inr (.inl ⟨i, .inl r⟩)
    | .inl ⟨.inl i, .inl (.inr r)⟩ => .inl ⟨i, r⟩
    | .inl ⟨.inl i, .inr mp⟩ => .inr (.inl ⟨i, .inr mp⟩)
    | .inl ⟨.inr j, q⟩ => .inr (.inr (.inl ⟨j, q⟩))
    | .inr a => .inr (.inr (.inr a))
  left_inv := by rintro (⟨i, r⟩ | (⟨i, r | mp⟩ | (⟨j, q⟩ | a))) <;> rfl
  right_inv := by rintro (⟨i | j, (r | r) | mp⟩ | a) <;> rfl

/-- Right `PortOut` wire index `(j, r')`. -/
private abbrev RightPortOutWire : Type := (j : B.I1) × Fin (B.k1 j + 1)

/-- Complement of `RightPortOutWire B` inside `B.PairCore`. -/
private abbrev RightPortOutRest : Type :=
  LeftSites B ⊕
    (((j : B.I1) × (Fin (B.k1 j + 1) ⊕ (SignResource.Rows (B.k1 j) × Position (B.k1 j)))) ⊕
      PairAux B)

private instance rightPortOutRestDecEq : DecidableEq (RightPortOutRest B) := Classical.decEq _

private def rightPortOutEquiv : RightPortOutWire B ⊕ RightPortOutRest B ≃ B.PairCore where
  toFun
    | .inl ⟨j, r'⟩ => B.embPortOutR j r'
    | .inr (.inl ⟨i, p⟩) => .inl ⟨.inl i, p⟩
    | .inr (.inr (.inl ⟨j, .inl r'⟩)) => B.embPortInR j r'
    | .inr (.inr (.inl ⟨j, .inr mp⟩)) => .inl ⟨.inr j, .inr mp⟩
    | .inr (.inr (.inr a)) => .inr a
  invFun
    | .inl ⟨.inl i, p⟩ => .inr (.inl ⟨i, p⟩)
    | .inl ⟨.inr j, .inl (.inl r')⟩ => .inr (.inr (.inl ⟨j, .inl r'⟩))
    | .inl ⟨.inr j, .inl (.inr r')⟩ => .inl ⟨j, r'⟩
    | .inl ⟨.inr j, .inr mp⟩ => .inr (.inr (.inl ⟨j, .inr mp⟩))
    | .inr a => .inr (.inr (.inr a))
  left_inv := by rintro (⟨j, r'⟩ | (⟨i, p⟩ | (⟨j, r' | mp⟩ | a))) <;> rfl
  right_inv := by rintro (⟨i | j, (r' | r') | mp⟩ | a) <;> rfl

/-- Isolate `Probes` on the left inside `B.PairCore`. -/
private def probesOnlyEquiv : (B.ProbeIdx × Fin 4) ⊕ PairNoProbes B ≃ B.PairCore :=
  (Equiv.sumComm (B.ProbeIdx × Fin 4) (PairNoProbes B)).trans (probesEquiv B)

/-- Atomic lifted programs on `Y ⊕ B.PairCore`. -/
private def cPre1LY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftSitesEquiv B))
    (familyProgram (fun i : B.I0 => ChoiBits (B.k0 i + 1)) fun i =>
      siteRowProg (B.k0 i) (fun m => uBell (B.k0 i + 1) (TrackC2.rowOdd m)))

private def cPre1RY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (rightSitesEquiv B))
    (familyProgram (fun j : B.I1 => ChoiBits (B.k1 j + 1)) fun j =>
      siteRowProg (B.k1 j) (fun m' => uBell (B.k1 j + 1) (TrackC2.rowOdd m')))

private def cPre2Y : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftCatCopyEquiv B))
    (familyProgram (LeftRowPairWire B) fun im =>
      parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        ([] : Program (Fin (2 ^ (B.k0 im.1 + 1)))) ++
      [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

private def cPre3LinkY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (inLinkEquiv B)) (prepLink B.st0.boundary)

private def cPre3CopyY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (inPrePairEquiv B))
    (parallel [allHLayer Y] ([] : Program Y) ++ [cnotCopyLayer Y])

private def cPre4Y : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (outChoiEquiv B)) (prepChoi B.st1.boundary)

private def probeSrcACatR (p : B.ProbeIdx) : RightCat B :=
  ⟨⟨p.val.1.1, p.val.1.2.1⟩, (B.rightSwapPair p.val.1).1⟩

private def probeSrcBCatR (p : B.ProbeIdx) : RightCat B :=
  ⟨⟨p.val.1.1, p.val.1.2.1⟩, (B.rightSwapPair p.val.1).2⟩

private def cPre5Local : Program (RightCat B ⊕ (B.ProbeIdx × Fin 4)) :=
  parallel ([] : Program (RightCat B)) (probeBankPrep B.ProbeIdx) ++
    [Scatter.layer (probeBankSource (probeSrcACatR B) (probeSrcBCatR B))]

private def cPre5Y : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (catRProbesEquiv B)) (cPre5Local B)

private def beforePortOutHLY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftPortOutEquiv B)) [allHLayer (LeftPortOutWire B)]

private def beforePortOutHRY : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (rightPortOutEquiv B)) [allHLayer (RightPortOutWire B)]

private def bndLeftCatCopy : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftCatCopyEquiv B))
    (familyProgram (LeftRowPairWire B) fun im =>
      parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        [allHLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

private def bndInPre : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (inPrePairEquiv B)) (parallel [allHLayer Y] [allHLayer Y])

private def bndProbes : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (probesOnlyEquiv B)) [allHLayer (B.ProbeIdx × Fin 4)]

private def bndRightCat : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (rightSitesEquiv B))
    (familyProgram (fun j : B.I1 => ChoiBits (B.k1 j + 1)) fun j =>
      siteRowProg (B.k1 j) (fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m')))

/-! ### 4.3 Basis-extensionality bridges for `pairCPre`, `pairBefore`, `pairBoundary` -/

private theorem run_siteRowProg_basis (k : ℕ)
    (progs : SignResource.Rows k → Program (Fin (2 ^ (k + 1))))
    (x y : ChoiBits (k + 1) → Bool) :
    run (siteRowProg k progs) (basis x) y =
      if y ∘ Sum.inl = x ∘ Sum.inl then
        ∏ m : SignResource.Rows k,
          run (progs m) (basis fun u => x (.inr (m, posOfFin u)))
            (fun u => y (.inr (m, posOfFin u)))
      else 0 := by
  let x' : Physical k → Bool := x
  let y' : Physical k → Bool := y
  have hrel : basis x' = relabel (physEquiv k).symm (basis (x' ∘ (physEquiv k).symm)) := by
    rw [relabel_basis_k]
    congr 1; funext w; simp
  have hbas :
      basis (x' ∘ (physEquiv k).symm) =
        tensor (basis (x' ∘ Sum.inl))
          (fun v : SignResource.Rows k × Fin (2 ^ (k + 1)) → Bool =>
            ∏ m : SignResource.Rows k, basis (fun u => x' (.inr (m, posOfFin u))) (fun u => v (m, u))) := by
    funext w
    have hiff : w = x' ∘ (physEquiv k).symm ↔
        w ∘ Sum.inl = x' ∘ Sum.inl ∧
          ∀ m : SignResource.Rows k, (fun u => w (.inr (m, u))) = (fun u => x' (.inr (m, posOfFin u))) := by
      constructor
      · intro h
        refine ⟨funext fun p => ?_, fun m => funext fun u => ?_⟩
        · exact congrFun h (.inl p)
        · exact congrFun h (.inr (m, u))
      · rintro ⟨hl, hr⟩
        funext q
        rcases q with p | ⟨m, u⟩
        · exact congrFun hl p
        · exact congrFun (hr m) u
    by_cases h : w = x' ∘ (physEquiv k).symm
    · rw [basis, ite_eq_left h]
      obtain ⟨hl, hr⟩ := hiff.mp h
      simp only [tensor, basis, hl, ite_true, one_mul]
      exact (Finset.prod_eq_one fun m _ => by simp [hr m]).symm
    · rw [basis, ite_eq_right h]
      by_cases hl : w ∘ Sum.inl = x' ∘ Sum.inl
      · have hnot : ¬∀ m : SignResource.Rows k,
            (fun u => w (.inr (m, u))) = (fun u => x' (.inr (m, posOfFin u))) :=
          fun hr => h (hiff.mpr ⟨hl, hr⟩)
        push Not at hnot
        obtain ⟨m₀, hm₀⟩ := hnot
        simp only [tensor, basis, hl, ite_true, one_mul]
        exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])).symm
      · simp [tensor, basis, hl]
  change run ((parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) (rowParallel k progs)).map
      (Layer.rename (physEquiv k).symm.toEmbedding)) (basis x') y' = _
  rw [hrel, rename_run, hbas, parallel_run, run_nil]
  simp only [relabel, tensor]
  have hinl : (y' ∘ (physEquiv k).symm) ∘ Sum.inl = y' ∘ Sum.inl := rfl
  change basis (x' ∘ Sum.inl) ((y' ∘ (physEquiv k).symm) ∘ Sum.inl) * _ = _
  rw [hinl]
  by_cases hl : y ∘ Sum.inl = x ∘ Sum.inl
  · have hl' : y' ∘ Sum.inl = x' ∘ Sum.inl := hl
    rw [ite_eq_left hl]
    simp only [basis, hl', ite_true, one_mul]
    exact rowParallel_prod k progs (fun m => basis fun u => x' (.inr (m, posOfFin u)))
      ((y' ∘ (physEquiv k).symm) ∘ Sum.inr)
  · have hl' : y' ∘ Sum.inl ≠ x' ∘ Sum.inl := hl
    rw [ite_eq_right hl]
    simp only [basis, hl', ite_false, zero_mul]

private theorem run_sitePortOutHProg_basis (k : ℕ) (x y : ChoiBits (k + 1) → Bool) :
    run (sitePortOutHProg k) (basis x) y =
      if (fun r => y (.inl (.inl r))) = (fun r => x (.inl (.inl r))) ∧ y ∘ Sum.inr = x ∘ Sum.inr then
        Slots.scale ^ (k + 1) * charY (fun r => x (.inl (.inr r))) (fun r => y (.inl (.inr r)))
      else 0 := by
  let x' : Physical k → Bool := x
  let y' : Physical k → Bool := y
  have hrel : basis x' = relabel (physEquiv k).symm (basis (x' ∘ (physEquiv k).symm)) := by
    rw [relabel_basis_k]
    congr 1; funext w; simp
  have hbas :
      basis (x' ∘ (physEquiv k).symm) =
        tensor (tensor (basis fun r => x' (.inl (.inl r))) (basis fun r => x' (.inl (.inr r))))
          (basis (x' ∘ (physEquiv k).symm ∘ Sum.inr)) := by
    rw [← tensor_basis, ← tensor_basis]
    congr 1
    funext w
    rcases w with (r | r) | ⟨m, u⟩ <;> rfl
  change run ((parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
      ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))).map
      (Layer.rename (physEquiv k).symm.toEmbedding)) (basis x') y' = _
  rw [hrel, rename_run, hbas, parallel_run, parallel_run, run_nil, run_nil]
  simp only [relabel, tensor, basis, run_singleton, allHLayer_basis, Fintype.card_fin]
  have h1 : ((y' ∘ (physEquiv k).symm) ∘ Sum.inl) ∘ Sum.inl =
      fun r => y' (.inl (.inl r)) := rfl
  have h2 : ((y' ∘ (physEquiv k).symm) ∘ Sum.inl) ∘ Sum.inr =
      fun r => y' (.inl (.inr r)) := rfl
  have h3_iff : (y' ∘ (physEquiv k).symm) ∘ Sum.inr =
      x' ∘ (physEquiv k).symm ∘ Sum.inr ↔
      y' ∘ Sum.inr = x' ∘ Sum.inr := by
    constructor
    · intro h
      funext ⟨m, p⟩
      have hm := congrFun h (m, rowFinEquiv k p)
      simpa [physEquiv, catEquiv, Function.comp_apply] using hm
    · intro h
      funext ⟨m, u⟩
      simpa [physEquiv, catEquiv, Function.comp_apply] using congrFun h (m, (rowFinEquiv k).symm u)
  rw [h1, h2, h3_iff]
  by_cases ha : (fun r => y (.inl (.inl r))) = (fun r => x (.inl (.inl r)))
  · by_cases hb : y ∘ Sum.inr = x ∘ Sum.inr
    · have ha' : (fun r => y' (.inl (.inl r))) = (fun r => x' (.inl (.inl r))) := ha
      have hb' : y' ∘ Sum.inr = x' ∘ Sum.inr := hb
      simp only [ha, hb, ha', hb', and_self, ite_true, one_mul, mul_one]
      rfl
    · have hb' : y' ∘ Sum.inr ≠ x' ∘ Sum.inr := hb
      simp only [ha, hb, hb', and_false, ite_false, mul_zero]
  · have ha' : (fun r => y' (.inl (.inl r))) ≠ (fun r => x' (.inl (.inl r))) := ha
    simp only [ha, ha', false_and, ite_false, zero_mul]

private theorem run_cPreStep1Y_eq (ψ : Ket (Y ⊕ B.PairCore)) :
    run (parallel ([] : Program Y) (pairCPreStep1 B)) ψ =
      run (cPre1RY B) (run (cPre1LY B) ψ) := by
  rw [pairCPreStep1, run_parallel_nil_liftProgram, ← run_append (cPre1LY B) (cPre1RY B)]
  apply run_eq_of_basis
  intro x
  funext y
  rw [run_append, cPre1RY, cPre1LY, liftProgram_run_basis, liftProgram_comp_basis (liftYEquiv B (rightSitesEquiv B))
    (liftYEquiv B (leftSitesEquiv B)) (by rintro ⟨j, q⟩ ⟨i, p⟩ h; cases h)]
  have hcond_iff :
      (y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr) ↔
        (∀ w : Y ⊕ B.PairCore,
          (∀ a₁ : RightSites B, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
          (∀ a₂ : LeftSites B, w ≠ liftYEquiv B (leftSitesEquiv B) (.inl a₂)) → y w = x w) := by
    constructor
    · intro h w hr hl
      rcases w with y' | (⟨i | j, p⟩ | a)
      · exact congrFun h (.inl y')
      · exact absurd rfl (hl ⟨i, p⟩)
      · exact absurd rfl (hr ⟨j, p⟩)
      · exact congrFun h (.inr a)
    · intro h
      funext r
      rcases r with y' | a
      · exact h (.inl y') (by rintro ⟨j, q⟩ h; cases h) (by rintro ⟨i, p⟩ h; cases h)
      · exact h (.inr (.inr a)) (by rintro ⟨j, q⟩ h; cases h) (by rintro ⟨i, p⟩ h; cases h)
  by_cases hc : y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr
  · rw [ite_eq_left hc, ite_eq_left (hcond_iff.mp hc)]
    rw [← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)), familyProgram_run_ket,
      ← familyKet_basis (fun j : B.I1 => ChoiBits (B.k1 j + 1)), familyProgram_run_ket,
      ← familyKet_basis (fun i : B.I0 => ChoiBits (B.k0 i + 1)), familyProgram_run_ket]
    simp only [familyKet, Fintype.prod_sum_type]
    rw [mul_comm]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (mt hcond_iff.mpr hc)]

private theorem run_cPreStep5Y_eq (ψ : Ket (Y ⊕ B.PairCore)) :
    run (parallel ([] : Program Y) (pairCPreStep5 B)) ψ = run (cPre5Y B) ψ := by
  apply run_eq_of_basis
  intro x
  funext y
  rw [parallel_nil_run_right_eval, cPre5Y, liftProgram_run_slice]
  have h1 :
      run (pairCPreStep5 B) (Spectator.rightSlice (basis x) (y ∘ Sum.inl)) (y ∘ Sum.inr) =
        if y ∘ Sum.inl = x ∘ Sum.inl then
          run (parallel ([] : Program (PairNoProbes B)) (probeBankPrep B.ProbeIdx) ++
              [Scatter.layer (probeBankSource (probeSrcA B) (probeSrcB B))])
            (basis (x ∘ Sum.inr ∘ probesEquiv B)) (y ∘ Sum.inr ∘ probesEquiv B)
        else 0 := by
    have hsc : Spectator.rightSlice (basis x) (y ∘ Sum.inl) =
        if y ∘ Sum.inl = x ∘ Sum.inl then basis (x ∘ Sum.inr) else 0 := by
      funext c
      by_cases hy : y ∘ Sum.inl = x ∘ Sum.inl
      · rw [ite_eq_left hy]
        have hiff : Sum.elim (y ∘ Sum.inl) c = x ↔ c = x ∘ Sum.inr := by
          constructor
          · intro h; funext w; simpa using congrFun h (.inr w)
          · intro h; funext z; cases z with
            | inl u => exact congrFun hy u
            | inr w => exact congrFun h w
        by_cases hc : c = x ∘ Sum.inr
        · simp only [Spectator.rightSlice, basis, ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · simp only [Spectator.rightSlice, basis, ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
      · rw [ite_eq_right hy]
        have hne : Sum.elim (y ∘ Sum.inl) c ≠ x := fun h => hy (funext fun u => congrFun h (.inl u))
        simp only [Spectator.rightSlice, basis, ite_eq_right hne, Pi.zero_apply]
    rw [hsc]
    by_cases hy : y ∘ Sum.inl = x ∘ Sum.inl
    · rw [ite_eq_left hy, ite_eq_left hy]
      have hrel : basis (x ∘ Sum.inr) = relabel (probesEquiv B) (basis (x ∘ Sum.inr ∘ probesEquiv B)) := by
        rw [relabel_basis_k]; congr 1; funext w; simp [Function.comp_apply]
      rw [hrel, pairCPreStep5, rename_run]
      rfl
    · rw [ite_eq_right hy, ite_eq_right hy, ← linearRun_apply, map_zero]; rfl
  rw [h1]
  have hsc2 :
      Spectator.slice (relabel (liftYEquiv B (catRProbesEquiv B)).symm (basis x))
          (y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr) =
        if y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr =
            x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr then
          basis (x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl)
        else 0 := by
    funext a
    have hiff : Sum.elim a (y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr) ∘
        (liftYEquiv B (catRProbesEquiv B)).symm = x ↔
        a = x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∧
          y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr =
            x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr := by
      constructor
      · intro h
        refine ⟨funext fun a' => ?_, funext fun r' => ?_⟩
        · simpa [Function.comp_apply] using congrFun h (liftYEquiv B (catRProbesEquiv B) (.inl a'))
        · simpa [Function.comp_apply] using congrFun h (liftYEquiv B (catRProbesEquiv B) (.inr r'))
      · rintro ⟨ha, hr⟩
        funext w
        cases hw : (liftYEquiv B (catRProbesEquiv B)).symm w with
        | inl a' =>
          have he : w = liftYEquiv B (catRProbesEquiv B) (.inl a') := by rw [← hw, Equiv.apply_symm_apply]
          simpa [he, Function.comp_apply] using congrFun ha a'
        | inr r' =>
          have he : w = liftYEquiv B (catRProbesEquiv B) (.inr r') := by rw [← hw, Equiv.apply_symm_apply]
          simpa [he, Function.comp_apply] using congrFun hr r'
    by_cases hr : y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr =
        x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr
    · by_cases ha : a = x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl
      · simp only [Spectator.slice, relabel, basis, ite_eq_left (hiff.mpr ⟨ha, hr⟩),
          ite_eq_left hr, ite_eq_left ha]
      · simp only [Spectator.slice, relabel, basis, ite_eq_right (mt hiff.mp (fun h => ha h.1)),
          ite_eq_left hr, ite_eq_right ha]
    · simp only [Spectator.slice, relabel, basis, ite_eq_right (mt hiff.mp (fun h => hr h.2)),
        ite_eq_right hr, Pi.zero_apply]
  rw [hsc2]
  have heval_both :
      ∀ (S : Type) [Fintype S] [DecidableEq S] (a b : B.ProbeIdx → S) (u v : S ⊕ (B.ProbeIdx × Fin 4) → Bool),
        run (parallel ([] : Program S) (probeBankPrep B.ProbeIdx) ++
            [Scatter.layer (probeBankSource a b)]) (basis u) v =
          if v ∘ Sum.inl = u ∘ Sum.inl then
            run (probeBankPrep B.ProbeIdx) (basis (u ∘ Sum.inr))
              (fun pr => xor (v (.inr pr)) ((probeBankSource a b pr).map (v ∘ Sum.inl) |>.getD false))
          else 0 := by
    intro S _ _ a b u v
    rw [run_append, run_singleton, Scatter.layer_act]
    have hbas : basis u = tensor (basis (u ∘ Sum.inl)) (basis (u ∘ Sum.inr)) := by
      rw [← tensor_basis]; congr 1; funext z; cases z <;> rfl
    rw [hbas, parallel_run, run_nil, tensor, basis]
    have h1 : Scatter.copyWord (probeBankSource a b) v ∘ Sum.inl = v ∘ Sum.inl := rfl
    have h2 : Scatter.copyWord (probeBankSource a b) v ∘ Sum.inr =
        fun pr => xor (v (.inr pr)) ((probeBankSource a b pr).map (v ∘ Sum.inl) |>.getD false) := rfl
    rw [h1, h2]
    by_cases hv : v ∘ Sum.inl = u ∘ Sum.inl <;> simp [hv]
  have hcond_iff :
      (y ∘ Sum.inl = x ∘ Sum.inl ∧ y ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl = x ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl) ↔
      (y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr ∧
        y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl =
          x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl) := by
    constructor
    · rintro ⟨hy, hnp⟩
      refine ⟨funext fun r => ?_, funext fun rc => ?_⟩
      · rcases r with u | (⟨i, p⟩ | (⟨j, p⟩ | (lw | (il | oc))))
        · exact congrFun hy u
        · exact congrFun hnp (.inl ⟨.inl i, p⟩)
        · exact congrFun hnp (.inl ⟨.inr j, .inl p⟩)
        · exact congrFun hnp (.inr (.inl lw))
        · exact congrFun hnp (.inr (.inr (.inl il)))
        · exact congrFun hnp (.inr (.inr (.inr oc)))
      · rcases rc with ⟨⟨j, m'⟩, u⟩
        exact congrFun hnp (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)
    · rintro ⟨hr, hrc⟩
      refine ⟨funext fun u => congrFun hr (.inl u), funext fun np => ?_⟩
      rcases np with ⟨i | j, p | ⟨m', pos⟩⟩ | (lw | (il | oc))
      · exact congrFun hr (.inr (.inl ⟨i, .inl p⟩))
      · exact congrFun hr (.inr (.inl ⟨i, .inr ⟨m', pos⟩⟩))
      · exact congrFun hr (.inr (.inr (.inl ⟨j, p⟩)))
      · have hq := congrFun hrc ⟨⟨j, m'⟩, rowFinEquiv (B.k1 j) pos⟩
        simpa [liftYEquiv, catRProbesEquiv, probesEquiv, PairBlock.embCatR, posOfFin, rowFinEquiv,
          Function.comp_apply] using hq
      · exact congrFun hr (.inr (.inr (.inr (.inl lw))))
      · exact congrFun hr (.inr (.inr (.inr (.inr (.inl il)))))
      · exact congrFun hr (.inr (.inr (.inr (.inr (.inr oc)))))
  by_cases hc : y ∘ Sum.inl = x ∘ Sum.inl ∧
      y ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl = x ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl
  · obtain ⟨hy, hnp⟩ := hc
    obtain ⟨hr, hrc⟩ := hcond_iff.mp ⟨hy, hnp⟩
    rw [ite_eq_left hy, ite_eq_left hr, cPre5Local, heval_both, heval_both]
    change (if y ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl = x ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl then _ else 0) =
      if y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl =
          x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl then _ else 0
    rw [ite_eq_left hnp, ite_eq_left hrc]
    congr 1
    funext ⟨p, q⟩
    fin_cases q <;> rfl
  · have hc2 := mt hcond_iff.mpr hc
    by_cases hy : y ∘ Sum.inl = x ∘ Sum.inl
    · have hnp : y ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl ≠ x ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl :=
        fun h => hc ⟨hy, h⟩
      rw [ite_eq_left hy, heval_both]
      change (if y ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl = x ∘ Sum.inr ∘ probesEquiv B ∘ Sum.inl then _ else 0) = _
      rw [ite_eq_right hnp]
      by_cases hr : y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr =
          x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr
      · have hrc : y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl ≠
            x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl := fun h => hc2 ⟨hr, h⟩
        rw [ite_eq_left hr, cPre5Local, heval_both]
        change 0 = if y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl =
            x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inl ∘ Sum.inl then _ else 0
        rw [ite_eq_right hrc]
      · rw [ite_eq_right hr, ← linearRun_apply, map_zero]; rfl
    · rw [ite_eq_right hy]
      have hr : y ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr ≠
          x ∘ liftYEquiv B (catRProbesEquiv B) ∘ Sum.inr :=
        fun h => hy (funext fun u => congrFun h (.inl u))
      rw [ite_eq_right hr, ← linearRun_apply, map_zero]; rfl

private theorem run_pairBeforePortOutHL_eq (ψ : Ket (Y ⊕ B.PairCore)) :
    run (pairBeforePortOutHL B) ψ = run (beforePortOutHLY B) ψ := by
  apply run_eq_of_basis
  intro x
  funext y
  rw [pairBeforePortOutHL, beforePortOutHLY, liftProgram_run_basis, liftProgram_run_basis]
  have hcond_iff :
      (y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr ∧
        (∀ i : B.I0, (fun r => y (.inr (B.embPortInL i r))) = (fun r => x (.inr (B.embPortInL i r))) ∧
          (fun mp => y (.inr (.inl ⟨.inl i, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inl i, .inr mp⟩)))) ∧
        (∀ j : B.I1, (fun q => y (.inr (.inl ⟨.inr j, q⟩))) = (fun q => x (.inr (.inl ⟨.inr j, q⟩))))) ↔
      y ∘ liftYEquiv B (leftPortOutEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftPortOutEquiv B) ∘ Sum.inr := by
    constructor
    · rintro ⟨haux, hL, hR⟩
      funext r
      rcases r with u | (⟨i, r' | mp⟩ | (⟨j, q⟩ | a))
      · exact congrFun haux (.inl u)
      · exact congrFun (hL i).1 r'
      · exact congrFun (hL i).2 mp
      · exact congrFun (hR j) q
      · exact congrFun haux (.inr a)
    · intro hr
      refine ⟨funext fun z => ?_, fun i => ⟨funext fun r' => ?_, funext fun mp => ?_⟩, fun j => funext fun q => ?_⟩
      · rcases z with u | a
        · exact congrFun hr (.inl u)
        · exact congrFun hr (.inr (.inr (.inr a)))
      · exact congrFun hr (.inr (.inl ⟨i, .inl r'⟩))
      · exact congrFun hr (.inr (.inl ⟨i, .inr mp⟩))
      · exact congrFun hr (.inr (.inr (.inl ⟨j, q⟩)))
  by_cases h1 : y ∘ liftYEquiv B (leftPortOutEquiv B) ∘ Sum.inr =
      x ∘ liftYEquiv B (leftPortOutEquiv B) ∘ Sum.inr
  · obtain ⟨haux, hL, hR⟩ := hcond_iff.mpr h1
    rw [ite_eq_left haux, ite_eq_left h1, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
      familyProgram_run_ket]
    simp only [familyKet, Fintype.prod_sum_type, run_nil, run_singleton, allHLayer_basis,
      liftYEquiv, pairCoreEquiv, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
    have hR1 : (∏ j : B.I1, basis (fun w => x (.inr (.inl ⟨.inr j, w⟩)))
        (fun w => y (.inr (.inl ⟨.inr j, w⟩)))) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [basis, hR j]
    rw [hR1, mul_one]
    have hLprod :
        (∏ i : B.I0, run (sitePortOutHProg (B.k0 i))
            (basis fun w => x (.inr (.inl ⟨.inl i, w⟩))) (fun w => y (.inr (.inl ⟨.inl i, w⟩)))) =
          ∏ i : B.I0, Slots.scale ^ (B.k0 i + 1) *
            charY (fun r => x (.inr (B.embPortOutL i r))) (fun r => y (.inr (B.embPortOutL i r))) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [run_sitePortOutHProg_basis]
      exact ite_eq_left (hL i)
    change (∏ i : B.I0, run (sitePortOutHProg (B.k0 i))
        (basis fun w => x (.inr (.inl ⟨.inl i, w⟩))) (fun w => y (.inr (.inl ⟨.inl i, w⟩)))) = _
    rw [hLprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hcard : Fintype.card (LeftPortOutWire B) = ∑ i : B.I0, (B.k0 i + 1) := by
      rw [Fintype.card_sigma]; simp
    rw [hcard]
    congr 1
    unfold charY
    rw [Fintype.prod_sigma]
    rfl
  · rw [ite_eq_right h1]
    by_cases haux : y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr =
        x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr
    · rw [ite_eq_left haux, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
        familyProgram_run_ket]
      simp only [familyKet, Fintype.prod_sum_type, run_nil, liftYEquiv, pairCoreEquiv,
        Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
      have hnot : ¬((∀ i : B.I0,
          (fun r => y (.inr (B.embPortInL i r))) = (fun r => x (.inr (B.embPortInL i r))) ∧
          (fun mp => y (.inr (.inl ⟨.inl i, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inl i, .inr mp⟩)))) ∧
          (∀ j : B.I1, (fun q => y (.inr (.inl ⟨.inr j, q⟩))) = (fun q => x (.inr (.inl ⟨.inr j, q⟩))))) :=
        fun h => h1 (hcond_iff.mp ⟨haux, h⟩)
      by_cases hL : ∀ i : B.I0,
          (fun r => y (.inr (B.embPortInL i r))) = (fun r => x (.inr (B.embPortInL i r))) ∧
          (fun mp => y (.inr (.inl ⟨.inl i, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inl i, .inr mp⟩)))
      · have hnotR : ¬∀ j : B.I1, (fun q => y (.inr (.inl ⟨.inr j, q⟩))) = (fun q => x (.inr (.inl ⟨.inr j, q⟩))) :=
          fun hR => hnot ⟨hL, hR⟩
        push Not at hnotR
        obtain ⟨j₀, hj₀⟩ := hnotR
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [basis, hj₀]), mul_zero]
      · push Not at hL
        obtain ⟨i₀, hi₀⟩ := hL
        have hz : run (sitePortOutHProg (B.k0 i₀))
            (basis fun w => x (.inr (.inl ⟨.inl i₀, w⟩)))
            (fun w => y (.inr (.inl ⟨.inl i₀, w⟩))) = 0 := by
          rw [run_sitePortOutHProg_basis]
          exact ite_eq_right (fun h => hi₀ h.1 h.2)
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz, zero_mul]
    · rw [ite_eq_right haux]

private theorem run_pairBeforePortOutHR_eq (ψ : Ket (Y ⊕ B.PairCore)) :
    run (pairBeforePortOutHR B) ψ = run (beforePortOutHRY B) ψ := by
  apply run_eq_of_basis
  intro x
  funext y
  rw [pairBeforePortOutHR, beforePortOutHRY, liftProgram_run_basis, liftProgram_run_basis]
  have hcond_iff :
      (y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr ∧
        (∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, p⟩)))) ∧
        (∀ j : B.I1, (fun r' => y (.inr (B.embPortInR j r'))) = (fun r' => x (.inr (B.embPortInR j r'))) ∧
          (fun mp => y (.inr (.inl ⟨.inr j, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inr j, .inr mp⟩))))) ↔
      y ∘ liftYEquiv B (rightPortOutEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (rightPortOutEquiv B) ∘ Sum.inr := by
    constructor
    · rintro ⟨haux, hL, hR⟩
      funext r
      rcases r with u | (⟨i, p⟩ | (⟨j, r' | mp⟩ | a))
      · exact congrFun haux (.inl u)
      · exact congrFun (hL i) p
      · exact congrFun (hR j).1 r'
      · exact congrFun (hR j).2 mp
      · exact congrFun haux (.inr a)
    · intro hr
      refine ⟨funext fun z => ?_, fun i => funext fun p => ?_,
        fun j => ⟨funext fun r' => ?_, funext fun mp => ?_⟩⟩
      · rcases z with u | a
        · exact congrFun hr (.inl u)
        · exact congrFun hr (.inr (.inr (.inr a)))
      · exact congrFun hr (.inr (.inl ⟨i, p⟩))
      · exact congrFun hr (.inr (.inr (.inl ⟨j, .inl r'⟩)))
      · exact congrFun hr (.inr (.inr (.inl ⟨j, .inr mp⟩)))
  by_cases h1 : y ∘ liftYEquiv B (rightPortOutEquiv B) ∘ Sum.inr =
      x ∘ liftYEquiv B (rightPortOutEquiv B) ∘ Sum.inr
  · obtain ⟨haux, hL, hR⟩ := hcond_iff.mpr h1
    rw [ite_eq_left haux, ite_eq_left h1, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
      familyProgram_run_ket]
    simp only [familyKet, Fintype.prod_sum_type, run_nil, run_singleton, allHLayer_basis,
      liftYEquiv, pairCoreEquiv, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
    have hL1 : (∏ i : B.I0, basis (fun w => x (.inr (.inl ⟨.inl i, w⟩)))
        (fun w => y (.inr (.inl ⟨.inl i, w⟩)))) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [basis, hL i]
    rw [hL1, one_mul]
    have hRprod :
        (∏ j : B.I1, run (sitePortOutHProg (B.k1 j))
            (basis fun w => x (.inr (.inl ⟨.inr j, w⟩))) (fun w => y (.inr (.inl ⟨.inr j, w⟩)))) =
          ∏ j : B.I1, Slots.scale ^ (B.k1 j + 1) *
            charY (fun r' => x (.inr (B.embPortOutR j r'))) (fun r' => y (.inr (B.embPortOutR j r'))) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [run_sitePortOutHProg_basis]
      exact ite_eq_left (hR j)
    change (∏ j : B.I1, run (sitePortOutHProg (B.k1 j))
        (basis fun w => x (.inr (.inl ⟨.inr j, w⟩))) (fun w => y (.inr (.inl ⟨.inr j, w⟩)))) = _
    rw [hRprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hcard : Fintype.card (RightPortOutWire B) = ∑ j : B.I1, (B.k1 j + 1) := by
      rw [Fintype.card_sigma]; simp
    rw [hcard]
    congr 1
    unfold charY
    rw [Fintype.prod_sigma]
    rfl
  · rw [ite_eq_right h1]
    by_cases haux : y ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr =
        x ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr
    · rw [ite_eq_left haux, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
        familyProgram_run_ket]
      simp only [familyKet, Fintype.prod_sum_type, run_nil, liftYEquiv, pairCoreEquiv,
        Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
      have hnot : ¬((∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, p⟩)))) ∧
          (∀ j : B.I1, (fun r' => y (.inr (B.embPortInR j r'))) = (fun r' => x (.inr (B.embPortInR j r'))) ∧
          (fun mp => y (.inr (.inl ⟨.inr j, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inr j, .inr mp⟩))))) :=
        fun h => h1 (hcond_iff.mp ⟨haux, h⟩)
      by_cases hL : ∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, p⟩)))
      · have hnotR : ¬∀ j : B.I1,
            (fun r' => y (.inr (B.embPortInR j r'))) = (fun r' => x (.inr (B.embPortInR j r'))) ∧
            (fun mp => y (.inr (.inl ⟨.inr j, .inr mp⟩))) = (fun mp => x (.inr (.inl ⟨.inr j, .inr mp⟩))) :=
          fun hR => hnot ⟨hL, hR⟩
        push Not at hnotR
        obtain ⟨j₀, hj₀⟩ := hnotR
        have hz : run (sitePortOutHProg (B.k1 j₀))
            (basis fun w => x (.inr (.inl ⟨.inr j₀, w⟩)))
            (fun w => y (.inr (.inl ⟨.inr j₀, w⟩))) = 0 := by
          rw [run_sitePortOutHProg_basis]
          exact ite_eq_right (fun h => hj₀ h.1 h.2)
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hz, mul_zero]
      · push Not at hL
        obtain ⟨i₀, hi₀⟩ := hL
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [basis, hi₀]), zero_mul]
    · rw [ite_eq_right haux]

private theorem pairBoundary_decompose (ψ : Ket (Y ⊕ B.PairCore)) :
    run (pairBoundary B) ψ =
      run (bndRightCat B)
        (run (bndProbes B)
          (run (bndInPre B)
            (run (bndLeftCatCopy B) ψ))) := by
  have haux_basis (a b : PairAux B → Bool) :
      run (pairBoundaryAux B) (basis a) b =
        if (fun y => b (.inr (.inl (.inl (.inl y))))) = (fun y => a (.inr (.inl (.inl (.inl y))))) ∧
           (fun y => b (.inr (.inl (.inl (.inr (.inr y)))))) = (fun y => a (.inr (.inl (.inl (.inr (.inr y)))))) ∧
           (fun y => b (.inr (.inr (.inr y)))) = (fun y => a (.inr (.inr (.inr y)))) then
          run [allHLayer B.LeftCatWire] (basis (a ∘ Sum.inl)) (b ∘ Sum.inl) *
          run [allHLayer Y] (basis fun y => a (.inr (.inl (.inl (.inr (.inl y))))))
            (fun y => b (.inr (.inl (.inl (.inr (.inl y)))))) *
          run [allHLayer Y] (basis fun y => a (.inr (.inl (.inr y))))
            (fun y => b (.inr (.inl (.inr y)))) *
          run [allHLayer (B.ProbeIdx × Fin 4)] (basis fun pr => a (.inr (.inr (.inl pr))))
            (fun pr => b (.inr (.inr (.inl pr))))
        else 0 := by
    have hbas : basis a =
        tensor (basis (a ∘ Sum.inl))
          (tensor
            (tensor
              (tensor (basis fun y => a (.inr (.inl (.inl (.inl y)))))
                (tensor (basis fun y => a (.inr (.inl (.inl (.inr (.inl y))))))
                  (basis fun y => a (.inr (.inl (.inl (.inr (.inr y))))))))
              (basis fun y => a (.inr (.inl (.inr y)))))
            (tensor (basis fun pr => a (.inr (.inr (.inl pr))))
              (basis fun y => a (.inr (.inr (.inr y)))))) := by
      simp only [← tensor_basis]
      congr 1
      funext w
      rcases w with lw | (((y | (y | y)) | y) | (pr | y)) <;> rfl
    rw [hbas, pairBoundaryAux, parallel_run, parallel_run, parallel_run, parallel_run,
      parallel_run, parallel_run, run_nil, run_nil, run_nil]
    simp only [tensor, basis]
    by_cases h1 : (fun y => b (.inr (.inl (.inl (.inl y))))) = (fun y => a (.inr (.inl (.inl (.inl y))))) <;>
      by_cases h2 : (fun y => b (.inr (.inl (.inl (.inr (.inr y)))))) = (fun y => a (.inr (.inl (.inl (.inr (.inr y)))))) <;>
      by_cases h3 : (fun y => b (.inr (.inr (.inr y)))) = (fun y => a (.inr (.inr (.inr y))))
    · have h1' : (b ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) = (fun y => a (.inr (.inl (.inl (.inl y))))) := h1
      have h2' : (b ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr) = (fun y => a (.inr (.inl (.inl (.inr (.inr y)))))) := h2
      have h3' : (b ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) = (fun y => a (.inr (.inr (.inr y)))) := h3
      simp only [h1, h2, h3, and_self, ite_true]
      simp only [Function.comp_def] at h1' h2' h3' ⊢
      rw [ite_eq_left h1', ite_eq_left h2', ite_eq_left h3']
      ring
    · have h3' : ((b ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr ≠ (fun y => a (.inr (.inr (.inr y)))) := h3
      simp only [h1, h2, h3, and_false, ite_false]
      rw [ite_eq_right h3']; ring
    · have h2' : ((((b ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr ≠
          (fun y => a (.inr (.inl (.inl (.inr (.inr y)))))) := h2
      simp only [h1, h2, h3, false_and, and_false, ite_false]
      rw [ite_eq_right h2']; ring
    · have h3' : ((b ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr ≠ (fun y => a (.inr (.inr (.inr y)))) := h3
      simp only [h1, h2, h3, and_false, ite_false]
      rw [ite_eq_right h3']; ring
    · have h1' : (((b ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl ≠
          (fun y => a (.inr (.inl (.inl (.inl y))))) := h1
      simp only [h1, h2, h3, false_and, ite_false]
      rw [ite_eq_right h1']; ring
    · have h1' : (((b ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl ≠
          (fun y => a (.inr (.inl (.inl (.inl y))))) := h1
      simp only [h1, h2, h3, false_and, ite_false]
      rw [ite_eq_right h1']; ring
    · have h1' : (((b ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl ≠
          (fun y => a (.inr (.inl (.inl (.inl y))))) := h1
      simp only [h1, h2, h3, false_and, ite_false]
      rw [ite_eq_right h1']; ring
    · have h1' : (((b ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl ≠
          (fun y => a (.inr (.inl (.inl (.inl y))))) := h1
      simp only [h1, h2, h3, false_and, ite_false]
      rw [ite_eq_right h1']; ring
  let hfixed_pred (x y : Y ⊕ B.PairCore → Bool) : Prop :=
    y ∘ Sum.inl = x ∘ Sum.inl ∧
    (∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))) ∧
    (∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inr j, .inl p⟩)))) ∧
    (fun z => y (.inr (B.embInPort z))) = (fun z => x (.inr (B.embInPort z))) ∧
    (fun z => y (.inr (B.embInPost z))) = (fun z => x (.inr (B.embInPost z))) ∧
    (fun z => y (.inr (B.embOutPort z))) = (fun z => x (.inr (B.embOutPort z))) ∧
    (fun z => y (.inr (B.embOutPost z))) = (fun z => x (.inr (B.embOutPost z)))
  let hval (x y : Y ⊕ B.PairCore → Bool) : ℂ :=
    (∏ im : LeftRowIdx B,
      run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
        (fun u => y (.inr (B.embCatL im.1 im.2 u)))) *
    (∏ jm : RightRowIdx B,
      run (cKappa (B.k1 jm.1 + 1) (TrackC2.rowOdd jm.2))
        (basis fun u => x (.inr (B.embCatR jm.1 jm.2 u)))
        (fun u => y (.inr (B.embCatR jm.1 jm.2 u)))) *
    run [allHLayer B.LeftCatWire] (basis fun lw => x (.inr (B.embCopyL lw)))
      (fun lw => y (.inr (B.embCopyL lw))) *
    run [allHLayer Y] (basis fun z => x (.inr (B.embInPre z))) (fun z => y (.inr (B.embInPre z))) *
    run [allHLayer Y] (basis fun z => x (.inr (B.embInPreCopy z))) (fun z => y (.inr (B.embInPreCopy z))) *
    run [allHLayer (B.ProbeIdx × Fin 4)] (basis fun pr => x (.inr (B.embProbe pr.1 pr.2)))
      (fun pr => y (.inr (B.embProbe pr.1 pr.2)))
  -- Compute both sides on `basis x` at `y`
  have hlhs_basis (x y : Y ⊕ B.PairCore → Bool) :
      run (pairBoundary B) (basis x) y = if hfixed_pred x y then hval x y else 0 := by
    have hpar_append : parallel ([] : Program Y)
        (liftProgram (pairCoreEquiv B) (pairBoundaryChoi B) ++
          liftProgram (pairCoreAuxEquiv B) (pairBoundaryAux B)) =
        parallel ([] : Program Y) (liftProgram (pairCoreEquiv B) (pairBoundaryChoi B)) ++
          parallel ([] : Program Y) (liftProgram (pairCoreAuxEquiv B) (pairBoundaryAux B)) := by
      have padded {X : Type} [DecidableEq X] (p : Program X) :
          parallel ([] : Program Y) p = p.map (parallelLayer (idle : Layer Y) ·) := by
        cases p <;> rfl
      simp only [padded, List.map_append]
    rw [pairBoundary, pairBoundaryCore, hpar_append, run_append,
      run_parallel_nil_liftProgram, run_parallel_nil_liftProgram]
    rw [liftProgram_comp_basis (liftYEquiv B (pairCoreAuxEquiv B))
      (liftYEquiv B (pairCoreEquiv B)) (by rintro a c h; cases h)]
    have hy_iff :
        (∀ w : Y ⊕ B.PairCore,
          (∀ a : PairAux B, w ≠ liftYEquiv B (pairCoreAuxEquiv B) (.inl a)) →
          (∀ c : ParallelChoi B.catArity, w ≠ liftYEquiv B (pairCoreEquiv B) (.inl c)) → y w = x w) ↔
        y ∘ Sum.inl = x ∘ Sum.inl := by
      constructor
      · intro h; funext u
        exact h (.inl u) (by intro a h; cases h) (by intro c h; cases h)
      · intro h w ha hc
        rcases w with u | (c | a)
        · exact congrFun h u
        · exact absurd rfl (hc c)
        · exact absurd rfl (ha a)
    by_cases hfix : hfixed_pred x y
    · have hfix' := hfix
      obtain ⟨hy, hLp, hRp, hInP, hInPo, hOutP, hOutPo⟩ := hfix
      rw [ite_eq_left hfix', ite_eq_left (hy_iff.mpr hy)]
      rw [haux_basis]
      have haux_cond :
          (fun z => y (.inr (B.embInPort z))) = (fun z => x (.inr (B.embInPort z))) ∧
          (fun z => y (.inr (B.embInPost z))) = (fun z => x (.inr (B.embInPost z))) ∧
          (fun z : Y ⊕ Y => y (.inr (.inr (.inr (.inr (.inr z)))))) =
            (fun z : Y ⊕ Y => x (.inr (.inr (.inr (.inr (.inr z)))))) := by
        refine ⟨hInP, hInPo, funext fun z => ?_⟩
        cases z with
        | inl u => exact congrFun hOutP u
        | inr u => exact congrFun hOutPo u
      change (if (fun z => y (.inr (B.embInPort z))) = (fun z => x (.inr (B.embInPort z))) ∧
            (fun z => y (.inr (B.embInPost z))) = (fun z => x (.inr (B.embInPost z))) ∧
            (fun z : Y ⊕ Y => y (.inr (.inr (.inr (.inr (.inr z)))))) =
              (fun z : Y ⊕ Y => x (.inr (.inr (.inr (.inr (.inr z)))))) then _ else 0) * _ = _
      rw [ite_eq_left haux_cond]
      rw [pairBoundaryChoi, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
        familyProgram_run_ket]
      simp only [familyKet, Fintype.prod_sum_type, liftYEquiv, pairCoreEquiv,
        Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
      have hLcat :
          (∏ i : B.I0, run (siteRowProg (B.k0 i) fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m))
              (basis fun w => x (.inr (.inl ⟨.inl i, w⟩)))
              (fun w => y (.inr (.inl ⟨.inl i, w⟩)))) =
            ∏ im : LeftRowIdx B,
              run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
                (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
                (fun u => y (.inr (B.embCatL im.1 im.2 u))) := by
        rw [Fintype.prod_sigma]
        apply Finset.prod_congr rfl
        intro i _
        rw [run_siteRowProg_basis]
        exact ite_eq_left (hLp i)
      have hRcat :
          (∏ j : B.I1, run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
              (basis fun w => x (.inr (.inl ⟨.inr j, w⟩)))
              (fun w => y (.inr (.inl ⟨.inr j, w⟩)))) =
            ∏ jm : RightRowIdx B,
              run (cKappa (B.k1 jm.1 + 1) (TrackC2.rowOdd jm.2))
                (basis fun u => x (.inr (B.embCatR jm.1 jm.2 u)))
                (fun u => y (.inr (B.embCatR jm.1 jm.2 u))) := by
        rw [Fintype.prod_sigma]
        apply Finset.prod_congr rfl
        intro j _
        rw [run_siteRowProg_basis]
        exact ite_eq_left (hRp j)
      change (((run [allHLayer B.LeftCatWire] (basis fun lw => x (.inr (B.embCopyL lw)))
            (fun lw => y (.inr (B.embCopyL lw))) *
          run [allHLayer Y] (basis fun z => x (.inr (B.embInPre z)))
            (fun z => y (.inr (B.embInPre z)))) *
          run [allHLayer Y] (basis fun z => x (.inr (B.embInPreCopy z)))
            (fun z => y (.inr (B.embInPreCopy z)))) *
          run [allHLayer (B.ProbeIdx × Fin 4)] (basis fun pr => x (.inr (B.embProbe pr.1 pr.2)))
            (fun pr => y (.inr (B.embProbe pr.1 pr.2)))) *
        ((∏ i : B.I0, run (siteRowProg (B.k0 i) fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m))
          (basis fun w => x (.inr (.inl ⟨.inl i, w⟩)))
          (fun w => y (.inr (.inl ⟨.inl i, w⟩)))) *
        (∏ j : B.I1, run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
          (basis fun w => x (.inr (.inl ⟨.inr j, w⟩)))
          (fun w => y (.inr (.inl ⟨.inr j, w⟩))))) = _
      rw [hLcat, hRcat]
      dsimp only [hval]
      ring
    · rw [ite_eq_right hfix]
      by_cases hy : y ∘ Sum.inl = x ∘ Sum.inl
      · rw [ite_eq_left (hy_iff.mpr hy)]
        by_cases haux_cond :
            (fun z => y (.inr (B.embInPort z))) = (fun z => x (.inr (B.embInPort z))) ∧
            (fun z => y (.inr (B.embInPost z))) = (fun z => x (.inr (B.embInPost z))) ∧
            (fun z : Y ⊕ Y => y (.inr (.inr (.inr (.inr (.inr z)))))) =
              (fun z : Y ⊕ Y => x (.inr (.inr (.inr (.inr (.inr z))))))
        · have hnotLR : ¬((∀ i : B.I0,
              (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))) ∧
              (∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inr j, .inl p⟩))))) := by
            rintro ⟨hLp, hRp⟩
            apply hfix
            refine ⟨hy, hLp, hRp, haux_cond.1, haux_cond.2.1,
              funext fun z => congrFun haux_cond.2.2 (.inl z),
              funext fun z => congrFun haux_cond.2.2 (.inr z)⟩
          rw [pairBoundaryChoi, ← familyKet_basis (fun c : B.CatIdx => ChoiBits (B.catArity c)),
            familyProgram_run_ket]
          simp only [familyKet, Fintype.prod_sum_type, liftYEquiv, pairCoreEquiv,
            Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
          by_cases hLp : ∀ i : B.I0,
              (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))
          · have hnotR : ¬∀ j : B.I1,
                (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inr j, .inl p⟩))) :=
              fun hRp => hnotLR ⟨hLp, hRp⟩
            push Not at hnotR
            obtain ⟨j₀, hj₀⟩ := hnotR
            have hz : run (siteRowProg (B.k1 j₀) fun m' => cKappa (B.k1 j₀ + 1) (TrackC2.rowOdd m'))
                (basis fun w => x (.inr (.inl ⟨.inr j₀, w⟩)))
                (fun w => y (.inr (.inl ⟨.inr j₀, w⟩))) = 0 := by
              rw [run_siteRowProg_basis]; exact ite_eq_right hj₀
            rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hz, mul_zero, mul_zero]
          · push Not at hLp
            obtain ⟨i₀, hi₀⟩ := hLp
            have hz : run (siteRowProg (B.k0 i₀) fun m => cKappa (B.k0 i₀ + 1) (TrackC2.rowOdd m))
                (basis fun w => x (.inr (.inl ⟨.inl i₀, w⟩)))
                (fun w => y (.inr (.inl ⟨.inl i₀, w⟩))) = 0 := by
              rw [run_siteRowProg_basis]; exact ite_eq_right hi₀
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz, zero_mul, mul_zero]
        · rw [haux_basis]
          change (if (fun z => y (.inr (B.embInPort z))) = (fun z => x (.inr (B.embInPort z))) ∧
                (fun z => y (.inr (B.embInPost z))) = (fun z => x (.inr (B.embInPost z))) ∧
                (fun z : Y ⊕ Y => y (.inr (.inr (.inr (.inr (.inr z)))))) =
                  (fun z : Y ⊕ Y => x (.inr (.inr (.inr (.inr (.inr z)))))) then _ else 0) * _ = 0
          rw [ite_eq_right haux_cond, zero_mul]
      · rw [ite_eq_right (mt hy_iff.mp hy)]
  have hrhs_basis (x y : Y ⊕ B.PairCore → Bool) :
      run (bndRightCat B) (run (bndProbes B) (run (bndInPre B) (run (bndLeftCatCopy B) (basis x)))) y =
        if hfixed_pred x y then hval x y else 0 := by
    -- Expand linearly through the 4 disjoint lifted programs
    have h12 : ∀ z : Y ⊕ B.PairCore → Bool,
        run (bndInPre B) (run (bndLeftCatCopy B) (basis x)) z =
          if ∀ w, (∀ a₁, w ≠ liftYEquiv B (inPrePairEquiv B) (.inl a₁)) →
                  (∀ a₂, w ≠ liftYEquiv B (leftCatCopyEquiv B) (.inl a₂)) → z w = x w then
            (run [allHLayer Y] (basis fun u => x (.inr (B.embInPre u))) (fun u => z (.inr (B.embInPre u))) *
             run [allHLayer Y] (basis fun u => x (.inr (B.embInPreCopy u))) (fun u => z (.inr (B.embInPreCopy u)))) *
            ((∏ im : LeftRowIdx B,
                run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
                  (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
                  (fun u => z (.inr (B.embCatL im.1 im.2 u)))) *
             run [allHLayer B.LeftCatWire] (basis fun lw => x (.inr (B.embCopyL lw)))
               (fun lw => z (.inr (B.embCopyL lw))))
          else 0 := by
      intro z
      rw [bndInPre, bndLeftCatCopy, liftProgram_comp_basis (liftYEquiv B (inPrePairEquiv B))
        (liftYEquiv B (leftCatCopyEquiv B)) (by rintro (u | u) ⟨⟨i, m⟩, v | v⟩ h <;> cases h)]
      split_ifs
      · congr 1
        · have hbas : basis (x ∘ liftYEquiv B (inPrePairEquiv B) ∘ Sum.inl) =
              tensor (basis fun u => x (.inr (B.embInPre u)))
                (basis fun u => x (.inr (B.embInPreCopy u))) := by
            rw [← tensor_basis]; congr 1; funext w; cases w <;> rfl
          rw [hbas, parallel_run]; rfl
        · rw [← familyKet_basis (LeftRowPairWire B), familyProgram_run_ket]
          have hpair (im : LeftRowIdx B) :
              run (parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
                  [allHLayer (Fin (2 ^ (B.k0 im.1 + 1)))])
                (basis fun w => x (.inr (leftCatCopyEquiv B (.inl ⟨im, w⟩))))
                (fun w => z (.inr (leftCatCopyEquiv B (.inl ⟨im, w⟩)))) =
              run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
                (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
                (fun u => z (.inr (B.embCatL im.1 im.2 u))) *
              run [allHLayer (Fin (2 ^ (B.k0 im.1 + 1)))]
                (basis fun u => x (.inr (B.embCopyL ⟨im.1, im.2, u⟩)))
                (fun u => z (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) := by
            have hbas : basis (fun w => x (.inr (leftCatCopyEquiv B (.inl ⟨im, w⟩)))) =
                tensor (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
                  (basis fun u => x (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) := by
              rw [← tensor_basis]; congr 1; funext w; cases w <;> rfl
            rw [hbas, parallel_run]; rfl
          simp only [familyKet, liftYEquiv, Equiv.coe_fn_mk, Function.comp_apply]
          simp_rw [hpair, Finset.prod_mul_distrib]
          congr 1
          simp only [run_singleton, allHLayer_basis, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, Fintype.card_fin]
          let eW : ((im : LeftRowIdx B) × Fin (2 ^ (B.k0 im.1 + 1))) ≃ B.LeftCatWire :=
            ⟨fun ⟨⟨i, m⟩, u⟩ => ⟨i, m, u⟩, fun ⟨i, m, u⟩ => ⟨⟨i, m⟩, u⟩,
              fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          have hcard : Fintype.card B.LeftCatWire = ∑ im : LeftRowIdx B, 2 ^ (B.k0 im.1 + 1) := by
            rw [← Fintype.card_congr eW, Fintype.card_sigma]; simp
          rw [hcard]
          congr 1
          unfold charY
          rw [← Equiv.prod_comp eW]
          symm
          rw [Fintype.prod_sigma]
          rfl
      · rfl
    have h34 : ∀ z : Y ⊕ B.PairCore → Bool,
        run (bndRightCat B) (run (bndProbes B) (basis z)) y =
          if ∀ w, (∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
                  (∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) → y w = z w then
            (if ∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) =
                (fun p => z (.inr (.inl ⟨.inr j, .inl p⟩))) then
              ∏ jm : RightRowIdx B,
                run (cKappa (B.k1 jm.1 + 1) (TrackC2.rowOdd jm.2))
                  (basis fun u => z (.inr (B.embCatR jm.1 jm.2 u)))
                  (fun u => y (.inr (B.embCatR jm.1 jm.2 u)))
            else 0) *
            run [allHLayer (B.ProbeIdx × Fin 4)]
              (basis fun pr => z (.inr (B.embProbe pr.1 pr.2)))
              (fun pr => y (.inr (B.embProbe pr.1 pr.2)))
          else 0 := by
      intro z
      rw [bndRightCat, bndProbes, liftProgram_comp_basis (liftYEquiv B (rightSitesEquiv B))
        (liftYEquiv B (probesOnlyEquiv B)) (by rintro ⟨j, q⟩ pr h; cases h)]
      by_cases hcond : ∀ w, (∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
          (∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) → y w = z w
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        congr 1
        rw [← familyKet_basis (fun j : B.I1 => ChoiBits (B.k1 j + 1)), familyProgram_run_ket]
        simp only [familyKet, liftYEquiv, rightSitesEquiv, Equiv.coe_fn_mk, Function.comp_apply]
        by_cases hRp : ∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) =
            (fun p => z (.inr (.inl ⟨.inr j, .inl p⟩)))
        · rw [ite_eq_left hRp, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro j _
          rw [run_siteRowProg_basis]
          exact ite_eq_left (hRp j)
        · rw [ite_eq_right hRp]
          push Not at hRp
          obtain ⟨j₀, hj₀⟩ := hRp
          have hz : run (siteRowProg (B.k1 j₀) fun m' => cKappa (B.k1 j₀ + 1) (TrackC2.rowOdd m'))
              (basis fun w => z (.inr (.inl ⟨.inr j₀, w⟩)))
              (fun w => y (.inr (.inl ⟨.inr j₀, w⟩))) = 0 := by
            rw [run_siteRowProg_basis]; exact ite_eq_right hj₀
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) hz
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    have hcomp :
        run (bndRightCat B) (run (bndProbes B) (run (bndInPre B) (run (bndLeftCatCopy B) (basis x)))) y =
          ∑ z : Y ⊕ B.PairCore → Bool,
            run (bndInPre B) (run (bndLeftCatCopy B) (basis x)) z *
              run (bndRightCat B) (run (bndProbes B) (basis z)) y := by
      conv_lhs =>
        rw [ket_eq_sum_basis_k (run (bndInPre B) (run (bndLeftCatCopy B) (basis x))),
          ← linearRun_apply (bndProbes B), map_sum, ← linearRun_apply (bndRightCat B), map_sum]
      simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcomp]
    simp_rw [h12, h34]
    -- Unique intermediate word `zMid` agrees with `x` on `(RightSites, Probes)` and with `y` elsewhere
    let zMid : Y ⊕ B.PairCore → Bool := fun w =>
      match w with
      | .inr (.inl ⟨.inr _, _⟩) => x w
      | .inr (.inr (.inr (.inr (.inl _)))) => x w
      | _ => y w
    by_cases hfix : hfixed_pred x y
    · have hfix' := hfix
      obtain ⟨hy, hLp, hRp, hInP, hInPo, hOutP, hOutPo⟩ := hfix
      rw [ite_eq_left hfix']
      have hz1 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (inPrePairEquiv B) (.inl a₁)) →
          (∀ a₂, w ≠ liftYEquiv B (leftCatCopyEquiv B) (.inl a₂)) → zMid w = x w := by
        intro w h1 h2
        rcases w with u | (⟨i | j, p | ⟨m, pos⟩⟩ | (lw | (((u | (u | u)) | u) | (pr | (u | u)))))
        · exact congrFun hy u
        · exact congrFun (hLp i) p
        · exact absurd (by
            change Sum.inr (Sum.inl ⟨.inl i, .inr (m, pos)⟩) =
              Sum.inr (B.embCatL i m (rowFinEquiv (B.k0 i) pos))
            simp [PairBlock.embCatL, posOfFin, rowFinEquiv]) (h2 ⟨⟨i, m⟩, .inl (rowFinEquiv (B.k0 i) pos)⟩)
        · rfl
        · rfl
        · exact absurd rfl (h2 ⟨⟨lw.1, lw.2.1⟩, .inr lw.2.2⟩)
        · exact congrFun hInP u
        · exact absurd rfl (h1 (.inl u))
        · exact congrFun hInPo u
        · exact absurd rfl (h1 (.inr u))
        · rfl
        · exact congrFun hOutP u
        · exact congrFun hOutPo u
      have hz2 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
          (∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) → y w = zMid w := by
        intro w h1 h2
        rcases w with u | (⟨i | j, p⟩ | (lw | (il | (pr | oc))))
        · rfl
        · rfl
        · exact absurd rfl (h1 ⟨j, p⟩)
        · rfl
        · rfl
        · exact absurd rfl (h2 pr)
        · rfl
      have hRpz : ∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) =
          (fun p => zMid (.inr (.inl ⟨.inr j, .inl p⟩))) := hRp
      rw [Finset.sum_eq_single zMid]
      · rw [ite_eq_left hz1, ite_eq_left hz2, ite_eq_left hRpz]
        change (run [allHLayer Y] (basis fun u => x (.inr (B.embInPre u))) (fun u => y (.inr (B.embInPre u))) *
            run [allHLayer Y] (basis fun u => x (.inr (B.embInPreCopy u))) (fun u => y (.inr (B.embInPreCopy u)))) *
          ((∏ im : LeftRowIdx B,
              run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
                (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
                (fun u => y (.inr (B.embCatL im.1 im.2 u)))) *
            run [allHLayer B.LeftCatWire] (basis fun lw => x (.inr (B.embCopyL lw)))
              (fun lw => y (.inr (B.embCopyL lw)))) *
          ((∏ jm : RightRowIdx B,
              run (cKappa (B.k1 jm.1 + 1) (TrackC2.rowOdd jm.2))
                (basis fun u => x (.inr (B.embCatR jm.1 jm.2 u)))
                (fun u => y (.inr (B.embCatR jm.1 jm.2 u)))) *
            run [allHLayer (B.ProbeIdx × Fin 4)] (basis fun pr => x (.inr (B.embProbe pr.1 pr.2)))
              (fun pr => y (.inr (B.embProbe pr.1 pr.2)))) = hval x y
        dsimp only [hval]
        ring
      · intro z _ hzne
        by_cases c1 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (inPrePairEquiv B) (.inl a₁)) →
            (∀ a₂, w ≠ liftYEquiv B (leftCatCopyEquiv B) (.inl a₂)) → z w = x w
        · by_cases c2 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
              (∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) → y w = z w
          · exfalso
            apply hzne
            funext w
            rcases w with u | (⟨i | j, p⟩ | (lw | (il | (pr | oc))))
            · exact (c2 (.inl u) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h)).symm
            · exact (c2 (.inr (.inl ⟨.inl i, p⟩)) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h)).symm
            · exact c1 (.inr (.inl ⟨.inr j, p⟩)) (by rintro (u | u) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, u | u⟩ h <;> cases h)
            · exact (c2 (.inr (.inr (.inl lw))) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h)).symm
            · exact (c2 (.inr (.inr (.inr (.inl il)))) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h)).symm
            · exact c1 (.inr (.inr (.inr (.inr (.inl pr))))) (by rintro (u | u) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, u | u⟩ h <;> cases h)
            · exact (c2 (.inr (.inr (.inr (.inr (.inr oc))))) (by rintro ⟨j, q⟩ h; cases h)
                (by intro pr h; cases h)).symm
          · rw [ite_eq_right c2, mul_zero]
        · rw [ite_eq_right c1, zero_mul]
      · exact fun h => absurd (Finset.mem_univ zMid) h
    · rw [ite_eq_right hfix]
      apply Finset.sum_eq_zero
      intro z _
      by_cases c1 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (inPrePairEquiv B) (.inl a₁)) →
          (∀ a₂, w ≠ liftYEquiv B (leftCatCopyEquiv B) (.inl a₂)) → z w = x w
      · by_cases c2 : ∀ w, (∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁)) →
            (∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) → y w = z w
        · by_cases hRpz : ∀ j : B.I1, (fun p => y (.inr (.inl ⟨.inr j, .inl p⟩))) =
              (fun p => z (.inr (.inl ⟨.inr j, .inl p⟩)))
          · exfalso
            apply hfix
            have heq_both (w : Y ⊕ B.PairCore)
                (h1 : ∀ a₁, w ≠ liftYEquiv B (inPrePairEquiv B) (.inl a₁))
                (h2 : ∀ a₂, w ≠ liftYEquiv B (leftCatCopyEquiv B) (.inl a₂))
                (h3 : ∀ a₁, w ≠ liftYEquiv B (rightSitesEquiv B) (.inl a₁))
                (h4 : ∀ a₂, w ≠ liftYEquiv B (probesOnlyEquiv B) (.inl a₂)) : y w = x w :=
              (c2 w h3 h4).trans (c1 w h1 h2)
            refine ⟨funext fun u => heq_both (.inl u) (by rintro (v | v) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h),
              fun i => funext fun p => heq_both (.inr (.inl ⟨.inl i, .inl p⟩))
                (by rintro (v | v) h <;> cases h) (by rintro ⟨⟨i', m⟩, v | v⟩ h <;> cases h)
                (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h),
              fun j => funext fun p =>
                (congrFun (hRpz j) p).trans
                  (c1 (.inr (.inl ⟨.inr j, .inl p⟩)) (by rintro (v | v) h <;> cases h)
                    (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h)),
              funext fun u => heq_both (.inr (B.embInPort u)) (by rintro (v | v) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h),
              funext fun u => heq_both (.inr (B.embInPost u)) (by rintro (v | v) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h),
              funext fun u => heq_both (.inr (B.embOutPort u)) (by rintro (v | v) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h),
              funext fun u => heq_both (.inr (B.embOutPost u)) (by rintro (v | v) h <;> cases h)
                (by rintro ⟨⟨i, m⟩, v | v⟩ h <;> cases h) (by rintro ⟨j, q⟩ h; cases h) (by intro pr h; cases h)⟩
          · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right hRpz, zero_mul, mul_zero]
        · rw [ite_eq_right c2, mul_zero]
      · rw [ite_eq_right c1, zero_mul]
  have hbasis (x : Y ⊕ B.PairCore → Bool) :
      run (pairBoundary B) (basis x) =
        run (bndRightCat B) (run (bndProbes B) (run (bndInPre B) (run (bndLeftCatCopy B) (basis x)))) := by
    funext y
    rw [hlhs_basis, hrhs_basis]
  simpa only [run_append] using run_eq_of_basis (pairBoundary B)
    (bndLeftCatCopy B ++ bndInPre B ++ bndProbes B ++ bndRightCat B)
    (fun x => by simp only [run_append, hbasis x]) ψ

/-! ### 4.4 Diagonal phase functions and Step A unconjugation (`pair_stepA_unconj`) -/

private def swProbeF (v : Y ⊕ B.PairCore → Bool) : Bool :=
  Bank.eval B.pairSwitchProbePoly (v ∘ Sum.inr)

private def swInPreF (v : Y ⊕ B.PairCore → Bool) : Bool :=
  Bank.eval B.pairSwitchInPrePoly (v ∘ Sum.inr)

private def term1F (aIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) : Bool :=
  Bank.eval (B.pairBankTerm1 Sum.inr (fun y => polyConst (aIn y))) v

private def term2F (bIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) : Bool :=
  Bank.eval (B.pairBankTerm2 Sum.inr Sum.inl (fun y => polyConst (bIn y))) v

private def term3F (aIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) : Bool :=
  Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) v

private def diagQALF (aIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) : Bool :=
  (Finset.univ : Finset (LeftRowIdx B)).toList.foldr
    (fun im acc => xor
      ((controlWord (B.k0 im.1 + 1)
          (flipWord (fun r => v (.inr (B.embPortInL im.1 r))) (aIn ∘ B.var0 im.1))
          false false im.2.val).2 &&
        qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) (fun u => v (.inr (B.embCatL im.1 im.2 u))))
      acc)
    false

private theorem phase_diagQALF (aIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) :
    Slots.phase (diagQALF B aIn v) =
      ∏ im : LeftRowIdx B,
        if (controlWord (B.k0 im.1 + 1)
            (flipWord (fun r => v (.inr (B.embPortInL im.1 r))) (aIn ∘ B.var0 im.1))
            false false im.2.val).2 then
          Slots.phase (qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) (fun u => v (.inr (B.embCatL im.1 im.2 u))))
        else 1 := by
  unfold diagQALF
  rw [phase_foldr_xor_k, Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro im _
  cases (controlWord (B.k0 im.1 + 1)
      (flipWord (fun r => v (.inr (B.embPortInL im.1 r))) (aIn ∘ B.var0 im.1))
      false false im.2.val).2 <;> simp [Slots.phase]

private def diagZInPreF (bIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) : Bool :=
  bitDot (fun w => Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v)
    (fun w => v (.inr (B.embInPre w)))

private theorem phase_diagZInPreF (bIn : Y → Bool) (v : Y ⊕ B.PairCore → Bool) :
    Slots.phase (diagZInPreF B bIn v) =
      ∏ w : Y, Slots.phase
        (Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v &&
          v (.inr (B.embInPre w))) := by
  rw [diagZInPreF, phase_bitDot, charY]

/-- Helper: congruence of `swProbeF` when `Copy_L` and `Probes` agree. -/
private theorem swProbeF_congr {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hCopy : ∀ lw, v₁ (.inr (B.embCopyL lw)) = v₂ (.inr (B.embCopyL lw)))
    (hPr : ∀ p q, v₁ (.inr (B.embProbe p q)) = v₂ (.inr (B.embProbe p q))) :
    swProbeF B v₁ = swProbeF B v₂ := by
  unfold swProbeF PairBlock.pairSwitchProbePoly
  generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rw [List.flatMap_cons, Bank.eval_add, Bank.eval_add, ih]
    congr 1
    simp only [Bank.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      Function.comp_apply, hCopy, hPr]

/-- Helper: congruence of `swInPreF` when `InPreCopy` and `Cat_R` agree. -/
private theorem swInPreF_congr {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hIPC : ∀ y, v₁ (.inr (B.embInPreCopy y)) = v₂ (.inr (B.embInPreCopy y)))
    (hCatR : ∀ j m' u, v₁ (.inr (B.embCatR j m' u)) = v₂ (.inr (B.embCatR j m' u))) :
    swInPreF B v₁ = swInPreF B v₂ := by
  unfold swInPreF PairBlock.pairSwitchInPrePoly
  generalize (Finset.univ : Finset (B.RightSwapTerm × Y)).toList = ls
  induction ls with
  | nil => rfl
  | cons rw ls ih =>
    rw [List.flatMap_cons, Bank.eval_add, Bank.eval_add, ih]
    congr 1
    split_ifs <;> simp [Bank.eval, Function.comp_apply, hIPC, hCatR]

/-- Helper: congruence of `term1F` when `PortIn_L`, `Cat_L`, `Copy_L`, `Probes` agree. -/
private theorem term1F_congr (aIn : Y → Bool) {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hPI : ∀ i r, v₁ (.inr (B.embPortInL i r)) = v₂ (.inr (B.embPortInL i r)))
    (hCatL : ∀ i m u, v₁ (.inr (B.embCatL i m u)) = v₂ (.inr (B.embCatL i m u)))
    (hCopy : ∀ lw, v₁ (.inr (B.embCopyL lw)) = v₂ (.inr (B.embCopyL lw)))
    (hPr : ∀ p q, v₁ (.inr (B.embProbe p q)) = v₂ (.inr (B.embProbe p q))) :
    term1F B aIn v₁ = term1F B aIn v₂ := by
  have h1 := phase_pairBankTerm1 B aIn (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr)
  have h2 := phase_pairBankTerm1 B aIn (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr)
  have hv1 : Sum.elim (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr) = v₁ := by funext z; cases z <;> rfl
  have hv2 : Sum.elim (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr) = v₂ := by funext z; cases z <;> rfl
  rw [hv1] at h1; rw [hv2] at h2
  apply phase_inj_k
  change Slots.phase (Bank.eval (B.pairBankTerm1 Sum.inr (fun y => polyConst (aIn y))) v₁) =
    Slots.phase (Bank.eval (B.pairBankTerm1 Sum.inr (fun y => polyConst (aIn y))) v₂)
  rw [h1, h2]
  apply Finset.prod_congr rfl
  intro im _
  have hG (w : Fin (2 ^ (B.k0 im.1 + 1))) :
      Bank.eval (B.pairProbeG id im.1 im.2 w) (v₁ ∘ Sum.inr) =
        Bank.eval (B.pairProbeG id im.1 im.2 w) (v₂ ∘ Sum.inr) := by
    simp only [PairBlock.pairProbeG, eval_sum_map, Bank.eval_add]
    generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; congr 1 <;> (split_ifs <;> simp [Bank.eval, Function.comp_apply, hPr])
  have hpi : (fun r => (v₁ ∘ Sum.inr) (B.embPortInL im.1 r)) =
      (fun r => (v₂ ∘ Sum.inr) (B.embPortInL im.1 r)) := funext fun r => hPI im.1 r
  have hcl : (fun u => (v₁ ∘ Sum.inr) (B.embCatL im.1 im.2 u)) =
      (fun u => (v₂ ∘ Sum.inr) (B.embCatL im.1 im.2 u)) := funext fun u => hCatL im.1 im.2 u
  have hcp : (fun w => (v₁ ∘ Sum.inr) (B.embCopyL ⟨im.1, im.2, w⟩)) =
      (fun w => (v₂ ∘ Sum.inr) (B.embCopyL ⟨im.1, im.2, w⟩)) := funext fun w => hCopy ⟨im.1, im.2, w⟩
  simp only [hpi, hG]
  congr 1
  congr 2
  funext u
  rw [congrFun hcl u]
  congr 2
  funext w
  rw [congrFun hcp w]

/-- Helper: congruence of `term2F` when `Y_in`, `PortOut_L`, `InPre`, `InPreCopy`, `Cat_R` agree. -/
private theorem term2F_congr (bIn : Y → Bool) {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hY : ∀ y, v₁ (.inl y) = v₂ (.inl y))
    (hPO : ∀ i r, v₁ (.inr (B.embPortOutL i r)) = v₂ (.inr (B.embPortOutL i r)))
    (hIP : ∀ y, v₁ (.inr (B.embInPre y)) = v₂ (.inr (B.embInPre y)))
    (hIPC : ∀ y, v₁ (.inr (B.embInPreCopy y)) = v₂ (.inr (B.embInPreCopy y)))
    (hCatR : ∀ j m' u, v₁ (.inr (B.embCatR j m' u)) = v₂ (.inr (B.embCatR j m' u))) :
    term2F B bIn v₁ = term2F B bIn v₂ := by
  have h1 := phase_pairBankTerm2 B bIn (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr)
  have h2 := phase_pairBankTerm2 B bIn (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr)
  have hv1 : Sum.elim (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr) = v₁ := by funext z; cases z <;> rfl
  have hv2 : Sum.elim (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr) = v₂ := by funext z; cases z <;> rfl
  rw [hv1] at h1; rw [hv2] at h2
  apply phase_inj_k
  change Slots.phase (Bank.eval (B.pairBankTerm2 Sum.inr Sum.inl (fun y => polyConst (bIn y))) v₁) =
    Slots.phase (Bank.eval (B.pairBankTerm2 Sum.inr Sum.inl (fun y => polyConst (bIn y))) v₂)
  rw [h1, h2]
  apply Finset.prod_congr rfl
  intro w _
  have hbc : Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v₁ =
      Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v₂ := by
    rw [← hv1, ← hv2, eval_pairBCancel_eq, eval_pairBCancel_eq]
    simp only [Function.comp_apply, hY]
    congr 1
    simp only [portOutLSum, eval_sum_map]
    generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
    induction ls with
    | nil => rfl
    | cons ir ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; split_ifs
      · simp only [Bank.eval_lit, Function.comp_apply, hPO]
      · rfl
  have hig : inPreG B w (v₁ ∘ Sum.inr) = inPreG B w (v₂ ∘ Sum.inr) := by
    simp only [inPreG, eval_sum_map]
    generalize (Finset.univ : Finset B.RightSwapTerm).toList = ls
    induction ls with
    | nil => rfl
    | cons r ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; split_ifs <;> simp [Bank.eval, Function.comp_apply, hCatR]
  simp only [Function.comp_apply, hbc, hIP, hIPC, hig]

/-- Helper: congruence of `term3F` when `PortIn_R`, `InPort`, `Cat_R` agree. -/
private theorem term3F_congr (aIn : Y → Bool) {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hPIR : ∀ j r', v₁ (.inr (B.embPortInR j r')) = v₂ (.inr (B.embPortInR j r')))
    (hInP : ∀ y, v₁ (.inr (B.embInPort y)) = v₂ (.inr (B.embInPort y)))
    (hCatR : ∀ j m' u, v₁ (.inr (B.embCatR j m' u)) = v₂ (.inr (B.embCatR j m' u))) :
    term3F B aIn v₁ = term3F B aIn v₂ := by
  have h1 := phase_pairBankTerm3 B aIn (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr)
  have h2 := phase_pairBankTerm3 B aIn (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr)
  have hv1 : Sum.elim (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr) = v₁ := by funext z; cases z <;> rfl
  have hv2 : Sum.elim (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr) = v₂ := by funext z; cases z <;> rfl
  rw [hv1] at h1; rw [hv2] at h2
  apply phase_inj_k
  change Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) v₁) =
    Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) v₂)
  rw [h1, h2]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro m' _
  have hpir : (fun r' => (v₁ ∘ Sum.inr) (B.embPortInR j r')) =
      (fun r' => (v₂ ∘ Sum.inr) (B.embPortInR j r')) := funext fun r' => hPIR j r'
  have hinp : (fun z => xor (aIn z) ((v₁ ∘ Sum.inr) (B.embInPort z))) =
      (fun z => xor (aIn z) ((v₂ ∘ Sum.inr) (B.embInPort z))) := funext fun z => by simp [hInP z]
  have hcr : (fun u => (v₁ ∘ Sum.inr) (B.embCatR j m' u)) =
      (fun u => (v₂ ∘ Sum.inr) (B.embCatR j m' u)) := funext fun u => hCatR j m' u
  have harg :
      (fun r' => xor ((v₁ ∘ Sum.inr) (B.embPortInR j r'))
        (lin B.st0.table.U (fun z => xor (aIn z) ((v₁ ∘ Sum.inr) (B.embInPort z))) (B.var1 j r'))) =
      (fun r' => xor ((v₂ ∘ Sum.inr) (B.embPortInR j r'))
        (lin B.st0.table.U (fun z => xor (aIn z) ((v₂ ∘ Sum.inr) (B.embInPort z))) (B.var1 j r'))) := by
    funext r'; rw [congrFun hpir r', hinp]
  rw [harg, hcr]

/-- Helper: congruence of `diagQALF` when `PortIn_L` and `Cat_L` agree. -/
private theorem diagQALF_congr (aIn : Y → Bool) {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hPI : ∀ i r, v₁ (.inr (B.embPortInL i r)) = v₂ (.inr (B.embPortInL i r)))
    (hCatL : ∀ i m u, v₁ (.inr (B.embCatL i m u)) = v₂ (.inr (B.embCatL i m u))) :
    diagQALF B aIn v₁ = diagQALF B aIn v₂ := by
  apply phase_inj_k
  rw [phase_diagQALF, phase_diagQALF]
  apply Finset.prod_congr rfl
  intro im _
  have h1 : (fun r => v₁ (.inr (B.embPortInL im.1 r))) = (fun r => v₂ (.inr (B.embPortInL im.1 r))) :=
    funext fun r => hPI im.1 r
  have h2 : (fun u => v₁ (.inr (B.embCatL im.1 im.2 u))) = (fun u => v₂ (.inr (B.embCatL im.1 im.2 u))) :=
    funext fun u => hCatL im.1 im.2 u
  rw [h1, h2]

/-- Helper: congruence of `diagZInPreF` when `Y_in`, `PortOut_L`, `InPre` agree. -/
private theorem diagZInPreF_congr (bIn : Y → Bool) {v₁ v₂ : Y ⊕ B.PairCore → Bool}
    (hY : ∀ y, v₁ (.inl y) = v₂ (.inl y))
    (hPO : ∀ i r, v₁ (.inr (B.embPortOutL i r)) = v₂ (.inr (B.embPortOutL i r)))
    (hIP : ∀ y, v₁ (.inr (B.embInPre y)) = v₂ (.inr (B.embInPre y))) :
    diagZInPreF B bIn v₁ = diagZInPreF B bIn v₂ := by
  have hv1 : Sum.elim (v₁ ∘ Sum.inl) (v₁ ∘ Sum.inr) = v₁ := by funext z; cases z <;> rfl
  have hv2 : Sum.elim (v₂ ∘ Sum.inl) (v₂ ∘ Sum.inr) = v₂ := by funext z; cases z <;> rfl
  unfold diagZInPreF
  congr 1
  · funext w
    rw [← hv1, ← hv2, eval_pairBCancel_eq, eval_pairBCancel_eq]
    simp only [Function.comp_apply, hY]
    congr 1
    simp only [portOutLSum, eval_sum_map]
    generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
    induction ls with
    | nil => rfl
    | cons ir ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; split_ifs
      · simp only [Bank.eval_lit, Function.comp_apply, hPO]
      · rfl
  · funext w; exact hIP w

/-- Left catalyst unconjugation on `Y ⊕ B.PairCore` via `family_copyEncoder_UF_diagQA`. -/
private theorem pair_unconj_leftCat (aIn : Y → Bool) (φ : Ket (Y ⊕ B.PairCore)) :
    run (bndLeftCatCopy B)
      (diagOp (term1F B aIn)
        (run (pairBeforeStep1 B)
          (diagOp (swProbeF B)
            (run (cPre2Y B) φ)))) =
    diagOp (swProbeF B)
      (run (cPre2Y B)
        (diagOp (diagQALF B aIn) φ)) := by
  let e := liftYEquiv B (leftCatCopyEquiv B)
  funext v
  let r : Y ⊕ LeftCatCopyRest B → Bool := v ∘ e ∘ Sum.inr
  let a : LeftCatCopy B → Bool := v ∘ e ∘ Sum.inl
  let vOf (u : LeftCatCopy B → Bool) : Y ⊕ B.PairCore → Bool := Sum.elim u r ∘ e.symm
  have hvOf_self : vOf a = v := by
    funext w
    dsimp only [vOf, a, r]
    cases hw : e.symm w with
    | inl z => simp only [Function.comp_apply, hw, Sum.elim_inl]; rw [← hw, Equiv.apply_symm_apply]
    | inr z => simp only [Function.comp_apply, hw, Sum.elim_inr]; rw [← hw, Equiv.apply_symm_apply]
  have hvOf_inr (u : LeftCatCopy B → Bool) (z : Y ⊕ LeftCatCopyRest B) :
      vOf u (e (.inr z)) = v (e (.inr z)) := by
    simp [vOf, r, Function.comp_apply]
  have hPI (u : LeftCatCopy B → Bool) (i : B.I0) (q : Fin (B.k0 i + 1)) :
      vOf u (.inr (B.embPortInL i q)) = v (.inr (B.embPortInL i q)) :=
    hvOf_inr u (.inr (.inl ⟨i, .inl q⟩))
  have hPr (u : LeftCatCopy B → Bool) (p : B.ProbeIdx) (q : Fin 4) :
      vOf u (.inr (B.embProbe p q)) = v (.inr (B.embProbe p q)) :=
    hvOf_inr u (.inr (.inr (.inr (.inr (.inl (p, q))))))
  have hG_indep (u : LeftCatCopy B → Bool) (im : LeftRowIdx B) (w : Fin (2 ^ (B.k0 im.1 + 1))) :
      Bank.eval (B.pairProbeG id im.1 im.2 w) (vOf u ∘ Sum.inr) =
        Bank.eval (B.pairProbeG id im.1 im.2 w) (v ∘ Sum.inr) := by
    simp only [PairBlock.pairProbeG, eval_sum_map, Bank.eval_add]
    generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; congr 1 <;> (split_ifs <;> simp [Bank.eval, Function.comp_apply, hPr u])
  let h : LeftRowIdx B → Bool := fun im =>
    (controlWord (B.k0 im.1 + 1)
      (flipWord (fun q => v (.inr (B.embPortInL im.1 q))) (aIn ∘ B.var0 im.1))
      false false im.2.val).2
  let g : (im : LeftRowIdx B) → Fin (2 ^ (B.k0 im.1 + 1)) → Bool := fun im w =>
    Bank.eval (B.pairProbeG id im.1 im.2 w) (v ∘ Sum.inr)
  have hmain := congrFun
    (family_copyEncoder_UF_diagQA (I := LeftRowIdx B)
      (fun im => B.k0 im.1 + 1) (fun im => Nat.succ_pos (B.k0 im.1))
      (fun im => TrackC2.rowOdd im.2) h g
      (Spectator.slice (relabel e.symm φ) r))
    a
  -- Match LHS of `hmain` with LHS of goal and RHS of `hmain` with RHS of goal
  have hslice_lift (p : Program (LeftCatCopy B)) (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (run (liftProgram e p) χ)) r =
        run p (Spectator.slice (relabel e.symm χ) r) := by
    funext u
    change run (liftProgram e p) χ (vOf u) = _
    rw [liftProgram_run_slice]
    have h1 : vOf u ∘ e ∘ Sum.inr = r := by funext z; simp [vOf, r, Function.comp_apply]
    have h2 : vOf u ∘ e ∘ Sum.inl = u := by funext z; simp [vOf, Function.comp_apply]
    rw [h1, h2]
  have hslice_sw (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (swProbeF B) χ)) r =
        familyDiag (LeftRowPairWire B)
          (fun im z => ∏ w : Fin (2 ^ (B.k0 im.1 + 1)), Slots.phase (z (.inr w) && g im w))
          (Spectator.slice (relabel e.symm χ) r) := by
    funext u
    simp only [Spectator.slice, relabel, diagOp, swProbeF, familyDiag]
    congr 1
    change Slots.phase (Bank.eval B.pairSwitchProbePoly (vOf u ∘ Sum.inr)) = _
    rw [phase_pairSwitchProbePoly_eq_leftCatUF]
    apply Finset.prod_congr rfl
    intro im _
    apply Finset.prod_congr rfl
    intro w _
    have hcp : (vOf u ∘ Sum.inr) (B.embCopyL ⟨im.1, im.2, w⟩) = u ⟨im, .inr w⟩ := by
      change vOf u (e (.inl ⟨im, .inr w⟩)) = u ⟨im, .inr w⟩
      simp [vOf]
    rw [hcp, hG_indep u im w]
  have hslice_t1 (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (term1F B aIn) χ)) r =
        familyDiag (LeftRowPairWire B)
          (fun im z =>
            if h im then
              Slots.phase (qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) fun q =>
                xor (z (.inl q))
                  (bitDot (cKappaZX (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) q)
                    (fun w => xor (z (.inr w)) (g im w))))
            else 1)
          (Spectator.slice (relabel e.symm χ) r) := by
    funext u
    simp only [Spectator.slice, relabel, diagOp, term1F, familyDiag]
    congr 1
    have hrec : Sum.elim (vOf u ∘ Sum.inl) (vOf u ∘ Sum.inr) = vOf u := by funext z; cases z <;> rfl
    have ht1 := phase_pairBankTerm1 B aIn (vOf u ∘ Sum.inl) (vOf u ∘ Sum.inr)
    rw [hrec] at ht1
    change Slots.phase (Bank.eval (B.pairBankTerm1 Sum.inr (fun y => polyConst (aIn y))) (vOf u)) = _
    rw [ht1]
    apply Finset.prod_congr rfl
    intro im _
    have hpi : (fun q => (vOf u ∘ Sum.inr) (B.embPortInL im.1 q)) =
        (fun q => v (.inr (B.embPortInL im.1 q))) := funext fun q => hPI u im.1 q
    have hcl (q : Fin (2 ^ (B.k0 im.1 + 1))) : (vOf u ∘ Sum.inr) (B.embCatL im.1 im.2 q) = u ⟨im, .inl q⟩ := by
      change vOf u (e (.inl ⟨im, .inl q⟩)) = u ⟨im, .inl q⟩
      simp [vOf]
    have hcp (w : Fin (2 ^ (B.k0 im.1 + 1))) : (vOf u ∘ Sum.inr) (B.embCopyL ⟨im.1, im.2, w⟩) = u ⟨im, .inr w⟩ := by
      change vOf u (e (.inl ⟨im, .inr w⟩)) = u ⟨im, .inr w⟩
      simp [vOf]
    simp only [hpi, hcl, hcp, hG_indep u, h, g]
  have hslice_qa (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (diagQALF B aIn) χ)) r =
        familyDiag (LeftRowPairWire B)
          (fun im z => if h im then Slots.phase (qA (B.k0 im.1 + 1) (TrackC2.rowOdd im.2) (z ∘ Sum.inl)) else 1)
          (Spectator.slice (relabel e.symm χ) r) := by
    funext u
    simp only [Spectator.slice, relabel, diagOp, familyDiag]
    congr 1
    change Slots.phase (diagQALF B aIn (vOf u)) = _
    rw [phase_diagQALF]
    apply Finset.prod_congr rfl
    intro im _
    have hpi : (fun q => vOf u (.inr (B.embPortInL im.1 q))) =
        (fun q => v (.inr (B.embPortInL im.1 q))) := funext fun q => hPI u im.1 q
    have hcl (q : Fin (2 ^ (B.k0 im.1 + 1))) : vOf u (.inr (B.embCatL im.1 im.2 q)) = u ⟨im, .inl q⟩ := by
      change vOf u (e (.inl ⟨im, .inl q⟩)) = u ⟨im, .inl q⟩
      simp [vOf]
    simp only [hpi, hcl, h, Function.comp_def]
  have hlhs_eq :
      run (bndLeftCatCopy B)
        (diagOp (term1F B aIn)
          (run (pairBeforeStep1 B)
            (diagOp (swProbeF B)
              (run (cPre2Y B) φ)))) v =
      (Spectator.slice (relabel e.symm
        (run (bndLeftCatCopy B)
          (diagOp (term1F B aIn)
            (run (pairBeforeStep1 B)
              (diagOp (swProbeF B)
                (run (cPre2Y B) φ)))))) r) a := by
    change _ = run (bndLeftCatCopy B) _ (vOf a)
    rw [hvOf_self]
  have hrhs_eq :
      diagOp (swProbeF B) (run (cPre2Y B) (diagOp (diagQALF B aIn) φ)) v =
      (Spectator.slice (relabel e.symm
        (diagOp (swProbeF B) (run (cPre2Y B) (diagOp (diagQALF B aIn) φ)))) r) a := by
    change _ = diagOp (swProbeF B) _ (vOf a)
    rw [hvOf_self]
  rw [hlhs_eq, hrhs_eq]
  rw [bndLeftCatCopy, hslice_lift, hslice_t1, pairBeforeStep1, hslice_lift, hslice_sw,
    cPre2Y, hslice_lift, hslice_sw, hslice_lift, hslice_qa]
  exact hmain

/-- `InPre` unconjugation on `Y ⊕ B.PairCore` via `inPre_UF_diagZ_exact`. -/
private theorem pair_unconj_inPre (bIn : Y → Bool) (φ : Ket (Y ⊕ B.PairCore)) :
    run (bndInPre B)
      (diagOp (term2F B bIn)
        (run (pairBeforeStep2 B)
          (diagOp (swInPreF B)
            (run (cPre3CopyY B) φ)))) =
    diagOp (swInPreF B)
      (run (cPre3CopyY B)
        (diagOp (diagZInPreF B bIn) φ)) := by
  let e := liftYEquiv B (inPrePairEquiv B)
  funext v
  let r : Y ⊕ InPrePairRest B → Bool := v ∘ e ∘ Sum.inr
  let a : Y ⊕ Y → Bool := v ∘ e ∘ Sum.inl
  let vOf (u : Y ⊕ Y → Bool) : Y ⊕ B.PairCore → Bool := Sum.elim u r ∘ e.symm
  have hvOf_self : vOf a = v := by
    funext w
    dsimp only [vOf, a, r]
    cases hw : e.symm w with
    | inl z => simp only [Function.comp_apply, hw, Sum.elim_inl]; rw [← hw, Equiv.apply_symm_apply]
    | inr z => simp only [Function.comp_apply, hw, Sum.elim_inr]; rw [← hw, Equiv.apply_symm_apply]
  have hvOf_inr (u : Y ⊕ Y → Bool) (z : Y ⊕ InPrePairRest B) :
      vOf u (e (.inr z)) = v (e (.inr z)) := by
    simp [vOf, r, Function.comp_apply]
  have hY (u : Y ⊕ Y → Bool) (y : Y) : vOf u (.inl y) = v (.inl y) := hvOf_inr u (.inl y)
  have hPO (u : Y ⊕ Y → Bool) (i : B.I0) (q : Fin (B.k0 i + 1)) :
      vOf u (.inr (B.embPortOutL i q)) = v (.inr (B.embPortOutL i q)) :=
    hvOf_inr u (.inr (.inl ⟨.inl i, .inl (.inr q)⟩))
  have hCatR (u : Y ⊕ Y → Bool) (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (q : Fin (2 ^ (B.k1 j + 1))) :
      vOf u (.inr (B.embCatR j m' q)) = v (.inr (B.embCatR j m' q)) :=
    hvOf_inr u (.inr (.inl ⟨.inr j, .inr (m', posOfFin q)⟩))
  have hbc_indep (u : Y ⊕ Y → Bool) (w : Y) :
      Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) (vOf u) =
        Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v := by
    have hv1 : Sum.elim (vOf u ∘ Sum.inl) (vOf u ∘ Sum.inr) = vOf u := by funext z; cases z <;> rfl
    have hv2 : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext z; cases z <;> rfl
    rw [← hv1, ← hv2, eval_pairBCancel_eq, eval_pairBCancel_eq]
    simp only [Function.comp_apply, hY u]
    congr 1
    simp only [portOutLSum, eval_sum_map]
    generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
    induction ls with
    | nil => rfl
    | cons ir ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; split_ifs
      · simp only [Bank.eval_lit, Function.comp_apply, hPO u]
      · rfl
  have hig_indep (u : Y ⊕ Y → Bool) (w : Y) :
      inPreG B w (vOf u ∘ Sum.inr) = inPreG B w (v ∘ Sum.inr) := by
    simp only [inPreG, eval_sum_map]
    generalize (Finset.univ : Finset B.RightSwapTerm).toList = ls
    induction ls with
    | nil => rfl
    | cons rt ls ih =>
      simp only [List.foldr_cons, ih]
      congr 1; split_ifs <;> simp [Bank.eval, Function.comp_apply, hCatR u]
  let bVec : Y → Bool := fun w => Bank.eval (B.pairBCancel Sum.inr Sum.inl (fun y => polyConst (bIn y)) w) v
  let gVec : Y → Bool := fun w => inPreG B w (v ∘ Sum.inr)
  -- Specialize `inPre_UF_diagZ_exact` to `P := Unit`
  let liftU : Ket (Y ⊕ Y) → Ket (InPreWire Y Unit) := fun χ z => χ (z ∘ Sum.inl)
  have hpar (p : Program (Y ⊕ Y)) (χ : Ket (Y ⊕ Y)) :
      run (parallel p ([] : Program Unit)) (liftU χ) = liftU (run p χ) := by
    have hconst : liftU χ = tensor χ (fun _ : Unit → Bool => (1 : ℂ)) := by
      funext u; simp [liftU, tensor]
    rw [hconst, parallel_run, run_nil]
    funext u; simp [liftU, tensor]
  have hmain_unit := inPre_UF_diagZ_exact (Y := Y) (P := Unit) bVec (fun w _ => gVec w)
    (liftU (Spectator.slice (relabel e.symm φ) r))
  have hUF (χ : Ket (Y ⊕ Y)) :
      ufCopyPhase (fun w (_ : Unit → Bool) => gVec w) (liftU χ) =
        liftU (fun u => (∏ w : Y, Slots.phase (u (.inr w) && gVec w)) * χ u) := by
    funext z; rfl
  have hTilde (χ : Ket (Y ⊕ Y)) :
      tildeDiagZ bVec (fun w (_ : Unit → Bool) => gVec w) (liftU χ) =
        liftU (fun u => (∏ w : Y, Slots.phase (bVec w && xor (u (.inl w)) (xor (u (.inr w)) (gVec w)))) * χ u) := by
    funext z; rfl
  have hHome :
      (fun x : InPreWire Y Unit → Bool =>
        (∏ w : Y, Slots.phase (bVec w && x (.inl (.inl w)))) *
          liftU (Spectator.slice (relabel e.symm φ) r) x) =
      liftU (fun u => (∏ w : Y, Slots.phase (bVec w && u (.inl w))) *
        Spectator.slice (relabel e.symm φ) r u) := by
    funext z; rfl
  rw [hHome] at hmain_unit
  simp only [hpar, hUF, hTilde] at hmain_unit
  have hmain := congrFun hmain_unit (Sum.elim a (fun _ => false))
  simp only [liftU, Sum.elim_comp_inl] at hmain
  have hslice_lift (p : Program (Y ⊕ Y)) (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (run (liftProgram e p) χ)) r =
        run p (Spectator.slice (relabel e.symm χ) r) := by
    funext u
    change run (liftProgram e p) χ (vOf u) = _
    rw [liftProgram_run_slice]
    have h1 : vOf u ∘ e ∘ Sum.inr = r := by funext z; simp [vOf, r, Function.comp_apply]
    have h2 : vOf u ∘ e ∘ Sum.inl = u := by funext z; simp [vOf, Function.comp_apply]
    rw [h1, h2]
  have hslice_sw (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (swInPreF B) χ)) r =
        fun u => (∏ w : Y, Slots.phase (u (.inr w) && gVec w)) *
          Spectator.slice (relabel e.symm χ) r u := by
    funext u
    simp only [Spectator.slice, relabel, diagOp, swInPreF]
    congr 1
    change Slots.phase (Bank.eval B.pairSwitchInPrePoly (vOf u ∘ Sum.inr)) = _
    rw [phase_pairSwitchInPrePoly_eq_inPreUF]
    apply Finset.prod_congr rfl
    intro w _
    have hipc : (vOf u ∘ Sum.inr) (B.embInPreCopy w) = u (.inr w) := by
      change vOf u (e (.inl (.inr w))) = u (.inr w); simp [vOf]
    rw [hipc, hig_indep u w]
  have hslice_t2 (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (term2F B bIn) χ)) r =
        fun u => (∏ w : Y, Slots.phase (bVec w && xor (u (.inl w)) (xor (u (.inr w)) (gVec w)))) *
          Spectator.slice (relabel e.symm χ) r u := by
    funext u
    simp only [Spectator.slice, relabel, diagOp, term2F]
    congr 1
    have hrec : Sum.elim (vOf u ∘ Sum.inl) (vOf u ∘ Sum.inr) = vOf u := by funext z; cases z <;> rfl
    have ht2 := phase_pairBankTerm2 B bIn (vOf u ∘ Sum.inl) (vOf u ∘ Sum.inr)
    rw [hrec] at ht2
    change Slots.phase (Bank.eval (B.pairBankTerm2 Sum.inr Sum.inl (fun y => polyConst (bIn y))) (vOf u)) = _
    rw [ht2]
    apply Finset.prod_congr rfl
    intro w _
    have hip : (vOf u ∘ Sum.inr) (B.embInPre w) = u (.inl w) := by
      change vOf u (e (.inl (.inl w))) = u (.inl w); simp [vOf]
    have hipc : (vOf u ∘ Sum.inr) (B.embInPreCopy w) = u (.inr w) := by
      change vOf u (e (.inl (.inr w))) = u (.inr w); simp [vOf]
    rw [hbc_indep u w, hip, hipc, hig_indep u w]
  have hslice_z (χ : Ket (Y ⊕ B.PairCore)) :
      Spectator.slice (relabel e.symm (diagOp (diagZInPreF B bIn) χ)) r =
        fun u => (∏ w : Y, Slots.phase (bVec w && u (.inl w))) *
          Spectator.slice (relabel e.symm χ) r u := by
    funext u
    simp only [Spectator.slice, relabel, diagOp]
    congr 1
    change Slots.phase (diagZInPreF B bIn (vOf u)) = _
    rw [phase_diagZInPreF]
    apply Finset.prod_congr rfl
    intro w _
    have hip : vOf u (.inr (B.embInPre w)) = u (.inl w) := by
      change vOf u (e (.inl (.inl w))) = u (.inl w); simp [vOf]
    rw [hbc_indep u w, hip]
  have hlhs_eq :
      run (bndInPre B)
        (diagOp (term2F B bIn)
          (run (pairBeforeStep2 B)
            (diagOp (swInPreF B)
              (run (cPre3CopyY B) φ)))) v =
      (Spectator.slice (relabel e.symm
        (run (bndInPre B)
          (diagOp (term2F B bIn)
            (run (pairBeforeStep2 B)
              (diagOp (swInPreF B)
                (run (cPre3CopyY B) φ)))))) r) a := by
    change _ = run (bndInPre B) _ (vOf a)
    rw [hvOf_self]
  have hrhs_eq :
      diagOp (swInPreF B) (run (cPre3CopyY B) (diagOp (diagZInPreF B bIn) φ)) v =
      (Spectator.slice (relabel e.symm
        (diagOp (swInPreF B) (run (cPre3CopyY B) (diagOp (diagZInPreF B bIn) φ)))) r) a := by
    change _ = diagOp (swInPreF B) _ (vOf a)
    rw [hvOf_self]
  rw [hlhs_eq, hrhs_eq]
  rw [bndInPre, hslice_lift, hslice_t2, pairBeforeStep2, hslice_lift, hslice_sw,
    cPre3CopyY, hslice_lift, hslice_sw, hslice_lift, hslice_z]
  simpa only [run_append] using hmain

/-- Clean `before3` and `before4` composite runners on `Y ⊕ B.PairCore`. -/
private def before3Run (χ : Ket (Y ⊕ B.PairCore)) : Ket (Y ⊕ B.PairCore) :=
  run (pairBeforeBellL B) (run (beforePortOutHLY B) (run (pairBeforeScatterL B) χ))

private def before4Run (χ : Ket (Y ⊕ B.PairCore)) : Ket (Y ⊕ B.PairCore) :=
  run (pairBeforeBellR B) (run (beforePortOutHRY B) (run (pairBeforeScatterR B) χ))

private theorem run_pairBeforeStep3_eq (χ : Ket (Y ⊕ B.PairCore)) :
    run (pairBeforeStep3 B) χ = before3Run B χ := by
  simp only [pairBeforeStep3, before3Run, run_append, run_pairBeforePortOutHL_eq]

private theorem run_pairBeforeStep4_eq (χ : Ket (Y ⊕ B.PairCore)) :
    run (pairBeforeStep4 B) χ = before4Run B χ := by
  simp only [pairBeforeStep4, before4Run, run_append, run_pairBeforePortOutHR_eq]

/-- **Step A (Unconjugation and Stage Separation)**:
Rewrites the full Pair Block circuit on `tensor φ (pairPrepKet B)` into the 3-stage pipeline:
1. Left half (`cPre3CopyY ∘ diagZInPre ∘ cPre2Y ∘ diagQAL ∘ before3Run ∘ cPre3LinkY ∘ cPre1LY`)
2. Right prep + Bell (`before4Run ∘ cPre4Y ∘ cPre1RY`)
3. Probe bank (`bndProbes ∘ swProbe ∘ cPre5Y`)
4. Right diagonal + `cKappa` (`bndRightCat ∘ term3 ∘ swInPre`). -/
private theorem pair_stepA_unconj (aIn bIn : Y → Bool) (φ : Ket Y) :
    let bank := B.pairBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    let initY : Ket (Y ⊕ B.PairCore) :=
      tensor φ (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B)))
    run (pairBoundary B)
      (NativeBank.action bank
        (run (pairBefore B)
          (tensor φ (pairPrepKet B)))) =
    run (bndRightCat B)
      (diagOp (term3F B aIn)
        (diagOp (swInPreF B)
          (run (bndProbes B)
            (diagOp (swProbeF B)
              (run (cPre5Y B)
                (before4Run B
                  (run (cPre4Y B)
                    (run (cPre1RY B)
                      (run (cPre3CopyY B)
                        (diagOp (diagZInPreF B bIn)
                          (run (cPre2Y B)
                            (diagOp (diagQALF B aIn)
                              (before3Run B
                                (run (cPre3LinkY B)
                                  (run (cPre1LY B) initY))))))))))))))) := by
  intro bank initY
  -- 1. Unfold `pairPrepKet`, `pairCPre`, `pairBefore`, `bank`, `pairBoundary`
  have hprep :
      tensor φ (pairPrepKet B) =
        diagOp (swInPreF B)
          (diagOp (swProbeF B)
            (run (cPre5Y B)
              (run (cPre4Y B)
                (run (cPre3CopyY B)
                  (run (cPre3LinkY B)
                    (run (cPre2Y B)
                      (run (cPre1RY B)
                        (run (cPre1LY B) initY)))))))) := by
    have hsw :
        tensor φ (pairPrepKet B) =
          diagOp (swInPreF B)
            (diagOp (swProbeF B)
              (run (parallel ([] : Program Y) (pairCPre B)) initY)) := by
      rw [pairPrepKet, PairBlock.pairSwitchPoly, nativeBank_action_append,
        show tensor φ (NativeBank.action B.pairSwitchProbePoly
          (NativeBank.action B.pairSwitchInPrePoly
            (run (pairCPre B) (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B)))))) =
          diagOp (swProbeF B) (diagOp (swInPreF B)
            (tensor φ (run (pairCPre B) (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B)))))) by
          funext v; simp [tensor, NativeBank.action, diagOp, swProbeF, swInPreF]; ring]
      rw [diagOp_comm]
      congr 2
      rw [parallel_run, run_nil]
    rw [hsw]
    congr 2
    have hpar_app (p q : Program B.PairCore) :
        parallel ([] : Program Y) (p ++ q) =
          parallel ([] : Program Y) p ++ parallel ([] : Program Y) q := by
      have padded (z : Program B.PairCore) :
          parallel ([] : Program Y) z = z.map (parallelLayer (idle : Layer Y) ·) := by
        cases z <;> rfl
      simp only [padded, List.map_append]
    simp only [pairCPre, pairCPreStep3, hpar_app, run_append]
    rw [run_cPreStep1Y_eq, run_cPreStep5Y_eq]
    simp only [pairCPreStep2, pairCPreStep3Link, pairCPreStep3Copy, pairCPreStep4,
      run_parallel_nil_liftProgram]
    rfl
  have hbank (χ : Ket (Y ⊕ B.PairCore)) :
      NativeBank.action bank χ =
        diagOp (term3F B aIn) (diagOp (term2F B bIn) (diagOp (term1F B aIn) χ)) := by
    funext v
    simp only [bank, PairBlock.pairBankPoly, NativeBank.action, diagOp, term1F, term2F, term3F,
      Bank.eval_add, phase_xor_k]
    ring
  rw [hprep, pairBefore, run_append, run_append, run_append,
    run_pairBeforeStep3_eq, run_pairBeforeStep4_eq, hbank, pairBoundary_decompose]
  -- Helper lemmas for repeated disjointness commutations
  have c_bndLCC_t3 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndLeftCatCopy B) (diagOp (term3F B aIn) χ) =
        diagOp (term3F B aIn) (run (bndLeftCatCopy B) χ) :=
    liftProgram_diag_comm _ _ _ (fun v₁ v₂ h => term3F_congr B aIn
      (fun j r' => h (.inr (.inr (.inl ⟨j, .inl (.inl r')⟩))))
      (fun y => h (.inr (.inr (.inr (.inl (.inl (.inl y)))))))
      (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩))))) χ
  have c_bndLCC_t2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndLeftCatCopy B) (diagOp (term2F B bIn) χ) =
        diagOp (term2F B bIn) (run (bndLeftCatCopy B) χ) :=
    liftProgram_diag_comm _ _ _ (fun v₁ v₂ h => term2F_congr B bIn
      (fun y => h (.inl y))
      (fun i r => h (.inr (.inl ⟨i, .inr r⟩)))
      (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr (.inl y))))))))
      (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
      (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩))))) χ
  have c_bndIP_t3 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndInPre B) (diagOp (term3F B aIn) χ) =
        diagOp (term3F B aIn) (run (bndInPre B) χ) :=
    liftProgram_diag_comm _ _ _ (fun v₁ v₂ h => term3F_congr B aIn
      (fun j r' => h (.inr (.inl ⟨.inr j, .inl (.inl r')⟩)))
      (fun y => h (.inr (.inr (.inr (.inl (.inl y))))))
      (fun j m' u => h (.inr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)))) χ
  have c_b4_diag (f : (Y ⊕ B.PairCore → Bool) → Bool)
      (hS : ∀ v₁ v₂, (∀ r : RightPortInRest B, v₁ (rightPortInEquiv B (.inr r)) = v₂ (rightPortInEquiv B (.inr r))) → f v₁ = f v₂)
      (hP : ∀ v₁ v₂, (∀ r : Y ⊕ RightPortOutRest B, v₁ (liftYEquiv B (rightPortOutEquiv B) (.inr r)) = v₂ (liftYEquiv B (rightPortOutEquiv B) (.inr r))) → f v₁ = f v₂)
      (hB : ∀ v₁ v₂, (∀ r : OutBellRest B, v₁ (outBellEquiv B (.inr r)) = v₂ (outBellEquiv B (.inr r))) → f v₁ = f v₂)
      (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (diagOp f χ) = diagOp f (before4Run B χ) := by
    simp only [before4Run, pairBeforeBellR, beforePortOutHRY, pairBeforeScatterR]
    rw [liftProgram_diag_comm _ _ f hS, liftProgram_diag_comm _ _ f hP, liftProgram_diag_comm _ _ f hB]
  have c_b4_lift {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
      (e : A ⊕ R ≃ Y ⊕ B.PairCore) (p : Program A)
      (h1 : ∀ a b, e (.inl a) ≠ rightPortInEquiv B (.inl b))
      (h2 : ∀ a b, e (.inl a) ≠ liftYEquiv B (rightPortOutEquiv B) (.inl b))
      (h3 : ∀ a b, e (.inl a) ≠ outBellEquiv B (.inl b))
      (χ : Ket (Y ⊕ B.PairCore)) :
      run (liftProgram e p) (before4Run B χ) = before4Run B (run (liftProgram e p) χ) := by
    simp only [before4Run, pairBeforeBellR, beforePortOutHRY, pairBeforeScatterR]
    rw [liftProgram_comm_of_disjoint e (outBellEquiv B) h3,
      liftProgram_comm_of_disjoint e (liftYEquiv B (rightPortOutEquiv B)) h2,
      liftProgram_comm_of_disjoint e (rightPortInEquiv B) h1]
  have c_b3_diag (f : (Y ⊕ B.PairCore → Bool) → Bool)
      (hS : ∀ v₁ v₂, (∀ r : LeftPortInRest B, v₁ (leftPortInEquiv B (.inr r)) = v₂ (leftPortInEquiv B (.inr r))) → f v₁ = f v₂)
      (hP : ∀ v₁ v₂, (∀ r : Y ⊕ LeftPortOutRest B, v₁ (liftYEquiv B (leftPortOutEquiv B) (.inr r)) = v₂ (liftYEquiv B (leftPortOutEquiv B) (.inr r))) → f v₁ = f v₂)
      (hB : ∀ v₁ v₂, (∀ r : InBellRest B, v₁ (inBellEquiv B (.inr r)) = v₂ (inBellEquiv B (.inr r))) → f v₁ = f v₂)
      (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (diagOp f χ) = diagOp f (before3Run B χ) := by
    simp only [before3Run, pairBeforeBellL, beforePortOutHLY, pairBeforeScatterL]
    rw [liftProgram_diag_comm _ _ f hS, liftProgram_diag_comm _ _ f hP, liftProgram_diag_comm _ _ f hB]
  have c_b3_lift {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
      (e : A ⊕ R ≃ Y ⊕ B.PairCore) (p : Program A)
      (h1 : ∀ a b, leftPortInEquiv B (.inl b) ≠ e (.inl a))
      (h2 : ∀ a b, liftYEquiv B (leftPortOutEquiv B) (.inl b) ≠ e (.inl a))
      (h3 : ∀ a b, inBellEquiv B (.inl b) ≠ e (.inl a))
      (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (liftProgram e p) χ) = run (liftProgram e p) (before3Run B χ) := by
    simp only [before3Run, pairBeforeBellL, beforePortOutHLY, pairBeforeScatterL]
    rw [liftProgram_comm_of_disjoint (leftPortInEquiv B) e (fun b a => h1 a b),
      liftProgram_comm_of_disjoint (liftYEquiv B (leftPortOutEquiv B)) e (fun b a => h2 a b),
      liftProgram_comm_of_disjoint (inBellEquiv B) e (fun b a => h3 a b)]
  -- Step 1 & 2: move `bndLeftCatCopy` down past `term3, term2`, and `bndInPre` down past `term3`
  rw [c_bndLCC_t3, c_bndLCC_t2, c_bndIP_t3]
  -- Step 3: move `before4Run` UP past `term1, bndLeftCatCopy, term2, bndInPre`
  have c_b4_t1 (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (term1F B aIn) (before4Run B χ) = before4Run B (diagOp (term1F B aIn) χ) :=
    (c_b4_diag (term1F B aIn)
      (fun v₁ v₂ h => term1F_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩)))
        (fun lw => h (.inr (.inr (.inr (.inl lw)))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inr (.inl (p, q)))))))))
      (fun v₁ v₂ h => term1F_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩)))
        (fun lw => h (.inr (.inr (.inr (.inl lw)))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inr (.inl (p, q)))))))))
      (fun v₁ v₂ h => term1F_congr B aIn
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)))
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q)))))))) χ).symm
  have c_b4_t2 (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (term2F B bIn) (before4Run B χ) = before4Run B (diagOp (term2F B bIn) χ) :=
    (c_b4_diag (term2F B bIn)
      (fun v₁ v₂ h => term2F_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inl (.inr y))))))))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inr y)))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩)))))
      (fun v₁ v₂ h => term2F_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inl (.inr (.inl y)))))))))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inr y)))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩)))))
      (fun v₁ v₂ h => term2F_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr y)))))))
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)))) χ).symm
  have c_b4_bndLCC (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndLeftCatCopy B) (before4Run B χ) = before4Run B (run (bndLeftCatCopy B) χ) :=
    c_b4_lift (liftYEquiv B (leftCatCopyEquiv B)) _
      (by rintro ⟨⟨i, m⟩, u | u⟩ (y | ⟨j, r'⟩) h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ ⟨j, r'⟩ h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ (y | y) h <;> cases h) χ
  have c_b4_bndIP (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndInPre B) (before4Run B χ) = before4Run B (run (bndInPre B) χ) :=
    c_b4_lift (liftYEquiv B (inPrePairEquiv B)) _
      (by rintro (y | y) (z | ⟨j, r'⟩) h <;> cases h)
      (by rintro (y | y) ⟨j, r'⟩ h <;> cases h)
      (by rintro (y | y) (z | z) h <;> cases h) χ
  rw [c_b4_t1, c_b4_bndLCC, c_b4_t2, c_b4_bndIP]
  -- Step 4: move `before3Run` DOWN past `before2, before1, swInPre, swProbe, cPre5Y, cPre4Y, cPre3CopyY`
  -- and move `cPre3LinkY` DOWN past `cPre2Y, cPre1RY`, then move `before3Run` past `cPre2Y, cPre1RY`
  have c_b3_b2 (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (pairBeforeStep2 B) χ) = run (pairBeforeStep2 B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (inPrePairEquiv B)) _
      (by rintro (y | y) (z | ⟨i, r⟩) h <;> cases h)
      (by rintro (y | y) ⟨i, r⟩ h <;> cases h)
      (by rintro (y | y) (z | z) h <;> cases h) χ
  have c_b3_b1 (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (pairBeforeStep1 B) χ) = run (pairBeforeStep1 B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (leftCatCopyEquiv B)) _
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | ⟨i', r⟩) h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ ⟨i', r⟩ h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | z) h <;> cases h) χ
  have c_b3_swInPre (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (diagOp (swInPreF B) χ) = diagOp (swInPreF B) (before3Run B χ) :=
    c_b3_diag (swInPreF B)
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩))))
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inr y)))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩)))))
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inl (.inr y)))))
        (fun j m' u => h (.inl ⟨.inr j, .inr (m', posOfFin u)⟩))) χ
  have c_b3_swProbe (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (diagOp (swProbeF B) χ) = diagOp (swProbeF B) (before3Run B χ) :=
    c_b3_diag (swProbeF B)
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q))))))))
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inr (.inl lw)))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inr (.inl (p, q)))))))))
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inl lw)))
        (fun p q => h (.inr (.inr (.inr (.inl (p, q))))))) χ
  have c_b3_cPre5 (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (cPre5Y B) χ) = run (cPre5Y B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (catRProbesEquiv B)) _
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) (z | ⟨i, r⟩) h <;> cases h)
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) ⟨i, r⟩ h <;> cases h)
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) (z | z) h <;> cases h) χ
  have c_b3_cPre4 (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (cPre4Y B) χ) = run (cPre4Y B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (outChoiEquiv B)) _
      (by rintro (y | y) (z | ⟨i, r⟩) h <;> cases h)
      (by rintro (y | y) ⟨i, r⟩ h <;> cases h)
      (by rintro (y | y) (z | z) h <;> cases h) χ
  have c_b3_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (cPre3CopyY B) χ) = run (cPre3CopyY B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (inPrePairEquiv B)) _
      (by rintro (y | y) (z | ⟨i, r⟩) h <;> cases h)
      (by rintro (y | y) ⟨i, r⟩ h <;> cases h)
      (by rintro (y | y) (z | z) h <;> cases h) χ
  have c_b3_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (cPre2Y B) χ) = run (cPre2Y B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (leftCatCopyEquiv B)) _
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | ⟨i', r⟩) h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ ⟨i', r⟩ h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | z) h <;> cases h) χ
  have c_b3_cPre1R (χ : Ket (Y ⊕ B.PairCore)) :
      before3Run B (run (cPre1RY B) χ) = run (cPre1RY B) (before3Run B χ) :=
    c_b3_lift (liftYEquiv B (rightSitesEquiv B)) _
      (by rintro ⟨j, q⟩ (z | ⟨i, r⟩) h <;> cases h)
      (by rintro ⟨j, q⟩ ⟨i, r⟩ h; cases h)
      (by rintro ⟨j, q⟩ (z | z) h <;> cases h) χ
  have c_cPre3Link_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre3LinkY B) (run (cPre2Y B) χ) = run (cPre2Y B) (run (cPre3LinkY B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (inLinkEquiv B)) (liftYEquiv B (leftCatCopyEquiv B))
      (by rintro (y | (y | y)) ⟨⟨i, m⟩, u | u⟩ h <;> cases h) _ _ χ
  have c_cPre3Link_cPre1R (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre3LinkY B) (run (cPre1RY B) χ) = run (cPre1RY B) (run (cPre3LinkY B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (inLinkEquiv B)) (liftYEquiv B (rightSitesEquiv B))
      (by rintro (y | (y | y)) ⟨j, q⟩ h <;> cases h) _ _ χ
  rw [c_cPre3Link_cPre2, c_cPre3Link_cPre1R]
  rw [c_b3_b2, c_b3_b1, c_b3_swInPre, c_b3_swProbe, c_b3_cPre5, c_b3_cPre4, c_b3_cPre3Copy,
    c_b3_cPre2, c_b3_cPre1R]
  -- Step 5: Isolate `LeftCatCopy` unconjugation
  have c_t1_b2 (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (term1F B aIn) (run (pairBeforeStep2 B) χ) =
        run (pairBeforeStep2 B) (diagOp (term1F B aIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (inPrePairEquiv B)) _ (term1F B aIn)
      (fun v₁ v₂ h => term1F_congr B aIn
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)))
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q)))))))) χ).symm
  have c_bndLCC_b2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndLeftCatCopy B) (run (pairBeforeStep2 B) χ) =
        run (pairBeforeStep2 B) (run (bndLeftCatCopy B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (leftCatCopyEquiv B)) (liftYEquiv B (inPrePairEquiv B))
      (by rintro ⟨⟨i, m⟩, u | u⟩ (y | y) h <;> cases h) _ _ χ
  have c_b1_swInPre (χ : Ket (Y ⊕ B.PairCore)) :
      run (pairBeforeStep1 B) (diagOp (swInPreF B) χ) =
        diagOp (swInPreF B) (run (pairBeforeStep1 B) χ) :=
    liftProgram_diag_comm (liftYEquiv B (leftCatCopyEquiv B)) _ (swInPreF B)
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩))))) χ
  have c_bndLCC_swInPre (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndLeftCatCopy B) (diagOp (swInPreF B) χ) =
        diagOp (swInPreF B) (run (bndLeftCatCopy B) χ) :=
    liftProgram_diag_comm (liftYEquiv B (leftCatCopyEquiv B)) _ (swInPreF B)
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩))))) χ
  have c_cPre3Copy_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre3CopyY B) (run (cPre2Y B) χ) = run (cPre2Y B) (run (cPre3CopyY B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (inPrePairEquiv B)) (liftYEquiv B (leftCatCopyEquiv B))
      (by rintro (y | y) ⟨⟨i, m⟩, u | u⟩ h <;> cases h) _ _ χ
  have c_cPre4_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre4Y B) (run (cPre2Y B) χ) = run (cPre2Y B) (run (cPre4Y B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (outChoiEquiv B)) (liftYEquiv B (leftCatCopyEquiv B))
      (by rintro (y | y) ⟨⟨i, m⟩, u | u⟩ h <;> cases h) _ _ χ
  have c_cPre5_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre5Y B) (run (cPre2Y B) χ) = run (cPre2Y B) (run (cPre5Y B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (catRProbesEquiv B)) (liftYEquiv B (leftCatCopyEquiv B))
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) ⟨⟨i, m⟩, v | v⟩ h <;> cases h) _ _ χ
  rw [c_t1_b2, c_bndLCC_b2, c_b1_swInPre, diagOp_comm (term1F B aIn) (swInPreF B),
    c_bndLCC_swInPre, c_cPre3Copy_cPre2, c_cPre4_cPre2, c_cPre5_cPre2]
  -- Step 6: Apply `pair_unconj_leftCat`!
  rw [pair_unconj_leftCat]
  -- Step 7: Move `cPre3CopyY` UP past `cPre4Y, cPre5Y, diagQAL, cPre2Y, swProbe`
  have c_cPre4_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre4Y B) (run (cPre3CopyY B) χ) = run (cPre3CopyY B) (run (cPre4Y B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (outChoiEquiv B)) (liftYEquiv B (inPrePairEquiv B))
      (by rintro (y | y) (z | z) h <;> cases h) _ _ χ
  have c_cPre5_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre5Y B) (run (cPre3CopyY B) χ) = run (cPre3CopyY B) (run (cPre5Y B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (catRProbesEquiv B)) (liftYEquiv B (inPrePairEquiv B))
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) (z | z) h <;> cases h) _ _ χ
  have c_diagQAL_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagQALF B aIn) (run (cPre3CopyY B) χ) =
        run (cPre3CopyY B) (diagOp (diagQALF B aIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (inPrePairEquiv B)) _ (diagQALF B aIn)
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)))) χ).symm
  have c_swProbe_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (swProbeF B) (run (cPre3CopyY B) χ) =
        run (cPre3CopyY B) (diagOp (swProbeF B) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (inPrePairEquiv B)) _ (swProbeF B)
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q)))))))) χ).symm
  rw [c_cPre4_cPre3Copy, c_cPre5_cPre3Copy, c_diagQAL_cPre3Copy, ← c_cPre3Copy_cPre2,
    c_swProbe_cPre3Copy]
  -- Step 8: Apply `pair_unconj_inPre`!
  rw [pair_unconj_inPre]
  -- Step 9: Group into `(bndRightCat ∘ term3 ∘ swInPre) ∘ (bndProbes ∘ swProbe ∘ cPre5Y) ∘ (before4Run ∘ cPre4Y ∘ cPre1RY) ∘ Left`
  have c_bndPr_t3 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndProbes B) (diagOp (term3F B aIn) χ) =
        diagOp (term3F B aIn) (run (bndProbes B) χ) :=
    liftProgram_diag_comm (liftYEquiv B (probesOnlyEquiv B)) _ (term3F B aIn)
      (fun v₁ v₂ h => term3F_congr B aIn
        (fun j r' => h (.inr (.inl ⟨.inr j, .inl (.inl r')⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inl y)))))))
        (fun j m' u => h (.inr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)))) χ
  have c_bndPr_b4 (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndProbes B) (before4Run B χ) = before4Run B (run (bndProbes B) χ) :=
    c_b4_lift (liftYEquiv B (probesOnlyEquiv B)) _
      (by rintro pr (z | ⟨j, r'⟩) h <;> cases h)
      (by rintro pr ⟨j, r'⟩ h; cases h)
      (by rintro pr (z | z) h <;> cases h) χ
  have c_bndPr_swInPre (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndProbes B) (diagOp (swInPreF B) χ) =
        diagOp (swInPreF B) (run (bndProbes B) χ) :=
    liftProgram_diag_comm (liftYEquiv B (probesOnlyEquiv B)) _ (swInPreF B)
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)))) χ
  have c_bndPr_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndProbes B) (run (cPre3CopyY B) χ) = run (cPre3CopyY B) (run (bndProbes B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (probesOnlyEquiv B)) (liftYEquiv B (inPrePairEquiv B))
      (by rintro pr (y | y) h <;> cases h) _ _ χ
  have c_bndPr_diagZ (χ : Ket (Y ⊕ B.PairCore)) :
      run (bndProbes B) (diagOp (diagZInPreF B bIn) χ) =
        diagOp (diagZInPreF B bIn) (run (bndProbes B) χ) :=
    liftProgram_diag_comm (liftYEquiv B (probesOnlyEquiv B)) _ (diagZInPreF B bIn)
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr (.inl y))))))))) χ
  have c_b4_swInPre (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (diagOp (swInPreF B) χ) = diagOp (swInPreF B) (before4Run B χ) :=
    c_b4_diag (swInPreF B)
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inr y)))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩)))))
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inr y)))))))
        (fun j m' u => h (.inr (.inr (.inl ⟨j, .inr (m', posOfFin u)⟩)))))
      (fun v₁ v₂ h => swInPreF_congr B
        (fun y => h (.inr (.inr (.inr (.inl (.inr y))))))
        (fun j m' u => h (.inr (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)))) χ
  have c_b4_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (run (cPre3CopyY B) χ) = run (cPre3CopyY B) (before4Run B χ) :=
    (c_b4_lift (liftYEquiv B (inPrePairEquiv B)) _
      (by rintro (y | y) (z | ⟨j, r'⟩) h <;> cases h)
      (by rintro (y | y) ⟨j, r'⟩ h <;> cases h)
      (by rintro (y | y) (z | z) h <;> cases h) χ).symm
  have c_b4_diagZ (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (diagOp (diagZInPreF B bIn) χ) = diagOp (diagZInPreF B bIn) (before4Run B χ) :=
    c_b4_diag (diagZInPreF B bIn)
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inl (.inr y)))))))))
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inl (.inr (.inl y))))))))))
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr y)))))))) χ
  have c_b4_swProbe (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (diagOp (swProbeF B) χ) = diagOp (swProbeF B) (before4Run B χ) :=
    c_b4_diag (swProbeF B)
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inr (.inl lw)))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inr (.inl (p, q)))))))))
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inr (.inl lw)))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inr (.inl (p, q)))))))))
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q)))))))) χ
  have c_b4_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (run (cPre2Y B) χ) = run (cPre2Y B) (before4Run B χ) :=
    (c_b4_lift (liftYEquiv B (leftCatCopyEquiv B)) _
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | ⟨j, r'⟩) h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ ⟨j, r'⟩ h <;> cases h)
      (by rintro ⟨⟨i, m⟩, u | u⟩ (z | z) h <;> cases h) χ).symm
  have c_b4_diagQAL (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (diagOp (diagQALF B aIn) χ) = diagOp (diagQALF B aIn) (before4Run B χ) :=
    c_b4_diag (diagQALF B aIn)
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩))))
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩))))
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)))) χ
  have c_b4_cPre5 (χ : Ket (Y ⊕ B.PairCore)) :
      before4Run B (run (cPre5Y B) χ) = run (cPre5Y B) (before4Run B χ) :=
    (c_b4_lift (liftYEquiv B (catRProbesEquiv B)) _
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) (z | ⟨j', r'⟩) h <;> cases h)
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) ⟨j', r'⟩ h <;> cases h)
      (by rintro (⟨⟨j, m'⟩, u⟩ | pr) (z | z) h <;> cases h) χ).symm
  have c_diagQAL_cPre5 (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagQALF B aIn) (run (cPre5Y B) χ) = run (cPre5Y B) (diagOp (diagQALF B aIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (catRProbesEquiv B)) _ (diagQALF B aIn)
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩)))) χ).symm
  have c_diagZ_cPre5 (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagZInPreF B bIn) (run (cPre5Y B) χ) =
        run (cPre5Y B) (diagOp (diagZInPreF B bIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (catRProbesEquiv B)) _ (diagZInPreF B bIn)
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inr (.inl (.inl (.inr (.inl y)))))))))) χ).symm
  have c_cPre4_diagQAL (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagQALF B aIn) (run (cPre4Y B) χ) = run (cPre4Y B) (diagOp (diagQALF B aIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (outChoiEquiv B)) _ (diagQALF B aIn)
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨.inl i, .inr (m, posOfFin u)⟩)))) χ).symm
  have c_cPre4_diagZ (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagZInPreF B bIn) (run (cPre4Y B) χ) =
        run (cPre4Y B) (diagOp (diagZInPreF B bIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (outChoiEquiv B)) _ (diagZInPreF B bIn)
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨.inl i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr (.inl y))))))))) χ).symm
  have c_cPre1R_diagQAL (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagQALF B aIn) (run (cPre1RY B) χ) = run (cPre1RY B) (diagOp (diagQALF B aIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (rightSitesEquiv B)) _ (diagQALF B aIn)
      (fun v₁ v₂ h => diagQALF_congr B aIn
        (fun i r => h (.inr (.inl ⟨i, .inl (.inl r)⟩)))
        (fun i m u => h (.inr (.inl ⟨i, .inr (m, posOfFin u)⟩)))) χ).symm
  have c_cPre1R_cPre2 (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre2Y B) (run (cPre1RY B) χ) = run (cPre1RY B) (run (cPre2Y B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (leftCatCopyEquiv B)) (liftYEquiv B (rightSitesEquiv B))
      (by rintro ⟨⟨i, m⟩, u | u⟩ ⟨j, q⟩ h <;> cases h) _ _ χ
  have c_cPre1R_diagZ (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (diagZInPreF B bIn) (run (cPre1RY B) χ) =
        run (cPre1RY B) (diagOp (diagZInPreF B bIn) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (rightSitesEquiv B)) _ (diagZInPreF B bIn)
      (fun v₁ v₂ h => diagZInPreF_congr B bIn
        (fun y => h (.inl y))
        (fun i r => h (.inr (.inl ⟨i, .inl (.inr r)⟩)))
        (fun y => h (.inr (.inr (.inr (.inl (.inl (.inr (.inl y))))))))) χ).symm
  have c_cPre1R_cPre3Copy (χ : Ket (Y ⊕ B.PairCore)) :
      run (cPre3CopyY B) (run (cPre1RY B) χ) = run (cPre1RY B) (run (cPre3CopyY B) χ) :=
    liftProgram_comm_of_disjoint (liftYEquiv B (inPrePairEquiv B)) (liftYEquiv B (rightSitesEquiv B))
      (by rintro (y | y) ⟨j, q⟩ h <;> cases h) _ _ χ
  have c_cPre1R_swProbe (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (swProbeF B) (run (cPre1RY B) χ) = run (cPre1RY B) (diagOp (swProbeF B) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (rightSitesEquiv B)) _ (swProbeF B)
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (.inl (p, q)))))))) χ).symm
  have c_cPre4_swProbe (χ : Ket (Y ⊕ B.PairCore)) :
      diagOp (swProbeF B) (run (cPre4Y B) χ) = run (cPre4Y B) (diagOp (swProbeF B) χ) :=
    (liftProgram_diag_comm (liftYEquiv B (outChoiEquiv B)) _ (swProbeF B)
      (fun v₁ v₂ h => swProbeF_congr B
        (fun lw => h (.inr (.inr (.inl lw))))
        (fun p q => h (.inr (.inr (.inr (.inr (p, q))))))) χ).symm
  rw [c_bndPr_t3, c_bndPr_b4, c_bndPr_swInPre, c_b4_swInPre]
  rw [c_bndPr_cPre3Copy, c_bndPr_diagZ]
  rw [c_diagQAL_cPre5, ← c_cPre5_cPre2]
  rw [← c_bndPr_diagZ, ← c_bndPr_cPre3Copy, ← c_bndPr_b4]
  rw [diagOp_comm (diagZInPreF B bIn) (swProbeF B), ← c_swProbe_cPre3Copy, c_b4_swProbe]
  rw [c_diagZ_cPre5, ← c_cPre5_cPre3Copy, c_b4_cPre5]
  rw [c_cPre4_diagQAL, ← c_cPre4_cPre2, c_cPre4_diagZ, ← c_cPre4_cPre3Copy]
  rw [c_cPre1R_diagQAL, c_cPre1R_cPre2, c_cPre1R_diagZ, c_cPre1R_cPre3Copy]

end ContractionPartA

section ContractionPartB

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-! ### 4.6 Linearity, slice congruence, and physical-site contraction helpers -/

private theorem diagOp_smul_k {W : Type} (f : (W → Bool) → Bool) (c : ℂ) (φ : Ket W) :
    diagOp f (c • φ) = c • diagOp f φ := by
  funext x; simp [diagOp]; ring

private theorem diagOp_sum_k {W ι : Type} (s : Finset ι) (f : (W → Bool) → Bool) (g : ι → Ket W) :
    diagOp f (∑ i ∈ s, g i) = ∑ i ∈ s, diagOp f (g i) := by
  funext x; simp [diagOp, Finset.sum_apply, Finset.mul_sum]

omit [Fintype Y] [DecidableEq Y] in
private theorem diagOnPre_smul_k (f : (Y → Bool) → Bool) (c : ℂ)
    (φ : Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y))) :
    diagOnPre f (c • φ) = c • diagOnPre f φ := by
  funext x; simp [diagOnPre]; ring

omit [Fintype Y] [DecidableEq Y] in
private theorem diagOnPre_sum_k {ι : Type} (s : Finset ι) (f : (Y → Bool) → Bool)
    (g : ι → Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y))) :
    diagOnPre f (∑ i ∈ s, g i) = ∑ i ∈ s, diagOnPre f (g i) := by
  funext x; simp [diagOnPre, Finset.sum_apply, Finset.mul_sum]

omit [DecidableEq Y] in
private theorem pauliXZ_smul_k (a b : Y → Bool) (c : ℂ) (φ : Ket Y) :
    pauliXZ a b (c • φ) = c • pauliXZ a b φ := by
  funext x; simp [pauliXZ]; ring

private theorem tensor_smul_left_k {A B : Type} (c : ℂ) (φ : Ket A) (ψ : Ket B) :
    tensor (c • φ) ψ = c • tensor φ ψ := by
  funext x; simp [tensor]; ring

private theorem tensor_sum_left_k {A B ι : Type} (s : Finset ι) (g : ι → Ket A) (ψ : Ket B) :
    tensor (∑ i ∈ s, g i) ψ = ∑ i ∈ s, tensor (g i) ψ := by
  funext x; simp [tensor, Finset.sum_apply, Finset.sum_mul]

private theorem relabel_smul_k {A B : Type} (e : A ≃ B) (c : ℂ) (φ : Ket A) :
    relabel e (c • φ) = c • relabel e φ := by
  funext x; rfl

private theorem relabel_sum_k {A B ι : Type} (e : A ≃ B) (s : Finset ι) (g : ι → Ket A) :
    relabel e (∑ i ∈ s, g i) = ∑ i ∈ s, relabel e (g i) := by
  funext x; simp [relabel, Finset.sum_apply]

private def siteInitKet (k : ℕ) : Ket (ChoiBits (k + 1)) :=
  Factory.siteState (Pairing.RoundLayout.codedFactoryAmplitude k)

private def shiftPortIn {k : ℕ} (w : ChoiBits (k + 1) → Bool) (s : Fin (k + 1) → Bool) :
    ChoiBits (k + 1) → Bool :=
  fun q => match q with
    | .inl (.inl r) => xor (w (.inl (.inl r))) (s r)
    | _ => w q

private theorem rowFinEquiv_posOfFin (k : ℕ) (u : Fin (2 ^ (k + 1))) :
    rowFinEquiv k (posOfFin u) = u :=
  (ZMod.finEquiv (2 ^ (k + 1))).toEquiv.symm_apply_apply u

private theorem posOfFin_rowFinEquiv (k : ℕ) (p : Encoding.Position k) :
    posOfFin (rowFinEquiv k p) = p :=
  (ZMod.finEquiv (2 ^ (k + 1))).toEquiv.apply_symm_apply p

private theorem before3Run_smul (c : ℂ) (φ : Ket (Y ⊕ B.PairCore)) :
    before3Run B (c • φ) = c • before3Run B φ := by
  unfold before3Run
  rw [← linearRun_apply (pairBeforeScatterL B), map_smul,
    ← linearRun_apply (beforePortOutHLY B), map_smul,
    ← linearRun_apply (pairBeforeBellL B), map_smul]
  simp only [linearRun_apply]

private theorem before3Run_sum {ι : Type} (s : Finset ι) (g : ι → Ket (Y ⊕ B.PairCore)) :
    before3Run B (∑ i ∈ s, g i) = ∑ i ∈ s, before3Run B (g i) := by
  unfold before3Run
  rw [← linearRun_apply (pairBeforeScatterL B), map_sum,
    ← linearRun_apply (beforePortOutHLY B), map_sum,
    ← linearRun_apply (pairBeforeBellL B), map_sum]
  simp only [linearRun_apply]

private theorem before4Run_smul (c : ℂ) (φ : Ket (Y ⊕ B.PairCore)) :
    before4Run B (c • φ) = c • before4Run B φ := by
  unfold before4Run
  rw [← linearRun_apply (pairBeforeScatterR B), map_smul,
    ← linearRun_apply (beforePortOutHRY B), map_smul,
    ← linearRun_apply (pairBeforeBellR B), map_smul]
  simp only [linearRun_apply]

private theorem before4Run_sum {ι : Type} (s : Finset ι) (g : ι → Ket (Y ⊕ B.PairCore)) :
    before4Run B (∑ i ∈ s, g i) = ∑ i ∈ s, before4Run B (g i) := by
  unfold before4Run
  rw [← linearRun_apply (pairBeforeScatterR B), map_sum,
    ← linearRun_apply (beforePortOutHRY B), map_sum,
    ← linearRun_apply (pairBeforeBellR B), map_sum]
  simp only [linearRun_apply]

private theorem siteRowProg_diag_ports_eq (k : ℕ)
    (progs : SignResource.Rows k → Program (Fin (2 ^ (k + 1))))
    (f g : (ChoiBits (k + 1) → Bool) → ℂ) (φ : Ket (ChoiBits (k + 1))) (y : ChoiBits (k + 1) → Bool)
    (hfg : ∀ u : ChoiBits (k + 1) → Bool, u ∘ Sum.inl = y ∘ Sum.inl → f u = g u) :
    run (siteRowProg k progs) (fun u => f u * φ u) y =
      run (siteRowProg k progs) (fun u => g u * φ u) y := by
  rw [ket_eq_sum_basis_k (fun u => f u * φ u), ket_eq_sum_basis_k (fun u => g u * φ u)]
  rw [← linearRun_apply (siteRowProg k progs), ← linearRun_apply (siteRowProg k progs), map_sum, map_sum]
  simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [run_siteRowProg_basis]
  by_cases h : y ∘ Sum.inl = u ∘ Sum.inl
  · rw [ite_eq_left h, hfg u h.symm]
  · rw [ite_eq_right h, mul_zero, mul_zero]

private theorem cnotCopy_after_vacuum_eval {A : Type} [Fintype A] [DecidableEq A]
    (P : Program A) (φ : Ket A) (a b : A → Bool) :
    run (parallel P ([] : Program A) ++ [cnotCopyLayer A]) (tensor φ (Relay.vacuum A)) (Sum.elim a b) =
      if b = a then run P φ a else 0 := by
  rw [run_append, parallel_run, run_nil, run_singleton, cnotCopyLayer_action, tensor]
  have h1 : (Sum.elim (Sum.elim a b ∘ Sum.inl)
      fun y => xor (Sum.elim a b (.inr y)) (Sum.elim a b (.inl y))) ∘ Sum.inl = a := rfl
  have h2 : (Sum.elim (Sum.elim a b ∘ Sum.inl)
      fun y => xor (Sum.elim a b (.inr y)) (Sum.elim a b (.inl y))) ∘ Sum.inr =
      fun y => xor (b y) (a y) := rfl
  rw [h1, h2]
  have hiff : (fun y => xor (b y) (a y)) = (fun _ => false) ↔ b = a := by
    constructor
    · intro h; funext y; have hy := congrFun h y; cases hb : b y <;> cases ha : a y <;> simp_all
    · intro h; subst h; funext y; simp
  simp only [Relay.vacuum, basis]
  by_cases h : b = a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]

private theorem liftProgram_congr_slice {W A R₁ C R₂ : Type}
    [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype R₁] [DecidableEq R₁]
    [Fintype C] [DecidableEq C] [Fintype R₂] [DecidableEq R₂]
    (e₁ : A ⊕ R₁ ≃ W) (e₂ : C ⊕ R₂ ≃ W)
    (hsub : ∀ a : A, ∀ r : R₂, e₁ (.inl a) ≠ e₂ (.inr r))
    (p : Program A) (Φ₁ Φ₂ : Ket W) (r₂ : R₂ → Bool)
    (hagree : ∀ v : W → Bool, v ∘ e₂ ∘ Sum.inr = r₂ → Φ₁ v = Φ₂ v) :
    ∀ v : W → Bool, v ∘ e₂ ∘ Sum.inr = r₂ →
      run (liftProgram e₁ p) Φ₁ v = run (liftProgram e₁ p) Φ₂ v := by
  intro v hv
  rw [liftProgram_run_slice, liftProgram_run_slice]
  have hsc : Spectator.slice (relabel e₁.symm Φ₁) (v ∘ e₁ ∘ Sum.inr) =
      Spectator.slice (relabel e₁.symm Φ₂) (v ∘ e₁ ∘ Sum.inr) := by
    funext a
    simp only [Spectator.slice, relabel]
    apply hagree
    funext r
    simp only [Function.comp_apply]
    cases h : e₁.symm (e₂ (.inr r)) with
    | inl a' =>
      exfalso
      apply hsub a' r
      have := congrArg e₁ h
      simpa using this.symm
    | inr r₁ =>
      simp only [Sum.elim_inr]
      have := congrArg e₁ h
      rw [Equiv.apply_symm_apply] at this
      change v (e₁ (.inr r₁)) = r₂ r
      rw [← this]
      exact congrFun hv r
  rw [hsc]

/-- Cast-free physical-site contraction directly on `ChoiBits (k + 1)` with dynamic `PortIn`
inside the diagonal `qA` control word. -/
private theorem site_contract_ubell_first_phys (k : ℕ) (x off : Fin (k + 1) → Bool)
    (err : SignResource.Rows k → Fin (2 ^ (k + 1)) → Bool) (y : ChoiBits (k + 1) → Bool) :
    let init : Ket (ChoiBits (k + 1)) := siteInitKet k
    let afterUBell := run (siteRowProg k fun m => uBell (k + 1) (TrackC2.rowOdd m)) init
    let afterShift : Ket (ChoiBits (k + 1)) := fun w =>
      afterUBell (shiftPortIn w (flipWord x off))
    let afterPortOut := run (sitePortOutHProg k) afterShift
    let afterDiag : Ket (ChoiBits (k + 1)) := fun w =>
      (∏ m : SignResource.Rows k,
        (if (controlWord (k + 1) (flipWord (fun r => w (.inl (.inl r))) off) false false m.val).2 then
          Slots.phase (qA (k + 1) (TrackC2.rowOdd m) (fun u => w (.inr (m, posOfFin u))))
        else 1) *
        charY (err m) (fun u => w (.inr (m, posOfFin u)))) * afterPortOut w
    run (siteRowProg k fun m => cKappa (k + 1) (TrackC2.rowOdd m)) afterDiag y =
      siteScalar k off (fun r => y (.inl (.inl r))) (fun r => y (.inl (.inr r))) err
          (fun m u => y (.inr (m, posOfFin u))) *
        Slots.phase ((List.ofFn x).all id) *
        wordLiveReadSign k x (fun m =>
          q0 (k + 1) (fun v => xor (y (.inr (m, posOfFin v)))
            (lin (cKappaA (k + 1) (TrackC2.rowOdd m)) (err m) v))) *
        charY (fun r => y (.inl (.inr r))) x := by
  intro init afterUBell afterShift afterPortOut afterDiag
  let μ : Fin (k + 1) → Bool := fun r => y (.inl (.inl r))
  let d : Fin (k + 1) → Bool := fun r => y (.inl (.inr r))
  let β' : SignResource.Rows k → Fin (2 ^ (k + 1)) → Bool := fun m u => y (.inr (m, posOfFin u))
  -- Step 1: freeze dynamic `PortIn` inside `afterDiag` to fixed `μ`
  let afterDiagFixed : Ket (ChoiBits (k + 1)) := fun w =>
    (∏ m : SignResource.Rows k,
      (if (controlWord (k + 1) (flipWord μ off) false false m.val).2 then
        Slots.phase (qA (k + 1) (TrackC2.rowOdd m) (fun u => w (.inr (m, posOfFin u))))
      else 1) *
      charY (err m) (fun u => w (.inr (m, posOfFin u)))) * afterPortOut w
  have hfreeze :
      run (siteRowProg k fun m => cKappa (k + 1) (TrackC2.rowOdd m)) afterDiag y =
        run (siteRowProg k fun m => cKappa (k + 1) (TrackC2.rowOdd m)) afterDiagFixed y := by
    apply siteRowProg_diag_ports_eq
    intro u hu
    have hμ : (fun r => u (.inl (.inl r))) = μ :=
      funext fun r => congrFun hu (.inl r)
    rw [hμ]
  rw [hfreeze]
  -- Step 2: transport through `physEquiv k` to match `site_contract_ubell_first`
  let toPhys (φ : Ket (ChoiBits (k + 1))) : Ket (Physical k) := φ
  let ofPhys (φ : Ket (Physical k)) : Ket (ChoiBits (k + 1)) := φ
  have hrun_row (progs : SignResource.Rows k → Program (Fin (2 ^ (k + 1))))
      (φ : Ket (ChoiBits (k + 1))) :
      run (siteRowProg k progs) φ =
        ofPhys (relabel (physEquiv k).symm
          (run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) (rowParallel k progs))
            (relabel (physEquiv k) (toPhys φ)))) := by
    let φ' : Ket (Physical k) := φ
    have hrel : φ' = relabel (physEquiv k).symm (relabel (physEquiv k) φ') := by
      funext w; simp [relabel, Function.comp_def]
    change run ((parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) (rowParallel k progs)).map
        (Layer.rename (physEquiv k).symm.toEmbedding)) φ' = _
    conv_lhs => rw [hrel]
    exact rename_run (physEquiv k).symm _ _
  have hrun_po (φ : Ket (ChoiBits (k + 1))) :
      run (sitePortOutHProg k) φ =
        ofPhys (relabel (physEquiv k).symm
          (run (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
            ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1)))))
            (relabel (physEquiv k) (toPhys φ)))) := by
    let φ' : Ket (Physical k) := φ
    have hrel : φ' = relabel (physEquiv k).symm (relabel (physEquiv k) φ') := by
      funext w; simp [relabel, Function.comp_def]
    change run ((parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
        ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1))))).map
        (Layer.rename (physEquiv k).symm.toEmbedding)) φ' = _
    conv_lhs => rw [hrel]
    exact rename_run (physEquiv k).symm _ _
  have hrel_inv (φ : Ket (SiteWire k)) :
      relabel (physEquiv k) (toPhys (ofPhys (relabel (physEquiv k).symm φ))) = φ := by
    funext w; simp [toPhys, ofPhys, relabel, Function.comp_def]
  have h1 : relabel (physEquiv k) (toPhys afterUBell) =
      run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
        (rowParallel k fun m => uBell (k + 1) (TrackC2.rowOdd m)))
        (relabel (physEquiv k) (toPhys init)) := by
    dsimp only [afterUBell]
    rw [hrun_row, hrel_inv]
  have h2 : relabel (physEquiv k) (toPhys afterShift) =
      sitePortInShift k (flipWord x off) (relabel (physEquiv k) (toPhys afterUBell)) := by
    funext w
    simp only [relabel, toPhys, afterShift, sitePortInShift]
    apply congrArg afterUBell
    funext q
    rcases q with (r | r) | ⟨m, p⟩
    · rfl
    · rfl
    · rfl
  have h3 : relabel (physEquiv k) (toPhys afterPortOut) =
      run (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
        ([] : Program (SignResource.Rows k × Fin (2 ^ (k + 1)))))
        (relabel (physEquiv k) (toPhys afterShift)) := by
    dsimp only [afterPortOut]
    rw [hrun_po, hrel_inv]
  have h4 : relabel (physEquiv k) (toPhys afterDiagFixed) =
      siteDiagAndErr k off μ err (relabel (physEquiv k) (toPhys afterPortOut)) := by
    funext w
    simp only [relabel, toPhys, afterDiagFixed, siteDiagAndErr]
    congr 1
    apply Finset.prod_congr rfl
    intro m _
    have hcat : (fun u => (w ∘ physEquiv k) (.inr (m, posOfFin u))) = (fun u => w (.inr (m, u))) := by
      funext u
      simp only [Function.comp_apply, physEquiv, catEquiv, Equiv.sumCongr_apply,
        Equiv.prodCongr_apply, Sum.map_inr, Prod.map_apply, Equiv.refl_apply, rowFinEquiv_posOfFin]
    rw [hcat]
    rfl
  rw [hrun_row]
  let y' : Physical k → Bool := y
  have hy_eq : y' ∘ (physEquiv k).symm = Sum.elim (Sum.elim μ d) (Function.uncurry β') := by
    funext w
    rcases w with (r | r) | ⟨m, u⟩ <;> rfl
  change run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => cKappa (k + 1) (TrackC2.rowOdd m)))
      (relabel (physEquiv k) (toPhys afterDiagFixed)) (y' ∘ (physEquiv k).symm) = _
  rw [hy_eq, h4, h3, h2, h1]
  exact site_contract_ubell_first k x off μ d err β'

/-! ### 4.7 Step B: Exact 4-qubit probe-bank contraction (`pair_stepB_probes`) -/

/-- Lift `probesEquiv B` to `(Y ⊕ PairNoProbes B) ⊕ (B.ProbeIdx × Fin 4) ≃ Y ⊕ B.PairCore`. -/
private def liftYProbesEquiv :
    (Y ⊕ PairNoProbes B) ⊕ (B.ProbeIdx × Fin 4) ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inl y
    | .inl (.inr s) => .inr (probesEquiv B (.inl s))
    | .inr pr => .inr (probesEquiv B (.inr pr))
  invFun
    | .inl y => .inl (.inl y)
    | .inr c => match (probesEquiv B).symm c with
      | .inl s => .inl (.inr s)
      | .inr pr => .inr pr
  left_inv := by rintro ((y | s) | pr) <;> simp
  right_inv := by
    rintro (y | c)
    · rfl
    · dsimp only
      cases h : (probesEquiv B).symm c with
      | inl s => dsimp only; rw [← h, Equiv.apply_symm_apply]
      | inr pr => dsimp only; rw [← h, Equiv.apply_symm_apply]

/-- **Step B**: Exact contraction of `bndProbes ∘ swProbe ∘ cPre5Y` via
`CliffordLink.probeBank_circuit_exact` on any ket whose probe wires start in vacuum. -/
private theorem pair_stepB_probes (Φ : Ket (Y ⊕ B.PairCore)) (Φ_np : Ket (Y ⊕ PairNoProbes B))
    (hvac : relabel (liftYProbesEquiv B).symm Φ = tensor Φ_np (Relay.vacuum (B.ProbeIdx × Fin 4)))
    (v : Y ⊕ B.PairCore → Bool) :
    run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) Φ)) v =
      ((1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx *
        ∏ p : B.ProbeIdx,
          Slots.phase (probe4Exponent
            (v (.inr (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1)))
            (v (.inr (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2)))
            (v (.inr (B.embCopyL (B.leftQuadWire0 p.val.2))))
            (v (.inr (B.embCopyL (B.leftQuadWire1 p.val.2))))
            (v (.inr (B.embProbe p 0))) (v (.inr (B.embProbe p 1)))
            (v (.inr (B.embProbe p 2))) (v (.inr (B.embProbe p 3))))) *
      Φ_np (v ∘ liftYProbesEquiv B ∘ Sum.inl) := by
  let eP := liftYProbesEquiv B
  let aP : B.ProbeIdx → Y ⊕ PairNoProbes B := Sum.inr ∘ probeSrcA B
  let bP : B.ProbeIdx → Y ⊕ PairNoProbes B := Sum.inr ∘ probeSrcB B
  let c0P : B.ProbeIdx → Y ⊕ PairNoProbes B := Sum.inr ∘ probeCtrl0 B
  let c1P : B.ProbeIdx → Y ⊕ PairNoProbes B := Sum.inr ∘ probeCtrl1 B
  have hΦ_eq : Φ = relabel eP (tensor Φ_np (Relay.vacuum (B.ProbeIdx × Fin 4))) := by
    funext w
    have h := congrFun hvac (w ∘ eP)
    simpa [relabel, Function.comp_def, eP] using h
  -- 1. Transport `cPre5Y` to `Scatter ∘ probeBankPrep` on `(Y ⊕ PairNoProbes) ⊕ Probes`
  have hcPre5 :
      run (cPre5Y B) Φ =
        relabel eP
          (run [Scatter.layer (probeBankSource aP bP)]
            (tensor Φ_np (run (probeBankPrep B.ProbeIdx) (Relay.vacuum (B.ProbeIdx × Fin 4))))) := by
    rw [← run_cPreStep5Y_eq]
    funext w
    rw [parallel_nil_run_right_eval]
    have hslice : Spectator.rightSlice Φ (w ∘ Sum.inl) =
        relabel (probesEquiv B) (tensor (fun s => Φ_np (Sum.elim (w ∘ Sum.inl) s))
          (Relay.vacuum (B.ProbeIdx × Fin 4))) := by
      funext c
      rw [Spectator.rightSlice, hΦ_eq, relabel, relabel, tensor, tensor]
      have h1 : (Sum.elim (w ∘ Sum.inl) c ∘ eP) ∘ Sum.inl =
          Sum.elim (w ∘ Sum.inl) ((c ∘ probesEquiv B) ∘ Sum.inl) := by
        funext z; cases z <;> rfl
      have h2 : (Sum.elim (w ∘ Sum.inl) c ∘ eP) ∘ Sum.inr = (c ∘ probesEquiv B) ∘ Sum.inr := rfl
      rw [h1, h2]
    rw [hslice, pairCPreStep5, rename_run, run_append, parallel_run, run_nil, run_singleton,
      relabel, Scatter.layer_act, relabel, run_singleton, Scatter.layer_act, tensor, tensor]
    have hcopy1 :
        Scatter.copyWord (probeBankSource (probeSrcA B) (probeSrcB B)) ((w ∘ Sum.inr) ∘ probesEquiv B) ∘ Sum.inl =
          ((w ∘ Sum.inr) ∘ probesEquiv B) ∘ Sum.inl := rfl
    have hcopy2 :
        Scatter.copyWord (probeBankSource aP bP) (w ∘ eP) ∘ Sum.inl = (w ∘ eP) ∘ Sum.inl := rfl
    rw [hcopy1, hcopy2]
    congr 1
    · congr 1
      funext z
      cases z <;> rfl
    · congr 1
      funext ⟨p, q⟩
      fin_cases q <;> rfl
  -- 2. Transport `diagOp (swProbeF B)` to `NativeBank.action (probeBankCCZPoly c0P c1P)`
  have hsw (χ : Ket ((Y ⊕ PairNoProbes B) ⊕ (B.ProbeIdx × Fin 4))) :
      diagOp (swProbeF B) (relabel eP χ) =
        relabel eP (NativeBank.action (probeBankCCZPoly c0P c1P) χ) := by
    funext w
    simp only [diagOp, swProbeF, relabel, NativeBank.action]
    congr 2
    rw [eval_pairSwitchProbePoly_eq_probeBankCCZ]
    unfold probeBankCCZPoly
    generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      rw [List.flatMap_cons, List.flatMap_cons, Bank.eval_add, Bank.eval_add, ih]
      rfl
  -- 3. Transport `bndProbes B` to `parallel [] [allHLayer (B.ProbeIdx × Fin 4)]`
  have hbnd (χ : Ket ((Y ⊕ PairNoProbes B) ⊕ (B.ProbeIdx × Fin 4))) :
      run (bndProbes B) (relabel eP χ) =
        relabel eP (run (parallel ([] : Program (Y ⊕ PairNoProbes B)) [allHLayer (B.ProbeIdx × Fin 4)]) χ) := by
    funext w
    rw [bndProbes, liftProgram_run_slice, relabel, parallel_nil_run_right_eval]
    have hsc :
        Spectator.slice (relabel (liftYEquiv B (probesOnlyEquiv B)).symm (relabel eP χ))
            (w ∘ liftYEquiv B (probesOnlyEquiv B) ∘ Sum.inr) =
          Spectator.rightSlice χ ((w ∘ eP) ∘ Sum.inl) := by
      funext pr
      simp only [Spectator.slice, Spectator.rightSlice, relabel]
      apply congrArg χ
      funext z
      rcases z with (y | s) | pr'
      · rfl
      · have h_inl : (liftYEquiv B (probesOnlyEquiv B)).symm (eP (.inl (.inr s))) = .inr (.inr s) := by
          simp [eP, liftYProbesEquiv, liftYEquiv, probesOnlyEquiv]
        change Sum.elim pr (w ∘ liftYEquiv B (probesOnlyEquiv B) ∘ Sum.inr)
          ((liftYEquiv B (probesOnlyEquiv B)).symm (eP (.inl (.inr s)))) = _
        rw [h_inl]
        rfl
      · have h_inr : (liftYEquiv B (probesOnlyEquiv B)).symm (eP (.inr pr')) = .inl pr' := by
          simp [eP, liftYProbesEquiv, liftYEquiv, probesOnlyEquiv]
        change Sum.elim pr (w ∘ liftYEquiv B (probesOnlyEquiv B) ∘ Sum.inr)
          ((liftYEquiv B (probesOnlyEquiv B)).symm (eP (.inr pr'))) = _
        rw [h_inr]
        rfl
    rw [hsc]
    rfl
  rw [hcPre5, hsw, hbnd, relabel]
  let x : Y ⊕ PairNoProbes B → Bool := v ∘ eP ∘ Sum.inl
  let r : B.ProbeIdx → Fin 4 → Bool := fun p q => v (.inr (B.embProbe p q))
  have hv_eq : v ∘ eP = Sum.elim x (Function.uncurry r) := by
    funext z
    rcases z with (y | s) | ⟨p, q⟩ <;> rfl
  rw [hv_eq]
  simpa only [x, r, aP, bP, c0P, c1P, Function.comp_apply, eP, liftYProbesEquiv,
    Equiv.coe_fn_mk, probesEquiv, probeSrcA, probeSrcB, probeCtrl0, probeCtrl1,
    PairBlock.embCatR, PairBlock.embCopyL, PairBlock.embProbe] using
    probeBank_circuit_exact aP bP c0P c1P Φ_np x r

/-! ### 4.8 Step C: Exact left-half contraction (`pair_left_half_contract`) -/

/-- The 7-step left-half pipeline inside `pair_stepA_unconj`. -/
private def leftStageKet (aIn bIn : Y → Bool) (φ : Ket Y) : Ket (Y ⊕ B.PairCore) :=
  run (cPre3CopyY B)
    (diagOp (diagZInPreF B bIn)
      (run (cPre2Y B)
        (diagOp (diagQALF B aIn)
          (before3Run B
            (run (cPre3LinkY B)
              (run (cPre1LY B)
                (tensor φ (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B))))))))))

/-- Condition that every left catalyst copy wire matches its source catalyst wire. -/
private abbrev hCopyCond (c : B.PairCore → Bool) : Prop :=
  ∀ w : B.LeftCatWire, c (B.embCopyL w) = c (B.embCatL w.1 w.2.1 w.2.2)

/-- Condition that every `InPreCopy` wire matches `InPre`. -/
private abbrev hInPreCond (c : B.PairCore → Bool) : Prop :=
  ∀ y : Y, c (B.embInPreCopy y) = c (B.embInPre y)

/-- Condition that probes and outer Choi wires are in vacuum (`false`). -/
private abbrev hAuxTailZero (c : B.PairCore → Bool) : Prop :=
  (∀ p q, c (B.embProbe p q) = false) ∧
    (∀ y, c (B.embOutPort y) = false) ∧
    (∀ y, c (B.embOutPost y) = false)

/-- Untouched initial right-site factory ket on `RightSites B`. -/
private def rightSitesInit : Ket (RightSites B) :=
  familyKet (fun j : B.I1 => ChoiBits (B.k1 j + 1)) fun j => siteInitKet (B.k1 j)

/-- Mid-block `X`-frame after `st0` (evaluated at `aIn, c`). -/
private def aMidFn (aIn : Y → Bool) (c : B.PairCore → Bool) : Y → Bool :=
  fun y =>
    xor (lin B.st0.table.U (fun z => xor (aIn z) (c (B.embInPort z))) y)
      (lin B.st0.table.A (fun z => xor (Bank.eval (B.zCatL z) c) (c (B.embInPre z))) y)

/-- Mid-block `Z`-frame after `st0` (evaluated at `aIn, c`). -/
private def bMidFn (aIn : Y → Bool) (c : B.PairCore → Bool) : Y → Bool :=
  fun y =>
    xor (lin B.st0.table.V (fun z => xor (aIn z) (c (B.embInPort z))) y)
      (lin B.st0.table.B (fun z => xor (Bank.eval (B.zCatL z) c) (c (B.embInPre z))) y)

/-- Explicit scalar factor from contracting the left half of the Pair Block. -/
private def leftScalar (aIn bIn β₀ : Y → Bool) (c : B.PairCore → Bool) : ℂ :=
  let α₀ : Y → Bool := fun y => c (B.embInPort y)
  let e₀ : Y → Bool := fun y => c (B.embInPre y)
  let dOutL : Y → Bool := fun y => Bank.eval (portOutLSum B y) c
  let zL : Y → Bool := fun y => Bank.eval (B.zCatL y) c
  (∏ i : B.I0,
      siteScalar (B.k0 i) (aIn ∘ B.var0 i)
        (fun r => c (B.embPortInL i r))
        (fun r => c (B.embPortOutL i r))
        (fun _ _ => false)
        (fun m u => c (B.embCatL i m u))) *
    Slots.phase B.c0 *
    (charY dOutL aIn * charY zL aIn) *
    (Slots.scale ^ (3 * Fintype.card Y) * charY β₀ α₀) *
    charY (fun w => xor (xor (bIn w) (dOutL w)) (zL w)) α₀ *
    Slots.phase (signFn B.st0.table.A B.st0.table.B B.st0.table.U B.st0.table.V
      B.st0.table.sZ B.st0.table.sX
      (fun w => xor (aIn w) (α₀ w)) (fun w => xor (zL w) (e₀ w)))

/-- Split `cPre2Y` into `cKappa` on `LeftSites` followed by `CNOT` copy `Cat_L → Copy_L`. -/
private def cPre2CatL : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftSitesEquiv B))
    (familyProgram (fun i : B.I0 => ChoiBits (B.k0 i + 1)) fun i =>
      siteRowProg (B.k0 i) (fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m)))

private def cPre2CopyL : Program (Y ⊕ B.PairCore) :=
  liftProgram (liftYEquiv B (leftCatCopyEquiv B))
    (familyProgram (LeftRowPairWire B) fun im =>
      [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

private theorem run_cPre2CopyL_eval (φ : Ket (Y ⊕ B.PairCore)) (v : Y ⊕ B.PairCore → Bool) :
    run (cPre2CopyL B) φ v =
      φ (fun w => match w with
        | .inr (.inr (.inl lw)) => xor (v (.inr (B.embCopyL lw))) (v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)))
        | _ => v w) := by
  rw [cPre2CopyL, liftProgram_run_slice]
  let e := liftYEquiv B (leftCatCopyEquiv B)
  let a := v ∘ e ∘ Sum.inl
  let flipCopy (u : LeftCatCopy B → Bool) : LeftCatCopy B → Bool :=
    fun ⟨im, q⟩ => match q with
      | .inl j => u ⟨im, .inl j⟩
      | .inr j => xor (u ⟨im, .inr j⟩) (u ⟨im, .inl j⟩)
  have hcopy_basis (x : LeftCatCopy B → Bool) (y : LeftCatCopy B → Bool) :
      run (familyProgram (LeftRowPairWire B) fun im => [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))])
          (basis x) y = basis x (flipCopy y) := by
    conv_lhs => rw [← familyKet_basis (LeftRowPairWire B)]
    rw [familyProgram_run_ket]
    simp only [familyKet, run_singleton, cnotCopyLayer_action]
    have hiff : (∀ im : LeftRowIdx B,
        Sum.elim ((fun w => y ⟨im, w⟩) ∘ Sum.inl) (fun j => xor (y ⟨im, .inr j⟩) (y ⟨im, .inl j⟩)) =
          fun q => x ⟨im, q⟩) ↔ flipCopy y = x := by
      constructor
      · intro h; funext ⟨im, q⟩
        have hm := congrFun (h im) q
        rcases q with j | j <;> exact hm
      · intro h im; funext q
        have hm := congrFun h ⟨im, q⟩
        rcases q with j | j <;> exact hm
    by_cases h : flipCopy y = x
    · simp only [basis, h, ite_true]
      exact Finset.prod_eq_one fun im _ => ite_eq_left (hiff.mpr h im)
    · simp only [basis, h, ite_false]
      have hnot : ¬∀ im : LeftRowIdx B,
          Sum.elim ((fun w => y ⟨im, w⟩) ∘ Sum.inl) (fun j => xor (y ⟨im, .inr j⟩) (y ⟨im, .inl j⟩)) =
            fun q => x ⟨im, q⟩ := mt hiff.mp h
      push Not at hnot
      obtain ⟨im₀, him₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ im₀) (ite_eq_right him₀)
  have hcopy_ket (χ : Ket (LeftCatCopy B)) :
      run (familyProgram (LeftRowPairWire B) fun im => [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))]) χ a =
        χ (flipCopy a) := by
    rw [ket_eq_sum_basis_k χ, ← linearRun_apply, map_sum]
    simp only [Finset.sum_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul, hcopy_basis]
  rw [hcopy_ket]
  simp only [Spectator.slice, relabel]
  apply congrArg φ
  funext w
  rcases w with y | (⟨i | j, p | ⟨m, pos⟩⟩ | (lw | a'))
  · rfl
  · rfl
  · simp only [Function.comp_apply, e, liftYEquiv, leftCatCopyEquiv, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, flipCopy, a, Equiv.coe_fn_mk, PairBlock.embCatL, posOfFin_rowFinEquiv]
  · rfl
  · rfl
  · rfl
  · rfl

private theorem run_cPre2Y_eq (φ : Ket (Y ⊕ B.PairCore)) :
    run (cPre2Y B) φ = run (cPre2CopyL B) (run (cPre2CatL B) φ) := by
  rw [← run_append (cPre2CatL B) (cPre2CopyL B)]
  apply run_eq_of_basis
  intro x
  funext y
  rw [run_append, run_cPre2CopyL_eval, cPre2Y, cPre2CatL, liftProgram_run_basis, liftProgram_run_basis]
  let y' : Y ⊕ B.PairCore → Bool := fun w => match w with
    | .inr (.inr (.inl lw)) => xor (y (.inr (B.embCopyL lw))) (y (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)))
    | _ => y w
  have hcond_iff :
      (y ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr ∧
        ∀ lw : B.LeftCatWire, y' (.inr (B.embCopyL lw)) = x (.inr (B.embCopyL lw))) ↔
      (y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr ∧
        ∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun r => ?_, fun i => funext fun p => ?_⟩
      · rcases r with u | (⟨j, q⟩ | (lw | a))
        · exact congrFun h1 (.inl u)
        · exact congrFun h1 (.inr (.inr (.inl ⟨j, q⟩)))
        · exact h2 lw
        · exact congrFun h1 (.inr (.inr (.inr a)))
      · exact congrFun h1 (.inr (.inl ⟨i, p⟩))
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun r => ?_, fun lw => ?_⟩
      · rcases r with u | (⟨i, p⟩ | (⟨j, q⟩ | a))
        · exact congrFun h1 (.inl u)
        · exact congrFun (h2 i) p
        · exact congrFun h1 (.inr (.inl ⟨j, q⟩))
        · exact congrFun h1 (.inr (.inr (.inr a)))
      · exact congrFun h1 (.inr (.inr (.inl lw)))
  have hlhs_eval :
      run (familyProgram (LeftRowPairWire B) fun im =>
          parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
            ([] : Program (Fin (2 ^ (B.k0 im.1 + 1)))) ++
          [cnotCopyLayer (Fin (2 ^ (B.k0 im.1 + 1)))])
        (basis (x ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inl))
        (y ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inl) =
      if ∀ lw : B.LeftCatWire, y' (.inr (B.embCopyL lw)) = x (.inr (B.embCopyL lw)) then
        ∏ im : LeftRowIdx B,
          run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
            (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
            (fun u => y (.inr (B.embCatL im.1 im.2 u)))
      else 0 := by
    rw [← familyKet_basis (LeftRowPairWire B), familyProgram_run_ket]
    simp only [familyKet, run_append, run_singleton, cnotCopyLayer_action]
    have hrow (im : LeftRowIdx B) :
        run (parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
            ([] : Program (Fin (2 ^ (B.k0 im.1 + 1)))))
          (basis fun q => x (.inr (leftCatCopyEquiv B (.inl ⟨im, q⟩))))
          (Sum.elim (fun u => y (.inr (B.embCatL im.1 im.2 u)))
            (fun u => xor (y (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) (y (.inr (B.embCatL im.1 im.2 u))))) =
        run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
          (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
          (fun u => y (.inr (B.embCatL im.1 im.2 u))) *
        basis (fun u => x (.inr (B.embCopyL ⟨im.1, im.2, u⟩)))
          (fun u => y' (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) := by
      have hbas : basis (fun q => x (.inr (leftCatCopyEquiv B (.inl ⟨im, q⟩)))) =
          tensor (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
            (basis fun u => x (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) := by
        rw [← tensor_basis]; congr 1; funext q; cases q <;> rfl
      rw [hbas, parallel_run, run_nil, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rfl
    change (∏ im : LeftRowIdx B,
      run (parallel (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
          ([] : Program (Fin (2 ^ (B.k0 im.1 + 1)))))
        (basis fun q => x (.inr (leftCatCopyEquiv B (.inl ⟨im, q⟩))))
        (Sum.elim (fun u => y (.inr (B.embCatL im.1 im.2 u)))
          (fun u => xor (y (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) (y (.inr (B.embCatL im.1 im.2 u)))))) = _
    simp_rw [hrow]
    by_cases hc : ∀ lw : B.LeftCatWire, y' (.inr (B.embCopyL lw)) = x (.inr (B.embCopyL lw))
    · rw [ite_eq_left hc]
      apply Finset.prod_congr rfl
      intro im _
      have him : (fun u => y' (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) =
          (fun u => x (.inr (B.embCopyL ⟨im.1, im.2, u⟩))) :=
        funext fun u => hc ⟨im.1, im.2, u⟩
      simp [basis, him]
    · rw [ite_eq_right hc]
      push Not at hc
      obtain ⟨⟨i₀, m₀, u₀⟩, hu₀⟩ := hc
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, m₀⟩ : LeftRowIdx B))
      have hne : (fun u => y' (.inr (B.embCopyL ⟨i₀, m₀, u⟩))) ≠
          (fun u => x (.inr (B.embCopyL ⟨i₀, m₀, u⟩))) := fun h => hu₀ (congrFun h u₀)
      simp [basis, hne]
  have hrhs_eval :
      run (familyProgram (fun i : B.I0 => ChoiBits (B.k0 i + 1)) fun i =>
          siteRowProg (B.k0 i) (fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m)))
        (basis (x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inl))
        (y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inl) =
      if ∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩))) then
        ∏ im : LeftRowIdx B,
          run (cKappa (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
            (basis fun u => x (.inr (B.embCatL im.1 im.2 u)))
            (fun u => y (.inr (B.embCatL im.1 im.2 u)))
      else 0 := by
    rw [← familyKet_basis (fun i : B.I0 => ChoiBits (B.k0 i + 1)), familyProgram_run_ket]
    simp only [familyKet, liftYEquiv, leftSitesEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    by_cases hLp : ∀ i : B.I0,
        (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))
    · rw [ite_eq_left hLp, Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      rw [run_siteRowProg_basis]
      exact ite_eq_left (hLp i)
    · rw [ite_eq_right hLp]
      push Not at hLp
      obtain ⟨i₀, hi₀⟩ := hLp
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      rw [run_siteRowProg_basis]
      exact ite_eq_right hi₀
  change (if y ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr then _ else 0) =
    if y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr then _ else 0
  rw [hlhs_eval, hrhs_eval]
  by_cases h1 : y ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr ∧
      ∀ lw : B.LeftCatWire, y' (.inr (B.embCopyL lw)) = x (.inr (B.embCopyL lw))
  · have h2 := hcond_iff.mp h1
    rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h2.1, ite_eq_left h2.2]
  · have h2 : ¬(y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr ∧
        ∀ i : B.I0, (fun p => y (.inr (.inl ⟨.inl i, .inl p⟩))) = (fun p => x (.inr (.inl ⟨.inl i, .inl p⟩)))) :=
      mt hcond_iff.mpr h1
    by_cases ha : y ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftCatCopyEquiv B) ∘ Sum.inr
    · rw [ite_eq_left ha, ite_eq_right (fun hb => h1 ⟨ha, hb⟩)]
      by_cases hc : y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr
      · rw [ite_eq_left hc, ite_eq_right (fun hd => h2 ⟨hc, hd⟩)]
      · rw [ite_eq_right hc]
    · rw [ite_eq_right ha]
      by_cases hc : y' ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr = x ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr
      · rw [ite_eq_left hc, ite_eq_right (fun hd => h2 ⟨hc, hd⟩)]
      · rw [ite_eq_right hc]

/-- Basis-input contraction of the left-half pipeline `leftStageKet B aIn bIn (basis z)`. -/
private theorem left_basis_contract (aIn bIn z β₀ : Y → Bool) (c : B.PairCore → Bool) :
    let x : Y → Bool := fun y => xor (z y) (aIn y)
    let α₀ : Y → Bool := fun y => c (B.embInPort y)
    let e₀ : Y → Bool := fun y => c (B.embInPre y)
    let y_mid : Y → Bool := fun y => c (B.embInPost y)
    let dOutL : Y → Bool := fun y => Bank.eval (portOutLSum B y) c
    let linkInit := relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
      (tensor (basis z) (run (prepLink B.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))
    let linkAfterBell := run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))) linkInit
    let linkAfterDiag := diagOnPre (fun q => bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) q)
      linkAfterBell
    let linkAfterErase := run (parallel ([] : Program (Y ⊕ Y))
      (parallel [allHLayer Y] ([] : Program Y))) linkAfterDiag
    leftStageKet B aIn bIn (basis z) (Sum.elim β₀ c) =
      if hCopyCond B c ∧ hInPreCond B c ∧ hAuxTailZero B c then
        ((∏ i : B.I0,
            siteScalar (B.k0 i) (aIn ∘ B.var0 i)
              (fun r => c (B.embPortInL i r))
              (fun r => c (B.embPortOutL i r))
              (fun _ _ => false)
              (fun m u => c (B.embCatL i m u))) *
          Slots.phase B.c0 *
          Slots.phase (Bank.eval B.st0.bank x) *
          charY (fun y => Bank.eval (B.zCatL y) c) x *
          charY dOutL x) *
        linkAfterErase (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_mid)) *
        rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩))
      else 0 := by
  intro x α₀ e₀ y_mid dOutL linkInit linkAfterBell linkAfterDiag linkAfterErase
  let siteAfterUBellL (i : B.I0) : Ket (ChoiBits (B.k0 i + 1)) :=
    run (siteRowProg (B.k0 i) fun m => uBell (B.k0 i + 1) (TrackC2.rowOdd m))
      (siteInitKet (B.k0 i))
  let siteAfterShiftL (i : B.I0) : Ket (ChoiBits (B.k0 i + 1)) := fun w =>
    siteAfterUBellL i (shiftPortIn w (flipWord (x ∘ B.var0 i) (aIn ∘ B.var0 i)))
  let siteAfterPortOutL (i : B.I0) : Ket (ChoiBits (B.k0 i + 1)) :=
    run (sitePortOutHProg (B.k0 i)) (siteAfterShiftL i)
  let linkKet : Ket (Y ⊕ (Y ⊕ Y)) := run (prepLink B.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))
  let copyVac (v : Y ⊕ B.PairCore → Bool) : ℂ :=
    Relay.vacuum B.LeftCatWire (fun lw => v (.inr (B.embCopyL lw)))
  let inPreCopyVac (v : Y ⊕ B.PairCore → Bool) : ℂ :=
    Relay.vacuum Y (fun y => v (.inr (B.embInPreCopy y)))
  let tailVac (v : Y ⊕ B.PairCore → Bool) : ℂ :=
    rightSitesInit B (fun jr => v (.inr (.inl ⟨.inr jr.1, jr.2⟩))) *
      Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
      Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))
  let initZ : Ket (Y ⊕ B.PairCore) :=
    tensor (basis z) (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B)))
  have hinitZ_eq (v : Y ⊕ B.PairCore → Bool) :
      initZ v =
        basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteInitKet (B.k0 i) (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v := by
    simp only [initZ, tensor, parallelChoiState, rightSitesInit, familyKet, copyVac, inPreCopyVac, tailVac]
    rw [Fintype.prod_sum_type]
    have hvac_aux :
        Relay.vacuum (PairAux B) ((v ∘ Sum.inr) ∘ Sum.inr) =
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
            Relay.vacuum B.LeftCatWire (fun lw => v (.inr (B.embCopyL lw))) *
            Relay.vacuum Y (fun y => v (.inr (B.embInPreCopy y))) *
            Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
            Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := by
      have hiff : ((v ∘ Sum.inr) ∘ Sum.inr = fun _ => false) ↔
          ((fun u => v (.inr (inLinkEquiv B (.inl u)))) = fun _ => false) ∧
          ((fun lw => v (.inr (B.embCopyL lw))) = fun _ => false) ∧
          ((fun y => v (.inr (B.embInPreCopy y))) = fun _ => false) ∧
          ((fun pr : B.ProbeIdx × Fin 4 => v (.inr (B.embProbe pr.1 pr.2))) = fun _ => false) ∧
          ((fun u : Y ⊕ Y => v (.inr (.inr (.inr (.inr (.inr u)))))) = fun _ => false) := by
        constructor
        · intro h
          refine ⟨funext fun u => ?_, funext fun lw => ?_, funext fun y => ?_,
              funext fun pr => ?_, funext fun u => ?_⟩
          · rcases u with y | (y | y) <;> exact congrFun h _
          · exact congrFun h (.inl lw)
          · exact congrFun h (.inr (.inl (.inr y)))
          · exact congrFun h (.inr (.inr (.inl pr)))
          · exact congrFun h (.inr (.inr (.inr u)))
        · rintro ⟨h1, h2, h3, h4, h5⟩
          funext a
          rcases a with lw | (((y | (y | y)) | y) | (pr | u))
          · exact congrFun h2 lw
          · exact congrFun h1 (.inl y)
          · exact congrFun h1 (.inr (.inl y))
          · exact congrFun h1 (.inr (.inr y))
          · exact congrFun h3 y
          · exact congrFun h4 pr
          · exact congrFun h5 u
      simp only [Relay.vacuum, basis]
      by_cases h : (v ∘ Sum.inr) ∘ Sum.inr = fun _ => false
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hiff.mp h
        simp [h, h1, h2, h3, h4, h5]
      · rw [ite_eq_right h]
        by_cases h1 : (fun u => v (.inr (inLinkEquiv B (.inl u)))) = fun _ => false
        · by_cases h2 : (fun lw => v (.inr (B.embCopyL lw))) = fun _ => false
          · by_cases h3 : (fun y => v (.inr (B.embInPreCopy y))) = fun _ => false
            · by_cases h4 : (fun pr : B.ProbeIdx × Fin 4 => v (.inr (B.embProbe pr.1 pr.2))) = fun _ => false
              · have h5 : (fun u : Y ⊕ Y => v (.inr (.inr (.inr (.inr (.inr u)))))) ≠ fun _ => false :=
                  fun h5 => h (hiff.mpr ⟨h1, h2, h3, h4, h5⟩)
                simp [h5]
              · simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
    have hL0 :
        (∏ a₁ : B.I0, resourceKet Pairing.RoundLayout.codedFactoryAmplitude (B.catArity (.inl a₁))
          (fun w => ((v ∘ Sum.inr) ∘ Sum.inl) ⟨.inl a₁, w⟩)) =
        ∏ i : B.I0, siteInitKet (B.k0 i) (fun w => v (.inr (.inl ⟨.inl i, w⟩))) := rfl
    have hR0 :
        (∏ a₂ : B.I1, resourceKet Pairing.RoundLayout.codedFactoryAmplitude (B.catArity (.inr a₂))
          (fun w => ((v ∘ Sum.inr) ∘ Sum.inl) ⟨.inr a₂, w⟩)) =
        ∏ j : B.I1, siteInitKet (B.k1 j) (fun w => v (.inr (.inl ⟨.inr j, w⟩))) := rfl
    rw [hvac_aux, hL0, hR0]
    ring
  -- Step 1: `cPre1LY`
  have hstep1 :
      run (cPre1LY B) initZ = fun v =>
        basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteAfterUBellL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v := by
    funext v
    rw [cPre1LY, liftProgram_run_slice]
    have hsc :
        Spectator.slice (relabel (liftYEquiv B (leftSitesEquiv B)).symm initZ)
            (v ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr) =
          (basis z (v ∘ Sum.inl) *
            Relay.vacuum (Y ⊕ (Y ⊕ Y)) (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
            copyVac v * inPreCopyVac v * tailVac v) •
          familyKet (fun i : B.I0 => ChoiBits (B.k0 i + 1)) (fun i => siteInitKet (B.k0 i)) := by
      funext ls
      simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, familyKet]
      rw [hinitZ_eq]
      change basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteInitKet (B.k0 i) (fun w => ls ⟨i, w⟩)) *
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v = _
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply, familyProgram_run_ket]
    simp only [Pi.smul_apply, smul_eq_mul, familyKet]
    change _ * (∏ i : B.I0, siteAfterUBellL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) = _
    ring
  -- Step 2: `cPre3LinkY`
  have hstep2 :
      run (cPre3LinkY B) (run (cPre1LY B) initZ) = fun v =>
        basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteAfterUBellL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v := by
    funext v
    rw [cPre3LinkY, liftProgram_run_slice]
    have hsc :
        Spectator.slice (relabel (liftYEquiv B (inLinkEquiv B)).symm (run (cPre1LY B) initZ))
            (v ∘ liftYEquiv B (inLinkEquiv B) ∘ Sum.inr) =
          (basis z (v ∘ Sum.inl) *
            (∏ i : B.I0, siteAfterUBellL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
            copyVac v * inPreCopyVac v * tailVac v) •
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) := by
      funext lk
      simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, hstep1]
      change basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteAfterUBellL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          Relay.vacuum (Y ⊕ (Y ⊕ Y)) lk * copyVac v * inPreCopyVac v * tailVac v = _
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    change _ * linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) = _
    ring
  -- Step 3a: `pairBeforeScatterL`
  have hstep3a :
      run (pairBeforeScatterL B) (run (cPre3LinkY B) (run (cPre1LY B) initZ)) = fun v =>
        basis z (v ∘ Sum.inl) *
          (∏ i : B.I0, siteAfterShiftL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v := by
    funext v
    rw [pairBeforeScatterL, liftProgram_run_slice, run_singleton, Scatter.layer_act]
    simp only [Spectator.slice, relabel, hstep2]
    let v' : Y ⊕ B.PairCore → Bool :=
      Sum.elim (Scatter.copyWord (fun ir : LeftPortInWire B => some (B.var0 ir.1 ir.2))
        (v ∘ leftPortInEquiv B ∘ Sum.inl)) (v ∘ leftPortInEquiv B ∘ Sum.inr) ∘ (leftPortInEquiv B).symm
    have hv'_y : v' ∘ Sum.inl = v ∘ Sum.inl := rfl
    have hv'_rest :
        linkKet (fun u => v' (.inr (inLinkEquiv B (.inl u)))) =
          linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) ∧
        copyVac v' = copyVac v ∧ inPreCopyVac v' = inPreCopyVac v ∧ tailVac v' = tailVac v := by
      refine ⟨congrArg linkKet (funext fun u => by rcases u with y | (y | y) <;> rfl),
        rfl, rfl, rfl⟩
    change basis z (v' ∘ Sum.inl) *
        (∏ i : B.I0, siteAfterUBellL i (fun w => v' (.inr (.inl ⟨.inl i, w⟩)))) *
        linkKet (fun u => v' (.inr (inLinkEquiv B (.inl u)))) *
        copyVac v' * inPreCopyVac v' * tailVac v' = _
    rw [hv'_y, hv'_rest.1, hv'_rest.2.1, hv'_rest.2.2.1, hv'_rest.2.2.2]
    by_cases hv : v ∘ Sum.inl = z
    · simp only [basis, hv, ite_true, one_mul]
      congr 4
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [siteAfterShiftL]
      apply congrArg (siteAfterUBellL i)
      funext q
      rcases q with (r | r) | ⟨m, p⟩
      · have hflip : flipWord (x ∘ B.var0 i) (aIn ∘ B.var0 i) r = z (B.var0 i r) := by
          simp only [flipWord, Function.comp_apply, x]
          cases z (B.var0 i r) <;> cases aIn (B.var0 i r) <;> rfl
        have hvz : v (.inl (B.var0 i r)) = z (B.var0 i r) := congrFun hv (B.var0 i r)
        change xor (v (.inr (B.embPortInL i r))) (v (.inl (B.var0 i r))) =
          xor (v (.inr (B.embPortInL i r))) (flipWord (x ∘ B.var0 i) (aIn ∘ B.var0 i) r)
        rw [hvz, hflip]
      · rfl
      · rfl
    · simp [basis, hv]
  -- Step 3b: `beforePortOutHLY`
  have hstep3b :
      run (beforePortOutHLY B) (run (pairBeforeScatterL B) (run (cPre3LinkY B) (run (cPre1LY B) initZ))) =
        fun v =>
          basis z (v ∘ Sum.inl) *
            (∏ i : B.I0, siteAfterPortOutL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
            linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
            copyVac v * inPreCopyVac v * tailVac v := by
    rw [← run_pairBeforePortOutHL_eq]
    funext v
    rw [pairBeforePortOutHL, liftProgram_run_slice]
    have hsc :
        Spectator.slice (relabel (liftYEquiv B (pairCoreEquiv B)).symm
            (run (pairBeforeScatterL B) (run (cPre3LinkY B) (run (cPre1LY B) initZ))))
            (v ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr) =
          (basis z (v ∘ Sum.inl) *
            linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
            copyVac v * inPreCopyVac v *
            Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
            Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) •
          familyKet (fun c : B.CatIdx => ChoiBits (B.catArity c)) (fun c =>
            match c with
            | .inl i => siteAfterShiftL i
            | .inr j => siteInitKet (B.k1 j)) := by
      funext pc
      simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, familyKet, hstep3a,
        Fintype.prod_sum_type, tailVac, rightSitesInit]
      let PL : ℂ := ∏ i : B.I0, siteAfterShiftL i (fun w => pc ⟨.inl i, w⟩)
      let PR : ℂ := ∏ j : B.I1, siteInitKet (B.k1 j) (fun w => pc ⟨.inr j, w⟩)
      change basis z (v ∘ Sum.inl) * PL *
          linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v *
          (PR *
            Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
            Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) =
        (basis z (v ∘ Sum.inl) *
          linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v *
          Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
          Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) * (PL * PR)
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply, familyProgram_run_ket]
    simp only [Pi.smul_apply, smul_eq_mul, familyKet, Fintype.prod_sum_type, tailVac, rightSitesInit]
    let PL' : ℂ := ∏ i : B.I0, siteAfterPortOutL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))
    let PR' : ℂ := ∏ j : B.I1, siteInitKet (B.k1 j) (fun w => v (.inr (.inl ⟨.inr j, w⟩)))
    change (basis z (v ∘ Sum.inl) *
        linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
        copyVac v * inPreCopyVac v *
        Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
        Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) * (PL' * PR') =
      basis z (v ∘ Sum.inl) * PL' *
        linkKet (fun u => v (.inr (inLinkEquiv B (.inl u)))) *
        copyVac v * inPreCopyVac v *
        (PR' *
          Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => v (.inr (B.embProbe pr.1 pr.2))) *
          Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))))
    ring
  -- Step 3c: `pairBeforeBellL` (= end of `before3Run`)
  have hstep3 :
      before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)) = fun v =>
        linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
            (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) *
          (∏ i : B.I0, siteAfterPortOutL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          copyVac v * inPreCopyVac v * tailVac v := by
    unfold before3Run
    funext v
    rw [pairBeforeBellL, liftProgram_run_slice]
    let eB := inBellEquiv B
    let pp : Y ⊕ Y → Bool := Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y)))
    have hsc :
        Spectator.slice (relabel eB.symm
            (run (beforePortOutHLY B) (run (pairBeforeScatterL B) (run (cPre3LinkY B) (run (cPre1LY B) initZ)))))
            (v ∘ eB ∘ Sum.inr) =
          ((∏ i : B.I0, siteAfterPortOutL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
            copyVac v * inPreCopyVac v * tailVac v) •
          Spectator.slice linkInit pp := by
      funext ab
      simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, hstep3b, linkInit, tensor]
      have h1 : (Sum.elim ab pp ∘ (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm) ∘ Sum.inl = ab ∘ Sum.inl := rfl
      have h2 : (Sum.elim ab pp ∘ (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm) ∘ Sum.inr =
          Sum.elim (ab ∘ Sum.inr) pp := by
        funext u; rcases u with y | (y | y) <;> rfl
      rw [h1, h2]
      have hlk : (fun u => (Sum.elim ab (v ∘ eB ∘ Sum.inr) ∘ eB.symm) (.inr (inLinkEquiv B (.inl u)))) =
          Sum.elim (ab ∘ Sum.inr) pp := by
        funext u; rcases u with y | (y | y) <;> rfl
      change basis z (ab ∘ Sum.inl) *
          (∏ i : B.I0, siteAfterPortOutL i (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) *
          linkKet (fun u => (Sum.elim ab (v ∘ eB ∘ Sum.inr) ∘ eB.symm) (.inr (inLinkEquiv B (.inl u)))) *
          copyVac v * inPreCopyVac v * tailVac v = _
      rw [hlk]
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbell : run (bellMeasure Y) (Spectator.slice linkInit pp) (v ∘ eB ∘ Sum.inl) =
        linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y)))) pp) := by
      have hab : v ∘ eB ∘ Sum.inl = Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))) := by
        funext u; cases u <;> rfl
      rw [hab]
      simpa [linkAfterBell] using (parallel_nil_run_left_eval (bellMeasure Y) linkInit
        (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y)))) pp)).symm
    rw [hbell]
    ring
  -- Step 4: `cPre2Y ∘ diagQALF`
  let leftSiteFactor (v : Y ⊕ B.PairCore → Bool) : ℂ :=
    (∏ i : B.I0,
        siteScalar (B.k0 i) (aIn ∘ B.var0 i)
          (fun r => v (.inr (B.embPortInL i r)))
          (fun r => v (.inr (B.embPortOutL i r)))
          (fun _ _ => false)
          (fun m u => v (.inr (B.embCatL i m u)))) *
      Slots.phase B.c0 *
      Slots.phase (Bank.eval B.st0.bank x) *
      charY (fun y => Bank.eval (B.zCatL y) (v ∘ Sum.inr)) x *
      charY (fun y => Bank.eval (portOutLSum B y) (v ∘ Sum.inr)) x
  have hstep4a :
      run (cPre2CatL B) (diagOp (diagQALF B aIn) (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))) =
        fun v =>
          leftSiteFactor v *
            linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
              (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) *
            copyVac v * inPreCopyVac v * tailVac v := by
    funext v
    rw [cPre2CatL, liftProgram_run_slice]
    have hsc :
        Spectator.slice (relabel (liftYEquiv B (leftSitesEquiv B)).symm
            (diagOp (diagQALF B aIn) (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))))
            (v ∘ liftYEquiv B (leftSitesEquiv B) ∘ Sum.inr) =
          (linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
              (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) *
            copyVac v * inPreCopyVac v * tailVac v) •
          familyKet (fun i : B.I0 => ChoiBits (B.k0 i + 1)) (fun i w =>
            (∏ m : SignResource.Rows (B.k0 i),
              (if (controlWord (B.k0 i + 1) (flipWord (fun r => w (.inl (.inl r))) (aIn ∘ B.var0 i))
                  false false m.val).2 then
                Slots.phase (qA (B.k0 i + 1) (TrackC2.rowOdd m) (fun u => w (.inr (m, posOfFin u))))
              else 1) *
              charY (fun _ => false) (fun u => w (.inr (m, posOfFin u)))) *
            siteAfterPortOutL i w) := by
      funext ls
      simp only [Spectator.slice, relabel, diagOp, Pi.smul_apply, smul_eq_mul, familyKet,
        charY_zero_left, mul_one, hstep3]
      rw [phase_diagQALF, Fintype.prod_sigma]
      simp only [Finset.prod_mul_distrib]
      change (∏ i : B.I0, ∏ m : SignResource.Rows (B.k0 i),
          if (controlWord (B.k0 i + 1) (flipWord (fun r => ls ⟨i, .inl (.inl r)⟩) (aIn ∘ B.var0 i))
              false false m.val).2 then
            Slots.phase (qA (B.k0 i + 1) (TrackC2.rowOdd m) (fun u => ls ⟨i, .inr (m, posOfFin u)⟩))
          else 1) *
        (linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
            (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) *
          (∏ i : B.I0, siteAfterPortOutL i (fun w => ls ⟨i, w⟩)) *
          copyVac v * inPreCopyVac v * tailVac v) = _
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply, familyProgram_run_ket]
    simp only [Pi.smul_apply, smul_eq_mul, familyKet]
    have hprod :
        (∏ i : B.I0,
          run (siteRowProg (B.k0 i) fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m))
            (fun w =>
              (∏ m : SignResource.Rows (B.k0 i),
                (if (controlWord (B.k0 i + 1) (flipWord (fun r => w (.inl (.inl r))) (aIn ∘ B.var0 i))
                    false false m.val).2 then
                  Slots.phase (qA (B.k0 i + 1) (TrackC2.rowOdd m) (fun u => w (.inr (m, posOfFin u))))
                else 1) *
                charY (fun _ => false) (fun u => w (.inr (m, posOfFin u)))) *
              siteAfterPortOutL i w)
            (fun w => v (.inr (.inl ⟨.inl i, w⟩)))) = leftSiteFactor v := by
      have hsite (i : B.I0) :=
        site_contract_ubell_first_phys (B.k0 i) (x ∘ B.var0 i) (aIn ∘ B.var0 i)
          (fun _ _ => false) (fun w => v (.inr (.inl ⟨.inl i, w⟩)))
      have hsite' (i : B.I0) :
          run (siteRowProg (B.k0 i) fun m => cKappa (B.k0 i + 1) (TrackC2.rowOdd m))
            (fun w =>
              (∏ m : SignResource.Rows (B.k0 i),
                (if (controlWord (B.k0 i + 1) (flipWord (fun r => w (.inl (.inl r))) (aIn ∘ B.var0 i))
                    false false m.val).2 then
                  Slots.phase (qA (B.k0 i + 1) (TrackC2.rowOdd m) (fun u => w (.inr (m, posOfFin u))))
                else 1) *
                charY (fun _ => false) (fun u => w (.inr (m, posOfFin u)))) *
              siteAfterPortOutL i w)
            (fun w => v (.inr (.inl ⟨.inl i, w⟩))) =
          siteScalar (B.k0 i) (aIn ∘ B.var0 i)
              (fun r => v (.inr (B.embPortInL i r)))
              (fun r => v (.inr (B.embPortOutL i r)))
              (fun _ _ => false)
              (fun m u => v (.inr (B.embCatL i m u))) *
            Slots.phase ((List.ofFn (x ∘ B.var0 i)).all id) *
            wordLiveReadSign (B.k0 i) (x ∘ B.var0 i)
              (fun m => q0 (B.k0 i + 1) (fun u => v (.inr (B.embCatL i m u)))) *
            charY (fun r => v (.inr (B.embPortOutL i r))) (x ∘ B.var0 i) := by
        simpa only [lin_zero, Bool.xor_false, siteAfterPortOutL, siteAfterShiftL, siteAfterUBellL,
          PairBlock.embPortInL, PairBlock.embPortOutL, PairBlock.embCatL] using hsite i
      simp_rw [hsite', Finset.prod_mul_distrib]
      have hwl :
          (∏ i : B.I0, wordLiveReadSign (B.k0 i) (x ∘ B.var0 i)
              (fun m => q0 (B.k0 i + 1) (fun u => v (.inr (B.embCatL i m u))))) =
            charY (fun y => Bank.eval (B.zCatL y) (v ∘ Sum.inr)) x :=
        prod_wordLiveReadSign_eq_charY_zCatL B (v ∘ Sum.inr) x
      have hpo :
          (∏ i : B.I0, charY (fun r => v (.inr (B.embPortOutL i r))) (x ∘ B.var0 i)) =
            charY (fun y => Bank.eval (portOutLSum B y) (v ∘ Sum.inr)) x :=
        prod_portOutL_charY B (v ∘ Sum.inr) x
      rw [prod_p0_phase B x, hwl, hpo]
      dsimp only [leftSiteFactor]
      ring
    exact (congrArg (_ * ·) hprod).trans (by ring)
  have hstep4 :
      run (cPre2Y B) (diagOp (diagQALF B aIn) (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))) =
        fun v =>
          if hCopyCond B (v ∘ Sum.inr) then
            leftSiteFactor v *
              linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
                (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) *
              inPreCopyVac v * tailVac v
          else 0 := by
    rw [run_cPre2Y_eq]
    funext v
    rw [run_cPre2CopyL_eval, hstep4a]
    let vMod : Y ⊕ B.PairCore → Bool := fun w => match w with
      | .inr (.inr (.inl lw)) => xor (v (.inr (B.embCopyL lw))) (v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)))
      | _ => v w
    have hiff : (fun lw : B.LeftCatWire =>
        xor (v (.inr (B.embCopyL lw))) (v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)))) = (fun _ => false) ↔
        hCopyCond B (v ∘ Sum.inr) := by
      constructor
      · intro h lw; have hlw := congrFun h lw
        cases h1 : v (.inr (B.embCopyL lw)) <;> cases h2 : v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)) <;>
          simp_all
      · intro h; funext lw
        have hlw : v (.inr (B.embCopyL lw)) = v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)) := h lw
        simp [hlw]
    have hcopy : copyVac vMod = if hCopyCond B (v ∘ Sum.inr) then 1 else 0 := by
      have harg : (fun lw : B.LeftCatWire => vMod (.inr (B.embCopyL lw))) =
          fun lw => xor (v (.inr (B.embCopyL lw))) (v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2))) := rfl
      dsimp only [copyVac]
      rw [harg]
      simp only [Relay.vacuum, basis]
      by_cases hc : hCopyCond B (v ∘ Sum.inr)
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    have hlhs_l : leftSiteFactor vMod = leftSiteFactor v := by
      have hz : (fun y => Bank.eval (B.zCatL y) (vMod ∘ Sum.inr)) = (fun y => Bank.eval (B.zCatL y) (v ∘ Sum.inr)) := by
        funext y
        simp only [PairBlock.zCatL, eval_sum_map]
        generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; split_ifs
          · simp only [eval_polyQ0, Bank.eval_lit]; rfl
          · rfl
      have hpo : (fun y => Bank.eval (portOutLSum B y) (vMod ∘ Sum.inr)) = (fun y => Bank.eval (portOutLSum B y) (v ∘ Sum.inr)) := by
        funext y
        simp only [portOutLSum, eval_sum_map]
        generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; split_ifs
          · simp only [Bank.eval_lit]; rfl
          · rfl
      dsimp only [leftSiteFactor]
      rw [hz, hpo]
      rfl
    have hlink_vMod :
        linkAfterBell (Sum.elim (Sum.elim (vMod ∘ Sum.inl) (fun y => vMod (.inr (B.embInPort y))))
          (Sum.elim (fun y => vMod (.inr (B.embInPre y))) (fun y => vMod (.inr (B.embInPost y))))) =
        linkAfterBell (Sum.elim (Sum.elim (v ∘ Sum.inl) (fun y => v (.inr (B.embInPort y))))
          (Sum.elim (fun y => v (.inr (B.embInPre y))) (fun y => v (.inr (B.embInPost y))))) := rfl
    have hinPre_vMod : inPreCopyVac vMod = inPreCopyVac v := rfl
    have htail_vMod : tailVac vMod = tailVac v := rfl
    change leftSiteFactor vMod *
        linkAfterBell (Sum.elim (Sum.elim (vMod ∘ Sum.inl) (fun y => vMod (.inr (B.embInPort y))))
          (Sum.elim (fun y => vMod (.inr (B.embInPre y))) (fun y => vMod (.inr (B.embInPost y))))) *
        copyVac vMod * inPreCopyVac vMod * tailVac vMod = _
    rw [hcopy, hlhs_l, hlink_vMod, hinPre_vMod, htail_vMod]
    by_cases hc : hCopyCond B (v ∘ Sum.inr)
    · rw [ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc]; ring
  -- Step 5: `cPre3CopyY ∘ diagZInPreF` evaluated at `Sum.elim β₀ c`
  change run (cPre3CopyY B) (diagOp (diagZInPreF B bIn)
      (run (cPre2Y B) (diagOp (diagQALF B aIn)
        (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))))) (Sum.elim β₀ c) = _
  rw [cPre3CopyY, liftProgram_run_slice]
  let v₀ : Y ⊕ B.PairCore → Bool := Sum.elim β₀ c
  have hsc5 :
      Spectator.slice (relabel (liftYEquiv B (inPrePairEquiv B)).symm
          (diagOp (diagZInPreF B bIn)
            (run (cPre2Y B) (diagOp (diagQALF B aIn)
              (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))))))
          (v₀ ∘ liftYEquiv B (inPrePairEquiv B) ∘ Sum.inr) =
        (if hCopyCond B c then leftSiteFactor v₀ * tailVac v₀ else 0) •
        tensor (fun q => Slots.phase (bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) q) *
            linkAfterBell (Sum.elim (Sum.elim β₀ α₀) (Sum.elim q y_mid)))
          (Relay.vacuum Y) := by
    funext ab
    let vAb : Y ⊕ B.PairCore → Bool :=
      Sum.elim ab (v₀ ∘ liftYEquiv B (inPrePairEquiv B) ∘ Sum.inr) ∘ (liftYEquiv B (inPrePairEquiv B)).symm
    have hvAb_copy : hCopyCond B (vAb ∘ Sum.inr) ↔ hCopyCond B c := Iff.rfl
    have hvAb_l : leftSiteFactor vAb = leftSiteFactor v₀ := by
      have hz : (fun y => Bank.eval (B.zCatL y) (vAb ∘ Sum.inr)) = (fun y => Bank.eval (B.zCatL y) c) := by
        funext y
        simp only [PairBlock.zCatL, eval_sum_map]
        generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; split_ifs
          · simp only [eval_polyQ0, Bank.eval_lit]; rfl
          · rfl
      have hpo : (fun y => Bank.eval (portOutLSum B y) (vAb ∘ Sum.inr)) = dOutL := by
        funext y
        simp only [portOutLSum, eval_sum_map, dOutL]
        generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; split_ifs
          · simp only [Bank.eval_lit]; rfl
          · rfl
      dsimp only [leftSiteFactor]
      rw [hz, hpo]
      rfl
    have hvAb_z : Slots.phase (diagZInPreF B bIn vAb) =
        Slots.phase (bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) (ab ∘ Sum.inl)) := by
      rw [phase_diagZInPreF, phase_bitDot, charY]
      apply Finset.prod_congr rfl
      intro w _
      have hv_split : vAb = Sum.elim β₀ (vAb ∘ Sum.inr) := by funext j; cases j <;> rfl
      conv_lhs => rw [hv_split]
      rw [eval_pairBCancel_eq]
      have hpo_w : Bank.eval (portOutLSum B w) (vAb ∘ Sum.inr) = dOutL w := by
        simp only [portOutLSum, eval_sum_map, dOutL]
        generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; split_ifs
          · simp only [Bank.eval_lit]; rfl
          · rfl
      rw [hpo_w]
      rfl
    change Slots.phase (diagZInPreF B bIn vAb) *
        run (cPre2Y B) (diagOp (diagQALF B aIn)
          (before3Run B (run (cPre3LinkY B) (run (cPre1LY B) initZ)))) vAb = _
    rw [hvAb_z, hstep4]
    simp only [hvAb_copy, hvAb_l, Pi.smul_apply, smul_eq_mul, tensor]
    by_cases hc : hCopyCond B c
    · rw [ite_eq_left hc, ite_eq_left hc]
      change _ * (leftSiteFactor v₀ *
          linkAfterBell (Sum.elim (Sum.elim β₀ α₀) (Sum.elim (ab ∘ Sum.inl) y_mid)) *
          Relay.vacuum Y (ab ∘ Sum.inr) * tailVac v₀) = _
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, zero_mul]
  rw [hsc5, ← linearRun_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul]
  have hv₀_inl : v₀ ∘ liftYEquiv B (inPrePairEquiv B) ∘ Sum.inl = Sum.elim e₀ (fun y => c (B.embInPreCopy y)) := by
    funext u; cases u <;> rfl
  rw [hv₀_inl, cnotCopy_after_vacuum_eval]
  have hinPre_iff : ((fun y => c (B.embInPreCopy y)) = e₀) ↔ hInPreCond B c := by
    constructor
    · intro h y; exact congrFun h y
    · intro h; funext y; exact h y
  have htail_eq :
      tailVac v₀ =
        if hAuxTailZero B c then rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩)) else 0 := by
    change rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩)) *
        Relay.vacuum (B.ProbeIdx × Fin 4) (fun pr => c (B.embProbe pr.1 pr.2)) *
        Relay.vacuum (Y ⊕ Y) (fun u => c (.inr (.inr (.inr (.inr u))))) = _
    have hp_iff : ((fun pr : B.ProbeIdx × Fin 4 => c (B.embProbe pr.1 pr.2)) = fun _ => false) ↔
        ∀ p q, c (B.embProbe p q) = false := by
      constructor
      · intro h p q; exact congrFun h (p, q)
      · intro h; funext ⟨p, q⟩; exact h p q
    have ho_iff : ((fun u : Y ⊕ Y => c (.inr (.inr (.inr (.inr u))))) = fun _ => false) ↔
        (∀ y, c (B.embOutPort y) = false) ∧ (∀ y, c (B.embOutPost y) = false) := by
      constructor
      · intro h; exact ⟨fun y => congrFun h (.inl y), fun y => congrFun h (.inr y)⟩
      · rintro ⟨h1, h2⟩; funext u; cases u with | inl y => exact h1 y | inr y => exact h2 y
    simp only [Relay.vacuum, basis]
    by_cases h1 : ∀ p q, c (B.embProbe p q) = false
    · by_cases h2 : (∀ y, c (B.embOutPort y) = false) ∧ (∀ y, c (B.embOutPost y) = false)
      · have h3 : hAuxTailZero B c := ⟨h1, h2.1, h2.2⟩
        rw [ite_eq_left (hp_iff.mpr h1), ite_eq_left (ho_iff.mpr h2), ite_eq_left h3, mul_one, mul_one]
      · have h3 : ¬hAuxTailZero B c := fun h => h2 ⟨h.2.1, h.2.2⟩
        rw [ite_eq_right (mt ho_iff.mp h2), ite_eq_right h3, mul_zero]
    · have h3 : ¬hAuxTailZero B c := fun h => h1 h.1
      rw [ite_eq_right (mt hp_iff.mp h1), ite_eq_right h3, mul_zero, zero_mul]
  have herase_eq :
      run [allHLayer Y]
          (fun q => Slots.phase (bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) q) *
            linkAfterBell (Sum.elim (Sum.elim β₀ α₀) (Sum.elim q y_mid))) e₀ =
        linkAfterErase (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_mid)) := by
    dsimp only [linkAfterErase, linkAfterDiag]
    rw [parallel_nil_run_right_eval, parallel_nil_run_left_eval]
    rfl
  rw [htail_eq, herase_eq]
  by_cases h1 : hCopyCond B c
  · by_cases h2 : hInPreCond B c
    · by_cases h3 : hAuxTailZero B c
      · rw [ite_eq_left h1, ite_eq_left h3, ite_eq_left (hinPre_iff.mpr h2), ite_eq_left ⟨h1, h2, h3⟩]
        simp only [leftSiteFactor, v₀, dOutL, Sum.elim_inr, Sum.elim_comp_inr]
        ring
      · rw [ite_eq_left h1, ite_eq_right h3, mul_zero, zero_mul, ite_eq_right (fun h => h3 h.2.2)]
    · rw [ite_eq_right (mt hinPre_iff.mp h2), mul_zero, ite_eq_right (fun h => h2 h.2.1)]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]

/-- **Step C**: Exact left-half contraction on Pauli-framed input `pauliXZ aIn bIn ψ`. -/
private theorem pair_left_half_contract (ψ : Ket Y) (aIn bIn β₀ : Y → Bool) (c : B.PairCore → Bool) :
    leftStageKet B aIn bIn (pauliXZ aIn bIn ψ) (Sum.elim β₀ c) =
      if hCopyCond B c ∧ hInPreCond B c ∧ hAuxTailZero B c then
        leftScalar B aIn bIn β₀ c *
          pauliXZ (aMidFn B aIn c) (bMidFn B aIn c)
            (CliffordChain.action B.st0.toCliffordStep ψ) (fun y => c (B.embInPost y)) *
          rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩))
      else 0 := by
  let α₀ : Y → Bool := fun y => c (B.embInPort y)
  let e₀ : Y → Bool := fun y => c (B.embInPre y)
  let y_mid : Y → Bool := fun y => c (B.embInPost y)
  let dOutL : Y → Bool := fun y => Bank.eval (portOutLSum B y) c
  let zL : Y → Bool := fun y => Bank.eval (B.zCatL y) c
  let fCancel : (Y → Bool) → Bool := fun q => bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) q
  let linkOp (φ : Ket Y) : Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y)) :=
    run (parallel ([] : Program (Y ⊕ Y)) (parallel [allHLayer Y] ([] : Program Y)))
      (diagOnPre fCancel
        (run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y)))
          (relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
            (tensor φ (run (prepLink B.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y))))))))
  have hlinkOp_smul (sc : ℂ) (φ : Ket Y) : linkOp (sc • φ) = sc • linkOp φ := by
    dsimp only [linkOp]
    rw [tensor_smul_left_k, relabel_smul_k, ← linearRun_apply (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))),
      map_smul, linearRun_apply, diagOnPre_smul_k, ← linearRun_apply, map_smul, linearRun_apply]
  have hlinkOp_sum (s : Finset (Y → Bool)) (g : (Y → Bool) → Ket Y) :
      linkOp (∑ z ∈ s, g z) = ∑ z ∈ s, linkOp (g z) := by
    dsimp only [linkOp]
    rw [tensor_sum_left_k, relabel_sum_k, ← linearRun_apply (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))),
      map_sum, diagOnPre_sum_k, ← linearRun_apply, map_sum]
    simp only [linearRun_apply]
  have hleft_smul (sc : ℂ) (φ : Ket Y) : leftStageKet B aIn bIn (sc • φ) = sc • leftStageKet B aIn bIn φ := by
    unfold leftStageKet
    rw [tensor_smul_left_k, ← linearRun_apply (cPre1LY B), map_smul, linearRun_apply,
      ← linearRun_apply (cPre3LinkY B), map_smul, linearRun_apply, before3Run_smul,
      diagOp_smul_k, ← linearRun_apply (cPre2Y B), map_smul, linearRun_apply,
      diagOp_smul_k, ← linearRun_apply (cPre3CopyY B), map_smul, linearRun_apply]
  have hleft_sum (s : Finset (Y → Bool)) (g : (Y → Bool) → Ket Y) :
      leftStageKet B aIn bIn (∑ z ∈ s, g z) = ∑ z ∈ s, leftStageKet B aIn bIn (g z) := by
    unfold leftStageKet
    rw [tensor_sum_left_k, ← linearRun_apply (cPre1LY B), map_sum,
      ← linearRun_apply (cPre3LinkY B), map_sum]
    simp only [linearRun_apply]
    rw [before3Run_sum, diagOp_sum_k, ← linearRun_apply (cPre2Y B), map_sum]
    simp only [linearRun_apply]
    rw [diagOp_sum_k, ← linearRun_apply (cPre3CopyY B), map_sum]
    simp only [linearRun_apply]
  have hspan : leftStageKet B aIn bIn (pauliXZ aIn bIn ψ) (Sum.elim β₀ c) =
      ∑ z : Y → Bool, pauliXZ aIn bIn ψ z * leftStageKet B aIn bIn (basis z) (Sum.elim β₀ c) := by
    conv_lhs => rw [ket_eq_sum_basis_k (pauliXZ aIn bIn ψ), hleft_sum]
    simp only [Finset.sum_apply, hleft_smul, Pi.smul_apply, smul_eq_mul]
  rw [hspan]
  by_cases hcond : hCopyCond B c ∧ hInPreCond B c ∧ hAuxTailZero B c
  · rw [ite_eq_left hcond]
    let Φ : Ket Y := fun z =>
      pauliXZ aIn bIn ψ z *
        Slots.phase (Bank.eval B.st0.bank (fun y => xor (z y) (aIn y))) *
        charY zL (fun y => xor (z y) (aIn y)) *
        charY dOutL (fun y => xor (z y) (aIn y))
    have hsum_eq :
        (∑ z : Y → Bool, pauliXZ aIn bIn ψ z * leftStageKet B aIn bIn (basis z) (Sum.elim β₀ c)) =
          ((∏ i : B.I0,
              siteScalar (B.k0 i) (aIn ∘ B.var0 i)
                (fun r => c (B.embPortInL i r))
                (fun r => c (B.embPortOutL i r))
                (fun _ _ => false)
                (fun m u => c (B.embCatL i m u))) *
            Slots.phase B.c0) *
          linkOp Φ (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_mid)) *
          rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩)) := by
      have hΦ_link : linkOp Φ = ∑ z : Y → Bool, Φ z • linkOp (basis z) := by
        conv_lhs => rw [ket_eq_sum_basis_k Φ, hlinkOp_sum]
        exact Finset.sum_congr rfl fun z _ => hlinkOp_smul (Φ z) (basis z)
      rw [hΦ_link]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      rw [left_basis_contract B aIn bIn z β₀ c, ite_eq_left hcond]
      dsimp only [Φ, linkOp, fCancel, α₀, e₀, y_mid, dOutL, zL]
      ring
    rw [hsum_eq]
    have hhop := clifford_hop_exact B.st0.boundary fCancel Φ α₀ β₀ e₀ y_mid
    rw [show linkOp Φ (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_mid)) = _ from hhop]
    have hΦ_eq :
        Φ = (charY dOutL aIn * charY zL aIn) •
          pauliXZ aIn (fun w => xor (xor (bIn w) (dOutL w)) (zL w))
            (NativeBank.action B.st0.bank ψ) := by
      funext z
      simp only [Φ, pauliXZ, NativeBank.action, Pi.smul_apply, smul_eq_mul,
        charY_xor_right, charY_xor_left]
      ring
    rw [hΦ_eq, pauliXZ_smul_k, diagOp_smul_k, ← linearRun_apply, map_smul, linearRun_apply,
      Pi.smul_apply, smul_eq_mul]
    have hdiag_pauli (χ : Ket Y) :
        diagOp fCancel χ = pauliXZ (fun _ => false) (fun w => xor (xor (bIn w) (β₀ w)) (dOutL w)) χ := by
      funext q
      simp only [diagOp, fCancel, pauliXZ, phase_bitDot, Bool.xor_false]
    rw [pauliXZ_comp, diagOp_smul_k, ← linearRun_apply, map_smul, linearRun_apply,
      Pi.smul_apply, smul_eq_mul, hdiag_pauli, pauliXZ_comp, charY_zero_right, one_smul]
    have hX_simp :
        (fun y => xor false (xor (α₀ y) (aIn y))) = (fun w => xor (aIn w) (α₀ w)) := by
      funext w; simp [Bool.xor_comm]
    have hZ_simp :
        (fun y => xor (xor (xor (bIn y) (β₀ y)) (dOutL y))
          (xor (xor (β₀ y) (e₀ y)) (xor (xor (bIn y) (dOutL y)) (zL y)))) =
        (fun w => xor (zL w) (e₀ w)) := by
      funext w
      cases bIn w <;> cases β₀ w <;> cases dOutL w <;> cases e₀ w <;> cases zL w <;> rfl
    rw [hX_simp, hZ_simp, B.st0.table.conj]
    simp only [Pi.smul_apply, smul_eq_mul]
    change _ = leftScalar B aIn bIn β₀ c *
      pauliXZ (aMidFn B aIn c) (bMidFn B aIn c)
        (run B.st0.boundary (NativeBank.action B.st0.bank ψ)) y_mid *
      rightSitesInit B (fun jr => c (.inl ⟨.inr jr.1, jr.2⟩))
    unfold leftScalar aMidFn bMidFn
    dsimp only [α₀, e₀, dOutL, zL]
    ring
  · rw [ite_eq_right hcond]
    apply Finset.sum_eq_zero
    intro z _
    rw [left_basis_contract B aIn bIn z β₀ c, ite_eq_right hcond, mul_zero]

/-! ### 4.9 Step D: Right-half preparation, probe contraction, and `pairBlock_contract` -/

/-- Right-half active wires: `(InPost, (RightSites, OutChoi))`. -/
private abbrev RightHalfCore : Type :=
  Y ⊕ (RightSites B ⊕ (Y ⊕ Y))

/-- Left-half + probe wires fixed during right-half preparation (`before4Run ∘ cPre4Y ∘ cPre1RY`). -/
private abbrev LeftHalfFixed : Type :=
  Y ⊕ (LeftSites B ⊕ (B.LeftCatWire ⊕ ((Y ⊕ Y) ⊕ (Y ⊕ (B.ProbeIdx × Fin 4)))))

private instance rightHalfCoreDecEq : DecidableEq (RightHalfCore B) := Classical.decEq _
private instance leftHalfFixedDecEq : DecidableEq (LeftHalfFixed B) := Classical.decEq _

private def rightHalfEquiv : RightHalfCore B ⊕ LeftHalfFixed B ≃ Y ⊕ B.PairCore where
  toFun
    | .inl (.inl y) => .inr (B.embInPost y)
    | .inl (.inr (.inl ⟨j, q⟩)) => .inr (.inl ⟨.inr j, q⟩)
    | .inl (.inr (.inr oc)) => .inr (.inr (.inr (.inr (.inr oc))))
    | .inr (.inl y) => .inl y
    | .inr (.inr (.inl ⟨i, p⟩)) => .inr (.inl ⟨.inl i, p⟩)
    | .inr (.inr (.inr (.inl lw))) => .inr (.inr (.inl lw))
    | .inr (.inr (.inr (.inr (.inl (.inl y))))) => .inr (B.embInPort y)
    | .inr (.inr (.inr (.inr (.inl (.inr y))))) => .inr (B.embInPre y)
    | .inr (.inr (.inr (.inr (.inr (.inl y))))) => .inr (B.embInPreCopy y)
    | .inr (.inr (.inr (.inr (.inr (.inr pr))))) => .inr (.inr (.inr (.inr (.inl pr))))
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl ⟨.inl i, p⟩) => .inr (.inr (.inl ⟨i, p⟩))
    | .inr (.inl ⟨.inr j, q⟩) => .inl (.inr (.inl ⟨j, q⟩))
    | .inr (.inr (.inl lw)) => .inr (.inr (.inr (.inl lw)))
    | .inr (.inr (.inr (.inl (.inl (.inl y))))) => .inr (.inr (.inr (.inr (.inl (.inl y)))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inl y)))))) => .inr (.inr (.inr (.inr (.inl (.inr y)))))
    | .inr (.inr (.inr (.inl (.inl (.inr (.inr y)))))) => .inl (.inl y)
    | .inr (.inr (.inr (.inl (.inr y)))) => .inr (.inr (.inr (.inr (.inr (.inl y)))))
    | .inr (.inr (.inr (.inr (.inl pr)))) => .inr (.inr (.inr (.inr (.inr (.inr pr)))))
    | .inr (.inr (.inr (.inr (.inr oc)))) => .inl (.inr (.inr oc))
  left_inv := by
    rintro ((y | (⟨j, q⟩ | oc)) | (y | (⟨i, p⟩ | (lw | ((y | y) | (y | pr)))))) <;> rfl
  right_inv := by
    rintro (y | (⟨i | j, p⟩ | (lw | (((y | (y | y)) | y) | (pr | oc))))) <;> rfl

private abbrev hProbesZero (c : B.PairCore → Bool) : Prop :=
  ∀ p q, c (B.embProbe p q) = false

private def rightSiteAfterUBell (j : B.I1) : Ket (ChoiBits (B.k1 j + 1)) :=
  run (siteRowProg (B.k1 j) fun m' => uBell (B.k1 j + 1) (TrackC2.rowOdd m'))
    (siteInitKet (B.k1 j))

private def rightSiteAfterShift (j : B.I1) (z : Y → Bool) : Ket (ChoiBits (B.k1 j + 1)) :=
  fun w => rightSiteAfterUBell B j (shiftPortIn w (z ∘ B.var1 j))

private def rightSiteAfterPortOut (j : B.I1) (z : Y → Bool) : Ket (ChoiBits (B.k1 j + 1)) :=
  run (sitePortOutHProg (B.k1 j)) (rightSiteAfterShift B j z)

private def outAfterBell (z : Y → Bool) : Ket ((Y ⊕ Y) ⊕ Y) :=
  run (parallel (bellMeasure Y) ([] : Program Y))
    (relabel (Equiv.sumAssoc Y Y Y).symm
      (tensor (basis z) (run (prepChoi B.st1.boundary) (Relay.vacuum (Y ⊕ Y)))))

private def midStageKet (aIn bIn : Y → Bool) (φ : Ket Y) : Ket (Y ⊕ B.PairCore) :=
  before4Run B (run (cPre4Y B) (run (cPre1RY B) (leftStageKet B aIn bIn φ)))

/-- Action of `before4Run ∘ cPre4Y ∘ cPre1RY` on any fixed `LeftHalfFixed` slice. -/
private theorem midStage_eval_of_left (Φ : Ket (Y ⊕ B.PairCore)) (lfix : LeftHalfFixed B → Bool)
    (sc : ℂ) (φ_in : Ket Y)
    (hagree : ∀ v : Y ⊕ B.PairCore → Bool, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      Φ v = sc * φ_in (fun y => v (.inr (B.embInPost y))) *
        rightSitesInit B (fun jr => v (.inr (.inl ⟨.inr jr.1, jr.2⟩))) *
        Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) :
    ∀ v : Y ⊕ B.PairCore → Bool, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      before4Run B (run (cPre4Y B) (run (cPre1RY B) Φ)) v =
        sc * ∑ z : Y → Bool,
          φ_in z *
            (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
            outAfterBell B z (Sum.elim
              (Sum.elim (fun y => v (.inr (B.embInPost y))) (fun y => v (.inr (B.embOutPort y))))
              (fun y => v (.inr (B.embOutPost y)))) := by
  let Φ_clean (χ : Ket Y) : Ket (Y ⊕ B.PairCore) := fun v =>
    χ (fun y => v (.inr (B.embInPost y))) *
      rightSitesInit B (fun jr => v (.inr (.inl ⟨.inr jr.1, jr.2⟩))) *
      Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))
  have hclean_agree : ∀ v : Y ⊕ B.PairCore → Bool, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      Φ v = (sc • Φ_clean φ_in) v := by
    intro v hv
    simp only [Φ_clean, Pi.smul_apply, smul_eq_mul, hagree v hv]
    ring
  -- Transport slice agreement across all 5 disjoint-from-`LeftHalfFixed` steps
  have h1 : ∀ v, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      run (cPre1RY B) Φ v = run (cPre1RY B) (sc • Φ_clean φ_in) v :=
    liftProgram_congr_slice (liftYEquiv B (rightSitesEquiv B)) (rightHalfEquiv B)
      (by rintro ⟨j, q⟩ (y | (⟨i, p⟩ | (lw | ((y | y) | (y | pr))))) h <;> cases h)
      _ Φ (sc • Φ_clean φ_in) lfix hclean_agree
  have h2 : ∀ v, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      run (cPre4Y B) (run (cPre1RY B) Φ) v = run (cPre4Y B) (run (cPre1RY B) (sc • Φ_clean φ_in)) v :=
    liftProgram_congr_slice (liftYEquiv B (outChoiEquiv B)) (rightHalfEquiv B)
      (by rintro (y | y) (u | (⟨i, p⟩ | (lw | ((u | u) | (u | pr))))) h <;> cases h)
      _ _ _ lfix h1
  have h3 : ∀ v, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) Φ)) v =
        run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) (sc • Φ_clean φ_in))) v :=
    liftProgram_congr_slice (rightPortInEquiv B) (rightHalfEquiv B)
      (by rintro (y | ⟨j, r'⟩) (u | (⟨i, p⟩ | (lw | ((u | u) | (u | pr))))) h <;> cases h)
      _ _ _ lfix h2
  have h4 : ∀ v, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      run (beforePortOutHRY B) (run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) Φ))) v =
        run (beforePortOutHRY B) (run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) (sc • Φ_clean φ_in)))) v :=
    liftProgram_congr_slice (liftYEquiv B (rightPortOutEquiv B)) (rightHalfEquiv B)
      (by rintro ⟨j, r'⟩ (u | (⟨i, p⟩ | (lw | ((u | u) | (u | pr))))) h <;> cases h)
      _ _ _ lfix h3
  have h5 : ∀ v, v ∘ rightHalfEquiv B ∘ Sum.inr = lfix →
      before4Run B (run (cPre4Y B) (run (cPre1RY B) Φ)) v =
        before4Run B (run (cPre4Y B) (run (cPre1RY B) (sc • Φ_clean φ_in))) v :=
    liftProgram_congr_slice (outBellEquiv B) (rightHalfEquiv B)
      (by rintro (y | y) (u | (⟨i, p⟩ | (lw | ((u | u) | (u | pr))))) h <;> cases h)
      _ _ _ lfix h4
  -- Evaluate `before4Run ∘ cPre4Y ∘ cPre1RY` globally on `Φ_clean (basis z)`
  have hbasis_eval (z : Y → Bool) :
      before4Run B (run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z)))) = fun v =>
        (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          outAfterBell B z (Sum.elim
            (Sum.elim (fun y => v (.inr (B.embInPost y))) (fun y => v (.inr (B.embOutPort y))))
            (fun y => v (.inr (B.embOutPost y)))) := by
    let outChoiKet : Ket (Y ⊕ Y) := run (prepChoi B.st1.boundary) (Relay.vacuum (Y ⊕ Y))
    have hc1 : run (cPre1RY B) (Φ_clean (basis z)) = fun v =>
        basis z (fun y => v (.inr (B.embInPost y))) *
          (∏ j : B.I1, rightSiteAfterUBell B j (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := by
      funext v
      rw [cPre1RY, liftProgram_run_slice]
      have hsc :
          Spectator.slice (relabel (liftYEquiv B (rightSitesEquiv B)).symm (Φ_clean (basis z)))
              (v ∘ liftYEquiv B (rightSitesEquiv B) ∘ Sum.inr) =
            (basis z (fun y => v (.inr (B.embInPost y))) *
              Relay.vacuum (Y ⊕ Y) (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) •
            rightSitesInit B := by
        funext rs
        simp only [Spectator.slice, relabel, Φ_clean, Pi.smul_apply, smul_eq_mul, rightSitesInit, familyKet]
        exact mul_right_comm _ _ _
      rw [hsc, ← linearRun_apply, map_smul, linearRun_apply, rightSitesInit, familyProgram_run_ket]
      simp only [Pi.smul_apply, smul_eq_mul, familyKet]
      exact (mul_right_comm _ _ _).symm
    have hc2 : run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z))) = fun v =>
        basis z (fun y => v (.inr (B.embInPost y))) *
          (∏ j : B.I1, rightSiteAfterUBell B j (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          outChoiKet (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := by
      funext v
      rw [cPre4Y, liftProgram_run_slice]
      have hsc :
          Spectator.slice (relabel (liftYEquiv B (outChoiEquiv B)).symm (run (cPre1RY B) (Φ_clean (basis z))))
              (v ∘ liftYEquiv B (outChoiEquiv B) ∘ Sum.inr) =
            (basis z (fun y => v (.inr (B.embInPost y))) *
              (∏ j : B.I1, rightSiteAfterUBell B j (fun w => v (.inr (.inl ⟨.inr j, w⟩))))) •
            Relay.vacuum (Y ⊕ Y) := by
        funext oc
        simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, hc1]
        rfl
      rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
      rfl
    have hc3 : run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z)))) = fun v =>
        basis z (fun y => v (.inr (B.embInPost y))) *
          (∏ j : B.I1, rightSiteAfterShift B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          outChoiKet (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := by
      funext v
      rw [pairBeforeScatterR, liftProgram_run_slice, run_singleton, Scatter.layer_act]
      simp only [Spectator.slice, relabel, hc2]
      let v' : Y ⊕ B.PairCore → Bool :=
        Sum.elim (Scatter.copyWord (fun jr : RightPortInWire B => some (B.var1 jr.1 jr.2))
          (v ∘ rightPortInEquiv B ∘ Sum.inl)) (v ∘ rightPortInEquiv B ∘ Sum.inr) ∘ (rightPortInEquiv B).symm
      have hv'_ip : (fun y => v' (.inr (B.embInPost y))) = (fun y => v (.inr (B.embInPost y))) := rfl
      have hv'_oc : (fun u => v' (.inr (.inr (.inr (.inr (.inr u)))))) =
          (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := rfl
      change basis z (fun y => v' (.inr (B.embInPost y))) *
          (∏ j : B.I1, rightSiteAfterUBell B j (fun w => v' (.inr (.inl ⟨.inr j, w⟩)))) *
          outChoiKet (fun u => v' (.inr (.inr (.inr (.inr (.inr u)))))) = _
      rw [hv'_ip, hv'_oc]
      by_cases hv : (fun y => v (.inr (B.embInPost y))) = z
      · simp only [basis, hv, ite_true, one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        dsimp only [rightSiteAfterShift]
        apply congrArg (rightSiteAfterUBell B j)
        funext q
        rcases q with (r' | r') | ⟨m', p⟩
        · have hvz : v (.inr (B.embInPost (B.var1 j r'))) = z (B.var1 j r') := congrFun hv (B.var1 j r')
          change xor (v (.inr (B.embPortInR j r'))) (v (.inr (B.embInPost (B.var1 j r')))) =
            xor (v (.inr (B.embPortInR j r'))) (z (B.var1 j r'))
          rw [hvz]
        · rfl
        · rfl
      · simp [basis, hv]
    have hc4 : run (beforePortOutHRY B)
        (run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z))))) = fun v =>
        basis z (fun y => v (.inr (B.embInPost y))) *
          (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          outChoiKet (fun u => v (.inr (.inr (.inr (.inr (.inr u)))))) := by
      rw [← run_pairBeforePortOutHR_eq]
      funext v
      rw [pairBeforePortOutHR, liftProgram_run_slice]
      have hsc :
          Spectator.slice (relabel (liftYEquiv B (pairCoreEquiv B)).symm
              (run (pairBeforeScatterR B) (run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z))))))
              (v ∘ liftYEquiv B (pairCoreEquiv B) ∘ Sum.inr) =
            (basis z (fun y => v (.inr (B.embInPost y))) *
              outChoiKet (fun u => v (.inr (.inr (.inr (.inr (.inr u))))))) •
            familyKet (fun c : B.CatIdx => ChoiBits (B.catArity c)) (fun c =>
              match c with
              | .inl _ => fun _ => 1
              | .inr j => rightSiteAfterShift B j z) := by
        funext pc
        simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, familyKet,
          Fintype.prod_sum_type, Finset.prod_const_one, one_mul, hc3]
        exact mul_right_comm _ _ _
      rw [hsc, ← linearRun_apply, map_smul, linearRun_apply, familyProgram_run_ket]
      simp only [Pi.smul_apply, smul_eq_mul, familyKet, Fintype.prod_sum_type, run_nil,
        Finset.prod_const_one, one_mul]
      exact (mul_right_comm _ _ _).symm
    unfold before4Run
    funext v
    rw [pairBeforeBellR, liftProgram_run_slice]
    let eOB := outBellEquiv B
    let yo : Y → Bool := fun y => v (.inr (B.embOutPost y))
    let outInit : Ket ((Y ⊕ Y) ⊕ Y) :=
      relabel (Equiv.sumAssoc Y Y Y).symm (tensor (basis z) outChoiKet)
    have hsc :
        Spectator.slice (relabel eOB.symm
            (run (beforePortOutHRY B) (run (pairBeforeScatterR B)
              (run (cPre4Y B) (run (cPre1RY B) (Φ_clean (basis z)))))))
            (v ∘ eOB ∘ Sum.inr) =
          (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) •
          Spectator.slice outInit yo := by
      funext ab
      simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul, hc4, outInit, tensor]
      have h1 : (Sum.elim ab yo ∘ (Equiv.sumAssoc Y Y Y).symm) ∘ Sum.inl = ab ∘ Sum.inl := rfl
      have h2 : (Sum.elim ab yo ∘ (Equiv.sumAssoc Y Y Y).symm) ∘ Sum.inr = Sum.elim (ab ∘ Sum.inr) yo := by
        funext u; cases u <;> rfl
      rw [h1, h2]
      have hoc : (fun u => (Sum.elim ab (v ∘ eOB ∘ Sum.inr) ∘ eOB.symm)
          (.inr (.inr (.inr (.inr (.inr u)))))) = Sum.elim (ab ∘ Sum.inr) yo := by
        funext u; cases u <;> rfl
      change basis z (ab ∘ Sum.inl) *
          (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => v (.inr (.inl ⟨.inr j, w⟩)))) *
          outChoiKet (fun u => (Sum.elim ab (v ∘ eOB ∘ Sum.inr) ∘ eOB.symm)
            (.inr (.inr (.inr (.inr (.inr u)))))) = _
      rw [hoc]
      ring
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbell : run (bellMeasure Y) (Spectator.slice outInit yo) (v ∘ eOB ∘ Sum.inl) =
        outAfterBell B z (Sum.elim
          (Sum.elim (fun y => v (.inr (B.embInPost y))) (fun y => v (.inr (B.embOutPort y)))) yo) := by
      have hab : v ∘ eOB ∘ Sum.inl =
          Sum.elim (fun y => v (.inr (B.embInPost y))) (fun y => v (.inr (B.embOutPort y))) := by
        funext u; cases u <;> rfl
      rw [hab]
      simpa [outAfterBell, outInit, outChoiKet] using (parallel_nil_run_left_eval (bellMeasure Y) outInit
        (Sum.elim (Sum.elim (fun y => v (.inr (B.embInPost y))) (fun y => v (.inr (B.embOutPort y)))) yo)).symm
    rw [hbell]
  -- Assemble for arbitrary `v` on the `lfix` slice
  intro v hv
  rw [h5 v hv]
  have hclean_expand : sc • Φ_clean φ_in = sc • ∑ z : Y → Bool, φ_in z • Φ_clean (basis z) := by
    congr 1
    funext w
    simp only [Φ_clean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [ket_eq_sum_basis_k φ_in]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hclean_expand, ← linearRun_apply (cPre1RY B), map_smul, map_sum,
    ← linearRun_apply (cPre4Y B), map_smul, map_sum]
  simp only [map_smul, linearRun_apply]
  rw [before4Run_smul, before4Run_sum]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, before4Run_smul, hbasis_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Closed-form evaluation of `midStageKet B aIn bIn (pauliXZ aIn bIn ψ)` at every wire configuration. -/
private theorem midStage_eval (ψ : Ket Y) (aIn bIn β₀ : Y → Bool) (c : B.PairCore → Bool) :
    midStageKet B aIn bIn (pauliXZ aIn bIn ψ) (Sum.elim β₀ c) =
      if hCopyCond B c ∧ hInPreCond B c ∧ hProbesZero B c then
        leftScalar B aIn bIn β₀ c *
          ∑ z : Y → Bool,
            pauliXZ (aMidFn B aIn c) (bMidFn B aIn c)
              (CliffordChain.action B.st0.toCliffordStep ψ) z *
              (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => c (.inl ⟨.inr j, w⟩))) *
              outAfterBell B z (Sum.elim
                (Sum.elim (fun y => c (B.embInPost y)) (fun y => c (B.embOutPort y)))
                (fun y => c (B.embOutPost y)))
      else 0 := by
  let v₀ : Y ⊕ B.PairCore → Bool := Sum.elim β₀ c
  let lfix : LeftHalfFixed B → Bool := v₀ ∘ rightHalfEquiv B ∘ Sum.inr
  -- Helper: any `v` with the same `LeftHalfFixed` agrees with `v₀` on all left/probe wires
  have hleft_same (v : Y ⊕ B.PairCore → Bool) (hv : v ∘ rightHalfEquiv B ∘ Sum.inr = lfix) :
      v ∘ Sum.inl = β₀ ∧
      (hCopyCond B (v ∘ Sum.inr) ↔ hCopyCond B c) ∧
      (hInPreCond B (v ∘ Sum.inr) ↔ hInPreCond B c) ∧
      (hProbesZero B (v ∘ Sum.inr) ↔ hProbesZero B c) ∧
      leftScalar B aIn bIn (v ∘ Sum.inl) (v ∘ Sum.inr) = leftScalar B aIn bIn β₀ c ∧
      aMidFn B aIn (v ∘ Sum.inr) = aMidFn B aIn c ∧
      bMidFn B aIn (v ∘ Sum.inr) = bMidFn B aIn c := by
    have hY : v ∘ Sum.inl = β₀ := funext fun y => congrFun hv (.inl y)
    have hLS (i : B.I0) (w : ChoiBits (B.k0 i + 1)) :
        v (.inr (.inl ⟨.inl i, w⟩)) = c (.inl ⟨.inl i, w⟩) := congrFun hv (.inr (.inl ⟨i, w⟩))
    have hCatL (lw : B.LeftCatWire) :
        v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2)) = c (B.embCatL lw.1 lw.2.1 lw.2.2) :=
      hLS lw.1 (.inr (lw.2.1, posOfFin lw.2.2))
    have hCopy (lw : B.LeftCatWire) : v (.inr (B.embCopyL lw)) = c (B.embCopyL lw) :=
      congrFun hv (.inr (.inr (.inl lw)))
    have hInP (y : Y) : v (.inr (B.embInPort y)) = c (B.embInPort y) :=
      congrFun hv (.inr (.inr (.inr (.inl (.inl y)))))
    have hInPre (y : Y) : v (.inr (B.embInPre y)) = c (B.embInPre y) :=
      congrFun hv (.inr (.inr (.inr (.inl (.inr y)))))
    have hInPreC (y : Y) : v (.inr (B.embInPreCopy y)) = c (B.embInPreCopy y) :=
      congrFun hv (.inr (.inr (.inr (.inr (.inl y)))))
    have hPr (p : B.ProbeIdx) (q : Fin 4) : v (.inr (B.embProbe p q)) = c (B.embProbe p q) :=
      congrFun hv (.inr (.inr (.inr (.inr (.inr (p, q))))))
    have hzL : (fun y => Bank.eval (B.zCatL y) (v ∘ Sum.inr)) = (fun y => Bank.eval (B.zCatL y) c) := by
      funext y
      simp only [PairBlock.zCatL, eval_sum_map]
      generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.foldr_cons, ih]
        congr 1; split_ifs
        · simp only [eval_polyQ0, Bank.eval_lit]; congr 1; funext u; exact hLS _ _
        · rfl
    have hzL_pt (y : Y) : Bank.eval (B.zCatL y) (v ∘ Sum.inr) = Bank.eval (B.zCatL y) c :=
      congrFun hzL y
    have hpoL : (fun y => Bank.eval (portOutLSum B y) (v ∘ Sum.inr)) = (fun y => Bank.eval (portOutLSum B y) c) := by
      funext y
      simp only [portOutLSum, eval_sum_map]
      generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.foldr_cons, ih]
        congr 1; split_ifs
        · simp only [Bank.eval_lit]; exact hLS _ _
        · rfl
    refine ⟨hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> intro h lw
      · rw [← hCopy lw, ← hCatL lw]; exact h lw
      · change v (.inr (B.embCopyL lw)) = v (.inr (B.embCatL lw.1 lw.2.1 lw.2.2))
        rw [hCopy lw, hCatL lw]; exact h lw
    · constructor <;> intro h y
      · rw [← hInPreC y, ← hInPre y]; exact h y
      · change v (.inr (B.embInPreCopy y)) = v (.inr (B.embInPre y))
        rw [hInPreC y, hInPre y]; exact h y
    · constructor <;> intro h p q
      · rw [← hPr p q]; exact h p q
      · change v (.inr (B.embProbe p q)) = false
        rw [hPr p q]; exact h p q
    · unfold leftScalar
      rw [hY, hzL, hpoL]
      have h1 : (fun y => v (.inr (B.embInPort y))) = (fun y => c (B.embInPort y)) := funext hInP
      simp only [Function.comp_apply, h1]
      have hprod :
          (∏ i : B.I0, siteScalar (B.k0 i) (aIn ∘ B.var0 i)
              (fun r => v (.inr (B.embPortInL i r)))
              (fun r => v (.inr (B.embPortOutL i r)))
              (fun _ _ => false)
              (fun m u => v (.inr (B.embCatL i m u)))) =
          (∏ i : B.I0, siteScalar (B.k0 i) (aIn ∘ B.var0 i)
              (fun r => c (B.embPortInL i r))
              (fun r => c (B.embPortOutL i r))
              (fun _ _ => false)
              (fun m u => c (B.embCatL i m u))) := by
        apply Finset.prod_congr rfl
        intro i _
        have ha : (fun r => v (.inr (B.embPortInL i r))) = (fun r => c (B.embPortInL i r)) :=
          funext fun r => hLS i (.inl (.inl r))
        have hb : (fun r => v (.inr (B.embPortOutL i r))) = (fun r => c (B.embPortOutL i r)) :=
          funext fun r => hLS i (.inl (.inr r))
        have hc : (fun m u => v (.inr (B.embCatL i m u))) = (fun m u => c (B.embCatL i m u)) :=
          funext fun m => funext fun u => hLS i (.inr (m, posOfFin u))
        rw [ha, hb, hc]
      rw [hprod]
      simp_rw [hInP, hInPre]
    · unfold aMidFn
      funext y
      simp only [Function.comp_apply, hInP, hInPre, hzL_pt]
    · unfold bMidFn
      funext y
      simp only [Function.comp_apply, hInP, hInPre, hzL_pt]
  by_cases hcond : hCopyCond B c ∧ hInPreCond B c ∧ hProbesZero B c
  · rw [ite_eq_left hcond]
    have hmain := midStage_eval_of_left B (leftStageKet B aIn bIn (pauliXZ aIn bIn ψ)) lfix
      (leftScalar B aIn bIn β₀ c)
      (pauliXZ (aMidFn B aIn c) (bMidFn B aIn c) (CliffordChain.action B.st0.toCliffordStep ψ))
      (fun v hv => by
        obtain ⟨hY, hC, hIP, hPr, hLsc, hAM, hBM⟩ := hleft_same v hv
        have hv_split : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext j; cases j <;> rfl
        conv_lhs => rw [hv_split]
        rw [pair_left_half_contract]
        have ho_iff : ((fun u : Y ⊕ Y => v (.inr (.inr (.inr (.inr (.inr u)))))) = fun _ => false) ↔
            (∀ y, v (.inr (B.embOutPort y)) = false) ∧ (∀ y, v (.inr (B.embOutPost y)) = false) := by
          constructor
          · intro h; exact ⟨fun y => congrFun h (.inl y), fun y => congrFun h (.inr y)⟩
          · rintro ⟨h1, h2⟩; funext u; cases u with | inl y => exact h1 y | inr y => exact h2 y
        simp only [Relay.vacuum, basis, ho_iff]
        by_cases ho : (∀ y, v (.inr (B.embOutPort y)) = false) ∧ (∀ y, v (.inr (B.embOutPost y)) = false)
        · have hall : hCopyCond B (v ∘ Sum.inr) ∧ hInPreCond B (v ∘ Sum.inr) ∧ hAuxTailZero B (v ∘ Sum.inr) :=
            ⟨hC.mpr hcond.1, hIP.mpr hcond.2.1, hPr.mpr hcond.2.2, ho.1, ho.2⟩
          rw [ite_eq_left hall, ite_eq_left ho, hLsc, hAM, hBM, mul_one]
          rfl
        · have hnot : ¬(hCopyCond B (v ∘ Sum.inr) ∧ hInPreCond B (v ∘ Sum.inr) ∧ hAuxTailZero B (v ∘ Sum.inr)) :=
            fun h => ho ⟨h.2.2.2.1, h.2.2.2.2⟩
          rw [ite_eq_right hnot, ite_eq_right ho, mul_zero])
      v₀ rfl
    exact hmain
  · rw [ite_eq_right hcond]
    have hmain := midStage_eval_of_left B (leftStageKet B aIn bIn (pauliXZ aIn bIn ψ)) lfix
      0 (fun _ => 0)
      (fun v hv => by
        obtain ⟨_, hC, hIP, hPr, _, _, _⟩ := hleft_same v hv
        have hv_split : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext j; cases j <;> rfl
        conv_lhs => rw [hv_split]
        rw [pair_left_half_contract]
        have hnot : ¬(hCopyCond B (v ∘ Sum.inr) ∧ hInPreCond B (v ∘ Sum.inr) ∧ hAuxTailZero B (v ∘ Sum.inr)) :=
          fun h => hcond ⟨hC.mp h.1, hIP.mp h.2.1, hPr.mp h.2.2.1⟩
        rw [ite_eq_right hnot]
        ring)
      v₀ rfl
    simpa only [midStageKet, v₀, zero_mul] using hmain

/-- Explicit `(ψ, y_out)`-independent scalar factor of a contracted Track C2 Pair Block. -/
def pairScalar (aIn bIn β₀ : Y → Bool) (r : PairRest B → Bool) : ℂ :=
  let c₀ : B.PairCore → Bool := Sum.elim r (fun _ => false) ∘ (pairCoreSplit B).symm
  if (∀ w : B.LeftCatWire, c₀ (B.embCopyL w) = c₀ (B.embCatL w.1 w.2.1 w.2.2)) ∧
      (∀ y : Y, c₀ (B.embInPreCopy y) = c₀ (B.embInPre y)) then
    let α₀ : Y → Bool := fun y => c₀ (B.embInPort y)
    let e₀ : Y → Bool := fun y => c₀ (B.embInPre y)
    let dOutL : Y → Bool := fun y => Bank.eval (portOutLSum B y) c₀
    let zL : Y → Bool := fun y => Bank.eval (B.zCatL y) c₀
    let aMid : Y → Bool := fun y =>
      xor (lin B.st0.table.U (fun z => xor (aIn z) (α₀ z)) y)
        (lin B.st0.table.A (fun z => xor (zL z) (e₀ z)) y)
    let bMid : Y → Bool := fun y =>
      xor (lin B.st0.table.V (fun z => xor (aIn z) (α₀ z)) y)
        (lin B.st0.table.B (fun z => xor (zL z) (e₀ z)) y)
    let α₁ : Y → Bool := fun y => c₀ (B.embOutPort y)
    let β₁ : Y → Bool := fun y => c₀ (B.embInPost y)
    let dOutR : Y → Bool := fun y => Bank.eval (B.portOutRSum y) c₀
    let zR : Y → Bool := fun y => Bank.eval (B.zCatR y) c₀
    let leftSc : ℂ :=
      (∏ i : B.I0,
          siteScalar (B.k0 i) (aIn ∘ B.var0 i)
            (fun r' => c₀ (B.embPortInL i r'))
            (fun r' => c₀ (B.embPortOutL i r'))
            (fun _ _ => false)
            (fun m u => c₀ (B.embCatL i m u))) *
        Slots.phase B.c0 *
        (charY dOutL aIn * charY zL aIn) *
        (Slots.scale ^ (3 * Fintype.card Y) * charY β₀ α₀) *
        charY (fun w => xor (xor (bIn w) (dOutL w)) (zL w)) α₀ *
        Slots.phase (signFn B.st0.table.A B.st0.table.B B.st0.table.U B.st0.table.V
          B.st0.table.sZ B.st0.table.sX
          (fun w => xor (aIn w) (α₀ w)) (fun w => xor (zL w) (e₀ w)))
    leftSc *
      ((1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx *
        ∏ p : B.ProbeIdx, Slots.phase (c₀ (B.embProbe p 1) && c₀ (B.embProbe p 2))) *
      (∏ j : B.I1,
        siteScalar (B.k1 j) (aMid ∘ B.var1 j)
          (fun r' => c₀ (B.embPortInR j r'))
          (fun r' => c₀ (B.embPortOutR j r'))
          (fun m' v => Bank.eval (B.probeErr j m' v) c₀)
          (fun m' u => c₀ (B.embCatR j m' u))) *
      Slots.phase B.c1 *
      (charY dOutR aMid * charY zR aMid) *
      (Slots.scale ^ (2 * Fintype.card Y) * charY β₁ α₁) *
      charY (fun w => xor (xor (bMid w) (dOutR w)) (zR w)) α₁ *
      Slots.phase (signFn B.st1.table.A B.st1.table.B B.st1.table.U B.st1.table.V
        B.st1.table.sZ B.st1.table.sX
        (fun w => xor (aMid w) (α₁ w))
        (fun w => xor (bMid w) (xor (zR w) (xor (dOutR w) (β₁ w)))))
  else 0

/-- **Exact Track C2 Pair Block contraction theorem (Deliverable 5)**:
for any input ket `ψ` in Pauli frame `(aIn, bIn)` and any measurement outcome `(β₀, r)` on the
non-output wires, the circuit `pairBefore` → `pairBankPoly` → `pairBoundary` produces
`pairScalar B aIn bIn β₀ r` times the two-step outgoing Pauli-framed ket
`CliffordChain.action B.st1.toCliffordStep (CliffordChain.action B.st0.toCliffordStep ψ)`
on `B.embOutPost`. -/
theorem pairBlock_contract (ψ : Ket Y) (aIn bIn β₀ : Y → Bool)
    (r : PairRest B → Bool) (y_out : Y → Bool) :
    let c : B.PairCore → Bool := Sum.elim r y_out ∘ (pairCoreSplit B).symm
    let bank := B.pairBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    run (pairBoundary B)
        (NativeBank.action bank
          (run (pairBefore B)
            (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B))))
        (Sum.elim β₀ c) =
      pairScalar B aIn bIn β₀ r *
        pauliXZ
          (fun y => xor (lin B.pairN aIn y) (Bank.eval (B.pairDeltaA y) c))
          (fun y => xor (lin B.pairP aIn y) (Bank.eval (B.pairDeltaB y) c))
          (CliffordChain.action B.st1.toCliffordStep
            (CliffordChain.action B.st0.toCliffordStep ψ))
          y_out := by
  intro c bank
  -- Step A: Unconjugate and separate stages
  rw [congrFun (pair_stepA_unconj B aIn bIn (pauliXZ aIn bIn ψ)) (Sum.elim β₀ c)]
  let mid : Ket (Y ⊕ B.PairCore) := midStageKet B aIn bIn (pauliXZ aIn bIn ψ)
  let midNP : Ket (Y ⊕ PairNoProbes B) := fun s =>
    mid (Sum.elim s (fun _ => false) ∘ (liftYProbesEquiv B).symm)
  have hmid_vac : relabel (liftYProbesEquiv B).symm mid =
      tensor midNP (Relay.vacuum (B.ProbeIdx × Fin 4)) := by
    funext w
    simp only [relabel, tensor, midNP]
    let v : Y ⊕ B.PairCore → Bool := w ∘ (liftYProbesEquiv B).symm
    have hv_split : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext j; cases j <;> rfl
    have hpr_iff : (w ∘ Sum.inr = fun _ => false) ↔ hProbesZero B (v ∘ Sum.inr) := by
      constructor
      · intro h p q
        exact congrFun h (p, q)
      · intro h; funext ⟨p, q⟩; exact h p q
    simp only [Relay.vacuum, basis]
    by_cases hzero : w ∘ Sum.inr = fun _ => false
    · rw [ite_eq_left hzero, mul_one]
      congr 1
      funext z
      cases hz : (liftYProbesEquiv B).symm z with
      | inl s => simp [hz]
      | inr pr =>
        simp only [Function.comp_apply, hz, Sum.elim_inr]
        exact congrFun hzero pr
    · rw [ite_eq_right hzero, mul_zero]
      change mid v = 0
      dsimp only [mid]
      rw [hv_split, midStage_eval]
      exact ite_eq_right (fun h => hzero (hpr_iff.mpr h.2.2))
  -- Slice `bndRightCat B` along `liftYEquiv B (rightSitesEquiv B)`
  let v₀ : Y ⊕ B.PairCore → Bool := Sum.elim β₀ c
  let eR := liftYEquiv B (rightSitesEquiv B)
  let vOf (u : RightSites B → Bool) : Y ⊕ B.PairCore → Bool :=
    Sum.elim u (v₀ ∘ eR ∘ Sum.inr) ∘ eR.symm
  change run (bndRightCat B)
      (diagOp (term3F B aIn)
        (diagOp (swInPreF B)
          (run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) mid))))) v₀ = _
  rw [bndRightCat, liftProgram_run_slice]
  -- Helper: `c₀` agrees with `c` on all non-`OutPost` wires
  let c₀ : B.PairCore → Bool := Sum.elim r (fun _ => false) ∘ (pairCoreSplit B).symm
  have hc_agree : ∀ q : PairRest B, c (pairCoreSplit B (.inl q)) = c₀ (pairCoreSplit B (.inl q)) := by
    intro q; simp [c, c₀]
  have hCopy_c0 (w : B.LeftCatWire) : c (B.embCopyL w) = c₀ (B.embCopyL w) := hc_agree (.inr (.inl w))
  have hCatL_c0 (w : B.LeftCatWire) : c (B.embCatL w.1 w.2.1 w.2.2) = c₀ (B.embCatL w.1 w.2.1 w.2.2) :=
    hc_agree (.inl ⟨.inl w.1, .inr (w.2.1, posOfFin w.2.2)⟩)
  have hInPreC_c0 (y : Y) : c (B.embInPreCopy y) = c₀ (B.embInPreCopy y) :=
    hc_agree (.inr (.inr (.inl (.inr y))))
  have hInPre_c0 (y : Y) : c (B.embInPre y) = c₀ (B.embInPre y) :=
    hc_agree (.inr (.inr (.inl (.inl (.inr (.inl y))))))
  have hcopy_iff : hCopyCond B c ↔ hCopyCond B c₀ := by
    constructor <;> intro h w
    · rw [← hCopy_c0 w, ← hCatL_c0 w]; exact h w
    · rw [hCopy_c0 w, hCatL_c0 w]; exact h w
  have hinpre_iff : hInPreCond B c ↔ hInPreCond B c₀ := by
    constructor <;> intro h y
    · rw [← hInPreC_c0 y, ← hInPre_c0 y]; exact h y
    · rw [hInPreC_c0 y, hInPre_c0 y]; exact h y
  -- Helper: `vOf u` agrees with `v₀` on every non-`RightSites` wire
  have hvOf_np_eval (u : RightSites B → Bool) :
      midNP (vOf u ∘ liftYProbesEquiv B ∘ Sum.inl) =
        if hCopyCond B c ∧ hInPreCond B c then
          leftScalar B aIn bIn β₀ c *
            ∑ z : Y → Bool,
              pauliXZ (aMidFn B aIn c) (bMidFn B aIn c)
                (CliffordChain.action B.st0.toCliffordStep ψ) z *
                (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => u ⟨j, w⟩)) *
                outAfterBell B z (Sum.elim
                  (Sum.elim (fun y => c (B.embInPost y)) (fun y => c (B.embOutPort y))) y_out)
        else 0 := by
    let wU : Y ⊕ B.PairCore → Bool :=
      Sum.elim (vOf u ∘ liftYProbesEquiv B ∘ Sum.inl) (fun _ => false) ∘ (liftYProbesEquiv B).symm
    have hwU_split : wU = Sum.elim β₀ (wU ∘ Sum.inr) := by funext j; cases j <;> rfl
    have hwU_copy : hCopyCond B (wU ∘ Sum.inr) ↔ hCopyCond B c := Iff.rfl
    have hwU_inpre : hInPreCond B (wU ∘ Sum.inr) ↔ hInPreCond B c := Iff.rfl
    have hwU_pr : hProbesZero B (wU ∘ Sum.inr) := fun _ _ => rfl
    have hwU_zL : (fun y => Bank.eval (B.zCatL y) (wU ∘ Sum.inr)) = (fun y => Bank.eval (B.zCatL y) c) := by
      funext y
      simp only [PairBlock.zCatL, eval_sum_map]
      generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.foldr_cons, ih]; congr 1; split_ifs
        · simp only [eval_polyQ0, Bank.eval_lit]; rfl
        · rfl
    have hwU_zL_pt (y : Y) : Bank.eval (B.zCatL y) (wU ∘ Sum.inr) = Bank.eval (B.zCatL y) c :=
      congrFun hwU_zL y
    have hwU_poL : (fun y => Bank.eval (portOutLSum B y) (wU ∘ Sum.inr)) = (fun y => Bank.eval (portOutLSum B y) c) := by
      funext y
      simp only [portOutLSum, eval_sum_map]
      generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.foldr_cons, ih]; congr 1; split_ifs
        · simp only [Bank.eval_lit]; rfl
        · rfl
    have hwU_lsc : leftScalar B aIn bIn β₀ (wU ∘ Sum.inr) = leftScalar B aIn bIn β₀ c := by
      unfold leftScalar; rw [hwU_zL, hwU_poL]; rfl
    have hwU_aMid : aMidFn B aIn (wU ∘ Sum.inr) = aMidFn B aIn c := by
      unfold aMidFn; funext y; simp_rw [hwU_zL_pt]; rfl
    have hwU_bMid : bMidFn B aIn (wU ∘ Sum.inr) = bMidFn B aIn c := by
      unfold bMidFn; funext y; simp_rw [hwU_zL_pt]; rfl
    change mid wU = _
    dsimp only [mid]
    rw [hwU_split, midStage_eval]
    by_cases hcond : hCopyCond B c ∧ hInPreCond B c
    · have hall : hCopyCond B (wU ∘ Sum.inr) ∧ hInPreCond B (wU ∘ Sum.inr) ∧ hProbesZero B (wU ∘ Sum.inr) :=
        ⟨hwU_copy.mpr hcond.1, hwU_inpre.mpr hcond.2, hwU_pr⟩
      rw [ite_eq_left hall, ite_eq_left hcond, hwU_lsc, hwU_aMid, hwU_bMid]
      rfl
    · have hnot : ¬(hCopyCond B (wU ∘ Sum.inr) ∧ hInPreCond B (wU ∘ Sum.inr) ∧ hProbesZero B (wU ∘ Sum.inr)) :=
        fun h => hcond ⟨hwU_copy.mp h.1, hwU_inpre.mp h.2.1⟩
      rw [ite_eq_right hnot, ite_eq_right hcond]
  by_cases hcond : hCopyCond B c ∧ hInPreCond B c
  · -- Positive branch: `hCopyCond B c ∧ hInPreCond B c`
    let φ₁ : Ket Y := CliffordChain.action B.st0.toCliffordStep ψ
    let aMid : Y → Bool := aMidFn B aIn c
    let bMid : Y → Bool := bMidFn B aIn c
    let α₁ : Y → Bool := fun y => c (B.embOutPort y)
    let β₁ : Y → Bool := fun y => c (B.embInPost y)
    let dOutR : Y → Bool := fun y => Bank.eval (B.portOutRSum y) c
    let zR : Y → Bool := fun y => Bank.eval (B.zCatR y) c
    let probeSc : ℂ :=
      (1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx *
        ∏ p : B.ProbeIdx, Slots.phase (c (B.embProbe p 1) && c (B.embProbe p 2))
    -- Rewrite the `RightSites` slice via `pair_stepB_probes` + `right_diag_assembly`
    have hslice_eq :
        Spectator.slice
            (relabel eR.symm
              (diagOp (term3F B aIn)
                (diagOp (swInPreF B)
                  (run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) mid))))))
            (v₀ ∘ eR ∘ Sum.inr) =
          (leftScalar B aIn bIn β₀ c * probeSc) •
            ∑ z : Y → Bool,
              (pauliXZ aMid bMid φ₁ z * outAfterBell B z (Sum.elim (Sum.elim β₁ α₁) y_out)) •
              familyKet (fun j : B.I1 => ChoiBits (B.k1 j + 1)) (fun j w =>
                (∏ m' : SignResource.Rows (B.k1 j),
                  (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                      false false m'.val).2 then
                    Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                  else 1) *
                  charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
                rightSiteAfterPortOut B j z w) := by
      funext u
      change Slots.phase (term3F B aIn (vOf u)) *
          (Slots.phase (swInPreF B (vOf u)) *
            run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) mid)) (vOf u)) = _
      rw [pair_stepB_probes B mid midNP hmid_vac (vOf u), hvOf_np_eval u, ite_eq_left hcond]
      have hvOf_split : vOf u = Sum.elim β₀ (vOf u ∘ Sum.inr) := by funext j; cases j <;> rfl
      have hvOf_copy : ∀ w : B.LeftCatWire,
          (vOf u ∘ Sum.inr) (B.embCopyL w) = (vOf u ∘ Sum.inr) (B.embCatL w.1 w.2.1 w.2.2) := hcond.1
      have hvOf_inpre : ∀ y : Y,
          (vOf u ∘ Sum.inr) (B.embInPreCopy y) = (vOf u ∘ Sum.inr) (B.embInPre y) := hcond.2
      have hvOf_zL : (fun y => Bank.eval (B.zCatL y) (vOf u ∘ Sum.inr)) = (fun y => Bank.eval (B.zCatL y) c) := by
        funext y
        simp only [PairBlock.zCatL, eval_sum_map]
        generalize (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList = ls
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.foldr_cons, ih]; congr 1; split_ifs
          · simp only [eval_polyQ0, Bank.eval_lit]; rfl
          · rfl
      have hvOf_zL_pt (y : Y) : Bank.eval (B.zCatL y) (vOf u ∘ Sum.inr) = Bank.eval (B.zCatL y) c :=
        congrFun hvOf_zL y
      have hvOf_probeErr (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (v : Fin (2 ^ (B.k1 j + 1))) :
          Bank.eval (B.probeErr j m' v) (vOf u ∘ Sum.inr) = Bank.eval (B.probeErr j m' v) c := by
        have hCopyL (w : B.LeftCatWire) : vOf u (.inr (B.embCopyL w)) = c (B.embCopyL w) := rfl
        have hProbe (p : B.ProbeIdx) (q : Fin 4) : vOf u (.inr (B.embProbe p q)) = c (B.embProbe p q) := rfl
        simp only [PairBlock.probeErr, eval_sum_map, Bank.eval_add]
        generalize (Finset.univ : Finset B.ProbeIdx).toList = ls
        induction ls with
        | nil => rfl
        | cons p ls ih =>
          simp only [List.foldr_cons, ih]
          congr 1; congr 1
          · split_ifs
            · simp only [Bank.eval_add, Bank.eval_lit, Function.comp_apply, hProbe]
              simp [Bank.eval, hCopyL, hProbe]
            · rfl
          · split_ifs
            · simp only [Bank.eval_add, Bank.eval_lit, Function.comp_apply, hProbe]
              simp [Bank.eval, hCopyL, hProbe]
            · rfl
      have hass := right_diag_assembly B aIn β₀ (vOf u ∘ Sum.inr) hvOf_copy hvOf_inpre
      have hvOf_aMid :
          (fun y =>
            xor (lin B.st0.table.U (fun z => xor (aIn z) ((vOf u ∘ Sum.inr) (B.embInPort z))) y)
              (lin B.st0.table.A (fun z => xor (Bank.eval (B.zCatL z) (vOf u ∘ Sum.inr))
                ((vOf u ∘ Sum.inr) (B.embInPre z))) y)) = aMid := by
        funext y; simp only [aMid, aMidFn]; simp_rw [hvOf_zL_pt]; rfl
      rw [hvOf_aMid] at hass
      simp_rw [hvOf_probeErr] at hass
      have hterm3_eq : term3F B aIn (vOf u) =
          Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ (vOf u ∘ Sum.inr)) := by
        unfold term3F; rw [← hvOf_split]
      have hswInPre_eq : swInPreF B (vOf u) = Bank.eval B.pairSwitchInPrePoly (vOf u ∘ Sum.inr) := rfl
      rw [hterm3_eq, hswInPre_eq]
      have hpr_eq :
          (∏ p : B.ProbeIdx,
            Slots.phase (probe4Exponent
              (vOf u (.inr (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1)))
              (vOf u (.inr (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2)))
              (vOf u (.inr (B.embCopyL (B.leftQuadWire0 p.val.2))))
              (vOf u (.inr (B.embCopyL (B.leftQuadWire1 p.val.2))))
              (vOf u (.inr (B.embProbe p 0))) (vOf u (.inr (B.embProbe p 1)))
              (vOf u (.inr (B.embProbe p 2))) (vOf u (.inr (B.embProbe p 3))))) =
          (∏ p : B.ProbeIdx,
            Slots.phase (probe4Exponent
              ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1))
              ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))
              ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire0 p.val.2)))
              ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire1 p.val.2)))
              ((vOf u ∘ Sum.inr) (B.embProbe p 0)) ((vOf u ∘ Sum.inr) (B.embProbe p 1))
              ((vOf u ∘ Sum.inr) (B.embProbe p 2)) ((vOf u ∘ Sum.inr) (B.embProbe p 3)))) := rfl
      rw [hpr_eq]
      have hrearr :
          Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ (vOf u ∘ Sum.inr))) *
            (Slots.phase (Bank.eval B.pairSwitchInPrePoly (vOf u ∘ Sum.inr)) *
              (((1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx *
                ∏ p : B.ProbeIdx,
                  Slots.phase (probe4Exponent
                    ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1))
                    ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))
                    ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire0 p.val.2)))
                    ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire1 p.val.2)))
                    ((vOf u ∘ Sum.inr) (B.embProbe p 0)) ((vOf u ∘ Sum.inr) (B.embProbe p 1))
                    ((vOf u ∘ Sum.inr) (B.embProbe p 2)) ((vOf u ∘ Sum.inr) (B.embProbe p 3)))) *
              (leftScalar B aIn bIn β₀ c *
                ∑ z : Y → Bool,
                  pauliXZ aMid bMid φ₁ z *
                    (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => u ⟨j, w⟩)) *
                    outAfterBell B z (Sum.elim (Sum.elim β₁ α₁) y_out)))) =
          (leftScalar B aIn bIn β₀ c * (1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx) *
            ((Slots.phase (Bank.eval (B.pairBankTerm3 Sum.inr (fun y => polyConst (aIn y))) (Sum.elim β₀ (vOf u ∘ Sum.inr))) *
              Slots.phase (Bank.eval B.pairSwitchInPrePoly (vOf u ∘ Sum.inr)) *
              ∏ p : B.ProbeIdx,
                Slots.phase (probe4Exponent
                  ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1))
                  ((vOf u ∘ Sum.inr) (B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2))
                  ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire0 p.val.2)))
                  ((vOf u ∘ Sum.inr) (B.embCopyL (B.leftQuadWire1 p.val.2)))
                  ((vOf u ∘ Sum.inr) (B.embProbe p 0)) ((vOf u ∘ Sum.inr) (B.embProbe p 1))
                  ((vOf u ∘ Sum.inr) (B.embProbe p 2)) ((vOf u ∘ Sum.inr) (B.embProbe p 3)))) *
            (∑ z : Y → Bool,
              pauliXZ aMid bMid φ₁ z *
                (∏ j : B.I1, rightSiteAfterPortOut B j z (fun w => u ⟨j, w⟩)) *
                outAfterBell B z (Sum.elim (Sum.elim β₁ α₁) y_out))) := by
        ring
      rw [hrearr, hass]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, familyKet, Finset.prod_mul_distrib,
        Finset.mul_sum, probeSc]
      apply Finset.sum_congr rfl
      intro z _
      have hu_portIn (j : B.I1) (r' : Fin (B.k1 j + 1)) :
          (vOf u ∘ Sum.inr) (B.embPortInR j r') = u ⟨j, .inl (.inl r')⟩ := rfl
      have hu_catR (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (k : Fin (2 ^ (B.k1 j + 1))) :
          (vOf u ∘ Sum.inr) (B.embCatR j m' k) = u ⟨j, .inr (m', posOfFin k)⟩ := rfl
      have hu_pr (p : B.ProbeIdx) (q : Fin 4) : (vOf u ∘ Sum.inr) (B.embProbe p q) = c (B.embProbe p q) := rfl
      simp_rw [hu_portIn, hu_catR, hu_pr]
      ring
    rw [hslice_eq, ← linearRun_apply, map_smul, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul, linearRun_apply,
      familyProgram_run_ket]
    -- Contract each right site `j : B.I1` inside each `z`-summand via `site_contract_ubell_first_phys`
    have hz_term (z : Y → Bool) :
        familyKet (fun j : B.I1 => ChoiBits (B.k1 j + 1)) (fun j =>
            run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
              (fun w =>
                (∏ m' : SignResource.Rows (B.k1 j),
                  (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                      false false m'.val).2 then
                    Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                  else 1) *
                  charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
                rightSiteAfterPortOut B j z w))
            (v₀ ∘ eR ∘ Sum.inl) =
          (∏ j : B.I1,
            siteScalar (B.k1 j) (aMid ∘ B.var1 j)
              (fun r' => c (B.embPortInR j r'))
              (fun r' => c (B.embPortOutR j r'))
              (fun m' v => Bank.eval (B.probeErr j m' v) c)
              (fun m' u => c (B.embCatR j m' u))) *
          Slots.phase B.c1 *
          Slots.phase (Bank.eval B.st1.bank (fun y => xor (z y) (aMid y))) *
          charY zR (fun y => xor (z y) (aMid y)) *
          charY dOutR (fun y => xor (z y) (aMid y)) := by
      unfold familyKet
      let xR : Y → Bool := fun y => xor (z y) (aMid y)
      have hsite (j : B.I1) :
          run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
            (fun w =>
              (∏ m' : SignResource.Rows (B.k1 j),
                (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                    false false m'.val).2 then
                  Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                else 1) *
                charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
              rightSiteAfterPortOut B j z w)
            (fun w => (v₀ ∘ eR ∘ Sum.inl) ⟨j, w⟩) =
          siteScalar (B.k1 j) (aMid ∘ B.var1 j)
              (fun r' => c (B.embPortInR j r'))
              (fun r' => c (B.embPortOutR j r'))
              (fun m' v => Bank.eval (B.probeErr j m' v) c)
              (fun m' u => c (B.embCatR j m' u)) *
            Slots.phase ((List.ofFn (xR ∘ B.var1 j)).all id) *
            wordLiveReadSign (B.k1 j) (xR ∘ B.var1 j) (fun m' =>
              q0 (B.k1 j + 1) (fun v => xor (c (B.embCatR j m' v))
                (lin (cKappaA (B.k1 j + 1) (TrackC2.rowOdd m'))
                  (fun w => Bank.eval (B.probeErr j m' w) c) v))) *
            charY (fun r' => c (B.embPortOutR j r')) (xR ∘ B.var1 j) := by
        have hflip : flipWord (xR ∘ B.var1 j) (aMid ∘ B.var1 j) = z ∘ B.var1 j := by
          funext r'
          simp only [flipWord, Function.comp_apply, xR]
          cases z (B.var1 j r') <;> cases aMid (B.var1 j r') <;> rfl
        have hsh : rightSiteAfterShift B j z = fun w =>
            rightSiteAfterUBell B j (shiftPortIn w (flipWord (xR ∘ B.var1 j) (aMid ∘ B.var1 j))) := by
          funext w
          simp only [rightSiteAfterShift, hflip]
        have hmain := site_contract_ubell_first_phys (B.k1 j) (xR ∘ B.var1 j) (aMid ∘ B.var1 j)
          (fun m' v => Bank.eval (B.probeErr j m' v) c) (fun w => c (.inl ⟨.inr j, w⟩))
        change run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
            (fun w =>
              (∏ m' : SignResource.Rows (B.k1 j),
                (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                    false false m'.val).2 then
                  Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                else 1) *
                charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
              rightSiteAfterPortOut B j z w)
            (fun w => c (.inl ⟨.inr j, w⟩)) = _
        simpa only [rightSiteAfterPortOut, hsh, rightSiteAfterUBell,
          PairBlock.embPortInR, PairBlock.embPortOutR, PairBlock.embCatR] using hmain
      simp_rw [hsite, Finset.prod_mul_distrib]
      rw [prod_p1_phase B xR, prod_wordLiveReadSign_eq_charY_zCatR B c xR, prod_portOutR_charY B c xR]
      dsimp only [xR, zR, dOutR]
      ring
    -- Re-sum over `z : Y → Bool` into `clifford_teleport_exact`
    let Φ₁ : Ket Y := fun z =>
      pauliXZ aMid bMid φ₁ z *
        Slots.phase (Bank.eval B.st1.bank (fun y => xor (z y) (aMid y))) *
        charY zR (fun y => xor (z y) (aMid y)) *
        charY dOutR (fun y => xor (z y) (aMid y))
    let teleOp (φ : Ket Y) : Ket ((Y ⊕ Y) ⊕ Y) :=
      run (parallel (bellMeasure Y) ([] : Program Y))
        (relabel (Equiv.sumAssoc Y Y Y).symm
          (tensor φ (run (prepChoi B.st1.boundary) (Relay.vacuum (Y ⊕ Y)))))
    have htele_smul (sc : ℂ) (φ : Ket Y) : teleOp (sc • φ) = sc • teleOp φ := by
      dsimp only [teleOp]
      rw [tensor_smul_left_k, relabel_smul_k, ← linearRun_apply, map_smul, linearRun_apply]
    have htele_sum (s : Finset (Y → Bool)) (g : (Y → Bool) → Ket Y) :
        teleOp (∑ z ∈ s, g z) = ∑ z ∈ s, teleOp (g z) := by
      dsimp only [teleOp]
      rw [tensor_sum_left_k, relabel_sum_k, ← linearRun_apply, map_sum]
      simp only [linearRun_apply]
    have hsum_tele :
        (∑ z : Y → Bool,
            pauliXZ aMid bMid φ₁ z * outAfterBell B z (Sum.elim (Sum.elim β₁ α₁) y_out) *
              familyKet (fun j : B.I1 => ChoiBits (B.k1 j + 1)) (fun j =>
                run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
                  (fun w =>
                    (∏ m' : SignResource.Rows (B.k1 j),
                      (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                          false false m'.val).2 then
                        Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                      else 1) *
                      charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
                    rightSiteAfterPortOut B j z w))
                (v₀ ∘ eR ∘ Sum.inl)) =
          ((∏ j : B.I1,
              siteScalar (B.k1 j) (aMid ∘ B.var1 j)
                (fun r' => c (B.embPortInR j r'))
                (fun r' => c (B.embPortOutR j r'))
                (fun m' v => Bank.eval (B.probeErr j m' v) c)
                (fun m' u => c (B.embCatR j m' u))) *
            Slots.phase B.c1) *
          teleOp Φ₁ (Sum.elim (Sum.elim β₁ α₁) y_out) := by
      have hΦ₁_tele : teleOp Φ₁ = ∑ z : Y → Bool, Φ₁ z • teleOp (basis z) := by
        conv_lhs => rw [ket_eq_sum_basis_k Φ₁, htele_sum]
        exact Finset.sum_congr rfl fun z _ => htele_smul (Φ₁ z) (basis z)
      rw [hΦ₁_tele]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [hz_term z]
      dsimp only [Φ₁, teleOp, outAfterBell]
      ring
    rw [show (∑ z : Y → Bool,
        pauliXZ aMid bMid φ₁ z * outAfterBell B z (Sum.elim (Sum.elim β₁ α₁) y_out) *
          familyKet (fun j : B.I1 => ChoiBits (B.k1 j + 1)) (fun j =>
            run (siteRowProg (B.k1 j) fun m' => cKappa (B.k1 j + 1) (TrackC2.rowOdd m'))
              (fun w =>
                (∏ m' : SignResource.Rows (B.k1 j),
                  (if (controlWord (B.k1 j + 1) (flipWord (fun r' => w (.inl (.inl r'))) (aMid ∘ B.var1 j))
                      false false m'.val).2 then
                    Slots.phase (qA (B.k1 j + 1) (TrackC2.rowOdd m') (fun u => w (.inr (m', posOfFin u))))
                  else 1) *
                  charY (fun v => Bank.eval (B.probeErr j m' v) c) (fun u => w (.inr (m', posOfFin u)))) *
                rightSiteAfterPortOut B j z w))
            (v₀ ∘ liftYEquiv B (rightSitesEquiv B) ∘ Sum.inl)) = _ from hsum_tele]
    have htele := clifford_teleport_exact B.st1.boundary Φ₁ α₁ β₁ y_out
    rw [show teleOp Φ₁ (Sum.elim (Sum.elim β₁ α₁) y_out) = _ from htele]
    have hΦ₁_eq :
        Φ₁ = (charY dOutR aMid * charY zR aMid) •
          pauliXZ aMid (fun w => xor (xor (bMid w) (dOutR w)) (zR w))
            (NativeBank.action B.st1.bank φ₁) := by
      funext z
      simp only [Φ₁, pauliXZ, NativeBank.action, Pi.smul_apply, smul_eq_mul,
        charY_xor_right, charY_xor_left]
      ring
    rw [hΦ₁_eq, pauliXZ_smul_k, ← linearRun_apply, map_smul, linearRun_apply,
      Pi.smul_apply, smul_eq_mul, pauliXZ_comp, ← linearRun_apply, map_smul, linearRun_apply,
      Pi.smul_apply, smul_eq_mul]
    have hX1 : (fun y => xor (α₁ y) (aMid y)) = (fun w => xor (aMid w) (α₁ w)) := by
      funext w; exact Bool.xor_comm _ _
    have hZ1 : (fun y => xor (β₁ y) (xor (xor (bMid y) (dOutR y)) (zR y))) =
        (fun w => xor (bMid w) (xor (zR w) (xor (dOutR w) (β₁ w)))) := by
      funext w
      cases β₁ w <;> cases bMid w <;> cases dOutR w <;> cases zR w <;> rfl
    rw [hX1, hZ1, B.st1.table.conj]
    simp only [Pi.smul_apply, smul_eq_mul]
    -- Match outgoing Pauli frames via `eval_pair_frame_A` and `eval_pair_frame_B`
    have hframeA :
        (fun y => xor (lin B.st1.table.U (fun w => xor (aMid w) (α₁ w)) y)
            (lin B.st1.table.A (fun w => xor (bMid w) (xor (zR w) (xor (dOutR w) (β₁ w)))) y)) =
          (fun y => xor (lin B.pairN aIn y) (Bank.eval (B.pairDeltaA y) c)) := by
      funext y
      exact (B.eval_pair_frame_A aIn c y).symm
    have hframeB :
        (fun y => xor (lin B.st1.table.V (fun w => xor (aMid w) (α₁ w)) y)
            (lin B.st1.table.B (fun w => xor (bMid w) (xor (zR w) (xor (dOutR w) (β₁ w)))) y)) =
          (fun y => xor (lin B.pairP aIn y) (Bank.eval (B.pairDeltaB y) c)) := by
      funext y
      exact (B.eval_pair_frame_B aIn c y).symm
    rw [hframeA, hframeB]
    -- Transport all scalar terms from `c` to `c₀` (independent of `OutPost`)
    have hβ₁_eq : β₁ = (fun y => c₀ (B.embInPost y)) := rfl
    have hα₁_eq : α₁ = (fun y => c₀ (B.embOutPort y)) := rfl
    have hzL_eq : (fun y => Bank.eval (B.zCatL y) c) = (fun y => Bank.eval (B.zCatL y) c₀) :=
      funext fun y => eval_zCatL_indep_outPost B c c₀ hc_agree y
    have hzL_pt (y : Y) : Bank.eval (B.zCatL y) c = Bank.eval (B.zCatL y) c₀ :=
      congrFun hzL_eq y
    have hpoL_eq : (fun y => Bank.eval (portOutLSum B y) c) = (fun y => Bank.eval (portOutLSum B y) c₀) := by
      funext y
      simp only [portOutLSum, eval_sum_map]
      generalize (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList = ls
      induction ls with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.foldr_cons, ih]; congr 1; split_ifs
        · simp only [Bank.eval_lit]; exact hc_agree (.inl ⟨.inl a.1, .inl (.inr a.2)⟩)
        · rfl
    have hpoL_pt (y : Y) : Bank.eval (portOutLSum B y) c = Bank.eval (portOutLSum B y) c₀ :=
      congrFun hpoL_eq y
    have hzR_eq : zR = (fun y => Bank.eval (B.zCatR y) c₀) :=
      funext fun y => eval_zCatR_indep_outPost B c c₀ hc_agree y
    have hdOutR_eq : dOutR = (fun y => Bank.eval (B.portOutRSum y) c₀) :=
      funext fun y => eval_portOutRSum_indep_outPost B c c₀ hc_agree y
    have haMid_eq : aMid = aMidFn B aIn c₀ := by
      unfold aMid aMidFn; funext y; simp_rw [hzL_pt]; rfl
    have hbMid_eq : bMid = bMidFn B aIn c₀ := by
      unfold bMid bMidFn; funext y; simp_rw [hzL_pt]; rfl
    have hleftSc_eq : leftScalar B aIn bIn β₀ c = leftScalar B aIn bIn β₀ c₀ := by
      unfold leftScalar; simp_rw [hzL_pt, hpoL_pt]; rfl
    have hprobeSc_eq :
        probeSc = (1 / 4 : ℂ) ^ Fintype.card B.ProbeIdx *
          ∏ p : B.ProbeIdx, Slots.phase (c₀ (B.embProbe p 1) && c₀ (B.embProbe p 2)) := rfl
    have hrightSiteSc_eq :
        (∏ j : B.I1,
          siteScalar (B.k1 j) (aMid ∘ B.var1 j)
            (fun r' => c (B.embPortInR j r'))
            (fun r' => c (B.embPortOutR j r'))
            (fun m' v => Bank.eval (B.probeErr j m' v) c)
            (fun m' u => c (B.embCatR j m' u))) =
        (∏ j : B.I1,
          siteScalar (B.k1 j) (aMidFn B aIn c₀ ∘ B.var1 j)
            (fun r' => c₀ (B.embPortInR j r'))
            (fun r' => c₀ (B.embPortOutR j r'))
            (fun m' v => Bank.eval (B.probeErr j m' v) c₀)
            (fun m' u => c₀ (B.embCatR j m' u))) := by
      apply Finset.prod_congr rfl
      intro j _
      have h1 : (fun r' => c (B.embPortInR j r')) = (fun r' => c₀ (B.embPortInR j r')) :=
        funext fun r' => hc_agree (.inl ⟨.inr j, .inl (.inl r')⟩)
      have h2 : (fun r' => c (B.embPortOutR j r')) = (fun r' => c₀ (B.embPortOutR j r')) :=
        funext fun r' => hc_agree (.inl ⟨.inr j, .inl (.inr r')⟩)
      have h3 : (fun m' v => Bank.eval (B.probeErr j m' v) c) =
          (fun m' v => Bank.eval (B.probeErr j m' v) c₀) :=
        funext fun m' => funext fun v => eval_probeErr_indep_outPost B c c₀ hc_agree j m' v
      have h4 : (fun m' u => c (B.embCatR j m' u)) = (fun m' u => c₀ (B.embCatR j m' u)) :=
        funext fun m' => funext fun u => hc_agree (.inl ⟨.inr j, .inr (m', posOfFin u)⟩)
      rw [haMid_eq, h1, h2, h3, h4]
    have hcond₀ : (∀ w : B.LeftCatWire, c₀ (B.embCopyL w) = c₀ (B.embCatL w.1 w.2.1 w.2.2)) ∧
        (∀ y : Y, c₀ (B.embInPreCopy y) = c₀ (B.embInPre y)) :=
      ⟨hcopy_iff.mp hcond.1, hinpre_iff.mp hcond.2⟩
    rw [hleftSc_eq, hprobeSc_eq, hrightSiteSc_eq, haMid_eq, hbMid_eq, hα₁_eq, hβ₁_eq, hzR_eq, hdOutR_eq]
    change _ = pairScalar B aIn bIn β₀ r *
      pauliXZ _ _ (run B.st1.boundary (NativeBank.action B.st1.bank φ₁)) y_out
    unfold pairScalar
    dsimp only [c₀]
    rw [ite_eq_left hcond₀]
    unfold leftScalar aMidFn bMidFn
    ring
  · -- Negative branch: `¬ (hCopyCond B c ∧ hInPreCond B c)`
    have hzero_slice :
        Spectator.slice
            (relabel eR.symm
              (diagOp (term3F B aIn)
                (diagOp (swInPreF B)
                  (run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) mid))))))
            (v₀ ∘ eR ∘ Sum.inr) = 0 := by
      funext u
      change Slots.phase (term3F B aIn (vOf u)) *
          (Slots.phase (swInPreF B (vOf u)) *
            run (bndProbes B) (diagOp (swProbeF B) (run (cPre5Y B) mid)) (vOf u)) = 0
      rw [pair_stepB_probes B mid midNP hmid_vac (vOf u), hvOf_np_eval u, ite_eq_right hcond,
        mul_zero, mul_zero, mul_zero]
    rw [hzero_slice, ← linearRun_apply, map_zero]
    have hnot₀ : ¬((∀ w : B.LeftCatWire, c₀ (B.embCopyL w) = c₀ (B.embCatL w.1 w.2.1 w.2.2)) ∧
        (∀ y : Y, c₀ (B.embInPreCopy y) = c₀ (B.embInPre y))) :=
      fun h => hcond ⟨hcopy_iff.mpr h.1, hinpre_iff.mpr h.2⟩
    unfold pairScalar
    dsimp only [c₀]
    rw [ite_eq_right hnot₀, zero_mul]
    rfl

/-- Ambient-bank corollary of `pairBlock_contract`: when `aInPoly`/`bInPoly` evaluate to
`aIn`/`bIn` on any fixed ambient prefix, running `pairBankPoly` on a slice agreeing with that
prefix contracts identically. -/
theorem pairBlock_contract_ambient {W_amb : Type}
    (inEmb : B.PairCore → W_amb) (yInEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb)
    (aIn bIn β₀ : Y → Bool) (r : PairRest B → Bool) (y_out : Y → Bool)
    (uOf : (Y ⊕ B.PairCore → Bool) → (W_amb → Bool))
    (hIn : ∀ v w, uOf v (inEmb w) = v (.inr w))
    (hY : ∀ v y, uOf v (yInEmb y) = v (.inl y))
    (hA : ∀ v y, Bank.eval (aInPoly y) (uOf v) = aIn y)
    (hB : ∀ v y, Bank.eval (bInPoly y) (uOf v) = bIn y)
    (ψ : Ket Y) :
    let c : B.PairCore → Bool := Sum.elim r y_out ∘ (pairCoreSplit B).symm
    let ambAction : Ket (Y ⊕ B.PairCore) → Ket (Y ⊕ B.PairCore) :=
      fun φ v => Slots.phase (Bank.eval (B.pairBankPoly inEmb yInEmb aInPoly bInPoly) (uOf v)) * φ v
    run (pairBoundary B)
        (ambAction (run (pairBefore B) (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B))))
        (Sum.elim β₀ c) =
      pairScalar B aIn bIn β₀ r *
        pauliXZ
          (fun y => xor (lin B.pairN aIn y) (Bank.eval (B.pairDeltaA y) c))
          (fun y => xor (lin B.pairP aIn y) (Bank.eval (B.pairDeltaB y) c))
          (CliffordChain.action B.st1.toCliffordStep
            (CliffordChain.action B.st0.toCliffordStep ψ))
          y_out := by
  intro c ambAction
  let bank := B.pairBankPoly Sum.inr Sum.inl
    (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
  have hamb_eq : ambAction = NativeBank.action bank := by
    funext φ v
    simp only [ambAction, NativeBank.action]
    congr 2
    rw [eval_pairBankPoly_eq B inEmb yInEmb aInPoly bInPoly (uOf v)]
    have ha : (fun y => (polyConst (Bank.eval (aInPoly y) (uOf v)) : Bank.Poly (Y ⊕ B.PairCore))) =
        fun y => polyConst (aIn y) :=
      funext fun y => congrArg (fun b => (polyConst b : Bank.Poly (Y ⊕ B.PairCore))) (hA v y)
    have hb : (fun y => (polyConst (Bank.eval (bInPoly y) (uOf v)) : Bank.Poly (Y ⊕ B.PairCore))) =
        fun y => polyConst (bIn y) :=
      funext fun y => congrArg (fun b => (polyConst b : Bank.Poly (Y ⊕ B.PairCore))) (hB v y)
    have hv : Sum.elim (uOf v ∘ yInEmb) (uOf v ∘ inEmb) = v := by
      funext z
      cases z with
      | inl y => exact hY v y
      | inr w => exact hIn v w
    rw [ha, hb, hv]
  rw [hamb_eq]
  exact pairBlock_contract B ψ aIn bIn β₀ r y_out

end ContractionPartB

end
end DepthReduction.Efficient.TrackC2.PairKernel


