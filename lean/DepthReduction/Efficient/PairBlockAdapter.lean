module

public import DepthReduction.Efficient.PairBlockKernel
public import DepthReduction.Efficient.UnswitchedPassCore
public import DepthReduction.Efficient.TerminalCollapse32Core

/-! # Adapter from `PairBlockKernel` into `UnswitchedPassCore.BlockKernel`

Factors `PairKernel.pairBefore` and `PairKernel.pairBoundaryCore` onto `PairRest B`
(leaving the output register `Y` untouched), adapts `B.pairBankPoly`, `B.pairDeltaA`,
and `B.pairDeltaB` onto `PairRest B`, packages the result as
`pairBlockKernel B : PassCore.BlockKernel Y`, and proves all 9 size/length/degree bounds
matching `TrackC2AssemblyCore.PairKernelProvider`. -/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.PairAdapter

open Circuit NativeBank
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel scatter_clifford)
open Catalyst Encoding SignResource
open Pairing.RoundLayout (ChoiBits ParallelChoi parallelChoiState)
open Efficient.PolyAlg (polyConst eval_polyConst polyMap eval_polyMap degree_polyMap length_polyMap)
open Efficient.CliffordLink (PauliTable pauliXZ lin allHLayer allHLayer_clifford
  bellMeasure bellMeasure_clifford)
open Efficient.FamilyCirc (familyProgram familyProgram_clifford
  liftProgram liftProgram_clifford liftProgram_run_slice
  FixedOn nil_fixedOn parallel_fixedOn_inl parallel_fixedOn_inr familyProgram_pauliTable_fixedOn)
open Efficient.TrackC2.PairKernel
open Efficient.TrackC2.PassCore
open Efficient.TrackC2.Collapse32Core

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-! ## 0. Local circuit, `DecidableEq`, and equivalence-restriction helpers -/

section Helpers

def castProgram {W : Type} {d₁ d₂ : DecidableEq W} (p : @Program W d₁) : @Program W d₂ :=
  (Subsingleton.elim d₁ d₂) ▸ p

theorem castProgram_clifford {W : Type} {d₁ d₂ : DecidableEq W} {p : @Program W d₁}
    (hp : @IsClifford W d₁ p) : @IsClifford W d₂ (castProgram p) := by
  cases Subsingleton.elim d₁ d₂
  exact hp

theorem run_castProgram {W : Type} {d₁ d₂ : DecidableEq W} (p : @Program W d₁) (ψ : Ket W) :
    @Circuit.run W d₂ (castProgram p) ψ = @Circuit.run W d₁ p ψ := by
  cases Subsingleton.elim d₁ d₂
  rfl

def castPauliTable {W : Type} [hf : Fintype W] {d₁ d₂ : DecidableEq W}
    {K : @Program W d₁} (t : @PauliTable W hf d₁ K) :
    @PauliTable W hf d₂ (castProgram K) :=
  (Subsingleton.elim d₁ d₂) ▸ t

theorem fixedOn_castPauliTable {W : Type} [hf : Fintype W] {d₁ d₂ : DecidableEq W}
    {K : @Program W d₁} {t : @PauliTable W hf d₁ K} {w : W}
    (h : @FixedOn W hf d₁ K t w) :
    @FixedOn W hf d₂ (castProgram K) (castPauliTable t) w := by
  cases Subsingleton.elim d₁ d₂
  exact h

private theorem parallel_nil_append {A B : Type} [DecidableEq A] [DecidableEq B]
    (p q : Program A) :
    parallel (p ++ q) ([] : Program B) = parallel p ([] : Program B) ++ parallel q ([] : Program B) := by
  have pad (z : Program A) :
      parallel z ([] : Program B) = z.map (parallelLayer · (idle : Layer B)) := by
    cases z <;> rfl
  simp only [pad, List.map_append]

private theorem run_parallel_left_eval {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel p ([] : Program B)) ψ x =
      run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem ket_eq_sum_basis {X : Type} [Fintype X] [DecidableEq X] (ψ : Ket X) :
    ψ = ∑ x : X → Bool, ψ x • basis x := by
  funext z
  simp [basis, Finset.sum_apply, mul_ite]

private theorem relabel_basis {A B : Type} [DecidableEq A] [DecidableEq B]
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

private theorem relabel_sum {A B : Type} (e : A ≃ B) {ι : Type} (s : Finset ι) (f : ι → Ket A) :
    relabel e (∑ i ∈ s, f i) = ∑ i ∈ s, relabel e (f i) := by
  funext b
  simp [relabel, Finset.sum_apply]

private theorem relabel_smul {A B : Type} (e : A ≃ B) (c : ℂ) (ψ : Ket A) :
    relabel e (c • ψ) = c • relabel e ψ := by
  funext b
  rfl

/-- Complement of an active register `A` inside `U` when `eBig : A ⊕ R ≃ W` leaves `V` untouched. -/
abbrev RestrictRest {A R U V W : Type} (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W) : Type :=
  { u : U // (eBig.symm (eFull (.inl u))).isRight = true }

def restrictToU {A R U V W : Type} (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v)) (a : A) : U :=
  match h : eFull.symm (eBig (.inl a)) with
  | .inl u => u
  | .inr v => False.elim (hdisj a v (by rw [← Equiv.apply_symm_apply eFull (eBig (.inl a)), h]))

private theorem restrictToU_spec {A R U V W : Type} (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v)) (a : A) :
    eFull (.inl (restrictToU eFull eBig hdisj a)) = eBig (.inl a) := by
  unfold restrictToU
  split
  next u hu => rw [← hu, Equiv.apply_symm_apply]
  next v hv => exact False.elim (hdisj a v (by rw [← Equiv.apply_symm_apply eFull (eBig (.inl a)), hv]))

def restrictInvAux {A R U V W : Type} (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (u : U) : ∀ (x : A ⊕ R), x = eBig.symm (eFull (.inl u)) → A ⊕ RestrictRest eFull eBig
  | .inl a, _ => .inl a
  | .inr _, h => .inr ⟨u, by simp [← h]⟩

/-- Restrict an equivalence `eBig : A ⊕ R ≃ W` onto `U` whenever `eBig (.inl a)` avoids `eFull (.inr v)`. -/
def restrictEquiv {A R U V W : Type} (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v)) :
    A ⊕ RestrictRest eFull eBig ≃ U where
  toFun
    | .inl a => restrictToU eFull eBig hdisj a
    | .inr u => u.val
  invFun u := restrictInvAux eFull eBig u (eBig.symm (eFull (.inl u))) rfl
  left_inv := by
    rintro (a | ⟨u, hu⟩)
    · dsimp only
      have h : eBig.symm (eFull (.inl (restrictToU eFull eBig hdisj a))) = .inl a := by
        rw [restrictToU_spec, Equiv.symm_apply_apply]
      have go : ∀ (x : A ⊕ R) (hx : x = eBig.symm (eFull (.inl (restrictToU eFull eBig hdisj a)))),
          restrictInvAux eFull eBig (restrictToU eFull eBig hdisj a) x hx = .inl a := by
        intro x hx
        cases x with
        | inl a' => exact congrArg Sum.inl (Sum.inl.inj (hx.trans h))
        | inr r => cases hx.trans h
      exact go _ rfl
    · dsimp only
      have go : ∀ (x : A ⊕ R) (hx : x = eBig.symm (eFull (.inl u))),
          restrictInvAux eFull eBig u x hx = .inr ⟨u, hu⟩ := by
        intro x hx
        cases x with
        | inl a => simp [← hx] at hu
        | inr r => rfl
      exact go _ rfl
  right_inv := by
    intro u
    dsimp only
    have go : ∀ (x : A ⊕ R) (hx : x = eBig.symm (eFull (.inl u))),
        (match restrictInvAux eFull eBig u x hx with
         | .inl a => restrictToU eFull eBig hdisj a
         | .inr u' => u'.val) = u := by
      intro x hx
      cases x with
      | inl a =>
        dsimp only [restrictInvAux]
        have heq : eFull (.inl (restrictToU eFull eBig hdisj a)) = eFull (.inl u) := by
          rw [restrictToU_spec, hx, Equiv.apply_symm_apply]
        exact Sum.inl.inj (eFull.injective heq)
      | inr r => rfl
    exact go _ rfl

/-- Generic intertwining lemma for a `liftProgram` restricted away from a spectator register `V`. -/
private theorem liftProgram_parallel_nil_eq
    {A R' R U V W : Type}
    [DecidableEq A] [DecidableEq R'] [Fintype R'] [DecidableEq R] [Fintype R]
    [DecidableEq U] [DecidableEq V] [Fintype V] [DecidableEq W]
    (eFull : U ⊕ V ≃ W)
    (eRest : A ⊕ R' ≃ U)
    (eBig : A ⊕ R ≃ W)
    (hA : ∀ a : A, eFull (.inl (eRest (.inl a))) = eBig (.inl a))
    (p : Program A) (φ : Ket W) :
    run (parallel (liftProgram eRest p) ([] : Program V)) (relabel eFull.symm φ) =
      relabel eFull.symm (run (liftProgram eBig p) φ) := by
  funext u
  rw [run_parallel_left_eval, liftProgram_run_slice]
  change run p _ _ = run (liftProgram eBig p) φ (u ∘ eFull.symm)
  rw [liftProgram_run_slice]
  congr 1
  · funext x
    dsimp only [Spectator.slice, relabel]
    apply congrArg φ
    funext w
    simp only [Function.comp_apply]
    cases hwB : eBig.symm w with
    | inl a =>
      have hw : w = eBig (.inl a) := by rw [← hwB, Equiv.apply_symm_apply]
      have hwF : eFull.symm w = .inl (eRest (.inl a)) := by
        rw [hw, ← hA a, Equiv.symm_apply_apply]
      simp [hwF]
    | inr r =>
      have hw : w = eBig (.inr r) := by rw [← hwB, Equiv.apply_symm_apply]
      cases hwF : eFull.symm w with
      | inr v =>
        have heq : eFull.symm (eBig (.inr r)) = .inr v := by rw [← hw, hwF]
        simp [heq]
      | inl u₀ =>
        cases hu₀ : eRest.symm u₀ with
        | inl a =>
          exfalso
          have hu : u₀ = eRest (.inl a) := by rw [← hu₀, Equiv.apply_symm_apply]
          have hw' : w = eBig (.inl a) := by
            calc w = eFull (.inl u₀) := by rw [← hwF, Equiv.apply_symm_apply]
              _ = eFull (.inl (eRest (.inl a))) := by rw [hu]
              _ = eBig (.inl a) := hA a
          have hbad := eBig.injective (hw.symm.trans hw')
          cases hbad
        | inr r' =>
          have hu : u₀ = eRest (.inr r') := by rw [← hu₀, Equiv.apply_symm_apply]
          have heq : eFull.symm (eBig (.inr r)) = .inl (eRest (.inr r')) := by
            rw [← hw, hwF, hu]
          simp [heq, hu₀]
  · funext a
    simp only [Function.comp_apply]
    rw [← hA a, Equiv.symm_apply_apply]

/-- Lift `p : Program A` into `U` via the restriction of `eBig : A ⊕ R ≃ W`. -/
def restrictProgram
    {A R U V W : Type} [DecidableEq A] [Fintype U] [DecidableEq U]
    (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v))
    (p : Program A) : Program U :=
  liftProgram (restrictEquiv eFull eBig hdisj) p

private theorem restrictProgram_clifford
    {A R U V W : Type} [DecidableEq A] [Fintype U] [DecidableEq U]
    (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v))
    {p : Program A} (hp : IsClifford p) :
    IsClifford (restrictProgram eFull eBig hdisj p) :=
  liftProgram_clifford _ hp

private theorem restrictProgram_eq
    {A R U V W : Type}
    [DecidableEq A] [DecidableEq R] [Fintype R]
    [Fintype U] [DecidableEq U] [DecidableEq V] [Fintype V] [DecidableEq W]
    (eFull : U ⊕ V ≃ W) (eBig : A ⊕ R ≃ W)
    (hdisj : ∀ a v, eBig (.inl a) ≠ eFull (.inr v))
    (p : Program A) (φ : Ket W) :
    run (parallel (restrictProgram eFull eBig hdisj p) ([] : Program V)) (relabel eFull.symm φ) =
      relabel eFull.symm (run (liftProgram eBig p) φ) :=
  liftProgram_parallel_nil_eq eFull (restrictEquiv eFull eBig hdisj) eBig
    (fun a => restrictToU_spec eFull eBig hdisj a) p φ

end Helpers

/-! ## 1. Factoring `pairBefore` onto `Y ⊕ PairRest B` -/

section BeforeRest

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-- Combined equivalence `(Y ⊕ PairRest B) ⊕ Y ≃ Y ⊕ B.PairCore`. -/
def pairFullEquiv : (Y ⊕ PairRest B) ⊕ Y ≃ Y ⊕ B.PairCore :=
  (Equiv.sumAssoc Y (PairRest B) Y).trans
    (Equiv.sumCongr (Equiv.refl Y) (pairCoreSplit B))

theorem disj_leftCatCopy :
    ∀ (a : LeftCatCopy B) (v : Y),
      (liftYEquiv B (leftCatCopyEquiv B)) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro ⟨⟨i, m⟩, u | u⟩ v h <;> cases h

theorem disj_inPrePair :
    ∀ (a : Y ⊕ Y) (v : Y),
      (liftYEquiv B (inPrePairEquiv B)) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro (y | y) v h <;> cases h

theorem disj_leftPortIn :
    ∀ (a : Y ⊕ LeftPortInWire B) (v : Y),
      (leftPortInEquiv B) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro (y | ⟨i, r⟩) v h <;> cases h

theorem disj_pairCore :
    ∀ (a : ParallelChoi B.catArity) (v : Y),
      (liftYEquiv B (pairCoreEquiv B)) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro c v h; cases h

theorem disj_inBell :
    ∀ (a : Y ⊕ Y) (v : Y),
      (inBellEquiv B) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro (y | y) v h <;> cases h

theorem disj_rightPortIn :
    ∀ (a : Y ⊕ RightPortInWire B) (v : Y),
      (rightPortInEquiv B) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro (y | ⟨j, r'⟩) v h <;> cases h

theorem disj_outBell :
    ∀ (a : Y ⊕ Y) (v : Y),
      (outBellEquiv B) (.inl a) ≠ pairFullEquiv B (.inr v) := by
  rintro (y | y) v h <;> cases h

/-- Step 1 of `pairBeforeRest`: `cKappaInv` on `Cat_L` and `H` on `Copy_L`. -/
def pairBeforeStep1Rest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (liftYEquiv B (leftCatCopyEquiv B)) (disj_leftCatCopy B)
    (familyProgram (LeftRowPairWire B) fun im =>
      parallel (UnswitchedCatalyst.cKappaInv (B.k0 im.1 + 1) (TrackC2.rowOdd im.2))
        [allHLayer (Fin (2 ^ (B.k0 im.1 + 1)))])

/-- Step 2 of `pairBeforeRest`: `H` on `InPre` and `H` on `InPreCopy`. -/
def pairBeforeStep2Rest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (liftYEquiv B (inPrePairEquiv B)) (disj_inPrePair B)
    (parallel [allHLayer Y] [allHLayer Y])

/-- Scatter `Y_in → PortIn_L` on `Y ⊕ PairRest B`. -/
def pairBeforeScatterLRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (leftPortInEquiv B) (disj_leftPortIn B)
    [Scatter.layer (fun ir : LeftPortInWire B => some (B.var0 ir.1 ir.2))]

/-- Parallel `H` on `PortOut_L` on `Y ⊕ PairRest B`. -/
def pairBeforePortOutHLRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (liftYEquiv B (pairCoreEquiv B)) (disj_pairCore B)
    (familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
      match c with
      | .inl i => sitePortOutHProg (B.k0 i)
      | .inr _ => [])

/-- Coherent Bell measurement on `(Y_in, InPort)` on `Y ⊕ PairRest B`. -/
def pairBeforeBellLRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (inBellEquiv B) (disj_inBell B) (bellMeasure Y)

/-- Step 3 of `pairBeforeRest`. -/
def pairBeforeStep3Rest : Program (Y ⊕ PairRest B) :=
  pairBeforeScatterLRest B ++ pairBeforePortOutHLRest B ++ pairBeforeBellLRest B

/-- Scatter `InPost → PortIn_R` on `Y ⊕ PairRest B`. -/
def pairBeforeScatterRRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (rightPortInEquiv B) (disj_rightPortIn B)
    [Scatter.layer (fun jr : RightPortInWire B => some (B.var1 jr.1 jr.2))]

/-- Parallel `H` on `PortOut_R` on `Y ⊕ PairRest B`. -/
def pairBeforePortOutHRRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (liftYEquiv B (pairCoreEquiv B)) (disj_pairCore B)
    (familyProgram (fun c : B.CatIdx => ChoiBits (B.catArity c)) fun c =>
      match c with
      | .inl _ => []
      | .inr j => sitePortOutHProg (B.k1 j))

/-- Coherent Bell measurement on `(InPost, OutPort)` on `Y ⊕ PairRest B`. -/
def pairBeforeBellRRest : Program (Y ⊕ PairRest B) :=
  restrictProgram (pairFullEquiv B) (outBellEquiv B) (disj_outBell B) (bellMeasure Y)

/-- Step 4 of `pairBeforeRest`. -/
def pairBeforeStep4Rest : Program (Y ⊕ PairRest B) :=
  pairBeforeScatterRRest B ++ pairBeforePortOutHRRest B ++ pairBeforeBellRRest B

/-- Factored pre-bank Clifford program on `Y ⊕ PairRest B` (leaving `B.embOutPost` untouched). -/
def pairBeforeRest : Program (Y ⊕ PairRest B) :=
  pairBeforeStep1Rest B ++ pairBeforeStep2Rest B ++ pairBeforeStep3Rest B ++ pairBeforeStep4Rest B

theorem pairBeforeRest_clifford : IsClifford (pairBeforeRest B) := by
  have h1 : IsClifford (pairBeforeStep1Rest B) :=
    restrictProgram_clifford _ _ _ <|
      familyProgram_clifford (LeftRowPairWire B) _ fun _ =>
        clifford_parallel _ _ (UnswitchedCatalyst.cKappaInv_clifford _ _) allHLayer_clifford
  have h2 : IsClifford (pairBeforeStep2Rest B) :=
    restrictProgram_clifford _ _ _ (clifford_parallel _ _ allHLayer_clifford allHLayer_clifford)
  have h3 : IsClifford (pairBeforeStep3Rest B) :=
    clifford_append
      (clifford_append
        (restrictProgram_clifford _ _ _ (scatter_clifford _))
        (restrictProgram_clifford _ _ _ <|
          familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
            cases c with
            | inl i => exact sitePortOutHProg_clifford (B.k0 i)
            | inr _ => simp [IsClifford]))
      (restrictProgram_clifford _ _ _ bellMeasure_clifford)
  have h4 : IsClifford (pairBeforeStep4Rest B) :=
    clifford_append
      (clifford_append
        (restrictProgram_clifford _ _ _ (scatter_clifford _))
        (restrictProgram_clifford _ _ _ <|
          familyProgram_clifford (fun c : B.CatIdx => ChoiBits (B.catArity c)) _ fun c => by
            cases c with
            | inl _ => simp [IsClifford]
            | inr j => exact sitePortOutHProg_clifford (B.k1 j)))
      (restrictProgram_clifford _ _ _ bellMeasure_clifford)
  exact clifford_append (clifford_append (clifford_append h1 h2) h3) h4

/-- Exact intertwining between `pairBeforeRest B` on `(Y ⊕ PairRest B) ⊕ Y` and
`pairBefore B` on `Y ⊕ B.PairCore`. -/
theorem pairBeforeRest_eq (φ : Ket (Y ⊕ B.PairCore)) :
    run (parallel (pairBeforeRest B) ([] : Program Y))
        (relabel (pairFullEquiv B).symm φ) =
      relabel (pairFullEquiv B).symm (run (pairBefore B) φ) := by
  unfold pairBeforeRest pairBeforeStep3Rest pairBeforeStep4Rest
    pairBefore pairBeforeStep3 pairBeforeStep4
  simp only [parallel_nil_append, run_append]
  rw [pairBeforeStep1Rest, pairBeforeStep1, restrictProgram_eq,
    pairBeforeStep2Rest, pairBeforeStep2, restrictProgram_eq,
    pairBeforeScatterLRest, pairBeforeScatterL, restrictProgram_eq,
    pairBeforePortOutHLRest, pairBeforePortOutHL, restrictProgram_eq,
    pairBeforeBellLRest, pairBeforeBellL, restrictProgram_eq,
    pairBeforeScatterRRest, pairBeforeScatterR, restrictProgram_eq,
    pairBeforePortOutHRRest, pairBeforePortOutHR, restrictProgram_eq,
    pairBeforeBellRRest, pairBeforeBellR, restrictProgram_eq]
  convert rfl

/-- Tensor-input form of `pairBeforeRest_eq` matching `PassCore.BlockKernel.contract`. -/
theorem pairBeforeRest_tensor_eq (φ : Ket Y) (χ : Ket B.PairCore) :
    run (parallel (pairBeforeRest B) ([] : Program Y))
        (relabel (Equiv.sumAssoc Y (PairRest B) Y).symm
          (tensor φ (relabel (pairCoreSplit B).symm χ))) =
      relabel (Equiv.sumAssoc Y (PairRest B) Y).symm
        (relabel (Equiv.sumCongr (Equiv.refl Y) (pairCoreSplit B).symm)
          (run (pairBefore B) (tensor φ χ))) := by
  have hinit :
      relabel (Equiv.sumAssoc Y (PairRest B) Y).symm
          (tensor φ (relabel (pairCoreSplit B).symm χ)) =
        relabel (pairFullEquiv B).symm (tensor φ χ) := rfl
  rw [hinit, pairBeforeRest_eq]
  rfl

end BeforeRest

/-! ## 2. Factoring `pairBoundaryCore` onto `PairRest B`, `PauliTable`, and `FixedOn` -/

section BoundaryRest

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-- Non-output auxiliary register of `PairRest B` (`PairRest B = ParallelChoi B.catArity ⊕ PairAuxRest B`). -/
abbrev PairAuxRest : Type :=
  B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ Y))

/-- Inner-link Hadamard program on `(Y ⊕ (Y ⊕ Y)) ⊕ Y` (`H` on `InPre` and `InPreCopy`). -/
def pairBoundaryInLink : Program ((Y ⊕ (Y ⊕ Y)) ⊕ Y) :=
  parallel
    (parallel ([] : Program Y) (parallel [allHLayer Y] ([] : Program Y)))
    [allHLayer Y]

/-- Post-bank boundary Clifford on `PairAuxRest B`: identical to `pairBoundaryAux B` with
`([] : Program Y)` in place of `([] : Program (Y ⊕ Y))` on `OutPort`. -/
def pairBoundaryAuxRest : Program (PairAuxRest B) :=
  parallel [allHLayer B.LeftCatWire]
    (parallel
      (pairBoundaryInLink (Y := Y))
      (parallel [allHLayer (B.ProbeIdx × Fin 4)] ([] : Program Y)))

/-- Post-bank boundary Clifford on `PairRest B`. -/
def pairBoundaryRest : Program (PairRest B) :=
  castProgram (parallel (pairBoundaryChoi B) (pairBoundaryAuxRest B))

theorem pairBoundaryAuxRest_clifford : IsClifford (pairBoundaryAuxRest B) :=
  clifford_parallel _ _ allHLayer_clifford
    (clifford_parallel _ _
      (clifford_parallel _ _
        (clifford_parallel _ _ (by simp [IsClifford])
          (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford])))
        allHLayer_clifford)
      (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford])))

theorem pairBoundaryRest_clifford : IsClifford (pairBoundaryRest B) :=
  castProgram_clifford
    (clifford_parallel _ _ (pairBoundaryChoi_clifford B) (pairBoundaryAuxRest_clifford B))

/-- Explicit `PauliTable` for `pairBoundaryAuxRest B`. -/
def pairBoundaryAuxRestTable : PauliTable (PairAuxRest B) (pairBoundaryAuxRest B) :=
  (PauliTable.allH B.LeftCatWire).parallel
    ((((PauliTable.nil Y).parallel ((PauliTable.allH Y).parallel (PauliTable.nil Y))).parallel
      (PauliTable.allH Y)).parallel
      ((PauliTable.allH (B.ProbeIdx × Fin 4)).parallel (PauliTable.nil Y)))

/-- Explicit `PauliTable` for `pairBoundaryRest B`. -/
def pairBoundaryRestTable : PauliTable (PairRest B) (pairBoundaryRest B) :=
  castPauliTable ((pairBoundaryChoiTable B).parallel (pairBoundaryAuxRestTable B))

theorem pairBoundaryRestTable_fixedOn_outPort (y : Y) :
    FixedOn (pairBoundaryRestTable B) (.inr (.inr (.inr (.inr y)))) :=
  fixedOn_castPauliTable <|
    parallel_fixedOn_inr <| parallel_fixedOn_inr <| parallel_fixedOn_inr <|
      parallel_fixedOn_inr (nil_fixedOn Y y)

theorem pairBoundaryRestTable_fixedOn_inPort (y : Y) :
    FixedOn (pairBoundaryRestTable B) (.inr (.inr (.inl (.inl (.inl y))))) :=
  fixedOn_castPauliTable <|
    parallel_fixedOn_inr <| parallel_fixedOn_inr <| parallel_fixedOn_inl <|
      parallel_fixedOn_inl <| parallel_fixedOn_inl (nil_fixedOn Y y)

theorem pairBoundaryRestTable_fixedOn_inPost (y : Y) :
    FixedOn (pairBoundaryRestTable B) (.inr (.inr (.inl (.inl (.inr (.inr y)))))) :=
  fixedOn_castPauliTable <|
    parallel_fixedOn_inr <| parallel_fixedOn_inr <| parallel_fixedOn_inl <|
      parallel_fixedOn_inl <| parallel_fixedOn_inr <| parallel_fixedOn_inr (nil_fixedOn Y y)

private theorem run_pairBoundaryCore_tensor
    (φC : Ket (ParallelChoi B.catArity)) (φA : Ket (PairAux B)) :
    run (pairBoundaryCore B) (tensor φC φA) =
      tensor (run (pairBoundaryChoi B) φC) (run (pairBoundaryAux B) φA) := by
  unfold pairBoundaryCore
  rw [run_append]
  have h1 : run (liftProgram (pairCoreEquiv B) (pairBoundaryChoi B)) (tensor φC φA) =
      tensor (run (pairBoundaryChoi B) φC) φA := by
    have hre : tensor φC φA = relabel (pairCoreEquiv B) (tensor φC φA) := rfl
    have hrun := @Circuit.rename_run (ParallelChoi B.catArity ⊕ PairAux B) B.PairCore
      instDecidableEqSum B.pairCoreDecEq (pairCoreEquiv B)
      (parallel (pairBoundaryChoi B) ([] : Program (PairAux B))) (tensor φC φA)
    rw [liftProgram, hre, hrun, parallel_run, run_nil]
    rfl
  rw [h1]
  have hswap : tensor (run (pairBoundaryChoi B) φC) φA =
      relabel (pairCoreAuxEquiv B) (tensor φA (run (pairBoundaryChoi B) φC)) := by
    funext w
    simp only [relabel, tensor, pairCoreAuxEquiv, pairCoreEquiv]
    rw [mul_comm]
    rfl
  have hrun2 := @Circuit.rename_run (PairAux B ⊕ ParallelChoi B.catArity) B.PairCore
    instDecidableEqSum B.pairCoreDecEq (pairCoreAuxEquiv B)
    (parallel (pairBoundaryAux B) ([] : Program (ParallelChoi B.catArity)))
    (tensor φA (run (pairBoundaryChoi B) φC))
  rw [liftProgram, hswap, hrun2, parallel_run, run_nil]
  funext w
  simp only [relabel, tensor, pairCoreAuxEquiv, pairCoreEquiv]
  rw [mul_comm]
  rfl

private theorem pairBoundaryRest_eq_basis (x : Y ⊕ B.PairCore → Bool) :
    run (parallel (parallel ([] : Program Y) (pairBoundaryRest B)) ([] : Program Y))
        (relabel (pairFullEquiv B).symm (basis x)) =
      relabel (pairFullEquiv B).symm (run (pairBoundary B) (basis x)) := by
  let xY : Y → Bool := fun y => x (.inl y)
  let xC : ParallelChoi B.catArity → Bool := fun c => x (.inr (.inl c))
  let xL : B.LeftCatWire → Bool := fun lw => x (.inr (.inr (.inl lw)))
  let xM : ((Y ⊕ (Y ⊕ Y)) ⊕ Y) → Bool := fun il => x (.inr (.inr (.inr (.inl il))))
  let xP : (B.ProbeIdx × Fin 4) → Bool := fun pr => x (.inr (.inr (.inr (.inr (.inl pr)))))
  let xOP : Y → Bool := fun y => x (.inr (.inr (.inr (.inr (.inr (.inl y))))))
  let xOY : Y → Bool := fun y => x (.inr (.inr (.inr (.inr (.inr (.inr y))))))
  have hbx : basis x =
      tensor (basis xY)
        (tensor (basis xC)
          (tensor (basis xL)
            (tensor (basis xM)
              (tensor (basis xP)
                (tensor (basis xOP) (basis xOY)))))) := by
    simp only [← tensor_basis]
    congr 1
    funext z
    rcases z with y | (c | (lw | (il | (pr | (op | oy))))) <;> rfl
  have hrel : relabel (pairFullEquiv B).symm (basis x) =
      tensor
        (tensor (basis xY)
          (tensor (basis xC)
            (tensor (basis xL)
              (tensor (basis xM)
                (tensor (basis xP) (basis xOP))))))
        (basis xOY) := by
    rw [relabel_basis]
    simp only [← tensor_basis]
    congr 1
    funext z
    rcases z with (y | (c | (lw | (il | (pr | op))))) | oy <;> rfl
  rw [hrel, hbx]
  -- Evaluate LHS via `parallel_run` + `run_nil`
  rw [parallel_run, run_nil, parallel_run, run_nil]
  unfold pairBoundaryRest
  rw [run_castProgram]
  unfold pairBoundaryAuxRest
  rw [parallel_run, parallel_run, parallel_run, parallel_run, run_nil]
  -- Evaluate RHS via `parallel_run` + `run_pairBoundaryCore_tensor`
  unfold pairBoundary
  rw [parallel_run, run_nil, run_pairBoundaryCore_tensor]
  unfold pairBoundaryAux
  change _ = relabel (pairFullEquiv B).symm
    (tensor (basis xY)
      (tensor (run (pairBoundaryChoi B) (basis xC))
        (run (parallel [allHLayer B.LeftCatWire]
          (parallel (pairBoundaryInLink (Y := Y))
            (parallel [allHLayer (B.ProbeIdx × Fin 4)] ([] : Program (Y ⊕ Y)))))
          (tensor (basis xL)
            (tensor (basis xM)
              (tensor (basis xP) (tensor (basis xOP) (basis xOY))))))))
  rw [parallel_run, parallel_run, parallel_run, run_nil]
  funext u
  simp only [relabel, tensor]
  have hY : (u ∘ (pairFullEquiv B).symm) ∘ Sum.inl = u ∘ Sum.inl ∘ Sum.inl := rfl
  have hC : ((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inl =
      (u ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inl := rfl
  have hL : (((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl =
      ((u ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl := rfl
  have hM : ((((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl =
      (((u ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl := rfl
  have hP : (((((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl =
      ((((u ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl := rfl
  have hOP : ((((((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl =
      ((((u ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr := rfl
  have hOY : ((((((u ∘ (pairFullEquiv B).symm) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr =
      u ∘ Sum.inr := rfl
  rw [hY, hC, hL, hM, hP, hOP, hOY]
  simp only [Function.comp_assoc]
  ring

/-- Exact intertwining between `pairBoundaryRest B` on `(Y ⊕ PairRest B) ⊕ Y` and
`pairBoundary B` on `Y ⊕ B.PairCore`. -/
theorem pairBoundaryRest_eq (φ : Ket (Y ⊕ B.PairCore)) :
    run (parallel (parallel ([] : Program Y) (pairBoundaryRest B)) ([] : Program Y))
        (relabel (pairFullEquiv B).symm φ) =
      relabel (pairFullEquiv B).symm (run (pairBoundary B) φ) := by
  conv_lhs =>
    rw [ket_eq_sum_basis φ, relabel_sum, ← linearRun_apply, map_sum]
  conv_rhs =>
    rw [ket_eq_sum_basis φ, ← linearRun_apply, map_sum, relabel_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [relabel_smul, map_smul, linearRun_apply, map_smul, linearRun_apply, relabel_smul,
    pairBoundaryRest_eq_basis B x]

end BoundaryRest

/-! ## 3. Polynomial adapters (`bankPoly`, `deltaA`, `deltaB`) and `pairBlockKernel` -/

section Adapter

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-- Embed `B.PairCore` into an ambient register `W_amb` given `rEmb : PairRest B → W_amb`
and `yEmb : Y → W_amb` (the unused `B.embOutPost` wire maps via `yEmb`). -/
def coreToAmb {W_amb : Type} (rEmb : PairRest B → W_amb) (yEmb : Y → W_amb) :
    B.PairCore → W_amb :=
  fun c => Sum.elim rEmb yEmb ((pairCoreSplit B).symm c)

/-- Projection `B.PairCore → PairRest B` agreeing with `(pairCoreSplit B).symm` on all
`PairRest B` wires (mapping the unused `B.embOutPost y` to `OutPort y`). -/
def coreToRest : B.PairCore → PairRest B
  | .inl c => .inl c
  | .inr (.inl lw) => .inr (.inl lw)
  | .inr (.inr (.inl il)) => .inr (.inr (.inl il))
  | .inr (.inr (.inr (.inl pr))) => .inr (.inr (.inr (.inl pr)))
  | .inr (.inr (.inr (.inr (.inl op)))) => .inr (.inr (.inr (.inr op)))
  | .inr (.inr (.inr (.inr (.inr y)))) => .inr (.inr (.inr (.inr y)))

private theorem coreToRest_split (r : PairRest B) :
    coreToRest B (pairCoreSplit B (.inl r)) = r := by
  rcases r with c | (lw | (il | (pr | op))) <;> rfl

/-- Adapted Pair Block sign bank taking embeddings of `PairRest B` and `Y`. -/
def pairBankPolyRest {W_amb : Type} (rEmb : PairRest B → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  B.pairBankPoly (coreToAmb B rEmb yEmb) yEmb aIn bIn

/-- Adapted outgoing local `X`-frame delta on `PairRest B`. -/
def pairDeltaARest (y : Y) : Bank.Poly (PairRest B) :=
  polyMap (coreToRest B) (B.pairDeltaA y)

/-- Adapted outgoing local `Z`-frame delta on `PairRest B`. -/
def pairDeltaBRest (y : Y) : Bank.Poly (PairRest B) :=
  polyMap (coreToRest B) (B.pairDeltaB y)

theorem pairBankPolyRest_eval_eq {W_amb : Type}
    (rEmb : PairRest B → W_amb) (yEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb) (aIn bIn : Y → Bool) (u : W_amb → Bool)
    (ha : ∀ y, Bank.eval (aInPoly y) u = aIn y)
    (hb : ∀ y, Bank.eval (bInPoly y) u = bIn y) :
    Bank.eval (pairBankPolyRest B rEmb yEmb aInPoly bInPoly) u =
      Bank.eval (pairBankPolyRest B Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (Sum.elim (u ∘ yEmb) (u ∘ rEmb)) := by
  unfold pairBankPolyRest
  apply eval_pairBankPoly_congr
  · intro y; rfl
  · intro r; simp only [coreToAmb, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  · intro y; rw [ha y, eval_polyConst]
  · intro y; rw [hb y, eval_polyConst]

private theorem pairBankPolyRest_eval_core (aIn bIn : Y → Bool)
    (u : (Y ⊕ PairRest B) ⊕ Y → Bool) :
    Bank.eval (pairBankPolyRest B Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))) (u ∘ Sum.inl) =
      Bank.eval (B.pairBankPoly Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (u ∘ (pairFullEquiv B).symm) := by
  unfold pairBankPolyRest
  apply eval_pairBankPoly_congr
  · intro y; rfl
  · intro r
    simp only [coreToAmb, Equiv.symm_apply_apply, Sum.elim_inl, Function.comp_apply]
    rcases r with c | (lw | (il | (pr | op))) <;> rfl
  · intro y; simp [eval_polyConst]
  · intro y; simp [eval_polyConst]

theorem pairBankPolyRest_deg {W_amb : Type}
    (rEmb : PairRest B → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hA : ∀ y, Bank.degreeLE (aIn y) 4) (hB : ∀ y, Bank.degreeLE (bIn y) 4) :
    Bank.degreeLE (pairBankPolyRest B rEmb yEmb aIn bIn) 8 :=
  B.pairBankPoly_degree_le_eight (coreToAmb B rEmb yEmb) yEmb hA hB

theorem pairBankPolyRest_deg_le_five {W_amb : Type}
    (rEmb : PairRest B → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hA : ∀ y, Bank.degreeLE (aIn y) 0) (hB : ∀ y, Bank.degreeLE (bIn y) 0) :
    Bank.degreeLE (pairBankPolyRest B rEmb yEmb aIn bIn) 5 :=
  B.pairBankPoly_degree_le_five (coreToAmb B rEmb yEmb) yEmb hA hB

theorem eval_pairDeltaARest (r : PairRest B → Bool) (y_out : Y → Bool) (y : Y) :
    Bank.eval (pairDeltaARest B y) r =
      Bank.eval (B.pairDeltaA y) (Sum.elim r y_out ∘ (pairCoreSplit B).symm) := by
  unfold pairDeltaARest
  rw [eval_polyMap]
  apply eval_pairDeltaA_indep_outPost B
  intro q
  simp only [Function.comp_apply, coreToRest_split, Equiv.symm_apply_apply, Sum.elim_inl]

theorem eval_pairDeltaBRest (r : PairRest B → Bool) (y_out : Y → Bool) (y : Y) :
    Bank.eval (pairDeltaBRest B y) r =
      Bank.eval (B.pairDeltaB y) (Sum.elim r y_out ∘ (pairCoreSplit B).symm) := by
  unfold pairDeltaBRest
  rw [eval_polyMap]
  apply eval_pairDeltaB_indep_outPost B
  intro q
  simp only [Function.comp_apply, coreToRest_split, Equiv.symm_apply_apply, Sum.elim_inl]

theorem pairDeltaARest_deg (y : Y) : Bank.degreeLE (pairDeltaARest B y) 4 :=
  degree_polyMap (coreToRest B) (B.pairDeltaA_degree y)

theorem pairDeltaBRest_deg (y : Y) : Bank.degreeLE (pairDeltaBRest B y) 4 :=
  degree_polyMap (coreToRest B) (B.pairDeltaB_degree y)

/-- Adapt any `B : TrackC2.PairBlock Y` into an `UnswitchedPassCore.BlockKernel Y`. -/
def pairBlockKernel : BlockKernel Y where
  steps := [B.st0, B.st1]
  CatIdx := B.CatIdx
  catArity := B.catArity
  catArity_le := B.catArity_le
  Aux := PairAux B
  Rest := PairRest B
  coreSplit := pairCoreSplit B
  cPre := castProgram (pairCPre B)
  cPre_clifford := castProgram_clifford (pairCPre_clifford B)
  sw := B.pairSwitchPoly
  sw_deg := B.pairSwitchPoly_degree
  beforeRest := pairBeforeRest B
  beforeRest_clifford := pairBeforeRest_clifford B
  boundaryRest := pairBoundaryRest B
  boundaryRest_clifford := pairBoundaryRest_clifford B
  boundaryRestTable := pairBoundaryRestTable B
  bankPoly := fun rEmb yEmb aIn bIn => pairBankPolyRest B rEmb yEmb aIn bIn
  bankPoly_eval_eq := fun rEmb yEmb aInPoly bInPoly aIn bIn u ha hb =>
    pairBankPolyRest_eval_eq B rEmb yEmb aInPoly bInPoly aIn bIn u ha hb
  bankPoly_deg := fun rEmb yEmb aInPoly bInPoly hA hB =>
    pairBankPolyRest_deg B rEmb yEmb aInPoly bInPoly hA hB
  N := B.pairN
  P := B.pairP
  deltaA := pairDeltaARest B
  deltaB := pairDeltaBRest B
  deltaA_deg := pairDeltaARest_deg B
  deltaB_deg := pairDeltaBRest_deg B
  scalar := pairScalar B
  contract := by
    intro ψ aIn bIn β₀ r y_out
    dsimp only
    let bankCore := B.pairBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    have hinit :
        relabel (Equiv.sumAssoc Y (PairRest B) Y).symm
            (tensor (pauliXZ aIn bIn ψ)
              (relabel (pairCoreSplit B).symm
                (NativeBank.action B.pairSwitchPoly
                  (@Circuit.run (ParallelChoi B.catArity ⊕ PairAux B) instDecidableEqSum
                    (castProgram (d₂ := instDecidableEqSum) (pairCPre B))
                    (tensor (parallelChoiState B.catArity) (Relay.vacuum (PairAux B))))))) =
          relabel (pairFullEquiv B).symm (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B)) := by
      rw [run_castProgram (d₁ := B.pairCoreDecEq) (d₂ := instDecidableEqSum)]
      rfl
    rw [hinit, pairBeforeRest_eq]
    have hbank :
        (fun u : (Y ⊕ PairRest B) ⊕ Y → Bool =>
            Slots.phase (Bank.eval (pairBankPolyRest B Sum.inr Sum.inl
              (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))) (u ∘ Sum.inl)) *
              relabel (pairFullEquiv B).symm
                (run (pairBefore B) (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B))) u) =
          relabel (pairFullEquiv B).symm
            (NativeBank.action bankCore
              (run (pairBefore B) (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B)))) := by
      funext u
      simp only [relabel, NativeBank.action]
      rw [pairBankPolyRest_eval_core B aIn bIn u]
    rw [hbank, pairBoundaryRest_eq]
    let c : B.PairCore → Bool := Sum.elim r y_out ∘ (pairCoreSplit B).symm
    have hpt : (Sum.elim (Sum.elim β₀ r) y_out) ∘ (pairFullEquiv B).symm = Sum.elim β₀ c := by
      funext z
      rcases z with y | (cat | (lw | (il | (pr | (op | oy))))) <;> rfl
    change run (pairBoundary B)
        (NativeBank.action bankCore
          (run (pairBefore B) (tensor (pauliXZ aIn bIn ψ) (pairPrepKet B))))
        ((Sum.elim (Sum.elim β₀ r) y_out) ∘ (pairFullEquiv B).symm) = _
    rw [hpt, pairBlock_contract B ψ aIn bIn β₀ r y_out]
    have hA_eq :
        (fun y => xor (lin B.pairN aIn y) (Bank.eval (B.pairDeltaA y) c)) =
          (fun y => xor (lin B.pairN aIn y) (Bank.eval (pairDeltaARest B y) r)) := by
      funext y; rw [eval_pairDeltaARest B r y_out y]
    have hB_eq :
        (fun y => xor (lin B.pairP aIn y) (Bank.eval (B.pairDeltaB y) c)) =
          (fun y => xor (lin B.pairP aIn y) (Bank.eval (pairDeltaBRest B y) r)) := by
      funext y; rw [eval_pairDeltaBRest B r y_out y]
    rw [hA_eq, hB_eq]
    rfl

end Adapter

/-! ## 4. Size, cardinality, degree, and monomial-length bounds (`PairKernelProvider`) -/

section Bounds

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

theorem pairBlockKernel_steps :
    (pairBlockKernel B).steps = [B.st0, B.st1] := rfl

theorem pairBlockKernel_card_catIdx :
    Fintype.card (pairBlockKernel B).CatIdx ≤ B.st0.bank.length + B.st1.bank.length := by
  change Fintype.card (Fin B.p0.length ⊕ Fin B.p1.length) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add B.p0_length_le B.p1_length_le

private theorem card_choiBits_succ_le_tight {k : ℕ} (hk : k ≤ 7) :
    Fintype.card (ChoiBits (k + 1)) ≤ 65552 := by
  change Fintype.card ((Fin (k + 1) ⊕ Fin (k + 1)) ⊕ (SignResource.Rows k × ZMod (2 ^ (k + 1)))) ≤ 65552
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card]
  have h1 : Fintype.card (SignResource.Rows k) ≤ 256 := TrackC2.card_rows_le_256 hk
  have h2 : 2 ^ (k + 1) ≤ 256 := TrackC2.two_pow_succ_le_256 hk
  have hmul : Fintype.card (SignResource.Rows k) * 2 ^ (k + 1) ≤ 256 * 256 :=
    Nat.mul_le_mul h1 h2
  omega

theorem pairBlockKernel_card_parallelChoi :
    Fintype.card (ParallelChoi (pairBlockKernel B).catArity) ≤
      65552 * (B.st0.bank.length + B.st1.bank.length) := by
  change Fintype.card ((c : B.CatIdx) × ChoiBits (B.catArity c)) ≤ _
  rw [Fintype.card_sigma]
  calc ∑ c : B.CatIdx, Fintype.card (ChoiBits (B.catArity c))
      ≤ ∑ _c : B.CatIdx, 65552 := by
        apply Finset.sum_le_sum
        intro c _
        cases c with
        | inl i => exact card_choiBits_succ_le_tight (B.k0_le i)
        | inr j => exact card_choiBits_succ_le_tight (B.k1_le j)
    _ = Fintype.card B.CatIdx * 65552 := by simp
    _ = 65552 * Fintype.card (pairBlockKernel B).CatIdx := Nat.mul_comm _ _
    _ ≤ 65552 * (B.st0.bank.length + B.st1.bank.length) :=
        Nat.mul_le_mul_left 65552 (pairBlockKernel_card_catIdx B)

theorem pairBlockKernel_card_aux :
    Fintype.card (pairBlockKernel B).Aux ≤
      2 ^ 16 * B.st0.bank.length +
        2 ^ 33 * (B.st0.bank.length * B.st1.bank.length) +
        6 * Fintype.card Y := by
  change Fintype.card
      (B.LeftCatWire ⊕ (((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕ ((B.ProbeIdx × Fin 4) ⊕ (Y ⊕ Y)))) ≤ _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hL : Fintype.card B.LeftCatWire ≤ 2 ^ 16 * B.st0.bank.length :=
    B.card_leftCatWire_le.trans (Nat.mul_le_mul_left _ B.p0_length_le)
  have hP4 : Fintype.card B.ProbeIdx * 4 ≤ 2 ^ 33 * (B.st0.bank.length * B.st1.bank.length) := by
    calc Fintype.card B.ProbeIdx * 4
        ≤ 2 ^ 31 * (B.p0.length * B.p1.length) * 4 := Nat.mul_le_mul_right 4 B.card_probeIdx_le
      _ = 2 ^ 33 * (B.p0.length * B.p1.length) := by ring
      _ ≤ 2 ^ 33 * (B.st0.bank.length * B.st1.bank.length) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul B.p0_length_le B.p1_length_le)
  omega

theorem pairBlockKernel_sw_length :
    (pairBlockKernel B).sw.length ≤
      2 ^ 32 * (B.st0.bank.length * B.st1.bank.length) +
        2 ^ 16 * B.st1.bank.length * Fintype.card Y := by
  change B.pairSwitchPoly.length ≤ _
  exact B.pairSwitchPoly_length.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.p0_length_le B.p1_length_le))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ B.p1_length_le)))

theorem pairBlockKernel_deltaA_length (y : Y) :
    ((pairBlockKernel B).deltaA y).length ≤ B.pairDeltaBound := by
  change (polyMap (coreToRest B) (B.pairDeltaA y)).length ≤ _
  rw [length_polyMap]
  exact B.pairDeltaA_length y

theorem pairBlockKernel_deltaB_length (y : Y) :
    ((pairBlockKernel B).deltaB y).length ≤ B.pairDeltaBound := by
  change (polyMap (coreToRest B) (B.pairDeltaB y)).length ≤ _
  rw [length_polyMap]
  exact B.pairDeltaB_length y

theorem pairBlockKernel_deltaA_deg_pairWeight (x : Y) :
    Bank.degreeLE ((pairBlockKernel B).deltaA x) (Collapse32Core.pairWeight B x) :=
  degree_polyMap (coreToRest B) (Collapse32Core.pairDeltaA_degree_pairWeight B x)

theorem pairBlockKernel_bankPoly_length {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (pairBlockKernel B).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (hB : ∀ y, (bIn y).length ≤ L_in) :
    ((pairBlockKernel B).bankPoly rEmb yEmb aIn bIn).length ≤
      2 ^ 19 * B.p0.length * (1 + L_in) *
        (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 +
      Fintype.card Y * (L_in + 1 + 8 * B.p0.length) *
        (2 + 2 ^ 16 * B.p1.length) +
      2 ^ 16 * B.p1.length * (8 * (1 + Fintype.card Y * (L_in + 1))) := by
  exact (B.pairBankPoly_length (coreToAmb B rEmb yEmb) yEmb hA hB).trans (le_of_eq (by ring))

end Bounds

end
end DepthReduction.Efficient.TrackC2.PairAdapter
