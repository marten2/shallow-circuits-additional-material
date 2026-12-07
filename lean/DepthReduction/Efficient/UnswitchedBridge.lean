module

public import DepthReduction.Efficient.UnswitchedCatalyst
public import DepthReduction.Efficient.CliffordLinkState
public import DepthReduction.Efficient.ThreeLevelReflectedFactory
public import DepthReduction.Efficient.RichCliffordChain
public import DepthReduction.Efficient.Certified99Turn

/-! # Unswitched catalyst algebraic bridge for Track C2 (`depth ≤ 99`)

Connects `UnswitchedCatalyst`, `CliffordLinkState`, `ThreeLevelReflectedFactory`,
`RichCliffordChain`, and `Certified99Turn` via six self-contained lemmas:

1. `cKappaPauliTable`: exact local `CliffordLink.PauliTable` for `UnswitchedCatalyst.cKappa`,
   with definitional matrices `cKappaA`, `cKappaB`, `cKappaU`, `cKappaV` and zero generator signs.
2. `copyEncoder_UF_diagQA_exact`: exact `U_F`-conjugated `copyEncoder` + `diagQA` commutation on
   `(Fin (2 ^ k) ⊕ Fin (2 ^ k)) ⊕ P`.
3. `inPre_UF_diagZ_exact`: exact `U_F`-conjugated `(H ⊗ H) ∘ CNOT ∘ (H ⊗ I)` + `diagZ` commutation
   on `(Y ⊕ Y) ⊕ P`.
4. `siteState_unswitched_contract`: exact contraction of a full physical site ket
   `Factory.siteState (codedFactoryAmplitude k)` under PortIn shift, PortOut Hadamard, rowwise
   `uBell`, `diagQA` + `pauliZ err`, and `cKappa`.
5. `terminalWrite_cancel_exact`: exact uncomputation/cancellation of the terminal write Pauli frame
   using Clifford `prepTargets` and `afterCancel`.
6. `factorySplit23_with_cubic`: packages a 23-layer `ParallelSiteFactory23` together with a
   post-exterior Clifford `C_pre` and a 1-T-clock self-inverse cubic bank `sw` into a
   `FactorySplit ... 23 true` with `EntranceClocks 23`.
-/

@[expose] public section

namespace DepthReduction.Efficient.UnswitchedBridge

open Circuit NativeBank
open GeneralClifford (IsClifford)
open Catalyst Encoding SignResource Seed.Native
open Efficient.UnswitchedCatalyst
open Efficient.CliffordLink
open Efficient.Factory
open Efficient.Pivots (NamedClocks)
open Efficient.Factory.Schedule.TreeClock (ExitClocks)
open Efficient.Relay.EntrancePrefill (EntranceClocks)
open Pairing.RoundLayout

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

/-! ## 0. Elementary character, Hadamard, and parallel-slice helpers -/

section Helpers

private theorem phase_xor_b (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_and_linear (u v : Bool) :
    Slots.phase (u && v) =
      (1 / 2 : ℂ) * (1 + Slots.phase u + Slots.phase v - Slots.phase u * Slots.phase v) := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_foldr_xor_b {α : Type*} (ls : List α) (f : α → Bool) :
    Slots.phase (ls.foldr (fun x acc => xor (f x) acc) false) =
      (ls.map fun x => Slots.phase (f x)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons a ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor_b, ih]

private theorem phase_sq_b (u : Bool) : Slots.phase u * Slots.phase u = 1 := by
  cases u <;> norm_num [Slots.phase]

theorem sum_charY {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool) :
    ∑ z : Y → Bool, charY a z =
      if a = fun _ => false then (2 : ℂ) ^ Fintype.card Y else 0 := by
  have hprod : (∑ z : Y → Bool, charY a z) =
      ∏ y : Y, ∑ b : Bool, Slots.phase (a y && b) :=
    (Fintype.prod_sum (fun y b => Slots.phase (a y && b))).symm
  rw [hprod]
  by_cases h : a = fun _ => false
  · subst h
    simp only [ite_true, Bool.false_and, Slots.phase, Bool.false_eq_true, ite_false,
      Fintype.sum_bool, Finset.prod_const, Finset.card_univ]
    norm_num
  · rw [ite_eq_right h]
    obtain ⟨y, hy⟩ : ∃ y, a y = true := by
      by_contra hall
      push Not at hall
      exact h (funext fun y => Bool.eq_false_iff.mpr (hall y))
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hy, Slots.phase])

theorem allHLayer_self_inv {Y : Type} [Fintype Y] [DecidableEq Y] (ψ : Ket Y) :
    run [allHLayer Y] (run [allHLayer Y] ψ) = ψ := by
  funext y
  rw [allHLayer_action]
  simp_rw [allHLayer_action]
  have hswap :
      (∑ x : Y → Bool, charY y x * (Slots.scale ^ Fintype.card Y * ∑ z : Y → Bool, charY x z * ψ z)) =
        Slots.scale ^ Fintype.card Y *
          ∑ z : Y → Bool, (∑ x : Y → Bool, charY (fun w => xor (y w) (z w)) x) * ψ z := by
    trans (∑ x : Y → Bool, ∑ z : Y → Bool,
        Slots.scale ^ Fintype.card Y * (charY (fun w => xor (y w) (z w)) x * ψ z))
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [charY_xor_left, charY_comm z x]
      ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul, Finset.mul_sum]
  rw [hswap, ← mul_assoc, ← pow_add, ← two_mul, scale_sq_pow]
  have hsum :
      (∑ z : Y → Bool, (∑ x : Y → Bool, charY (fun w => xor (y w) (z w)) x) * ψ z) =
        (2 : ℂ) ^ Fintype.card Y * ψ y := by
    rw [Finset.sum_eq_single y]
    · have hzero : (fun w => xor (y w) (y w)) = fun _ => false := by funext w; simp
      rw [hzero, sum_charY]
      simp
    · intro z _ hzy
      have hne : (fun w => xor (y w) (z w)) ≠ fun _ => false := by
        intro heq
        apply hzy
        funext w
        have hw := congrFun heq w
        cases hyw : y w <;> cases hzw : z w <;> simp_all
      rw [sum_charY, ite_eq_right hne, zero_mul]
    · simp
  rw [hsum, ← mul_assoc, ← mul_pow]
  norm_num

theorem allHLayer_pauliZ_conj {Y : Type} [Fintype Y] [DecidableEq Y] (b : Y → Bool) (ψ : Ket Y) :
    run [allHLayer Y] (CliffordLink.pauliZ b ψ) = CliffordLink.pauliX b (run [allHLayer Y] ψ) := by
  have h := (PauliTable.allH Y).conj (fun _ => false) b ψ
  have hsign : signFn matId matZero matZero matId
      (fun y => bitDot (fun _ => false) (singleBit y))
      (fun y => bitDot (singleBit y) (fun _ => false))
      (fun _ => false) b = false := by
    have hq : quadHalf (Y := Y) matId matZero b = false := by
      have go : ∀ ls : List Y, quadHalfList matId matZero b ls = false := by
        intro ls
        induction ls with
        | nil => rfl
        | cons y ys ih =>
          rw [quadHalfList, ih, Bool.false_xor]
          clear ih
          induction ys with
          | nil => rfl
          | cons z zs ihz =>
            rw [List.foldr_cons, ihz, lin_zeroMat, bitDot_zero_left]
            simp
      exact go _
    have hq0 : quadHalf (Y := Y) matZero matId (fun _ => false) = false := by
      have go : ∀ ls : List Y, quadHalfList matZero matId (fun _ => false) ls = false := by
        intro ls
        induction ls with
        | nil => rfl
        | cons y ys ih =>
          rw [quadHalfList, ih, Bool.false_xor]
          clear ih
          induction ys with
          | nil => rfl
          | cons z zs ihz =>
            rw [List.foldr_cons, ihz]
            simp
      exact go _
    simp only [signFn, bitDot_zero_left, bitDot_zero_right, lin_zeroMat, lin_zero, hq, hq0,
      Bool.xor_false]
  have hpauli : CliffordLink.pauliXZ (fun _ => false) b ψ = CliffordLink.pauliZ b ψ := by
    funext x; simp [CliffordLink.pauliXZ, CliffordLink.pauliZ]
  have hpauliX : CliffordLink.pauliXZ b (fun _ => false) (run [allHLayer Y] ψ) =
      CliffordLink.pauliX b (run [allHLayer Y] ψ) := by
    funext x; simp [CliffordLink.pauliXZ, CliffordLink.pauliX, charY_zero_left]
  rw [hpauli] at h
  simpa only [PauliTable.allH, PauliTable.ofConj, hsign, Slots.phase, Bool.false_eq_true,
    ite_false, one_smul, lin_zeroMat, lin_id, Bool.false_xor, Bool.xor_false, hpauliX] using h

theorem allHLayer_pauliX_conj {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool) (ψ : Ket Y) :
    run [allHLayer Y] (CliffordLink.pauliX a ψ) = CliffordLink.pauliZ a (run [allHLayer Y] ψ) := by
  have h := congrArg (run [allHLayer Y]) (allHLayer_pauliZ_conj a (run [allHLayer Y] ψ))
  rw [allHLayer_self_inv, allHLayer_self_inv] at h
  exact h.symm

theorem run_parallel_allH_eq_allH_sum {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (ψ : Ket (Y ⊕ Z)) :
    run (parallel [allHLayer Y] [allHLayer Z]) ψ = run [allHLayer (Y ⊕ Z)] ψ := by
  have span : ψ = ∑ x : Y ⊕ Z → Bool, ψ x • tensor (basis (x ∘ Sum.inl)) (basis (x ∘ Sum.inr)) := by
    funext v
    have hiff (x : Y ⊕ Z → Bool) :
        (v ∘ Sum.inl = x ∘ Sum.inl ∧ v ∘ Sum.inr = x ∘ Sum.inr) ↔ v = x := by
      constructor
      · intro ⟨h1, h2⟩
        funext i
        cases i with
        | inl y => exact congrFun h1 y
        | inr z => exact congrFun h2 z
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, basis]
    trans (∑ x : Y ⊕ Z → Bool, if v = x then ψ x else 0)
    · rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · apply Finset.sum_congr rfl
      intro x _
      by_cases h : v = x
      · subst h; simp
      · have hnot : ¬(v ∘ Sum.inl = x ∘ Sum.inl ∧ v ∘ Sum.inr = x ∘ Sum.inr) := mt (hiff x).mp h
        by_cases h1 : v ∘ Sum.inl = x ∘ Sum.inl
        · have h2 : v ∘ Sum.inr ≠ x ∘ Sum.inr := fun h2 => hnot ⟨h1, h2⟩
          simp [h, h1, h2]
        · simp [h, h1]
  conv_lhs => rw [← linearRun_apply, span, map_sum]
  conv_rhs => rw [← linearRun_apply, span, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply, parallel_run]
  congr 1
  funext v
  rw [← tensor_basis]
  simp only [tensor, run_singleton, allHLayer_basis, Fintype.card_sum, pow_add]
  have hchar : charY (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) v =
      charY (x ∘ Sum.inl) (v ∘ Sum.inl) * charY (x ∘ Sum.inr) (v ∘ Sum.inr) := by
    unfold charY
    rw [Fintype.prod_sum_type]
    rfl
  rw [hchar]
  ring

private theorem parallel_split_run_b {I J : Type} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] (p : Program I) (q : Program J) (ψ : Ket (I ⊕ J)) :
    run (parallel p q) ψ =
      run (parallel ([] : Program I) q) (run (parallel p ([] : Program J)) ψ) := by
  have split : ψ = ∑ t : J → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, split, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem parallel_comm_run_b {I J : Type} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] (p : Program I) (q : Program J) (ψ : Ket (I ⊕ J)) :
    run (parallel p ([] : Program J)) (run (parallel ([] : Program I) q) ψ) =
      run (parallel ([] : Program I) q) (run (parallel p ([] : Program J)) ψ) := by
  have split : ψ = ∑ t : J → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem run_parallel_left_eval_b {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    (p : Program I) (ψ : Ket (I ⊕ J)) (x : I ⊕ J → Bool) :
    run (parallel p ([] : Program J)) ψ x =
      run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem run_parallel_right_eval_b {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]
    (q : Program J) (ψ : Ket (I ⊕ J)) (x : I ⊕ J → Bool) :
    run (parallel ([] : Program I) q) ψ x =
      run q (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_right_slice q ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)

end Helpers

/-! ## 1. `cKappaPauliTable`: local `CliffordLink.PauliTable` for `cKappa` -/

section CKappaTable

/-- Matrix `A` of `cKappa`: column `w` is `cKappaZX k odd w` (X-support of `cKappa Z_w cKappa†`). -/
def cKappaA (k : ℕ) (odd : Bool) (v w : Fin (2 ^ k)) : Bool := cKappaZX k odd w v

/-- Matrix `B` of `cKappa`: column `w` is `cKappaZZ k odd w` (Z-support of `cKappa Z_w cKappa†`). -/
def cKappaB (k : ℕ) (odd : Bool) (v w : Fin (2 ^ k)) : Bool := cKappaZZ k odd w v

/-- Matrix `U` of `cKappa`: column `w` is `cKappaXX k odd w` (X-support of `cKappa X_w cKappa†`). -/
def cKappaU (k : ℕ) (odd : Bool) (v w : Fin (2 ^ k)) : Bool := cKappaXX k odd w v

/-- Matrix `V` of `cKappa`: column `w` is `cKappaXZ k odd w` (Z-support of `cKappa X_w cKappa†`). -/
def cKappaV (k : ℕ) (odd : Bool) (v w : Fin (2 ^ k)) : Bool := cKappaXZ k odd w v

/-- Construct a `CliffordLink.PauliTable` directly from single-qubit `Z` and `X` conjugation laws,
keeping `A, B, U, V, sZ, sX` definitionally transparent. -/
def pauliTableOfGenerators {Y : Type} [Fintype Y] [DecidableEq Y] (K : Program Y)
    (A B U V : Y → Y → Bool) (sZ sX : Y → Bool)
    (hZ : ∀ (w : Y) (ψ : Ket Y),
      run K (CliffordLink.pauliXZ (fun _ => false) (singleBit w) ψ) =
        Slots.phase (sZ w) • CliffordLink.pauliXZ (fun y => A y w) (fun y => B y w) (run K ψ))
    (hX : ∀ (w : Y) (ψ : Ket Y),
      run K (CliffordLink.pauliXZ (singleBit w) (fun _ => false) ψ) =
        Slots.phase (sX w) • CliffordLink.pauliXZ (fun y => U y w) (fun y => V y w) (run K ψ)) :
    PauliTable Y K where
  A := A
  B := B
  U := U
  V := V
  sZ := sZ
  sX := sX
  conj a b ψ := by
    let restrict (ls : List Y) (w : Y → Bool) : Y → Bool := fun y => decide (y ∈ ls) && w y
    have lin_single (M : Y → Y → Bool) (w : Y) : lin M (singleBit w) = fun y => M y w := by
      funext y
      exact bitDot_single_right (M y) w
    have bitDot_restrict (M₁ M₂ : Y → Y → Bool) (w : Y → Bool) (y : Y)
        (ls : List Y) (nd : ls.Nodup) :
        bitDot (lin M₂ (restrict ls w)) (lin M₁ (singleBit y)) =
          ls.foldr (fun z acc => xor (w z && bitDot (lin M₂ (singleBit z)) (lin M₁ (singleBit y))) acc) false := by
      induction ls with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, lin_zero, bitDot_zero_left]; rfl
      | cons z zs ih =>
        have hsplit : restrict (z :: zs) w =
            fun u => xor (if w z then singleBit z u else false) (restrict zs w u) := by
          funext u
          by_cases hu : u = z
          · subst hu; simp [restrict, singleBit, (List.nodup_cons.mp nd).1]
          · simp [restrict, singleBit, hu]
        rw [hsplit, lin_xor, bitDot_xor_left, ih nd.of_cons, List.foldr_cons]
        congr 1
        cases hw : w z
        · simp [lin_zero, bitDot_zero_left]
        · simp
    have pauli_smul (u v : Y → Bool) (c : ℂ) (φ : Ket Y) :
        CliffordLink.pauliXZ u v (c • φ) = c • CliffordLink.pauliXZ u v φ := by
      funext x; simp [CliffordLink.pauliXZ, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    have conjX (ls : List Y) (nd : ls.Nodup) (w : Y → Bool) (φ : Ket Y) :
        run K (CliffordLink.pauliXZ (restrict ls w) (fun _ => false) φ) =
          Slots.phase (xor (ls.foldr (fun y acc => xor (sX y && w y) acc) false)
              (quadHalfList U V w ls)) •
            CliffordLink.pauliXZ (lin U (restrict ls w)) (lin V (restrict ls w)) (run K φ) := by
      induction ls generalizing φ with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, lin_zero, lin_zero, pauliXZ_zero, pauliXZ_zero]
        simp [quadHalfList, Slots.phase]
      | cons y ys ih =>
        obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
        cases hwy : w y
        · have hres : restrict (y :: ys) w = restrict ys w := by
            funext u
            by_cases hu : u = y
            · subst hu; simp [restrict, hwy, hnot]
            · simp [restrict, hu]
          have hq : quadHalfList U V w (y :: ys) = quadHalfList U V w ys := by
            rw [quadHalfList]
            have hz : ys.foldr (fun z acc =>
                xor (w y && w z && bitDot (lin V (singleBit z)) (lin U (singleBit y))) acc) false = false := by
              clear ih hres hnot hnd
              induction ys with
              | nil => rfl
              | cons z zs _ => simp [hwy]
            rw [hz, Bool.xor_false]
          rw [hres, hq, List.foldr_cons, hwy]
          simpa using ih hnd φ
        · have hres : restrict (y :: ys) w = fun u => xor (singleBit y u) (restrict ys w u) := by
            funext u
            by_cases hu : u = y
            · subst hu; simp [restrict, singleBit, hwy, hnot]
            · simp [restrict, singleBit, hu]
          have hcomp : CliffordLink.pauliXZ (restrict (y :: ys) w) (fun _ => false) φ =
              CliffordLink.pauliXZ (singleBit y) (fun _ => false)
                (CliffordLink.pauliXZ (restrict ys w) (fun _ => false) φ) := by
            rw [pauliXZ_comp, charY_zero_left, one_smul, hres]
            simp
          rw [hcomp, hX y, ih hnd φ, pauli_smul, smul_smul, pauliXZ_comp, smul_smul]
          have hlinU : (fun u => xor (U u y) (lin U (restrict ys w) u)) = lin U (restrict (y :: ys) w) := by
            funext u; rw [hres, lin_xor, lin_single]
          have hlinV : (fun u => xor (V u y) (lin V (restrict ys w) u)) = lin V (restrict (y :: ys) w) := by
            funext u; rw [hres, lin_xor, lin_single]
          have hchar : charY (lin V (restrict ys w)) (fun u => U u y) =
              Slots.phase (ys.foldr (fun z acc =>
                xor (w y && w z && bitDot (lin V (singleBit z)) (lin U (singleBit y))) acc) false) := by
            rw [← lin_single U y, ← phase_bitDot, bitDot_restrict U V w y ys hnd]
            simp [hwy]
          rw [hlinU, hlinV, hchar]
          congr 1
          rw [List.foldr_cons, quadHalfList, hwy, Bool.and_true, ← phase_xor_b, ← phase_xor_b]
          congr 1
          simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have conjZ (ls : List Y) (nd : ls.Nodup) (w : Y → Bool) (φ : Ket Y) :
        run K (CliffordLink.pauliXZ (fun _ => false) (restrict ls w) φ) =
          Slots.phase (xor (ls.foldr (fun y acc => xor (sZ y && w y) acc) false)
              (quadHalfList A B w ls)) •
            CliffordLink.pauliXZ (lin A (restrict ls w)) (lin B (restrict ls w)) (run K φ) := by
      induction ls generalizing φ with
      | nil =>
        have hr : restrict [] w = fun _ => false := by funext z; simp [restrict]
        rw [hr, lin_zero, lin_zero, pauliXZ_zero, pauliXZ_zero]
        simp [quadHalfList, Slots.phase]
      | cons y ys ih =>
        obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
        cases hwy : w y
        · have hres : restrict (y :: ys) w = restrict ys w := by
            funext u
            by_cases hu : u = y
            · subst hu; simp [restrict, hwy, hnot]
            · simp [restrict, hu]
          have hq : quadHalfList A B w (y :: ys) = quadHalfList A B w ys := by
            rw [quadHalfList]
            have hz : ys.foldr (fun z acc =>
                xor (w y && w z && bitDot (lin B (singleBit z)) (lin A (singleBit y))) acc) false = false := by
              clear ih hres hnot hnd
              induction ys with
              | nil => rfl
              | cons z zs _ => simp [hwy]
            rw [hz, Bool.xor_false]
          rw [hres, hq, List.foldr_cons, hwy]
          simpa using ih hnd φ
        · have hres : restrict (y :: ys) w = fun u => xor (singleBit y u) (restrict ys w u) := by
            funext u
            by_cases hu : u = y
            · subst hu; simp [restrict, singleBit, hwy, hnot]
            · simp [restrict, singleBit, hu]
          have hcomp : CliffordLink.pauliXZ (fun _ => false) (restrict (y :: ys) w) φ =
              CliffordLink.pauliXZ (fun _ => false) (singleBit y)
                (CliffordLink.pauliXZ (fun _ => false) (restrict ys w) φ) := by
            rw [pauliXZ_comp, charY_zero_right, one_smul, hres]
            simp
          rw [hcomp, hZ y, ih hnd φ, pauli_smul, smul_smul, pauliXZ_comp, smul_smul]
          have hlinA : (fun u => xor (A u y) (lin A (restrict ys w) u)) = lin A (restrict (y :: ys) w) := by
            funext u; rw [hres, lin_xor, lin_single]
          have hlinB : (fun u => xor (B u y) (lin B (restrict ys w) u)) = lin B (restrict (y :: ys) w) := by
            funext u; rw [hres, lin_xor, lin_single]
          have hchar : charY (lin B (restrict ys w)) (fun u => A u y) =
              Slots.phase (ys.foldr (fun z acc =>
                xor (w y && w z && bitDot (lin B (singleBit z)) (lin A (singleBit y))) acc) false) := by
            rw [← lin_single A y, ← phase_bitDot, bitDot_restrict A B w y ys hnd]
            simp [hwy]
          rw [hlinA, hlinB, hchar]
          congr 1
          rw [List.foldr_cons, quadHalfList, hwy, Bool.and_true, ← phase_xor_b, ← phase_xor_b]
          congr 1
          simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have hfull (w : Y → Bool) : restrict Finset.univ.toList w = w := by
      funext y; simp [restrict]
    have hsplit : CliffordLink.pauliXZ a b ψ =
        charY b a • CliffordLink.pauliXZ a (fun _ => false)
          (CliffordLink.pauliXZ (fun _ => false) b ψ) := by
      rw [pauliXZ_comp, smul_smul, charY_self_mul, one_smul]
      simp
    rw [hsplit, ← linearRun_apply, map_smul, linearRun_apply]
    have hXfull := conjX Finset.univ.toList (Finset.nodup_toList _) a
      (CliffordLink.pauliXZ (fun _ => false) b ψ)
    have hZfull := conjZ Finset.univ.toList (Finset.nodup_toList _) b ψ
    rw [hfull] at hXfull hZfull
    rw [hXfull, hZfull, pauli_smul, smul_smul, pauliXZ_comp, smul_smul, smul_smul]
    congr 1
    rw [← phase_bitDot b a, ← phase_bitDot (lin B b) (lin U a)]
    unfold signFn quadHalf bitDot
    rw [← phase_xor_b, ← phase_xor_b, ← phase_xor_b]
    congr 1
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

private theorem unswitched_pauliXZ_eq_cliffordLink {Y : Type} [Fintype Y]
    (a b : Y → Bool) (ψ : Ket Y) :
    UnswitchedCatalyst.pauliXZ a b ψ = CliffordLink.pauliXZ a b ψ := by
  funext x
  simp [UnswitchedCatalyst.pauliXZ, CliffordLink.pauliXZ, charY]

/-- Exact local `CliffordLink.PauliTable` for `UnswitchedCatalyst.cKappa k odd`. -/
def cKappaPauliTable (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    PauliTable (Fin (2 ^ k)) (cKappa k odd) :=
  pauliTableOfGenerators (cKappa k odd)
    (cKappaA k odd) (cKappaB k odd) (cKappaU k odd) (cKappaV k odd)
    (fun _ => false) (fun _ => false)
    (fun w ψ => by
      have hZ : CliffordLink.pauliXZ (fun _ => false) (singleBit w) ψ =
          UnswitchedCatalyst.pauliZ w ψ := by
        funext x
        simp only [CliffordLink.pauliXZ, UnswitchedCatalyst.pauliZ, Bool.xor_false, charY]
        congr 1
        rw [Finset.prod_eq_single w]
        · simp [singleBit]
        · intro v _ hv; simp [singleBit, hv, Slots.phase]
        · simp
      rw [hZ]
      have hconj := cKappa_conj_Z hk odd w (run (cKappa k odd) ψ)
      rw [cKappa_cancel, unswitched_pauliXZ_eq_cliffordLink] at hconj
      simpa [Slots.phase, cKappaA, cKappaB] using hconj)
    (fun w ψ => by
      have hX : CliffordLink.pauliXZ (singleBit w) (fun _ => false) ψ =
          UnswitchedCatalyst.pauliX w ψ := by
        funext x
        simp only [CliffordLink.pauliXZ, UnswitchedCatalyst.pauliX, charY_zero_left, one_mul]
        apply congrArg ψ
        funext v
        by_cases hv : v = w
        · subst hv; simp [singleBit]
        · simp [singleBit, hv]
      rw [hX]
      have hconj := cKappa_conj_X hk odd w (run (cKappa k odd) ψ)
      rw [cKappa_cancel, unswitched_pauliXZ_eq_cliffordLink] at hconj
      simpa [Slots.phase, cKappaU, cKappaV] using hconj)

theorem cKappaPauliTable_A (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).A = cKappaA k odd := rfl

theorem cKappaPauliTable_B (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).B = cKappaB k odd := rfl

theorem cKappaPauliTable_U (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).U = cKappaU k odd := rfl

theorem cKappaPauliTable_V (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).V = cKappaV k odd := rfl

theorem cKappaPauliTable_sZ (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).sZ = fun _ => false := rfl

theorem cKappaPauliTable_sX (k : ℕ) (hk : 1 ≤ k) (odd : Bool) :
    (cKappaPauliTable k hk odd).sX = fun _ => false := rfl

/-- Specializing `cKappaPauliTable` to pure Z-Pauli errors `CliffordLink.pauliZ err`. -/
theorem cKappa_pauliZ_conj {k : ℕ} (hk : 1 ≤ k) (odd : Bool)
    (err : Fin (2 ^ k) → Bool) (ψ : Ket (Fin (2 ^ k))) :
    run (cKappa k odd) (CliffordLink.pauliZ err ψ) =
      Slots.phase (quadHalf (cKappaA k odd) (cKappaB k odd) err) •
        CliffordLink.pauliXZ (lin (cKappaA k odd) err) (lin (cKappaB k odd) err)
          (run (cKappa k odd) ψ) := by
  have h := (cKappaPauliTable k hk odd).conj (fun _ => false) err ψ
  have hpauli : CliffordLink.pauliXZ (fun _ => false) err ψ = CliffordLink.pauliZ err ψ := by
    funext x; simp [CliffordLink.pauliXZ, CliffordLink.pauliZ]
  have hq0 : quadHalf (cKappaU k odd) (cKappaV k odd) (fun _ => false) = false := by
    have go : ∀ ls : List (Fin (2 ^ k)),
        quadHalfList (cKappaU k odd) (cKappaV k odd) (fun _ => false) ls = false := by
      intro ls
      induction ls with
      | nil => rfl
      | cons y ys ih =>
        rw [quadHalfList, ih, Bool.false_xor]
        clear ih
        induction ys with
        | nil => rfl
        | cons z zs ihz => rw [List.foldr_cons, ihz]; simp
    exact go _
  have hsign : signFn (cKappaA k odd) (cKappaB k odd) (cKappaU k odd) (cKappaV k odd)
      (fun _ => false) (fun _ => false) (fun _ => false) err =
      quadHalf (cKappaA k odd) (cKappaB k odd) err := by
    simp [signFn, bitDot_zero_left, bitDot_zero_right, lin_zero, hq0]
  rw [hpauli] at h
  simpa only [cKappaPauliTable_A, cKappaPauliTable_B, cKappaPauliTable_U, cKappaPauliTable_V,
    cKappaPauliTable_sZ, cKappaPauliTable_sX, hsign, lin_zero, Bool.false_xor] using h

end CKappaTable

/-! ## 2. Exact `U_F`-conjugated `copyEncoder` + `diagQA` commutation -/

section CopyEncoderUF

/-- Polymorphic wire space `(home ⊕ copy) ⊕ probe`. -/
abbrev CopyProbeWire (Y P : Type) := (Y ⊕ Y) ⊕ P

/-- Wire space `(Fin (2 ^ k) ⊕ Fin (2 ^ k)) ⊕ P` for `copyEncoder_UF_diagQA_exact`. -/
abbrev Wire (k : ℕ) (P : Type) := (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ⊕ P

/-- Diagonal probe-controlled phase `U_F` on the copy register: `(-1)^{⨁_w (y_w ∧ G w p)}`. -/
def ufCopyPhase {Y P : Type} [Fintype Y] (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) : Ket (CopyProbeWire Y P) :=
  fun x => (∏ w : Y, Slots.phase (x (.inl (.inr w)) && G w (x ∘ Sum.inr))) * ψ x

/-- Probe-controlled X-shift on the copy register: `y_w ↦ y_w ⊕ G w p`. -/
def xCopyMask {Y P : Type} (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) : Ket (CopyProbeWire Y P) :=
  fun x =>
    ψ (Sum.elim
      (Sum.elim (fun w => x (.inl (.inl w)))
        (fun w => xor (x (.inl (.inr w))) (G w (x ∘ Sum.inr))))
      (x ∘ Sum.inr))

private theorem xCopyMask_involutive {Y P : Type} (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) :
    xCopyMask G (xCopyMask G ψ) = ψ := by
  funext x
  dsimp only [xCopyMask]
  apply congrArg ψ
  funext i
  rcases i with (w | w) | p <;> simp [Function.comp_def]

private theorem ufCopyPhase_involutive {Y P : Type} [Fintype Y] (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) :
    ufCopyPhase G (ufCopyPhase G ψ) = ψ := by
  funext x
  simp only [ufCopyPhase, ← mul_assoc, ← Finset.prod_mul_distrib, phase_sq_b,
    Finset.prod_const_one, one_mul]

private theorem parallel_home_comm_xCopyMask {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (K : Program Y) (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel K ([] : Program Y)) ([] : Program P)) (xCopyMask G ψ) =
      xCopyMask G (run (parallel (parallel K ([] : Program Y)) ([] : Program P)) ψ) := by
  funext x
  rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
  dsimp only [xCopyMask]
  rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
  congr 1

private theorem allH_ufCopyPhase_comm {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (G : Y → (P → Bool) → Bool) (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) (ufCopyPhase G ψ) =
      xCopyMask G
        (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) ψ) := by
  funext x
  rw [run_parallel_left_eval_b, run_parallel_right_eval_b]
  dsimp only [xCopyMask]
  rw [run_parallel_left_eval_b, run_parallel_right_eval_b]
  have hslice : Spectator.rightSlice (Spectator.slice (ufCopyPhase G ψ) (x ∘ Sum.inr))
      (x ∘ Sum.inl ∘ Sum.inl) =
      CliffordLink.pauliZ (fun w => G w (x ∘ Sum.inr))
        (Spectator.rightSlice (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl ∘ Sum.inl)) := by
    funext y
    simp only [Spectator.rightSlice, Spectator.slice, ufCopyPhase, CliffordLink.pauliZ, charY,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    rw [Bool.and_comm]
    rfl
  change run [allHLayer Y]
      (Spectator.rightSlice (Spectator.slice (ufCopyPhase G ψ) (x ∘ Sum.inr))
        (x ∘ Sum.inl ∘ Sum.inl)) (x ∘ Sum.inl ∘ Sum.inr) = _
  rw [hslice, allHLayer_pauliZ_conj]
  simp only [CliffordLink.pauliX, Function.comp_apply]
  congr 1

private theorem allH_xCopyMask_comm {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (G : Y → (P → Bool) → Bool) (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) (xCopyMask G ψ) =
      ufCopyPhase G
        (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) ψ) := by
  have hH2 : ∀ φ : Ket (CopyProbeWire Y P),
      run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P))
        (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) φ) = φ := by
    intro φ
    funext x
    rw [run_parallel_left_eval_b, Spectator.parallel_slice, run_parallel_right_eval_b,
      Spectator.parallel_right_slice, allHLayer_self_inv]
    simp [Spectator.rightSlice, Spectator.slice]
  have h1 := allH_ufCopyPhase_comm G
    (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) ψ)
  rw [hH2] at h1
  have h2 := congrArg
    (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P))) h1
  rw [hH2] at h2
  exact h2.symm

private theorem parallel_pair_cancel {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (K Kinv : Program Y)
    (hK : ∀ φ : Ket Y, run K (run Kinv φ) = φ) (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel K [allHLayer Y]) ([] : Program P))
        (run (parallel (parallel Kinv [allHLayer Y]) ([] : Program P)) ψ) = ψ := by
  funext x
  rw [run_parallel_left_eval_b, Spectator.parallel_slice,
    parallel_split_run_b K [allHLayer Y], parallel_split_run_b Kinv [allHLayer Y],
    ← parallel_comm_run_b K [allHLayer Y]]
  have hH : ∀ φ : Ket (Y ⊕ Y),
      run (parallel ([] : Program Y) [allHLayer Y])
        (run (parallel ([] : Program Y) [allHLayer Y]) φ) = φ := by
    intro φ
    funext z
    rw [run_parallel_right_eval_b, Spectator.parallel_right_slice, allHLayer_self_inv]
    simp [Spectator.rightSlice]
  have hC : ∀ φ : Ket (Y ⊕ Y),
      run (parallel K ([] : Program Y)) (run (parallel Kinv ([] : Program Y)) φ) = φ := by
    intro φ
    funext z
    rw [run_parallel_left_eval_b, Spectator.parallel_slice, hK]
    simp [Spectator.slice]
  rw [hH, hC]
  simp [Spectator.slice]

private theorem parallel_pair_ufCopyPhase_comm {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (K : Program Y) (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel K [allHLayer Y]) ([] : Program P)) (ufCopyPhase G ψ) =
      xCopyMask G (run (parallel (parallel K [allHLayer Y]) ([] : Program P)) ψ) := by
  have hsplit (φ : Ket (CopyProbeWire Y P)) :
      run (parallel (parallel K [allHLayer Y]) ([] : Program P)) φ =
        run (parallel (parallel K ([] : Program Y)) ([] : Program P))
          (run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P)) φ) := by
    funext x
    rw [run_parallel_left_eval_b, run_parallel_left_eval_b, Spectator.parallel_slice,
      parallel_split_run_b K [allHLayer Y], parallel_comm_run_b]
  rw [hsplit, hsplit, allH_ufCopyPhase_comm, parallel_home_comm_xCopyMask]

private theorem parallel_pair_xCopyMask_comm {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P] (K : Program Y) (G : Y → (P → Bool) → Bool)
    (ψ : Ket (CopyProbeWire Y P)) :
    run (parallel (parallel K [allHLayer Y]) ([] : Program P)) (xCopyMask G ψ) =
      ufCopyPhase G (run (parallel (parallel K [allHLayer Y]) ([] : Program P)) ψ) := by
  have hsplit (φ : Ket (CopyProbeWire Y P)) :
      run (parallel (parallel K [allHLayer Y]) ([] : Program P)) φ =
        run (parallel (parallel ([] : Program Y) [allHLayer Y]) ([] : Program P))
          (run (parallel (parallel K ([] : Program Y)) ([] : Program P)) φ) := by
    funext x
    rw [run_parallel_left_eval_b, run_parallel_left_eval_b, Spectator.parallel_slice,
      parallel_split_run_b K [allHLayer Y]]
  rw [hsplit, hsplit, parallel_home_comm_xCopyMask, allH_xCopyMask_comm]

/-- Single-copy fanout layer on `Fin (2 ^ k) ⊕ Fin (2 ^ k)`. -/
def fanout1 (k : ℕ) : Layer (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
  cnotCopyLayer (Fin (2 ^ k))

/-- `U_F`-conjugated logical bit `z̃_u(x, y, p) = x_u ⊕ ⨁_w (A_C(u, w) ∧ (y_w ⊕ G w p))`. -/
def tildeBit (k : ℕ) (odd : Bool) {P : Type} (G : Fin (2 ^ k) → (P → Bool) → Bool)
    (u : Fin (2 ^ k)) (x : Wire k P → Bool) : Bool :=
  xor (x (.inl (.inl u)))
    (Finset.univ.toList.foldr
      (fun w acc => xor (cKappaZX k odd u w && xor (x (.inl (.inr w))) (G w (x ∘ Sum.inr))) acc)
      false)

/-- Controlled `U_F`-conjugated quadratic phase `(-1)^{h q_A(z̃)}`. -/
def tildeDiagQA (k : ℕ) (odd h : Bool) {P : Type} (G : Fin (2 ^ k) → (P → Bool) → Bool)
    (ψ : Ket (Wire k P)) : Ket (Wire k P) :=
  fun x =>
    if h then Slots.phase (pairQuad (transpositionPairs k odd) (fun u => tildeBit k odd G u x)) * ψ x
    else ψ x

private def tildeBit0 (k : ℕ) (odd : Bool) (u : Fin (2 ^ k))
    (z : Fin (2 ^ k) ⊕ Fin (2 ^ k) → Bool) : Bool :=
  xor (z (.inl u))
    (Finset.univ.toList.foldr (fun w acc => xor (cKappaZX k odd u w && z (.inr w)) acc) false)

private def copyEncoder1 (k : ℕ) (odd : Bool) : Program (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
  parallel (cKappa k odd) ([] : Program (Fin (2 ^ k))) ++
    [cnotCopyLayer (Fin (2 ^ k))] ++
    parallel (cKappaInv k odd) [allHLayer (Fin (2 ^ k))]

private theorem copyEncoder1_comm_Z {k : ℕ} (hk : 1 ≤ k) (odd : Bool)
    (u : Fin (2 ^ k)) (φ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
    run (copyEncoder1 k odd) (fun z => Slots.phase (z (.inl u)) * φ z) =
      fun z => Slots.phase (tildeBit0 k odd u z) * run (copyEncoder1 k odd) φ z := by
  let a := cKappaZX k odd u
  let b := cKappaZZ k odd u
  let liftL : (Ket (Fin (2 ^ k)) → Ket (Fin (2 ^ k))) →
      Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) → Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
    fun F χ z => F (Spectator.slice χ (z ∘ Sum.inr)) (z ∘ Sum.inl)
  let liftR : (Ket (Fin (2 ^ k)) → Ket (Fin (2 ^ k))) →
      Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) → Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
    fun F χ z => F (Spectator.rightSlice χ (z ∘ Sum.inl)) (z ∘ Sum.inr)
  have h1 : run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k))))
        (fun z => Slots.phase (z (.inl u)) * φ z) =
      liftL (CliffordLink.pauliXZ a b)
        (run (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k)))) φ) := by
    funext z
    dsimp only [liftL]
    rw [run_parallel_left_eval_b, Spectator.parallel_slice]
    have hsc : Spectator.slice (fun w => Slots.phase (w (.inl u)) * φ w) (z ∘ Sum.inr) =
        UnswitchedCatalyst.pauliZ u (Spectator.slice φ (z ∘ Sum.inr)) := rfl
    rw [hsc]
    have hconj := cKappa_conj_Z hk odd u (run (cKappa k odd) (Spectator.slice φ (z ∘ Sum.inr)))
    rw [cKappa_cancel] at hconj
    exact congrFun hconj (z ∘ Sum.inl)
  have h2 (χ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
      run [cnotCopyLayer (Fin (2 ^ k))] (liftL (CliffordLink.pauliXZ a b) χ) =
        liftR (CliffordLink.pauliX a)
          (liftL (CliffordLink.pauliXZ a b) (run [cnotCopyLayer (Fin (2 ^ k))] χ)) := by
    funext z
    simp only [run_singleton, cnotCopyLayer_action, liftL, liftR, CliffordLink.pauliXZ,
      CliffordLink.pauliX, Spectator.slice, Spectator.rightSlice, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    apply congrArg χ
    funext i
    rcases i with w | w
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr]
      cases z (.inr w) <;> cases z (.inl w) <;> cases a w <;> rfl
  have h3 (χ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
      run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))])
          (liftR (CliffordLink.pauliX a) (liftL (CliffordLink.pauliXZ a b) χ)) =
        liftR (CliffordLink.pauliZ a)
          (liftL (CliffordLink.pauliXZ a b)
            (run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))]) χ)) := by
    have hleft (ξ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
        run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))])
            (liftL (CliffordLink.pauliXZ a b) ξ) =
          liftL (CliffordLink.pauliXZ a b)
            (run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))]) ξ) := by
      funext z
      rw [run_parallel_right_eval_b]
      have hrs : Spectator.rightSlice (liftL (CliffordLink.pauliXZ a b) ξ) (z ∘ Sum.inl) =
          charY b (z ∘ Sum.inl) •
            Spectator.rightSlice ξ (fun w => xor (z (.inl w)) (a w)) := by
        funext y
        simp [Spectator.rightSlice, Spectator.slice, liftL, CliffordLink.pauliXZ,
          Function.comp_def]
      rw [hrs, ← linearRun_apply, map_smul, linearRun_apply]
      dsimp only [liftL, CliffordLink.pauliXZ, Spectator.slice, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (congrFun (Spectator.parallel_right_slice [allHLayer (Fin (2 ^ k))] ξ
        (fun w => xor (z (.inl w)) (a w))) (z ∘ Sum.inr)).symm
    have hX (ξ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
        run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))])
            (liftR (CliffordLink.pauliX a) ξ) =
          liftR (CliffordLink.pauliZ a)
            (run (parallel ([] : Program (Fin (2 ^ k))) [allHLayer (Fin (2 ^ k))]) ξ) := by
      funext z
      dsimp only [liftR]
      rw [run_parallel_right_eval_b, Spectator.parallel_right_slice]
      exact congrFun (allHLayer_pauliX_conj a (Spectator.rightSlice ξ (z ∘ Sum.inl))) (z ∘ Sum.inr)
    rw [hX, hleft]
  have h4 (χ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
      run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k))))
          (liftR (CliffordLink.pauliZ a) (liftL (CliffordLink.pauliXZ a b) χ)) =
        liftR (CliffordLink.pauliZ a)
          (liftL (UnswitchedCatalyst.pauliZ u)
            (run (parallel (cKappaInv k odd) ([] : Program (Fin (2 ^ k)))) χ)) := by
    funext z
    rw [run_parallel_left_eval_b]
    have hsc : Spectator.slice
          (liftR (CliffordLink.pauliZ a) (liftL (CliffordLink.pauliXZ a b) χ)) (z ∘ Sum.inr) =
        charY a (z ∘ Sum.inr) •
          CliffordLink.pauliXZ a b (Spectator.slice χ (z ∘ Sum.inr)) := by
      funext y
      simp [Spectator.slice, Spectator.rightSlice, liftR, liftL, CliffordLink.pauliZ,
        CliffordLink.pauliXZ, Function.comp_def]
    rw [hsc, ← linearRun_apply, map_smul, linearRun_apply]
    have hinv : run (cKappaInv k odd)
          (CliffordLink.pauliXZ a b (Spectator.slice χ (z ∘ Sum.inr))) =
        UnswitchedCatalyst.pauliZ u (run (cKappaInv k odd) (Spectator.slice χ (z ∘ Sum.inr))) := by
      have hc := congrArg (run (cKappaInv k odd))
        (cKappa_conj_Z hk odd u (Spectator.slice χ (z ∘ Sum.inr)))
      rw [cKappa_cancel, unswitched_pauliXZ_eq_cliffordLink] at hc
      exact hc.symm
    rw [hinv]
    dsimp only [liftR, liftL, CliffordLink.pauliZ, UnswitchedCatalyst.pauliZ,
      Spectator.rightSlice, Spectator.slice, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hrec : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
    simp only [hrec]
    rw [run_parallel_left_eval_b]
  simp only [copyEncoder1, run_append]
  rw [h1, h2, parallel_split_run_b (cKappaInv k odd), ← parallel_comm_run_b (cKappaInv k odd),
    h3, h4, parallel_comm_run_b, ← parallel_split_run_b]
  funext z
  simp only [liftR, liftL, CliffordLink.pauliZ, UnswitchedCatalyst.pauliZ, Spectator.slice,
    Spectator.rightSlice, tildeBit0, phase_xor_b, phase_foldr_xor_b, Finset.prod_map_toList,
    charY, a, Function.comp_apply]
  have hrec : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simp only [hrec]
  ring

private theorem copyEncoder1_comm_cz {k : ℕ} (hk : 1 ≤ k) (odd : Bool)
    (u v : Fin (2 ^ k)) (φ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
    run (copyEncoder1 k odd) (fun z => Slots.phase (z (.inl u) && z (.inl v)) * φ z) =
      fun z => Slots.phase (tildeBit0 k odd u z && tildeBit0 k odd v z) *
        run (copyEncoder1 k odd) φ z := by
  let Zu : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) → Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
    fun χ z => Slots.phase (z (.inl u)) * χ z
  let Zv : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) → Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
    fun χ z => Slots.phase (z (.inl v)) * χ z
  have hlin : (fun z => Slots.phase (z (.inl u) && z (.inl v)) * φ z) =
      (1 / 2 : ℂ) • (φ + Zu φ + Zv φ - Zu (Zv φ)) := by
    funext z
    simp only [Zu, Zv, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, phase_and_linear]
    ring
  rw [hlin, ← linearRun_apply, map_smul, map_sub, map_add, map_add]
  simp only [linearRun_apply]
  dsimp only [Zu, Zv]
  rw [copyEncoder1_comm_Z hk odd u φ, copyEncoder1_comm_Z hk odd v φ,
    copyEncoder1_comm_Z hk odd u (fun z => Slots.phase (z (.inl v)) * φ z),
    copyEncoder1_comm_Z hk odd v φ]
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, phase_and_linear]
  ring

private theorem copyEncoder1_comm_pairQuad {k : ℕ} (hk : 1 ≤ k) (odd : Bool)
    (ps : List (Fin (2 ^ k) × Fin (2 ^ k))) (φ : Ket (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :
    run (copyEncoder1 k odd) (fun z => Slots.phase (pairQuad ps (z ∘ Sum.inl)) * φ z) =
      fun z => Slots.phase (pairQuad ps (fun u => tildeBit0 k odd u z)) *
        run (copyEncoder1 k odd) φ z := by
  induction ps generalizing φ with
  | nil =>
    simp [pairQuad, Slots.phase]
  | cons p ps ih =>
    have hcons : (fun z => Slots.phase (pairQuad (p :: ps) (z ∘ Sum.inl)) * φ z) =
        fun z => Slots.phase (z (.inl p.1) && z (.inl p.2)) *
          (Slots.phase (pairQuad ps (z ∘ Sum.inl)) * φ z) := by
      funext z
      simp only [pairQuad, List.foldr_cons, phase_xor_b, Function.comp_apply]
      ring
    rw [hcons, copyEncoder1_comm_cz hk odd p.1 p.2, ih φ]
    funext z
    simp only [pairQuad, List.foldr_cons, phase_xor_b]
    ring

/-- Exact `U_F`-conjugated `copyEncoder` + `diagQA` commutation on `Wire k P`. -/
theorem copyEncoder_UF_diagQA_exact {k : ℕ} (hk : 1 ≤ k) (odd h : Bool)
    {P : Type} [Fintype P] [DecidableEq P]
    (G : Fin (2 ^ k) → (P → Bool) → Bool) (ψ : Ket (Wire k P)) :
    run (parallel (parallel (cKappa k odd) [allHLayer (Fin (2 ^ k))]) ([] : Program P))
      (tildeDiagQA k odd h G
        (run (parallel (parallel (cKappaInv k odd) [allHLayer (Fin (2 ^ k))]) ([] : Program P))
          (ufCopyPhase G
            (run (parallel [cnotCopyLayer (Fin (2 ^ k))] ([] : Program P))
              (run (parallel (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k)))) ([] : Program P)) ψ))))) =
    ufCopyPhase G
      (run (parallel [cnotCopyLayer (Fin (2 ^ k))] ([] : Program P))
        (run (parallel (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k)))) ([] : Program P))
          (fun x => (if h then Slots.phase (qA k odd (fun u => x (.inl (.inl u)))) else 1) * ψ x))) := by
  cases h with
  | false =>
    simp only [Bool.false_eq_true, ite_false, one_mul]
    exact parallel_pair_cancel (cKappa k odd) (cKappaInv k odd) (cKappaInv_cancel k odd) _
  | true =>
    let D0 : Ket (Wire k P) → Ket (Wire k P) :=
      fun φ x => Slots.phase (pairQuad (transpositionPairs k odd) (fun u => tildeBit0 k odd u (x ∘ Sum.inl))) * φ x
    have hV_U :
        run (parallel (parallel (cKappaInv k odd) [allHLayer (Fin (2 ^ k))]) ([] : Program P))
          (ufCopyPhase G
            (run (parallel [cnotCopyLayer (Fin (2 ^ k))] ([] : Program P))
              (run (parallel (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k)))) ([] : Program P)) ψ))) =
        xCopyMask G
          (run (parallel (copyEncoder1 k odd) ([] : Program P)) ψ) := by
      rw [parallel_pair_ufCopyPhase_comm]
      congr 1
    have hD_X (χ : Ket (Wire k P)) : tildeDiagQA k odd true G (xCopyMask G χ) = xCopyMask G (D0 χ) := by
      funext x
      simp only [tildeDiagQA, ite_true, xCopyMask, D0]
      rfl
    have hComm :
        D0 (run (parallel (copyEncoder1 k odd) ([] : Program P)) ψ) =
          run (parallel (copyEncoder1 k odd) ([] : Program P))
            (fun x => Slots.phase (qA k odd (fun u => x (.inl (.inl u)))) * ψ x) := by
      funext x
      dsimp only [D0]
      rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
      have hq : Spectator.slice (fun w => Slots.phase (qA k odd (fun u => w (.inl (.inl u)))) * ψ w)
          (x ∘ Sum.inr) =
          fun z => Slots.phase (pairQuad (transpositionPairs k odd) (z ∘ Sum.inl)) *
            Spectator.slice ψ (x ∘ Sum.inr) z := rfl
      rw [hq, copyEncoder1_comm_pairQuad hk odd]
    rw [hV_U, hD_X, hComm, parallel_pair_xCopyMask_comm]
    congr 1
    have hExpand (φ : Ket (Wire k P)) :
        run (parallel (copyEncoder1 k odd) ([] : Program P)) φ =
          run (parallel (parallel (cKappaInv k odd) [allHLayer (Fin (2 ^ k))]) ([] : Program P))
            (run (parallel [cnotCopyLayer (Fin (2 ^ k))] ([] : Program P))
              (run (parallel (parallel (cKappa k odd) ([] : Program (Fin (2 ^ k)))) ([] : Program P)) φ)) := by
      funext x
      rw [run_parallel_left_eval_b, run_parallel_left_eval_b,
        Spectator.parallel_slice, Spectator.parallel_slice]
      simp only [copyEncoder1, run_append]
    rw [hExpand, parallel_pair_cancel (cKappa k odd) (cKappaInv k odd) (cKappaInv_cancel k odd)]
    simp only [ite_true]

end CopyEncoderUF

/-! ## 3. Exact `U_F`-conjugated input-pre copy commutation (`inPre_UF_diagZ_exact`) -/

section InPreUF

/-- Wire space `(Y ⊕ Y) ⊕ P` for `inPre_UF_diagZ_exact`. -/
abbrev InPreWire (Y P : Type) := (Y ⊕ Y) ⊕ P

/-- `U_F`-conjugated logical Z-bit `x_w ⊕ y_w ⊕ G w p`. -/
def tildeZBit {Y P : Type} (G : Y → (P → Bool) → Bool) (w : Y) (x : InPreWire Y P → Bool) : Bool :=
  xor (x (.inl (.inl w))) (xor (x (.inl (.inr w))) (G w (x ∘ Sum.inr)))

/-- Diagonal `U_F`-conjugated phase `(-1)^{b · tildeZBit G}`. -/
def tildeDiagZ {Y P : Type} [Fintype Y] (b : Y → Bool) (G : Y → (P → Bool) → Bool)
    (ψ : Ket (InPreWire Y P)) : Ket (InPreWire Y P) :=
  fun x => (∏ w : Y, Slots.phase (b w && tildeZBit G w x)) * ψ x

private def inPreEnc (Y : Type) [Fintype Y] [DecidableEq Y] : Program (Y ⊕ Y) :=
  parallel [allHLayer Y] ([] : Program Y) ++
    [cnotCopyLayer Y] ++
    parallel [allHLayer Y] [allHLayer Y]

private theorem inPreEnc_comm_Z {Y : Type} [Fintype Y] [DecidableEq Y]
    (b : Y → Bool) (φ : Ket (Y ⊕ Y)) :
    run (inPreEnc Y) (fun z => (∏ w : Y, Slots.phase (b w && z (.inl w))) * φ z) =
      fun z => (∏ w : Y, Slots.phase (b w && xor (z (.inl w)) (z (.inr w)))) *
        run (inPreEnc Y) φ z := by
  let liftL : (Ket Y → Ket Y) → Ket (Y ⊕ Y) → Ket (Y ⊕ Y) :=
    fun F χ z => F (Spectator.slice χ (z ∘ Sum.inr)) (z ∘ Sum.inl)
  let liftR : (Ket Y → Ket Y) → Ket (Y ⊕ Y) → Ket (Y ⊕ Y) :=
    fun F χ z => F (Spectator.rightSlice χ (z ∘ Sum.inl)) (z ∘ Sum.inr)
  have h1 : run (parallel [allHLayer Y] ([] : Program Y))
        (fun z => (∏ w : Y, Slots.phase (b w && z (.inl w))) * φ z) =
      liftL (CliffordLink.pauliX b) (run (parallel [allHLayer Y] ([] : Program Y)) φ) := by
    funext z
    dsimp only [liftL]
    rw [run_parallel_left_eval_b, Spectator.parallel_slice]
    exact congrFun (allHLayer_pauliZ_conj b (Spectator.slice φ (z ∘ Sum.inr))) (z ∘ Sum.inl)
  have h2 (χ : Ket (Y ⊕ Y)) :
      run [cnotCopyLayer Y] (liftL (CliffordLink.pauliX b) χ) =
        liftR (CliffordLink.pauliX b) (liftL (CliffordLink.pauliX b) (run [cnotCopyLayer Y] χ)) := by
    funext z
    simp only [run_singleton, cnotCopyLayer_action, liftL, liftR, CliffordLink.pauliX,
      Spectator.slice, Spectator.rightSlice, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    apply congrArg χ
    funext i
    rcases i with w | w
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr]
      cases z (.inr w) <;> cases z (.inl w) <;> cases b w <;> rfl
  have h3 (χ : Ket (Y ⊕ Y)) :
      run (parallel [allHLayer Y] [allHLayer Y])
          (liftR (CliffordLink.pauliX b) (liftL (CliffordLink.pauliX b) χ)) =
        liftR (CliffordLink.pauliZ b)
          (liftL (CliffordLink.pauliZ b) (run (parallel [allHLayer Y] [allHLayer Y]) χ)) := by
    rw [parallel_split_run_b [allHLayer Y] [allHLayer Y],
      parallel_split_run_b [allHLayer Y] [allHLayer Y]]
    have hL (ξ : Ket (Y ⊕ Y)) :
        run (parallel [allHLayer Y] ([] : Program Y)) (liftL (CliffordLink.pauliX b) ξ) =
          liftL (CliffordLink.pauliZ b) (run (parallel [allHLayer Y] ([] : Program Y)) ξ) := by
      funext z
      dsimp only [liftL]
      rw [run_parallel_left_eval_b, Spectator.parallel_slice]
      exact congrFun (allHLayer_pauliX_conj b (Spectator.slice ξ (z ∘ Sum.inr))) (z ∘ Sum.inl)
    have hR (ξ : Ket (Y ⊕ Y)) :
        run (parallel ([] : Program Y) [allHLayer Y]) (liftR (CliffordLink.pauliX b) ξ) =
          liftR (CliffordLink.pauliZ b) (run (parallel ([] : Program Y) [allHLayer Y]) ξ) := by
      funext z
      dsimp only [liftR]
      rw [run_parallel_right_eval_b, Spectator.parallel_right_slice]
      exact congrFun (allHLayer_pauliX_conj b (Spectator.rightSlice ξ (z ∘ Sum.inl))) (z ∘ Sum.inr)
    have hL_comm_R (ξ : Ket (Y ⊕ Y)) :
        run (parallel [allHLayer Y] ([] : Program Y)) (liftR (CliffordLink.pauliX b) ξ) =
          liftR (CliffordLink.pauliX b) (run (parallel [allHLayer Y] ([] : Program Y)) ξ) := by
      funext z
      dsimp only [liftR]
      rw [run_parallel_left_eval_b]
      have hsc : Spectator.slice (liftR (CliffordLink.pauliX b) ξ) (z ∘ Sum.inr) =
          Spectator.slice ξ (fun w => xor (z (.inr w)) (b w)) := rfl
      rw [hsc]
      exact (congrFun (Spectator.parallel_slice [allHLayer Y] ξ
        (fun w => xor (z (.inr w)) (b w))) (z ∘ Sum.inl)).symm
    have hR_comm_LZ (ξ : Ket (Y ⊕ Y)) :
        run (parallel ([] : Program Y) [allHLayer Y]) (liftL (CliffordLink.pauliZ b) ξ) =
          liftL (CliffordLink.pauliZ b) (run (parallel ([] : Program Y) [allHLayer Y]) ξ) := by
      funext z
      dsimp only [liftL]
      rw [run_parallel_right_eval_b]
      have hrs : Spectator.rightSlice (liftL (CliffordLink.pauliZ b) ξ) (z ∘ Sum.inl) =
          charY b (z ∘ Sum.inl) • Spectator.rightSlice ξ (z ∘ Sum.inl) := by
        funext y
        simp [Spectator.rightSlice, Spectator.slice, liftL, CliffordLink.pauliZ, Function.comp_def]
      rw [hrs, ← linearRun_apply, map_smul, linearRun_apply]
      dsimp only [CliffordLink.pauliZ, Spectator.slice, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (congrFun (Spectator.parallel_right_slice [allHLayer Y] ξ (z ∘ Sum.inl))
        (z ∘ Sum.inr)).symm
    rw [hL_comm_R, hL, hR, hR_comm_LZ]
  simp only [inPreEnc, run_append]
  rw [h1, h2, h3]
  funext z
  simp only [liftR, liftL, CliffordLink.pauliZ, charY, Spectator.slice, Spectator.rightSlice,
    Function.comp_apply]
  have hrec : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simp only [hrec]
  rw [← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  cases b w <;> cases z (.inl w) <;> cases z (.inr w) <;> norm_num [Slots.phase]

/-- Exact `U_F`-conjugated `(H ⊗ H) ∘ CNOT ∘ (H ⊗ I)` + `diagZ` commutation on `InPreWire Y P`. -/
theorem inPre_UF_diagZ_exact {Y P : Type} [Fintype Y] [DecidableEq Y]
    [Fintype P] [DecidableEq P]
    (b : Y → Bool) (G : Y → (P → Bool) → Bool) (ψ : Ket (InPreWire Y P)) :
    run (parallel (parallel [allHLayer Y] [allHLayer Y]) ([] : Program P))
      (tildeDiagZ b G
        (run (parallel (parallel [allHLayer Y] [allHLayer Y]) ([] : Program P))
          (ufCopyPhase G
            (run (parallel [cnotCopyLayer Y] ([] : Program P))
              (run (parallel (parallel [allHLayer Y] ([] : Program Y)) ([] : Program P)) ψ))))) =
    ufCopyPhase G
      (run (parallel [cnotCopyLayer Y] ([] : Program P))
        (run (parallel (parallel [allHLayer Y] ([] : Program Y)) ([] : Program P))
          (fun x => (∏ w : Y, Slots.phase (b w && x (.inl (.inl w)))) * ψ x))) := by
  let D0 : Ket (InPreWire Y P) → Ket (InPreWire Y P) :=
    fun φ x => (∏ w : Y, Slots.phase (b w && xor (x (.inl (.inl w))) (x (.inl (.inr w))))) * φ x
  have hV_U :
      run (parallel (parallel [allHLayer Y] [allHLayer Y]) ([] : Program P))
        (ufCopyPhase G
          (run (parallel [cnotCopyLayer Y] ([] : Program P))
            (run (parallel (parallel [allHLayer Y] ([] : Program Y)) ([] : Program P)) ψ))) =
      xCopyMask G (run (parallel (inPreEnc Y) ([] : Program P)) ψ) := by
    rw [parallel_pair_ufCopyPhase_comm]
    congr 1
  have hD_X (χ : Ket (InPreWire Y P)) : tildeDiagZ b G (xCopyMask G χ) = xCopyMask G (D0 χ) := by
    funext x
    simp only [tildeDiagZ, tildeZBit, xCopyMask, D0]
    rfl
  have hComm :
      D0 (run (parallel (inPreEnc Y) ([] : Program P)) ψ) =
        run (parallel (inPreEnc Y) ([] : Program P))
          (fun x => (∏ w : Y, Slots.phase (b w && x (.inl (.inl w)))) * ψ x) := by
    funext x
    dsimp only [D0]
    rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
    have hsc : Spectator.slice (fun u => (∏ w : Y, Slots.phase (b w && u (.inl (.inl w)))) * ψ u)
        (x ∘ Sum.inr) =
        fun z => (∏ w : Y, Slots.phase (b w && z (.inl w))) *
          Spectator.slice ψ (x ∘ Sum.inr) z := rfl
    rw [hsc, inPreEnc_comm_Z b]
    rfl
  rw [hV_U, hD_X, hComm, parallel_pair_xCopyMask_comm]
  congr 1
  have hExpand (φ : Ket (InPreWire Y P)) :
      run (parallel (inPreEnc Y) ([] : Program P)) φ =
        run (parallel (parallel [allHLayer Y] [allHLayer Y]) ([] : Program P))
          (run (parallel [cnotCopyLayer Y] ([] : Program P))
            (run (parallel (parallel [allHLayer Y] ([] : Program Y)) ([] : Program P)) φ)) := by
    funext x
    rw [run_parallel_left_eval_b, run_parallel_left_eval_b,
      Spectator.parallel_slice, Spectator.parallel_slice]
    simp only [inPreEnc, run_append]
  rw [hExpand, parallel_pair_cancel [allHLayer Y] [allHLayer Y] allHLayer_self_inv]

end InPreUF

/-! ## 4. Full physical site contraction under unswitched `cKappa` readout -/

section SiteContraction

/-- Equivalence between `Position k = ZMod (2 ^ (k + 1))` and `Fin (2 ^ (k + 1))`. -/
def rowFinEquiv (k : ℕ) : Position k ≃ Fin (2 ^ (k + 1)) :=
  (ZMod.finEquiv (2 ^ (k + 1))).toEquiv.symm

/-- Equivalence between `Output (Rows k) k` and `Rows k × Fin (2 ^ (k + 1))`. -/
def catEquiv (k : ℕ) : Output (Rows k) k ≃ Rows k × Fin (2 ^ (k + 1)) :=
  Equiv.prodCongr (Equiv.refl (Rows k)) (rowFinEquiv k)

/-- Relabelled physical wire space of an arity-`k + 1` sign site. -/
abbrev SiteWire (k : ℕ) := (Fin (k + 1) ⊕ Fin (k + 1)) ⊕ (Rows k × Fin (2 ^ (k + 1)))

/-- Equivalence from `SignResource.Physical k` to `SiteWire k`. -/
def physEquiv (k : ℕ) : Physical k ≃ SiteWire k :=
  Equiv.sumCongr (Equiv.refl (Fin (k + 1) ⊕ Fin (k + 1))) (catEquiv k)

private theorem rowFinEquiv_symm_eq (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    (rowFinEquiv k).symm j = (j.val : Position k) := by
  have hval (n : ℕ) [NeZero n] (i : Fin n) : ((ZMod.finEquiv n) i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  apply ZMod.val_injective (2 ^ (k + 1))
  change ((ZMod.finEquiv (2 ^ (k + 1))) j).val = ((j.val : ZMod (2 ^ (k + 1)))).val
  rw [ZMod.val_natCast_of_lt j.isLt, hval]

/-- Subset-size parity (`odd` flag) for row `m : Rows k`, independent of the word `x`. -/
def rowOdd (k : ℕ) (m : Rows k) : Bool :=
  (controlWord (k + 1) (fun _ => false) false false m.val).1

theorem controlWord_fst_indep (n : ℕ) (x y : Word n) (odd b1 b2 : Bool) (m : BitMask n) :
    (controlWord n x odd b1 m).1 = (controlWord n y odd b2 m).1 := by
  induction n generalizing odd b1 b2 with
  | zero => rfl
  | succ n ih =>
    obtain ⟨pick, m⟩ := m
    cases pick
    · exact ih (x ∘ Fin.succ) (y ∘ Fin.succ) odd b1 b2 m
    · exact ih (x ∘ Fin.succ) (y ∘ Fin.succ) (!odd) (xor b1 (x 0)) (xor b2 (y 0)) m

/-- Canonical bundle equivalence over `Rows k` with fiber `Fin (2 ^ (k + 1))`. -/
def rowBundleEquiv (k : ℕ) :
    FamilyPreparation.Bundle (fun _ : Rows k => Fin (2 ^ (k + 1)))
        (Finset.univ : Finset (Rows k)).toList ≃
      Rows k × Fin (2 ^ (k + 1)) :=
  (Equiv.ofBijective
      (FamilyPreparation.index (fun _ : Rows k => Fin (2 ^ (k + 1)))
        (Finset.univ : Finset (Rows k)).toList)
      ⟨FamilyPreparation.index_injective _ (Finset.nodup_toList _),
       Pairing.RoundLayout.index_surjective_of_mem _
         (fun m => Finset.mem_toList.mpr (Finset.mem_univ m))⟩).trans
    (Equiv.sigmaEquivProd (Rows k) (Fin (2 ^ (k + 1))))

/-- Run a family of row programs in parallel on `Rows k × Fin (2 ^ (k + 1))`. -/
def rowParallel (k : ℕ) (progs : Rows k → Program (Fin (2 ^ (k + 1)))) :
    Program (Rows k × Fin (2 ^ (k + 1))) :=
  (FamilyPreparation.runTogether (fun _ : Rows k => Fin (2 ^ (k + 1))) progs
    (Finset.univ : Finset (Rows k)).toList).map (Layer.rename (rowBundleEquiv k).toEmbedding)

theorem rowParallel_clifford (k : ℕ) (progs : Rows k → Program (Fin (2 ^ (k + 1))))
    (hc : ∀ m : Rows k, IsClifford (progs m)) :
    IsClifford (rowParallel k progs) := by
  unfold rowParallel
  exact CubicStage.map_clifford _ (FamilyClocks.together_clifford _ _ _ hc)

private theorem rowBundle_product_eval (k : ℕ)
    (ψ : Rows k → Ket (Fin (2 ^ (k + 1))))
    (is : List (Rows k)) (nd : is.Nodup) (z : ((_ : Rows k) × Fin (2 ^ (k + 1))) → Bool) :
    FamilyPreparation.product (fun _ : Rows k => Fin (2 ^ (k + 1))) ψ is
        (z ∘ FamilyPreparation.index (fun _ : Rows k => Fin (2 ^ (k + 1))) is) =
      ∏ m ∈ is.toFinset, ψ m (fun j => z ⟨m, j⟩) := by
  induction is with
  | nil => simp [FamilyPreparation.product]
  | cons a is ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nd
    have hnot : a ∉ is.toFinset := by simpa [List.mem_toFinset] using hfresh
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    change ψ a (fun j => z ⟨a, j⟩) *
      FamilyPreparation.product (fun _ : Rows k => Fin (2 ^ (k + 1))) ψ is
        (z ∘ FamilyPreparation.index (fun _ : Rows k => Fin (2 ^ (k + 1))) is) = _
    rw [ih hnd]

private theorem relabel_rowBundleEquiv_product (k : ℕ) (ψ : Rows k → Ket (Fin (2 ^ (k + 1)))) :
    relabel (rowBundleEquiv k)
      (FamilyPreparation.product (fun _ : Rows k => Fin (2 ^ (k + 1))) ψ
        (Finset.univ : Finset (Rows k)).toList) =
      fun u => ∏ m : Rows k, ψ m (fun j => u (m, j)) := by
  funext u
  let z : ((_ : Rows k) × Fin (2 ^ (k + 1))) → Bool := fun ⟨m, j⟩ => u (m, j)
  change FamilyPreparation.product (fun _ : Rows k => Fin (2 ^ (k + 1))) ψ
      (Finset.univ : Finset (Rows k)).toList (u ∘ rowBundleEquiv k) = _
  have hcomp : u ∘ rowBundleEquiv k =
      z ∘ FamilyPreparation.index (fun _ : Rows k => Fin (2 ^ (k + 1)))
        (Finset.univ : Finset (Rows k)).toList := rfl
  rw [hcomp, rowBundle_product_eval k ψ _ (Finset.nodup_toList _) z]
  have hfin : (Finset.univ : Finset (Rows k)).toList.toFinset = Finset.univ := by
    ext m; simp
  rw [hfin]

/-- Parallel row programs act factorwise on product kets over `Rows k`. -/
theorem rowParallel_prod (k : ℕ) (progs : Rows k → Program (Fin (2 ^ (k + 1))))
    (ψ : Rows k → Ket (Fin (2 ^ (k + 1)))) (u : Rows k × Fin (2 ^ (k + 1)) → Bool) :
    run (rowParallel k progs) (fun v => ∏ m : Rows k, ψ m (fun j => v (m, j))) u =
      ∏ m : Rows k, run (progs m) (ψ m) (fun j => u (m, j)) := by
  rw [← relabel_rowBundleEquiv_product k ψ, rowParallel, rename_run,
    FamilyPreparation.runTogether_exact, relabel_rowBundleEquiv_product]

/-- Shift `PortIn` by a word `s` (action of `CNOT(s → PortIn)` on a fixed classical input `s`). -/
def sitePortInShift (k : ℕ) (s : Fin (k + 1) → Bool) (ψ : Ket (SiteWire k)) : Ket (SiteWire k) :=
  fun w =>
    ψ (Sum.elim
      (Sum.elim (flipWord (fun i => w (.inl (.inl i))) s) (fun i => w (.inl (.inr i))))
      (w ∘ Sum.inr))

/-- Diagonal operator applying `diagQA (k + 1) (rowOdd k m) h_m` and `CliffordLink.pauliZ (err m)`
on each row `m : Rows k`, where `h_m = (controlWord (k + 1) (flipWord μ off) false false m.val).2`. -/
def siteDiagAndErr (k : ℕ) (off μ : Fin (k + 1) → Bool)
    (err : Rows k → Fin (2 ^ (k + 1)) → Bool) (ψ : Ket (SiteWire k)) : Ket (SiteWire k) :=
  fun w =>
    (∏ m : Rows k,
      let odd := rowOdd k m
      let h := (controlWord (k + 1) (flipWord μ off) false false m.val).2
      (if h then Slots.phase (qA (k + 1) odd (fun j => w (.inr (m, j)))) else 1) *
        charY (err m) (fun j => w (.inr (m, j)))) * ψ w

/-- Explicit `x`-independent scalar factor of a contracted unswitched physical site. -/
def siteScalar (k : ℕ) (off μ d : Fin (k + 1) → Bool)
    (err β' : Rows k → Fin (2 ^ (k + 1)) → Bool) : ℂ :=
  Slots.scale ^ (2 * (k + 1)) *
    charY (flipWord μ off) d *
    (∏ m : Rows k,
      let odd := rowOdd k m
      Slots.phase (quadHalf (cKappaA (k + 1) odd) (cKappaB (k + 1) odd) (err m)) *
        charY (lin (cKappaB (k + 1) odd) (err m)) (β' m)) *
    Factory.overlap (codedFactoryAmplitude k) (fun m q =>
      rBBra k (fun v => xor (β' m v) (lin (cKappaA (k + 1) (rowOdd k m)) (err m) v)) q)

/-- Word-indexed live readout sign on `Rows k = LiveMask (k + 1)` (cast-free version of
`SiteCompiler.liveReadSign (List.ofFn x)`). -/
def wordLiveReadSign (k : ℕ) (x : Fin (k + 1) → Bool) (s : Rows k → Bool) : ℂ :=
  ∏ m : Rows k, if (controlWord (k + 1) x false false m.val).2 then Slots.phase (s m) else 1

/-- Cast a `SiteCompiler.LiveMask (List.ofFn x).length` to `Rows k = SiteCompiler.LiveMask (k + 1)`. -/
def castRow {k : ℕ} {x : Fin (k + 1) → Bool}
    (m : SiteCompiler.LiveMask (List.ofFn x).length) : Rows k :=
  Equiv.cast (congrArg SiteCompiler.LiveMask List.length_ofFn) m

private theorem list_ofFn_get_eq {n : ℕ} (x : Fin n → Bool) (i : Fin (List.ofFn x).length) :
    (List.ofFn x).get i = x (Fin.cast List.length_ofFn i) := by
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rfl

private theorem controlWord_of_eq {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool)
    (hx : ∀ i : Fin n₁, x₁ i = x₂ (Fin.cast h i))
    (odd b : Bool) (m : BitMask n₁) :
    controlWord n₁ x₁ odd b m = controlWord n₂ x₂ odd b (h ▸ m) := by
  subst h
  have heq : x₁ = x₂ := funext hx
  subst heq
  rfl

private theorem castRow_val {n₁ n₂ : ℕ} (h : n₁ = n₂) (m : SiteCompiler.LiveMask n₁) :
    (Equiv.cast (congrArg SiteCompiler.LiveMask h) m).val = h ▸ m.val := by
  subst h
  rfl

theorem wordLiveReadSign_eq_liveReadSign (k : ℕ) (x : Fin (k + 1) → Bool) (s : Rows k → Bool) :
    wordLiveReadSign k x s =
      SiteCompiler.liveReadSign (List.ofFn x) (fun m => s (castRow m)) := by
  unfold wordLiveReadSign SiteCompiler.liveReadSign
  let e : SiteCompiler.LiveMask (List.ofFn x).length ≃ Rows k :=
    Equiv.cast (congrArg SiteCompiler.LiveMask List.length_ofFn)
  rw [← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro m _
  have hm : e m = castRow m := rfl
  rw [hm]
  have hctrl :
      Catalyst.controls (List.ofFn x) false false m.val =
        controlWord (k + 1) x false false (castRow m).val := by
    rw [← SignResource.control_eq]
    rw [castRow, castRow_val (List.length_ofFn (f := x)) m]
    exact controlWord_of_eq (List.length_ofFn (f := x)) (List.ofFn x).get x (list_ofFn_get_eq x)
      false false m.val
  rw [hctrl]

/-- Bit-vector indicator of a `BitMask n`. -/
def maskIndicator : (n : ℕ) → BitMask n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | _ + 1, (pick, m), i => Fin.cases pick (maskIndicator _ m) i

private theorem controlWord_snd_eq_bitDot (n : ℕ) (x : Fin n → Bool) (odd b : Bool) (m : BitMask n) :
    (controlWord n x odd b m).2 = xor b (bitDot (maskIndicator n m) x) := by
  induction n generalizing odd b with
  | zero =>
    simp [controlWord, bitDot]
  | succ n ih =>
    obtain ⟨pick, m⟩ := m
    have hdot : bitDot (maskIndicator (n + 1) (pick, m)) x =
        xor (pick && x 0) (bitDot (maskIndicator n m) (x ∘ Fin.succ)) := by
      have hp : Slots.phase (bitDot (maskIndicator (n + 1) (pick, m)) x) =
          Slots.phase (xor (pick && x 0) (bitDot (maskIndicator n m) (x ∘ Fin.succ))) := by
        rw [phase_bitDot, phase_xor_b, phase_bitDot, charY, charY, Fin.prod_univ_succ]
        simp [maskIndicator, Function.comp_apply]
      cases h1 : bitDot (maskIndicator (n + 1) (pick, m)) x <;>
        cases h2 : xor (pick && x 0) (bitDot (maskIndicator n m) (x ∘ Fin.succ)) <;>
        first | rfl | (simp [h1, h2, Slots.phase] at hp; norm_num at hp)
    rw [hdot]
    cases pick
    · simp only [controlWord, Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_xor]
      exact ih (x ∘ Fin.succ) odd b m
    · simp only [controlWord, ite_true, Bool.true_and]
      rw [ih (x ∘ Fin.succ) (!odd) (xor b (x 0)) m, Bool.xor_assoc]

/-- Express `wordLiveReadSign k x s` directly as a Z-Pauli character `charY` on `x`. -/
theorem wordLiveReadSign_eq_charY (k : ℕ) (x : Fin (k + 1) → Bool) (s : Rows k → Bool) :
    wordLiveReadSign k x s =
      charY
        (fun i : Fin (k + 1) =>
          Finset.univ.toList.foldr (fun m acc => xor (s m && maskIndicator (k + 1) m.val i) acc) false)
        x := by
  unfold wordLiveReadSign
  have hterm (m : Rows k) :
      (if (controlWord (k + 1) x false false m.val).2 then Slots.phase (s m) else 1) =
        ∏ i : Fin (k + 1), Slots.phase (s m && maskIndicator (k + 1) m.val i && x i) := by
    rw [controlWord_snd_eq_bitDot, Bool.false_xor]
    cases hs : s m
    · simp [Slots.phase]
    · simp only [Bool.true_and]
      have hite : (if bitDot (maskIndicator (k + 1) m.val) x = true then Slots.phase true else 1) =
          Slots.phase (bitDot (maskIndicator (k + 1) m.val) x) := by
        cases bitDot (maskIndicator (k + 1) m.val) x <;> simp [Slots.phase]
      rw [hite, phase_bitDot, charY]
  simp_rw [hterm]
  rw [Finset.prod_comm]
  unfold charY
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i
  · simp [Slots.phase]
  · simp only [Bool.and_true]
    rw [phase_foldr_xor_b, Finset.prod_map_toList]

private theorem relabel_siteState_expand (k : ℕ) :
    relabel (physEquiv k) (Factory.siteState (codedFactoryAmplitude k)) =
      Slots.scale ^ (k + 1) •
        ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
          codedFactoryAmplitude k (Factory.siteReflect a q) •
            tensor (tensor (basis a) (basis a))
              (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j))) := by
  classical
  funext w
  let a' : Word (k + 1) := fun i => w (.inl (.inl i))
  let b' : Word (k + 1) := fun i => w (.inl (.inr i))
  let u : Rows k × Fin (2 ^ (k + 1)) → Bool := w ∘ Sum.inr
  have hw : w = Sum.elim (Sum.elim a' b') u := by
    funext i; rcases i with (j | j) | ⟨m, j⟩ <;> rfl
  have hhot (q : Factory.SiteTuple k) :
      (∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j))) =
        if oneHot k q = u ∘ catEquiv k then (1 : ℂ) else 0 := by
    have hiff : (∀ m : Rows k, (fun j => u (m, j)) =
          fun j => decide ((j.val : Position k) = q m)) ↔ oneHot k q = u ∘ catEquiv k := by
      constructor
      · intro hall
        funext ⟨m, p⟩
        have hm := congrFun (hall m) (rowFinEquiv k p)
        simp only [catEquiv, Equiv.prodCongr_apply, Equiv.refl_apply, Function.comp_apply,
          Prod.map_apply] at hm ⊢
        rw [hm, oneHot]
        have hp : ((rowFinEquiv k p).val : Position k) = p := by
          rw [← rowFinEquiv_symm_eq k (rowFinEquiv k p), Equiv.symm_apply_apply]
        rw [hp]
        exact decide_eq_decide.mpr eq_comm
      · intro heq m
        funext j
        have hmj := congrFun heq (m, (rowFinEquiv k).symm j)
        simp only [oneHot, catEquiv, Equiv.prodCongr_apply, Equiv.refl_apply, Function.comp_apply,
          Prod.map_apply, Equiv.apply_symm_apply] at hmj
        rw [← hmj, rowFinEquiv_symm_eq]
        exact decide_eq_decide.mpr eq_comm
    by_cases h : oneHot k q = u ∘ catEquiv k
    · rw [ite_eq_left h]
      have hall := hiff.mpr h
      exact Finset.prod_eq_one fun m _ => by simp [oneHotKet, basis, hall m]
    · rw [ite_eq_right h]
      have hnot : ¬∀ m : Rows k, (fun j => u (m, j)) =
          fun j => decide ((j.val : Position k) = q m) := mt hiff.mp h
      push Not at hnot
      obtain ⟨m₀, hm₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [oneHotKet, basis, hm₀])
  change Factory.siteState (codedFactoryAmplitude k) (w ∘ physEquiv k) = _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, tensor, Factory.siteState]
  have hcomp_inl_inl : (fun i => (w ∘ physEquiv k) (.inl (.inl i))) = a' := rfl
  have hcomp_inl_inr : (fun i => (w ∘ physEquiv k) (.inl (.inr i))) = b' := rfl
  have hcomp_inr : (w ∘ physEquiv k) ∘ Sum.inr = u ∘ catEquiv k := rfl
  rw [hcomp_inl_inl, hcomp_inl_inr, hcomp_inr]
  have hsum_a :
      (∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
        codedFactoryAmplitude k (Factory.siteReflect a q) *
          (basis a a' * basis a b' *
            ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j)))) =
      if a' = b' then
        ∑ q : Factory.SiteTuple k,
          if oneHot k q = u ∘ catEquiv k then codedFactoryAmplitude k (Factory.siteReflect a' q) else 0
      else 0 := by
    rw [Finset.sum_eq_single a']
    · by_cases hab : a' = b'
      · rw [ite_eq_left hab]
        apply Finset.sum_congr rfl
        intro q _
        have hb1 : basis a' a' = 1 := by simp [basis]
        have hb2 : basis a' b' = 1 := by simp [basis, hab]
        rw [hb1, hb2, mul_one, one_mul, hhot q]
        split_ifs <;> ring
      · rw [ite_eq_right hab]
        apply Finset.sum_eq_zero
        intro q _
        have hb2 : basis a' b' = 0 := by simp [basis, Ne.symm hab]
        simp [hb2]
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro q _
      have hb1 : basis a a' = 0 := by simp [basis, Ne.symm ha]
      simp [hb1]
    · simp
  change (if a' = b' then
      Slots.scale ^ (k + 1) * ∑ q : Factory.SiteTuple k,
        if oneHot k q = u ∘ catEquiv k then codedFactoryAmplitude k (Factory.siteReflect a' q) else 0
    else 0) =
    Slots.scale ^ (k + 1) *
      ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
        codedFactoryAmplitude k (Factory.siteReflect a q) *
          (basis a a' * basis a b' *
            ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j)))
  rw [hsum_a]
  split_ifs <;> ring

private theorem unswitched_catalyst_contract_word (k : ℕ) (x : Fin (k + 1) → Bool)
    (κ : Factory.SiteAmplitude k) (hκ : Factory.ShiftEigen κ)
    (off : Word (k + 1)) (β' : Rows k → Fin (2 ^ (k + 1)) → Bool) :
    (∑ q : Factory.SiteTuple k,
      (∏ m : Rows k,
        let odd := rowOdd k m
        let p := (controlWord (k + 1) (flipWord x off) false false m.val).2
        let h := (controlWord (k + 1) off false false m.val).2
        run (cKappa (k + 1) odd)
          (diagQA (k + 1) odd h
            (run (uBell (k + 1) odd)
              (permuteA (k + 1) odd p (oneHotKet (q m))))) (β' m)) * κ q) =
      Slots.phase ((List.ofFn x).all id) *
        wordLiveReadSign k x (fun m => q0 (k + 1) (β' m)) *
        Factory.overlap κ (fun m q => rBBra k (β' m) q) := by
  let b : Bool := x 0
  let bs : List Bool := List.ofFn (x ∘ Fin.succ)
  have hlen : bs.length = k := List.length_ofFn
  have hof : List.ofFn x = b :: bs := List.ofFn_succ
  have hget : ∀ i : Fin (bs.length + 1), (b :: bs).get i = x (Fin.cast (by rw [hlen]) i) := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      exact list_ofFn_get_eq (x ∘ Fin.succ) j
  have go : ∀ (k' : ℕ) (hk : bs.length = k') (x' : Fin (k' + 1) → Bool)
      (_hx : ∀ i : Fin (bs.length + 1), (b :: bs).get i = x' (Fin.cast (by rw [hk]) i))
      (κ' : Factory.SiteAmplitude k') (_hκ' : Factory.ShiftEigen κ')
      (off' : Word (k' + 1)) (β'' : Rows k' → Fin (2 ^ (k' + 1)) → Bool),
      (∑ q : Factory.SiteTuple k',
        (∏ m : Rows k',
          let odd := rowOdd k' m
          let p := (controlWord (k' + 1) (flipWord x' off') false false m.val).2
          let h := (controlWord (k' + 1) off' false false m.val).2
          run (cKappa (k' + 1) odd)
            (diagQA (k' + 1) odd h
              (run (uBell (k' + 1) odd)
                (permuteA (k' + 1) odd p (oneHotKet (q m))))) (β'' m)) * κ' q) =
        Slots.phase ((b :: bs).all id) *
          wordLiveReadSign k' x' (fun m => q0 (k' + 1) (β'' m)) *
          Factory.overlap κ' (fun m q => rBBra k' (β'' m) q) := by
    intro k' hk x' hx κ' hκ' off' β''
    subst hk
    have hx_eq : x' = (b :: bs).get := funext fun i => (hx i).symm
    subst hx_eq
    have hmain := unswitched_catalyst_contract b bs κ' hκ' off' β''
    have hodd (m : Rows bs.length) :
        rowOdd bs.length m = (controlWord (bs.length + 1) (b :: bs).get false false m.val).1 :=
      controlWord_fst_indep (bs.length + 1) (fun _ => false) (b :: bs).get false false false m.val
    have hlive :
        wordLiveReadSign bs.length (b :: bs).get (fun m => q0 (bs.length + 1) (β'' m)) =
          SiteCompiler.liveReadSign (b :: bs) (fun m => q0 (bs.length + 1) (β'' m)) := by
      unfold wordLiveReadSign SiteCompiler.liveReadSign
      apply Finset.prod_congr rfl
      intro m _
      have hceq : controlWord (bs.length + 1) (b :: bs).get false false m.val =
          Catalyst.controls (b :: bs) false false m.val :=
        SignResource.control_eq (b :: bs) false false m.val
      rw [hceq]
    rw [hlive]
    simpa only [hodd] using hmain
  rw [hof]
  exact go k hlen x hget κ hκ off β'

/-- Cast-free full physical site contraction under unswitched `cKappa` readout. -/
theorem siteState_unswitched_contract_word (k : ℕ) (x off μ d : Fin (k + 1) → Bool)
    (err β' : Rows k → Fin (2 ^ (k + 1)) → Bool) :
    let init := relabel (physEquiv k) (Factory.siteState (codedFactoryAmplitude k))
    let afterShift := sitePortInShift k (flipWord x off) init
    let afterPortOut := run (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
      ([] : Program (Rows k × Fin (2 ^ (k + 1))))) afterShift
    let afterUBell := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => uBell (k + 1) (rowOdd k m))) afterPortOut
    let afterDiag := siteDiagAndErr k off μ err afterUBell
    let afterCKappa := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => cKappa (k + 1) (rowOdd k m))) afterDiag
    afterCKappa (Sum.elim (Sum.elim μ d) (Function.uncurry β')) =
      siteScalar k off μ d err β' *
        Slots.phase ((List.ofFn x).all id) *
        wordLiveReadSign k x (fun m =>
          q0 (k + 1) (fun v => xor (β' m v) (lin (cKappaA (k + 1) (rowOdd k m)) (err m) v))) *
        charY d x := by
  intro init afterShift afterPortOut afterUBell afterDiag afterCKappa
  have hshift_linear (c : ℂ) (φ : Ket (SiteWire k)) :
      sitePortInShift k (flipWord x off) (c • φ) = c • sitePortInShift k (flipWord x off) φ := by
    rfl
  have hshift_sum {ι : Type} [Fintype ι] (f : ι → Ket (SiteWire k)) :
      sitePortInShift k (flipWord x off) (∑ i : ι, f i) =
        ∑ i : ι, sitePortInShift k (flipWord x off) (f i) := by
    funext w; simp [sitePortInShift, Finset.sum_apply]
  have hshift_term (a : Word (k + 1)) (q : Factory.SiteTuple k) :
      sitePortInShift k (flipWord x off)
        (tensor (tensor (basis a) (basis a))
          (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
            ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j)))) =
      tensor (tensor (basis (flipWord a (flipWord x off))) (basis a))
        (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
          ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j))) := by
    funext w
    simp only [sitePortInShift, tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, basis]
    have hiff : flipWord (fun i => w (.inl (.inl i))) (flipWord x off) = a ↔
        (fun i => w (.inl (.inl i))) = flipWord a (flipWord x off) := by
      constructor <;> intro h <;> funext i <;> have hi := congrFun h i <;>
        cases hw : w (.inl (.inl i)) <;> cases hx : x i <;> cases ho : off i <;> cases ha : a i <;>
        simp_all [flipWord]
    have hl : (w ∘ Sum.inl) ∘ Sum.inl = fun i => w (.inl (.inl i)) := rfl
    have hr : (w ∘ Sum.inl) ∘ Sum.inr = fun i => w (.inl (.inr i)) := rfl
    rw [hl, hr]
    simp only [hiff]
    by_cases h1 : (fun i => w (.inl (.inl i))) = flipWord a (flipWord x off) <;>
      by_cases h2 : (fun i => w (.inl (.inr i))) = a <;>
      simp [h1, h2]
  have hdiag_linear (c : ℂ) (φ : Ket (SiteWire k)) :
      siteDiagAndErr k off μ err (c • φ) = c • siteDiagAndErr k off μ err φ := by
    funext w; simp [siteDiagAndErr]; ring
  have hdiag_sum {ι : Type} [Fintype ι] (f : ι → Ket (SiteWire k)) :
      siteDiagAndErr k off μ err (∑ i : ι, f i) =
        ∑ i : ι, siteDiagAndErr k off μ err (f i) := by
    funext w; simp [siteDiagAndErr, Finset.sum_apply, Finset.mul_sum]
  have hdiag_term (φL : Ket (Fin (k + 1) ⊕ Fin (k + 1))) (φR : Rows k → Ket (Fin (2 ^ (k + 1)))) :
      siteDiagAndErr k off μ err
        (tensor φL (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool => ∏ m : Rows k, φR m (fun j => u (m, j)))) =
      tensor φL (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
        ∏ m : Rows k,
          CliffordLink.pauliZ (err m)
            (diagQA (k + 1) (rowOdd k m)
              ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
              (φR m)) (fun j => u (m, j))) := by
    funext w
    simp only [siteDiagAndErr, tensor, CliffordLink.pauliZ, diagQA, qA]
    rw [mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _
    cases (controlWord (k + 1) (flipWord μ off) false false m.val).2 <;>
      simp [pairDiag]
    ring
  have hafterShift :
      afterShift =
        Slots.scale ^ (k + 1) •
          ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
            codedFactoryAmplitude k (Factory.siteReflect a q) •
              tensor (tensor (basis (flipWord a (flipWord x off))) (basis a))
                (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                  ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j))) := by
    dsimp only [afterShift, init]
    rw [relabel_siteState_expand, hshift_linear, hshift_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hshift_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hshift_linear, hshift_term]
  have hafterPortOut :
      afterPortOut =
        Slots.scale ^ (k + 1) •
          ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
            codedFactoryAmplitude k (Factory.siteReflect a q) •
              tensor (tensor (basis (flipWord a (flipWord x off)))
                  (run [allHLayer (Fin (k + 1))] (basis a)))
                (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                  ∏ m : Rows k, oneHotKet (q m) (fun j => u (m, j))) := by
    dsimp only [afterPortOut]
    rw [hafterShift, ← linearRun_apply, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, linearRun_apply, parallel_run, parallel_run, run_nil, run_nil]
  have hafterUBell :
      afterUBell =
        Slots.scale ^ (k + 1) •
          ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
            codedFactoryAmplitude k (Factory.siteReflect a q) •
              tensor (tensor (basis (flipWord a (flipWord x off)))
                  (run [allHLayer (Fin (k + 1))] (basis a)))
                (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                  ∏ m : Rows k, run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m)) (fun j => u (m, j))) := by
    dsimp only [afterUBell]
    rw [hafterPortOut, ← linearRun_apply, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, linearRun_apply, parallel_run, run_nil]
    congr 2
    funext u
    exact rowParallel_prod k (fun m => uBell (k + 1) (rowOdd k m)) (fun m => oneHotKet (q m)) u
  have hafterDiag :
      afterDiag =
        Slots.scale ^ (k + 1) •
          ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
            codedFactoryAmplitude k (Factory.siteReflect a q) •
              tensor (tensor (basis (flipWord a (flipWord x off)))
                  (run [allHLayer (Fin (k + 1))] (basis a)))
                (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                  ∏ m : Rows k,
                    CliffordLink.pauliZ (err m)
                      (diagQA (k + 1) (rowOdd k m)
                        ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
                        (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m)))) (fun j => u (m, j))) := by
    dsimp only [afterDiag]
    rw [hafterUBell, hdiag_linear, hdiag_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hdiag_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hdiag_linear, hdiag_term]
  have hafterCKappa :
      afterCKappa =
        Slots.scale ^ (k + 1) •
          ∑ a : Word (k + 1), ∑ q : Factory.SiteTuple k,
            codedFactoryAmplitude k (Factory.siteReflect a q) •
              tensor (tensor (basis (flipWord a (flipWord x off)))
                  (run [allHLayer (Fin (k + 1))] (basis a)))
                (fun u : Rows k × Fin (2 ^ (k + 1)) → Bool =>
                  ∏ m : Rows k,
                    run (cKappa (k + 1) (rowOdd k m))
                      (CliffordLink.pauliZ (err m)
                        (diagQA (k + 1) (rowOdd k m)
                          ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
                          (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m)))))
                      (fun j => u (m, j))) := by
    dsimp only [afterCKappa]
    rw [hafterDiag, ← linearRun_apply, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, linearRun_apply, parallel_run, run_nil]
    congr 2
    funext u
    exact rowParallel_prod k (fun m => cKappa (k + 1) (rowOdd k m)) _ u
  rw [hafterCKappa]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, tensor, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  let off' : Word (k + 1) := flipWord μ off
  let a₀ : Word (k + 1) := flipWord x off'
  have ha₀_eq : flipWord a₀ (flipWord x off) = μ := by
    funext i
    simp only [a₀, off', flipWord]
    cases x i <;> cases μ i <;> cases off i <;> rfl
  rw [Finset.sum_eq_single a₀]
  · simp only [ha₀_eq, basis, ite_true, one_mul, run_singleton, allHLayer_basis]
    let β'' : Rows k → Fin (2 ^ (k + 1)) → Bool :=
      fun m v => xor (β' m v) (lin (cKappaA (k + 1) (rowOdd k m)) (err m) v)
    let errPhase : ℂ :=
      ∏ m : Rows k,
        Slots.phase (quadHalf (cKappaA (k + 1) (rowOdd k m)) (cKappaB (k + 1) (rowOdd k m)) (err m)) *
          charY (lin (cKappaB (k + 1) (rowOdd k m)) (err m)) (β' m)
    have hrow (q : Factory.SiteTuple k) (m : Rows k) :
        run (cKappa (k + 1) (rowOdd k m))
          (CliffordLink.pauliZ (err m)
            (diagQA (k + 1) (rowOdd k m)
              ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
              (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m)))))
          (β' m) =
        (Slots.phase (quadHalf (cKappaA (k + 1) (rowOdd k m)) (cKappaB (k + 1) (rowOdd k m)) (err m)) *
            charY (lin (cKappaB (k + 1) (rowOdd k m)) (err m)) (β' m)) *
          run (cKappa (k + 1) (rowOdd k m))
            (diagQA (k + 1) (rowOdd k m)
              ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
              (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m))))
            (β'' m) := by
      rw [cKappa_pauliZ_conj (Nat.succ_le_succ (Nat.zero_le k)) (rowOdd k m) (err m)]
      simp only [Pi.smul_apply, smul_eq_mul, CliffordLink.pauliXZ, β'']
      ring
    have hprod_row (q : Factory.SiteTuple k) :
        (∏ m : Rows k,
          run (cKappa (k + 1) (rowOdd k m))
            (CliffordLink.pauliZ (err m)
              (diagQA (k + 1) (rowOdd k m)
                ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
                (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m)))))
            (fun j => Function.uncurry β' (m, j))) =
        errPhase *
          ∏ m : Rows k,
            run (cKappa (k + 1) (rowOdd k m))
              (diagQA (k + 1) (rowOdd k m)
                ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
                (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (q m))))
              (β'' m) := by
      dsimp only [errPhase]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro m _
      exact hrow q m
    simp_rw [hprod_row]
    let ra : Equiv.Perm (Factory.SiteTuple k) :=
      (Factory.siteReflect_involutive a₀).toPerm (Factory.siteReflect a₀)
    rw [← Equiv.sum_comp ra]
    have hcontract := unswitched_catalyst_contract_word k x (codedFactoryAmplitude k)
      (codedFactoryAmplitude_shift k) off' β''
    have hsum_eq :
        (∑ q : Factory.SiteTuple k,
          codedFactoryAmplitude k (Factory.siteReflect a₀ (ra q)) *
            (Slots.scale ^ (k + 1) * charY a₀ d *
              (errPhase *
                ∏ m : Rows k,
                  run (cKappa (k + 1) (rowOdd k m))
                    (diagQA (k + 1) (rowOdd k m)
                      ((controlWord (k + 1) (flipWord μ off) false false m.val).2)
                      (run (uBell (k + 1) (rowOdd k m)) (oneHotKet (ra q m))))
                    (β'' m)))) =
        (Slots.scale ^ (k + 1) * charY a₀ d * errPhase) *
          (∑ q : Factory.SiteTuple k,
            (∏ m : Rows k,
              run (cKappa (k + 1) (rowOdd k m))
                (diagQA (k + 1) (rowOdd k m)
                  ((controlWord (k + 1) off' false false m.val).2)
                  (run (uBell (k + 1) (rowOdd k m))
                    (permuteA (k + 1) (rowOdd k m)
                      ((controlWord (k + 1) (flipWord x off') false false m.val).2)
                      (oneHotKet (q m)))))
                (β'' m)) * codedFactoryAmplitude k q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      have href : Factory.siteReflect a₀ (ra q) = q := Factory.siteReflect_involutive a₀ q
      have hone (m : Rows k) :
          oneHotKet (ra q m) =
            permuteA (k + 1) (rowOdd k m)
              ((controlWord (k + 1) (flipWord x off') false false m.val).2)
              (oneHotKet (q m)) := by
        rw [permuteA_oneHotKet]
        change oneHotKet (Factory.siteReflect a₀ q m) = _
        unfold Factory.siteReflect SignResource.reflection
        have hodd : (controlWord (k + 1) a₀ false false m.val).1 = rowOdd k m :=
          controlWord_fst_indep (k + 1) a₀ (fun _ => false) false false false m.val
        rcases hc : controlWord (k + 1) a₀ false false m.val with ⟨pos, fire⟩
        have hpos : pos = rowOdd k m := by rw [← hodd, hc]
        subst hpos
        rfl
      rw [href]
      simp_rw [hone]
      change _ = _ * _
      ring
    simp only [Fintype.card_fin]
    rw [hsum_eq, hcontract]
    have hchar_a₀ : charY a₀ d = charY off' d * charY d x := by
      have hflip : a₀ = fun i => xor (x i) (off' i) := rfl
      rw [hflip, charY_xor_left, charY_comm x d, mul_comm]
    rw [hchar_a₀]
    dsimp only [siteScalar, off', errPhase, β'']
    rw [two_mul, pow_add]
    ring
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro q _
    have hne : μ ≠ flipWord a (flipWord x off) := by
      intro heq
      apply ha
      funext i
      have hi := congrFun heq i
      simp only [a₀, off', flipWord] at hi ⊢
      cases hx : x i <;> cases hm : μ i <;> cases ho : off i <;> cases ha' : a i <;> simp_all
    simp [basis, hne]
  · simp

/-- Exact full physical site contraction under unswitched `cKappa` readout, stated directly
with `SiteCompiler.liveReadSign (List.ofFn x)`. -/
theorem siteState_unswitched_contract (k : ℕ) (x off μ d : Fin (k + 1) → Bool)
    (err β' : Rows k → Fin (2 ^ (k + 1)) → Bool) :
    let init := relabel (physEquiv k) (Factory.siteState (codedFactoryAmplitude k))
    let afterShift := sitePortInShift k (flipWord x off) init
    let afterPortOut := run (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
      ([] : Program (Rows k × Fin (2 ^ (k + 1))))) afterShift
    let afterUBell := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => uBell (k + 1) (rowOdd k m))) afterPortOut
    let afterDiag := siteDiagAndErr k off μ err afterUBell
    let afterCKappa := run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
      (rowParallel k fun m => cKappa (k + 1) (rowOdd k m))) afterDiag
    afterCKappa (Sum.elim (Sum.elim μ d) (Function.uncurry β')) =
      siteScalar k off μ d err β' *
        Slots.phase ((List.ofFn x).all id) *
        SiteCompiler.liveReadSign (List.ofFn x) (fun m =>
          let m' : Rows k := castRow m
          q0 (k + 1) (fun v => xor (β' m' v) (lin (cKappaA (k + 1) (rowOdd k m')) (err m') v))) *
        charY d x := by
  simpa only [wordLiveReadSign_eq_liveReadSign] using
    siteState_unswitched_contract_word k x off μ d err β'

end SiteContraction

/-! ## 5. Exact terminal-write cancellation (`terminalWrite_cancel_exact`) -/

section TerminalWriteCancel

/-- Prepare the `(T_a ⊕ T_b)` target register in `|+⟩^{⊗ 2|Y|}`. -/
def prepTargets (Y : Type) [Fintype Y] [DecidableEq Y] : Program (Y ⊕ Y) :=
  [allHLayer (Y ⊕ Y)]

theorem prepTargets_clifford (Y : Type) [Fintype Y] [DecidableEq Y] :
    IsClifford (prepTargets Y) :=
  allHLayer_clifford

/-- Parallel `CNOT(T_b w → Y w)` on `(Y ⊕ T) ⊕ (Y ⊕ Y)`. -/
def cancelCnotTbLayer (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    Layer ((Y ⊕ T) ⊕ (Y ⊕ Y)) where
  gates := (Finset.univ : Finset Y).toList.map fun w =>
    Gate.cnot (.inr (.inr w)) (.inl (.inl w)) (by simp)
  disjoint := by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]

/-- Parallel `CNOT(T_a w → Y w)` on `(Y ⊕ T) ⊕ (Y ⊕ Y)`. -/
def cancelCnotTaLayer (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    Layer ((Y ⊕ T) ⊕ (Y ⊕ Y)) where
  gates := (Finset.univ : Finset Y).toList.map fun w =>
    Gate.cnot (.inr (.inl w)) (.inl (.inl w)) (by simp)
  disjoint := by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]

theorem cancelCnotTbLayer_clifford (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    IsClifford [cancelCnotTbLayer Y T] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  cases bad

theorem cancelCnotTaLayer_clifford (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    IsClifford [cancelCnotTaLayer Y T] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  cases bad

private theorem cancelCnotTbLayer_action {Y T : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T]
    (φ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y))) (u : (Y ⊕ T) ⊕ (Y ⊕ Y) → Bool) :
    run [cancelCnotTbLayer Y T] φ u =
      φ (Sum.elim
        (Sum.elim (fun w => xor (u (.inl (.inl w))) (u (.inr (.inr w))))
          (u ∘ Sum.inl ∘ Sum.inr))
        (u ∘ Sum.inr)) := by
  have go (ls : List Y) (nd : ls.Nodup) (χ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)))
      (v : (Y ⊕ T) ⊕ (Y ⊕ Y) → Bool) :
      sweep (ls.map fun w => Gate.cnot (.inr (.inr w)) (.inl (.inl w)) (by simp)) χ v =
        χ (Sum.elim
          (Sum.elim (fun w => if w ∈ ls then xor (v (.inl (.inl w))) (v (.inr (.inr w)))
              else v (.inl (.inl w)))
            (v ∘ Sum.inl ∘ Sum.inr))
          (v ∘ Sum.inr)) := by
    induction ls generalizing χ v with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
      apply congrArg χ
      funext j; rcases j with (w | t) | (w | w) <;> rfl
    | cons a ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change χ (flipTargets (.inr (.inr a)) {.inl (.inl a)} _) = _
      apply congrArg χ
      funext j
      rcases j with (w | t) | (w | w)
      · by_cases hw : w = a
        · subst hw; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hw]
      · simp [flipTargets]
      · simp [flipTargets]
      · simp [flipTargets]
  rw [run_singleton]
  simpa [cancelCnotTbLayer] using go Finset.univ.toList (Finset.nodup_toList _) φ u

private theorem cancelCnotTaLayer_action {Y T : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T]
    (φ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y))) (u : (Y ⊕ T) ⊕ (Y ⊕ Y) → Bool) :
    run [cancelCnotTaLayer Y T] φ u =
      φ (Sum.elim
        (Sum.elim (fun w => xor (u (.inl (.inl w))) (u (.inr (.inl w))))
          (u ∘ Sum.inl ∘ Sum.inr))
        (u ∘ Sum.inr)) := by
  have go (ls : List Y) (nd : ls.Nodup) (χ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)))
      (v : (Y ⊕ T) ⊕ (Y ⊕ Y) → Bool) :
      sweep (ls.map fun w => Gate.cnot (.inr (.inl w)) (.inl (.inl w)) (by simp)) χ v =
        χ (Sum.elim
          (Sum.elim (fun w => if w ∈ ls then xor (v (.inl (.inl w))) (v (.inr (.inl w)))
              else v (.inl (.inl w)))
            (v ∘ Sum.inl ∘ Sum.inr))
          (v ∘ Sum.inr)) := by
    induction ls generalizing χ v with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
      apply congrArg χ
      funext j; rcases j with (w | t) | (w | w) <;> rfl
    | cons a ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change χ (flipTargets (.inr (.inl a)) {.inl (.inl a)} _) = _
      apply congrArg χ
      funext j
      rcases j with (w | t) | (w | w)
      · by_cases hw : w = a
        · subst hw; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hw]
      · simp [flipTargets]
      · simp [flipTargets]
      · simp [flipTargets]
  rw [run_singleton]
  simpa [cancelCnotTaLayer] using go Finset.univ.toList (Finset.nodup_toList _) φ u

/-- 5-layer Clifford circuit cancelling the terminal Pauli frame `(a t, b t)` on `Y`
after the diagonal write phase on `(Y ⊕ T) ⊕ (Y ⊕ Y)`:
1. `H` on `T_a ⊕ T_b`
2. parallel `CZ(T_b w, Y w)` (`H(Y)`, `CNOT(T_b → Y)`, `H(Y)`)
3. parallel `CNOT(T_a w → Y w)`. -/
def afterCancel (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    Program ((Y ⊕ T) ⊕ (Y ⊕ Y)) :=
  parallel ([] : Program (Y ⊕ T)) [allHLayer (Y ⊕ Y)] ++
    (parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y)) ++
      [cancelCnotTbLayer Y T] ++
      parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y))) ++
    [cancelCnotTaLayer Y T]

theorem afterCancel_clifford (Y T : Type) [Fintype Y] [DecidableEq Y] [DecidableEq T] :
    IsClifford (afterCancel Y T) := by
  have hnilT : IsClifford ([] : Program T) := by simp [IsClifford]
  have hnilYT : IsClifford ([] : Program (Y ⊕ T)) := by simp [IsClifford]
  have hnilYY : IsClifford ([] : Program (Y ⊕ Y)) := by simp [IsClifford]
  have hHY : IsClifford (parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y))) :=
    CubicStage.clifford_parallel _ _ (CubicStage.clifford_parallel _ _ allHLayer_clifford hnilT) hnilYY
  exact CubicStage.clifford_append
    (CubicStage.clifford_append
      (CubicStage.clifford_parallel _ _ hnilYT allHLayer_clifford)
      (CubicStage.clifford_append (CubicStage.clifford_append hHY (cancelCnotTbLayer_clifford Y T)) hHY))
    (cancelCnotTaLayer_clifford Y T)

/-- Diagonal write phase `(-1)^{a(t) · ta ⊕ b(t) · tb}` on `(Y ⊕ T) ⊕ (Y ⊕ Y)`. -/
def terminalWritePhase {Y T : Type} [Fintype Y]
    (a b : (T → Bool) → (Y → Bool)) (φ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y))) :
    Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)) :=
  fun u =>
    let t := u ∘ Sum.inl ∘ Sum.inr
    let ta := u ∘ Sum.inr ∘ Sum.inl
    let tb := u ∘ Sum.inr ∘ Sum.inr
    Slots.phase (xor (bitDot (a t) ta) (bitDot (b t) tb)) * φ u

/-- Exact terminal-write cancellation on `(Y ⊕ T) ⊕ (Y ⊕ Y)`:
applying `terminalWritePhase a b` followed by `afterCancel Y T` completely cancels
`pauliXZ (a t) (b t)` on the data register `Y`, leaving `ψ` cleanly disentangled from
the `(T ⊕ (Y ⊕ Y))` transcript. -/
theorem terminalWrite_cancel_exact {Y T : Type} [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T]
    (ψ : Ket Y) (c : (T → Bool) → ℂ) (a b : (T → Bool) → (Y → Bool)) :
    let init : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)) := fun u =>
      let y := u ∘ Sum.inl ∘ Sum.inl
      let t := u ∘ Sum.inl ∘ Sum.inr
      let ta := u ∘ Sum.inr ∘ Sum.inl
      let tb := u ∘ Sum.inr ∘ Sum.inr
      c t * CliffordLink.pauliXZ (a t) (b t) ψ y *
        run (prepTargets Y) (Relay.vacuum (Y ⊕ Y)) (Sum.elim ta tb)
    run (afterCancel Y T) (terminalWritePhase a b init) =
      fun u =>
        ψ (u ∘ Sum.inl ∘ Sum.inl) *
          (let t := u ∘ Sum.inl ∘ Sum.inr
           if u ∘ Sum.inr ∘ Sum.inl = a t ∧ u ∘ Sum.inr ∘ Sum.inr = b t then c t else 0) := by
  intro init
  let φ₁ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)) := fun u =>
    let y := u ∘ Sum.inl ∘ Sum.inl
    let t := u ∘ Sum.inl ∘ Sum.inr
    if u ∘ Sum.inr ∘ Sum.inl = a t ∧ u ∘ Sum.inr ∘ Sum.inr = b t then
      c t * CliffordLink.pauliXZ (a t) (b t) ψ y
    else 0
  let φ₂ : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)) := fun u =>
    let y := u ∘ Sum.inl ∘ Sum.inl
    let t := u ∘ Sum.inl ∘ Sum.inr
    if u ∘ Sum.inr ∘ Sum.inl = a t ∧ u ∘ Sum.inr ∘ Sum.inr = b t then
      c t * ψ (fun w => xor (y w) (a t w))
    else 0
  have hstep1 :
      run (parallel ([] : Program (Y ⊕ T)) [allHLayer (Y ⊕ Y)]) (terminalWritePhase a b init) = φ₁ := by
    funext u
    rw [run_parallel_right_eval_b, allHLayer_action]
    let y := u ∘ Sum.inl ∘ Sum.inl
    let t := u ∘ Sum.inl ∘ Sum.inr
    let ta := u ∘ Sum.inr ∘ Sum.inl
    let tb := u ∘ Sum.inr ∘ Sum.inr
    have huR : u ∘ Sum.inr = Sum.elim ta tb := by funext i; cases i <;> rfl
    have hcard : Fintype.card (Y ⊕ Y) = 2 * Fintype.card Y := by
      rw [Fintype.card_sum, two_mul]
    have hterm (z : Y ⊕ Y → Bool) :
        charY (u ∘ Sum.inr) z * Spectator.rightSlice (terminalWritePhase a b init) (u ∘ Sum.inl) z =
          (Slots.scale ^ (2 * Fintype.card Y) * (c t * CliffordLink.pauliXZ (a t) (b t) ψ y)) *
            charY (fun w => xor (u (.inr w)) (Sum.elim (a t) (b t) w)) z := by
      simp only [Spectator.rightSlice, terminalWritePhase, init, prepTargets, allHLayer_vacuum,
        hcard, phase_xor_b, phase_bitDot]
      have hchar_ab : charY (a t) (z ∘ Sum.inl) * charY (b t) (z ∘ Sum.inr) =
          charY (Sum.elim (a t) (b t)) z := by
        unfold charY
        rw [Fintype.prod_sum_type]
        rfl
      have hsub : charY (fun w => xor (u (.inr w)) (Sum.elim (a t) (b t) w)) z =
          charY (u ∘ Sum.inr) z * charY (Sum.elim (a t) (b t)) z :=
        charY_xor_left (u ∘ Sum.inr) (Sum.elim (a t) (b t)) z
      have hcomp_t : (Sum.elim (u ∘ Sum.inl) z ∘ Sum.inl ∘ Sum.inr) = t := rfl
      have hcomp_y : (Sum.elim (u ∘ Sum.inl) z ∘ Sum.inl ∘ Sum.inl) = y := rfl
      have hcomp_ta : (Sum.elim (u ∘ Sum.inl) z ∘ Sum.inr ∘ Sum.inl) = z ∘ Sum.inl := rfl
      have hcomp_tb : (Sum.elim (u ∘ Sum.inl) z ∘ Sum.inr ∘ Sum.inr) = z ∘ Sum.inr := rfl
      rw [hcomp_t, hcomp_y, hcomp_ta, hcomp_tb]
      rw [show charY (a t) (z ∘ Sum.inl) * charY (b t) (z ∘ Sum.inr) =
          charY (Sum.elim (a t) (b t)) z from hchar_ab, hsub]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_charY]
    have hcond : (fun w => xor (u (.inr w)) (Sum.elim (a t) (b t) w)) = (fun _ => false) ↔
        (ta = a t ∧ tb = b t) := by
      constructor
      · intro heq
        constructor <;> funext w
        · have hw := congrFun heq (.inl w)
          cases h1 : ta w <;> cases h2 : a t w <;> simp_all [ta]
        · have hw := congrFun heq (.inr w)
          cases h1 : tb w <;> cases h2 : b t w <;> simp_all [tb]
      · rintro ⟨h1, h2⟩
        funext i
        cases i with
        | inl w => simp [show u (.inr (.inl w)) = ta w from rfl, h1]
        | inr w => simp [show u (.inr (.inr w)) = tb w from rfl, h2]
    rw [hcard]
    simp only [hcond]
    dsimp only [φ₁]
    by_cases h : ta = a t ∧ tb = b t
    · rw [ite_eq_left h, ite_eq_left h]
      have hnorm : Slots.scale ^ (2 * Fintype.card Y) *
          (Slots.scale ^ (2 * Fintype.card Y) * (2 : ℂ) ^ (2 * Fintype.card Y)) = 1 := by
        rw [scale_sq_pow, ← mul_assoc, ← pow_add, ← two_mul, ← mul_pow]
        norm_num
      linear_combination (c t * CliffordLink.pauliXZ (a t) (b t) ψ y) * hnorm
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hstep2 :
      run (parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y)) ++
          [cancelCnotTbLayer Y T] ++
          parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y))) φ₁ = φ₂ := by
    simp only [run_append]
    funext u
    rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
    let y := u ∘ Sum.inl ∘ Sum.inl
    let t := u ∘ Sum.inl ∘ Sum.inr
    let tb := u ∘ Sum.inr ∘ Sum.inr
    have hslice_cnot :
        Spectator.slice
          (Spectator.slice
            (run [cancelCnotTbLayer Y T]
              (run (parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y))) φ₁))
            (u ∘ Sum.inr))
          t =
        CliffordLink.pauliX tb
          (run [allHLayer Y] (Spectator.slice (Spectator.slice φ₁ (u ∘ Sum.inr)) t)) := by
      funext z
      simp only [Spectator.slice, CliffordLink.pauliX, cancelCnotTbLayer_action]
      rw [run_parallel_left_eval_b, run_parallel_left_eval_b]
      rfl
    change run [allHLayer Y]
        (Spectator.slice
          (Spectator.slice
            (run [cancelCnotTbLayer Y T]
              (run (parallel (parallel [allHLayer Y] ([] : Program T)) ([] : Program (Y ⊕ Y))) φ₁))
            (u ∘ Sum.inr))
          t) y = φ₂ u
    rw [hslice_cnot, allHLayer_pauliX_conj, allHLayer_self_inv]
    simp only [CliffordLink.pauliZ, Spectator.slice, φ₁, φ₂, Function.comp_apply]
    have hcomp_t : (Sum.elim (Sum.elim y t) (u ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr) = t := rfl
    have hcomp_y : (Sum.elim (Sum.elim y t) (u ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl) = y := rfl
    have hcomp_ta : (Sum.elim (Sum.elim y t) (u ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl) = u ∘ Sum.inr ∘ Sum.inl := rfl
    have hcomp_tb : (Sum.elim (Sum.elim y t) (u ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inr) = tb := rfl
    rw [hcomp_t, hcomp_y, hcomp_ta, hcomp_tb]
    by_cases h : u ∘ Sum.inr ∘ Sum.inl = a t ∧ tb = b t
    · rw [ite_eq_left h, ite_eq_left h, h.2, CliffordLink.pauliXZ]
      change charY (b t) y * (c t * (charY (b t) y * ψ (fun w => xor (y w) (a t w)))) =
        c t * ψ (fun w => xor (y w) (a t w))
      linear_combination (c t * ψ (fun w => xor (y w) (a t w))) * charY_self_mul (b t) y
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hstep3 :
      run [cancelCnotTaLayer Y T] φ₂ =
        fun u =>
          ψ (u ∘ Sum.inl ∘ Sum.inl) *
            (let t := u ∘ Sum.inl ∘ Sum.inr
             if u ∘ Sum.inr ∘ Sum.inl = a t ∧ u ∘ Sum.inr ∘ Sum.inr = b t then c t else 0) := by
    funext u
    rw [cancelCnotTaLayer_action]
    dsimp only [φ₂]
    let t := u ∘ Sum.inl ∘ Sum.inr
    have hcomp_t : (Sum.elim (Sum.elim (fun w => xor (u (.inl (.inl w))) (u (.inr (.inl w)))) t)
        (u ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr) = t := rfl
    have hcomp_ta : (Sum.elim (Sum.elim (fun w => xor (u (.inl (.inl w))) (u (.inr (.inl w)))) t)
        (u ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl) = u ∘ Sum.inr ∘ Sum.inl := rfl
    have hcomp_tb : (Sum.elim (Sum.elim (fun w => xor (u (.inl (.inl w))) (u (.inr (.inl w)))) t)
        (u ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inr) = u ∘ Sum.inr ∘ Sum.inr := rfl
    rw [hcomp_t, hcomp_ta, hcomp_tb]
    by_cases h : u ∘ Sum.inr ∘ Sum.inl = a t ∧ u ∘ Sum.inr ∘ Sum.inr = b t
    · rw [ite_eq_left h, ite_eq_left h]
      have hcancel : (fun w => xor (xor (u (.inl (.inl w))) (u (.inr (.inl w)))) (a t w)) =
          u ∘ Sum.inl ∘ Sum.inl := by
        funext w
        have hw := congrFun h.1 w
        simp only [Function.comp_apply] at hw ⊢
        rw [hw]
        simp
      change c t * ψ (fun w => xor (xor (u (.inl (.inl w))) (u (.inr (.inl w)))) (a t w)) = _
      rw [hcancel, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [afterCancel, run_append, run_append, hstep1, hstep2, hstep3]

/-- Tensor-product corollary of `terminalWrite_cancel_exact`. -/
theorem terminalWrite_cancel_tensor {Y T : Type} [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T]
    (ψ : Ket Y) (c : (T → Bool) → ℂ) (a b : (T → Bool) → (Y → Bool)) :
    let init : Ket ((Y ⊕ T) ⊕ (Y ⊕ Y)) := fun u =>
      let y := u ∘ Sum.inl ∘ Sum.inl
      let t := u ∘ Sum.inl ∘ Sum.inr
      let ta := u ∘ Sum.inr ∘ Sum.inl
      let tb := u ∘ Sum.inr ∘ Sum.inr
      c t * CliffordLink.pauliXZ (a t) (b t) ψ y *
        run (prepTargets Y) (Relay.vacuum (Y ⊕ Y)) (Sum.elim ta tb)
    let transcript : Ket (T ⊕ (Y ⊕ Y)) := fun v =>
      let t := v ∘ Sum.inl
      if v ∘ Sum.inr ∘ Sum.inl = a t ∧ v ∘ Sum.inr ∘ Sum.inr = b t then c t else 0
    run (afterCancel Y T) (terminalWritePhase a b init) =
      relabel (Equiv.sumAssoc Y T (Y ⊕ Y)).symm (tensor ψ transcript) := by
  intro init transcript
  rw [terminalWrite_cancel_exact]
  funext u
  rfl

end TerminalWriteCancel

/-! ## 6. 23-layer parallel site factory composed with Clifford `C_pre` and 1-T-clock cubic switch -/

section Factory23Cubic

/-- Wire space `((C ⊕ W_cat) ⊕ Aux) ⊕ Work sw` for `factorySplit23_with_cubic`. -/
abbrev Factory23CubicWire {I : Type} (arity : I → ℕ) (Aux : Type)
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) : Type :=
  ((ParallelChoi arity ⊕ ParallelWork23 arity) ⊕ Aux) ⊕ CubicStage.Work sw

/-- Reassociation separating `((C ⊕ Aux) ⊕ Work sw)` from `W_cat`. -/
def factory23CubicReassoc {I : Type} (arity : I → ℕ) (Aux : Type)
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) :
    (((ParallelChoi arity ⊕ Aux) ⊕ CubicStage.Work sw) ⊕ ParallelWork23 arity) ≃
      Factory23CubicWire arity Aux sw where
  toFun
    | .inl (.inl (.inl c)) => .inl (.inl (.inl c))
    | .inl (.inl (.inr a)) => .inl (.inr a)
    | .inl (.inr s) => .inr s
    | .inr w => .inl (.inl (.inr w))
  invFun
    | .inl (.inl (.inl c)) => .inl (.inl (.inl c))
    | .inl (.inl (.inr w)) => .inr w
    | .inl (.inr a) => .inl (.inl (.inr a))
    | .inr s => .inl (.inr s)
  left_inv := by rintro (((c | a) | s) | w) <;> rfl
  right_inv := by rintro (((c | w) | a) | s) <;> rfl

/-- Resource ket prepared by `factorySplit23_with_cubic`:
`NativeBank.action sw (run C_pre (parallelChoiState arity ⊗ |0⟩_Aux))` on `C ⊕ Aux`,
with `Work sw` and `ParallelWork23 arity` clean (`|0⟩`). -/
def factory23CubicKet {I : Type} [Fintype I] [DecidableEq I]
    (arity : I → ℕ) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (C_pre : Program (ParallelChoi arity ⊕ Aux))
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) :
    Ket (Factory23CubicWire arity Aux sw) :=
  relabel (factory23CubicReassoc arity Aux sw)
    (tensor
      (cleanInput (A := CubicStage.Work sw)
        (NativeBank.action sw
          (run C_pre (tensor (parallelChoiState arity) (Relay.vacuum Aux)))))
      (Relay.vacuum (ParallelWork23 arity)))

private theorem reassoc_init_ket {I : Type} [Fintype I] [DecidableEq I]
    (arity : I → ℕ) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) :
    tensor
      (tensor (tensor (parallelChoiState arity) (Relay.vacuum (ParallelWork23 arity)))
        (Relay.vacuum Aux))
      (Relay.vacuum (CubicStage.Work sw)) =
    relabel (factory23CubicReassoc arity Aux sw)
      (tensor
        (cleanInput (A := CubicStage.Work sw)
          (tensor (parallelChoiState arity) (Relay.vacuum Aux)))
        (Relay.vacuum (ParallelWork23 arity))) := by
  funext x
  simp only [relabel, tensor, clean_tensor]
  change (parallelChoiState arity (fun c => x (.inl (.inl (.inl c)))) *
      Relay.vacuum (ParallelWork23 arity) (fun w => x (.inl (.inl (.inr w)))) *
      Relay.vacuum Aux (fun a => x (.inl (.inr a)))) *
      Relay.vacuum (CubicStage.Work sw) (fun s => x (.inr s)) =
    (parallelChoiState arity (fun c => x (.inl (.inl (.inl c)))) *
      Relay.vacuum Aux (fun a => x (.inl (.inr a))) *
      basis (fun _ : CubicStage.Work sw => false) (fun s => x (.inr s))) *
      Relay.vacuum (ParallelWork23 arity) (fun w => x (.inl (.inl (.inr w))))
  simp only [Relay.vacuum]
  ring

/-- Compose a 23-layer `ParallelSiteFactory23` on `C ⊕ W_cat` with a post-exterior Clifford
`C_pre` on `C ⊕ Aux` and a 1-T-clock self-inverse cubic switch `sw` on `C ⊕ Aux`, producing a
`FactorySplit ... 23 true` with `EntranceClocks 23`. -/
def factorySplit23_with_cubic {I : Type} [Fintype I] [DecidableEq I]
    {arity : I → ℕ} (fac : ParallelSiteFactory23 arity)
    {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (C_pre : Program (ParallelChoi arity ⊕ Aux)) (hC_pre : IsClifford C_pre)
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) (hdeg : Bank.degreeLE sw 3) :
    FactorySplit (factory23CubicKet arity C_pre sw) 23 true :=
  let e := factory23CubicReassoc arity Aux sw
  let cPreLifted : Program (Factory23CubicWire arity Aux sw) :=
    (parallel (parallel C_pre ([] : Program (CubicStage.Work sw)))
      ([] : Program (ParallelWork23 arity))).map (Layer.rename e.toEmbedding)
  let hCPreLifted : IsClifford cPreLifted :=
    CubicStage.map_clifford e.toEmbedding
      (CubicStage.clifford_parallel _ _
        (CubicStage.clifford_parallel _ _ hC_pre (by simp [IsClifford]))
        (by simp [IsClifford]))
  let extProg : Program (Factory23CubicWire arity Aux sw) :=
    parallel (parallel fac.exterior23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
  let hExt : IsClifford extProg :=
    CubicStage.clifford_parallel _ _
      (CubicStage.clifford_parallel _ _ fac.exterior_clifford (by simp [IsClifford]))
      (by simp [IsClifford])
  let invExtProg : Program (Factory23CubicWire arity Aux sw) :=
    parallel (parallel fac.inverseExterior23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
  let hInvExt : IsClifford invExtProg :=
    CubicStage.clifford_parallel _ _
      (CubicStage.clifford_parallel _ _ fac.inverseExterior_clifford (by simp [IsClifford]))
      (by simp [IsClifford])
  let cubicClocks : NamedClocks (Factory23CubicWire arity Aux sw) 1 :=
    ((Pivots.cubicBankClocks sw).parallel (NamedClocks.idleClocks (ParallelWork23 arity) 1)).rename
      e.toEmbedding
  { prepare :=
      parallel (parallel fac.prefix23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
    finish :=
      ((NamedClocks.ofClifford extProg hExt).append (NamedClocks.ofClifford cPreLifted hCPreLifted)).append
        cubicClocks
    startCleanup :=
      (cubicClocks.append
        (NamedClocks.ofClifford (Inverse.program cPreLifted) (Pivots.inverse_clifford cPreLifted hCPreLifted))).append
        (NamedClocks.ofClifford invExtProg hInvExt)
    cleanup :=
      parallel (parallel fac.suffix23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
    prep_depth := by
      have h1 := parallel_depth (parallel fac.prefix23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
      have h2 := parallel_depth fac.prefix23 ([] : Program Aux)
      have hnil1 : depth ([] : Program Aux) = 0 := rfl
      have hnil2 : depth ([] : Program (CubicStage.Work sw)) = 0 := rfl
      have hle : max (max (depth fac.prefix23) 0) 0 ≤ 23 := by
        simpa using fac.prefix_depth
      exact h1.trans_le (by rw [h2, hnil1, hnil2]; exact hle)
    cleanup_depth := by
      have h1 := parallel_depth (parallel fac.suffix23 ([] : Program Aux)) ([] : Program (CubicStage.Work sw))
      have h2 := parallel_depth fac.suffix23 ([] : Program Aux)
      have hnil1 : depth ([] : Program Aux) = 0 := rfl
      have hnil2 : depth ([] : Program (CubicStage.Work sw)) = 0 := rfl
      have hle : max (max (depth fac.suffix23) 0) 0 ≤ 23 := by
        simpa using fac.suffix_depth
      exact h1.trans_le (by rw [h2, hnil1, hnil2]; exact hle)
    cleanup_clocks _ := (fac.suffix_exit.parallel ExitClocks.nil).parallel ExitClocks.nil
    prepared := by
      simp only [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
      rw [vacuum_sum, vacuum_sum, parallel_run, parallel_run, run_nil, run_nil,
        parallel_run, parallel_run, run_nil, run_nil]
      have hfac : run fac.exterior23
          (run fac.prefix23 (Relay.vacuum (ParallelChoi arity ⊕ ParallelWork23 arity))) =
          tensor (parallelChoiState arity) (Relay.vacuum (ParallelWork23 arity)) := fac.prepared
      rw [hfac, reassoc_init_ket arity sw]
      rw [rename_run, parallel_run, run_nil, clean_tensor, parallel_run, run_nil, ← clean_tensor]
      rw [NamedClocks.rename_exact, NamedClocks.parallel_exact, NamedClocks.idleClocks_exact,
        cubic_switch_action sw hdeg]
      rfl
    restored := by
      simp only [NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
      dsimp only [factory23CubicKet]
      rw [NamedClocks.rename_exact, NamedClocks.parallel_exact, NamedClocks.idleClocks_exact,
        ← cubic_switch_action sw hdeg, cubic_switch_self_inverse sw hdeg]
      have hcPre :
          relabel e
            (tensor
              (cleanInput (A := CubicStage.Work sw)
                (run C_pre (tensor (parallelChoiState arity) (Relay.vacuum Aux))))
              (Relay.vacuum (ParallelWork23 arity))) =
          run cPreLifted
            (relabel e
              (tensor
                (cleanInput (A := CubicStage.Work sw)
                  (tensor (parallelChoiState arity) (Relay.vacuum Aux)))
                (Relay.vacuum (ParallelWork23 arity)))) := by
        rw [rename_run, parallel_run, run_nil, clean_tensor, clean_tensor, parallel_run, run_nil]
      rw [hcPre, Inverse.cancel, ← reassoc_init_ket arity sw]
      rw [parallel_run, parallel_run, parallel_run, parallel_run, run_nil, run_nil, run_nil, run_nil]
      have hrest : run fac.suffix23
          (run fac.inverseExterior23
            (tensor (parallelChoiState arity) (Relay.vacuum (ParallelWork23 arity)))) =
          Relay.vacuum (ParallelChoi arity ⊕ ParallelWork23 arity) := fac.restored
      rw [hrest, ← vacuum_sum, ← vacuum_sum] }

theorem factorySplit23_with_cubic_entrance {I : Type} [Fintype I] [DecidableEq I]
    {arity : I → ℕ} (fac : ParallelSiteFactory23 arity)
    {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (C_pre : Program (ParallelChoi arity ⊕ Aux)) (hC_pre : IsClifford C_pre)
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) (hdeg : Bank.degreeLE sw 3) :
    EntranceClocks 23 (factorySplit23_with_cubic fac C_pre hC_pre sw hdeg).prepare :=
  (fac.prefix_entrance.parallel (EntranceClocks.nil (by decide))).parallel
    (EntranceClocks.nil (by decide))

theorem factorySplit23_with_cubic_width {I : Type} [Fintype I] [DecidableEq I]
    {arity : I → ℕ} (fac : ParallelSiteFactory23 arity)
    {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (sw : Bank.Poly (ParallelChoi arity ⊕ Aux)) (hdeg : Bank.degreeLE sw 3) :
    Fintype.card (Factory23CubicWire arity Aux sw) ≤
      Fintype.card (ParallelChoi arity) + threeLevelWidthConstant * Fintype.card I +
        Fintype.card Aux + 784 * sw.length := by
  unfold Factory23CubicWire
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  have hw1 := fac.width
  have hw2 : Fintype.card (CubicStage.Work sw) ≤ 784 * sw.length :=
    Pivots.cubic_bank_stage_width sw hdeg
  omega

end Factory23Cubic

end
end DepthReduction.Efficient.UnswitchedBridge
