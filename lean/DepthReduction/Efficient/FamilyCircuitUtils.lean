module

public import DepthReduction.Efficient.CliffordChain
public import DepthReduction.Efficient.CliffordLinkState
public import DepthReduction.Efficient.ThreeLevelReflectedFactory
public import DepthReduction.Spectator

/-! # Reusable parallel-family, register-lift, and `PauliTable` combinators

Provides four self-contained building blocks for Track C2 passes:
1. Parallel execution of a finite family of programs on a sigma register `(i : I) × W i`
   (`familyLayout`, `familyProgram`, `familyKet`, `familyProgram_pauliTable`).
2. Lifting a program on `A` into `B` along an equivalence `e : A ⊕ Rest ≃ B`
   (`liftProgram`, slicing, diagonal commutation, and `liftProgram_pauliTable`).
3. The `FixedOn` wire-invariance predicate on `PauliTable`s and its closure lemmas
   under `nil`, `parallel`, `rename`, `append`, `liftProgram`, and `familyProgram`.
4. List-structure lemmas for `CliffordChain.execute` (`nil`, `cons`, `append`, `snoc`). -/

@[expose] public section

namespace DepthReduction.Efficient.FamilyCirc

open Circuit NativeBank
open GeneralClifford (IsClifford)
open CubicStage (clifford_parallel map_clifford)
open CliffordLink (PauliTable pauliXZ bitDot charY phase_bitDot lin lin_xor lin_zero
  lin_id lin_zeroMat bitDot_single_left bitDot_zero_left matId matZero matMul blockMat
  diagOp signFn singleBit)

noncomputable section

/-! ## 0. Small local phase/linearity helpers -/

private theorem phase_inj {u v : Bool} (h : Slots.phase u = Slots.phase v) : u = v := by
  cases u <;> cases v <;> first | rfl | (simp [Slots.phase] at h; norm_num at h)

private theorem phase_xor (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_foldr_xor {α : Type*} (ls : List α) (f : α → Bool) :
    Slots.phase (ls.foldr (fun x acc => xor (f x) acc) false) =
      (ls.map fun x => Slots.phase (f x)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons a ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor, ih]

private theorem ket_eq_sum_basis {X : Type} [Fintype X] [DecidableEq X] (ψ : Ket X) :
    ψ = ∑ x : X → Bool, ψ x • basis x := by
  funext z
  simp [basis, Finset.sum_apply, mul_ite]

private theorem pauliXZ_sum {X : Type} [Fintype X] {ι : Type*} (s : Finset ι)
    (u v : X → Bool) (f : ι → Ket X) :
    pauliXZ u v (∑ i ∈ s, f i) = ∑ i ∈ s, pauliXZ u v (f i) := by
  funext x
  simp [pauliXZ, Finset.sum_apply, Finset.mul_sum]

private theorem pauliXZ_smul {X : Type} [Fintype X] (u v : X → Bool) (c : ℂ) (χ : Ket X) :
    pauliXZ u v (c • χ) = c • pauliXZ u v χ := by
  funext x
  simp [pauliXZ, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-! ## 1. Parallel family of programs on a sigma type `(i : I) × W i` -/

section Family

theorem index_surjective_of_mem {I : Type} (W : I → Type) (is : List I)
    (cov : ∀ i : I, i ∈ is) : Function.Surjective (FamilyPreparation.index W is) := by
  rintro ⟨i, w⟩
  have aux : ∀ js : List I, i ∈ js → ∃ u : FamilyPreparation.Bundle W js,
      FamilyPreparation.index W js u = ⟨i, w⟩ := by
    intro js
    induction js with
    | nil => intro h; cases h
    | cons a js ih =>
      intro hi
      rcases List.mem_cons.mp hi with rfl | htail
      · exact ⟨.inl w, rfl⟩
      · obtain ⟨u, hu⟩ := ih htail
        exact ⟨.inr u, hu⟩
  exact aux is (cov i)

/-- Canonical equivalence between the list-indexed `FamilyPreparation.Bundle` over
`Finset.univ.toList` and the sigma register `(i : I) × W i`. -/
def familyLayout {I : Type} [Fintype I] [DecidableEq I] (W : I → Type) :
    FamilyPreparation.Bundle W (Finset.univ : Finset I).toList ≃ ((i : I) × W i) :=
  Equiv.ofBijective (FamilyPreparation.index W (Finset.univ : Finset I).toList)
    ⟨FamilyPreparation.index_injective W (Finset.nodup_toList _),
     index_surjective_of_mem W _ (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))⟩

/-- Parallel composition of a finite family of programs `p : (i : I) → Program (W i)`
on the sigma register `(i : I) × W i`. -/
def familyProgram {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) : Program ((i : I) × W i) :=
  (FamilyPreparation.runTogether W p (Finset.univ : Finset I).toList).map
    (Layer.rename (familyLayout W).toEmbedding)

/-- Product ket `⨂_i ψ i` on the sigma register `(i : I) × W i`. -/
def familyKet {I : Type} [Fintype I] (W : I → Type) (ψ : (i : I) → Ket (W i)) :
    Ket ((i : I) × W i) :=
  fun x => ∏ i : I, ψ i (fun w => x ⟨i, w⟩)

private theorem product_eval_index {I : Type} [DecidableEq I] (W : I → Type)
    (ψ : (i : I) → Ket (W i)) (is : List I) (nd : is.Nodup) (z : ((i : I) × W i) → Bool) :
    FamilyPreparation.product W ψ is (z ∘ FamilyPreparation.index W is) =
      ∏ i ∈ is.toFinset, ψ i (fun w => z ⟨i, w⟩) := by
  induction is with
  | nil => simp [FamilyPreparation.product]
  | cons a is ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nd
    have hnot : a ∉ is.toFinset := by simpa [List.mem_toFinset] using hfresh
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    change ψ a (fun w => z ⟨a, w⟩) *
        FamilyPreparation.product W ψ is (z ∘ FamilyPreparation.index W is) = _
    rw [ih hnd]

theorem relabel_familyLayout_product {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) (ψ : (i : I) → Ket (W i)) :
    relabel (familyLayout W)
      (FamilyPreparation.product W ψ (Finset.univ : Finset I).toList) =
      familyKet W ψ := by
  funext z
  change FamilyPreparation.product W ψ (Finset.univ : Finset I).toList
      (z ∘ FamilyPreparation.index W (Finset.univ : Finset I).toList) = _
  rw [product_eval_index W ψ _ (Finset.nodup_toList _)]
  have hfin : (Finset.univ : Finset I).toList.toFinset = Finset.univ := by ext i; simp
  rw [hfin]
  rfl

theorem familyKet_basis {I : Type} [Fintype I] [DecidableEq I] (W : I → Type)
    (x : ((i : I) × W i) → Bool) :
    familyKet W (fun i => basis fun w => x ⟨i, w⟩) = basis x := by
  classical
  funext y
  unfold familyKet
  by_cases h : y = x
  · subst h
    simp [basis]
  · obtain ⟨⟨i₀, w₀⟩, hne⟩ : ∃ z, y z ≠ x z := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    have hne_i : (fun w => y ⟨i₀, w⟩) ≠ (fun w => x ⟨i₀, w⟩) :=
      fun heq => hne (congrFun heq w₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [basis, hne_i])]
    simp [basis, h]

theorem familyKet_smul {I : Type} [Fintype I] (W : I → Type)
    (c : I → ℂ) (ψ : (i : I) → Ket (W i)) :
    familyKet W (fun i => c i • ψ i) = (∏ i : I, c i) • familyKet W ψ := by
  funext x
  simp [familyKet, Finset.prod_mul_distrib]

theorem familyProgram_clifford {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (h : ∀ i, IsClifford (p i)) :
    IsClifford (familyProgram W p) :=
  map_clifford _ (Efficient.FamilyClocks.together_clifford W p _ h)

theorem familyProgram_depth {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) {d : ℕ} (h : ∀ i, depth (p i) ≤ d) :
    depth (familyProgram W p) ≤ d := by
  simp only [familyProgram, depth, List.length_map]
  exact FamilyPreparation.runTogether_depth W p _ d fun i _ => h i

theorem familyProgram_run_ket {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (ψ : (i : I) → Ket (W i)) :
    run (familyProgram W p) (familyKet W ψ) =
      familyKet W (fun i => run (p i) (ψ i)) := by
  rw [← relabel_familyLayout_product W ψ, familyProgram, rename_run,
    FamilyPreparation.runTogether_exact, relabel_familyLayout_product]

theorem familyProgram_run_append {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (p q : (i : I) → Program (W i)) (ψ : Ket ((i : I) × W i)) :
    run (familyProgram W (fun i => p i ++ q i)) ψ =
      run (familyProgram W q) (run (familyProgram W p) ψ) := by
  have hspan := ket_eq_sum_basis ψ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan, ← linearRun_apply (familyProgram W p), map_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  rw [← familyKet_basis W x, familyProgram_run_ket, familyProgram_run_ket, familyProgram_run_ket]
  congr 1
  funext i
  exact run_append (p i) (q i) _

theorem familyProgram_run_nil {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (ψ : Ket ((i : I) × W i)) :
    run (familyProgram W (fun _ => [])) ψ = ψ := by
  have hspan := ket_eq_sum_basis ψ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  rw [← familyKet_basis W x, familyProgram_run_ket]
  simp only [run_nil]

/-- Block-diagonal binary matrix on `(i : I) × W i` assembled from per-block matrices `M i`. -/
def sigmaBlockMat {I : Type} [DecidableEq I] {W : I → Type}
    (M : (i : I) → W i → W i → Bool) :
    ((i : I) × W i) → ((i : I) × W i) → Bool
  | ⟨i, u⟩, ⟨j, v⟩ => if h : i = j then M i u (h ▸ v) else false

theorem sigmaBlockMat_diag {I : Type} [DecidableEq I] {W : I → Type}
    (M : (i : I) → W i → W i → Bool) (i : I) (u v : W i) :
    sigmaBlockMat M ⟨i, u⟩ ⟨i, v⟩ = M i u v := by
  simp [sigmaBlockMat]

theorem sigmaBlockMat_offDiag {I : Type} [DecidableEq I] {W : I → Type}
    (M : (i : I) → W i → W i → Bool) {i j : I} (h : i ≠ j) (u : W i) (v : W j) :
    sigmaBlockMat M ⟨i, u⟩ ⟨j, v⟩ = false := by
  simp [sigmaBlockMat, h]

theorem lin_sigmaBlockMat {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (M : (i : I) → W i → W i → Bool) (a : ((i : I) × W i) → Bool) (i : I) (u : W i) :
    lin (sigmaBlockMat M) a ⟨i, u⟩ = lin (M i) (fun v => a ⟨i, v⟩) u :=
  phase_inj <| by
    rw [lin, lin, phase_bitDot, phase_bitDot, charY, charY, Fintype.prod_sigma]
    rw [Finset.prod_eq_single i]
    · apply Finset.prod_congr rfl
      intro v _
      simp [sigmaBlockMat]
    · intro j _ hji
      apply Finset.prod_eq_one
      intro v _
      simp [sigmaBlockMat, Ne.symm hji, Slots.phase]
    · simp

theorem pauliXZ_familyKet {I : Type} [Fintype I]
    (W : I → Type) [∀ i, Fintype (W i)]
    (a b : ((i : I) × W i) → Bool) (ψ : (i : I) → Ket (W i)) :
    pauliXZ a b (familyKet W ψ) =
      familyKet W (fun i => pauliXZ (fun w => a ⟨i, w⟩) (fun w => b ⟨i, w⟩) (ψ i)) := by
  funext x
  simp only [pauliXZ, familyKet, charY, Fintype.prod_sigma, ← Finset.prod_mul_distrib]

/-- Block-diagonal `PauliTable` for `familyProgram W p` given per-block `PauliTable`s `t i`. -/
def familyProgram_pauliTable {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i)) :
    PauliTable ((i : I) × W i) (familyProgram W p) :=
  let g (a b : ((i : I) × W i) → Bool) : Bool :=
    (Finset.univ : Finset I).toList.foldr
      (fun i acc => xor
        (signFn (t i).A (t i).B (t i).U (t i).V (t i).sZ (t i).sX
          (fun w => a ⟨i, w⟩) (fun w => b ⟨i, w⟩))
        acc)
      false
  PauliTable.ofConj
    (sigmaBlockMat fun i => (t i).A)
    (sigmaBlockMat fun i => (t i).B)
    (sigmaBlockMat fun i => (t i).U)
    (sigmaBlockMat fun i => (t i).V)
    g fun a b ψ => by
    have hg_phase : Slots.phase (g a b) =
        ∏ i : I, Slots.phase
          (signFn (t i).A (t i).B (t i).U (t i).V (t i).sZ (t i).sX
            (fun w => a ⟨i, w⟩) (fun w => b ⟨i, w⟩)) := by
      dsimp only [g]
      rw [phase_foldr_xor, Finset.prod_map_toList]
    have hspan := ket_eq_sum_basis ψ
    conv_lhs => rw [hspan, pauliXZ_sum, ← linearRun_apply, map_sum]
    conv_rhs => rw [hspan, ← linearRun_apply, map_sum, pauliXZ_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [pauliXZ_smul, map_smul, linearRun_apply, smul_comm (Slots.phase (g a b)) (ψ x)]
    congr 1
    rw [← familyKet_basis W x, pauliXZ_familyKet, familyProgram_run_ket]
    have hconj : (fun i => run (p i) (pauliXZ (fun w => a ⟨i, w⟩) (fun w => b ⟨i, w⟩)
        (basis fun w => x ⟨i, w⟩))) =
        (fun i => Slots.phase (signFn (t i).A (t i).B (t i).U (t i).V (t i).sZ (t i).sX
            (fun w => a ⟨i, w⟩) (fun w => b ⟨i, w⟩)) •
          pauliXZ
            (fun w => xor (lin (sigmaBlockMat fun k => (t k).U) a ⟨i, w⟩)
              (lin (sigmaBlockMat fun k => (t k).A) b ⟨i, w⟩))
            (fun w => xor (lin (sigmaBlockMat fun k => (t k).V) a ⟨i, w⟩)
              (lin (sigmaBlockMat fun k => (t k).B) b ⟨i, w⟩))
            (run (p i) (basis fun w => x ⟨i, w⟩))) := by
      funext i
      rw [(t i).conj]
      simp only [lin_sigmaBlockMat]
    rw [hconj, familyKet_smul, ← hg_phase, familyProgram_run_ket, pauliXZ_familyKet]

theorem familyProgram_pauliTable_A {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i))
    (i j : I) (u : W i) (v : W j) :
    (familyProgram_pauliTable t).A ⟨i, u⟩ ⟨j, v⟩ =
      if h : i = j then (t i).A u (h ▸ v) else false := rfl

theorem familyProgram_pauliTable_B {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i))
    (i j : I) (u : W i) (v : W j) :
    (familyProgram_pauliTable t).B ⟨i, u⟩ ⟨j, v⟩ =
      if h : i = j then (t i).B u (h ▸ v) else false := rfl

theorem familyProgram_pauliTable_U {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i))
    (i j : I) (u : W i) (v : W j) :
    (familyProgram_pauliTable t).U ⟨i, u⟩ ⟨j, v⟩ =
      if h : i = j then (t i).U u (h ▸ v) else false := rfl

theorem familyProgram_pauliTable_V {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i))
    (i j : I) (u : W i) (v : W j) :
    (familyProgram_pauliTable t).V ⟨i, u⟩ ⟨j, v⟩ =
      if h : i = j then (t i).V u (h ▸ v) else false := rfl

end Family

/-! ## 2. Lifting a program along an equivalence `e : A ⊕ Rest ≃ B` -/

section Lift

/-- Lift a program `p : Program A` to `Program B` along `e : A ⊕ Rest ≃ B`,
acting as identity on `Rest`. -/
def liftProgram {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p : Program A) : Program B :=
  (parallel p ([] : Program Rest)).map (Layer.rename e.toEmbedding)

theorem liftProgram_clifford {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) {p : Program A} (hp : IsClifford p) :
    IsClifford (liftProgram e p) :=
  map_clifford _ (clifford_parallel p [] hp (by simp [IsClifford]))

theorem liftProgram_depth {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p : Program A) :
    depth (liftProgram e p) = depth p := by
  simp only [liftProgram, depth, List.length_map]
  change depth (parallel p ([] : Program Rest)) = depth p
  rw [parallel_depth]
  simp [depth]

theorem liftProgram_append {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p q : Program A) :
    liftProgram e (p ++ q) = liftProgram e p ++ liftProgram e q := by
  have padded (z : Program A) :
      parallel z ([] : Program Rest) = z.map (parallelLayer · (idle : Layer Rest)) := by
    cases z <;> rfl
  simp only [liftProgram, padded, List.map_append]

theorem liftProgram_nil {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (ψ : Ket B) :
    run (liftProgram e []) ψ = ψ := rfl

theorem liftProgram_run_tensor {A Rest B : Type} [DecidableEq A] [DecidableEq Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p : Program A) (ψ : Ket A) (φ : Ket Rest) :
    run (liftProgram e p) (relabel e (tensor ψ φ)) = relabel e (tensor (run p ψ) φ) := by
  rw [liftProgram, rename_run, parallel_run, run_nil]

theorem liftProgram_run_slice {A Rest B : Type} [DecidableEq A] [DecidableEq Rest]
    [Fintype Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p : Program A) (ψ : Ket B) (x : B → Bool) :
    run (liftProgram e p) ψ x =
      run p (Spectator.slice (relabel e.symm ψ) (x ∘ e ∘ Sum.inr)) (x ∘ e ∘ Sum.inl) := by
  have hback : relabel e (relabel e.symm ψ) = ψ := by
    funext z; simp [relabel, Function.comp_def]
  have hx : x ∘ e = Sum.elim (x ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inr) := by
    funext u; cases u <;> rfl
  conv_lhs => rw [← hback, liftProgram, rename_run]
  change run (parallel p ([] : Program Rest)) (relabel e.symm ψ) (x ∘ e) = _
  rw [hx]
  change Spectator.slice (run (parallel p ([] : Program Rest)) (relabel e.symm ψ))
      (x ∘ e ∘ Sum.inr) (x ∘ e ∘ Sum.inl) = _
  rw [Spectator.parallel_slice]

/-- A lifted program acting only on `A` commutes with any diagonal sign operator
depending only on `Rest`. -/
theorem liftProgram_diag_comm {A Rest B : Type} [DecidableEq A] [DecidableEq Rest]
    [Fintype Rest] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) (p : Program A) (f : (B → Bool) → Bool)
    (hf : ∀ x y : B → Bool, (∀ r : Rest, x (e (.inr r)) = y (e (.inr r))) → f x = f y)
    (ψ : Ket B) :
    run (liftProgram e p) (diagOp f ψ) = diagOp f (run (liftProgram e p) ψ) := by
  funext x
  rw [liftProgram_run_slice]
  have hslice : Spectator.slice (relabel e.symm (diagOp f ψ)) (x ∘ e ∘ Sum.inr) =
      Slots.phase (f x) • Spectator.slice (relabel e.symm ψ) (x ∘ e ∘ Sum.inr) := by
    funext a
    simp only [Spectator.slice, relabel, diagOp, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply congrArg Slots.phase
    apply hf
    intro r
    simp [Function.comp_apply]
  rw [hslice, ← linearRun_apply, map_smul, linearRun_apply]
  change Slots.phase (f x) * run p (Spectator.slice (relabel e.symm ψ) (x ∘ e ∘ Sum.inr))
      (x ∘ e ∘ Sum.inl) = _
  rw [← liftProgram_run_slice]
  rfl

/-- `PauliTable` for `liftProgram e p`, acting as identity on `Rest`. -/
def liftProgram_pauliTable {A Rest B : Type}
    [Fintype A] [DecidableEq A] [Fintype Rest] [DecidableEq Rest] [Fintype B] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) {p : Program A} (t : PauliTable A p) :
    PauliTable B (liftProgram e p) :=
  (t.parallel (PauliTable.nil Rest)).rename e

end Lift

/-! ## 3. `PauliTable.FixedOn` predicate -/

section FixedOnSection

/-- A `PauliTable` fixes wire `w` in the X-image channel when `U w = e_w` and `A w = 0`,
so conjugating `pauliXZ a b` leaves the X-exponent on `w` equal to `a w`. -/
def FixedOn {B : Type} [Fintype B] [DecidableEq B] {K : Program B}
    (t : PauliTable B K) (w : B) : Prop :=
  (∀ z, t.U w z = decide (w = z)) ∧ (∀ z, t.A w z = false)

theorem fixedOn_lin {B : Type} [Fintype B] [DecidableEq B] {K : Program B}
    {t : PauliTable B K} {w : B} (h : FixedOn t w) (a b : B → Bool) :
    xor (lin t.U a w) (lin t.A b w) = a w := by
  have hU : t.U w = singleBit w := by
    funext z
    rw [h.1 z]
    simp [singleBit, eq_comm]
  have hA : t.A w = fun _ => false := funext h.2
  rw [lin, lin, hU, hA, bitDot_single_left, bitDot_zero_left, Bool.xor_false]

theorem nil_fixedOn (B : Type) [Fintype B] [DecidableEq B] (w : B) :
    FixedOn (PauliTable.nil B) w :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem parallel_fixedOn_inl {B₁ B₂ : Type} [Fintype B₁] [DecidableEq B₁]
    [Fintype B₂] [DecidableEq B₂] {K₁ : Program B₁} {K₂ : Program B₂}
    {t₁ : PauliTable B₁ K₁} {t₂ : PauliTable B₂ K₂} {w : B₁}
    (h : FixedOn t₁ w) : FixedOn (t₁.parallel t₂) (.inl w) := by
  constructor
  · intro z; cases z with
    | inl z₁ => simpa [PauliTable.parallel, PauliTable.ofConj, blockMat] using h.1 z₁
    | inr z₂ => simp [PauliTable.parallel, PauliTable.ofConj, blockMat]
  · intro z; cases z with
    | inl z₁ => simpa [PauliTable.parallel, PauliTable.ofConj, blockMat] using h.2 z₁
    | inr z₂ => rfl

theorem parallel_fixedOn_inr {B₁ B₂ : Type} [Fintype B₁] [DecidableEq B₁]
    [Fintype B₂] [DecidableEq B₂] {K₁ : Program B₁} {K₂ : Program B₂}
    {t₁ : PauliTable B₁ K₁} {t₂ : PauliTable B₂ K₂} {w : B₂}
    (h : FixedOn t₂ w) : FixedOn (t₁.parallel t₂) (.inr w) := by
  constructor
  · intro z; cases z with
    | inl z₁ => simp [PauliTable.parallel, PauliTable.ofConj, blockMat]
    | inr z₂ => simpa [PauliTable.parallel, PauliTable.ofConj, blockMat] using h.1 z₂
  · intro z; cases z with
    | inl z₁ => rfl
    | inr z₂ => simpa [PauliTable.parallel, PauliTable.ofConj, blockMat] using h.2 z₂

theorem rename_fixedOn {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {K : Program A} {t : PauliTable A K}
    (e : A ≃ B) {w : A} (h : FixedOn t w) : FixedOn (t.rename e) (e w) := by
  constructor
  · intro z
    change t.U (e.symm (e w)) (e.symm z) = decide (e w = z)
    rw [Equiv.symm_apply_apply, h.1 (e.symm z)]
    by_cases hz : e w = z
    · subst hz; simp
    · have hne : w ≠ e.symm z := fun h' => hz (by rw [h', Equiv.apply_symm_apply])
      simp [hz, hne]
  · intro z
    change t.A (e.symm (e w)) (e.symm z) = false
    rw [Equiv.symm_apply_apply]
    exact h.2 (e.symm z)

theorem append_fixedOn {B : Type} [Fintype B] [DecidableEq B] {K₁ K₂ : Program B}
    {t₁ : PauliTable B K₁} {t₂ : PauliTable B K₂} {w : B}
    (h₁ : FixedOn t₁ w) (h₂ : FixedOn t₂ w) : FixedOn (t₁.append t₂) w := by
  have hU₂ : t₂.U w = singleBit w := by
    funext u; rw [h₂.1 u]; simp [singleBit, eq_comm]
  have hA₂ : t₂.A w = fun _ => false := funext h₂.2
  constructor
  · intro z
    change xor (matMul t₂.U t₁.U w z) (matMul t₂.A t₁.V w z) = decide (w = z)
    rw [matMul, matMul, hU₂, hA₂, bitDot_single_left, bitDot_zero_left, Bool.xor_false, h₁.1 z]
  · intro z
    change xor (matMul t₂.U t₁.A w z) (matMul t₂.A t₁.B w z) = false
    rw [matMul, matMul, hU₂, hA₂, bitDot_single_left, bitDot_zero_left, Bool.xor_false, h₁.2 z]

theorem liftProgram_pauliTable_fixedOn {A Rest B : Type}
    [Fintype A] [DecidableEq A] [Fintype Rest] [DecidableEq Rest] [Fintype B] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) {p : Program A} (t : PauliTable A p) (r : Rest) :
    FixedOn (liftProgram_pauliTable e t) (e (.inr r)) :=
  rename_fixedOn e (parallel_fixedOn_inr (nil_fixedOn Rest r))

theorem liftProgram_pauliTable_fixedOn_inl {A Rest B : Type}
    [Fintype A] [DecidableEq A] [Fintype Rest] [DecidableEq Rest] [Fintype B] [DecidableEq B]
    (e : A ⊕ Rest ≃ B) {p : Program A} {t : PauliTable A p} {a : A}
    (h : FixedOn t a) :
    FixedOn (liftProgram_pauliTable e t) (e (.inl a)) :=
  rename_fixedOn e (parallel_fixedOn_inl h)

theorem familyProgram_pauliTable_fixedOn {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {p : (i : I) → Program (W i)} (t : (i : I) → PauliTable (W i) (p i))
    {i : I} {w : W i} (h : FixedOn (t i) w) :
    FixedOn (familyProgram_pauliTable t) ⟨i, w⟩ := by
  constructor
  · rintro ⟨j, z⟩
    change sigmaBlockMat (fun k => (t k).U) ⟨i, w⟩ ⟨j, z⟩ =
      decide ((⟨i, w⟩ : (k : I) × W k) = ⟨j, z⟩)
    by_cases hij : i = j
    · subst hij
      simp [sigmaBlockMat, h.1 z]
    · simp [sigmaBlockMat, hij]
  · rintro ⟨j, z⟩
    change sigmaBlockMat (fun k => (t k).A) ⟨i, w⟩ ⟨j, z⟩ = false
    by_cases hij : i = j
    · subst hij
      simp [sigmaBlockMat, h.2 z]
    · simp [sigmaBlockMat, hij]

end FixedOnSection

/-! ## 4. `CliffordChain.execute` helpers -/

section ExecuteHelpers

variable {W : Type} [DecidableEq W]

theorem execute_nil (ψ : Ket W) : CliffordChain.execute [] ψ = ψ := rfl

theorem execute_cons (st : CliffordStep W) (ss : List (CliffordStep W)) (ψ : Ket W) :
    CliffordChain.execute (st :: ss) ψ =
      CliffordChain.execute ss (CliffordChain.action st ψ) := rfl

theorem execute_append (ss₁ ss₂ : List (CliffordStep W)) (ψ : Ket W) :
    CliffordChain.execute (ss₁ ++ ss₂) ψ =
      CliffordChain.execute ss₂ (CliffordChain.execute ss₁ ψ) :=
  List.foldl_append

theorem execute_snoc (ss : List (CliffordStep W)) (st : CliffordStep W) (ψ : Ket W) :
    CliffordChain.execute (ss ++ [st]) ψ =
      CliffordChain.action st (CliffordChain.execute ss ψ) := by
  rw [execute_append]
  rfl

end ExecuteHelpers

end
end DepthReduction.Efficient.FamilyCirc
