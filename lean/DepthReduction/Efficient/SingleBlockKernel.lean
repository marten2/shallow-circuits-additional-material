module

public import DepthReduction.Efficient.TrackC2BlockSpec
public import DepthReduction.Efficient.UnswitchedBridge
public import DepthReduction.Efficient.FamilyCircuitUtils
public import DepthReduction.Efficient.CliffordLinkState

/-! # Quantum-circuit contraction kernel for a Track C2 Singleton Block

Implements the exact physical circuit (`singleCPre`, `singleBefore`, `singleBoundaryCore`,
`singleBoundary`), its `PauliTable` with `FixedOn` wire-invariance guarantees, output-wire
independence lemmas, and the exact contraction theorem `singleBlock_contract` (plus
ambient-polynomial evaluation equivalence `eval_singleBankPoly_eq`) for any
`S : TrackC2.SingleBlock Y`. -/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.SingleKernel

open Circuit NativeBank
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel map_clifford)
open Catalyst Encoding SignResource
open Pairing.RoundLayout (ChoiBits ParallelChoi parallelChoiState resourceKet codedFactoryAmplitude)
open Efficient.PolyAlg (polyConst eval_polyConst eval_polyXor eval_polyMul eval_polySum
  eval_sum_map eval_polyQA eval_polyQ0 eval_polyMaskParity eval_polyStripEmpty)
open Efficient.UnswitchedCatalyst (uBell uBell_clifford cKappa cKappa_clifford q0 qA)
open Efficient.CliffordLink (PauliTable pauliXZ pauliZ bitDot charY phase_bitDot
  charY_comm charY_xor_left charY_xor_right charY_zero_left charY_zero_right
  pauliXZ_comp pauliXZ_zero lin lin_xor lin_zero diagOp diagOnPre signFn
  allHLayer allHLayer_clifford bellMeasure bellMeasure_clifford prepLink prepLink_clifford
  clifford_hop_exact)
open Efficient.UnswitchedBridge (SiteWire physEquiv rowFinEquiv catEquiv rowBundleEquiv
  rowParallel rowParallel_clifford rowParallel_prod sitePortInShift siteDiagAndErr
  siteScalar wordLiveReadSign cKappaPauliTable cKappaA siteState_unswitched_contract_word)
open Efficient.FamilyCirc

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-! ## 0. Elementary phase, rename, and projection-preservation helpers -/

section Helpers

private theorem phase_inj {u v : Bool} (h : Slots.phase u = Slots.phase v) : u = v := by
  cases u <;> cases v <;> first | rfl | (simp [Slots.phase] at h; norm_num at h)

private theorem phase_xor (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_sq (u : Bool) : Slots.phase u * Slots.phase u = 1 := by
  cases u <;> norm_num [Slots.phase]

private theorem phase_foldr_xor {α : Type*} (ls : List α) (f : α → Bool) :
    Slots.phase (ls.foldr (fun x acc => xor (f x) acc) false) =
      (ls.map fun x => Slots.phase (f x)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons a ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor, ih]

private theorem nodup_map_prod_eq_finset_prod {α : Type*} [DecidableEq α]
    (ls : List α) (nd : ls.Nodup) (f : α → ℂ) :
    (ls.map f).prod = ∏ a ∈ ls.toFinset, f a := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nd
    have hnot : a ∉ ls.toFinset := by simpa [List.mem_toFinset] using hfresh
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hnot, ih hnd]

private theorem gate_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e₁ : A ↪ B) (e₂ : B ↪ C) (g : Gate A) :
    (g.rename e₁).rename e₂ = g.rename (e₁.trans e₂) := by
  cases g <;> simp [Gate.rename, Finset.map_map]

private theorem layer_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e₁ : A ↪ B) (e₂ : B ↪ C) (l : Layer A) :
    (l.rename e₁).rename e₂ = l.rename (e₁.trans e₂) := by
  cases l
  simp [Layer.rename, List.map_map, Function.comp_def, gate_rename_comp]

private theorem program_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e₁ : A ↪ B) (e₂ : B ↪ C) (p : Program A) :
    (p.map (Layer.rename e₁)).map (Layer.rename e₂) =
      p.map (Layer.rename (e₁.trans e₂)) := by
  simp [List.map_map, Function.comp_def, layer_rename_comp]

private theorem parallel_split_run {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (p : Program A) (q : Program B) (ψ : Ket (A ⊕ B)) :
    run (parallel p q) ψ =
      run (parallel p ([] : Program B)) (run (parallel ([] : Program A) q) ψ) := by
  have split : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, split, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem parallel_comm_run {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (p : Program A) (q : Program B) (ψ : Ket (A ⊕ B)) :
    run (parallel p ([] : Program B)) (run (parallel ([] : Program A) q) ψ) =
      run (parallel ([] : Program A) q) (run (parallel p ([] : Program B)) ψ) := by
  have split : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem run_parallel_left_eval {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel p ([] : Program B)) ψ x =
      run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem run_parallel_right_eval {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A]
    (q : Program B) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel ([] : Program A) q) ψ x =
      run q (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_right_slice q ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)

private theorem relabel_symm_cancel {A B : Type} (e : A ≃ B) (ψ : Ket B) :
    relabel e (relabel e.symm ψ) = ψ := by
  funext x; simp [relabel, Function.comp_def]

private theorem relabel_cancel_symm {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x; simp [relabel, Function.comp_def]

private theorem run_rename_eval {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (p : Program A) (ψ : Ket B) (x : B → Bool) :
    run (p.map (Layer.rename e.toEmbedding)) ψ x =
      run p (relabel e.symm ψ) (x ∘ e) := by
  conv_lhs => rw [← relabel_symm_cancel e ψ, rename_run]
  rfl

private theorem scatter_clifford {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (src : B → Option A) :
    IsClifford [Scatter.layer src] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases bad

private theorem bank_eval_congr_support {W : Type*} {p : Bank.Poly W} {u₁ u₂ : W → Bool}
    (h : ∀ m ∈ p, ∀ w ∈ m, u₁ w = u₂ w) : Bank.eval p u₁ = Bank.eval p u₂ := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    change xor (m.all u₁) (Bank.eval p u₁) = xor (m.all u₂) (Bank.eval p u₂)
    have hm : m.all u₁ = m.all u₂ := by
      have hmem : ∀ w ∈ m, u₁ w = u₂ w := h m List.mem_cons_self
      clear ih h
      induction m with
      | nil => rfl
      | cons w ms ihm =>
        simp only [List.all_cons, hmem w List.mem_cons_self,
          ihm fun w' hw' => hmem w' (List.mem_cons_of_mem _ hw')]
    rw [hm, ih (fun m' hm' w hw => h m' (List.mem_cons_of_mem _ hm') w hw)]

private theorem ket_eq_sum_basis {X : Type} [Fintype X] [DecidableEq X] (ψ : Ket X) :
    ψ = ∑ x : X → Bool, ψ x • basis x := by
  funext z
  simp [basis, Finset.sum_apply, mul_ite]

private theorem nativeBank_linear_smul {W : Type} (p : Bank.Poly W) (c : ℂ) (ψ : Ket W) :
    NativeBank.action p (c • ψ) = c • NativeBank.action p ψ := by
  funext x
  simp only [NativeBank.action, Pi.smul_apply, smul_eq_mul]
  ring

private theorem nativeBank_linear_sum {W : Type} {ι : Type*} (s : Finset ι)
    (p : Bank.Poly W) (f : ι → Ket W) :
    NativeBank.action p (∑ i ∈ s, f i) = ∑ i ∈ s, NativeBank.action p (f i) := by
  funext x
  simp [NativeBank.action, Finset.sum_apply, Finset.mul_sum]

private theorem tensor_sum_left {A B : Type} {ι : Type*} (s : Finset ι)
    (f : ι → Ket A) (φ : Ket B) :
    tensor (∑ i ∈ s, f i) φ = ∑ i ∈ s, tensor (f i) φ := by
  funext x
  simp [tensor, Finset.sum_apply, Finset.sum_mul]

private theorem tensor_smul_left {A B : Type} (c : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (c • ψ) φ = c • tensor ψ φ := by
  funext x
  simp [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem relabel_smul {A B : Type} (e : A ≃ B) (c : ℂ) (ψ : Ket A) :
    relabel e (c • ψ) = c • relabel e ψ := rfl

private theorem relabel_sum {A B : Type} {ι : Type*} (s : Finset ι)
    (e : A ≃ B) (f : ι → Ket A) :
    relabel e (∑ i ∈ s, f i) = ∑ i ∈ s, relabel e (f i) := by
  funext x
  simp [relabel, Finset.sum_apply]

private theorem diagOnPre_smul {Y : Type} (f : (Y → Bool) → Bool) (c : ℂ)
    (ψ : Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y))) :
    diagOnPre f (c • ψ) = c • diagOnPre f ψ := by
  funext u
  simp only [diagOnPre, Pi.smul_apply, smul_eq_mul]
  ring

private theorem diagOnPre_sum {Y : Type} {ι : Type*} (s : Finset ι)
    (f : (Y → Bool) → Bool) (g : ι → Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y))) :
    diagOnPre f (∑ i ∈ s, g i) = ∑ i ∈ s, diagOnPre f (g i) := by
  funext u
  simp [diagOnPre, Finset.sum_apply, Finset.mul_sum]

private theorem pauliXZ_smul {Y : Type} [Fintype Y] (a b : Y → Bool) (c : ℂ) (ψ : Ket Y) :
    pauliXZ a b (c • ψ) = c • pauliXZ a b ψ := by
  funext x
  simp only [pauliXZ, Pi.smul_apply, smul_eq_mul]
  ring

private theorem diagOp_smul {Y : Type} (f : (Y → Bool) → Bool) (c : ℂ) (ψ : Ket Y) :
    diagOp f (c • ψ) = c • diagOp f ψ := by
  funext x
  simp only [diagOp, Pi.smul_apply, smul_eq_mul]
  ring

/-- A program `p` on `A` preserves a classical projection `π : (A → Bool) → P` if it
commutes with multiplying the ket by any scalar function of `π`. -/
private def PreservesProj {A P : Type} [DecidableEq A] (p : Program A) (π : (A → Bool) → P) : Prop :=
  ∀ (g : P → ℂ) (φ : Ket A) (a : A → Bool),
    run p (fun x => g (π x) * φ x) a = g (π a) * run p φ a

private theorem preservesProj_parallel_right {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] (q : Program B) :
    PreservesProj (parallel ([] : Program A) q) (fun x : A ⊕ B → Bool => x ∘ Sum.inl) := by
  intro g φ x
  rw [run_parallel_right_eval, run_parallel_right_eval]
  have hslice : Spectator.rightSlice (fun u => g (u ∘ Sum.inl) * φ u) (x ∘ Sum.inl) =
      g (x ∘ Sum.inl) • Spectator.rightSlice φ (x ∘ Sum.inl) := by
    funext b
    simp [Spectator.rightSlice, Sum.elim_comp_inl]
  rw [hslice, ← linearRun_apply, map_smul, linearRun_apply]
  rfl

private theorem preservesProj_rename {A B P : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) {p : Program A} {π : (A → Bool) → P} (hp : PreservesProj p π) :
    PreservesProj (p.map (Layer.rename e.toEmbedding)) (fun y => π (y ∘ e)) := by
  intro g φ y
  rw [run_rename_eval, run_rename_eval]
  have hrel : relabel e.symm (fun x => g (π (x ∘ e)) * φ x) =
      fun x => g (π x) * relabel e.symm φ x := by
    funext x
    simp [relabel, Function.comp_def]
  rw [hrel]
  exact hp g (relabel e.symm φ) (y ∘ e)

private theorem preservesProj_parallel {A B PA PB : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B]
    {p : Program A} {q : Program B} {πA : (A → Bool) → PA} {πB : (B → Bool) → PB}
    (hp : PreservesProj p πA) (hq : PreservesProj q πB) :
    PreservesProj (parallel p q) (fun x : A ⊕ B → Bool => (πA (x ∘ Sum.inl), πB (x ∘ Sum.inr))) := by
  intro g φ x
  rw [parallel_split_run p q, parallel_split_run p q, run_parallel_left_eval p, run_parallel_left_eval p]
  have hinner :
      Spectator.slice
          (run (parallel ([] : Program A) q)
            (fun u => g (πA (u ∘ Sum.inl), πB (u ∘ Sum.inr)) * φ u))
          (x ∘ Sum.inr) =
        fun a => g (πA a, πB (x ∘ Sum.inr)) *
          Spectator.slice (run (parallel ([] : Program A) q) φ) (x ∘ Sum.inr) a := by
    funext a
    simp only [Spectator.slice, run_parallel_right_eval, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact hq (fun pb => g (πA a, pb)) (Spectator.rightSlice φ a) (x ∘ Sum.inr)
  rw [hinner]
  exact hp (fun pa => g (pa, πB (x ∘ Sum.inr)))
    (Spectator.slice (run (parallel ([] : Program A) q) φ) (x ∘ Sum.inr)) (x ∘ Sum.inl)

private def BundleProjType {I : Type} (P : I → Type) : List I → Type
  | [] => Unit
  | i :: is => P i × BundleProjType P is

private def bundleProjVal {I : Type} (W : I → Type) (P : I → Type)
    (π : (i : I) → (W i → Bool) → P i) :
    (is : List I) → (FamilyPreparation.Bundle W is → Bool) → BundleProjType P is
  | [], _ => ()
  | i :: is, x => (π i (x ∘ Sum.inl), bundleProjVal W P π is (x ∘ Sum.inr))

@[instance_reducible]
private def bundleFintype {I : Type} (W : I → Type) [∀ i, Fintype (W i)] :
    (is : List I) → Fintype (FamilyPreparation.Bundle W is)
  | [] => inferInstanceAs (Fintype Empty)
  | i :: is => letI := bundleFintype W is; inferInstanceAs (Fintype (W i ⊕ FamilyPreparation.Bundle W is))

private theorem preservesProj_runTogether_val {I : Type}
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (P : I → Type) (p : (i : I) → Program (W i)) (π : (i : I) → (W i → Bool) → P i)
    (hp : ∀ i, PreservesProj (p i) (π i)) (is : List I) :
    PreservesProj (FamilyPreparation.runTogether W p is) (bundleProjVal W P π is) := by
  induction is with
  | nil =>
    intro g φ a
    rfl
  | cons i is ih =>
    let _ : Fintype (FamilyPreparation.Bundle W is) := bundleFintype W is
    exact preservesProj_parallel (hp i) ih

private theorem bundleProjVal_eq_mem {I : Type}
    (W : I → Type) (P : I → Type) (π : (i : I) → (W i → Bool) → P i)
    (js : List I) (x x₀ : ((i : I) × W i) → Bool)
    (heq : bundleProjVal W P π js (x ∘ FamilyPreparation.index W js) =
      bundleProjVal W P π js (x₀ ∘ FamilyPreparation.index W js))
    {i : I} (hmem : i ∈ js) :
    π i (fun w => x ⟨i, w⟩) = π i (fun w => x₀ ⟨i, w⟩) := by
  induction js with
  | nil => cases hmem
  | cons a js ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact congrArg Prod.fst heq
    · exact ih (congrArg Prod.snd heq) htail

private theorem preservesProj_familyProgram {I : Type} [Fintype I] [DecidableEq I]
    (W : I → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (P : I → Type) (p : (i : I) → Program (W i)) (π : (i : I) → (W i → Bool) → P i)
    (hp : ∀ i, PreservesProj (p i) (π i))
    (g : ((i : I) → P i) → ℂ) (φ : Ket ((i : I) × W i)) (a : ((i : I) × W i) → Bool) :
    run (familyProgram W p) (fun x => g (fun i => π i (fun w => x ⟨i, w⟩)) * φ x) a =
      g (fun i => π i (fun w => a ⟨i, w⟩)) * run (familyProgram W p) φ a := by
  let is := (Finset.univ : Finset I).toList
  have hex : ∀ b : BundleProjType P is,
      ∃ v : (i : I) → P i,
        ∀ x : ((i : I) × W i) → Bool,
          bundleProjVal W P π is (x ∘ familyLayout W) = b →
            (fun i => π i (fun w => x ⟨i, w⟩)) = v := by
    intro b
    by_cases hne : ∃ x : ((i : I) × W i) → Bool, bundleProjVal W P π is (x ∘ familyLayout W) = b
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨fun i => π i (fun w => x₀ ⟨i, w⟩), fun x hx => funext fun i => ?_⟩
      exact bundleProjVal_eq_mem W P π is x x₀ (hx.trans hx₀.symm)
        (Finset.mem_toList.mpr (Finset.mem_univ i))
    · refine ⟨fun i => π i (fun _ => false), fun x hx => (hne ⟨x, hx⟩).elim⟩
  let g' : BundleProjType P is → ℂ := fun b => g (Classical.choose (hex b))
  have hg' : ∀ x : ((i : I) × W i) → Bool,
      g (fun i => π i (fun w => x ⟨i, w⟩)) = g' (bundleProjVal W P π is (x ∘ familyLayout W)) := by
    intro x
    dsimp only [g']
    rw [Classical.choose_spec (hex (bundleProjVal W P π is (x ∘ familyLayout W))) x rfl]
  simp_rw [hg']
  exact preservesProj_rename (familyLayout W) (preservesProj_runTogether_val W P p π hp is) g' φ a

end Helpers

/-! ## 1. Site-level `uBell`, `PortOut H`, and `cKappa` circuits and `PauliTable` -/

section SiteLevel

theorem rowParallel_eq_familyProgram (k : ℕ)
    (progs : Rows k → Program (Fin (2 ^ (k + 1)))) :
    rowParallel k progs =
      (familyProgram (fun _ : Rows k => Fin (2 ^ (k + 1))) progs).map
        (Layer.rename (Equiv.sigmaEquivProd (Rows k) (Fin (2 ^ (k + 1)))).toEmbedding) := by
  unfold rowParallel familyProgram
  rw [program_rename_comp]
  rfl

/-- Block-diagonal `PauliTable` for `UnswitchedBridge.rowParallel`. -/
def rowParallel_pauliTable (k : ℕ) {progs : Rows k → Program (Fin (2 ^ (k + 1)))}
    (t : (m : Rows k) → PauliTable (Fin (2 ^ (k + 1))) (progs m)) :
    PauliTable (Rows k × Fin (2 ^ (k + 1))) (rowParallel k progs) :=
  (rowParallel_eq_familyProgram k progs).symm ▸
    (familyProgram_pauliTable t).rename (Equiv.sigmaEquivProd (Rows k) (Fin (2 ^ (k + 1))))

/-- Per-site catalyst `uBell` pre-Clifford on `ChoiBits (k + 1)`. -/
def siteUBell (k : ℕ) : Program (ChoiBits (k + 1)) :=
  (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
    (rowParallel k fun m => uBell (k + 1) (UnswitchedBridge.rowOdd k m))).map
    (Layer.rename (physEquiv k).symm.toEmbedding)

theorem siteUBell_clifford (k : ℕ) : IsClifford (siteUBell k) :=
  map_clifford _ (clifford_parallel _ _ (by simp [IsClifford])
    (rowParallel_clifford k _ fun m => uBell_clifford (k + 1) _))

/-- Per-site `PortOut` Hadamard layer on `ChoiBits (k + 1)`. -/
def sitePortOutH (k : ℕ) : Program (ChoiBits (k + 1)) :=
  (parallel (parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))])
    ([] : Program (Rows k × Fin (2 ^ (k + 1))))).map
    (Layer.rename (physEquiv k).symm.toEmbedding)

theorem sitePortOutH_clifford (k : ℕ) : IsClifford (sitePortOutH k) :=
  map_clifford _ (clifford_parallel _ _
    (clifford_parallel _ _ (by simp [IsClifford]) allHLayer_clifford)
    (by simp [IsClifford]))

/-- Per-site catalyst `cKappa` boundary Clifford on `ChoiBits (k + 1)`. -/
def siteCKappa (k : ℕ) : Program (ChoiBits (k + 1)) :=
  (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1)))
    (rowParallel k fun m => cKappa (k + 1) (UnswitchedBridge.rowOdd k m))).map
    (Layer.rename (physEquiv k).symm.toEmbedding)

theorem siteCKappa_clifford (k : ℕ) : IsClifford (siteCKappa k) :=
  map_clifford _ (clifford_parallel _ _ (by simp [IsClifford])
    (rowParallel_clifford k _ fun m => cKappa_clifford (k + 1) _))

/-- Local `PauliTable` for `siteCKappa k`, acting as identity on `PortIn ⊕ PortOut`. -/
def siteCKappaPauliTable (k : ℕ) : PauliTable (ChoiBits (k + 1)) (siteCKappa k) :=
  ((PauliTable.nil (Fin (k + 1) ⊕ Fin (k + 1))).parallel
    (rowParallel_pauliTable k fun m =>
      cKappaPauliTable (k + 1) (Nat.succ_pos k) (UnswitchedBridge.rowOdd k m))).rename
    (physEquiv k).symm

theorem siteCKappaPauliTable_fixedOn_portIn (k : ℕ) (r : Fin (k + 1)) :
    FixedOn (siteCKappaPauliTable k) (.inl (.inl r)) :=
  rename_fixedOn (physEquiv k).symm
    (parallel_fixedOn_inl (nil_fixedOn (Fin (k + 1) ⊕ Fin (k + 1)) (.inl r)))

theorem siteCKappaPauliTable_fixedOn_portOut (k : ℕ) (r : Fin (k + 1)) :
    FixedOn (siteCKappaPauliTable k) (.inl (.inr r)) :=
  rename_fixedOn (physEquiv k).symm
    (parallel_fixedOn_inl (nil_fixedOn (Fin (k + 1) ⊕ Fin (k + 1)) (.inr r)))

private theorem siteCKappa_preserves_ports (k : ℕ) :
    PreservesProj (siteCKappa k) (fun u : ChoiBits (k + 1) → Bool => u ∘ Sum.inl) :=
  preservesProj_rename (physEquiv k).symm
    (preservesProj_parallel_right (A := Fin (k + 1) ⊕ Fin (k + 1))
      (rowParallel k fun m => cKappa (k + 1) (UnswitchedBridge.rowOdd k m)))

/-- Site diagonal phase corresponding to `singleBankTerm1` at site `k` with offset `off`. -/
private def siteDiagPhase (k : ℕ) (off : Fin (k + 1) → Bool) (w : SiteWire k → Bool) : ℂ :=
  ∏ m : Rows k,
    let odd := UnswitchedBridge.rowOdd k m
    let h := (SignResource.controlWord (k + 1)
      (flipWord (fun j => w (.inl (.inl j))) off) false false m.val).2
    if h then Slots.phase (qA (k + 1) odd (fun j => w (.inr (m, j)))) else 1

private theorem sitePortInShift_comm_parallel_right (k : ℕ) (s : Fin (k + 1) → Bool)
    (q : Program (Rows k × Fin (2 ^ (k + 1)))) (φ : Ket (SiteWire k)) :
    sitePortInShift k s (run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) q) φ) =
      run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) q) (sitePortInShift k s φ) := by
  funext w
  simp only [sitePortInShift, run_parallel_right_eval]
  congr 1

/-- Single-site exact contraction matching `siteUBell` → `sitePortInShift` → `sitePortOutH` →
`siteDiagPhase` → `siteCKappa`, reduced directly to `siteState_unswitched_contract_word`. -/
private theorem site_unswitched_contract_auto (k : ℕ) (x off : Fin (k + 1) → Bool)
    (w₀ : ChoiBits (k + 1) → Bool) :
    let init := run (siteUBell k) (Factory.siteState (codedFactoryAmplitude k))
    let shifted := relabel (physEquiv k).symm
      (sitePortInShift k (flipWord x off) (relabel (physEquiv k) init))
    let afterPortOut := run (sitePortOutH k) shifted
    let afterDiag : Ket (ChoiBits (k + 1)) :=
      fun u => siteDiagPhase k off (u ∘ (physEquiv k).symm) * afterPortOut u
    let μ : Fin (k + 1) → Bool := fun j => w₀ (.inl (.inl j))
    let d : Fin (k + 1) → Bool := fun j => w₀ (.inl (.inr j))
    let β' : Rows k → Fin (2 ^ (k + 1)) → Bool := fun m u => w₀ (.inr (m, posOfFin u))
    run (siteCKappa k) afterDiag w₀ =
      siteScalar k off μ d (fun _ _ => false) β' *
        Slots.phase ((List.ofFn x).all id) *
        wordLiveReadSign k x (fun m => q0 (k + 1) (β' m)) *
        charY d x := by
  intro init shifted afterPortOut afterDiag μ d β'
  let qU := rowParallel k fun m => uBell (k + 1) (UnswitchedBridge.rowOdd k m)
  let qH := parallel ([] : Program (Fin (k + 1))) [allHLayer (Fin (k + 1))]
  let qK := rowParallel k fun m => cKappa (k + 1) (UnswitchedBridge.rowOdd k m)
  have hinit_relabel : relabel (physEquiv k) init =
      run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) qU)
        (relabel (physEquiv k) (Factory.siteState (codedFactoryAmplitude k))) := by
    dsimp only [init, siteUBell, qU]
    conv_lhs =>
      rw [← relabel_cancel_symm (physEquiv k) (Factory.siteState (codedFactoryAmplitude k)),
        rename_run, relabel_symm_cancel]
  have hafterPortOut_relabel : relabel (physEquiv k) afterPortOut =
      run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) qU)
        (run (parallel qH ([] : Program (Rows k × Fin (2 ^ (k + 1)))))
          (sitePortInShift k (flipWord x off)
            (relabel (physEquiv k) (Factory.siteState (codedFactoryAmplitude k))))) := by
    dsimp only [afterPortOut, shifted, sitePortOutH, qH]
    rw [rename_run, relabel_symm_cancel, hinit_relabel, sitePortInShift_comm_parallel_right,
      ← parallel_comm_run]
  have hw₀ : w₀ ∘ (physEquiv k).symm = Sum.elim (Sum.elim μ d) (Function.uncurry β') := by
    funext z
    rcases z with (j | j) | ⟨m, u⟩ <;> rfl
  have hdiag_eq :
      run (siteCKappa k) afterDiag w₀ =
        run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) qK)
          (siteDiagAndErr k off μ (fun _ _ => false) (relabel (physEquiv k) afterPortOut))
          (Sum.elim (Sum.elim μ d) (Function.uncurry β')) := by
    dsimp only [siteCKappa, qK]
    have hrun := run_rename_eval (physEquiv k).symm
      (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) qK) afterDiag w₀
    change _ = run (parallel ([] : Program (Fin (k + 1) ⊕ Fin (k + 1))) qK)
      (relabel (physEquiv k) afterDiag) (w₀ ∘ (physEquiv k).symm) at hrun
    rw [hrun, hw₀, run_parallel_right_eval, run_parallel_right_eval]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    funext v
    simp only [Spectator.rightSlice, relabel, afterDiag, siteDiagPhase,
      siteDiagAndErr, charY_zero_left, mul_one]
    have hcomp : (Sum.elim (Sum.elim μ d) v ∘ physEquiv k) ∘ (physEquiv k).symm =
        Sum.elim (Sum.elim μ d) v := by
      funext z; simp [Function.comp_apply]
    rw [hcomp]
    rfl
  rw [hdiag_eq, hafterPortOut_relabel]
  have hmain := siteState_unswitched_contract_word k x off μ d (fun _ _ => false) β'
  simpa only [lin_zero, Bool.xor_false] using hmain

end SiteLevel

/-! ## 2. Singleton Block circuits (`singleCPre`, `singleBefore`, `singleBoundary`) -/

section Circuits

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Pre-Clifford on the catalyst register `ParallelChoi S.arity0`: rowwise `uBell` on each site. -/
def singleCPreCat : Program (ParallelChoi S.arity0) :=
  familyProgram (fun i : S.I0 => ChoiBits (S.arity0 i)) (fun i => siteUBell (S.k0 i))

/-- Complete pre-Clifford `singleCPre S` on `S.SingleCore`:
rowwise `uBell` on `ParallelChoi S.arity0` in parallel with `prepLink S.st0.boundary` on the 3-party link. -/
def singleCPre : Program S.SingleCore :=
  parallel (singleCPreCat S) (prepLink S.st0.boundary)

theorem singleCPre_clifford : IsClifford (singleCPre S) :=
  clifford_parallel _ _
    (familyProgram_clifford _ _ fun i => siteUBell_clifford (S.k0 i))
    (prepLink_clifford S.st0.boundary_clifford)

/-- Prepared Singleton Block resource ket on `S.SingleCore`. -/
def singlePrepKet : Ket S.SingleCore :=
  run (singleCPre S) (tensor (parallelChoiState S.arity0) (Relay.vacuum (Y ⊕ (Y ⊕ Y))))

/-- Scatter map copying logical wire `Y[S.var0 i r]` into catalyst port `S.embSPortIn i r`. -/
def singleScatterSrc : S.SingleCore → Option Y
  | .inl ⟨i, .inl (.inl r)⟩ => some (S.var0 i r)
  | _ => none

/-- Parallel `allHLayer` on every `S.embSPortOut i r` inside `ParallelChoi S.arity0`. -/
def singlePortOutHCat : Program (ParallelChoi S.arity0) :=
  familyProgram (fun i : S.I0 => ChoiBits (S.arity0 i)) (fun i => sitePortOutH (S.k0 i))

/-- Lifted `PortOut` Hadamard layer on `Y ⊕ S.SingleCore`. -/
def singlePortOutH : Program (Y ⊕ S.SingleCore) :=
  parallel ([] : Program Y) (parallel (singlePortOutHCat S) ([] : Program (Y ⊕ (Y ⊕ Y))))

/-- Equivalence separating the 3-party link register `((data ⊕ InPort) ⊕ (InPre ⊕ InPost))`
from the catalyst register `ParallelChoi S.arity0`. -/
def singleLinkCatEquiv :
    ((Y ⊕ Y) ⊕ (Y ⊕ Y)) ⊕ ParallelChoi S.arity0 ≃ Y ⊕ S.SingleCore where
  toFun
    | .inl (.inl (.inl y)) => .inl y
    | .inl (.inl (.inr y)) => .inr (.inr (.inl y))
    | .inl (.inr (.inl y)) => .inr (.inr (.inr (.inl y)))
    | .inl (.inr (.inr y)) => .inr (.inr (.inr (.inr y)))
    | .inr c => .inr (.inl c)
  invFun
    | .inl y => .inl (.inl (.inl y))
    | .inr (.inl c) => .inr c
    | .inr (.inr (.inl y)) => .inl (.inl (.inr y))
    | .inr (.inr (.inr (.inl y))) => .inl (.inr (.inl y))
    | .inr (.inr (.inr (.inr y))) => .inl (.inr (.inr y))
  left_inv := by rintro (((y | y) | (y | y)) | c) <;> rfl
  right_inv := by rintro (y | (c | (y | (y | y)))) <;> rfl

/-- Bell measurement on `(Y, S.embSInPort)` lifted into `Y ⊕ S.SingleCore` (disjoint from `embSInPost`). -/
def singleBellMeasure : Program (Y ⊕ S.SingleCore) :=
  liftProgram (singleLinkCatEquiv S) (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y)))

/-- Before-Clifford `singleBefore S` on `Y ⊕ S.SingleCore`:
1. `Scatter`: `CNOT(Y[S.var0 i r] → S.embSPortIn i r)`,
2. `allHLayer` on every `S.embSPortOut i r`,
3. `bellMeasure Y` on `(Y, S.embSInPort)`. -/
def singleBefore : Program (Y ⊕ S.SingleCore) :=
  [Scatter.layer (singleScatterSrc S)] ++ singlePortOutH S ++ singleBellMeasure S

theorem singleBefore_clifford : IsClifford (singleBefore S) := by
  have h1 : IsClifford [Scatter.layer (singleScatterSrc S)] := scatter_clifford _
  have h2 : IsClifford (singlePortOutH S) :=
    clifford_parallel _ _ (by simp [IsClifford])
      (clifford_parallel _ _
        (familyProgram_clifford _ _ fun i => sitePortOutH_clifford (S.k0 i))
        (by simp [IsClifford]))
  have h3 : IsClifford (singleBellMeasure S) :=
    liftProgram_clifford _ (clifford_parallel _ _ bellMeasure_clifford (by simp [IsClifford]))
  exact clifford_append (clifford_append h1 h2) h3

/-- Catalyst part of the Singleton Block boundary Clifford (`cKappa` on every site row). -/
def singleBoundaryCat : Program (ParallelChoi S.arity0) :=
  familyProgram (fun i : S.I0 => ChoiBits (S.arity0 i)) (fun i => siteCKappa (S.k0 i))

/-- Link part of the Singleton Block boundary Clifford (`allHLayer Y` on `InPre` only). -/
def singleBoundaryLink (Y : Type) [Fintype Y] [DecidableEq Y] : Program (Y ⊕ (Y ⊕ Y)) :=
  parallel ([] : Program Y) (parallel [allHLayer Y] ([] : Program Y))

/-- Core boundary Clifford on `S.SingleCore`. -/
def singleBoundaryCore : Program S.SingleCore :=
  parallel (singleBoundaryCat S) (singleBoundaryLink Y)

/-- Lifted boundary Clifford on `Y ⊕ S.SingleCore` (identity on `Y`). -/
def singleBoundary : Program (Y ⊕ S.SingleCore) :=
  parallel ([] : Program Y) (singleBoundaryCore S)

theorem singleBoundaryCore_clifford : IsClifford (singleBoundaryCore S) :=
  clifford_parallel _ _
    (familyProgram_clifford _ _ fun i => siteCKappa_clifford (S.k0 i))
    (clifford_parallel _ _ (by simp [IsClifford])
      (clifford_parallel _ _ allHLayer_clifford (by simp [IsClifford])))

theorem singleBoundary_clifford : IsClifford (singleBoundary S) :=
  clifford_parallel _ _ (by simp [IsClifford]) (singleBoundaryCore_clifford S)

/-- Explicit `PauliTable` for `singleBoundaryCore S`. -/
def singleBoundaryCoreTable : PauliTable S.SingleCore (singleBoundaryCore S) :=
  (familyProgram_pauliTable (fun i : S.I0 => siteCKappaPauliTable (S.k0 i))).parallel
    ((PauliTable.nil Y).parallel ((PauliTable.allH Y).parallel (PauliTable.nil Y)))

/-- Explicit `PauliTable` for `singleBoundary S`. -/
def singleBoundaryTable : PauliTable (Y ⊕ S.SingleCore) (singleBoundary S) :=
  (PauliTable.nil Y).parallel (singleBoundaryCoreTable S)

theorem singleBoundaryCoreTable_fixedOn_portIn (i : S.I0) (r : Fin (S.k0 i + 1)) :
    FixedOn (singleBoundaryCoreTable S) (S.embSPortIn i r) :=
  parallel_fixedOn_inl
    (familyProgram_pauliTable_fixedOn (fun j : S.I0 => siteCKappaPauliTable (S.k0 j))
      (siteCKappaPauliTable_fixedOn_portIn (S.k0 i) r))

theorem singleBoundaryCoreTable_fixedOn_portOut (i : S.I0) (r : Fin (S.k0 i + 1)) :
    FixedOn (singleBoundaryCoreTable S) (S.embSPortOut i r) :=
  parallel_fixedOn_inl
    (familyProgram_pauliTable_fixedOn (fun j : S.I0 => siteCKappaPauliTable (S.k0 j))
      (siteCKappaPauliTable_fixedOn_portOut (S.k0 i) r))

theorem singleBoundaryCoreTable_fixedOn_inPort (y : Y) :
    FixedOn (singleBoundaryCoreTable S) (S.embSInPort y) :=
  parallel_fixedOn_inr (parallel_fixedOn_inl (nil_fixedOn Y y))

theorem singleBoundaryCoreTable_fixedOn_inPost (y : Y) :
    FixedOn (singleBoundaryCoreTable S) (S.embSInPost y) :=
  parallel_fixedOn_inr (parallel_fixedOn_inr (parallel_fixedOn_inr (nil_fixedOn Y y)))

theorem singleBoundaryTable_fixedOn_inl (y : Y) :
    FixedOn (singleBoundaryTable S) (.inl y) :=
  parallel_fixedOn_inl (nil_fixedOn Y y)

end Circuits

/-! ## 3. Output-wire split, independence lemmas, and bank evaluation -/

section Independence

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- All non-output wires of `S.SingleCore`: catalysts, `InPort`, and `InPre`. -/
abbrev SingleRest : Type := ParallelChoi S.arity0 ⊕ (Y ⊕ Y)

/-- Split `S.SingleCore` into non-output wires `SingleRest S` and output register `Y` (`embSInPost`). -/
def singleCoreSplit : SingleRest S ⊕ Y ≃ S.SingleCore where
  toFun
    | .inl (.inl c) => .inl c
    | .inl (.inr (.inl y)) => .inr (.inl y)
    | .inl (.inr (.inr y)) => .inr (.inr (.inl y))
    | .inr y => .inr (.inr (.inr y))
  invFun
    | .inl c => .inl (.inl c)
    | .inr (.inl y) => .inl (.inr (.inl y))
    | .inr (.inr (.inl y)) => .inl (.inr (.inr y))
    | .inr (.inr (.inr y)) => .inr y
  left_inv := by rintro ((c | (y | y)) | y) <;> rfl
  right_inv := by rintro (c | (y | (y | y))) <;> rfl

theorem eval_zCatS_indep {c₁ c₂ : S.SingleCore → Bool}
    (h : ∀ r : SingleRest S, c₁ (singleCoreSplit S (.inl r)) = c₂ (singleCoreSplit S (.inl r)))
    (y : Y) :
    Bank.eval (S.zCatS y) c₁ = Bank.eval (S.zCatS y) c₂ := by
  apply bank_eval_congr_support
  intro m hm w hw
  obtain ⟨i, row, u, rfl⟩ := S.zCatS_support y hm hw
  exact h (.inl ⟨i, .inr (row, posOfFin u)⟩)

theorem eval_singleDeltaA_indep {c₁ c₂ : S.SingleCore → Bool}
    (h : ∀ r : SingleRest S, c₁ (singleCoreSplit S (.inl r)) = c₂ (singleCoreSplit S (.inl r)))
    (y : Y) :
    Bank.eval (S.singleDeltaA y) c₁ = Bank.eval (S.singleDeltaA y) c₂ := by
  apply bank_eval_congr_support
  intro m hm w hw
  rcases List.mem_append.mp hm with h1 | h2
  · obtain ⟨z, rfl⟩ := S.singleDeltaA_port_support y h1 hw
    exact h (.inr (.inl z))
  · rcases S.singleDeltaA_act_support y h2 hw with ⟨i, row, u, rfl⟩ | ⟨z, rfl⟩
    · exact h (.inl ⟨i, .inr (row, posOfFin u)⟩)
    · exact h (.inr (.inr z))

theorem eval_singleDeltaB_indep {c₁ c₂ : S.SingleCore → Bool}
    (h : ∀ r : SingleRest S, c₁ (singleCoreSplit S (.inl r)) = c₂ (singleCoreSplit S (.inl r)))
    (y : Y) :
    Bank.eval (S.singleDeltaB y) c₁ = Bank.eval (S.singleDeltaB y) c₂ := by
  apply bank_eval_congr_support
  intro m hm w hw
  rcases List.mem_append.mp hm with h1 | h2
  · obtain ⟨z, rfl⟩ := S.singleDeltaB_port_support y h1 hw
    exact h (.inr (.inl z))
  · rcases S.singleDeltaB_act_support y h2 hw with ⟨i, row, u, rfl⟩ | ⟨z, rfl⟩
    · exact h (.inl ⟨i, .inr (row, posOfFin u)⟩)
    · exact h (.inr (.inr z))

/-- PortOut parity accumulated onto each wire `w : Y` from all sites `i : S.I0`. -/
def singleDOut (c : S.SingleCore → Bool) (w : Y) : Bool :=
  (Finset.univ : Finset ((i : S.I0) × Fin (S.k0 i + 1))).toList.foldr
    (fun ir acc => xor (if S.var0 ir.1 ir.2 = w then c (S.embSPortOut ir.1 ir.2) else false) acc)
    false

theorem singleDOut_indep {c₁ c₂ : S.SingleCore → Bool}
    (h : ∀ r : SingleRest S, c₁ (singleCoreSplit S (.inl r)) = c₂ (singleCoreSplit S (.inl r)))
    (w : Y) :
    singleDOut S c₁ w = singleDOut S c₂ w := by
  unfold singleDOut
  congr 1
  funext ir acc
  have heq : c₁ (S.embSPortOut ir.1 ir.2) = c₂ (S.embSPortOut ir.1 ir.2) :=
    h (.inl ⟨ir.1, .inl (.inr ir.2)⟩)
  rw [heq]

/-- Evaluating `S.singleBankPoly` with arbitrary ambient `aInPoly`/`bInPoly` agrees with
evaluating the local constant-frame bank on `(u ∘ yInEmb, u ∘ inEmb)`. -/
theorem eval_singleBankPoly_eq {W_amb : Type}
    (inEmb : S.SingleCore → W_amb) (yInEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb) (aIn bIn : Y → Bool) (u : W_amb → Bool)
    (ha : ∀ y, Bank.eval (aInPoly y) u = aIn y)
    (hb : ∀ y, Bank.eval (bInPoly y) u = bIn y) :
    Bank.eval (S.singleBankPoly inEmb yInEmb aInPoly bInPoly) u =
      Bank.eval (S.singleBankPoly Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (Sum.elim (u ∘ yInEmb) (u ∘ inEmb)) := by
  unfold SingleBlock.singleBankPoly SingleBlock.singleBankTerm1 SingleBlock.singleBankTerm2
    SingleBlock.singleH1 SingleBlock.singleBCancel
  simp only [Bank.eval_add, eval_sum_map, eval_polyMul, eval_polyMaskParity, eval_polyXor,
    eval_polyQA, Bank.eval_lit, eval_polyConst, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  congr 1
  · congr 1
    funext im acc
    simp only [ha]
  · congr 1
    funext w acc
    congr 1
    congr 1
    rw [hb w]
    congr 1
    congr 1
    funext ir acc'
    split_ifs <;> simp [Bank.eval, Bank.lit]

/-- Explicit phase factorization of the constant-frame `singleBankPoly` into
the per-site catalyst diagonal `siteDiagPhase` and the `InPre` cancellation character. -/
private theorem eval_singleBankPoly_const_phase (aIn bIn : Y → Bool)
    (y' : Y → Bool) (c' : S.SingleCore → Bool) :
    Slots.phase (Bank.eval (S.singleBankPoly Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
      (Sum.elim y' c')) =
      (∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
        ((fun w => c' (.inl ⟨i, w⟩)) ∘ (physEquiv (S.k0 i)).symm)) *
      Slots.phase (bitDot
        (fun w => xor (xor (bIn w) (y' w)) (singleDOut S c' w))
        (fun w => c' (S.embSInPre w))) := by
  unfold SingleBlock.singleBankPoly SingleBlock.singleBankTerm1 SingleBlock.singleBankTerm2
    SingleBlock.singleH1 SingleBlock.singleBCancel
  rw [Bank.eval_add, phase_xor]
  congr 1
  · rw [eval_sum_map, phase_foldr_xor, Finset.prod_map_toList, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    unfold siteDiagPhase
    apply Finset.prod_congr rfl
    intro m _
    simp only [eval_polyMul, eval_polyMaskParity, eval_polyXor, eval_polyQA,
      Bank.eval_lit, eval_polyConst, Sum.elim_inr]
    have hctrl :
        (SignResource.controlWord (S.k0 i + 1)
            (fun r => xor (c' (S.embSPortIn i r)) (aIn (S.var0 i r))) false false m.val).2 =
          (SignResource.controlWord (S.k0 i + 1)
            (flipWord (fun j => ((fun w => c' (.inl ⟨i, w⟩)) ∘ (physEquiv (S.k0 i)).symm)
              (.inl (.inl j))) (fun r => aIn (S.var0 i r))) false false m.val).2 := rfl
    have hq :
        qA (S.k0 i + 1) (TrackC2.rowOdd m) (fun u => c' (S.embSCat i m u)) =
          qA (S.k0 i + 1) (UnswitchedBridge.rowOdd (S.k0 i) m)
            (fun u => ((fun w => c' (.inl ⟨i, w⟩)) ∘ (physEquiv (S.k0 i)).symm) (.inr (m, u))) := rfl
    rw [hctrl, hq]
    cases (SignResource.controlWord (S.k0 i + 1)
        (flipWord (fun j => ((fun w => c' (.inl ⟨i, w⟩)) ∘ (physEquiv (S.k0 i)).symm)
          (.inl (.inl j))) (fun r => aIn (S.var0 i r))) false false m.val).2 <;>
      simp [Slots.phase]
  · rw [eval_sum_map, bitDot, phase_foldr_xor, phase_foldr_xor]
    congr 1
    apply List.map_congr_left
    intro w _
    simp only [eval_polyMul, Bank.eval_add, eval_polyConst, Bank.eval_lit, eval_sum_map,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    congr 1
    congr 1
    unfold singleDOut
    congr 1
    funext ir acc
    split_ifs <;> simp [Bank.eval, Bank.lit]

theorem eval_singleBankPoly_indep {W_amb : Type}
    (inEmb : S.SingleCore → W_amb) (yInEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) {u₁ u₂ : W_amb → Bool}
    (hrest : ∀ r : SingleRest S,
      u₁ (inEmb (singleCoreSplit S (.inl r))) = u₂ (inEmb (singleCoreSplit S (.inl r))))
    (hy : ∀ y : Y, u₁ (yInEmb y) = u₂ (yInEmb y))
    (ha : ∀ y : Y, Bank.eval (aIn y) u₁ = Bank.eval (aIn y) u₂)
    (hb : ∀ y : Y, Bank.eval (bIn y) u₁ = Bank.eval (bIn y) u₂) :
    Bank.eval (S.singleBankPoly inEmb yInEmb aIn bIn) u₁ =
      Bank.eval (S.singleBankPoly inEmb yInEmb aIn bIn) u₂ := by
  let aVal : Y → Bool := fun y => Bank.eval (aIn y) u₁
  let bVal : Y → Bool := fun y => Bank.eval (bIn y) u₁
  rw [eval_singleBankPoly_eq S inEmb yInEmb aIn bIn aVal bVal u₁ (fun _ => rfl) (fun _ => rfl),
    eval_singleBankPoly_eq S inEmb yInEmb aIn bIn aVal bVal u₂
      (fun y => (ha y).symm) (fun y => (hb y).symm)]
  apply phase_inj
  rw [eval_singleBankPoly_const_phase, eval_singleBankPoly_const_phase]
  have hy_eq : u₁ ∘ yInEmb = u₂ ∘ yInEmb := funext hy
  have hd_eq : singleDOut S (u₁ ∘ inEmb) = singleDOut S (u₂ ∘ inEmb) :=
    funext fun w => singleDOut_indep S (fun r => hrest r) w
  have hpre_eq : (fun w => (u₁ ∘ inEmb) (S.embSInPre w)) = (fun w => (u₂ ∘ inEmb) (S.embSInPre w)) :=
    funext fun w => hrest (.inr (.inr w))
  have hcat_eq : ∀ i : S.I0,
      (fun w => (u₁ ∘ inEmb) (.inl ⟨i, w⟩)) = (fun w => (u₂ ∘ inEmb) (.inl ⟨i, w⟩)) :=
    fun i => funext fun w => hrest (.inl ⟨i, w⟩)
  simp only [hy_eq, hd_eq, hpre_eq, hcat_eq]

end Independence

/-! ## 4. Product phase identities across all sites `i : S.I0` -/

section PhaseIdentities

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

private theorem prod_monomials_eq_eval_p0 (x : Y → Bool) :
    (∏ i : S.I0, Slots.phase ((List.ofFn fun r : Fin (S.k0 i + 1) => x (S.var0 i r)).all id)) =
      Slots.phase (Bank.eval S.p0 x) := by
  have hsite (i : S.I0) :
      (List.ofFn fun r : Fin (S.k0 i + 1) => x (S.var0 i r)).all id = (S.p0[i]).all x := by
    have hlist : (List.ofFn fun r : Fin (S.k0 i + 1) => x (S.var0 i r)) = (S.p0[i]).map x := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, ← S.arity0_eq i]; rfl
      · intro n h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, SingleBlock.var0]
    rw [hlist, List.all_map]
    rfl
  simp_rw [hsite]
  have heval : Slots.phase (Bank.eval S.p0 x) = (S.p0.map fun m => Slots.phase (m.all x)).prod := by
    unfold Bank.eval
    exact phase_foldr_xor S.p0 (fun m => m.all x)
  rw [heval]
  have hmap : S.p0.map (fun m => Slots.phase (m.all x)) =
      (List.finRange S.p0.length).map (fun i : S.I0 => Slots.phase ((S.p0[i]).all x)) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp
  rw [hmap, nodup_map_prod_eq_finset_prod _ (List.nodup_finRange _)]
  congr 1
  ext i
  simp

private theorem prod_wordLiveReadSign_eq_charY_zCatS (c : S.SingleCore → Bool) (x : Y → Bool) :
    (∏ i : S.I0,
        wordLiveReadSign (S.k0 i) (fun r => x (S.var0 i r))
          (fun m => q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u)))) =
      charY (fun y => Bank.eval (S.zCatS y) c) x := by
  have hrow (i : S.I0) (m : Rows (S.k0 i)) :
      (if (SignResource.controlWord (S.k0 i + 1) (fun r => x (S.var0 i r)) false false m.val).2
        then Slots.phase (q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u))) else 1) =
        ∏ r : Fin (S.k0 i + 1),
          if r ∈ SiteCompiler.maskPositions (S.k0 i + 1) m.val then
            Slots.phase (q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u)) && x (S.var0 i r))
          else 1 := by
    have hnd : (SiteCompiler.maskPositions (S.k0 i + 1) m.val).Nodup :=
      (List.nodup_finRange (S.k0 i + 1)).sublist (SiteCompiler.mask_sublist (S.k0 i + 1) m.val)
    cases hq : q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u))
    · simp [Slots.phase]
    · simp only [Bool.true_and]
      have hite :
          (if (SignResource.controlWord (S.k0 i + 1) (fun r => x (S.var0 i r)) false false m.val).2 = true
            then Slots.phase true else 1) =
            Slots.phase (SignResource.controlWord (S.k0 i + 1) (fun r => x (S.var0 i r)) false false m.val).2 := by
        cases (SignResource.controlWord (S.k0 i + 1) (fun r => x (S.var0 i r)) false false m.val).2 <;>
          simp [Slots.phase]
      rw [hite, controlWord_snd_eq_maskPositions, phase_foldr_xor,
        nodup_map_prod_eq_finset_prod _ hnd]
      rw [← Finset.prod_filter]
      apply Finset.prod_congr
      · ext r; simp
      · intro r _; rfl
  have hlhs :
      (∏ i : S.I0,
          wordLiveReadSign (S.k0 i) (fun r => x (S.var0 i r))
            (fun m => q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u)))) =
        ∏ imr : (i : S.I0) × Rows (S.k0 i) × Fin (S.k0 i + 1),
          if imr.2.2 ∈ SiteCompiler.maskPositions (S.k0 imr.1 + 1) imr.2.1.val then
            Slots.phase (q0 (S.k0 imr.1 + 1) (fun u => c (S.embSCat imr.1 imr.2.1 u)) &&
              x (S.var0 imr.1 imr.2.2))
          else 1 := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_prod_type]
    unfold wordLiveReadSign
    apply Finset.prod_congr rfl
    intro m _
    exact hrow i m
  have hrhs :
      charY (fun y => Bank.eval (S.zCatS y) c) x =
        ∏ y : Y, ∏ imr : (i : S.I0) × Rows (S.k0 i) × Fin (S.k0 i + 1),
          if S.var0 imr.1 imr.2.2 = y ∧
              imr.2.2 ∈ SiteCompiler.maskPositions (S.k0 imr.1 + 1) imr.2.1.val then
            Slots.phase (q0 (S.k0 imr.1 + 1) (fun u => c (S.embSCat imr.1 imr.2.1 u)) && x y)
          else 1 := by
    unfold charY
    apply Finset.prod_congr rfl
    intro y _
    cases hxy : x y
    · simp [Slots.phase]
    · simp only [Bool.and_true]
      unfold SingleBlock.zCatS
      rw [eval_sum_map, phase_foldr_xor, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro imr _
      split_ifs
      · simp only [eval_polyQ0, Bank.eval_lit]
      · simp [Bank.eval, Slots.phase]
  rw [hlhs, hrhs, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro imr _
  rw [Finset.prod_eq_single (S.var0 imr.1 imr.2.2)]
  · simp
  · intro y _ hy
    have hne : S.var0 imr.1 imr.2.2 ≠ y := Ne.symm hy
    simp [hne]
  · simp

private theorem prod_charY_portOut_eq_charY_dOut (c : S.SingleCore → Bool) (x : Y → Bool) :
    (∏ i : S.I0, charY (fun r => c (S.embSPortOut i r)) (fun r => x (S.var0 i r))) =
      charY (singleDOut S c) x := by
  have hlhs :
      (∏ i : S.I0, charY (fun r => c (S.embSPortOut i r)) (fun r => x (S.var0 i r))) =
        ∏ ir : (i : S.I0) × Fin (S.k0 i + 1),
          Slots.phase (c (S.embSPortOut ir.1 ir.2) && x (S.var0 ir.1 ir.2)) := by
    rw [Fintype.prod_sigma]
    rfl
  have hrhs :
      charY (singleDOut S c) x =
        ∏ w : Y, ∏ ir : (i : S.I0) × Fin (S.k0 i + 1),
          if S.var0 ir.1 ir.2 = w then
            Slots.phase (c (S.embSPortOut ir.1 ir.2) && x w)
          else 1 := by
    unfold charY
    apply Finset.prod_congr rfl
    intro w _
    cases hxw : x w
    · simp [Slots.phase]
    · simp only [Bool.and_true]
      unfold singleDOut
      rw [phase_foldr_xor, Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro ir _
      split_ifs <;> simp [Slots.phase]
  rw [hlhs, hrhs, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro ir _
  rw [Finset.prod_eq_single (S.var0 ir.1 ir.2)]
  · simp
  · intro w _ hw
    have hne : S.var0 ir.1 ir.2 ≠ w := Ne.symm hw
    simp [hne]
  · simp

end PhaseIdentities

/-! ## 5. Exact Singleton Block contraction (`singleScalar`, `singleBlock_contract`) -/

section Contraction

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Explicit `(ψ, y_out)`-independent scalar factor of a contracted Singleton Block. -/
def singleScalar (aIn bIn β₀ : Y → Bool) (r : SingleRest S → Bool) : ℂ :=
  let c₀ : S.SingleCore → Bool := Sum.elim r (fun _ => false) ∘ (singleCoreSplit S).symm
  let α₀ : Y → Bool := fun y => c₀ (S.embSInPort y)
  let e₀ : Y → Bool := fun y => c₀ (S.embSInPre y)
  let dOut : Y → Bool := singleDOut S c₀
  let zCat : Y → Bool := fun y => Bank.eval (S.zCatS y) c₀
  (∏ i : S.I0,
      siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
        (fun j => c₀ (S.embSPortIn i j))
        (fun j => c₀ (S.embSPortOut i j))
        (fun _ _ => false)
        (fun m u => c₀ (S.embSCat i m u))) *
    Slots.phase S.c0 *
    (charY dOut aIn * charY zCat aIn) *
    (Slots.scale ^ (3 * Fintype.card Y) * charY β₀ α₀) *
    charY (fun w => xor (xor (bIn w) (dOut w)) (zCat w)) α₀ *
    Slots.phase (signFn S.st0.table.A S.st0.table.B S.st0.table.U S.st0.table.V
      S.st0.table.sZ S.st0.table.sX
      (fun w => xor (aIn w) (α₀ w)) (fun w => xor (zCat w) (e₀ w)))

private theorem singlePrepKet_eq :
    singlePrepKet S =
      tensor
        (familyKet (fun i : S.I0 => ChoiBits (S.arity0 i))
          (fun i => run (siteUBell (S.k0 i)) (Factory.siteState (codedFactoryAmplitude (S.k0 i)))))
        (run (prepLink S.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))) := by
  unfold singlePrepKet singleCPre singleCPreCat
  rw [parallel_run]
  congr 1
  have hstate : parallelChoiState S.arity0 =
      familyKet (fun i : S.I0 => ChoiBits (S.arity0 i))
        (fun i => Factory.siteState (codedFactoryAmplitude (S.k0 i))) := rfl
  rw [hstate, familyProgram_run_ket]

/-- Contraction of a single computational-basis input `tensor (basis z) (singlePrepKet S)`
through `singleBefore`, `singleBankPoly`, and `singleBoundary`. -/
private theorem single_basis_contract (aIn bIn z β₀ : Y → Bool) (c : S.SingleCore → Bool) :
    let x : Y → Bool := fun y => xor (z y) (aIn y)
    let α₀ : Y → Bool := fun y => c (S.embSInPort y)
    let e₀ : Y → Bool := fun y => c (S.embSInPre y)
    let y_out : Y → Bool := fun y => c (S.embSInPost y)
    let dOut : Y → Bool := singleDOut S c
    let bank := S.singleBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    let linkInit := relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
      (tensor (basis z) (run (prepLink S.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))
    let linkAfterBell := run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))) linkInit
    let linkAfterDiag := diagOnPre (fun q => bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOut w)) q)
      linkAfterBell
    let linkAfterErase := run (parallel ([] : Program (Y ⊕ Y))
      (parallel [allHLayer Y] ([] : Program Y))) linkAfterDiag
    run (singleBoundary S)
        (NativeBank.action bank
          (run (singleBefore S) (tensor (basis z) (singlePrepKet S))))
        (Sum.elim β₀ c) =
      ((∏ i : S.I0,
          siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
            (fun j => c (S.embSPortIn i j))
            (fun j => c (S.embSPortOut i j))
            (fun _ _ => false)
            (fun m u => c (S.embSCat i m u))) *
        Slots.phase S.c0 *
        Slots.phase (Bank.eval S.st0.bank x) *
        charY (fun y => Bank.eval (S.zCatS y) c) x *
        charY dOut x) *
      linkAfterErase (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_out)) := by
  intro x α₀ e₀ y_out dOut bank linkInit linkAfterBell linkAfterDiag linkAfterErase
  let linkKet : Ket (Y ⊕ (Y ⊕ Y)) := run (prepLink S.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))
  let siteShifted (i : S.I0) : Ket (ChoiBits (S.arity0 i)) :=
    relabel (physEquiv (S.k0 i)).symm
      (sitePortInShift (S.k0 i) (flipWord (fun j => x (S.var0 i j)) (fun j => aIn (S.var0 i j)))
        (relabel (physEquiv (S.k0 i))
          (run (siteUBell (S.k0 i)) (Factory.siteState (codedFactoryAmplitude (S.k0 i))))))
  let siteAfterPortOut (i : S.I0) : Ket (ChoiBits (S.arity0 i)) :=
    run (sitePortOutH (S.k0 i)) (siteShifted i)
  let catAfterPortOut : Ket (ParallelChoi S.arity0) :=
    familyKet (fun i : S.I0 => ChoiBits (S.arity0 i)) siteAfterPortOut
  -- Step 1: Scatter action on `tensor (basis z) (singlePrepKet S)`
  have hscatter :
      run [Scatter.layer (singleScatterSrc S)] (tensor (basis z) (singlePrepKet S)) =
        tensor (basis z)
          (tensor (familyKet (fun i : S.I0 => ChoiBits (S.arity0 i)) siteShifted) linkKet) := by
    funext v
    rw [run_singleton, Scatter.layer_act, singlePrepKet_eq]
    simp only [tensor, Scatter.copyWord, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases hv : v ∘ Sum.inl = z
    · rw [hv]
      simp only [basis, ite_true, one_mul]
      congr 1
      · unfold familyKet
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [siteShifted, relabel, sitePortInShift, Function.comp_apply]
        congr 1
        funext w
        rcases w with (r | r) | ⟨m, p⟩
        · have hflip : xor (x (S.var0 i r)) (aIn (S.var0 i r)) = z (S.var0 i r) := by
            dsimp only [x]
            cases z (S.var0 i r) <;> cases aIn (S.var0 i r) <;> rfl
          change xor (v (.inr (.inl ⟨i, .inl (.inl r)⟩))) (z (S.var0 i r)) =
            xor (v (.inr (.inl ⟨i, .inl (.inl r)⟩))) (xor (x (S.var0 i r)) (aIn (S.var0 i r)))
          rw [hflip]
        · change xor (v (.inr (.inl ⟨i, .inl (.inr r)⟩))) false = v (.inr (.inl ⟨i, .inl (.inr r)⟩))
          exact Bool.xor_false _
        · simp only [singleScatterSrc, Option.map_none, Option.getD_none, Bool.xor_false,
            physEquiv, catEquiv, Sum.elim_inr, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
            Sum.map_inr, Prod.map_apply, Equiv.refl_apply, Function.comp_apply]
          exact congrArg (fun q => v (.inr (.inl ⟨i, .inr (m, q)⟩)))
            (Equiv.symm_apply_apply (rowFinEquiv (S.k0 i)) p).symm
      · congr 1
        funext u
        rcases u with y | (y | y) <;> simp [singleScatterSrc]
    · simp [basis, hv]
  -- Step 2: PortOutH action
  have hportOut :
      run (singlePortOutH S)
          (run [Scatter.layer (singleScatterSrc S)] (tensor (basis z) (singlePrepKet S))) =
        tensor (basis z) (tensor catAfterPortOut linkKet) := by
    rw [hscatter]
    unfold singlePortOutH singlePortOutHCat
    rw [parallel_run, run_nil, parallel_run, run_nil, familyProgram_run_ket]
  -- Step 3: Re-associate via `singleLinkCatEquiv S` and run `singleBellMeasure S`
  have hreassoc :
      tensor (basis z) (tensor catAfterPortOut linkKet) =
        relabel (singleLinkCatEquiv S) (tensor linkInit catAfterPortOut) := by
    funext v
    simp only [tensor, relabel, linkInit]
    have hlink : ((v ∘ singleLinkCatEquiv S) ∘ Sum.inl) ∘ (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm =
        Sum.elim (v ∘ Sum.inl) ((v ∘ Sum.inr) ∘ Sum.inr) := by
      funext w
      rcases w with y | (y | (y | y)) <;> rfl
    have hcat : (v ∘ singleLinkCatEquiv S) ∘ Sum.inr = (v ∘ Sum.inr) ∘ Sum.inl := rfl
    rw [hlink, hcat]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  have hbefore :
      run (singleBefore S) (tensor (basis z) (singlePrepKet S)) =
        relabel (singleLinkCatEquiv S) (tensor linkAfterBell catAfterPortOut) := by
    unfold singleBefore
    rw [run_append, run_append, hportOut, hreassoc, singleBellMeasure, liftProgram_run_tensor]
  -- Step 4: Apply `NativeBank.action bank` and `singleBoundary S`, factorizing Cat and Link
  rw [hbefore]
  unfold singleBoundary
  rw [run_parallel_right_eval]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  unfold singleBoundaryCore
  rw [parallel_split_run, run_parallel_left_eval]
  let cCat : ParallelChoi S.arity0 → Bool := c ∘ Sum.inl
  let cLink : Y ⊕ (Y ⊕ Y) → Bool := c ∘ Sum.inr
  have hcLink_eq : cLink = Sum.elim α₀ (Sum.elim e₀ y_out) := by
    funext u; rcases u with w | (w | w) <;> rfl
  let linkEval (d : Y → Bool) : ℂ :=
    run (singleBoundaryLink Y)
      (fun l => Slots.phase (bitDot (fun w => xor (xor (bIn w) (β₀ w)) (d w))
        (fun w => l (.inr (.inl w)))) *
        linkAfterBell (Sum.elim (Sum.elim β₀ (l ∘ Sum.inl)) (l ∘ Sum.inr)))
      cLink
  have hslice_eq :
      Spectator.slice
          (run (parallel ([] : Program (ParallelChoi S.arity0)) (singleBoundaryLink Y))
            (Spectator.rightSlice
              (NativeBank.action bank (relabel (singleLinkCatEquiv S) (tensor linkAfterBell catAfterPortOut)))
              β₀))
          cLink =
        fun u =>
          linkEval (singleDOut S (Sum.elim u cLink)) *
            ((∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
                ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
              catAfterPortOut u) := by
    funext u
    simp only [Spectator.slice, run_parallel_right_eval, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hinner :
        Spectator.rightSlice
            (Spectator.rightSlice
              (NativeBank.action bank (relabel (singleLinkCatEquiv S) (tensor linkAfterBell catAfterPortOut)))
              β₀) u =
          ((∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
              ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) * catAfterPortOut u) •
            (fun l => Slots.phase (bitDot
              (fun w => xor (xor (bIn w) (β₀ w)) (singleDOut S (Sum.elim u cLink) w))
              (fun w => l (.inr (.inl w)))) *
              linkAfterBell (Sum.elim (Sum.elim β₀ (l ∘ Sum.inl)) (l ∘ Sum.inr))) := by
      funext l
      simp only [Spectator.rightSlice, NativeBank.action, Pi.smul_apply, smul_eq_mul]
      rw [eval_singleBankPoly_const_phase S aIn bIn β₀ (Sum.elim u l)]
      have hd_eq : singleDOut S (Sum.elim u l) = singleDOut S (Sum.elim u cLink) := by
        funext w
        unfold singleDOut
        rfl
      have hrel :
          relabel (singleLinkCatEquiv S) (tensor linkAfterBell catAfterPortOut)
              (Sum.elim β₀ (Sum.elim u l)) =
            linkAfterBell (Sum.elim (Sum.elim β₀ (l ∘ Sum.inl)) (l ∘ Sum.inr)) *
              catAfterPortOut u := by
        simp only [relabel, tensor]
        congr 1
        apply congrArg linkAfterBell
        funext t
        rcases t with (w | w) | (w | w) <;> rfl
      rw [hd_eq, hrel]
      simp only [SingleBlock.embSInPre, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [hinner, ← linearRun_apply, map_smul, linearRun_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hslice_eq]
  -- Pull `linkEval (singleDOut S (Sum.elim u cLink))` out of `singleBoundaryCat S`
  let gLink : ((i : S.I0) → (Fin (S.k0 i + 1) ⊕ Fin (S.k0 i + 1)) → Bool) → ℂ :=
    fun ports =>
      linkEval (fun w =>
        (Finset.univ : Finset ((i : S.I0) × Fin (S.k0 i + 1))).toList.foldr
          (fun ir acc => xor (if S.var0 ir.1 ir.2 = w then ports ir.1 (.inr ir.2) else false) acc)
          false)
  have hpull :
      run (singleBoundaryCat S)
          (fun u =>
            linkEval (singleDOut S (Sum.elim u cLink)) *
              ((∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
                  ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
                catAfterPortOut u))
          cCat =
        linkEval dOut *
          run (singleBoundaryCat S)
            (fun u =>
              (∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
                  ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
                catAfterPortOut u)
            cCat := by
    have hrec : Sum.elim cCat cLink = c := by funext w; cases w <;> rfl
    have h := preservesProj_familyProgram
      (fun i : S.I0 => ChoiBits (S.arity0 i))
      (fun i : S.I0 => (Fin (S.k0 i + 1) ⊕ Fin (S.k0 i + 1)) → Bool)
      (fun i : S.I0 => siteCKappa (S.k0 i))
      (fun i : S.I0 => fun (u : ChoiBits (S.arity0 i) → Bool) => u ∘ Sum.inl)
      (fun i => siteCKappa_preserves_ports (S.k0 i))
      gLink
      (fun u =>
        (∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
            ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
          catAfterPortOut u)
      cCat
    have hEqR : gLink (fun i => (fun w => cCat ⟨i, w⟩) ∘ Sum.inl) = linkEval dOut := by
      change linkEval (singleDOut S (Sum.elim cCat cLink)) = linkEval dOut
      rw [hrec]
    rw [hEqR] at h
    exact h
  rw [hpull]
  -- Identify `linkEval dOut` with `linkAfterErase (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_out))`
  have hlink_eq :
      linkEval dOut = linkAfterErase (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_out)) := by
    dsimp only [linkEval, singleBoundaryLink, linkAfterErase, linkAfterDiag]
    rw [hcLink_eq, run_parallel_right_eval, run_parallel_right_eval]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
  -- Evaluate the catalyst factor site-by-site via `familyProgram_run_ket` + `site_unswitched_contract_auto`
  have hcat_ket :
      (fun u : ParallelChoi S.arity0 → Bool =>
          (∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
              ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
            catAfterPortOut u) =
        familyKet (fun i : S.I0 => ChoiBits (S.arity0 i))
          (fun i u => siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
            (u ∘ (physEquiv (S.k0 i)).symm) * siteAfterPortOut i u) := by
    funext u
    simp only [catAfterPortOut, familyKet, Finset.prod_mul_distrib]
  have hcat_eval :
      run (singleBoundaryCat S)
          (fun u =>
            (∏ i : S.I0, siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
                ((fun w => u ⟨i, w⟩) ∘ (physEquiv (S.k0 i)).symm)) *
              catAfterPortOut u)
          cCat =
        (∏ i : S.I0,
            siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
              (fun j => c (S.embSPortIn i j))
              (fun j => c (S.embSPortOut i j))
              (fun _ _ => false)
              (fun m u => c (S.embSCat i m u))) *
          Slots.phase S.c0 *
          Slots.phase (Bank.eval S.st0.bank x) *
          charY (fun y => Bank.eval (S.zCatS y) c) x *
          charY dOut x := by
    rw [hcat_ket, singleBoundaryCat, familyProgram_run_ket]
    unfold familyKet
    have hsite_eval (i : S.I0) :
        run (siteCKappa (S.k0 i))
            (fun u => siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
              (u ∘ (physEquiv (S.k0 i)).symm) * siteAfterPortOut i u)
            (fun w => cCat ⟨i, w⟩) =
          siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
              (fun j => c (S.embSPortIn i j))
              (fun j => c (S.embSPortOut i j))
              (fun _ _ => false)
              (fun m u => c (S.embSCat i m u)) *
            Slots.phase ((List.ofFn fun r => x (S.var0 i r)).all id) *
            wordLiveReadSign (S.k0 i) (fun r => x (S.var0 i r))
              (fun m => q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u))) *
            charY (fun r => c (S.embSPortOut i r)) (fun r => x (S.var0 i r)) :=
      site_unswitched_contract_auto (S.k0 i) (fun r => x (S.var0 i r))
        (fun r => aIn (S.var0 i r)) (fun w => cCat ⟨i, w⟩)
    have hprod :
        (∏ i : S.I0,
            run (siteCKappa (S.k0 i))
              (fun u => siteDiagPhase (S.k0 i) (fun r => aIn (S.var0 i r))
                (u ∘ (physEquiv (S.k0 i)).symm) * siteAfterPortOut i u)
              (fun w => cCat ⟨i, w⟩)) =
          ∏ i : S.I0,
            (siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
                (fun j => c (S.embSPortIn i j))
                (fun j => c (S.embSPortOut i j))
                (fun _ _ => false)
                (fun m u => c (S.embSCat i m u)) *
              Slots.phase ((List.ofFn fun r => x (S.var0 i r)).all id) *
              wordLiveReadSign (S.k0 i) (fun r => x (S.var0 i r))
                (fun m => q0 (S.k0 i + 1) (fun u => c (S.embSCat i m u))) *
              charY (fun r => c (S.embSPortOut i r)) (fun r => x (S.var0 i r))) :=
      Finset.prod_congr rfl fun i _ => hsite_eval i
    refine hprod.trans ?_
    simp only [Finset.prod_mul_distrib]
    rw [prod_monomials_eq_eval_p0 S x, prod_wordLiveReadSign_eq_charY_zCatS S c x,
      prod_charY_portOut_eq_charY_dOut S c x]
    have hstrip : Slots.phase (Bank.eval S.p0 x) =
        Slots.phase S.c0 * Slots.phase (Bank.eval S.st0.bank x) := by
      have h := eval_polyStripEmpty S.st0.bank x
      change Bank.eval S.st0.bank x = xor S.c0 (Bank.eval S.p0 x) at h
      have hp := congrArg Slots.phase h
      rw [phase_xor] at hp
      calc Slots.phase (Bank.eval S.p0 x)
          = (Slots.phase S.c0 * Slots.phase S.c0) * Slots.phase (Bank.eval S.p0 x) := by
            rw [phase_sq, one_mul]
        _ = Slots.phase S.c0 * (Slots.phase S.c0 * Slots.phase (Bank.eval S.p0 x)) := mul_assoc ..
        _ = Slots.phase S.c0 * Slots.phase (Bank.eval S.st0.bank x) := by rw [← hp]
    rw [hstrip]
    ring
  rw [hlink_eq, hcat_eval, mul_comm]

/-- **Exact Singleton Block contraction theorem**:
for any input ket `ψ` in Pauli frame `(aIn, bIn)` and any measurement outcome `(β₀, r)` on the
non-output wires, the circuit `singleBefore` → `singleBankPoly` → `singleBoundary` produces
`singleScalar S aIn bIn β₀ r` times the outgoing Pauli-framed ket
`CliffordChain.action S.st0.toCliffordStep ψ` on `embSInPost`. -/
theorem singleBlock_contract (ψ : Ket Y) (aIn bIn β₀ : Y → Bool)
    (r : SingleRest S → Bool) (y_out : Y → Bool) :
    let c : S.SingleCore → Bool := Sum.elim r y_out ∘ (singleCoreSplit S).symm
    let bank := S.singleBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    run (singleBoundary S)
        (NativeBank.action bank
          (run (singleBefore S)
            (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S))))
        (Sum.elim β₀ c) =
      singleScalar S aIn bIn β₀ r *
        pauliXZ
          (fun y => xor (lin S.singleN aIn y) (Bank.eval (S.singleDeltaA y) c))
          (fun y => xor (lin S.singleP aIn y) (Bank.eval (S.singleDeltaB y) c))
          (CliffordChain.action S.st0.toCliffordStep ψ)
          y_out := by
  intro c bank
  let c₀ : S.SingleCore → Bool := Sum.elim r (fun _ => false) ∘ (singleCoreSplit S).symm
  have hc_agree : ∀ q : SingleRest S, c (singleCoreSplit S (.inl q)) = c₀ (singleCoreSplit S (.inl q)) := by
    intro q; simp [c, c₀]
  have hα₀ : (fun y => c (S.embSInPort y)) = (fun y => c₀ (S.embSInPort y)) :=
    funext fun y => hc_agree (.inr (.inl y))
  have he₀ : (fun y => c (S.embSInPre y)) = (fun y => c₀ (S.embSInPre y)) :=
    funext fun y => hc_agree (.inr (.inr y))
  have hy_out : (fun y => c (S.embSInPost y)) = y_out := by
    funext y; simp [c, SingleBlock.embSInPost, singleCoreSplit]
  have hdOut_eq : singleDOut S c = singleDOut S c₀ :=
    funext fun w => singleDOut_indep S hc_agree w
  have hzCat_eq : (fun y => Bank.eval (S.zCatS y) c) = (fun y => Bank.eval (S.zCatS y) c₀) :=
    funext fun y => eval_zCatS_indep S hc_agree y
  have hsiteScalar_eq :
      (∏ i : S.I0,
          siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
            (fun j => c (S.embSPortIn i j))
            (fun j => c (S.embSPortOut i j))
            (fun _ _ => false)
            (fun m u => c (S.embSCat i m u))) =
        (∏ i : S.I0,
          siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
            (fun j => c₀ (S.embSPortIn i j))
            (fun j => c₀ (S.embSPortOut i j))
            (fun _ _ => false)
            (fun m u => c₀ (S.embSCat i m u))) := by
    apply Finset.prod_congr rfl
    intro i _
    have h1 : (fun j => c (S.embSPortIn i j)) = (fun j => c₀ (S.embSPortIn i j)) :=
      funext fun j => hc_agree (.inl ⟨i, .inl (.inl j)⟩)
    have h2 : (fun j => c (S.embSPortOut i j)) = (fun j => c₀ (S.embSPortOut i j)) :=
      funext fun j => hc_agree (.inl ⟨i, .inl (.inr j)⟩)
    have h3 : (fun m u => c (S.embSCat i m u)) = (fun m u => c₀ (S.embSCat i m u)) :=
      funext fun m => funext fun u => hc_agree (.inl ⟨i, .inr (m, posOfFin u)⟩)
    rw [h1, h2, h3]
  let α₀ : Y → Bool := fun y => c₀ (S.embSInPort y)
  let e₀ : Y → Bool := fun y => c₀ (S.embSInPre y)
  let dOut : Y → Bool := singleDOut S c₀
  let zCat : Y → Bool := fun y => Bank.eval (S.zCatS y) c₀
  let fCancel : (Y → Bool) → Bool := fun q => bitDot (fun w => xor (xor (bIn w) (β₀ w)) (dOut w)) q
  let linkOp (φ : Ket Y) : Ket ((Y ⊕ Y) ⊕ (Y ⊕ Y)) :=
    run (parallel ([] : Program (Y ⊕ Y)) (parallel [allHLayer Y] ([] : Program Y)))
      (diagOnPre fCancel
        (run (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y)))
          (relabel (Equiv.sumAssoc Y Y (Y ⊕ Y)).symm
            (tensor φ (run (prepLink S.st0.boundary) (Relay.vacuum (Y ⊕ (Y ⊕ Y))))))))
  have hlinkOp_smul (sc : ℂ) (φ : Ket Y) : linkOp (sc • φ) = sc • linkOp φ := by
    dsimp only [linkOp]
    rw [tensor_smul_left, relabel_smul, ← linearRun_apply (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))),
      map_smul, linearRun_apply, diagOnPre_smul, ← linearRun_apply, map_smul, linearRun_apply]
  have hlinkOp_sum (s : Finset (Y → Bool)) (g : (Y → Bool) → Ket Y) :
      linkOp (∑ i ∈ s, g i) = ∑ i ∈ s, linkOp (g i) := by
    dsimp only [linkOp]
    rw [tensor_sum_left, relabel_sum, ← linearRun_apply (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))),
      map_sum, diagOnPre_sum, ← linearRun_apply, map_sum]
    simp only [linearRun_apply]
  let Φ : Ket Y := fun z =>
    pauliXZ aIn bIn ψ z *
      Slots.phase (Bank.eval S.st0.bank (fun y => xor (z y) (aIn y))) *
      charY zCat (fun y => xor (z y) (aIn y)) *
      charY dOut (fun y => xor (z y) (aIn y))
  have hspan := ket_eq_sum_basis (pauliXZ aIn bIn ψ)
  have hLHS :
      run (singleBoundary S)
          (NativeBank.action bank
            (run (singleBefore S)
              (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S))))
          (Sum.elim β₀ c) =
        ((∏ i : S.I0,
            siteScalar (S.k0 i) (fun j => aIn (S.var0 i j))
              (fun j => c₀ (S.embSPortIn i j))
              (fun j => c₀ (S.embSPortOut i j))
              (fun _ _ => false)
              (fun m u => c₀ (S.embSCat i m u))) *
          Slots.phase S.c0) *
        linkOp Φ (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_out)) := by
    conv_lhs =>
      rw [hspan, tensor_sum_left, ← linearRun_apply (singleBefore S), map_sum,
        nativeBank_linear_sum, ← linearRun_apply (singleBoundary S), map_sum]
    simp only [Finset.sum_apply, tensor_smul_left, map_smul, linearRun_apply,
      nativeBank_linear_smul, Pi.smul_apply, smul_eq_mul]
    have hΦ_span := ket_eq_sum_basis Φ
    have hΦ_link : linkOp Φ = ∑ z : Y → Bool, Φ z • linkOp (basis z) := by
      conv_lhs => rw [hΦ_span]
      rw [hlinkOp_sum]
      exact Finset.sum_congr rfl fun z _ => hlinkOp_smul (Φ z) (basis z)
    rw [hΦ_link]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hb := single_basis_contract S aIn bIn z β₀ c
    rw [hsiteScalar_eq, hdOut_eq, hzCat_eq, hα₀, he₀, hy_out] at hb
    rw [hb]
    dsimp only [Φ, linkOp, fCancel]
    ring
  rw [hLHS]
  -- Apply `clifford_hop_exact` to `linkOp Φ`
  have hhop := clifford_hop_exact S.st0.boundary fCancel Φ α₀ β₀ e₀ y_out
  rw [show linkOp Φ (Sum.elim (Sum.elim β₀ α₀) (Sum.elim e₀ y_out)) = _ from hhop]
  -- Express `Φ` as a scalar multiple of `pauliXZ aIn (bIn ⊕ dOut ⊕ zCat) (NativeBank.action S.st0.bank ψ)`
  have hΦ_eq :
      Φ = (charY dOut aIn * charY zCat aIn) •
        pauliXZ aIn (fun w => xor (xor (bIn w) (dOut w)) (zCat w))
          (NativeBank.action S.st0.bank ψ) := by
    funext z
    simp only [Φ, pauliXZ, NativeBank.action, Pi.smul_apply, smul_eq_mul,
      charY_xor_right, charY_xor_left]
    ring
  rw [hΦ_eq, pauliXZ_smul, diagOp_smul, ← linearRun_apply, map_smul, linearRun_apply,
    Pi.smul_apply, smul_eq_mul]
  -- Compose `diagOp fCancel` and the two `pauliXZ` operators, canceling `bIn`, `β₀`, and `dOut`
  have hdiag_pauli (χ : Ket Y) :
      diagOp fCancel χ = pauliXZ (fun _ => false) (fun w => xor (xor (bIn w) (β₀ w)) (dOut w)) χ := by
    funext q
    simp only [diagOp, fCancel, pauliXZ, phase_bitDot, Bool.xor_false]
  rw [pauliXZ_comp, diagOp_smul, ← linearRun_apply, map_smul, linearRun_apply,
    Pi.smul_apply, smul_eq_mul, hdiag_pauli, pauliXZ_comp, charY_zero_right, one_smul]
  have hX_simp :
      (fun y => xor false (xor (α₀ y) (aIn y))) = (fun w => xor (aIn w) (α₀ w)) := by
    funext w; simp [Bool.xor_comm]
  have hZ_simp :
      (fun y => xor (xor (xor (bIn y) (β₀ y)) (dOut y))
        (xor (xor (β₀ y) (e₀ y)) (xor (xor (bIn y) (dOut y)) (zCat y)))) =
      (fun w => xor (zCat w) (e₀ w)) := by
    funext w
    cases bIn w <;> cases β₀ w <;> cases dOut w <;> cases e₀ w <;> cases zCat w <;> rfl
  rw [hX_simp, hZ_simp, S.st0.table.conj]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hα_pt (w : Y) : c (S.embSInPort w) = α₀ w := congrFun hα₀ w
  have he_pt (w : Y) : c (S.embSInPre w) = e₀ w := congrFun he₀ w
  have hz_pt (w : Y) : Bank.eval (S.zCatS w) c = zCat w := congrFun hzCat_eq w
  have hframeA :
      (fun y => xor (lin S.st0.table.U (fun w => xor (aIn w) (α₀ w)) y)
          (lin S.st0.table.A (fun w => xor (zCat w) (e₀ w)) y)) =
        (fun y => xor (lin S.singleN aIn y) (Bank.eval (S.singleDeltaA y) c)) := by
    funext y
    rw [S.eval_single_frame_A aIn c y]
    simp only [hα_pt, he_pt, hz_pt]
  have hframeB :
      (fun y => xor (lin S.st0.table.V (fun w => xor (aIn w) (α₀ w)) y)
          (lin S.st0.table.B (fun w => xor (zCat w) (e₀ w)) y)) =
        (fun y => xor (lin S.singleP aIn y) (Bank.eval (S.singleDeltaB y) c)) := by
    funext y
    rw [S.eval_single_frame_B aIn c y]
    simp only [hα_pt, he_pt, hz_pt]
  rw [hframeA, hframeB]
  change _ = singleScalar S aIn bIn β₀ r *
    pauliXZ _ _ (run S.st0.boundary (NativeBank.action S.st0.bank ψ)) y_out
  unfold singleScalar
  dsimp only [c₀, α₀, e₀, dOut, zCat]
  ring

/-- Ambient-bank corollary of `singleBlock_contract`: when `aInPoly`/`bInPoly` evaluate to
`aIn`/`bIn` on any fixed ambient prefix, running `singleBankPoly` on a slice agreeing with that
prefix contracts identically. -/
theorem singleBlock_contract_ambient {W_amb : Type}
    (inEmb : S.SingleCore → W_amb) (yInEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb)
    (aIn bIn β₀ : Y → Bool) (r : SingleRest S → Bool) (y_out : Y → Bool)
    (uOf : (Y ⊕ S.SingleCore → Bool) → (W_amb → Bool))
    (hIn : ∀ v w, uOf v (inEmb w) = v (.inr w))
    (hY : ∀ v y, uOf v (yInEmb y) = v (.inl y))
    (hA : ∀ v y, Bank.eval (aInPoly y) (uOf v) = aIn y)
    (hB : ∀ v y, Bank.eval (bInPoly y) (uOf v) = bIn y)
    (ψ : Ket Y) :
    let c : S.SingleCore → Bool := Sum.elim r y_out ∘ (singleCoreSplit S).symm
    let ambAction : Ket (Y ⊕ S.SingleCore) → Ket (Y ⊕ S.SingleCore) :=
      fun φ v => Slots.phase (Bank.eval (S.singleBankPoly inEmb yInEmb aInPoly bInPoly) (uOf v)) * φ v
    run (singleBoundary S)
        (ambAction (run (singleBefore S) (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S))))
        (Sum.elim β₀ c) =
      singleScalar S aIn bIn β₀ r *
        pauliXZ
          (fun y => xor (lin S.singleN aIn y) (Bank.eval (S.singleDeltaA y) c))
          (fun y => xor (lin S.singleP aIn y) (Bank.eval (S.singleDeltaB y) c))
          (CliffordChain.action S.st0.toCliffordStep ψ)
          y_out := by
  intro c ambAction
  let bank := S.singleBankPoly Sum.inr Sum.inl
    (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
  have hamb_eq : ambAction = NativeBank.action bank := by
    funext φ v
    simp only [ambAction, NativeBank.action]
    congr 2
    rw [eval_singleBankPoly_eq S inEmb yInEmb aInPoly bInPoly aIn bIn (uOf v) (hA v) (hB v)]
    have hv : Sum.elim (uOf v ∘ yInEmb) (uOf v ∘ inEmb) = v := by
      funext z
      cases z with
      | inl y => exact hY v y
      | inr w => exact hIn v w
    rw [hv]
  rw [hamb_eq]
  exact singleBlock_contract S ψ aIn bIn β₀ r y_out

end Contraction

end
end DepthReduction.Efficient.TrackC2.SingleKernel
