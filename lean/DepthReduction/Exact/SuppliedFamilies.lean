module

public import DepthReduction.Exact.ParallelKetFamilies
public import DepthReduction.Exact.SuppliedCircuit

/-! # Parallel placement with supplied tensor resources -/

@[expose] public section

namespace DepthReduction.Exact.ParallelKetFamilies

open Circuit NativeBank BigOperators

noncomputable section

variable {I : Type} [Fintype I] {L A : I → Type}
    [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (L i)]
    [DecidableEq (Sigma L)] [DecidableEq (Sigma A)]
    [DecidableEq (Σ i, L i ⊕ A i)]

def splitFamily : (Σ i, L i ⊕ A i) ≃ Sigma L ⊕ Sigma A where
  toFun
    | ⟨i, .inl x⟩ => .inl ⟨i,x⟩
    | ⟨i, .inr x⟩ => .inr ⟨i,x⟩
  invFun
    | .inl ⟨i,x⟩ => ⟨i,.inl x⟩
    | .inr ⟨i,x⟩ => ⟨i,.inr x⟩
  left_inv := by rintro ⟨i,x|x⟩ <;> rfl
  right_inv := by rintro (⟨i,x⟩|⟨i,x⟩) <;> rfl

def familyMove (f : (i : I) → (L i → Bool) → L i → Bool)
    (x : Sigma L → Bool) : Sigma L → Bool := fun i =>
  f i.1 (fun j => x ⟨i.1,j⟩) i.2

def familyPerm (e : (i : I) → Equiv.Perm (L i → Bool)) : Equiv.Perm (Sigma L → Bool) where
  toFun := familyMove (fun i => e i)
  invFun := familyMove (fun i => (e i).symm)
  left_inv := by intro x; funext i; exact congrFun ((e i.1).symm_apply_apply (fun j => x ⟨i.1,j⟩)) i.2
  right_inv := by intro x; funext i; exact congrFun ((e i.1).apply_symm_apply (fun j => x ⟨i.1,j⟩)) i.2

omit [∀ i, DecidableEq (L i)] [DecidableEq (Sigma L)] in
theorem basisProduct (x : Sigma L → Bool) (f : (i : I) → (L i → Bool) → L i → Bool) :
    productKet (fun i => basis (fun j => x ⟨i,j⟩) ∘ f i) = basis x ∘ familyMove f := by
  classical
  funext v
  have eq : familyMove f v = x ↔ ∀ i, f i (fun j => v ⟨i,j⟩) = fun j => x ⟨i,j⟩ := by
    constructor
    · intro e i
      funext j
      exact congrFun e ⟨i,j⟩
    · intro e
      funext j
      exact congrFun (e j.1) j.2
  by_cases h : familyMove f v = x
  · simp [basis, productKet, h, eq.mp h]
  · have witness : ∃ i, f i (fun j => v ⟨i,j⟩) ≠ fun j => x ⟨i,j⟩ := by
      by_contra nh
      push Not at nh
      exact h (eq.mpr nh)
    obtain ⟨i, hi⟩ := witness
    have zero : productKet (fun i => basis (fun j => x ⟨i,j⟩) ∘ f i) v = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [basis, hi])
    rw [zero]
    simp [basis, h]

omit [∀ i, DecidableEq (L i)] [DecidableEq (Sigma L)] in
theorem product_zero_basis :
    productKet (fun i => basis (fun _ : L i => false)) = basis (fun _ => false : Sigma L → Bool) :=
  basisProduct (L := L) (fun _ => false) (fun _ => id)

theorem tensor_zero_basis {X Y : Type} : tensor (basis (fun _ : X => false))
    (basis (fun _ : Y => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext i
  cases i <;> rfl

theorem relabel_zero_basis {U V : Type} (e : U ≃ V) :
    relabel e (basis (fun _ => false)) = basis (fun _ => false) := by
  classical
  funext v
  have zero : (v ∘ e) = (fun _ => false) ↔ v = (fun _ => false) := by
    constructor
    · intro h
      funext i
      have z := congrFun h (e.symm i)
      simpa [Function.comp_def] using z
    · intro h
      rw [h]
      rfl
  simp [relabel, basis, zero]

omit [∀ i, Fintype (L i)] in
/-- Independent clean state preparers run in parallel with separate scratch. -/
theorem prepare_family (p : (i : I) → Program (L i ⊕ A i))
    (ρ : (i : I) → Ket (L i)) (D : ℕ) (dep : ∀ i, depth (p i) ≤ D)
    (act : ∀ i, run (p i) (basis (fun _ => false)) =
      tensor (ρ i) (basis (fun _ => false))) :
    ∃ q : Program (Sigma L ⊕ Sigma A), depth q ≤ D ∧
      run q (basis (fun _ => false)) =
        tensor (productKet ρ) (basis (fun _ => false)) := by
  let e : (Σ i, L i ⊕ A i) ≃ Sigma L ⊕ Sigma A := splitFamily
  let q := (family p).map (Layer.rename e.toEmbedding)
  refine ⟨q, by simpa [q, depth] using depth_family p D dep, ?_⟩
  have zeros : ∀ (V : I → Type) [∀ i, DecidableEq (V i)],
      productKet (fun i => basis (fun _ : V i => false)) = basis (fun _ => false) :=
    by
      classical
      intro V _
      funext v
      by_cases h : v = fun _ => false
      · subst v
        simp [productKet, basis]
      · have hit : ∃ i, (fun j => v ⟨i,j⟩) ≠ fun _ => false := by
          by_contra abs
          push Not at abs
          exact h (funext fun j => congrFun (abs j.1) j.2)
        obtain ⟨i,hi⟩ := hit
        rw [show productKet (fun i => basis (fun _ : V i => false)) v = 0 from
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [basis, hi])]
        simp [basis, h]
  have input : relabel e (productKet (fun i => basis (fun _ : L i ⊕ A i => false))) =
      basis (fun _ => false) := by
    rw [zeros]
    exact relabel_zero_basis e
  rw [← input, show q = _ from rfl, rename_run, family_exact, funext act]
  have product : relabel e (productKet (fun i => tensor (ρ i) (basis (fun _ : A i => false)))) =
      tensor (productKet ρ) (productKet (fun i => basis (fun _ : A i => false))) := by
    funext x
    exact Finset.prod_mul_distrib
  rw [product, zeros]

/-- Prepare two independent states in parallel with separate clean workspaces. -/
theorem prepare_pair {U V M N : Type} [DecidableEq U] [DecidableEq V]
    [DecidableEq M] [DecidableEq N]
    (p : Program (U ⊕ M)) (q : Program (V ⊕ N)) (ρ : Ket U) (σ : Ket V)
    (hp : run p (basis (fun _ => false)) = tensor ρ (basis (fun _ => false)))
    (hq : run q (basis (fun _ => false)) = tensor σ (basis (fun _ => false))) :
    ∃ out : Program ((U ⊕ V) ⊕ (M ⊕ N)), depth out = max (depth p) (depth q) ∧
      run out (basis (fun _ => false)) = tensor (tensor ρ σ) (basis (fun _ => false)) := by
  let e : (U ⊕ M) ⊕ (V ⊕ N) ≃ (U ⊕ V) ⊕ (M ⊕ N) :=
    (Equiv.sumAssoc U M (V ⊕ N)).trans
      ((Equiv.sumCongr (Equiv.refl U) (
        (Equiv.sumAssoc M V N).symm.trans
          ((Equiv.sumCongr (Equiv.sumComm M V) (Equiv.refl N)).trans
            (Equiv.sumAssoc V M N)))).trans (Equiv.sumAssoc U V (M ⊕ N)).symm)
  let out := (parallel p q).map (Layer.rename e.toEmbedding)
  refine ⟨out, (List.length_map _).trans (parallel_depth p q), ?_⟩
  have initial : relabel e (tensor (basis (fun _ => false)) (basis (fun _ => false))) =
      basis (fun _ => false) := by
    rw [tensor_zero_basis, relabel_zero_basis]
  dsimp only [out]
  rw [← initial, rename_run, parallel_run, hp, hq]
  conv_rhs => rw [← tensor_zero_basis]
  funext x
  simp only [relabel, tensor, Function.comp_def]
  rw [mul_mul_mul_comm]
  rfl

def suppliedFamilyProgram (order : List I) (unique : order.Nodup)
    (p : (i : I) → Program (L i ⊕ A i)) : Program (Sigma L ⊕ Sigma A) :=
  (orderedFamily order unique p).map (Layer.rename splitFamily.toEmbedding)

theorem suppliedFamilyProgram_depth (order : List I) (unique : order.Nodup)
    (p : (i : I) → Program (L i ⊕ A i)) (D : ℕ) (dep : ∀ i, depth (p i) ≤ D) :
    depth (suppliedFamilyProgram order unique p) ≤ D := by
  simpa only [suppliedFamilyProgram,depth,List.length_map] using (orderedFamily_depth order unique p D dep)

theorem suppliedFamilyProgram_exact (order : List I) (unique : order.Nodup)
    (complete : ∀ i, i ∈ order) (p : (i : I) → Program (L i ⊕ A i))
    (e : (i : I) → Equiv.Perm (L i → Bool)) (ρ : (i : I) → Ket (A i))
    (action : ∀ i ψ, run (p i) (tensor ψ (ρ i)) = tensor (ψ ∘ (e i).symm) (ρ i))
    (ψ : Ket (Sigma L)) :
    run (suppliedFamilyProgram order unique p) (tensor ψ (productKet ρ)) =
      tensor (ψ ∘ (familyPerm e).symm) (productKet ρ) := by
  let E : (Σ i, L i ⊕ A i) ≃ Sigma L ⊕ Sigma A := splitFamily
  classical
  have cfg (f : (i : I) → Ket (L i)) :
      relabel E (productKet (fun i => tensor (f i) (ρ i))) =
        tensor (productKet f) (productKet ρ) := by
    funext x
    exact Finset.prod_mul_distrib
  have onBasis (x : Sigma L → Bool) :
      run (suppliedFamilyProgram order unique p) (tensor (basis x) (productKet ρ)) =
        tensor (basis x ∘ (familyPerm e).symm) (productKet ρ) := by
    have origin : productKet (fun i => basis (fun j => x ⟨i,j⟩)) = basis x :=
      basisProduct x (fun _ => id)
    rw [← origin, ← cfg]
    dsimp only [suppliedFamilyProgram]
    rw [rename_run, orderedFamily_exact order unique complete, funext (fun i => action i _), cfg, origin, basisProduct]
    rfl
  have expand (φ : Ket (Sigma L)) :
      tensor φ (productKet ρ) = ∑ x : Sigma L → Bool, φ x • tensor (basis x) (productKet ρ) := by
    funext v
    simp [tensor, basis, Finset.sum_ite_eq, mul_ite]
  rw [expand ψ, ← linearRun_apply, map_sum]
  simp only [map_smul, linearRun_apply, onBasis]
  have h : (∑ x : Sigma L → Bool, ψ x • tensor (basis x ∘ (familyPerm e).symm) (productKet ρ)) =
      ∑ x : Sigma L → Bool, (ψ ∘ (familyPerm e).symm) x • tensor (basis x) (productKet ρ) := by
    apply Fintype.sum_equiv (familyPerm e)
    intro x
    have eq : basis x ∘ (familyPerm e).symm = basis ((familyPerm e) x) := by
      funext v
      have same : (familyPerm e).symm v = x ↔ v = (familyPerm e) x := by
        exact (familyPerm e).symm_apply_eq
      simp [basis, same]
    rw [eq]
    simp
  rw [h, ← expand (ψ ∘ (familyPerm e).symm)]

/-- Place independent supplied-resource circuits in parallel. The
shared logical ket may have arbitrary entanglement across the family. -/
theorem supplied_family (p : (i : I) → Program (L i ⊕ A i))
    (e : (i : I) → Equiv.Perm (L i → Bool)) (ρ : (i : I) → Ket (A i))
    (D : ℕ) (dep : ∀ i, depth (p i) ≤ D)
    (action : ∀ i ψ, run (p i) (tensor ψ (ρ i)) = tensor (ψ ∘ (e i).symm) (ρ i)) :
    ∃ q : Program (Sigma L ⊕ Sigma A), depth q ≤ D ∧
      ∀ ψ, run q (tensor ψ (productKet ρ)) =
        tensor (ψ ∘ (familyPerm e).symm) (productKet ρ) := by
  classical
  let is := (Finset.univ : Finset I).toList
  let unique : is.Nodup := Finset.nodup_toList (Finset.univ : Finset I)
  exact ⟨suppliedFamilyProgram is unique p,suppliedFamilyProgram_depth is unique p D dep,
    suppliedFamilyProgram_exact is unique (by simp [is]) p e ρ action⟩

end
end DepthReduction.Exact.ParallelKetFamilies

namespace DepthReduction.Exact.RadixNode

open Circuit

/-- The common phase of a supplied ket has no effect on a circuit that
returns that ket. -/
theorem supplied_smul {L R : Type} [DecidableEq L] [DecidableEq R]
    (p : Program (L ⊕ R)) (ρ : Ket R) (F : Ket L → Ket L) (z : ℂ)
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (F ψ) ρ) :
    ∀ ψ, run p (tensor ψ (z • ρ)) = tensor (F ψ) (z • ρ) := by
  intro ψ
  have scalar (φ : Ket L) : tensor φ (z • ρ) = z • tensor φ ρ := by
    funext x
    simp [tensor, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [scalar, scalar, ← linearRun_apply, map_smul, linearRun_apply, act]

/-- Compose two operations which preserve their own supplied resources. -/
theorem onSharedData_supplied {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (q : Program (L ⊕ B))
    (F G : Ket L → Ket L) (ρ : Ket A) (σ : Ket B)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (F ψ) ρ)
    (hq : ∀ ψ, run q (tensor ψ σ) = tensor (G ψ) σ) (ψ : Ket L) :
    run (onSharedData p q) (tensor ψ (tensor ρ σ)) = tensor (G (F ψ)) (tensor ρ σ) := by
  have padded {X Y : Type} [DecidableEq X] [DecidableEq Y]
      (u : Program (L ⊕ X)) (a : Ket X) (b : Ket Y) (ψ : Ket L) (φ : Ket L)
      (h : run u (tensor ψ a) = tensor φ a) :
      run (appendWork (B := Y) u) (tensor ψ (tensor a b)) = tensor φ (tensor a b) := by
    let E := Equiv.sumAssoc L X Y
    have assoc (ξ : Ket L) : relabel E (tensor (tensor ξ a) b) = tensor ξ (tensor a b) := by
      funext v
      simp [relabel, E, tensor, mul_assoc, Function.comp_def]
    rw [← assoc ψ, appendWork, rename_run, parallel_run, run_nil, h, assoc]
  have swap (ψ : Ket L) :
      relabel (swapWork (L := L) (A := A) (B := B)) (tensor ψ (tensor ρ σ)) =
        tensor ψ (tensor σ ρ) := by
    funext v
    simp [relabel, swapWork, tensor, Function.comp_def, mul_comm (ρ _) (σ _)]
  have swapBack (ψ : Ket L) :
      relabel (swapWork (L := L) (A := B) (B := A)) (tensor ψ (tensor σ ρ)) =
        tensor ψ (tensor ρ σ) := by
    funext v
    simp [relabel, swapWork, tensor, Function.comp_def, mul_comm (ρ _) (σ _)]
  rw [onSharedData, run_append, padded p ρ σ _ _ (hp ψ), ← swapBack,
    rename_run, padded q σ ρ _ _ (hq (F ψ)), swapBack]

/-- Two operations on the same logical wires can keep independent
resources and restore both. -/
theorem supplied_compose {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (q : Program (L ⊕ B))
    (e f : Equiv.Perm (L → Bool)) (ρ : Ket A) (σ : Ket B)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ e.symm) ρ)
    (hq : ∀ ψ, run q (tensor ψ σ) = tensor (ψ ∘ f.symm) σ) :
    ∃ out : Program (L ⊕ (A ⊕ B)), depth out = depth p + depth q ∧
      ∀ ψ, run out (tensor ψ (tensor ρ σ)) = tensor (ψ ∘ (e.trans f).symm) (tensor ρ σ) := by
  exact ⟨onSharedData p q, onSharedData_depth p q,
    fun ψ => onSharedData_supplied p q _ _ ρ σ hp hq ψ⟩

end DepthReduction.Exact.RadixNode

namespace DepthReduction.Exact.RadixNode

open Circuit NativeBank

/-- Prepare and erase a supplied resource around its coherent use. -/
theorem prepare_use_erase {L R S : Type} [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (p : Program (L ⊕ R)) (q : Program (R ⊕ S)) (ρ : Ket R) (F : Ket L → Ket L)
    (prep : run q (basis (fun _ => false)) = tensor ρ (basis (fun _ => false)))
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (F ψ) ρ) :
    ∃ out : Program (L ⊕ (R ⊕ S)), depth out = depth p + 5 * depth q ∧
      ∀ ψ, run out (tensor ψ (basis (fun _ => false))) =
        tensor (F ψ) (basis (fun _ => false)) := by
  let w := parallel ([] : Program L) q
  let u := appendWork (B := S) p
  let θ : Ket S := basis (fun _ => false)
  let E := Equiv.sumAssoc L R S
  have assoc (ψ : Ket L) : relabel E (tensor (tensor ψ ρ) θ) = tensor ψ (tensor ρ θ) := by
    funext v
    simp [relabel, E, tensor, mul_assoc, Function.comp_def]
  have ew (ψ : Ket L) :
      run w (tensor ψ (basis (fun _ => false))) = tensor ψ (tensor ρ θ) := by
    dsimp only [w, θ]
    rw [parallel_run, run_nil, prep]
  have eu (ψ : Ket L) : run u (tensor ψ (tensor ρ θ)) = tensor (F ψ) (tensor ρ θ) := by
    dsimp only [u]
    rw [← assoc ψ, appendWork, rename_run, parallel_run, run_nil, act, assoc]
  refine ⟨w ++ u ++ Inverse.program w, ?_, fun ψ => ?_⟩
  · have dw : depth w = depth q := (parallel_depth ([] : Program L) q).trans (zero_max _)
    have du : depth u = depth p := by
      calc
        depth u = depth (parallel p ([] : Program S)) := List.length_map _
        _ = depth p := (parallel_depth p ([] : Program S)).trans (max_zero _)
    calc
      _ = depth w + depth u + depth (Inverse.program w) := by simp [depth, Nat.add_assoc]
      _ = _ := by rw [Inverse.depth_program, dw, du]; omega
  · rw [run_append, run_append, ew, eu, ← ew (F ψ), Inverse.cancel]

end DepthReduction.Exact.RadixNode
