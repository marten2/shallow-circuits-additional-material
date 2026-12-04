module

public import DepthReduction.Efficient.TerminalFactoryBatch

/-! # Batch terminal catalyst preparation and cleanup for one polynomial -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank FamilyPreparation GeneralClifford

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def exchangeMiddle (U V P Q : Type) : ((U ⊕ V) ⊕ (P ⊕ Q)) ≃ ((U ⊕ P) ⊕ (V ⊕ Q)) where
  toFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr w) => .inr (.inl w)
    | .inr (.inl w) => .inl (.inr w)
    | .inr (.inr w) => .inr (.inr w)
  invFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr w) => .inr (.inl w)
    | .inr (.inl w) => .inl (.inr w)
    | .inr (.inr w) => .inr (.inr w)
  left_inv := by rintro ((w|w)|(w|w)) <;> rfl
  right_inv := by rintro ((w|w)|(w|w)) <;> rfl

variable {I : Type} (U V : I → Type)

def splitBundle : (ts : List I) → Bundle (fun t => U t ⊕ V t) ts ≃ (Bundle U ts ⊕ Bundle V ts)
  | [] => (Equiv.sumEmpty Empty Empty).symm
  | _ :: ts => (Equiv.sumCongr (Equiv.refl _) (splitBundle ts)).trans (exchangeMiddle _ _ _ _)

private theorem split_bundle_tensor (ψ : (t : I) → Ket (U t)) (φ : (t : I) → Ket (V t)) (ts : List I) :
    relabel (splitBundle U V ts) (product (fun t => U t ⊕ V t) (fun t => tensor (ψ t) (φ t)) ts) =
      tensor (product U ψ ts) (product V φ ts) := by
  induction ts with
  | nil => funext x; simp [product,tensor,relabel]
  | cons t ts ih =>
    have step : relabel (Equiv.sumCongr (Equiv.refl (U t ⊕ V t)) (splitBundle U V ts))
        (tensor (tensor (ψ t) (φ t)) (product (fun i => U i ⊕ V i) (fun i => tensor (ψ i) (φ i)) ts)) =
        tensor (tensor (ψ t) (φ t)) (tensor (product U ψ ts) (product V φ ts)) := by
      rw [← ih]
      rfl
    change relabel (exchangeMiddle _ _ _ _) (relabel (Equiv.sumCongr (Equiv.refl _) (splitBundle U V ts)) _) = _
    rw [step]
    funext x
    simp only [relabel, tensor, product, exchangeMiddle, Equiv.coe_fn_mk]
    change ψ t (fun j => x (.inl (.inl j))) * φ t (fun j => x (.inr (.inl j))) *
        (product U ψ ts (fun j => x (.inl (.inr j))) * product V φ ts (fun j => x (.inr (.inr j)))) =
      ψ t (fun j => x (.inl (.inl j))) * product U ψ ts (fun j => x (.inl (.inr j))) *
        (φ t (fun j => x (.inr (.inl j))) * product V φ ts (fun j => x (.inr (.inr j))))
    ring

private theorem tensor_zero {U V : Type} :
    tensor (basis (fun _ : U => false)) (basis (fun _ : V => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero {U V : Type} (e : U ≃ V) :
    relabel e (basis (fun _ => false)) = basis (fun _ => false) := by
  classical
  funext x
  have h : x ∘ e = (fun _ => false) ↔ x = fun _ => false := by
    exact ⟨fun eq => funext fun w => by simpa using congrFun eq (e.symm w), fun eq => by subst x; rfl⟩
  simp only [relabel, basis, h]

private theorem product_zero {I : Type} (U : I → Type) (ts : List I) :
    product U (fun t => basis (fun _ : U t => false)) ts = basis (fun _ => false) := by
  exact product_basis U (fun _ => false) ts

private theorem product_congr {I : Type} (U : I → Type) (ψ φ : (t : I) → Ket (U t)) (ts : List I)
    (h : ∀ t ∈ ts, ψ t = φ t) : product U ψ ts = product U φ ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change tensor (ψ t) (product U ψ ts) = tensor (φ t) (product U φ ts)
    rw [h t (by simp), ih (fun s hs => h s (by simp [hs]))]

variable {A : Type}

abbrev HighExtra (t : Monomial A) := CatalystExtra t.2.length
abbrev FactoryExtra (p : Bank.Poly A) := Bundle HighExtra (splitTerms p).2
abbrev FactoryWire (p : Bank.Poly A) := PolynomialWire p ⊕ FactoryExtra p

def factoryLayout (p : Bank.Poly A) :
    LowWire (splitTerms p).1 ⊕ Bundle LocalFactoryWire (splitTerms p).2 ≃ FactoryWire p :=
  (Equiv.sumCongr (Equiv.refl _) (splitBundle MonomialWire HighExtra (splitTerms p).2)).trans
    (Equiv.sumAssoc _ _ _).symm

def batchFactory (p : Bank.Poly A) (f : (t : Monomial A) → Program (LocalFactoryWire t)) :
    Program (FactoryWire p) :=
  (parallel [] (runTogether LocalFactoryWire f (splitTerms p).2)).map (Layer.rename (factoryLayout p).toEmbedding)

def factoryPrefix (p : Bank.Poly A) := batchFactory p localPrefix
def factoryTail (p : Bank.Poly A) := batchFactory p localTail
def factoryInverseExterior (p : Bank.Poly A) := batchFactory p localInverseExterior
def factoryInverseSuffix (p : Bank.Poly A) := batchFactory p localInverseSuffix

def factoryReady (p : Bank.Poly A) : Ket (FactoryWire p) :=
  tensor (suppliedCatalysts p) (basis (fun _ => false))

private theorem factory_ready (p : Bank.Poly A) :
    relabel (factoryLayout p)
      (tensor (basis fun _ => false) (product LocalFactoryWire localReady (splitTerms p).2)) = factoryReady p := by
  have split := split_bundle_tensor MonomialWire HighExtra monomialCatalyst
    (fun t => basis (fun _ : HighExtra t => false)) (splitTerms p).2
  change relabel (Equiv.sumAssoc _ _ _).symm
      (tensor (basis fun _ => false) (relabel (splitBundle MonomialWire HighExtra (splitTerms p).2)
        (product LocalFactoryWire localReady (splitTerms p).2))) = _
  change relabel (splitBundle MonomialWire HighExtra (splitTerms p).2)
    (product LocalFactoryWire localReady (splitTerms p).2) = _ at split
  rw [split, product_zero]
  funext x
  exact (mul_assoc ..).symm

private theorem factory_run (p : Bank.Poly A) (f : (t : Monomial A) → Program (LocalFactoryWire t))
    (ψ : (t : Monomial A) → Ket (LocalFactoryWire t)) :
    run (batchFactory p f) (relabel (factoryLayout p)
      (tensor (basis fun _ => false) (product LocalFactoryWire ψ (splitTerms p).2))) =
    relabel (factoryLayout p) (tensor (basis fun _ => false)
      (product LocalFactoryWire (fun t => run (f t) (ψ t)) (splitTerms p).2)) := by
  rw [batchFactory, rename_run, parallel_run, runTogether_exact, run_nil]

private theorem factory_zero (p : Bank.Poly A) :
    relabel (factoryLayout p) (tensor (basis fun _ => false)
      (product LocalFactoryWire (fun _ => basis fun _ => false) (splitTerms p).2)) = basis (fun _ => false) := by
  rw [product_zero, tensor_zero, relabel_zero]

/-- Prepare exactly the supplied catalysts of the native two-T polynomial
on its own literal-copy, hot and Bell scratch labels. -/
theorem factory_prepare_exact (p : Bank.Poly A) :
    run (factoryPrefix p ++ factoryTail p) (basis fun _ => false) = factoryReady p := by
  rw [factoryPrefix, factoryTail, ← factory_zero p, run_append, factory_run, factory_run, ← factory_ready p]
  apply congrArg (fun σ => relabel (factoryLayout p) (tensor (basis fun _ => false) σ))
  apply product_congr
  intro t ht
  exact (run_append (localPrefix t) (localTail t) _).symm.trans
    (local_prepare_exact t (split_high_arity p t ht))

theorem factory_clear_exact (p : Bank.Poly A) :
    run (factoryInverseExterior p ++ factoryInverseSuffix p) (factoryReady p) = basis (fun _ => false) := by
  rw [factoryInverseExterior, factoryInverseSuffix, ← factory_ready p, run_append, factory_run, factory_run,
    ← factory_zero p]
  apply congrArg (fun σ => relabel (factoryLayout p) (tensor (basis fun _ => false) σ))
  apply product_congr
  intro t ht
  exact (run_append (localInverseExterior t) (localInverseSuffix t) _).symm.trans
    (local_clear_exact t (split_high_arity p t ht))

theorem batch_factory_depth (p : Bank.Poly A) (f : (t : Monomial A) → Program (LocalFactoryWire t))
    (d : ℕ) (h : ∀ t ∈ (splitTerms p).2, depth (f t) ≤ d) : depth (batchFactory p f) ≤ d := by
  simp only [batchFactory, depth, List.length_map]
  change depth (parallel ([] : Program (LowWire (splitTerms p).1)) (runTogether LocalFactoryWire f (splitTerms p).2)) ≤ d
  rw [parallel_depth, show depth ([] : Program (LowWire (splitTerms p).1)) = 0 from rfl, Nat.zero_max]
  exact runTogether_depth _ _ _ _ h

theorem factory_prefix_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) : depth (factoryPrefix p) ≤ 36 :=
  batch_factory_depth p localPrefix _ (fun t ht => local_prefix_depth t (split_high_arity p t ht) (split_high_degree p h t ht))

theorem factory_tail_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) : depth (factoryTail p) ≤ 15 :=
  batch_factory_depth p localTail _ (fun t ht => local_tail_depth t (split_high_arity p t ht) (split_high_degree p h t ht))

theorem factory_inverse_exterior_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) :
    depth (factoryInverseExterior p) ≤ 15 :=
  batch_factory_depth p localInverseExterior _
    (fun t ht => local_inverse_exterior_depth t (split_high_arity p t ht) (split_high_degree p h t ht))

theorem factory_inverse_suffix_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) : depth (factoryInverseSuffix p) ≤ 36 :=
  batch_factory_depth p localInverseSuffix _
    (fun t ht => local_inverse_suffix_depth t (split_high_arity p t ht) (split_high_degree p h t ht))

private theorem together_clifford_on (ts : List (Monomial A))
    (f : (t : Monomial A) → Program (LocalFactoryWire t)) (h : ∀ t ∈ ts, IsClifford (f t)) :
    IsClifford (runTogether LocalFactoryWire f ts) := by
  induction ts with
  | nil => simp [IsClifford, runTogether]
  | cons t ts ih =>
    exact CubicStage.clifford_parallel _ _ (h t (by simp)) (ih fun u hu => h u (by simp [hu]))

theorem batch_factory_clifford (p : Bank.Poly A) (f : (t : Monomial A) → Program (LocalFactoryWire t))
    (h : ∀ t ∈ (splitTerms p).2, IsClifford (f t)) : IsClifford (batchFactory p f) := by
  unfold batchFactory
  exact CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (by simp [IsClifford])
    (together_clifford_on _ _ h))

theorem factory_tail_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 10) : IsClifford (factoryTail p) :=
  batch_factory_clifford p localTail (fun t ht => local_tail_clifford t (split_high_arity p t ht) (split_high_degree p h t ht))

theorem factory_inverse_exterior_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 10) :
    IsClifford (factoryInverseExterior p) :=
  batch_factory_clifford p localInverseExterior
    (fun t ht => local_inverse_exterior_clifford t (split_high_arity p t ht) (split_high_degree p h t ht))

end
end DepthReduction.Efficient.TerminalBellBank
