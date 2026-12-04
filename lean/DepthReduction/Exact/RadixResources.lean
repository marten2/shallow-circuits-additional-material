module

public import DepthReduction.Exact.SuppliedCircuit
public import DepthReduction.Exact.SuppliedFamilies

/-! # Signed coset sites in a radix column -/

@[expose] public section

namespace DepthReduction.Exact.RadixColumn

open Circuit BigOperators

noncomputable section

set_option synthInstance.maxSize 512

abbrev Site (b : ℕ) := WeightFlagBank.Tests (Size b) × WeightProbe.Probes (Size b)

def siteWire {b : ℕ} (w : ColumnWork b) (s : Site b)
    (i : WeightProbe.Coset (Size b) s.2.val) : Resource w :=
  .inl (.inr ⟨s.1, .inl (.inr (.inr ⟨s.2, i⟩))⟩)

def isSite {b : ℕ} {w : ColumnWork b} : Resource w → Bool
  | .inl (.inr ⟨_, .inl (.inr (.inr _))⟩) => true
  | _ => false

theorem siteWire_injective {b : ℕ} (w : ColumnWork b) :
    Function.Injective (fun p : Σ s : Site b, WeightProbe.Coset (Size b) s.2.val =>
      siteWire w p.1 p.2) := by
  rintro ⟨⟨j,k⟩,i⟩ ⟨⟨j',k'⟩,i'⟩ h
  simp only [siteWire, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl,h⟩ := h
  have h := eq_of_heq h
  simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl,h⟩ := h
  cases eq_of_heq h
  rfl

theorem resource_sites {b : ℕ} (w : ColumnWork b) (v : Resource w → Bool) :
    resource w v =
      if ∀ i, isSite i = false → v i = false then
        ∏ j : WeightFlagBank.Tests (Size b), ∏ k : WeightProbe.Probes (Size b),
          SumCoset.signed (Size b + 1) k.val (v ∘ siteWire w (j,k))
      else 0 := by
  classical
  let f (j : WeightFlagBank.Tests (Size b)) (i : WeightFlagBank.Member w j) :=
    v (.inl (.inr ⟨j,i⟩))
  let ok (j : WeightFlagBank.Tests (Size b)) :=
    (∀ a : (w j).Wire, f j (.inr a) = false) ∧
      (∀ k, WeightProbe.probeBits (f j ∘ Sum.inl) k = false) ∧
      WeightProbe.dataBits (f j ∘ Sum.inl) = (fun _ => false) ∧
      WeightProbe.targetBit (f j ∘ Sum.inl) = false
  have guards : (∀ i, isSite i = false → v i = false) ↔
      (∀ a : WeightFlagBank.DecodeScratch (table (b := b)), v (.inr a) = false) ∧
      (∀ a : Fin (Size b), v (.inl (.inl a)) = false) ∧ ∀ j, ok j := by
    constructor
    · intro h
      refine ⟨fun a => h _ rfl, fun a => h _ rfl, fun j =>
        ⟨fun a => h _ rfl, fun k => h _ rfl, funext fun i => h _ rfl, h _ rfl⟩⟩
    · rintro ⟨d,a,h⟩ x hit
      rcases x with (x | x)
      · rcases x with (x | ⟨j,x⟩)
        · exact a x
        · rcases x with (x | x)
          · rcases x with ((k | ⟨⟩) | (i | k))
            · exact (h j).2.1 k
            · exact (h j).2.2.2
            · exact congrFun (h j).2.2.1 i
            · cases hit
          · exact (h j).1 x
      · exact d x
  simp only [resource, prepared, cleanInput, WeightFlagBank.extended, WeightFlagBank.packed,
    restrict, WeightFlagBank.allClear, Bool.false_eq_true, ite_false, Sum.elim_inl,
    Sum.elim_inr, Function.comp_def, ParallelKetFamilies.productKet, guards]
  by_cases d : ∀ a : WeightFlagBank.DecodeScratch (table (b := b)), v (.inr a) = false
  · by_cases a : ∀ a : Fin (Size b), v (.inl (.inl a)) = false
    · simp only [d, a, implies_true, ite_true, one_mul, true_and]
      by_cases h : ∀ j, ok j
      · rw [ite_eq_left h]
        apply Finset.prod_congr rfl
        intro j _
        rw [WeightFlagBank.memberKet_coord]
        exact ite_eq_left (h j)
      · rw [ite_eq_right h]
        obtain ⟨j,hj⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [WeightFlagBank.memberKet_coord]
        exact ite_eq_right hj
    · have ae : (fun a => v (.inl (.inl a))) ≠ (fun _ => false) := fun h => a (congrFun h)
      simp [d, a, ae]
  · simp [d]


abbrev SiteWires (b : ℕ) := Σ s : Site b, WeightProbe.Coset (Size b) s.2.val

def siteEmbed {b : ℕ} (w : ColumnWork b) : SiteWires b ↪ Resource w :=
  ⟨fun i => siteWire w i.1 i.2, siteWire_injective w⟩

theorem isSite_iff {b : ℕ} (w : ColumnWork b) (i : Resource w) :
    isSite i = true ↔ i ∈ Set.range (siteEmbed w) := by
  constructor
  · intro h
    rcases i with (i | i)
    · rcases i with (i | ⟨j,i⟩)
      · cases h
      · rcases i with (i | i)
        · rcases i with (i | (i | ⟨k,i⟩))
          · cases h
          · cases h
          · exact ⟨⟨(j,k),i⟩,rfl⟩
        · cases h
    · cases h
  · rintro ⟨⟨⟨j,k⟩,i⟩,rfl⟩
    rfl

abbrev Idle {b : ℕ} (w : ColumnWork b) := {i : Resource w // i ∉ Set.range (siteEmbed w)}

instance idleEq {b : ℕ} (w : ColumnWork b) : DecidableEq (Idle w) := Classical.decEq _
instance idleFin {b : ℕ} (w : ColumnWork b) : Fintype (Idle w) := Fintype.ofFinite _

def siteLayout {b : ℕ} (w : ColumnWork b) : SiteWires b ⊕ Idle w ≃ Resource w :=
  (Equiv.sumCongr (Equiv.ofInjective _ (siteEmbed w).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (siteEmbed w)))

/-- The column resource is the independent product of its child cosets
with every other column wire set to zero. -/
theorem resource_tensor {b : ℕ} (w : ColumnWork b) :
    resource w = relabel (siteLayout w) (tensor
      (ParallelKetFamilies.productKet (fun s : Site b => SumCoset.signed (Size b+1) s.2.val))
      (NativeBank.basis (fun _ : Idle w => false))) := by
  classical
  funext v
  rw [resource_sites]
  have idle : (∀ i, isSite i = false → v i = false) ↔
      (fun i : Idle w => v (siteLayout w (.inr i))) = (fun _ => false) := by
    rw [funext_iff]
    constructor
    · intro h i
      change v i.val = false
      apply h
      cases e : isSite i.val
      · rfl
      · exact (i.property ((isSite_iff w i.val).mp e)).elim
    · intro h i e
      exact h ⟨i, fun m => by have t := (isSite_iff w i).mpr m; simp [e] at t⟩
  simp only [relabel, tensor, NativeBank.basis, ParallelKetFamilies.productKet,
    Function.comp_def]
  rw [Fintype.prod_prod_type]
  by_cases h : ∀ i, isSite i = false → v i = false
  · rw [ite_eq_left h, ite_eq_left (idle.mp h), mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (idle.mpr e)), mul_zero]

/-- Prepare a column from clean child preparations. The depth is the
maximum child depth and all child scratch returns to zero. -/
theorem prepare_resource_phased {b : ℕ} (w : ColumnWork b) (A : Site b → Paper.Composition.Register)
    (p : (s : Site b) → Program (WeightProbe.Coset (Size b) s.2.val ⊕ (A s).Wire))
    (z : Site b → ℂ) (D : ℕ) (dep : ∀ s, depth (p s) ≤ D)
    (act : ∀ s, run (p s) (NativeBank.basis (fun _ => false)) =
      tensor (z s • SumCoset.signed (Size b + 1) s.2.val) (NativeBank.basis (fun _ => false))) :
    ∃ q : Program (Resource w ⊕ (Σ s, (A s).Wire)), depth q ≤ D ∧
      run q (NativeBank.basis (fun _ => false)) =
        tensor ((∏ s, z s) • resource w) (NativeBank.basis (fun _ => false)) := by
  classical
  let L := SiteWires b
  let S := Σ s, (A s).Wire
  let J := Idle w
  obtain ⟨family, d, h⟩ := ParallelKetFamilies.prepare_family p _ D dep act
  let e : (SiteWires b ⊕ (Σ s : Site b, (A s).Wire)) ⊕ Idle w ≃
      Resource w ⊕ (Σ s : Site b, (A s).Wire) :=
    (Equiv.sumAssoc L S J).trans ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm S J)).trans
      ((Equiv.sumAssoc L J S).symm.trans (Equiv.sumCongr (siteLayout w) (Equiv.refl S))))
  let padded : Program ((SiteWires b ⊕ (Σ s : Site b, (A s).Wire)) ⊕ Idle w) :=
    parallel family ([] : Program (Idle w))
  let q : Program (Resource w ⊕ (Σ s, (A s).Wire)) :=
    padded.map (fun l => Layer.rename e.toEmbedding l)
  refine ⟨q, ?_, ?_⟩
  · have qDepth : depth q = depth padded := List.length_map _
    rw [qDepth, show depth padded = max (depth family) 0 from parallel_depth _ _,
      max_zero]
    exact d
  have initial : relabel e (tensor (NativeBank.basis (fun _ => false))
      (NativeBank.basis (fun _ => false))) = NativeBank.basis (fun _ => false) := by
    rw [← NativeBank.tensor_basis]
    have zero : Sum.elim (fun _ : SiteWires b ⊕ (Σ s : Site b, (A s).Wire) => false)
        (fun _ : Idle w => false) = (fun _ => false) := by
      funext i
      cases i <;> rfl
    rw [zero]
    exact ParallelKetFamilies.relabel_zero_basis e
  have factor : ParallelKetFamilies.productKet
      (fun s : Site b => z s • SumCoset.signed (Size b+1) s.2.val) =
        (∏ s, z s) • ParallelKetFamilies.productKet
          (fun s : Site b => SumCoset.signed (Size b+1) s.2.val) := by
    funext v
    exact Finset.prod_mul_distrib
  dsimp only [q, padded]
  rw [← initial, rename_run, parallel_run, run_nil, h, factor, resource_tensor]
  funext x
  simp only [relabel, tensor, Function.comp_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_right_comm]
  simp only [← mul_assoc]
  rfl


/-- Prepare a column from exact child preparations. -/
theorem prepare_resource {b : ℕ} (w : ColumnWork b) (A : Site b → Paper.Composition.Register)
    (p : (s : Site b) → Program (WeightProbe.Coset (Size b) s.2.val ⊕ (A s).Wire))
    (D : ℕ) (dep : ∀ s, depth (p s) ≤ D)
    (act : ∀ s, run (p s) (NativeBank.basis (fun _ => false)) =
      tensor (SumCoset.signed (Size b + 1) s.2.val) (NativeBank.basis (fun _ => false))) :
    ∃ q : Program (Resource w ⊕ (Σ s, (A s).Wire)), depth q ≤ D ∧
      run q (NativeBank.basis (fun _ => false)) =
        tensor (resource w) (NativeBank.basis (fun _ => false)) := by
  obtain ⟨q,d,e⟩ := prepare_resource_phased w A p (fun _ => 1) D dep
    (fun s => by simpa only [one_smul] using act s)
  exact ⟨q,d,by simpa only [Finset.prod_const_one, one_smul] using e⟩

end
end DepthReduction.Exact.RadixColumn
