module

public import DepthReduction.Efficient.ProbeSixPhysicalGraphProduct

/-! # Contract each numbered pair in an occupied physical resource column -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct

open Circuit Paper.Composition Pairing Pairing.RoundLayout
open CubicPreparation PhysicalPartition
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "R" => Paper.Composition.Register.Wire (ResourceRegister s (physicalExtra s))

def resourcePlace : AllBlockBits s ↪ R :=
  (((sixRoundNamed P D).trans Function.Embedding.inl).trans Function.Embedding.inl).trans (numbered s)

theorem block_place_resource (q : AllBlockBits s) :
    blockPlace s q = .inr (resourcePlace s q) := rfl

abbrev ResourceOutside := {q : R // q ∉ Set.range (resourcePlace s)}

def resourceLayout : AllBlockBits s ⊕ ResourceOutside s ≃ R :=
  (Equiv.sumCongr (Equiv.ofInjective _ (resourcePlace s).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (resourcePlace s)))

def padDataWord (x : ResourceWord s) : Word s := Sum.elim (fun _ => false) x

def resourceObserve (x : ResourceWord s) : BlockWords s := observe s (padDataWord s x)

/-- Write the chosen local columns and exterior bits into their resource
coordinates, with the old data already removed. -/
def resourcePack (v : ResourceOutside s → Bool) (xs : BlockWords s) : ResourceWord s :=
  Sum.elim (fun q => xs q.1 q.2) v ∘ (resourceLayout s).symm

theorem resource_pack_block (v : ResourceOutside s → Bool) (xs : BlockWords s)
    (q : AllBlockBits s) : resourcePack s v xs (resourcePlace s q) = xs q.1 q.2 := by
  change Sum.elim (fun q => xs q.1 q.2) v ((resourceLayout s).symm (resourceLayout s (.inl q))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem resource_pack_outside (v : ResourceOutside s → Bool) (xs : BlockWords s)
    (q : ResourceOutside s) : resourcePack s v xs q.val = v q := by
  change Sum.elim (fun q => xs q.1 q.2) v ((resourceLayout s).symm (resourceLayout s (.inr q))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def resourcePartition : ((ResourceOutside s → Bool) × BlockWords s) ≃ ResourceWord s where
  toFun u := resourcePack s u.1 u.2
  invFun x := (x ∘ Subtype.val, resourceObserve s x)
  left_inv := by
    intro u
    apply Prod.ext
    · funext q
      exact resource_pack_outside s _ _ q
    · funext b q
      exact resource_pack_block s _ _ ⟨b,q⟩
  right_inv := by
    intro x
    funext q
    by_cases inside : q ∈ Set.range (resourcePlace s)
    · obtain ⟨w,rfl⟩ := inside
      exact resource_pack_block s _ _ w
    · exact resource_pack_outside s _ _ ⟨q,inside⟩

def resourceExterior (v : ResourceOutside s → Bool) : Word s :=
  padDataWord s (resourcePack s v (fun _ _ => false))

theorem pad_resource_pack (v : ResourceOutside s → Bool) (xs : BlockWords s) :
    padDataWord s (resourcePack s v xs) = putBlocks s (resourceExterior s v) xs := by
  funext w
  by_cases inside : w ∈ Set.range (blockPlace s)
  · obtain ⟨q,rfl⟩ := inside
    exact (resource_pack_block s v xs q).trans
      (congrFun (observe_put_blocks s (resourceExterior s v) xs q.1) q.2).symm
  · unfold putBlocks
    rw [Function.extend_apply' _ _ _ inside]
    obtain w|w := w
    · rfl
    · have outer : w ∉ Set.range (resourcePlace s) := by
        rintro ⟨q,hq⟩
        exact inside ⟨q,congrArg Sum.inr hq⟩
      change resourcePack s v xs w = resourcePack s v (fun _ _ => false) w
      exact (resource_pack_outside s v xs ⟨w,outer⟩).trans
        (resource_pack_outside s v _ ⟨w,outer⟩).symm

/-- Contract a separable resource amplitude with the actual graph kernel.
The exterior bits may index different local preparations. -/
theorem resource_kernel_separable_slices (φ : Ket R) (r : ResourceWord s)
    (external : (ResourceOutside s → Bool) → ℂ)
    (prepared : (ResourceOutside s → Bool) → (b : PairIndex P) → Ket (BlockBits s b))
    (factor : ∀ z, φ z = external (z ∘ Subtype.val) *
      ∏ b : PairIndex P, prepared (z ∘ Subtype.val) b (resourceObserve s z b)) :
    (∑ z : ResourceWord s, φ z * PhysicalWrites.graphWeight s (padDataWord s z) (padDataWord s r)) =
      if writeSupported s (padDataWord s r) then
        ∑ v : ResourceOutside s → Bool,
          (exteriorWeight s (resourceExterior s v) (padDataWord s r) * external v) *
          ∏ b : PairIndex P, contractBlock s (padDataWord s r) b (prepared v b)
      else 0 := by
  classical
  let out := padDataWord s r
  by_cases good : writeSupported s out
  · change _ = if writeSupported s out then _ else _
    rw [ite_eq_left good, ← (resourcePartition s).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    have outside (xs : BlockWords s) : resourcePack s v xs ∘ Subtype.val = v :=
      funext (resource_pack_outside s v xs)
    have sampled (xs : BlockWords s) (b : PairIndex P) :
        resourceObserve s (resourcePack s v xs) b = xs b := by
      funext q
      exact resource_pack_block s v xs ⟨b,q⟩
    have focal (xs : BlockWords s) : PhysicalWrites.graphWeight s (padDataWord s (resourcePack s v xs)) out =
        (∏ b : PairIndex P, blockWeight s out b (xs b)) * exteriorWeight s (resourceExterior s v) out := by
      rw [pad_resource_pack]
      exact graphWeight_put_blocks s _ out xs good
    change (∑ xs : BlockWords s, φ (resourcePack s v xs) * PhysicalWrites.graphWeight s (padDataWord s (resourcePack s v xs)) out) = _
    calc
      _ = (exteriorWeight s (resourceExterior s v) out * external v) *
          ∑ xs : BlockWords s, (∏ b : PairIndex P, prepared v b (xs b)) *
            ∏ b : PairIndex P, blockWeight s out b (xs b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro xs _
        rw [factor, outside, focal]
        simp only [sampled]
        ac_rfl
      _ = _ := by rw [local_product_sum]
  · change _ = if writeSupported s out then _ else _
    rw [ite_eq_right good]
    apply Finset.sum_eq_zero
    intro z _
    change φ z * PhysicalWrites.graphWeight s (padDataWord s z) out = 0
    rw [graphWeight_zero s _ out good, mul_zero]


/-- Contract a resource column whose prepared blocks are independent
of the exterior. -/
theorem resource_kernel_separable (φ : Ket R) (r : ResourceWord s)
    (external : (ResourceOutside s → Bool) → ℂ)
    (prepared : (b : PairIndex P) → Ket (BlockBits s b))
    (factor : ∀ z, φ z = external (z ∘ Subtype.val) *
      ∏ b : PairIndex P, prepared b (resourceObserve s z b)) :
    (∑ z : ResourceWord s, φ z * PhysicalWrites.graphWeight s (padDataWord s z) (padDataWord s r)) =
      if writeSupported s (padDataWord s r) then
        (∑ v : ResourceOutside s → Bool, exteriorWeight s (resourceExterior s v) (padDataWord s r) * external v) *
          ∏ b : PairIndex P, contractBlock s (padDataWord s r) b (prepared b)
      else 0 := by
  rw [resource_kernel_separable_slices s φ r external (fun _ => prepared) factor]
  simp only [Finset.sum_mul]


/-- If the exterior itself separates by pair, a local preparation can
depend on its own exterior bits. Sum those bits inside the corresponding
local contraction and sum the shared spectators independently. -/
theorem resource_kernel_separable_fibers {X : Type} [Fintype X]
    {Fields : PairIndex P → Type} [∀ b, Fintype (Fields b)]
    (φ : Ket R) (r : ResourceWord s)
    (split : (ResourceOutside s → Bool) ≃ X × ((b : PairIndex P) → Fields b))
    (external : (ResourceOutside s → Bool) → ℂ) (spectator : X → ℂ)
    (localWeight : (b : PairIndex P) → Fields b → ℂ)
    (prepared : (b : PairIndex P) → Fields b → Ket (BlockBits s b))
    (factor : ∀ z, φ z = external (z ∘ Subtype.val) *
      ∏ b : PairIndex P, prepared b ((split (z ∘ Subtype.val)).2 b) (resourceObserve s z b))
    (exterior : ∀ v, exteriorWeight s (resourceExterior s v) (padDataWord s r) * external v =
      spectator (split v).1 * ∏ b : PairIndex P, localWeight b ((split v).2 b)) :
    (∑ z : ResourceWord s, φ z * PhysicalWrites.graphWeight s (padDataWord s z) (padDataWord s r)) =
      if writeSupported s (padDataWord s r) then
        (∑ x : X, spectator x) * ∏ b : PairIndex P, ∑ u : Fields b,
          localWeight b u * contractBlock s (padDataWord s r) b (prepared b u)
      else 0 := by
  classical
  let out := padDataWord s r
  let term (b : PairIndex P) (u : Fields b) :=
    localWeight b u * contractBlock s out b (prepared b u)
  rw [resource_kernel_separable_slices s φ r external (fun v b => prepared b ((split v).2 b)) factor]
  by_cases good : writeSupported s (padDataWord s r)
  · rw [ite_eq_left good, ite_eq_left good]
    simp_rw [exterior]
    rw [← split.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    calc
      _ = ∑ x : X, spectator x * ∑ z : (b : PairIndex P) → Fields b,
          ∏ b : PairIndex P, term b (z b) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        simp only [term, out, Finset.prod_mul_distrib, mul_assoc]
      _ = _ := by rw [← Fintype.prod_sum term, Finset.sum_mul]
  · rw [ite_eq_right good, ite_eq_right good]

end
end DepthReduction.Efficient.ProbeSix.PhysicalGraphProduct
