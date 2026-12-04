module

public import DepthReduction.SignResource

/-! # Summing physical sign resources over their equal Choi halves and one-hot words -/

@[expose] public section
namespace DepthReduction.Catalyst.SignResource
open Circuit Encoding SiteCompiler
noncomputable section
variable (k : ℕ)

abbrev DataPosition := (Fin (k+1) → Bool) × (Rows k → Position k)

def physicalEmbedding : DataPosition k ↪ (Physical k → Bool) where
  toFun z := physicalWord k z.1 z.2
  inj' := by
    intro a b h
    apply Prod.ext
    · exact funext fun i => congrFun h (.inl (.inl i))
    · exact oneHot_injective k (congrArg (fun v : Physical k → Bool => v ∘ Sum.inr) h)

theorem state_supported (v : Physical k → Bool) (nz : state k v ≠ 0) : v ∈ Set.range (physicalEmbedding k) := by
  classical
  by_contra outside
  apply nz; unfold state
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro eq; apply outside
  exact ⟨⟨s ∘ Sum.inl,fun i => reflection k (s ∘ Sum.inl) i (positions (pivotMask k) k (s ∘ Sum.inr) i)⟩,eq⟩

/-- The native state's action on an arbitrary remaining matrix factor. -/
theorem sum_physicalWord (f : (Physical k → Bool) → ℂ) :
    (∑ v, state k v * f v) = ∑ a : Fin (k+1) → Bool, ∑ q : Rows k → Position k,
      state k (physicalWord k a q) * f (physicalWord k a q) := by
  classical
  let e := physicalEmbedding k
  have cover := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun v => state k v * f v)
    (by
      intro v _ hv
      have off : state k v = 0 := by
        by_contra ne
        obtain ⟨t,eq⟩ := state_supported k v ne
        exact hv (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,eq⟩)
      rw [off,zero_mul])
  rw [←cover,Finset.sum_map,Fintype.sum_prod_type]
  rfl

end
end DepthReduction.Catalyst.SignResource
