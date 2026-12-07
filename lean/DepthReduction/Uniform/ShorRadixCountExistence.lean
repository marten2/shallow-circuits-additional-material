module

public import DepthReduction.Uniform.ShorOneHotFreshCount
public import DepthReduction.Exact.Threshold

/-! # The existing zero-input count on the actual radix coordinates

This instantiates the native count existence theorem at the growing
copy register. It supplies no source emitter for its circuit witness.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit Exact.WeightFlagBank Exact.WeightFlagDecoder

noncomputable section

/-- The nonuniform zero-input Hamming-weight theorem gives the exact
dirty-target operation required by a radix column, at its own arity and
with its own little-endian result coordinates. -/
theorem radix_weight_exists :
    ∃ C E : ℕ, ∀ b,
      ∃ (A : Paper.Composition.Register) (q : Program ((Copies b ⊕ Out b) ⊕ A.Wire)),
        Clean q writeWeight ∧ depth q ≤ Manuscript.depthBound ∧
        Fintype.card ((Copies b ⊕ Out b) ⊕ A.Wire) ≤ C*(ShorCountPrepRadix.work b+4)^E := by
  obtain ⟨C,E,h⟩ := Exact.exact_hamming_weight
  refine ⟨C,E,fun b => ?_⟩
  let u := ShorCountPrepRadix.work b
  obtain ⟨A,p,⟨z,unit,act⟩,dep,cap⟩ := h u
  let e := ShorOneHotFreshCount.radixChart b
  let place := Equiv.sumCongr e (Equiv.refl A.Wire)
  let q := p.map (Layer.rename place.toEmbedding)
  refine ⟨A,q,⟨z,unit,?_⟩,?_,?_⟩
  · intro ψ
    let ψ' := relabel e.symm ψ
    have clean (φ : Ket (ShorOneHotFreshCount.Logical u)) :
        relabel place (cleanInput (A := A.Wire) φ) = cleanInput (relabel e φ) := rfl
    have cancel : relabel e ψ' = ψ := Manuscript.Kernels.relabel_relabel_symm e _
    have move : oracle (binaryTable (u := u)) ψ' = ψ' ∘ ShorOneHotFreshCount.countMove := by rfl
    change run (p.map (Layer.rename place.toEmbedding)) (cleanInput ψ) = _
    rw [← cancel,← clean,rename_run,act,move]
    have scalar (φ : Ket (ShorOneHotFreshCount.Logical u ⊕ A.Wire)) :
        relabel place (z • φ) = z • relabel place φ := rfl
    rw [scalar,clean,ShorOneHotFreshCount.countMove_radix,cancel]
  · simpa only [q,depth,List.length_map] using dep
  · calc
      _ = Fintype.card (ShorOneHotFreshCount.Logical u ⊕ A.Wire) := (Fintype.card_congr place).symm
      _ ≤ _ := cap

end

end DepthReduction.Uniform.ShorCountPrepColumn
