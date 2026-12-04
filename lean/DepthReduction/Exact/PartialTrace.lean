module

public import DepthReduction.Exact.TraceNorm

/-! # Finite partial trace on arbitrary operators -/

@[expose] public section

namespace DepthReduction.Exact.ChannelComparison

open scoped BigOperators
noncomputable section

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]

/-- Trace out the second register in the specified basis layout. -/
def partialTrace (e : α × β ≃ κ) (X : Matrix κ κ ℂ) : Matrix α α ℂ :=
  fun i j => ∑ b, X (e (i,b)) (e (j,b))

def layoutSlice (e : α × β ≃ κ) (v : Vec κ) (b : β) : Vec α :=
  WithLp.toLp 2 (fun i => v (e (i,b)))

theorem norm_sq_layoutSlice (e : α × β ≃ κ) (v : Vec κ) :
    ∑ b, ‖layoutSlice e v b‖^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,layoutSlice]
  rw [← e.sum_comp (fun i => ‖v i‖ ^ 2),Fintype.sum_prod_type,Finset.sum_comm]

theorem partialTrace_sub (e : α × β ≃ κ) (X Y : Matrix κ κ ℂ) :
    partialTrace e (X-Y) = partialTrace e X - partialTrace e Y := by
  ext i j
  simp [partialTrace,Finset.sum_sub_distrib]

private def sliceTerms (e : α × β ≃ κ) (xs : List (Term κ)) : List (Term α) :=
  xs.flatMap fun (u,v) => Finset.univ.toList.map fun b => (layoutSlice e u b,layoutSlice e v b)

private theorem assemble_sliceTerms (e : α × β ≃ κ) (xs : List (Term κ)) :
    assemble (sliceTerms e xs) = partialTrace e (assemble xs) := by
  induction xs with
  | nil => ext i j; simp [sliceTerms,assemble,partialTrace]
  | cons uv xs ih =>
    rcases uv with ⟨u,v⟩
    change assemble ((Finset.univ.toList.map fun b => (layoutSlice e u b,layoutSlice e v b)) ++
      sliceTerms e xs) = partialTrace e (outer u v + assemble xs)
    simp only [assemble,List.map_append,List.sum_append,List.map_map,Finset.sum_map_toList]
    change (∑ b, outer (layoutSlice e u b) (layoutSlice e v b)) +
      assemble (sliceTerms e xs) = _
    rw [ih]
    change _ = partialTrace e (outer u v + assemble xs)
    ext i j
    simp [partialTrace,Finset.sum_add_distrib,outer,Matrix.vecMulVec_apply,layoutSlice]

private theorem weight_sliceTerms_le (e : α × β ≃ κ) (xs : List (Term κ)) :
    weight (sliceTerms e xs) ≤ weight xs := by
  induction xs with
  | nil => simp [sliceTerms,weight]
  | cons uv xs ih =>
    rcases uv with ⟨u,v⟩
    change weight ((Finset.univ.toList.map fun b => (layoutSlice e u b,layoutSlice e v b)) ++
      sliceTerms e xs) ≤ ‖u‖*‖v‖+weight xs
    simp only [weight,List.map_append,List.sum_append,List.map_map,Finset.sum_map_toList]
    apply add_le_add _ ih
    change (∑ b, ‖layoutSlice e u b‖ * ‖layoutSlice e v b‖) ≤ ‖u‖ * ‖v‖
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
    rw [mul_pow,← norm_sq_layoutSlice e u,← norm_sq_layoutSlice e v]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The trace norm contracts under register discard, even for
non-Hermitian inputs and with an arbitrary retained reference. -/
theorem partialTrace_traceNorm_le [DecidableEq α] [DecidableEq κ] (e : α × β ≃ κ) (X : Matrix κ κ ℂ) :
    traceNorm (partialTrace e X) ≤ traceNorm X := by
  rw [← projectiveCost_eq_traceNorm,← projectiveCost_eq_traceNorm]
  obtain ⟨xs,hxs⟩ := exists_decomposition X
  apply le_csInf (show {c | ∃ ys : List (Term κ), assemble ys = X ∧ weight ys = c}.Nonempty from
    ⟨weight xs,xs,hxs,rfl⟩)
  rintro _ ⟨ys,hy,rfl⟩
  exact (csInf_le (costs_bounded _) ⟨_,by rw [assemble_sliceTerms,hy],rfl⟩).trans
    (weight_sliceTerms_le e ys)

end
end DepthReduction.Exact.ChannelComparison
