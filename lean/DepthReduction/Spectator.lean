module

public import DepthReduction.NativeBank

/-! # Slicing a native program across an untouched spectator register -/

@[expose] public section

namespace DepthReduction.Circuit.Spectator

def slice {I J : Type} (ψ : Ket (I ⊕ J)) (b : J → Bool) : Ket I :=
  fun x => ψ (Sum.elim x b)

theorem parallel_slice {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    (p : Program I) (ψ : Ket (I ⊕ J)) (b : J → Bool) :
    slice (run (parallel p ([] : Program J)) ψ) b = run p (slice ψ b) := by
  classical
  have split : ψ = ∑ t : J → Bool, tensor (slice ψ t) (NativeBank.basis t) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,slice,mul_ite,recover]
  funext x
  change run _ ψ (Sum.elim x b) = _
  conv_lhs => rw [← linearRun_apply,split,map_sum]
  simp only [Finset.sum_apply,linearRun_apply,parallel_run,run_nil,tensor,NativeBank.basis,mul_ite,mul_one,mul_zero]
  change (∑ t : J → Bool, if b = t then run p (slice ψ t) x else 0) = _
  rw [Finset.sum_eq_single b]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · simp

def rightSlice {I J : Type} (ψ : Ket (I ⊕ J)) (a : I → Bool) : Ket J :=
  fun y => ψ (Sum.elim a y)

theorem parallel_right_slice {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]
    (p : Program J) (ψ : Ket (I ⊕ J)) (a : I → Bool) :
    rightSlice (run (parallel ([] : Program I) p) ψ) a = run p (rightSlice ψ a) := by
  classical
  have split : ψ = ∑ t : I → Bool, tensor (NativeBank.basis t) (rightSlice ψ t) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,rightSlice,ite_mul,recover]
  funext y
  change run _ ψ (Sum.elim a y) = _
  conv_lhs => rw [← linearRun_apply,split,map_sum]
  simp only [Finset.sum_apply,linearRun_apply,parallel_run,run_nil,tensor,NativeBank.basis,ite_mul,one_mul,zero_mul]
  change (∑ t : I → Bool, if a = t then run p (rightSlice ψ t) y else 0) = _
  rw [Finset.sum_eq_single a]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · simp

end DepthReduction.Circuit.Spectator
