module

public import DepthReduction.ResourceEncoding
public import DepthReduction.CatalystEncoding

/-! # Native preparation of the paper's one-hot sign catalyst

A site chooses one of its nonempty subset registers as the dependent register.
The binary seed and all lookup workspace return to zero.
-/

@[expose] public section

namespace DepthReduction.Catalyst.Encoding
open Circuit NativeBank

variable {I : Type} [Fintype I] [DecidableEq I] (pivot : I) (k : ℕ)

noncomputable def embedding : (Input pivot k → Bool) ↪ (Output I k → Bool) :=
  ⟨encode pivot k,encode_injective pivot k⟩

noncomputable local instance physicalEq : DecidableEq ((Input pivot k ⊕ Output I k) ⊕ ResourceEncoding.Work (embedding pivot k)) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Input pivot k ⊕ Output I k))) (ResourceEncoding.workEq _)

noncomputable def prepare := ResourceEncoding.prepare (embedding pivot k) (.inl ())

theorem prepare_exact :
    run (prepare pivot k) (cleanInput (cleanInput (A := Output I k) (basis fun _ : Input pivot k => false))) =
      cleanInput (tensor (basis fun _ : Input pivot k => false) (imageState pivot k)) := by
  rw [prepare,ResourceEncoding.prepare_exact]
  apply congrArg cleanInput
  funext v
  classical
  have key (x : Input pivot k → Bool) :
      v = ResourceEncoding.outputWord (A := Input pivot k) (embedding pivot k x) ↔
        (v ∘ Sum.inl = fun _ => false) ∧ encode pivot k x = v ∘ Sum.inr := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨h,t⟩; funext i; cases i with
      | inl i => exact congrFun h i
      | inr i => exact (congrFun t i).symm
  by_cases z : v ∘ Sum.inl = (fun _ => false)
  · simp [tensor,imageState,Finset.sum_apply,basis,key,z,mul_ite]
  · simp [tensor,Finset.sum_apply,basis,key,z]

theorem prepare_resources :
    let m := Fintype.card (Input pivot k) + Fintype.card (Output I k)
    depth (prepare pivot k) ≤ 6 + 2*(74*(m+1)+14) ∧
    Fintype.card ((Input pivot k ⊕ Output I k) ⊕ ResourceEncoding.Work (embedding pivot k)) ≤
      2*m + 2*(m*3^m*(2*(m+1)+1)) := by
  obtain ⟨dep,wid⟩ := ResourceEncoding.resources (embedding pivot k)
  refine ⟨?_,wid⟩
  rw [prepare,ResourceEncoding.prepare_depth]
  omega

end DepthReduction.Catalyst.Encoding
