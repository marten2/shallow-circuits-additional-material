module

public import DepthReduction.Uniform.TerminalMergePrepWriteEmit

/-! # Numerical prefix and clean-suffix embeddings -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalOrigins TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Split the full allocation into its numerical prefix and remaining wires. -/
def writePrefixLayout (n N : ℕ) (fits : n ≤ N) : Fin n ⊕ Fin (N-n) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] theorem writePrefixLayout_left_val (n N : ℕ) (fits : n ≤ N) (x : Fin n) :
    (writePrefixLayout n N fits (.inl x)).val = x.val := rfl

@[simp] theorem writePrefixLayout_right_val (n N : ℕ) (fits : n ≤ N) (x : Fin (N-n)) :
    (writePrefixLayout n N fits (.inr x)).val = n+x.val := rfl

theorem writePrefixClean_iff {n N : ℕ} (fits : n ≤ N) (x : Fin N → Bool) :
    (∀ a : Fin (N-n), x (writePrefixLayout n N fits (.inr a)) = false) ↔
      ∀ a : Fin N, n ≤ a.val → x a = false := by
  constructor
  · intro h a after
    let j : Fin (N-n) := ⟨a.val-n,by omega⟩
    exact (show writePrefixLayout n N fits (.inr j) = a from Fin.ext (by
      rw [writePrefixLayout_right_val]
      change n+(a.val-n) = a.val
      omega)) ▸ h j
  · intro h a
    apply h
    rw [writePrefixLayout_right_val]
    omega

/-- Any ket supported on zero throughout a numerical suffix has exactly
the standard clean-input representation at that cut. -/
theorem writePrefix_factor {n N : ℕ} (fits : n ≤ N) (ξ : Ket (Fin N))
    (clean : ∀ x (a : Fin N), n ≤ a.val → x a = true → ξ x = 0) :
    ∃ ψ : Ket (Fin n), ξ = relabel (writePrefixLayout n N fits) (cleanInput ψ) := by
  let e := writePrefixLayout n N fits
  let ψ : Ket (Fin n) := fun x => ξ (Sum.elim x (fun _ => false) ∘ e.symm)
  refine ⟨ψ,funext fun x => ?_⟩
  have eq (h : ∀ a : Fin (N-n), x (e (.inr a)) = false) :
      Sum.elim (x ∘ e ∘ Sum.inl) (fun _ => false) ∘ e.symm = x := by
    funext a
    obtain ⟨v,rfl⟩ := e.surjective a
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases v with
    | inl a => rfl
    | inr j => exact (h j).symm
  change ξ x = cleanInput ψ (x ∘ e)
  by_cases zero : ∀ a : Fin (N-n), x (e (.inr a)) = false
  · simp only [cleanInput,Function.comp_apply,ite_eq_left zero]
    exact (congrArg ξ (eq zero)).symm
  · simp only [cleanInput,Function.comp_apply,ite_eq_right zero]
    obtain ⟨a,ha⟩ := not_forall.mp zero
    have right : n ≤ (e (.inr a)).val := by rw [writePrefixLayout_right_val]; omega
    exact clean x _ right (Bool.eq_true_of_not_eq_false ha)


end

end DepthReduction.Uniform.TerminalMergeReceiver
