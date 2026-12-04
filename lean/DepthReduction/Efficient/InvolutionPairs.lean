module

public import Mathlib.Order.Basic
public import Mathlib.Logic.Equiv.Basic

/-! # Wiring a controlled involution as disjoint swaps -/

@[expose] public section
namespace DepthReduction.Efficient.InvolutionPairs

variable {A : Type} [LinearOrder A] (f : A → A)

abbrev Lower := {a : A // a < f a}
abbrev Fixed := {a : A // f a = a}

def locate (hf : Function.Involutive f) (a : A) : (Lower f ⊕ Lower f) ⊕ Fixed f :=
  if h : a < f a then .inl (.inl ⟨a,h⟩)
  else if h' : f a < a then .inl (.inr ⟨f a, by simpa only [hf a] using h'⟩)
  else .inr ⟨a, le_antisymm (le_of_not_gt h) (le_of_not_gt h')⟩

/-- Each moving orbit is addressed by its smaller endpoint. Fixed points
are kept outside the matching layer. -/
def layout (hf : Function.Involutive f) : (Lower f ⊕ Lower f) ⊕ Fixed f ≃ A where
  toFun := Sum.elim (Sum.elim Subtype.val (f ∘ Subtype.val)) Subtype.val
  invFun := locate f hf
  left_inv := by
    rintro ((a|a)|a)
    · simp [locate,a.property]
    · have h : ¬ f a.val < f (f a.val) := by
        rw [hf]
        exact not_lt_of_gt a.property
      have h' : f (f a.val) < f a.val := by rw [hf]; exact a.property
      simp [locate,h,h']
      exact Subtype.ext (hf a.val)
    · have h : ¬ a.val < f a.val := by simp [a.property]
      have h' : ¬ f a.val < a.val := by simp [a.property]
      simp [locate,h,h']
  right_inv := by
    intro a
    by_cases h : a < f a
    · simp [locate,h]
    · by_cases h' : f a < a
      · simpa [locate,h,h'] using hf a
      · simp [locate,h,h']

def swapPairs : (Lower f ⊕ Lower f) ⊕ Fixed f → (Lower f ⊕ Lower f) ⊕ Fixed f :=
  Sum.elim (Sum.inl ∘ Sum.swap) Sum.inr

theorem layout_swap (hf : Function.Involutive f) (a : (Lower f ⊕ Lower f) ⊕ Fixed f) :
    layout f hf (swapPairs f a) = f (layout f hf a) := by
  rcases a with (a|a)|a
  · rfl
  · exact (hf a.val).symm
  · exact a.property.symm

end DepthReduction.Efficient.InvolutionPairs
