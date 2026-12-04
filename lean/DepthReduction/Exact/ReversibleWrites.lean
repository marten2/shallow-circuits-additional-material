module

public import DepthReduction.Reversible

/-! # In-place construction from exact forward and inverse XOR writes -/

@[expose] public section

namespace DepthReduction.Exact.ReversibleWrites

open Circuit Circuit.CoherentWrite Circuit.Reversible

variable {A : Type} [DecidableEq A] [Fintype A]

/-- Combine two clean XOR writes of inverse functions with a register swap. -/
def ofWrites {S T : Type} [DecidableEq S] [DecidableEq T]
    (p : Program ((A ⊕ A) ⊕ S)) (q : Program ((A ⊕ A) ⊕ T)) (s : Program (A ⊕ A)) :
    Program (A ⊕ (A ⊕ (S ⊕ T))) :=
  (onSharedData (p ++ parallel s ([] : Program S)) q).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

/-- Clean XOR writes and their inverse give a clean in-place circuit.
The supplied swap can be any exact implementation of register exchange. -/
theorem ofWrites_exact {S T : Type} [DecidableEq S] [DecidableEq T] [Fintype S] [Fintype T]
    (p : Program ((A ⊕ A) ⊕ S)) (q : Program ((A ⊕ A) ⊕ T)) (s : Program (A ⊕ A))
    (f g : Bits A → Bits A) (inv : Function.LeftInverse g f) (sur : Function.RightInverse g f)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ move f controls))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ move g controls))
    (hs : ∀ ψ, run s ψ = ψ ∘ swapWord) (ψ : Ket A) :
    run (ofWrites p q s) (cleanInput ψ) = cleanInput (ψ ∘ g) := by
  let M (h : Bits A → Bits A) := move h controls
  let φ := cleanInput (A := A) ψ
  have step (χ : Ket (A ⊕ A)) :
      run (p ++ parallel s ([] : Program S)) (cleanInput χ) =
        cleanInput (χ ∘ M f ∘ swapWord) := by
    rw [run_append, hp, logical_action, hs]
    rfl
  have core : run (onSharedData (p ++ parallel s ([] : Program S)) q) (cleanInput φ) =
      cleanInput (φ ∘ M f ∘ swapWord ∘ M g) := onSharedData_exact _ _ _ _ step hq φ
  rw [ofWrites, ← nested_input (A := A) (B := S ⊕ T) ψ, rename_run, core,
    ← nested_input (A := A) (B := S ⊕ T) (ψ ∘ g)]
  apply congrArg (relabel _)
  apply congrArg (cleanInput (A := S ⊕ T))
  funext x
  let data := x ∘ Sum.inl
  let aux := x ∘ Sum.inr
  let old := fun a => xor (aux a) (g data a)
  have left : (M f (swapWord (M g x))) ∘ Sum.inl = old := by
    funext a; simp [M,move,controls,old,data,aux,swapWord,Function.comp_def]
  have right (a : A) : M f (swapWord (M g x)) (.inr a) = xor (data a) (f old a) := by
    simp [M,move,controls,swapWord,data,old,aux,Function.comp_def]
  have empty : (∀ a, M f (swapWord (M g x)) (.inr a) = false) ↔ ∀ a, aux a = false := by
    constructor
    · intro h
      have eq : f old = data := by
        funext a; have hh := h a; rw [right] at hh
        cases h₁ : data a <;> cases h₂ : f old a <;> simp_all
      have he : old = g data := (inv old).symm.trans (congrArg (g) eq)
      intro a; have hh := congrFun he a
      change xor (aux a) _ = _ at hh
      cases h₁ : aux a <;> cases h₂ : g data a <;> simp_all
    · intro h
      have he : old = g data := by funext a; simp [old,h]
      intro a; simp [right,he,sur data]
  change (if ∀ a, M f (swapWord (M g x)) (.inr a) = false then ψ _ else 0) =
    if ∀ a, aux a = false then ψ (g data) else 0
  by_cases h : ∀ a, aux a = false
  · have he : old = g data := by funext a; simp [old,h]
    simp [empty,h,left,he]
  · simp [empty,h]

end DepthReduction.Exact.ReversibleWrites
