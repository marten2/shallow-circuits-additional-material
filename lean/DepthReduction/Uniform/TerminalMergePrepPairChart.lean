module

public import DepthReduction.Uniform.TerminalMergePrepAlignment

/-! # Transport the prepared pair state to the common copy and retire layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Two placements that agree on data and pair wires agree on every ket
supported on zero in the remaining fresh wires. -/
private theorem relabel_supported_pair {A P T B : Type} (e f : A ⊕ (P ⊕ T) ≃ B)
    (data : ∀ a : A, e (.inl a) = f (.inl a))
    (pair : ∀ p : P, e (.inr (.inl p)) = f (.inr (.inl p)))
    (ψ : Ket A) (η : Ket (P ⊕ T))
    (support : ∀ r : (P ⊕ T) → Bool, η r ≠ 0 → ∀ u : T, r (.inr u) = false) :
    relabel e (tensor ψ η) = relabel f (tensor ψ η) := by
  funext z
  have move (e f : A ⊕ (P ⊕ T) ≃ B)
      (data : ∀ a : A, e (.inl a) = f (.inl a))
      (pair : ∀ p : P, e (.inr (.inl p)) = f (.inr (.inl p)))
      (zero : ∀ t : T, z (e (.inr (.inr t))) = false) :
      ∀ t : T, z (f (.inr (.inr t))) = false := by
    intro t
    obtain ⟨x,hx⟩ := e.surjective (f (.inr (.inr t)))
    rcases x with a | p | u
    · rw [data] at hx
      cases f.injective hx
    · rw [pair] at hx
      cases f.injective hx
    · rw [← hx]
      exact zero u
  let r := fun v : P ⊕ T => z (e (.inr v))
  let s := fun v : P ⊕ T => z (f (.inr v))
  have agree (zr : ∀ t : T, r (.inr t) = false) (zs : ∀ t : T, s (.inr t) = false) : r = s := by
    funext w
    rcases w with p | u
    · exact congrArg z (pair p)
    · rw [zr,zs]
  have work : η r = η s := by
    by_cases hr : η r = 0
    · by_cases hs : η s = 0
      · exact hr.trans hs.symm
      · have zs := support s hs
        exact congrArg η (agree (move f e (fun x => (data x).symm) (fun x => (pair x).symm) zs) zs)
    · have zr := support r hr
      exact congrArg η (agree zr (move e f data pair zr))
  change ψ (fun a => z (e (.inl a))) * η r = ψ (fun a => z (f (.inl a))) * η s
  rw [work]
  congr 2
  funext a
  exact congrArg z (data a)

/-- Inactive retire-wire numbering refines only the terminal subinterval. -/
theorem selectedAlignedAmbient_off_retire (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : Res s.chain)
    (fixed : ¬ (isRetRes s.chain ((resourceRelabel h).symm w) = true ∧
      (Sum.inr ((resourceRelabel h).symm w) : Pos s.chain) ∉ (mergeChain s.chain).wires)) :
    selectedExtractionAmbient s h rows order old inj (.inr w) =
      alignedPrepAmbient s h rows order old inj (.inr w) := by
  change finSumFinEquiv (.inr (extractionFreshNumbering h rows order old inj ((resourceRelabel h).symm w))) = _
  rw [extractionFreshNumbering,extractionRetireNumbering_fixed _ _ _ _ _ _ fixed]
  rfl

theorem pairPreparation_onSelectedChart (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (ψ : Ket s.old.Wire) :
    let η := run (pairsProg s.chain) (NativeBank.basis fun _ => false)
    relabel (alignedPrepAmbient s h rows order old inj) (tensor ψ η) =
      relabel (selectedExtractionAmbient s h rows order old inj) (tensor ψ η) := by
  apply relabel_supported_pair
  · intro a
    rfl
  · intro p
    symm
    apply selectedAlignedAmbient_off_retire
    rintro ⟨hr,_⟩
    rw [← resourceRelabel_isRet h,Equiv.apply_symm_apply] at hr
    cases hr
  · intro r hr
    rw [pairsProg_zero] at hr
    by_cases ok : (∀ x : PassScratch s.chain, r (.inr (.inr (.inr x))) = false) ∧
        (∀ x : Copy s.chain, r (.inr (.inl x)) = false) ∧
        (∀ x : RetT s.chain, r (.inr (.inr (.inl x))) = false)
    · rintro (u | u | u)
      · exact ok.2.1 u
      · exact ok.2.2 u
      · exact ok.1 u
    · exact False.elim (hr (by rw [ite_eq_right ok,mul_zero]))

end

end DepthReduction.Uniform.TerminalMergeReceiver
