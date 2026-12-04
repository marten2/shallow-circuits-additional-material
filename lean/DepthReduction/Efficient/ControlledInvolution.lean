module

public import DepthReduction.Efficient.ControlledSwap
public import DepthReduction.Efficient.InvolutionPairs

/-! # An involution selected by a Boolean parity

The smaller endpoint indexes each moving orbit. Its two wires undergo
one controlled transposition, while fixed points remain untouched.
-/

@[expose] public section

namespace DepthReduction.Efficient.ControlledInvolution

open Circuit InvolutionPairs
set_option synthInstance.maxSize 4096

variable {C A : Type} [LinearOrder A] (f : A → A)

abbrev Local := ControlledSwap.Raw (C ⊕ Fixed f) (Lower f)

def split : Local (C := C) f ≃ C ⊕ ((Lower f ⊕ Lower f) ⊕ Fixed f) where
  toFun
    | .inl (.inl (.inl c)) => .inl c
    | .inl (.inl (.inr a)) => .inr (.inr a)
    | .inl (.inr a) => .inr (.inl (.inl a))
    | .inr a => .inr (.inl (.inr a))
  invFun
    | .inl c => .inl (.inl (.inl c))
    | .inr (.inr a) => .inl (.inl (.inr a))
    | .inr (.inl (.inl a)) => .inl (.inr a)
    | .inr (.inl (.inr a)) => .inr a
  left_inv := by rintro (((c | a) | a) | a) <;> rfl
  right_inv := by rintro (c | ((a | a) | a)) <;> rfl

def aligned (hf : Function.Involutive f) : Local (C := C) f ≃ C ⊕ A :=
  (split f).trans (Equiv.sumCongr (Equiv.refl C) (layout f hf))

def swapRows (xs : List C) (_ : Lower f) : List (C ⊕ Fixed f) :=
  xs.map Sum.inl

def fire (xs : List C) (x : C ⊕ A → Bool) : Bool :=
  Junction.parity (xs.map (x ∘ Sum.inl))

/-- When the parity is set, read each active coordinate at its partner. -/
def moved (xs : List C) (x : C ⊕ A → Bool) : C ⊕ A → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun a => x (.inr (if fire xs x then f a else a)))

omit [LinearOrder A] in
theorem moved_involutive (hf : Function.Involutive f) (xs : List C) :
    Function.Involutive (moved f xs) := by
  intro x
  have invariant : fire xs (moved f xs x) = fire xs x := rfl
  funext w
  cases w with
  | inl c => rfl
  | inr a =>
    change moved f xs x (.inr (if fire xs (moved f xs x) then f a else a)) = x (.inr a)
    rw [invariant]
    cases h : fire xs x
    · simp [moved, h]
    · simp [moved, h, hf a]

private theorem moved_local (hf : Function.Involutive f) (xs : List C) (x : C ⊕ A → Bool) :
    ControlledSwap.moved (swapRows f xs) (x ∘ aligned f hf) =
      moved f xs x ∘ aligned f hf := by
  have sel (a : Lower f) :
      ControlledSwap.fire (swapRows f xs) (x ∘ aligned f hf) a = fire xs x := by
    simp [ControlledSwap.fire, fire, swapRows, List.map_map, Function.comp_def, aligned, split]
  funext i
  rcases i with ((c | a) | a) | a
  · rfl
  · change x (.inr a.val) =
      x (.inr (if fire xs x then f a.val else a.val))
    simp [a.property]
  · change (if ControlledSwap.fire (swapRows f xs) (x ∘ aligned f hf) a then
        x (.inr (f a.val)) else x (.inr a.val)) =
      x (.inr (if fire xs x then f a.val else a.val))
    rw [sel]
    cases fire xs x <;> rfl
  · change (if ControlledSwap.fire (swapRows f xs) (x ∘ aligned f hf) a then
        x (.inr a.val) else x (.inr (f a.val))) =
      x (.inr (if fire xs x then f (f a.val) else f a.val))
    rw [sel, hf]
    cases fire xs x <;> rfl

variable [DecidableEq C] [Fintype C] [Fintype A]

abbrev Work (xs : List C) := ControlledSwap.Work (swapRows f xs)

def placed (hf : Function.Involutive f) (xs : List C) :
    Local (C := C) f ⊕ Work f xs ≃ (C ⊕ A) ⊕ Work f xs :=
  Equiv.sumCongr (aligned f hf) (Equiv.refl _)

noncomputable def compile (hf : Function.Involutive f) (xs : List C) :
    Program ((C ⊕ A) ⊕ Work f xs) :=
  (ControlledSwap.compile (swapRows f xs)).map (Layer.rename (placed f hf xs).toEmbedding)

theorem exact_action (hf : Function.Involutive f) (xs : List C) (ψ : Ket (C ⊕ A)) :
    run (compile f hf xs) (cleanInput ψ) =
      cleanInput (fun x => ψ (moved f xs x)) := by
  let e := aligned (C := C) f hf
  let φ := relabel e.symm ψ
  have placedClean (k : Ket (Local (C := C) f)) :
      relabel (placed f hf xs) (cleanInput k) = cleanInput (relabel e k) := by funext x; rfl
  have restore : relabel e φ = ψ := by
    funext x
    simp [φ, relabel, Function.comp_def]
  have ready : cleanInput (A := Work f xs) ψ = relabel (placed f hf xs) (cleanInput φ) := by
    rw [placedClean, restore]
  rw [compile, ready, rename_run, ControlledSwap.exact_action, placedClean]
  apply congrArg cleanInput
  funext x
  change ψ (ControlledSwap.moved (swapRows f xs) (x ∘ e) ∘ e.symm) = _
  rw [moved_local f hf xs]
  apply congrArg ψ
  funext j
  change moved f xs x (e (e.symm j)) = _
  rw [e.apply_symm_apply]

theorem compile_depth (hf : Function.Involutive f) (xs : List C) :
    depth (compile f hf xs) = 13 := by
  simpa only [compile, depth, List.length_map] using ControlledSwap.compile_depth (swapRows f xs)

noncomputable def before (hf : Function.Involutive f) (xs : List C) :
    Program ((C ⊕ A) ⊕ Work f xs) :=
  (ControlledSwap.before (swapRows f xs)).map (Layer.rename (placed f hf xs).toEmbedding)

noncomputable def after (hf : Function.Involutive f) (xs : List C) :
    Program ((C ⊕ A) ⊕ Work f xs) :=
  (ControlledSwap.after (swapRows f xs)).map (Layer.rename (placed f hf xs).toEmbedding)

noncomputable def clock (hf : Function.Involutive f) (xs : List C) :
    Layer ((C ⊕ A) ⊕ Work f xs) :=
  (ControlledSwap.clock (swapRows f xs)).rename (placed f hf xs).toEmbedding

theorem compile_split (hf : Function.Involutive f) (xs : List C) :
    compile f hf xs = before f hf xs ++ [clock f hf xs] ++ after f hf xs := by
  simp [compile, before, after, clock, ControlledSwap.compile_split]

theorem before_clifford (hf : Function.Involutive f) (xs : List C) :
    GeneralClifford.IsClifford (before f hf xs) :=
  CubicStage.map_clifford _ (ControlledSwap.before_clifford _)

theorem after_clifford (hf : Function.Involutive f) (xs : List C) :
    GeneralClifford.IsClifford (after f hf xs) :=
  CubicStage.map_clifford _ (ControlledSwap.after_clifford _)

omit [Fintype C] in
theorem clock_only_T (hf : Function.Involutive f) (xs : List C) (g : Gate ((C ⊕ A) ⊕ Work f xs))
    (hg : g ∈ (clock f hf xs).gates) : ∃ i, g = .T i := by
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,rfl⟩ := ControlledSwap.clock_only_T _ g' hg'
  exact ⟨_,rfl⟩

omit [DecidableEq C] [Fintype C] in
theorem work_width (xs : List C) :
    Fintype.card (Work f xs) ≤ 196 * (Fintype.card (Lower f) * xs.length) := by
  simpa [swapRows, CoherentWrite.controls] using ControlledSwap.work_width (swapRows f xs)

end DepthReduction.Efficient.ControlledInvolution
