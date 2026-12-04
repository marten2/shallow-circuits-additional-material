module

public import DepthReduction.Efficient.SmallPaperRows

/-! # Five-clock linear erase for the reindexed paper seed -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaper.Decoder
open Circuit CoherentWrite Bank ResourceEncoding Pairing.PreparationUndo

noncomputable section

section Linear

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
variable (rs : A → Poly B)

abbrev Ports := LinearWriteFast.Ports (LinearWriteFast.linearTerms ∘ rs)

def swap : ((B ⊕ A) ⊕ Ports rs) ≃ ((A ⊕ B) ⊕ Ports rs) :=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

def program : Program ((A ⊕ B) ⊕ Ports rs) :=
  (LinearWriteFast.compileRows (LinearWriteFast.linearTerms ∘ rs)).map (Layer.rename (swap rs).toEmbedding)

theorem program_depth : depth (program rs) = 5 := by
  simpa [program,depth] using LinearWriteFast.rows_depth (LinearWriteFast.linearTerms ∘ rs)

theorem program_reflection : reflectionProgram (program rs) :=
  reflection_rename _ (LinearWriteFast.rows_reflection (LinearWriteFast.linearTerms ∘ rs))

theorem exact_action (lin : ∀ i m, m ∈ rs i → m.length = 1) (ψ : Ket (A ⊕ B)) :
    run (program rs) (cleanInput ψ) = cleanInput (ψ ∘ rightMove (values rs)) := by
  let φ := relabel (Equiv.sumComm A B) ψ
  have split (χ : Ket (B ⊕ A)) :
      relabel (swap rs) (cleanInput χ) = cleanInput (relabel (Equiv.sumComm B A) χ) := rfl
  have recover : relabel (swap rs) (cleanInput φ) = cleanInput ψ := by
    rw [split]
    congr 1
    funext x
    simp [φ,relabel,Function.comp_def]
  have action := LinearWriteFast.poly_rows_action rs lin φ
  rw [program,← recover,rename_run,action,split]
  congr 1
  funext x
  apply congrArg ψ
  funext i
  cases i <;> simp [rightMove,move,controls,Function.comp_def]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem erases (x : Bits A) (y : Bits B) (h : values rs y = x) :
    rightMove (values rs) (Sum.elim x y) = outputWord y := by
  funext i
  cases i with
  | inl i =>
    change xor (x i) (values rs y i) = false
    rw [h, Bool.xor_self]
  | inr i => rfl

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem erasure_involutive : Function.Involutive (rightMove (values rs)) := by
  intro x
  funext i
  cases i <;> simp [rightMove, Function.comp_def]

theorem erase_basis_for (lin : ∀ i m, m ∈ rs i → m.length = 1) (x : Bits A) (y : Bits B) (h : values rs y = x) :
    run (program rs) (cleanInput (NativeBank.basis (Sum.elim x y))) =
      cleanInput (NativeBank.basis (outputWord (A := A) y)) := by
  rw [exact_action _ lin]
  apply congrArg cleanInput
  funext z
  let e := rightMove (values rs)
  let word := Sum.elim x y
  have hh (w : Bits (A ⊕ B)) : e (e w) = w := erasure_involutive rs w
  have key : e z = word ↔ z = e word :=
    ⟨fun he => by rw [← he,hh], fun he => by rw [he,hh]⟩
  rw [← erases rs x y h]
  change NativeBank.basis word (e z) = NativeBank.basis (e word) z
  classical
  by_cases he : z = e word <;> simp [NativeBank.basis,key,he,hh]

end Linear

abbrev Work (k : ℕ) := Ports (readRows k)

instance workEq (k : ℕ) : DecidableEq (Work k) := inferInstance
instance workFinite (k : ℕ) : Fintype (Work k) := inferInstance

def compile (k : ℕ) : Program ((Seed k ⊕ Site k) ⊕ Work k) := program (readRows k)

theorem compile_depth (k : ℕ) : depth (compile k) = 5 := program_depth (readRows k)

theorem compile_reflection (k : ℕ) : reflectionProgram (compile k) := program_reflection (readRows k)

theorem erase_basis {k : ℕ} (c : Coordinates k) (x : Bits (Seed k)) :
    run (compile k) (cleanInput (NativeBank.basis (Sum.elim x (encode c x)))) =
      cleanInput (NativeBank.basis (outputWord (A := Seed k) (encode c x))) :=
  erase_basis_for (readRows k) (linear_read k) x (encode c x) (read_inverse c x)

end
end DepthReduction.Efficient.Factory.SmallPaper.Decoder
