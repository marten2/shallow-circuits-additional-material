module

public import DepthReduction.Uniform.ShorRadixSumTree

/-! # Exact readout of the ordered radix sum tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixSumTree

open Circuit Exact.SumTree Exact.RadixNode

noncomputable section

set_option synthInstance.maxSize 1024

def readLayout (b r h : ℕ) (A : Type) :
    (Leaf b r h ⊕ Scratch b r h) ⊕ Work (2^b) A h ≃ Wire b r h ⊕ Work (2^b) A h :=
  Equiv.sumCongr (split h) (Equiv.refl _)

def readPrep {b r : ℕ} {A : Type} [DecidableEq A]
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A)) (h : ℕ) :
    Program ((Leaf b r h ⊕ Scratch b r h) ⊕ Work (2^b) A h) :=
  (program node h).map (Layer.rename (readLayout b r h A).symm.toEmbedding)

/-- Compute in level order, copy the root, then erase private node values.
The supplied ket is returned along with clean internal work. -/
def readProgram {b r : ℕ} {A : Type} [DecidableEq A]
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A)) (h : ℕ) :
    Program ((Leaf b r h ⊕ Output b r) ⊕ (Scratch b r h ⊕ Work (2^b) A h)) :=
  xorProgram (readPrep node h) ((split h).symm ∘ root h)

theorem readProgram_depth {b r : ℕ} {A : Type} [DecidableEq A]
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A)) (h : ℕ) :
    depth (readProgram node h) ≤ 5 * (h * depth node) + 1 := by
  apply (xorProgram_depth (readPrep node h) ((split h).symm ∘ root h)).trans
  have bound : depth (readPrep node h) ≤ h * depth node := by
    simpa [readPrep, depth] using program_depth node h
  omega

theorem readProgram_work_card (b r h : ℕ) (A : Type) [Fintype A] :
    Fintype.card (Scratch b r h ⊕ Work (2^b) A h) =
      nodes (2^b) h * (r*b + Fintype.card A) := by
  rw [Fintype.card_sum, scratch_card, work_card, Nat.mul_add]

theorem readProgram_exact {b r : ℕ} {A : Type} [DecidableEq A] (ρ : Ket A)
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A))
    (act : ∀ ψ, run node (tensor ψ ρ) = tensor (ψ ∘ radixMove) ρ)
    (h : ℕ) (ψ : Ket (Leaf b r h ⊕ Output b r)) :
    run (readProgram node h) (tensor ψ
      (tensor (NativeBank.basis (fun _ => false)) (resource (2^b) ρ h))) =
    tensor (ψ ∘ xorRoot)
      (tensor (NativeBank.basis (fun _ => false)) (resource (2^b) ρ h)) := by
  let E : Leaf b r h ⊕ Scratch b r h ≃ Wire b r h := split h
  let layout := readLayout b r h A
  let onWords := Equiv.arrowCongr E (Equiv.refl Bool)
  let perm := (onWords.trans (permutation b r h)).trans onWords.symm
  let σ := resource (2^b) ρ h
  have map_tensor (φ : Ket (Wire b r h)) :
      relabel layout.symm (tensor φ σ) = tensor (relabel E.symm φ) σ := rfl
  have prepExact (φ : Ket (Leaf b r h ⊕ Scratch b r h)) :
      run (readPrep node h) (tensor φ σ) = tensor (φ ∘ perm.symm) σ := by
    have hφ : tensor φ σ = relabel layout.symm (tensor (relabel E φ) σ) := by
      rw [map_tensor]
      apply congrArg (fun t => tensor t σ)
      funext v
      apply congrArg φ
      funext i
      simp [Function.comp_def]
    dsimp only [readPrep]
    rw [hφ, rename_run, program_exact ρ node act, map_tensor]
    rfl
  unfold readProgram
  rw [xorProgram_exact _ perm _ σ prepExact]
  apply congrArg (fun φ => tensor (ψ ∘ φ) (tensor (NativeBank.basis (fun _ => false)) σ))
  funext v i
  cases i with
  | inl i => rfl
  | inr j =>
    let x := v ∘ Sum.inl
    have initialized : Sum.elim x (fun _ : Scratch b r h => false) ∘ E.symm =
        initialWord h x := by
      funext k
      obtain ⟨i,rfl⟩ := E.surjective k
      rw [Function.comp_apply, E.symm_apply_apply]
      cases i with
      | inl i => exact (initialize_leaf h x i).symm
      | inr i => exact (initialize_other h x i.val i.property).symm
    change xor (v (.inr j)) (permutation b r h
      (Sum.elim x (fun _ : Scratch b r h => false) ∘ E.symm)
      (E (E.symm (root h j)))) = xor (v (.inr j)) (rootValue h x j)
    rw [initialized, E.apply_symm_apply, permutation_root]

/-- The ordered tree with the actual native digit-loop node.
The column acts with its supplied ket, which is not consumed. -/
theorem nativeReadout {b r : ℕ} {A : Type} [DecidableEq A]
    (column : Program (Exact.RadixColumn.StateWire b ⊕ A)) (ρ : Ket A)
    (act : ∀ ψ, run column (tensor ψ ρ) = tensor (Exact.RadixColumn.result ψ) ρ)
    (h : ℕ) (ψ : Ket (Leaf b r h ⊕ Output b r)) :
    let node := ShorRadixNodeProgram.program r column
    let τ := tensor (NativeBank.basis (fun _ : Exact.RadixNode.Scratch b r => false)) ρ
    let work := tensor (NativeBank.basis (fun _ : Scratch b r h => false)) (resource (2^b) τ h)
    run (readProgram node h) (tensor ψ work) = tensor (ψ ∘ xorRoot) work ∧
      depth (readProgram node h) ≤ 5 * (h * (5*(r*depth column)+1)) + 1 := by
  dsimp only
  refine ⟨readProgram_exact _ _ (ShorRadixNodeProgram.program_exact r column ρ act) h ψ, ?_⟩
  exact (readProgram_depth _ h).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ShorRadixNodeProgram.program_depth r column))) _)

end

end DepthReduction.Uniform.ShorRadixSumTree
