module

public import DepthReduction.NativeBank

/-! # Sequential composition on a shared data register with fresh workspace -/

@[expose] public section

namespace DepthReduction.Circuit
variable {L A B : Type*} [DecidableEq L] [DecidableEq A] [DecidableEq B]
variable [Fintype A] [Fintype B]

def appendWork (p : Program (L ⊕ A)) : Program (L ⊕ (A ⊕ B)) :=
  (parallel p ([] : Program B)).map (Layer.rename (Equiv.sumAssoc L A B).toEmbedding)

def swapWork : L ⊕ (A ⊕ B) ≃ L ⊕ (B ⊕ A) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] in
private theorem append_input (ψ : Ket L) :
    relabel (Equiv.sumAssoc L A B)
      (tensor (cleanInput (A := A) ψ) (NativeBank.basis (fun _ : B => false))) = cleanInput ψ := by
  classical
  funext v
  have right : (fun j : B => v (.inr (.inr j))) = (fun _ => false) ↔ ∀ j, v (.inr (.inr j)) = false :=
    funext_iff
  simp only [relabel,tensor,NativeBank.basis,cleanInput,Function.comp_def,Equiv.sumAssoc_apply_inl_inl,
    Equiv.sumAssoc_apply_inl_inr,Equiv.sumAssoc_apply_inr]
  by_cases ha : ∀ a : A, v (.inr (.inl a)) = false <;>
    by_cases hb : ∀ b : B, v (.inr (.inr b)) = false <;> simp [right,ha,hb]

private theorem append_action (p : Program (L ⊕ A)) (U : Ket L → Ket L)
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ)) (ψ : Ket L) :
    run (appendWork (B := B) p) (cleanInput ψ) = cleanInput (U ψ) := by
  rw [← append_input (A := A) (B := B),appendWork,rename_run,parallel_run,h,run_nil,append_input]

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] in
private theorem swap_input (ψ : Ket L) :
    relabel (swapWork (L := L) (A := A) (B := B)) (cleanInput ψ) = cleanInput ψ := by
  funext v
  change (if ∀ j : A ⊕ B, v (.inr j.swap) = false then _ else 0) = if ∀ j, v (.inr j) = false then _ else 0
  have h : (∀ j : A ⊕ B, v (.inr j.swap) = false) ↔ ∀ j, v (.inr j) = false :=
    ⟨fun h j => by simpa using h j.swap, fun h j => h j.swap⟩
  simp only [h]; rfl

def onSharedData (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) : Program (L ⊕ (A ⊕ B)) :=
  appendWork p ++ (appendWork q).map (Layer.rename swapWork.toEmbedding)

theorem onSharedData_exact (p : Program (L ⊕ A)) (q : Program (L ⊕ B))
    (U V : Ket L → Ket L) (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (V ψ)) (ψ : Ket L) :
    run (onSharedData p q) (cleanInput ψ) = cleanInput (V (U ψ)) := by
  rw [onSharedData,run_append,append_action p U hp,← swap_input (A := B) (B := A) (U ψ),
    rename_run,append_action q V hq, swap_input]

omit [Fintype A] [Fintype B] in
theorem onSharedData_depth (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) :
    depth (onSharedData p q) = depth p + depth q := by
  simp only [onSharedData,appendWork,depth,List.length_append,List.length_map]
  have h₁ := parallel_depth p ([] : Program B)
  have h₂ := parallel_depth q ([] : Program A)
  simp [depth] at h₁ h₂
  rw [h₁,h₂]

/-- Execute the right program first while keeping the same workspace layout. -/
def onSharedDataReverse (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) : Program (L ⊕ (A ⊕ B)) :=
  (appendWork q).map (Layer.rename swapWork.toEmbedding) ++ appendWork p

theorem onSharedDataReverse_exact (p : Program (L ⊕ A)) (q : Program (L ⊕ B))
    (U V : Ket L → Ket L) (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (V ψ)) (ψ : Ket L) :
    run (onSharedDataReverse p q) (cleanInput ψ) = cleanInput (U (V ψ)) := by
  rw [onSharedDataReverse,run_append,← swap_input (A := B) (B := A) ψ,
    rename_run,append_action q V hq, swap_input,append_action p U hp]

omit [Fintype A] [Fintype B] in
private theorem appendWork_append (p q : Program (L ⊕ A)) :
    appendWork (B := B) (p ++ q) = appendWork p ++ appendWork q := by
  have pad (v : Program (L ⊕ A)) : parallel v ([] : Program B) = v.map (parallelLayer · idle) := by
    cases v <;> rfl
  simp [appendWork,pad,List.map_append]

/-- A reverse shared-data circuit can cancel on the clean subspace even
when its component programs have a different action on nonzero workspace. -/
theorem onSharedDataReverse_cancel (p p' : Program (L ⊕ A)) (q q' : Program (L ⊕ B))
    (U : Ket L → Ket L) (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ))
    (undoP : ∀ ψ, run p' (run p (cleanInput ψ)) = cleanInput ψ)
    (undoQ : ∀ ψ, run q' (run q (cleanInput ψ)) = cleanInput ψ) (ψ : Ket L) :
    run (onSharedDataReverse p' q') (run (onSharedData p q) (cleanInput ψ)) = cleanInput ψ := by
  have pCancel (φ : Ket L) := append_action (B := B) (p++p') id
    (fun v => by rw [run_append,undoP]; rfl) φ
  have qCancel (φ : Ket L) := append_action (B := A) (q++q') id
    (fun v => by rw [run_append,undoQ]; rfl) φ
  simp only [onSharedData,onSharedDataReverse,run_append]
  rw [append_action p U hp,← run_append ((appendWork q).map (Layer.rename swapWork.toEmbedding))
    ((appendWork q').map (Layer.rename swapWork.toEmbedding)),← List.map_append,← appendWork_append,
    ← swap_input (A := B) (B := A) (U ψ),rename_run,qCancel,id_eq,swap_input,
    ← append_action p U hp,← run_append,← appendWork_append,pCancel]
  rfl

omit [Fintype A] [Fintype B] in
theorem onSharedDataReverse_depth (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) :
    depth (onSharedDataReverse p q) = depth q + depth p := by
  simp only [onSharedDataReverse,appendWork,depth,List.length_append,List.length_map]
  have h₁ := parallel_depth p ([] : Program B)
  have h₂ := parallel_depth q ([] : Program A)
  simp [depth] at h₁ h₂
  rw [h₁,h₂]

omit [DecidableEq L] [DecidableEq A] in
theorem clean_tensor (φ : Ket L) :
    cleanInput (A := A) φ = tensor φ (NativeBank.basis (fun _ : A => false)) := by
  classical
  funext v
  have e : v ∘ Sum.inr = (fun _ : A => false) ↔ ∀ j, v (.inr j) = false := funext_iff
  simp [cleanInput, tensor, NativeBank.basis, e, mul_ite]

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] in
theorem nested_input (ψ : Ket L) :
    relabel (Equiv.sumAssoc L A B) (cleanInput (A := B) (cleanInput (A := A) ψ)) = cleanInput ψ := by
  rw [clean_tensor (A := B),append_input]

/-- Run a logical boundary layer without touching private workspace. -/
theorem logical_action (q : Program L) (ψ : Ket L) :
    run (parallel q ([] : Program A)) (cleanInput ψ) = cleanInput (run q ψ) := by
  rw [clean_tensor,parallel_run,run_nil,← clean_tensor]

end DepthReduction.Circuit
