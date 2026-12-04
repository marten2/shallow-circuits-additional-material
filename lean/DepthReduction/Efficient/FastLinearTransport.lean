module

public import DepthReduction.LinearWriteFast
public import DepthReduction.LinearNetwork
public import DepthReduction.ResourceEncoding

/-! # A reversible linear map into the other data register

Copy the result and erase the old input with the inverse map. The next
circuit uses the result where it lands, so there is no swap clock.
-/

@[expose] public section

namespace DepthReduction.Efficient.FastLinearTransport
open Circuit CoherentWrite LinearNetwork ResourceEncoding

variable {A : Type} [DecidableEq A] [Fintype A]

noncomputable abbrev sources (F : Map A) := LinearWriteFast.linearTerms ∘ rows F
abbrev Ports (F : Map A) := LinearWriteFast.Ports (sources F)

noncomputable def leftWrite (F : Map A) : Program ((A ⊕ A) ⊕ Ports F) :=
  LinearWriteFast.compileRows (sources F)

def swap (A W : Type) : (A ⊕ A) ⊕ W ≃ (A ⊕ A) ⊕ W :=
  Equiv.sumCongr (Equiv.sumComm A A) (Equiv.refl W)

noncomputable def rightWrite (F : Map A) : Program ((A ⊕ A) ⊕ Ports F) :=
  (leftWrite F).map (Layer.rename (swap A (Ports F)).toEmbedding)

theorem row_values (F : Map A) (x : Bits A) : values (rows F) x = backward F x := by
  apply encode_inj
  rw [LinearNetwork.rows_correct,encode_backward]

theorem left_write (F : Map A) (ψ : Ket (A ⊕ A)) :
    run (leftWrite F) (cleanInput ψ) = cleanInput (ψ ∘ leftMove (backward F)) := by
  have row (j : A) (t : List A) (ht : t ∈ rows F j) : t.length = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    rfl
  rw [leftWrite,LinearWriteFast.poly_rows_action _ row]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext j
  cases j <;> simp [leftMove,move,controls,row_values]

omit [DecidableEq A] [Fintype A] in
private theorem swap_clean {W : Type} [Fintype W] (ψ : Ket (A ⊕ A)) :
    relabel (swap A W) (cleanInput ψ) =
      cleanInput (relabel (Equiv.sumComm A A) ψ) := rfl

theorem right_write (F : Map A) (ψ : Ket (A ⊕ A)) :
    run (rightWrite F) (cleanInput ψ) = cleanInput (ψ ∘ rightMove (backward F)) := by
  let φ := relabel (Equiv.sumComm A A) ψ
  have recover : relabel (swap A (Ports F)) (cleanInput φ) = cleanInput ψ := by
    rw [swap_clean]
    apply congrArg cleanInput
    funext x
    simp [φ,relabel,Function.comp_def]
  rw [rightWrite,← recover,rename_run,left_write,swap_clean]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext j
  cases j <;> rfl

/-- Data live on the right, with zero on the left. -/
noncomputable def rightInput (ψ : Ket A) : Ket (A ⊕ A) :=
  relabel (Equiv.sumComm A A) (cleanInput ψ)

abbrev Work (F : Map A) := Ports F.symm ⊕ Ports F

noncomputable def transport (F : Map A) : Program ((A ⊕ A) ⊕ Work F) :=
  onSharedData (leftWrite F.symm) (rightWrite F)

theorem transport_depth (F : Map A) : depth (transport F) = 10 := by
  have l : depth (leftWrite F.symm) = 5 := LinearWriteFast.rows_depth _
  have r : depth (rightWrite F) = 5 := by
    simpa [rightWrite,leftWrite,depth] using LinearWriteFast.rows_depth (sources F)
  rw [transport,onSharedData_depth,l,r]

omit [DecidableEq A] [Fintype A] in
theorem backward_inverse (F : Map A) (x : Bits A) :
    backward F.symm (backward F x) = x := by
  apply encode_inj
  simp only [encode_backward,LinearEquiv.symm_apply_apply]

theorem transport_action (F : Map A) (ψ : Ket A) :
    run (transport F) (cleanInput (cleanInput ψ)) =
      cleanInput (rightInput (ψ ∘ backward F)) := by
  rw [transport,onSharedData_exact _ _ _ _ (left_write F.symm) (right_write F)]
  apply congrArg cleanInput
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  let old := fun i => xor (a i) (backward F b i)
  have ends : leftMove (backward F.symm) (rightMove (backward F) x) =
      Sum.elim old (fun i => xor (b i) (backward F.symm old i)) := by
    funext j
    cases j <;> rfl
  have vacant : (∀ i, xor (b i) (backward F.symm old i) = false) ↔ ∀ i, a i = false := by
    constructor
    · intro zeros
      have hh : backward F.symm old = b := by
        funext i
        have h := zeros i
        cases hl : b i <;> cases hr : backward F.symm old i <;> simp_all
      have eq : old = backward F b := by
        have inverse : backward F (backward F.symm old) = old := by
          simpa only [LinearEquiv.symm_symm] using backward_inverse F.symm old
        exact inverse.symm.trans (congrArg (backward F) hh)
      intro i
      have h := congrFun eq i
      change xor (a i) (backward F b i) = _ at h
      cases hl : a i <;> cases hr : backward F b i <;> simp_all
    · intro zeros i
      have eq : old = backward F b := by funext j; simp [old,zeros]
      simp [eq,backward_inverse]
  change cleanInput ψ (leftMove (backward F.symm) (rightMove (backward F) x)) =
    rightInput (ψ ∘ backward F) x
  rw [ends]
  change (if ∀ i, xor (b i) (backward F.symm old i) = false then ψ old else 0) =
    (if ∀ i, a i = false then ψ (backward F b) else 0)
  by_cases h : ∀ i, a i = false
  · have eq : old = backward F b := by funext i; simp [old,h]
    rw [ite_eq_left (vacant.mpr h),ite_eq_left h,eq]
  · simp only [ite_eq_right (fun hz => h (vacant.mp hz)),ite_eq_right h]

end DepthReduction.Efficient.FastLinearTransport
