module

public import DepthReduction.Efficient.CodedFactory

/-! # Placing a factory on a site's allocated scratch

The site's Choi wires keep their physical labels. The factory's seed and
private work may be embedded in any available scratch register.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Placement
open Circuit NativeBank

variable {S Q W X : Type}

abbrev Unused (e : (S ⊕ W) ↪ X) := {x : X // x ∉ Set.range e}

noncomputable def scratchLayout (e : (S ⊕ W) ↪ X) : (S ⊕ W) ⊕ Unused e ≃ X := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

def arrange : (S ⊕ Q) ⊕ W ≃ Q ⊕ (S ⊕ W) where
  toFun
    | .inl (.inl s) => .inr (.inl s)
    | .inl (.inr q) => .inl q
    | .inr w => .inr (.inr w)
  invFun
    | .inl q => .inl (.inr q)
    | .inr (.inl s) => .inl (.inl s)
    | .inr (.inr w) => .inr w
  left_inv z := by rcases z with (s|q)|w <;> rfl
  right_inv z := by rcases z with q|(s|w) <;> rfl

noncomputable def layout (e : (S ⊕ W) ↪ X) : ((S ⊕ Q) ⊕ W) ⊕ Unused e ≃ Q ⊕ X :=
  (Equiv.sumCongr arrange (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (scratchLayout e)))

variable [DecidableEq S] [DecidableEq Q] [DecidableEq W] [DecidableEq X]

noncomputable def program (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W)) : Program (Q ⊕ X) :=
  (parallel p ([] : Program (Unused e))).map (Layer.rename (layout e).toEmbedding)

theorem program_depth (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W)) :
    depth (program e p) = depth p := by
  change (List.map _ _).length = depth p
  rw [List.length_map]
  change depth (parallel p ([] : Program (Unused e))) = depth p
  rw [parallel_depth, show depth ([] : Program (Unused e)) = 0 from rfl, Nat.max_zero]

theorem program_exact (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W))
    (ψ : Ket ((S ⊕ Q) ⊕ W)) (φ : Ket (Unused e)) :
    run (program e p) (relabel (layout e) (tensor ψ φ)) =
    relabel (layout e) (tensor (run p ψ) φ) := by
  rw [program,rename_run,parallel_run,run_nil]

omit [DecidableEq S] [DecidableEq Q] [DecidableEq W] [DecidableEq X] in
private theorem scratch_zero (e : (S ⊕ W) ↪ X) (x : X → Bool) :
    ((∀ s, x (e (.inl s)) = false) ∧ (∀ w, x (e (.inr w)) = false) ∧
      (∀ i : Unused e, x i.val = false)) ↔ (∀ j, x j = false) := by
  constructor
  · rintro ⟨hs,hw,hu⟩ j
    by_cases hit : j ∈ Set.range e
    · obtain ⟨s|w,rfl⟩ := hit
      · exact hs s
      · exact hw w
    · exact hu ⟨j,hit⟩
  · intro h
    exact ⟨fun _ => h _,fun _ => h _,fun _ => h _⟩

omit [DecidableEq S] [DecidableEq Q] [DecidableEq W] [DecidableEq X] in
theorem clean_layout (e : (S ⊕ W) ↪ X) (ψ : Ket Q) :
    relabel (layout e)
      (tensor (tensor (tensor (basis (fun _ : S => false)) ψ)
        (basis (fun _ : W => false))) (basis (fun _ : Unused e => false))) =
      tensor ψ (basis (fun _ : X => false)) := by
  classical
  funext z
  have hb {D : Type} (x : D → Bool) : basis (fun _ : D => false) x =
      if ∀ i, x i = false then (1 : ℂ) else 0 := by
    simp only [basis, funext_iff]
  change (basis (fun _ : S => false) (fun s => z (.inr (e (.inl s)))) *
      ψ (z ∘ Sum.inl)) *
      basis (fun _ : W => false) (fun w => z (.inr (e (.inr w)))) *
      basis (fun _ : Unused e => false) (fun i => z (.inr i.val)) =
    ψ (z ∘ Sum.inl) * basis (fun _ : X => false) (z ∘ Sum.inr)
  simp only [hb,Function.comp_apply]
  have h := (scratch_zero e (z ∘ Sum.inr)).symm
  simp only [Function.comp_apply] at h
  simp only [h]
  by_cases hs : ∀ s, z (.inr (e (.inl s))) = false <;>
    by_cases hw : ∀ w, z (.inr (e (.inr w))) = false <;>
    by_cases hu : ∀ i : Unused e, z (.inr i.val) = false <;>
    simp [hs,hw,hu,Function.comp_def]

private theorem basisSum {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  have h : (Sum.elim (fun _ : A => false) (fun _ : B => false)) = (fun _ => false) :=
    funext fun i => by cases i <;> rfl
  simpa only [h] using (tensor_basis (fun _ : A => false) (fun _ : B => false)).symm

omit [DecidableEq S] [DecidableEq Q] [DecidableEq W] [DecidableEq X] in
theorem zero_input (e : (S ⊕ W) ↪ X) :
    relabel (layout (Q := Q) e)
      (tensor (basis (fun _ : (S ⊕ Q) ⊕ W => false))
        (basis (fun _ : Unused e => false))) =
      basis (fun _ : Q ⊕ X => false) := by
  rw [← basisSum (A := Q), ← basisSum (A := S ⊕ Q), ← basisSum (A := S), clean_layout]

theorem prepare_exact (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W)) (ψ : Ket Q)
    (h : run p (basis (fun _ : (S ⊕ Q) ⊕ W => false)) =
      tensor (tensor (basis (fun _ : S => false)) ψ) (basis (fun _ : W => false))) :
    run (program e p) (basis (fun _ : Q ⊕ X => false)) = tensor ψ (basis (fun _ : X => false)) := by
  rw [← zero_input e, program_exact, h, clean_layout]

theorem unprepare_exact (e : (S ⊕ W) ↪ X) (p u : Program ((S ⊕ Q) ⊕ W))
    (h : run u (run p (basis (fun _ : (S ⊕ Q) ⊕ W => false))) =
      basis (fun _ : (S ⊕ Q) ⊕ W => false)) :
    run (program e u) (run (program e p) (basis (fun _ : Q ⊕ X => false))) =
      basis (fun _ : Q ⊕ X => false) := by
  rw [← zero_input e, program_exact, program_exact, h]

end DepthReduction.Efficient.Factory.Placement

namespace DepthReduction.Efficient.Factory.Coded
open Circuit NativeBank Placement
open Encoded (Seed Site normalization seedEq siteEq workEq)

variable {X : Type} [DecidableEq X] {k : ℕ}

noncomputable def placedPrepare (e : (Seed k ⊕ Work k) ↪ X) : Program (Site k ⊕ X) :=
  program e (prepare k)

noncomputable def placedUnprepare (e : (Seed k ⊕ Work k) ↪ X) : Program (Site k ⊕ X) :=
  program e (unprepare k)

theorem placed_prepare_exact (e : (Seed k ⊕ Work k) ↪ X) (lo : 3 ≤ k+1) :
    run (placedPrepare e) (basis fun _ => false) =
      tensor (siteState (codedAmplitude k (normalization k))) (basis fun _ => false) := by
  apply Placement.prepare_exact
  simpa only [clean_tensor, basisSum] using prepare_exact_all k lo

theorem placed_unprepare_exact (e : (Seed k ⊕ Work k) ↪ X) :
    run (placedUnprepare e) (run (placedPrepare e) (basis fun _ => false)) =
      basis fun _ => false := by
  apply Placement.unprepare_exact
  simpa only [clean_tensor, basisSum] using
    unprepare_exact k (basis (fun _ : Seed k ⊕ Site k => false))

theorem placed_depth (e : (Seed k ⊕ Work k) ↪ X) :
    depth (placedPrepare e) = depth (prepare k) ∧
      depth (placedUnprepare e) = depth (unprepare k) :=
  ⟨program_depth e _,program_depth e _⟩

end DepthReduction.Efficient.Factory.Coded
