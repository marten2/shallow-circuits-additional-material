module

public import DepthReduction.Efficient.PivotEncoding
public import DepthReduction.Efficient.CubicStage

/-! # Clifford exteriors of the pivot circuit -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots GeneralClifford CubicStage

variable {q : ℕ} {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

private theorem singleton_had {W : Type} [DecidableEq W] (s : Finset W) :
    IsClifford [singleLayer s true] := by
  intro l hl g hg i
  rw [List.mem_singleton.mp hl] at hg
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
  simp

theorem entry_clifford (g : Graph V q) : IsClifford (entry g) := by
  apply clifford_append _ (map_clifford Function.Embedding.inl (singleton_had _))
  exact clifford_append (scatter_clifford _)
    (map_clifford Function.Embedding.inr (singleton_had _))

theorem exit_clifford (g : Graph V (q+1)) : IsClifford (exit g) :=
  map_clifford Function.Embedding.inl (singleton_had _)

theorem clearFrame_clifford (g : Graph V q) : IsClifford (clearFrame g) := by
  unfold clearFrame GraphPhase.compile
  apply clifford_append (scatter_clifford _)
  apply clifford_append (boundary_clifford _ _)
  apply clifford_append (scatter_clifford _)
  exact clifford_append (boundary_clifford _ _) (scatter_clifford _)

omit [Fintype V] [Fintype A] in
theorem place_clifford (g : Graph V q) (p : Program (Wires g)) (hp : IsClifford p) :
    IsClifford (place (A := A) g p) :=
  map_clifford (jointLayout g).toEmbedding (clifford_parallel _ _ hp (by simp [IsClifford]))

theorem inverse_clifford {W : Type} [DecidableEq W] (p : Program W) (hp : IsClifford p) :
    IsClifford (Inverse.program p) := by
  have correction (l : Layer W) (b : Bool) : IsClifford [Inverse.correctionLayer l b] := by
    intro k hk g hg i
    rw [List.mem_singleton.mp hk] at hg
    obtain ⟨h,_,row⟩ := List.mem_filterMap.mp hg
    cases h <;> cases b <;> simp [Inverse.corrector] at row <;> rw [← row] <;> simp
  induction p with
  | nil => simp [Inverse.program,IsClifford]
  | cons l p ih =>
    apply clifford_append (ih (fun k hk => hp k (List.mem_cons_of_mem _ hk)))
    have reverseOnly : IsClifford [Inverse.reversed l] := by
      intro k hk g hg i
      rw [List.mem_singleton.mp hk] at hg
      exact hp l (by simp) g (by simpa [Inverse.reversed] using hg) i
    exact clifford_append (correction _ _) (clifford_append (correction _ _)
      (clifford_append (correction _ _) reverseOnly))

omit [Fintype A] in
theorem prepare_clifford (g : Graph V q) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : IsClifford (prepare g P ctrl) := by
  apply clifford_append (map_clifford Function.Embedding.inr (singleton_had _))
  intro l hl
  obtain ⟨v,_,mem⟩ := List.mem_flatMap.mp hl
  exact (ctrl v).clifford l mem

omit [Fintype A] in
theorem jointEntry_clifford (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : IsClifford (jointEntry g P ctrl) :=
  clifford_append (clifford_parallel _ _ (prepare_clifford g P ctrl) (by simp [IsClifford]))
    (place_clifford g _ (entry_clifford g))

omit [Fintype A] in
theorem jointExit_clifford (g : Graph V (q+1)) (P : V → Ket A →ₗ[ℂ] Ket A)
    (ctrl : ∀ v, ControlledImplementation (P v) v) : IsClifford (jointExit g P ctrl) :=
  clifford_append (place_clifford g _ (clifford_append (exit_clifford g) (clearFrame_clifford g)))
    (clifford_parallel _ _ (inverse_clifford _ (prepare_clifford g P ctrl)) (by simp [IsClifford]))

/-- A single unsigned Z axis, chosen before Clifford conjugation. -/
def zAxis (a : A) : Ket A →ₗ[ℂ] Ket A where
  toFun ψ y := phase (y a) * ψ y
  map_add' ψ φ := by ext y; simp [mul_add]
  map_smul' c ψ := by ext y; simp [mul_left_comm]

/-- A T-axis extracted by moving the preceding Clifford circuit to the end. -/
noncomputable def conjugateZ (p : Program A) (a : A) : Ket A →ₗ[ℂ] Ket A :=
  (linearRun (Inverse.program p)).comp ((zAxis a).comp (linearRun p))

omit [Fintype A] in
theorem conjugateZ_apply (p : Program A) (a : A) (ψ : Ket A) :
    conjugateZ p a ψ = run (Inverse.program p) (zAxis a (run p ψ)) := by
  simp only [conjugateZ,LinearMap.comp_apply,linearRun_apply]

omit [Fintype V] [Fintype A] in
theorem czClifford (a : A) (v : V) :
    IsClifford (czLayers (Sum.inr v : A ⊕ V) (Sum.inl a) (by simp)) := by
  intro l hl g hg i
  simp only [czLayers,serial,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hl
  obtain ⟨k,h,rfl⟩ := hl
  have eq : g = k := List.mem_singleton.mp hg
  subst g
  rcases h with rfl | rfl | rfl <;> simp

/-- A control for any conjugated Pauli uses the same Clifford and its inverse
on the data, with a controlled Z in between on the chosen coordinate. -/
noncomputable def conjugateZ_control (p : Program A) (hp : IsClifford p) (a : A) (v : V) :
    ControlledImplementation (conjugateZ p a) v where
  program := parallel p [] ++ czLayers (.inr v) (.inl a) (by simp) ++ parallel (Inverse.program p) []
  clifford := clifford_append
    (clifford_append (clifford_parallel p _ hp (by simp [IsClifford])) (czClifford a v))
    (clifford_parallel _ _ (inverse_clifford p hp) (by simp [IsClifford]))
  exact_slice χ x := by
    rw [run_append,run_append,Spectator.parallel_slice]
    have kick : ∀ φ : Ket (A ⊕ V), Spectator.slice
        (run (czLayers (.inr v) (.inl a) (by simp)) φ) x =
        controlled (x v) (zAxis a) (Spectator.slice φ x) := by
      intro φ; funext y
      change run (czLayers (.inr v) (.inl a) _) φ (Sum.elim y x) = _
      rw [czLayers_act]
      cases h : x v <;> simp [h,controlled,zAxis,Spectator.slice,phase]
    rw [kick,Spectator.parallel_slice]
    cases x v <;> simp [controlled,conjugateZ_apply,Inverse.cancel]

end DepthReduction.Efficient.Pivots
