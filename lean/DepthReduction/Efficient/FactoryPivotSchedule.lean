module

public import DepthReduction.Efficient.RelayPivot
public import DepthReduction.Efficient.RelocatedRestoration

/-! # The factory schedule with named T clocks

The two pivot Cliffords use prepared relays. The factory preparation shares
the Choi clock, and the cleanup acts on the relocated resource register
while only the logical output returns to its original wires.
-/

@[expose] public section

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit NativeBank

noncomputable section

variable {A L R : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

private theorem tensor_vacuum_pair (I J : Type) [Fintype I] [Fintype J] :
    Relay.vacuum (I ⊕ J) = tensor (Relay.vacuum I) (Relay.vacuum J) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem clean_tensor_scalar {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    z • cleanInput (A := J) ψ = cleanInput (z • ψ) := by
  funext w
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- A supplied positive-length T tape and its resource programs give a clean
circuit on the original logical names. The hypothesis on the
tape identifies its residual resource state, which the separate inverse
factory then erases. -/
theorem compile_with_factories_exact_depth {q : ℕ} (c : NamedClocks A (q+1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out = max (depth prep) 26 + (14 + max (q+1+5*q) 5) + max 5 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*c.liveCount^2+47*c.liveCount := by
  let E : L ⊕ (R ⊕ c.Workspace) ≃ A ⊕ c.Workspace :=
    (Equiv.sumAssoc L R c.Workspace).symm.trans (Equiv.sumCongr e (Equiv.refl c.Workspace))
  let pre : Program (R ⊕ c.Workspace) := parallel prep []
  let post : Program (R ⊕ c.Workspace) := parallel unprep []
  let σ := tensor ρ (Relay.vacuum c.Workspace)
  have assembled (ψ : Ket L) (χ : Ket R) :
      relabel E (tensor ψ (tensor χ (Relay.vacuum c.Workspace))) =
        cleanInput (relabel e (tensor ψ χ)) := by
    rw [clean_tensor]
    funext w
    exact (mul_assoc ..).symm
  have clearAll : run post σ = Relay.vacuum (R ⊕ c.Workspace) := by
    change run (parallel unprep []) (tensor ρ (Relay.vacuum c.Workspace)) = _
    rw [parallel_run, clear, run_nil, tensor_vacuum_pair R c.Workspace]
  have exactAction (ψ : Ket L) :
      β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
        (tensor ψ (run pre (Relay.vacuum (R ⊕ c.Workspace))))))) =
        relabel E (tensor (U ψ) σ) := by
    change β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
      (tensor ψ (run (parallel prep []) (Relay.vacuum (R ⊕ c.Workspace))))))) = _
    rw [tensor_vacuum_pair R c.Workspace, parallel_run, run_nil, assembled, ← run_append, ← run_append,
      ← List.append_assoc,
      c.pivot_exact, clean_tensor_scalar, action]
    exact (assembled (U ψ) ρ).symm
  obtain ⟨a, out, exact, dep, width⟩ := Turn.run_with_relocated_cleanup E pre post σ clearAll
    c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
    U β βunit exactAction
  refine ⟨a,out,exact,?_,width⟩
  have preDepth : depth pre = depth prep := by
    change depth (parallel prep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  have postDepth : depth post = depth unprep := by
    change depth (parallel unprep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  rw [dep, preDepth, postDepth, c.middlePivot_depth]

/-- The preparation, both coherent relays and all cleanup are included
in the depth bound for the supplied positive-length T tape. -/
theorem compile_with_factories_depth {q : ℕ} (c : NamedClocks A (q+1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R) (hp : depth prep ≤ 36) (hu : depth unprep ≤ 36)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧ depth out ≤ 36 + 14 + max (q+1+5*q) 5 + 36 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*c.liveCount^2+47*c.liveCount := by
  obtain ⟨a, out, exact, dep, width⟩ :=
    compile_with_factories_exact_depth c e prep unprep ρ clear U β βunit action
  refine ⟨a, out, exact, ?_, width⟩
  rw [dep]
  omega

/-- A supplied twelve-T tape and its resource programs give a clean
153-layer circuit on the original logical names. -/
theorem compile_with_factories (c : NamedClocks A 12) (e : L ⊕ R ≃ A)
    (prep unprep : Program R) (hp : depth prep ≤ 36) (hu : depth unprep ≤ 36)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (q : Program (L ⊕ a.Wire)),
      Clean q U ∧ depth q ≤ 153 ∧ Fintype.card (L ⊕ a.Wire) ≤ 200*c.liveCount^2+47*c.liveCount :=
  compile_with_factories_depth c e prep unprep hp hu ρ clear U β βunit action

end

end DepthReduction.Efficient.Pivots.NamedClocks
