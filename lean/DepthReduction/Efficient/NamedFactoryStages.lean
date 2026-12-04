module

public import DepthReduction.Efficient.TerminalFactoryClocks

/-! # Compose reusable named tapes on shared live data -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots

open Circuit NativeBank GeneralClifford

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] {m n : ℕ} {U V : Ket A → Ket A}

/-- Exterior resource programs feed a tape whose Clifford segments can be
absorbed by the pivot compiler. Each stage takes its own private resources. -/
structure FactoryStage (A : Type) [DecidableEq A] (n : ℕ) (action : Ket A → Ket A) where
  Work : Type
  finite : Fintype Work
  eq : DecidableEq Work
  prep : @Program Work eq
  activate : @Program Work eq
  deactivate : @Program Work eq
  suffix : @Program Work eq
  clocks : @NamedClocks (A ⊕ Work) (@instDecidableEqSum A Work _ eq) n
  ready : Ket Work
  prep_depth : depth prep ≤ 36
  suffix_depth : depth suffix ≤ 36
  activate_clifford : IsClifford activate
  deactivate_clifford : IsClifford deactivate
  prepared : run activate (run prep (basis fun _ => false)) = ready
  exact_action : ∀ ψ, run clocks.program (tensor ψ ready) = tensor (action ψ) ready
  clear : run suffix (run deactivate ready) = basis (fun _ => false)

namespace FactoryStage

instance (s : FactoryStage A n U) : Fintype s.Work := s.finite
instance (s : FactoryStage A n U) : DecidableEq s.Work := s.eq

def rightStageLayout (A L R : Type) : (A ⊕ R) ⊕ L ≃ A ⊕ (L ⊕ R) :=
  (Equiv.sumAssoc A R L).trans (Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm R L))

omit [DecidableEq A] in
private theorem tensor_left {L R : Type} (ψ : Ket A) (η : Ket L) (ξ : Ket R) :
    relabel (Equiv.sumAssoc A L R) (tensor (tensor ψ η) ξ) = tensor ψ (tensor η ξ) := by
  funext x
  exact mul_assoc ..

omit [DecidableEq A] in
private theorem tensor_right {L R : Type} (ψ : Ket A) (η : Ket L) (ξ : Ket R) :
    relabel (rightStageLayout A L R) (tensor (tensor ψ ξ) η) = tensor ψ (tensor η ξ) := by
  funext x
  change ψ (fun a => x (.inl a)) * ξ (fun r => x (.inr (.inr r))) * η (fun l => x (.inr (.inl l))) =
    ψ (fun a => x (.inl a)) * (η (fun l => x (.inr (.inl l))) * ξ (fun r => x (.inr (.inr r))))
  ring

private theorem tensor_zero {L R : Type} :
    tensor (basis (fun _ : L => false)) (basis (fun _ : R => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

/-- Execute the two stages in order on the same data. The 36-layer
factories are still disjoint and run in parallel. -/
def append (s : FactoryStage A m U) (t : FactoryStage A n V) : FactoryStage A (m+n) (V ∘ U) where
  Work := s.Work ⊕ t.Work
  finite := inferInstance
  eq := inferInstance
  prep := parallel s.prep t.prep
  activate := parallel s.activate t.activate
  deactivate := parallel s.deactivate t.deactivate
  suffix := parallel s.suffix t.suffix
  clocks := (((s.clocks.parallel (NamedClocks.idleClocks t.Work m)).rename
    (Equiv.sumAssoc A s.Work t.Work).toEmbedding)).append
    ((t.clocks.parallel (NamedClocks.idleClocks s.Work n)).rename
      (rightStageLayout A s.Work t.Work).toEmbedding)
  ready := tensor s.ready t.ready
  prep_depth := (parallel_depth _ _).le.trans (max_le s.prep_depth t.prep_depth)
  suffix_depth := (parallel_depth _ _).le.trans (max_le s.suffix_depth t.suffix_depth)
  activate_clifford := CubicStage.clifford_parallel _ _ s.activate_clifford t.activate_clifford
  deactivate_clifford := CubicStage.clifford_parallel _ _ s.deactivate_clifford t.deactivate_clifford
  prepared := by rw [← tensor_zero, parallel_run, parallel_run, s.prepared, t.prepared]
  exact_action ψ := by
    rw [NamedClocks.append_program, run_append, ← tensor_left ψ,
      NamedClocks.rename_exact, NamedClocks.parallel_exact, NamedClocks.idleClocks_exact, s.exact_action,
      tensor_left, ← tensor_right (U ψ), NamedClocks.rename_exact, NamedClocks.parallel_exact,
      NamedClocks.idleClocks_exact, t.exact_action, tensor_right]
    rfl
  clear := by rw [parallel_run, parallel_run, s.clear, t.clear, tensor_zero]

/-- A Clifford on the shared data uses no T clock and allocates no work. -/
def ofClifford (p : Program A) (h : IsClifford p) : FactoryStage A 0 (run p) where
  Work := Empty
  finite := inferInstance
  eq := inferInstance
  prep := []
  activate := []
  deactivate := []
  suffix := []
  clocks := (NamedClocks.ofClifford p h).parallel (NamedClocks.idleClocks Empty 0)
  ready := basis fun _ => false
  prep_depth := by decide
  suffix_depth := by decide
  activate_clifford := by simp [IsClifford]
  deactivate_clifford := by simp [IsClifford]
  prepared := rfl
  exact_action ψ := by rw [NamedClocks.parallel_exact, NamedClocks.ofClifford_program,
    NamedClocks.idleClocks_exact]
  clear := rfl

def pad (s : FactoryStage A m U) (h : m ≤ n) : FactoryStage A n U where
  Work := s.Work
  finite := s.finite
  eq := s.eq
  prep := s.prep
  activate := s.activate
  deactivate := s.deactivate
  suffix := s.suffix
  clocks := s.clocks.pad h
  ready := s.ready
  prep_depth := s.prep_depth
  suffix_depth := s.suffix_depth
  activate_clifford := s.activate_clifford
  deactivate_clifford := s.deactivate_clifford
  prepared := s.prepared
  exact_action ψ := (NamedClocks.pad_exact _ h _).trans (s.exact_action ψ)
  clear := s.clear

theorem append_width (s : FactoryStage A m U) (t : FactoryStage A n V) :
    Fintype.card (s.append t).Work = Fintype.card s.Work + Fintype.card t.Work :=
  Fintype.card_sum

theorem ofClifford_width (p : Program A) (h : IsClifford p) :
    Fintype.card (ofClifford p h).Work = 0 := Fintype.card_empty

theorem pad_width (s : FactoryStage A m U) (h : m ≤ n) : Fintype.card (s.pad h).Work = Fintype.card s.Work := rfl

theorem cast_width (s : FactoryStage A m U) (h : m = n) :
    Fintype.card (show FactoryStage A n U from h ▸ s).Work = Fintype.card s.Work := by
  subst n
  rfl

end FactoryStage

variable [Fintype A]

/-- Insert a verified terminal polynomial into the shared-data stage compiler. -/
def terminalBankStage (p : Bank.Poly A) (h : Bank.degreeLE p 10) : FactoryStage A 2 (NativeBank.action p) where
  Work := TerminalBellBank.StageWork p
  finite := inferInstance
  eq := inferInstance
  prep := TerminalBellBank.stagePrefix p
  activate := TerminalBellBank.stageTail p
  deactivate := TerminalBellBank.stageInverseExterior p
  suffix := TerminalBellBank.stageInverseSuffix p
  clocks := TerminalBellBank.liveStageClocks p
  ready := TerminalBellBank.stageReady p
  prep_depth := TerminalBellBank.stage_prefix_depth p h
  suffix_depth := TerminalBellBank.stage_inverse_suffix_depth p h
  activate_clifford := TerminalBellBank.stage_tail_clifford p h
  deactivate_clifford := TerminalBellBank.stage_inverse_exterior_clifford p h
  prepared := TerminalBellBank.stage_prepare_exact p
  exact_action := TerminalBellBank.live_stage_exact p
  clear := TerminalBellBank.stage_clear_exact p

end
end DepthReduction.Efficient.Pivots
