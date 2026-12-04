module

public import DepthReduction.Efficient.TerminalFactoryPolynomial
public import DepthReduction.Efficient.NamedClockOperations

/-! # A terminal bank with its factory on one two-T tape -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank FamilyPreparation GeneralClifford Pivots

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev StageWork (p : Bank.Poly A) := FactoryWire p ⊕ LinearWriteFast.Ports (inputRows p)

instance factoryExtraFinite : (ts : List (Monomial A)) → Fintype (Bundle HighExtra ts)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ts => letI := factoryExtraFinite ts; inferInstanceAs (Fintype (HighExtra t ⊕ Bundle HighExtra ts))

instance stageWorkFinite (p : Bank.Poly A) : Fintype (StageWork p) :=
  inferInstanceAs (Fintype ((PolynomialWire p ⊕ FactoryExtra p) ⊕ LinearWriteFast.Ports (inputRows p)))

instance stageWorkEq (p : Bank.Poly A) : DecidableEq (StageWork p) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (FactoryWire p)))
    (inferInstanceAs (DecidableEq (LinearWriteFast.Ports (inputRows p))))

def stageLayout (p : Bank.Poly A) : InputWire p ⊕ FactoryExtra p ≃ A ⊕ StageWork p where
  toFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr c)) => .inr (.inl (.inl c))
    | .inl (.inr w) => .inr (.inr w)
    | .inr e => .inr (.inl (.inr e))
  invFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl c)) => .inl (.inl (.inr c))
    | .inr (.inl (.inr e)) => .inr e
    | .inr (.inr w) => .inl (.inr w)
  left_inv := by rintro (((a|c)|w)|e) <;> rfl
  right_inv := by rintro (a|((c|e)|w)) <;> rfl

def stageReady (p : Bank.Poly A) : Ket (StageWork p) :=
  tensor (factoryReady p) (basis fun _ => false)

omit [Fintype A] [DecidableEq A] in
private theorem stage_input (p : Bank.Poly A) (ψ : Ket A) :
    relabel (stageLayout p) (tensor (cleanInput (tensor ψ (suppliedCatalysts p)))
      (basis (fun _ : FactoryExtra p => false))) = tensor ψ (stageReady p) := by
  rw [clean_tensor]
  funext x
  let a := ψ (fun w => x (.inl w))
  let c := suppliedCatalysts p (fun w => x (.inr (.inl (.inl w))))
  let e := basis (fun _ => false) (fun w : FactoryExtra p => x (.inr (.inl (.inr w))))
  let b := basis (fun _ => false) (fun w : LinearWriteFast.Ports (inputRows p) => x (.inr (.inr w)))
  change ((a*c)*b)*e = a*((c*e)*b)
  ring

def liveStageClocks (p : Bank.Poly A) : NamedClocks (A ⊕ StageWork p) 2 :=
  ((liveClocks p).parallel (NamedClocks.idleClocks (FactoryExtra p) 2)).rename (stageLayout p).toEmbedding

theorem live_stage_exact (p : Bank.Poly A) (ψ : Ket A) :
    run (liveStageClocks p).program (tensor ψ (stageReady p)) = tensor (NativeBank.action p ψ) (stageReady p) := by
  rw [liveStageClocks, ← stage_input p ψ, NamedClocks.rename_exact, NamedClocks.parallel_exact,
    NamedClocks.idleClocks_exact, live_exact, stage_input]

def stagePrefix (p : Bank.Poly A) : Program (StageWork p) := parallel (factoryPrefix p) []
def stageTail (p : Bank.Poly A) : Program (StageWork p) := parallel (factoryTail p) []
def stageInverseExterior (p : Bank.Poly A) : Program (StageWork p) := parallel (factoryInverseExterior p) []
def stageInverseSuffix (p : Bank.Poly A) : Program (StageWork p) := parallel (factoryInverseSuffix p) []

def stageRetired (p : Bank.Poly A) : Ket (StageWork p) := run (stageInverseExterior p) (stageReady p)

private theorem parallel_zero {U V : Type} :
    tensor (basis (fun _ : U => false)) (basis (fun _ : V => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

omit [Fintype A] [DecidableEq A] in
theorem stage_prepare_exact (p : Bank.Poly A) :
    run (stageTail p) (run (stagePrefix p) (basis fun _ => false)) = stageReady p := by
  rw [stagePrefix, stageTail, ← parallel_zero, parallel_run, parallel_run, run_nil,
    ← run_append, factory_prepare_exact]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem stage_clear_exact (p : Bank.Poly A) :
    run (stageInverseSuffix p) (stageRetired p) = basis (fun _ => false) := by
  rw [stageRetired, stageReady, stageInverseExterior, stageInverseSuffix, parallel_run,
    parallel_run, run_nil, ← run_append, factory_clear_exact, run_nil, parallel_zero]

omit [Fintype A] [DecidableEq A] in
theorem stage_prefix_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) : depth (stagePrefix p) ≤ 36 := by
  rw [stagePrefix, parallel_depth, show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl, Nat.max_zero]
  exact factory_prefix_depth p h

omit [Fintype A] [DecidableEq A] in
theorem stage_inverse_suffix_depth (p : Bank.Poly A) (h : Bank.degreeLE p 10) :
    depth (stageInverseSuffix p) ≤ 36 := by
  rw [stageInverseSuffix, parallel_depth, show depth ([] : Program (LinearWriteFast.Ports (inputRows p))) = 0 from rfl, Nat.max_zero]
  exact factory_inverse_suffix_depth p h

omit [Fintype A] [DecidableEq A] in
theorem stage_tail_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 10) : IsClifford (stageTail p) :=
  CubicStage.clifford_parallel _ _ (factory_tail_clifford p h) (by simp [IsClifford])

omit [Fintype A] [DecidableEq A] in
theorem stage_inverse_exterior_clifford (p : Bank.Poly A) (h : Bank.degreeLE p 10) : IsClifford (stageInverseExterior p) :=
  CubicStage.clifford_parallel _ _ (factory_inverse_exterior_clifford p h) (by simp [IsClifford])

/-- The physical hot tail, two live T layers and physical inverse
exterior share the register. The separate outer factories use at most 36
layers on either side for degree-at-most-ten inputs. -/
def stageClocks (p : Bank.Poly A) (h : Bank.degreeLE p 10) : NamedClocks (A ⊕ StageWork p) 2 :=
  let activate := NamedClocks.ofClifford (parallel ([] : Program A) (stageTail p))
    (CubicStage.clifford_parallel _ _ (by simp [IsClifford]) (stage_tail_clifford p h))
  let retire := NamedClocks.ofClifford (parallel ([] : Program A) (stageInverseExterior p))
    (CubicStage.clifford_parallel _ _ (by simp [IsClifford]) (stage_inverse_exterior_clifford p h))
  (activate.append (liveStageClocks p)).append retire

theorem stage_clocks_program (p : Bank.Poly A) (h : Bank.degreeLE p 10) : (stageClocks p h).program =
    parallel ([] : Program A) (stageTail p) ++ (liveStageClocks p).program ++
      parallel ([] : Program A) (stageInverseExterior p) := by
  rw [stageClocks, NamedClocks.append_program, NamedClocks.append_program, NamedClocks.ofClifford_program,
    NamedClocks.ofClifford_program]

/-- Each actual terminal polynomial has an exact two-T stage, with an
explicit residual state cleared by the outer inverse factory. -/
theorem stage_clocks_exact (p : Bank.Poly A) (h : Bank.degreeLE p 10) (ψ : Ket A) :
    run (stageClocks p h).program (tensor ψ (run (stagePrefix p) (basis fun _ => false))) =
      tensor (NativeBank.action p ψ) (stageRetired p) := by
  rw [stage_clocks_program, run_append, run_append, parallel_run, run_nil, stage_prepare_exact,
    live_stage_exact, parallel_run, run_nil]
  rfl

end
end DepthReduction.Efficient.TerminalBellBank
