module

public import DepthReduction.Efficient.CubicStage
public import DepthReduction.Efficient.FoldedTurn
public import DepthReduction.Efficient.TurnArity

/-! # A native compiler for the folded terminal turn -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Bank Circuit
open GeneralClifford (IsClifford)
open CubicStage (clifford_parallel)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A sign bank whose private workspace can be initialized by a Clifford
before live data arrives. The bank returns that workspace exactly. Depth
and width bounds apply to the arity-twelve banks of the pairing pass. -/
structure BankCompiler (W : Type) [Fintype W] [DecidableEq W] where
  Work : Poly W → Type
  finite : (p : Poly W) → Fintype (Work p)
  decidable : (p : Poly W) → DecidableEq (Work p)
  program : (p : Poly W) → @Program (W ⊕ Work p) (@instDecidableEqSum W (Work p) _ (decidable p))
  prepare : (p : Poly W) → @Program (Work p) (decidable p)
  prepare_clifford : ∀ p, IsClifford (prepare p)
  phase : Poly W → ℂ
  phase_unit : ∀ p, ‖phase p‖ = 1
  exact : ∀ p ψ,
    letI := finite p
    letI := decidable p
    let ρ := Circuit.run (prepare p) (NativeBank.basis fun _ => false)
    phase p • Circuit.run (program p) (tensor ψ ρ) = tensor (NativeBank.action p ψ) ρ
  bankDepth : ℕ
  bankWidth : ℕ
  depth_le : ∀ p, degreeLE p 12 → depth (program p) ≤ bankDepth
  width_le : ∀ p, degreeLE p 12 → @Fintype.card (Work p) (finite p) ≤ bankWidth*p.length

noncomputable def nativeBankCompiler (W : Type) [Fintype W] [DecidableEq W] : BankCompiler W where
  Work := NativeBank.Work
  finite _ := inferInstance
  decidable _ := inferInstance
  program := NativeBank.compile
  prepare _ := []
  prepare_clifford _ := by simp [IsClifford]
  phase _ := 1
  phase_unit _ := norm_one
  exact p ψ := by
    dsimp only
    rw [run_nil, ← clean_tensor, ← clean_tensor, one_smul, NativeBank.compile_exact]
  bankDepth := 51
  bankWidth := 25
  depth_le := NativeBank.compile_depth_twelve
  width_le p h := by
    simpa only [show 2*12+1 = 25 by decide, Nat.mul_comm p.length] using NativeBank.work_width p 12 h

inductive NativeStep (W : Type) [Fintype W] [DecidableEq W]
  | bank (p : Poly W)
  | boundary (p : Program W)
  | turn (p : SignedPauli W)

namespace NativeStep

noncomputable def model : NativeStep W → Step W
  | .bank p => .bank p
  | .boundary p => .other (Circuit.run p)
  | .turn p => .other (pauli p.mask p.weight)

variable (c : BankCompiler W)

def workWith : NativeStep W → Type
  | .bank p => c.Work p
  | _ => Empty

instance workWithFinite (st : NativeStep W) : Fintype (st.workWith c) := by
  cases st with
  | bank p => exact c.finite p
  | _ => exact inferInstanceAs (Fintype Empty)

instance workWithDecidable (st : NativeStep W) : DecidableEq (st.workWith c) := by
  cases st with
  | bank p => exact c.decidable p
  | _ => exact inferInstanceAs (DecidableEq Empty)

def prepareWith : (st : NativeStep W) → Program (st.workWith c)
  | .bank p => c.prepare p
  | _ => []

theorem prepare_with_clifford (st : NativeStep W) : IsClifford (st.prepareWith c) := by
  cases st with
  | bank p => exact c.prepare_clifford p
  | _ =>
    change IsClifford ([] : Program Empty)
    intro l hl
    exact (List.not_mem_nil hl).elim

def phaseWith : NativeStep W → ℂ
  | .bank p => c.phase p
  | .turn p => p.scalar
  | .boundary _ => 1

theorem phase_with_unit (st : NativeStep W) : ‖st.phaseWith c‖ = 1 := by
  cases st with
  | bank p => exact c.phase_unit p
  | turn p => exact p.unit
  | boundary _ => exact norm_one

noncomputable def programWith : (st : NativeStep W) → Program (W ⊕ st.workWith c)
  | .bank p => c.program p
  | .boundary p => parallel p []
  | .turn p => parallel p.program []

omit [Fintype W] in
private theorem logical_depth (p : Program W) : depth (parallel p ([] : Program Empty)) = depth p := by
  rw [parallel_depth]
  simp [depth]

theorem bank_depth_with (p : Poly W) (h : degreeLE p 12) : depth (programWith c (.bank p)) ≤ c.bankDepth :=
  c.depth_le p h

theorem boundary_depth_with (p : Program W) : depth (programWith c (.boundary p)) = depth p := logical_depth p

theorem turn_depth_with (p : SignedPauli W) : depth (programWith c (.turn p)) = 6 :=
  (logical_depth _).trans p.program_depth

theorem program_with_exact (st : NativeStep W) (ψ : Ket W) :
    let ρ := Circuit.run (st.prepareWith c) (NativeBank.basis fun _ => false)
    st.phaseWith c • Circuit.run (st.programWith c) (tensor ψ ρ) = tensor (st.model.act ψ) ρ := by
  cases st with
  | bank p => exact c.exact p ψ
  | boundary p =>
    change (1 : ℂ) • Circuit.run (parallel p ([] : Program Empty))
      (tensor ψ (Circuit.run [] (NativeBank.basis fun _ => false))) = _
    rw [one_smul, parallel_run]
    rfl
  | turn p =>
    change p.scalar • Circuit.run (parallel p.program ([] : Program Empty))
      (tensor ψ (NativeBank.basis fun _ => false)) =
      tensor (pauli p.mask p.weight ψ) (NativeBank.basis fun _ => false)
    rw [parallel_run, run_nil, ← p.program_action]
    funext x
    simp [tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem prepare_native (st : NativeStep W) : st.prepareWith (nativeBankCompiler W) = [] := by
  cases st <;> rfl

abbrev Work (st : NativeStep W) := st.workWith (nativeBankCompiler W)
noncomputable abbrev program (st : NativeStep W) := st.programWith (nativeBankCompiler W)
noncomputable abbrev phase (st : NativeStep W) := st.phaseWith (nativeBankCompiler W)

theorem phase_unit (st : NativeStep W) : ‖st.phase‖ = 1 := phase_with_unit _ st

theorem bank_depth (p : Poly W) (h : degreeLE p 12) : depth (program (.bank p)) ≤ 51 :=
  bank_depth_with (nativeBankCompiler W) p h

theorem boundary_depth (p : Program W) : depth (program (.boundary p)) = depth p := boundary_depth_with _ p

theorem turn_depth (p : SignedPauli W) : depth (program (.turn p)) = 6 := turn_depth_with _ p

theorem program_exact (st : NativeStep W) (ψ : Ket W) :
    st.phase • Circuit.run st.program (cleanInput ψ) = cleanInput (st.model.act ψ) := by
  simpa only [prepare_native, run_nil, ← clean_tensor] using program_with_exact (nativeBankCompiler W) st ψ

end NativeStep

/-- The two adjacent copies of the innermost polynomial are fused
around the transported flag Pauli. Other boundaries stay in order. -/
noncomputable def nativePlan (p : SignedPauli W) : List (TerminalChain.Step W) → List (NativeStep W)
  | [] => [.turn p]
  | [st] => [.turn p,.bank (midpoint p.mask st.bank)]
  | st :: next :: ss =>
    [.bank st.bank,.boundary [st.boundary]] ++ nativePlan p (next :: ss) ++
      [.boundary [Inverse.reversed st.boundary],.bank st.bank]

private theorem native_plan_model_at (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (cut : ℕ → Boundary W) (j : ℕ) (cuts : ∀ i, cut (j+i) = terminalCut ss i) :
    (nativePlan p ss).map NativeStep.model =
      schedule cut p.mask p.weight true j (ss.map TerminalChain.Step.bank) := by
  induction ss generalizing j with
  | nil => rfl
  | cons st ss ih =>
    cases ss with
    | nil => rfl
    | cons next ss =>
      have head : cut j = terminalBoundary st := by
        simpa only [Nat.add_zero,terminalCut] using cuts 0
      have tail (i : ℕ) : cut (j+1+i) = terminalCut (next :: ss) i := by
        rw [show j+1+i = j+(i+1) by omega]
        exact cuts (i+1)
      simp only [nativePlan,List.map_append,List.map_cons,List.map_nil,NativeStep.model,schedule,head,
        terminalBoundary]
      rw [ih (j+1) tail, List.map_cons]

theorem native_plan_model (p : SignedPauli W) (ss : List (TerminalChain.Step W)) :
    (nativePlan p ss).map NativeStep.model =
      schedule (terminalCut ss) p.mask p.weight true 0 (ss.map TerminalChain.Step.bank) :=
  native_plan_model_at p ss _ _ (by simp)

variable (c : BankCompiler W)

abbrev workWith : List (NativeStep W) → Type
  | [] => Empty
  | st :: ss => st.workWith c ⊕ workWith ss

instance workWithFinite : (ss : List (NativeStep W)) → Fintype (workWith c ss)
  | [] => inferInstanceAs (Fintype Empty)
  | _ :: ss => letI := workWithFinite ss; inferInstanceAs (Fintype (_ ⊕ workWith c ss))

instance workWithDecidable : (ss : List (NativeStep W)) → DecidableEq (workWith c ss)
  | [] => inferInstanceAs (DecidableEq Empty)
  | _ :: ss => letI := workWithDecidable ss; inferInstanceAs (DecidableEq (_ ⊕ workWith c ss))

noncomputable def compileWith : (ss : List (NativeStep W)) → Program (W ⊕ workWith c ss)
  | [] => []
  | st :: ss => onSharedData (st.programWith c) (compileWith ss)

def prepareWith : (ss : List (NativeStep W)) → Program (workWith c ss)
  | [] => []
  | st :: ss => parallel (st.prepareWith c) (prepareWith ss)

theorem prepare_with_clifford (ss : List (NativeStep W)) : IsClifford (prepareWith c ss) := by
  induction ss with
  | nil => simp [prepareWith, IsClifford]
  | cons st ss ih => exact clifford_parallel _ _ (st.prepare_with_clifford c) ih

theorem prepare_native (ss : List (NativeStep W)) : prepareWith (nativeBankCompiler W) ss = [] := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp [prepareWith, NativeStep.prepare_native, ih, parallel]

def phaseWith : List (NativeStep W) → ℂ
  | [] => 1
  | st :: ss => st.phaseWith c * phaseWith ss

theorem phase_with_unit (ss : List (NativeStep W)) : ‖phaseWith c ss‖ = 1 := by
  induction ss with
  | nil => exact norm_one
  | cons st ss ih => rw [phaseWith,norm_mul,st.phase_with_unit,ih,one_mul]

theorem model_smul (ss : List (NativeStep W)) (z : ℂ) (χ : Ket W) :
    run (ss.map NativeStep.model) (z • χ) = z • run (ss.map NativeStep.model) χ := by
  induction ss generalizing χ with
  | nil => rfl
  | cons st ss ih =>
    change run (ss.map NativeStep.model) (st.model.act (z • χ)) = z • run (ss.map NativeStep.model) (st.model.act χ)
    have single : st.model.act (z • χ) = z • st.model.act χ := by
      cases st with
      | bank q => funext x; simp [NativeStep.model,Step.act,Pi.smul_apply,smul_eq_mul,mul_left_comm]
      | boundary q => simp only [NativeStep.model,Step.act,← linearRun_apply,map_smul]
      | turn q => funext x; simp [NativeStep.model,Step.act,pauli,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [single,ih]

private theorem tensor_smul_left {I J : Type} (z : ℂ) (ψ : Ket I) (η : Ket J) :
    tensor (z • ψ) η = z • tensor ψ η := by
  funext x
  simp [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem tensor_assoc {I J K : Type} (ψ : Ket I) (η : Ket J) (ρ : Ket K) :
    relabel (Equiv.sumAssoc I J K) (tensor (tensor ψ η) ρ) = tensor ψ (tensor η ρ) := by
  funext y
  exact mul_assoc ..

private theorem tensor_swap {I J K : Type} (ψ : Ket I) (η : Ket J) (ρ : Ket K) :
    relabel (swapWork (L := I) (A := J) (B := K)) (tensor ψ (tensor η ρ)) = tensor ψ (tensor ρ η) := by
  funext y
  exact congrArg (ψ (y ∘ Sum.inl) * ·) (mul_comm ..)

omit [Fintype W] in
/-- Sequential operations on the live register retain both factorized
workspace states. Either supplied state may have internal entanglement. -/
private theorem shared_prepared_exact {J K : Type} [DecidableEq J] [DecidableEq K]
    (p : Program (W ⊕ J)) (q : Program (W ⊕ K)) (η : Ket J) (ρ : Ket K) (U V : Ket W → Ket W)
    (hp : ∀ ψ, Circuit.run p (tensor ψ η) = tensor (U ψ) η)
    (hq : ∀ ψ, Circuit.run q (tensor ψ ρ) = tensor (V ψ) ρ) (ψ : Ket W) :
    Circuit.run (onSharedData p q) (tensor ψ (tensor η ρ)) = tensor (V (U ψ)) (tensor η ρ) := by
  have padded {I R : Type} [DecidableEq I] [DecidableEq R]
      (p : Program (W ⊕ I)) (τ : Ket I) (σ : Ket R) (U : Ket W → Ket W)
      (h : ∀ ψ, Circuit.run p (tensor ψ τ) = tensor (U ψ) τ) (ψ : Ket W) :
      Circuit.run (appendWork (B := R) p) (tensor ψ (tensor τ σ)) = tensor (U ψ) (tensor τ σ) := by
    rw [← tensor_assoc ψ, appendWork, rename_run, parallel_run, h, run_nil, tensor_assoc]
  rw [onSharedData, run_append, padded p η ρ U hp, ← tensor_swap (U ψ) ρ η, rename_run,
    padded q ρ η V hq, tensor_swap]

theorem compile_with_exact (ss : List (NativeStep W)) (ψ : Ket W) :
    let ρ := Circuit.run (prepareWith c ss) (NativeBank.basis fun _ => false)
    phaseWith c ss • Circuit.run (compileWith c ss) (tensor ψ ρ) =
      tensor (run (ss.map NativeStep.model) ψ) ρ := by
  induction ss generalizing ψ with
  | nil => simp [phaseWith,compileWith,run,Circuit.run]
  | cons st ss ih =>
    let η := Circuit.run (st.prepareWith c) (NativeBank.basis fun _ => false)
    let ρ := Circuit.run (prepareWith c ss) (NativeBank.basis fun _ => false)
    have vac : (NativeBank.basis fun _ : workWith c (st :: ss) => false) =
        tensor (NativeBank.basis fun _ : st.workWith c => false) (NativeBank.basis fun _ : workWith c ss => false) := by
      rw [← NativeBank.tensor_basis]
      congr 1
      funext w
      cases w <;> rfl
    have ready : Circuit.run (prepareWith c (st :: ss)) (NativeBank.basis fun _ => false) = tensor η ρ := by
      rw [prepareWith, vac, parallel_run]
    have inv {R : Type} (z : ℂ) (unit : ‖z‖ = 1) (χ : Ket (W ⊕ R)) (φ : Ket W) (σ : Ket R)
        (h : z • χ = tensor φ σ) : χ = tensor (z⁻¹ • φ) σ := by
      have nonzero : z ≠ 0 := by intro hz; rw [hz,norm_zero] at unit; exact zero_ne_one unit
      have same := congrArg (fun x : Ket (W ⊕ R) => z⁻¹ • x) h
      rw [smul_smul,inv_mul_cancel₀ nonzero,one_smul] at same
      rw [same,tensor_smul_left]
    have exactRun := shared_prepared_exact (st.programWith c) (compileWith c ss) η ρ
      (fun χ => (st.phaseWith c)⁻¹ • st.model.act χ)
      (fun χ => (phaseWith c ss)⁻¹ • run (ss.map NativeStep.model) χ)
      (fun χ => inv _ (st.phase_with_unit c) _ _ _ (st.program_with_exact c χ))
      (fun χ => inv _ (phase_with_unit c ss) _ _ _ (ih χ)) ψ
    dsimp only
    change phaseWith c (st::ss) • Circuit.run (onSharedData (st.programWith c) (compileWith c ss))
      (tensor ψ (Circuit.run (prepareWith c (st :: ss)) (NativeBank.basis fun _ => false))) = _
    rw [ready,exactRun,model_smul,smul_smul,tensor_smul_left,smul_smul]
    have nh : (st.phaseWith c) ≠ 0 := by intro h; simpa [h] using st.phase_with_unit c
    have nt : phaseWith c ss ≠ 0 := by intro h; simpa [h] using phase_with_unit c ss
    have cancel : ((st.phaseWith c) * phaseWith c ss) * ((phaseWith c ss)⁻¹ * (st.phaseWith c)⁻¹) = 1 := by
      rw [mul_assoc,← mul_assoc (phaseWith c ss),mul_inv_cancel₀ nt,one_mul,mul_inv_cancel₀ nh]
    change (((st.phaseWith c) * phaseWith c ss) * ((phaseWith c ss)⁻¹ * (st.phaseWith c)⁻¹)) • _ = _
    rw [cancel,one_smul]
    rfl

theorem compile_with_depth_sum (ss : List (NativeStep W)) :
    depth (compileWith c ss) = (ss.map fun t => depth (t.programWith c)).sum := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    change depth (onSharedData (st.programWith c) (compileWith c ss)) = depth (st.programWith c) + (ss.map fun t => depth (t.programWith c)).sum
    rw [onSharedData_depth,ih]

private theorem plan_depth_with (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) :
    (List.map (fun st => depth (st.programWith c)) (nativePlan p ss)).sum ≤
      6 + c.bankDepth * (2*ss.length-1) + 2*(ss.length-1) := by
  induction ss with
  | nil => simp [nativePlan, NativeStep.turn_depth_with]
  | cons st ss ih =>
    have h := arity st (by simp)
    cases ss with
    | nil =>
      have mid := NativeStep.bank_depth_with c (midpoint p.mask st.bank)
        (fun t ht => (midpoint_degree p.mask st.bank h t ht).trans (Nat.sub_le _ _))
      simpa only [nativePlan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        NativeStep.turn_depth_with,Nat.add_zero,List.length_cons,List.length_nil,Nat.reduceMul,
        Nat.reduceAdd,Nat.reduceSub,Nat.mul_one] using Nat.add_le_add_left mid 6
    | cons next ss =>
      have rest := ih (fun t ht => arity t (List.mem_cons_of_mem _ ht))
      have outer := NativeStep.bank_depth_with c st.bank h
      simp only [nativePlan,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        NativeStep.boundary_depth_with]
      simp only [List.length_cons] at rest ⊢
      rw [show 2*(ss.length+1+1)-1 = (2*(ss.length+1)-1)+2 by omega, Nat.mul_add, Nat.mul_two]
      change depth (NativeStep.programWith c (.bank st.bank)) + (1+0) + _ +
        (1 + (depth (NativeStep.programWith c (.bank st.bank)) + 0)) ≤ _
      omega

/-- A folded turn runs at most five banks, four Hadamard layers and one
six-layer Pauli. -/
theorem compile_depth_with (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) (small : ss.length ≤ 3) :
    depth (compileWith c (nativePlan p ss)) ≤ 5*c.bankDepth+10 := by
  rw [compile_with_depth_sum]
  have plan := plan_depth_with c p ss arity
  have banks := Nat.mul_le_mul_left c.bankDepth (show 2*ss.length-1 ≤ 5 by omega)
  rw [Nat.mul_comm 5]
  omega

theorem work_card_with (ss : List (NativeStep W))
    (arity : ∀ st ∈ ss, ∀ q, st = .bank q → degreeLE q 12) :
    Fintype.card (workWith c ss) ≤ c.bankWidth * termCount (ss.map NativeStep.model) := by
  induction ss with
  | nil => simp [workWith,termCount]
  | cons st ss ih =>
    have rest := ih (fun t ht => arity t (List.mem_cons_of_mem _ ht))
    change Fintype.card (st.workWith c ⊕ workWith c ss) ≤ _
    rw [Fintype.card_sum]
    cases st with
    | bank q =>
      have single : Fintype.card ((NativeStep.bank q).workWith c) ≤ c.bankWidth * q.length :=
        c.width_le q (arity (.bank q) (by simp) q rfl)
      exact (Nat.add_le_add single rest).trans_eq (by
        simp only [List.map_cons,NativeStep.model,termCount,Nat.mul_add])
    | boundary q =>
      let : IsEmpty ((NativeStep.boundary q).workWith c) := inferInstanceAs (IsEmpty Empty)
      rw [Fintype.card_eq_zero (α := (NativeStep.boundary q).workWith c), zero_add]
      exact rest
    | turn p =>
      let : IsEmpty ((NativeStep.turn p).workWith c) := inferInstanceAs (IsEmpty Empty)
      rw [Fintype.card_eq_zero (α := (NativeStep.turn p).workWith c), zero_add]
      exact rest

def turnWidthFactor : ℕ := c.bankWidth*(2+2^12)

theorem work_width_with (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) :
    Fintype.card (workWith c (nativePlan p ss)) ≤ turnWidthFactor c * (ss.map fun st => st.bank.length).sum := by
  have forward : ∀ q ∈ ss.map TerminalChain.Step.bank, degreeLE q 12 := by
    intro q hq
    obtain ⟨st,ht,rfl⟩ := List.mem_map.mp hq
    exact arity st ht
  have work := work_card_with c (nativePlan p ss) (by
    rintro _ ht q rfl
    have mem : NativeStep.model (.bank q) ∈ (nativePlan p ss).map NativeStep.model := List.mem_map_of_mem ht
    rw [native_plan_model] at mem
    exact schedule_degree _ _ _ 12 0 _ forward q mem)
  rw [native_plan_model] at work
  have bound := schedule_terms (terminalCut ss) p.mask p.weight 12 0 (ss.map TerminalChain.Step.bank) forward
  simpa only [turnWidthFactor,List.map_map,Function.comp_def,← Nat.mul_assoc] using
    work.trans (Nat.mul_le_mul_left c.bankWidth bound)

abbrev NativeWork (ss : List (NativeStep W)) := workWith (nativeBankCompiler W) ss
noncomputable abbrev nativeCompile (ss : List (NativeStep W)) := compileWith (nativeBankCompiler W) ss
noncomputable abbrev nativePhase (ss : List (NativeStep W)) := phaseWith (nativeBankCompiler W) ss

theorem nativePhase_unit (ss : List (NativeStep W)) : ‖nativePhase ss‖ = 1 := phase_with_unit _ ss

theorem native_compile_exact (ss : List (NativeStep W)) (ψ : Ket W) :
    nativePhase ss • Circuit.run (nativeCompile ss) (cleanInput ψ) =
      cleanInput (run (ss.map NativeStep.model) ψ) := by
  simpa only [prepare_native, run_nil, ← clean_tensor] using compile_with_exact (nativeBankCompiler W) ss ψ

theorem native_compile_depth (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) (small : ss.length ≤ 3) :
    depth (nativeCompile (nativePlan p ss)) ≤ 265 :=
  compile_depth_with (nativeBankCompiler W) p ss arity small

theorem native_work_width (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) :
    Fintype.card (NativeWork (nativePlan p ss)) ≤ 102450 * (ss.map fun st => st.bank.length).sum := by
  have factor : turnWidthFactor (nativeBankCompiler W) = 102450 := by
    change 25*(2+2^12) = 102450
    decide
  simpa only [factor] using work_width_with (nativeBankCompiler W) p ss arity

end DepthReduction.Efficient.Turn
