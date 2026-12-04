module

public import DepthReduction.Efficient.NativeTurn
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Restore the data using a folded turn and parallel cleanup -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Paper Paper.Composition Paper.Restoration NativeBank

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
variable {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype R] [DecidableEq R]

private theorem input_smul {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    cleanInput (A := J) (z • ψ) = z • cleanInput ψ := by
  funext x
  simp [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite]

private theorem run_smul {I : Type} [DecidableEq I] (q : Program I) (z : ℂ) (ψ : Ket I) :
    Circuit.run q (z • ψ) = z • Circuit.run q ψ := by
  rw [← linearRun_apply,map_smul,linearRun_apply]

private theorem relabel_smul {I J : Type} (e : I ≃ J) (z : ℂ) (ψ : Ket I) :
    relabel e (z • ψ) = z • relabel e ψ := by
  funext x
  simp [relabel,Pi.smul_apply]

private theorem tensor_left_smul {I J : Type} (z : ℂ) (ψ : Ket I) (η : Ket J) :
    tensor (z • ψ) η = z • tensor ψ η := by
  funext x
  simp [tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem unscale {I : Type} (z : ℂ) (hz : ‖z‖ = 1) (ψ φ : Ket I) (h : z • ψ = φ) :
    ψ = z⁻¹ • φ := by
  have nz : z ≠ 0 := by intro eq; simp [eq] at hz
  rw [← h,smul_smul,inv_mul_cancel₀ nz,one_smul]

omit [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F] [DecidableEq A] [Fintype R] [DecidableEq R] in
private theorem exchanged_sector (b : Bool) (ψ : Ket L) (η : Ket R) :
    relabel (exchange L (Flags F ⊕ R) A) (cleanInput (sector (F := F) b ψ η)) =
      sector b (cleanInput ψ) η := by
  rw [clean_tensor,clean_tensor]
  funext x
  change (_ * _) * _ = (_ * _) * _
  exact mul_right_comm ..

omit [Fintype L] [Fintype F] [Fintype R] in
private theorem reserve_between (w : Program (Wires L F R)) (ψ φ : Ket L)
    (η ξ : Ket R) (z : ℂ) (h : Circuit.run w (sector true ψ η) = z • sector false φ ξ) :
    Circuit.run (reserve (A := A) w) (sector true (cleanInput ψ) η) =
      z • sector false (cleanInput φ) ξ := by
  rw [← exchanged_sector, reserve, rename_run, logical_action, h, input_smul]
  change z • relabel (exchange L (Flags F ⊕ R) A) (cleanInput (sector false φ ξ)) = _
  rw [exchanged_sector]

private def vacuum (I : Type) [Fintype I] : Ket I := basis (fun _ => false)

private theorem vacuum_split (I J : Type) [Fintype I] [Fintype J] :
    vacuum (I ⊕ J) = tensor (vacuum I) (vacuum J) := by
  rw [vacuum,vacuum,vacuum,← tensor_basis]
  congr 1
  funext i
  cases i <;> rfl

private theorem relabel_back {I J : Type} (e : I ≃ J) (ψ : Ket I) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  exact congrArg ψ (by funext i; simp [Function.comp_def])

variable (label : L → Flags F) (p : Program L) {y : Active}
variable (s : Pass (flagged label p) y)

/-- Move the folded core back to the original source and pass-resource names. -/
def placeCore (middle : Program (y.Wire ⊕ B)) :
    Program (Wires L F (s.resource.Wire ⊕ B)) :=
  rearrange (middle.map (Layer.rename (combinedLayout s.layout (Equiv.refl _)).symm.toEmbedding))

omit [Fintype B] in
theorem place_core_depth (middle : Program (y.Wire ⊕ B)) :
    depth (placeCore label p s middle) = depth middle := by
  simp [placeCore,rearrange,depth]

def preparedRegister (χ : Ket (L ⊕ Flags F)) : Ket y.Wire :=
  relabel s.layout (tensor χ (Circuit.run s.prep (basis fun _ => false)))

omit [Fintype B] in
private theorem place_core_between (middle : Program (y.Wire ⊕ B)) (ψ φ : Ket L) (z : ℂ) (ρ σ : Ket B)
    (h : Circuit.run middle (tensor (preparedRegister label p s (tensor ψ (basis fun _ => true))) ρ) =
      z • tensor (preparedRegister label p s (tensor φ (basis fun _ => false))) σ) :
    Circuit.run (placeCore label p s middle) (sector true ψ (tensor (Circuit.run s.prep (vacuum s.resource.Wire)) ρ)) =
      z • sector false φ (tensor (Circuit.run s.prep (vacuum s.resource.Wire)) σ) := by
  let e : (L ⊕ Flags F) ⊕ (s.resource.Wire ⊕ B) ≃ y.Wire ⊕ B :=
    combinedLayout s.layout (Equiv.refl _)
  let η := Circuit.run s.prep (vacuum s.resource.Wire)
  have pack (b : Bool) (χ : Ket L) (ω : Ket B) :
      relabel e (tensor (tensor χ (basis fun _ : Flags F => b)) (tensor η ω)) =
        tensor (preparedRegister label p s (tensor χ (basis fun _ => b))) ω := by
    rw [show e = combinedLayout s.layout (Equiv.refl _) from rfl,combined_tensor]
    rfl
  rw [← tensor_sector,placeCore,rearrange,rename_run]
  have action : Circuit.run (middle.map (Layer.rename e.symm.toEmbedding))
      (tensor (tensor ψ (basis fun _ : Flags F => true)) (tensor η ρ)) =
      z • tensor (tensor φ (basis fun _ : Flags F => false)) (tensor η σ) := by
    conv_lhs => arg 2; rw [← relabel_back e (tensor (tensor ψ (basis fun _ : Flags F => true)) (tensor η ρ))]
    rw [rename_run,pack,h,← pack,relabel_smul,relabel_back]
  change relabel (Equiv.sumAssoc L (Flags F) (s.resource.Wire ⊕ B))
    (Circuit.run (middle.map (Layer.rename e.symm.toEmbedding)) _) = _
  rw [action]
  change z • relabel (Equiv.sumAssoc L (Flags F) (s.resource.Wire ⊕ B))
    (tensor (tensor φ (basis fun _ : Flags F => false)) (tensor η σ)) = _
  rw [tensor_sector]

def preparationWith (extra : Program B) : Program (Wires (L ⊕ A) F (s.resource.Wire ⊕ B)) :=
  parallel [] (parallel toggleFlags (parallel s.prep extra))

def preparation : Program (Wires (L ⊕ A) F (s.resource.Wire ⊕ B)) :=
  preparationWith label p s []

def cleanupWith (retire : Program B) (c : Program (L ⊕ A)) : Program (Wires (L ⊕ A) F (s.resource.Wire ⊕ B)) :=
  parallel c (parallel [] (parallel s.unprep retire))

def cleanup (c : Program (L ⊕ A)) : Program (Wires (L ⊕ A) F (s.resource.Wire ⊕ B)) :=
  cleanupWith label p s [] c

/-- The data Clifford, factory inverse, and retirement of the folded core's
workspace act on separate physical registers. -/
def restoreWithCleanup (extra retire : Program B) (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    Program (L ⊕ (A ⊕ (Flags F ⊕ (s.resource.Wire ⊕ B)))) :=
  (preparationWith label p s extra ++ reserve (A := A) (placeCore label p s middle) ++
    cleanupWith label p s retire c).map (Layer.rename (Equiv.sumAssoc L A _).toEmbedding)

/-- Initialize the flags alongside the factory and use a core that clears its workspace. -/
def restoreWithPreparation (extra : Program B) (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    Program (L ⊕ (A ⊕ (Flags F ⊕ (s.resource.Wire ⊕ B)))) :=
  restoreWithCleanup label p s extra [] middle c

def restore (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    Program (L ⊕ (A ⊕ (Flags F ⊕ (s.resource.Wire ⊕ B)))) :=
  restoreWithPreparation label p s [] middle c

omit [Fintype A] [Fintype B] in
theorem restore_cleanup_depth (extra retire : Program B) (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    depth (restoreWithCleanup label p s extra retire middle c) = max 6 (max (depth s.prep) (depth extra)) + depth middle +
      max (depth c) (max (depth s.unprep) (depth retire)) := by
  have flag : depth (toggleFlags (F := F)) = 6 := rfl
  have middleDepth : depth (reserve (A := A) (placeCore label p s middle)) = depth middle := by
    unfold reserve
    rw [show ∀ (u : Program ((Wires L F (s.resource.Wire ⊕ B)) ⊕ A)),
      depth (u.map (Layer.rename (exchange L (Flags F ⊕ (s.resource.Wire ⊕ B)) A).toEmbedding)) = depth u
      from fun u => List.length_map .., parallel_depth]
    simpa only [depth,List.length_nil,Nat.max_zero] using place_core_depth label p s middle
  simp only [restoreWithCleanup,depth,List.length_map,List.length_append]
  change depth (preparationWith (A := A) label p s extra) + depth (reserve (A := A) (placeCore label p s middle)) +
    depth (cleanupWith label p s retire c) = _
  rw [middleDepth,preparationWith,cleanupWith,parallel_depth,parallel_depth,parallel_depth,flag,
    parallel_depth,parallel_depth,parallel_depth]
  simp [depth]

omit [Fintype A] [Fintype B] in
theorem restore_prepared_depth (extra : Program B) (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    depth (restoreWithPreparation label p s extra middle c) = max 6 (max (depth s.prep) (depth extra)) + depth middle +
      max (depth c) (depth s.unprep) := by
  rw [restoreWithPreparation, restore_cleanup_depth, show depth ([] : Program B) = 0 from rfl, Nat.max_zero]

omit [Fintype A] [Fintype B] in
theorem restore_depth (middle : Program (y.Wire ⊕ B)) (c : Program (L ⊕ A)) :
    depth (restore label p s middle c) = max 6 (depth s.prep) + depth middle + max (depth c) (depth s.unprep) := by
  rw [restore,restore_prepared_depth,show depth ([] : Program B) = 0 from rfl,Nat.max_zero]

theorem restore_cleanup_clean (extra retire : Program B) (σ : Ket B)
    (retireAction : Circuit.run retire σ = basis (fun _ => false)) (middle : Program (y.Wire ⊕ B)) (z : ℂ) (hz : ‖z‖ = 1)
    (middleAction : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      z • Circuit.run middle (tensor (preparedRegister label p s (tensor ψ (basis fun _ => true)))
        (Circuit.run extra (basis fun _ => false))) =
        tensor (preparedRegister label p s (tensor φ (basis fun _ => false))) σ)
    (c : Program (L ⊕ A)) (clean : Clean c (Circuit.run (cliffordPart p))) :
    Clean (restoreWithCleanup label p s extra retire middle c) (Circuit.run p) := by
  obtain ⟨a,ha,exactC⟩ := clean
  refine ⟨z⁻¹*a,by rw [norm_mul,norm_inv,hz,ha,inv_one,one_mul],fun ψ => ?_⟩
  have surj : Function.Surjective (linearRun (cliffordPart p)) :=
    LinearMap.injective_iff_surjective.mp ((show Function.LeftInverse
      (linearRun (Inverse.program (cliffordPart p))) (linearRun (cliffordPart p)) from fun ψ => by
        simp only [linearRun_apply,Inverse.cancel]).injective)
  obtain ⟨φ,same⟩ := surj (Circuit.run p ψ)
  rw [linearRun_apply] at same
  let ρ := Circuit.run extra (vacuum B)
  let prepared := Circuit.run s.prep (vacuum s.resource.Wire)
  let η := tensor prepared σ
  have prepareResources : Circuit.run (parallel s.prep extra) (vacuum (s.resource.Wire ⊕ B)) = tensor prepared ρ := by
    rw [vacuum_split,parallel_run]
  have prepAction : Circuit.run (preparationWith (A := A) label p s extra)
      (cleanInput (cleanInput ψ)) = sector (F := F) true (cleanInput ψ) (tensor prepared ρ) := by
    rw [← zero_sector (F := F),preparationWith,sector,parallel_run,parallel_run,run_nil,
      toggleFlags_uniform]
    change tensor (cleanInput ψ) (tensor (basis fun _ => true)
      (Circuit.run (parallel s.prep extra) (vacuum (s.resource.Wire ⊕ B)))) = _
    rw [prepareResources]
    rfl
  have midAction := reserve_between (A := A) _ ψ φ (tensor prepared ρ) η z⁻¹
    (place_core_between label p s middle ψ φ z⁻¹ ρ σ (unscale z hz _ _ (middleAction ψ φ same)))
  have cleanExterior : Circuit.run (cleanupWith label p s retire c) (sector (F := F) false (cleanInput φ) η) =
      a • cleanInput (cleanInput (Circuit.run p ψ)) := by
    have retireResources : Circuit.run (parallel s.unprep retire) η = vacuum (s.resource.Wire ⊕ B) := by
      rw [parallel_run, retireAction]
      change tensor (Circuit.run s.unprep (Circuit.run s.prep (basis fun _ => false))) (vacuum B) = _
      rw [s.restores, vacuum_split]
      rfl
    rw [cleanupWith,sector,parallel_run,parallel_run,run_nil,retireResources,exactC,same,tensor_left_smul]
    change a • sector (F := F) false (cleanInput (Circuit.run p ψ)) (basis fun _ : s.resource.Wire ⊕ B => false) = _
    rw [zero_sector]
  rw [restoreWithCleanup,← nested_input (A := A) ψ,rename_run,run_append,run_append,prepAction,midAction,
    run_smul,cleanExterior,smul_smul]
  change (z⁻¹*a) • relabel (Equiv.sumAssoc L A _) (cleanInput (cleanInput (Circuit.run p ψ))) = _
  rw [nested_input]

theorem restore_prepared_clean (extra : Program B) (middle : Program (y.Wire ⊕ B)) (z : ℂ) (hz : ‖z‖ = 1)
    (middleAction : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      z • Circuit.run middle (tensor (preparedRegister label p s (tensor ψ (basis fun _ => true)))
        (Circuit.run extra (basis fun _ => false))) =
        cleanInput (preparedRegister label p s (tensor φ (basis fun _ => false))))
    (c : Program (L ⊕ A)) (clean : Clean c (Circuit.run (cliffordPart p))) :
    Clean (restoreWithPreparation label p s extra middle c) (Circuit.run p) := by
  apply restore_cleanup_clean label p s extra [] (basis fun _ => false) rfl middle z hz _ c clean
  intro ψ φ same
  rw [← clean_tensor]
  exact middleAction ψ φ same

theorem restore_clean (middle : Program (y.Wire ⊕ B)) (z : ℂ) (hz : ‖z‖ = 1)
    (middleAction : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      z • Circuit.run middle (cleanInput (preparedRegister label p s (tensor ψ (basis fun _ => true)))) =
        cleanInput (preparedRegister label p s (tensor φ (basis fun _ => false))))
    (c : Program (L ⊕ A)) (clean : Clean c (Circuit.run (cliffordPart p))) :
    Clean (restore label p s middle c) (Circuit.run p) := by
  apply restore_prepared_clean label p s [] middle z hz _ c clean
  intro ψ φ same
  rw [run_nil,← clean_tensor]
  exact middleAction ψ φ same

end

section Certified

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

def foldedCoreDepth : ℕ := GeneralClifford.depthBound + 265 + GeneralClifford.inverseDepthBound

private theorem padded_undo {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype J] [Fintype K] (forward backward : Program (I ⊕ J)) (U : Ket I → Ket I)
    (act : ∀ ψ, Circuit.run forward (cleanInput ψ) = cleanInput (U ψ))
    (cancel : ∀ ψ, Circuit.run backward (Circuit.run forward (cleanInput ψ)) = cleanInput ψ) (ψ : Ket I) :
    Circuit.run (appendWork (B := K) backward) (cleanInput (U ψ)) = cleanInput ψ := by
  rw [← nested_input (A := J) (B := K),← act,appendWork,rename_run,logical_action,cancel,nested_input]

/-- Fold the exit Clifford into the turn, without executing it in either
direction. The entrance uses its clean native compiler and matching undo. -/
theorem certified_folded_banks (label : L → Flags F) (p : Program L) (r : Register)
    (ss : List (TerminalChain.Step r.Wire)) (small : ss.length ≤ 3)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let m := Fintype.card r.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 6 (s.prepDepths.foldr max 0) + foldedCoreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + Fintype.card F+1 + s.resourceWidths.sum +
        (68*m+86*m^2) + 102450*(ss.map (fun st => st.bank.length)).sum := by
  obtain ⟨turn,_,sector⟩ := folded_turn_sectors label p r ss s cliff hall small
  let u := s.fold
  let plan := nativePlan turn ss
  let mid := nativeCompile plan
  let β := nativePhase plan
  have βunit : ‖β‖ = 1 := nativePhase_unit _
  have ext : GeneralClifford.IsClifford u.before := (s.fold_cliffords cliff).1.general
  let left := GeneralClifford.compileW u.before ext
  let unleft := GeneralClifford.uncompileW u.before ext
  let boundary := GeneralClifford.compileW (cliffordPart p) (zero_clifford p)
  have leftSpec := GeneralClifford.finite_depth_reduction u.before ext
  have boundarySpec := GeneralClifford.finite_depth_reduction (cliffordPart p) (zero_clifford p)
  obtain ⟨α,_,leftAction⟩ := leftSpec.1
  have leftClean (χ : Ket r.Wire) : Circuit.run left (cleanInput χ) = cleanInput (α • Circuit.run u.before χ) := by
    rw [input_smul]
    exact leftAction χ
  have midClean (χ : Ket r.Wire) : Circuit.run mid (cleanInput χ) =
      cleanInput (β⁻¹ • Turn.run (plan.map NativeStep.model) χ) :=
    (unscale β βunit _ _ (native_compile_exact plan χ)).trans (input_smul _ _).symm
  let core := onSharedData left mid ++ appendWork (B := NativeWork plan) unleft
  have action (ψ φ : Ket L) (same : Circuit.run (cliffordPart p) φ = Circuit.run p ψ) :
      β • Circuit.run core (cleanInput (preparedRegister label p u (tensor ψ (basis fun _ => true)))) =
        cleanInput (preparedRegister label p u (tensor φ (basis fun _ => false))) := by
    let one := preparedRegister label p u (tensor ψ (basis fun _ => true))
    let zero := preparedRegister label p u (tensor φ (basis fun _ => false))
    have middleAction : Turn.run (plan.map NativeStep.model) (Circuit.run u.before one) =
        Circuit.run u.before zero := by
      rw [show plan = nativePlan turn ss from rfl,native_plan_model]
      exact sector ψ φ same
    have inverseAction : Circuit.run (appendWork (B := NativeWork plan) unleft)
        (cleanInput (α • Circuit.run u.before zero)) = cleanInput zero :=
      padded_undo left unleft _ leftClean (GeneralClifford.uncompileW_cancel u.before ext) zero
    have nz : β ≠ 0 := by intro h; simp [h] at βunit
    change β • Circuit.run (onSharedData left mid ++ appendWork (B := NativeWork plan) unleft)
      (cleanInput one) = cleanInput zero
    rw [run_append,onSharedData_exact left mid _ _ leftClean midClean,model_smul,middleAction,
      input_smul,run_smul,inverseAction,smul_smul,mul_inv_cancel₀ nz,one_smul]
  let a₁ : Register := ⟨GeneralClifford.WorkW (cliffordPart p) (zero_clifford p),inferInstance,inferInstance⟩
  let a₂ : Register := ⟨Flags F,inferInstance,inferInstance⟩
  let a₃ : Register := ⟨GeneralClifford.WorkW u.before ext,inferInstance,inferInstance⟩
  let a₄ : Register := ⟨NativeWork plan,inferInstance,inferInstance⟩
  let turnWork := a₃.sum a₄
  let resources := u.resource.sum turnWork
  let flaggedWork := a₂.sum resources
  let aux := a₁.sum flaggedWork
  refine ⟨aux,restore (A := a₁.Wire) (B := GeneralClifford.WorkW u.before ext ⊕ NativeWork plan)
    label p u core boundary,restore_clean label p u core β βunit action boundary boundarySpec.1,?_,?_⟩
  · rw [restore_depth,s.parallel_depth,s.unprep_depth]
    have undoDepth : depth (appendWork (B := NativeWork plan) unleft) = depth unleft := by
      simpa only [appendWork,depth,List.length_map,List.length_nil,Nat.max_zero] using
        parallel_depth unleft ([] : Program (NativeWork plan))
    have leftDepth : depth left ≤ GeneralClifford.depthBound := leftSpec.2.1
    have midDepth : depth mid ≤ 265 := native_compile_depth turn ss arity small
    have coreDepth : depth core ≤ foldedCoreDepth := by
      unfold core foldedCoreDepth
      rw [show depth (onSharedData left mid ++ appendWork (B := NativeWork plan) unleft) =
        depth (onSharedData left mid) + depth (appendWork (B := NativeWork plan) unleft) from List.length_append,
        onSharedData_depth,undoDepth]
      have bound : depth unleft ≤ GeneralClifford.inverseDepthBound :=
        GeneralClifford.uncompileW_depth u.before ext
      omega
    exact Nat.add_le_add (Nat.add_le_add_left coreDepth _) (max_le_max_right _ boundarySpec.2.1)
  · have leftWidth : Fintype.card r.Wire + Fintype.card a₃.Wire ≤
        69*Fintype.card r.Wire+86*(Fintype.card r.Wire)^2 := by
      rw [← Fintype.card_sum (α := r.Wire) (β := a₃.Wire)]
      exact leftSpec.2.2
    have boundaryWidth : Fintype.card L + Fintype.card a₁.Wire ≤
        69*Fintype.card L+86*(Fintype.card L)^2 := by
      rw [← Fintype.card_sum (α := L) (β := a₁.Wire)]
      exact boundarySpec.2.2
    have midWidth : @Fintype.card a₄.Wire a₄.finite ≤ 102450 * (ss.map fun st => st.bank.length).sum :=
      native_work_width turn ss arity
    have flagsWidth : Fintype.card a₂.Wire = 1+Fintype.card F := by
      change Fintype.card (Unit ⊕ F) = _
      rw [Fintype.card_sum,Fintype.card_unit]
    have work := s.resource_width
    change Fintype.card u.resource.Wire = s.resourceWidths.sum at work
    have sumCard (a b : Register) : @Fintype.card (a.sum b).Wire (a.sum b).finite =
        @Fintype.card a.Wire a.finite + @Fintype.card b.Wire b.finite := Fintype.card_sum
    change @Fintype.card (L ⊕ aux.Wire) (@instFintypeSum L aux.Wire _ aux.finite) ≤ _
    rw [@Fintype.card_sum L aux.Wire _ aux.finite]
    rw [sumCard a₁ flaggedWork,sumCard a₂ resources,sumCard u.resource turnWork,sumCard a₃ a₄,
      flagsWidth,work]
    omega

/-- The folded backend on the actual generated terminal register, with all
earlier pass wires retained as spectators and counted in the width. -/
theorem retained_terminal_limits (c : ActiveChain) (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register) :
    (c.steps.map (retain v)).length ≤ 3 ∧
    (∀ st ∈ c.steps.map (retain v), Bank.degreeLE st.bank 12) ∧
    (∀ st ∈ c.steps.map (retain v), st.HadamardOnly) := by
  refine ⟨by simpa only [List.length_map,c.steps_length] using terminal,?_,?_⟩
  · intro st hs t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using c.steps_degree hc z hz u hu
  · intro st hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact retain_hadamard v z (c.steps_hadamard z hz)

theorem retained_sites (c : ActiveChain) (v : Register) :
    ((c.steps.map (retain v)).map (fun st => st.bank.length)).sum = c.sites := by
  simpa only [retain,List.map_map,Function.comp_def,List.length_map] using c.steps_sites

theorem certified_folded_retained (label : L → Flags F) (p : Program L) (c : ActiveChain)
    (hc : c.Bounded) (terminal : c.banks.length ≤ 3) (v : Register)
    (s : Chain (flagged label p) (banks ((terminalRegister c).sum v) (c.steps.map (retain v))))
    (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max 6 (s.prepDepths.foldr max 0) + foldedCoreDepth +
        max GeneralClifford.depthBound (s.unprepDepths.foldr max 0) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 4098 * (205*size+258*size^2+25*c.sites) := by
  obtain ⟨count,arity,hadamard⟩ := retained_terminal_limits c hc terminal v
  obtain ⟨a,q,clean,dep,width⟩ := certified_folded_banks label p _ _ count arity hadamard s cliff
  refine ⟨a,q,clean,dep,width.trans ?_⟩
  let m := Fintype.card (c.Register ⊕ v.Wire)
  let size := 12*c.sites + Fintype.card v.Wire
  have eq : m = Fintype.card L + Fintype.card F+1+s.resourceWidths.sum := final_width label p s
  have old : Fintype.card L ≤ m := by omega
  have bound : m ≤ size := by
    rw [show m = _ from Fintype.card_sum (α := c.Register) (β := v.Wire)]
    exact Nat.add_le_add_right (c.register_width hc) _
  have square := (Nat.pow_le_pow_left old 2).trans (Nat.pow_le_pow_left bound 2)
  have squareₘ := Nat.pow_le_pow_left bound 2
  change 69*Fintype.card L+86*(Fintype.card L)^2 + Fintype.card F+1 + s.resourceWidths.sum +
    (68*m+86*m^2) + 102450*((c.steps.map (retain v)).map (fun st => st.bank.length)).sum ≤ _
  rw [retained_sites]
  change _ ≤ 4098 * (205*size+258*size^2+25*c.sites)
  omega

end Certified

end DepthReduction.Efficient.Turn
