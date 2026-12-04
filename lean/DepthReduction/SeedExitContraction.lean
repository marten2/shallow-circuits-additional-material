module

public import DepthReduction.SeedExitFiber

/-! # Turning physical seed branch amplitudes into a common transcript -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial.ExitReadout
open Circuit Bank NativeBank TerminalChain
noncomputable section
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

private theorem supported {y : W → Bool} (nonzero : survivors p y ≠ 0) :
    observations p (μWord p y) (νWord p y) (values p y) = values p y ∧
    terminalBits p y = (fun i => eval (finalFrame 0 (fun _ => []) p i) (values p y)) := by
  classical
  unfold survivors at nonzero
  split at nonzero
  · rename_i guard
    refine ⟨?_,by rw [final_prior]; exact guard.2⟩
    have sources : (∏ j, basis (fun _ => false) (rawLabel p y j ∘ coordinate.symm)) ≠ 0 :=
      left_ne_zero_of_mul nonzero
    funext w; cases w with
    | source j i =>
      by_cases hj : j < p.length
      · let t : Fin p.length := ⟨j,hj⟩
        have h := Finset.prod_ne_zero_iff.mp sources t (Finset.mem_univ _)
        have zero : (rawLabel p y t ∘ coordinate.symm) = (fun _ => false) := by
          by_contra bad
          simp [basis,bad] at h
        have bit := congrFun zero (coordinate i)
        have word : values p y (.source j i) = y (labelPort p (t,i)) := by
          have valid : Valid p.length (.source j i) := by simpa [Valid,clock] using hj
          simp only [values,dite_eq_left valid]; rfl
        simp only [Function.comp_apply,Equiv.symm_apply_apply,rawLabel] at bit
        have equal (a b : Bool) (e : xor a b = false) : b = a := by cases a <;> cases b <;> simp_all
        simp only [observations,List.getElem?_eq_getElem hj,μWord,νWord,extendWord,dite_eq_left hj,word]
        exact equal _ _ bit
      · simp [observations,List.getElem?_eq_none (by omega : p.length ≤ j)]
    | write | bell | output => rfl
  · exact False.elim (nonzero rfl)

/-- Exact interface for the already Fourier-read native middle. -/
def Middle : Prop := ∀ (ψ : Ket (Fin n)) (y : W → Bool),
  run (placed (outputTargets n p.length) (plus n))
    (execute (scheduledSteps p) (run (entrance p) (tensor ψ (resource p)))) y =
  survivors p y * physicalRun 0 (fun _ => []) (values p y) (μWord p y) (νWord p y) (dWord p y) p ψ (finalWord p y)

/-- Applying the real output Clifford produces one state of all ancillary
records which works simultaneously for every logical input. -/
theorem contracts (middle : Middle p) : ∃ r, Contracts p r := by
  classical
  let row (ψ : Ket (Fin n)) := run (placed (outputTargets n p.length) (plus n))
    (execute (scheduledSteps p) (run (entrance p) (tensor ψ (resource p))))
  have branch (r : Fresh n p.length → Bool) : ∃ c : ℂ, ∀ ψ,
      ExtractionClifford.slice (run (corrections n p.length) (run (bringBack p) (row ψ))) r = c • run p ψ := by
    let z := backWord p (fun _ => false) r
    let K (ψ : Ket (Fin n)) := physicalRun 0 (fun _ => []) (values p z)
      (μWord p z) (νWord p z) (dWord p z) p ψ
    have slice (ψ : Ket (Fin n)) : ExtractionClifford.slice (run (bringBack p) (row ψ)) r = survivors p z • K ψ := by
      funext x
      change run (bringBack p) (row ψ) (Sum.elim x r) = _
      rw [bringBack_exact]
      rw [show row ψ _ = _ from middle ψ (backWord p x r)]
      rw [end_value,survivors_fixed p r x (fun _ => false)]
      exact congrArg (survivors p z * ·) (congrFun (physical_fixed p r x (fun _ => false) ψ) x)
    have scalar (f : Coord n → Bool) (a : ℂ) (φ : Ket (Fin n)) : pauliAct f (a • φ) = a • pauliAct f φ := by
      funext x; simp [pauliAct,mul_left_comm]
    by_cases hz : survivors p z = 0
    · refine ⟨0,fun ψ => ?_⟩
      rw [corrections_exact,slice,scalar,hz,zero_smul,zero_smul]
    · obtain ⟨obs,terminal⟩ := supported p hz
      obtain ⟨c,k⟩ := physical_source_branch p (μWord p z) (νWord p z) (dWord p z) (values p z)
      rw [obs] at k
      have frame : r ∘ outputPort p.length = (fun i => eval (finalFrame 0 (fun _ => []) p i) (values p z)) :=
        (fixed_terminal p r _).symm.trans terminal
      refine ⟨survivors p z * c,fun ψ => ?_⟩
      rw [corrections_exact,slice,scalar,frame]
      change survivors p z • pauliAct _ (physicalRun 0 (fun _ => []) (values p z) (μWord p z) (νWord p z) (dWord p z) p ψ) = _
      rw [k,smul_smul]
  choose c hc using branch
  refine ⟨c,fun ψ => ?_⟩
  rw [exitProgram,run_append,run_append]
  funext y
  have h := congrFun (hc (y ∘ Sum.inr) ψ) (y ∘ Sum.inl)
  have split : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext w; cases w <;> rfl
  simpa only [ExtractionClifford.slice,split,Pi.smul_apply,smul_eq_mul,row,tensor,mul_comm] using h

end
end DepthReduction.Seed.Native.Spatial.ExitReadout
