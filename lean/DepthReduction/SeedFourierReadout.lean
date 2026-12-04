module

public import DepthReduction.SeedWriteRegister

/-! # Matrix action after all spatial seed Fourier writes -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank Circuit.CutKernel Circuit.TerminalChain NativeBank Slots

variable (p : Program (Fin n))

def restoreTerminal (y : Bits (Physical n p.length)) (o : Coord n → Bool) :=
  assemble (y ∘ corePort) (written p y) o

theorem replace_terminal (y : Bits (Physical n p.length)) (o) :
    overwrite (outputTargets n p.length) y (o ∘ coordinate.symm) = restoreTerminal p y o := by
  funext w
  obtain ⟨q,rfl⟩ := (splitRegister n p.length).surjective w
  rcases q with q|(⟨j,i⟩|i)
  · change overwrite _ _ _ (corePort q) = assemble _ _ _ (corePort q)
    rw [assemble_core,overwrite_else]
    · rfl
    · rcases q with v|⟨j,r⟩ <;> rintro ⟨i,eq⟩ <;> cases eq
  · change overwrite _ _ _ (writePort (j,i)) = assemble _ _ _ (writePort (j,i))
    rw [assemble_write,overwrite_else]
    · rfl
    · rintro ⟨k,h⟩; cases h
  · change overwrite (outputTargets n p.length) _ _ (outputTargets n p.length (coordinate i)) =
      assemble _ _ _ (.inr (.inr (coordinate i)))
    simp [overwrite_at]

private theorem plus_column (x y : Pair n → Bool) :
    run (plus n) (basis x) y = hWeight (x ∘ coordinate) (y ∘ coordinate) := by
  have split : basis x = tensor (basis (x ∘ Sum.inl)) (basis (x ∘ Sum.inr)) := by
    rw [←tensor_basis]; congr 1; funext i; cases i <;> rfl
  rw [split,plus,parallel_run]
  simp only [tensor,run_singleton,hadamard_basis]
  rw [hWeight,←coordinate.symm.prod_comp]
  simp only [Function.comp_apply,Equiv.apply_symm_apply,Fintype.prod_sum_type,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,character,Bool.and_comm]
  rw [show Fintype.card (Pair n) = n+n by rw [Fintype.card_sum,Fintype.card_fin],pow_add]; ring

theorem terminal_readout (φ : Ket (Physical n p.length)) (y) :
    run (placed (outputTargets n p.length) (plus n)) φ y =
      ∑ o : Coord n → Bool, hWeight o (terminalBits p y) * φ (restoreTerminal p y o) := by
  rw [placed_slice]
  let F : Ket (Pair n) := fun x => φ (overwrite (outputTargets n p.length) y x)
  have exp : F = ∑ x, F x • basis x := by funext v; simp [basis,Finset.sum_apply,mul_ite]
  change run (plus n) F _ = _
  conv_lhs => rw [←linearRun_apply,exp,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,plus_column]
  let e := coordinate (n := n) |>.arrowCongr (Equiv.refl Bool)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro o _
  have eq : (e o) ∘ coordinate = o := by funext i; simp [e]
  rw [eq,mul_comm]
  congr 1
  exact congrArg φ (replace_terminal p y o)

private theorem restore_mix (j : ℕ) (x y o) :
    mix (crossed (transition p) j) x (restoreTerminal p y o) = mix (crossed (transition p) j) x y := by
  funext w
  obtain ⟨q,rfl⟩ := (splitRegister n p.length).surjective w
  rcases q with q|(⟨k,i⟩|i)
  · change (if corePort q ∈ _ then assemble _ _ _ (corePort q) else _) = _
    simp [assemble_core,mix,splitRegister,Function.comp_def]; rfl
  · change (if writePort (k,i) ∈ _ then assemble _ _ _ (writePort (k,i)) else _) = _
    simp [assemble_write,written,mix,splitRegister]; rfl
  · let w : Physical n p.length := .inr (.inr (coordinate i))
    have no : w ∉ crossed (transition p) j := by
      rw [crossed,Finset.mem_filter]; rintro ⟨_,bad⟩; exact Bool.noConfusion (show false = true from bad)
    change mix (crossed (transition p) j) x (restoreTerminal p y o) w = mix (crossed (transition p) j) x y w
    simp only [mix,ite_eq_right no]

private theorem restore_factors (j : ℕ) (bs) (x y o) :
    bankFactors p x (restoreTerminal p y o) j bs = bankFactors p x y j bs := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih => simp only [bankFactors,restore_mix,ih]

private theorem core_restore (c y o) : coreEntries p c (restoreTerminal p y o) = coreEntries p c y := by
  unfold coreEntries; apply Finset.prod_congr rfl; intro w _; simp [element,restoreTerminal]

/-- The computational sum of the seed circuit between the native entrance
and final Pauli correction. Each H on a Fourier target is explicitly present. -/
theorem fourier_matrix (φ : Ket (Physical n p.length)) (y) :
    run (placed (outputTargets n p.length) (plus n)) (execute (scheduledSteps p) φ) y =
      ∑ c, ∑ o, ∑ t : Fin p.length → Coord n → Bool,
        hWeight o (terminalBits p y) * (∏ j, hWeight (t j) (written p y j)) *
          φ (assemble c t o) * coreEntries p c y *
          bankFactors p (assemble c t o) y 0 (emit 0 (fun _ => []) (p.map ofPhysical)) := by
  rw [terminal_readout]
  simp only [scheduled_amplitude,sum_register,entries_split,restore_factors,core_restore]
  have wr (o) : written p (restoreTerminal p y o) = written p y := by funext j i; simp [written,restoreTerminal]
  have term (o) : terminalBits p (restoreTerminal p y o) = o := by funext i; simp [terminalBits,restoreTerminal]
  simp only [wr,term,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro o _
  apply Finset.sum_congr rfl; intro t _
  ring

theorem write_normalization (a b : Coord n → Bool) :
    writeKernel a b = scale^(2*n) * hWeight a b := by
  have card : Fintype.card (Coord n) = 2*n := by
    rw [Fintype.card_congr (coordinate (n := n)),Fintype.card_sum,Fintype.card_fin]; omega
  simp only [writeKernel,hWeight,mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card]

private theorem written_value (y) (j : Fin p.length) (i : Coord n) : values p y (.write j i) = written p y j i := by
  have val : Valid p.length (.write j i) := by simp [Valid,clock]
  simp only [values,dite_eq_left val]; rfl

theorem core_agreement (c y) (live : coreEntries p c y ≠ 0) : SourceAgreement p (base p c) y := by
  intro j i
  let w : Core n p.length := .inr (j,.inr (.inr (.inr (coordinate i))))
  change base p c (corePort w) = y (corePort w)
  by_contra h
  apply live
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  have no : corePort w ∉ crossed (transition p) (p.length+1) := by
    simp [w,crossed,transition,corePort,coreStage,unname]
  simp [element,no,Ne.symm h]

open scoped Classical in
/-- Summing all write bits of the actual spatial circuit leaves a sum over
only logical, Choi and station coordinates. This identity applies to any
input whose private and terminal targets are prepared in plus. -/
theorem fourier_elimination (φ : Ket (Physical n p.length)) (C : Ket (Core n p.length))
    (uniform : ∀ c t o, φ (assemble c t o) = scale^(2*n*(p.length+1)) * C c) (y) :
    run (placed (outputTargets n p.length) (plus n)) (execute (scheduledSteps p) φ) y =
      ∑ c, C c * coreEntries p c y *
        (if (∀ j, labelsAgree p y j) ∧ terminalBits p y = (fun i => eval (prior p p.length i) (values p y)) then
          ∏ j, graphSign p (base p c) y j else 0) := by
  classical
  rw [fourier_matrix]
  apply Finset.sum_congr rfl; intro c _
  by_cases live : coreEntries p c y = 0
  · simp [live]
  have agree := core_agreement p c y live
  rw [←all_writes p (base p c) y agree (terminalBits p y)]
  simp only [assemble_inputs,written_value,write_normalization,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,uniform,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro o _
  apply Finset.sum_congr rfl; intro t _
  rw [Nat.mul_add,Nat.mul_one,pow_add,pow_mul]; ring

end DepthReduction.Seed.Native.Spatial
