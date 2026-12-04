module

public import DepthReduction.Efficient.RelayOutput

/-! # Fill the relay output during the parity clocks

The mask register can start with a copy of the live bits. Fanin then
writes the corrected state onto that register. The former live register
still carries the bit-flip byproduct relative to the new output.
-/

@[expose] public section
namespace DepthReduction.Efficient.Relay.ExitPrefill

open Circuit Circuit.CoherentWrite Seed Seed.Native

noncomputable section
set_option synthInstance.maxSize 4096

variable {n : ℕ}

abbrev Control (n : ℕ) := Register n ⊕ Fin n
abbrev Target (n : ℕ) := MaskPort n ⊕ (LivePorts n ⊕ PhasePorts n)

def loadLayout : RelayRegister n ≃ Control n ⊕ Target n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _)).trans (Equiv.sumAssoc _ _ _).symm

def loadSource (p : Program (Fin n)) : Target n → Option (Control n)
  | .inr (.inl (.inl i)) => some (.inr i)
  | .inl z => (roleSource p (.inl (.inr z))).map (Sum.inl ∘ recordWire)
  | .inr (.inl (.inr x)) => (roleSource p (.inr (.inl (.inr x)))).map (Sum.inl ∘ recordWire)
  | .inr (.inr r) => (roleSource p (.inr (.inr r))).map (Sum.inl ∘ recordWire)

def load (p : Program (Fin n)) : Layer (RelayRegister n) :=
  (Scatter.layer (loadSource p)).rename loadLayout.symm.toEmbedding

def prefillWord (x : Bits (Core n)) : Bits (Core n)
  | .inr (.inl (.inl i)) => xor (x (.inr (.inl (.inl i)))) (live x i)
  | j => x j

private theorem load_action (p : Program (Fin n)) (ψ : Ket (RelayRegister n))
    (r : Bits (Register n)) (x : Bits (Core n)) :
    run [load p] ψ (Sum.elim r x) =
      ψ (Scatter.copyWord ((·.map recordWire) ∘ roleSource p) (Sum.elim r (prefillWord x))) := by
  let e := loadLayout (n := n)
  have cancel : relabel e.symm (relabel e ψ) = ψ := by
    funext v
    apply congrArg ψ
    funext i
    simp [Function.comp_def]
  rw [← cancel, load, run_singleton]
  change sweep (List.map (Gate.rename e.symm.toEmbedding) _) (relabel e.symm (relabel e ψ)) _ = _
  rw [rename_sweep]
  change sweep (Scatter.layer (loadSource p)).gates (relabel e ψ) (Sum.elim r x ∘ e.symm) =
    (relabel e ψ) (Scatter.copyWord ((·.map recordWire) ∘ roleSource p)
      (Sum.elim r (prefillWord x)) ∘ e.symm)
  rw [Scatter.layer_act]
  apply congrArg (relabel e ψ)
  funext j
  rcases j with (a | i) | (z | ((i | a) | ((a | b) | s))) <;>
    simp [e, loadLayout, Scatter.copyWord, Function.comp_def, loadSource, prefillWord, roleSource, live]

/-- The two Bell clocks can be followed by these four correction clocks.
The final correction of the old live register can run separately. -/
def correction (p : Program (Fin n)) : Program (RelayRegister n) :=
  [load p] ++ parallel [] correctionClocks

theorem correction_depth (p : Program (Fin n)) : depth (correction p) = 4 := rfl

theorem correction_action (p : Program (Fin n)) (ψ : Ket (RelayRegister n))
    (r : Bits (Register n)) (x : Bits (Core n)) :
    run (correction p) ψ (Sum.elim r x) =
      coreFactor x * ψ (Scatter.copyWord ((·.map recordWire) ∘ roleSource p)
        (Sum.elim r (prefillWord (maskWord x)))) := by
  rw [correction, run_append]
  change Spectator.rightSlice (run (parallel [] _) (run [load p] ψ)) r x = _
  rw [Spectator.parallel_right_slice, correctionClocks_action]
  exact congrArg (coreFactor x * ·) (load_action p ψ r (maskWord x))

def swapMask : Core n ≃ Core n where
  toFun
    | .inl (.inl i) => .inr (.inl (.inl i))
    | .inr (.inl (.inl i)) => .inl (.inl i)
    | j => j
  invFun
    | .inl (.inl i) => .inr (.inl (.inl i))
    | .inr (.inl (.inl i)) => .inl (.inl i)
    | j => j
  left_inv := by rintro ((i | z) | ((m | a) | r)) <;> rfl
  right_inv := by rintro ((i | z) | ((m | a) | r)) <;> rfl

private theorem factor_swap (x : Bits (Core n)) :
    coreFactor (flipWord (x ∘ swapMask)) = coreFactor (flipWord x) := by
  have e : flipWord (x ∘ swapMask) ∘ Sum.inl = flipWord x ∘ Sum.inl := by
    funext j
    cases j <;> simp [flipWord, Function.comp_def, swapMask, Bool.xor_comm]
  rw [coreFactor, coreFactor, e]
  rfl

private theorem prefill_swap (x : Bits (Core n)) :
    prefillWord (maskWord (flipWord (x ∘ swapMask))) = maskWord (flipWord x) := by
  funext j
  rcases j with ((i | z) | ((m | a) | r)) <;>
    simp [flipWord, Function.comp_def, swapMask, prefillWord, maskWord, LinearWriteFast.faninWord,
      live, Bool.xor_comm, Bool.xor_left_comm]

/-- Finish by flipping the old live register and then exchange the live and
mask names. This gives exactly the original relay correction on any input. -/
theorem exact (p : Program (Fin n)) (ψ : Ket (RelayRegister n)) :
    relabel (Equiv.sumCongr (Equiv.refl _) swapMask)
      (run (correction p ++ parallel [] [flipLayer]) ψ) =
      run (correctProgram p) ψ := by
  funext w
  let r := w ∘ Sum.inl
  let x := w ∘ Sum.inr
  have e : Sum.elim r x = w := by funext j; cases j <;> rfl
  rw [← e, correctProgram_action]
  have moved : Sum.elim r x ∘ Equiv.sumCongr (Equiv.refl _) swapMask =
      Sum.elim r (x ∘ swapMask) := by funext j; cases j <;> rfl
  simp only [relabel, moved]
  rw [run_append]
  change Spectator.rightSlice (run (parallel [] [flipLayer])
    (run (correction p) ψ)) r (x ∘ swapMask) = _
  rw [Spectator.parallel_right_slice, run_singleton, flipLayer_action]
  change run (correction p) ψ (Sum.elim r (flipWord (x ∘ swapMask))) = _
  rw [correction_action, factor_swap, prefill_swap]

end
end DepthReduction.Efficient.Relay.ExitPrefill
