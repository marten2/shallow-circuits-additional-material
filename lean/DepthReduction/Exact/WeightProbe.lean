module

public import DepthReduction.Exact.WeightTest
public import DepthReduction.Exact.SumCoset
public import DepthReduction.Exact.SmallArithmetic
public import DepthReduction.Exact.SubtractionWrite
public import DepthReduction.CircuitInverse

/-! # Hadamard-test support and the all-zero weight decision -/

@[expose] public section

namespace DepthReduction.Exact.WeightProbe

open Circuit BigOperators
open Catalyst.Encoding (half)

noncomputable section

abbrev Coset (u k : ℕ) := Fin (u + 1) × Fin (k + 1)

/-- The shift on each input register is its input bit, and the extra
register carries the fixed offset. -/
def shifts {u : ℕ} (k j : ℕ) (x : Fin u → Bool) : Fin (u + 1) → ZMod (2 ^ (k + 1)) :=
  Fin.cons (-(j : ZMod (2 ^ (k + 1)))) (fun i => (x i).toNat)

def weight {u : ℕ} (x : Fin u → Bool) : ℕ := ∑ i, (x i).toNat

theorem weight_le {u : ℕ} (x : Fin u → Bool) : weight x ≤ u := by
  calc
    weight x ≤ ∑ _ : Fin u, 1 := Finset.sum_le_sum (fun i _ => by cases x i <;> decide)
    _ = u := by simp

theorem shift_total {u : ℕ} (k j : ℕ) (x : Fin u → Bool) :
    ∑ i, shifts k j x i = ((weight x : ℤ) - j : ℤ) := by
  simp [shifts, weight, Fin.sum_univ_succ, Nat.cast_sum, sub_eq_add_neg, add_comm]

/-- Hadamard, controlled translation, and Hadamard on a probe initialized
to zero. The two possible amplitudes after the controlled translation
are the unchanged and translated resource. -/
def amplitude {u : ℕ} (k j : ℕ) (x : Fin u → Bool) (b : Bool) (v : Coset u k → Bool) : ℂ :=
  Slots.H (fun c => Slots.scale *
    SumCoset.signed (u + 1) k (if c then (SumCoset.shift (shifts k j x)).symm v else v)) b

theorem amplitude_true_zero {u : ℕ} (k j : ℕ) (x : Fin u → Bool)
    (h : weight x = j) (v : Coset u k → Bool) :
    amplitude k j x true v = 0 := by
  have total : ∑ i, shifts k j x i = 0 := by simp [shift_total, h]
  have eig := congrFun (SumCoset.signed_shift_zero (shifts k j x) total) v
  change SumCoset.signed (u + 1) k ((SumCoset.shift (shifts k j x)).symm v) = _ at eig
  simp [amplitude, Slots.H, Slots.phase, eig]

private theorem half_cast {w j k : ℕ}
    (h : ((w : ℤ) - j) % (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k) :
    (((w : ℤ) - j : ℤ) : ZMod (2 ^ (k + 1))) = half k := by
  have eq := congrArg (fun t : ℤ => (t : ZMod (2 ^ (k + 1)))) h
  rw [show (2 : ℤ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℤ) by norm_cast,
    ZMod.intCast_mod] at eq
  simpa [half] using eq

theorem amplitude_false_zero {u : ℕ} (k j : ℕ) (x : Fin u → Bool)
    (h : ((weight x : ℤ) - j) % (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k)
    (v : Coset u k → Bool) :
    amplitude k j x false v = 0 := by
  have eig := congrFun (SumCoset.signed_shift_half (shifts k j x)
    ((shift_total k j x).trans (half_cast h))) v
  change SumCoset.signed (u + 1) k ((SumCoset.shift (shifts k j x)).symm v) =
    -SumCoset.signed (u + 1) k v at eig
  simp [amplitude, Slots.H, Slots.phase, eig]

abbrev Probes (u : ℕ) := Fin (Nat.clog 2 (u + 1))

def block {u : ℕ} (j : ℕ) (x : Fin u → Bool) (b : Probes u → Bool)
    (v : (k : Probes u) → Coset u k.val → Bool) : ℂ :=
  ∏ k, amplitude k.val j x (b k) (v k)

/-- On the support of the product of the probes, the zero-word test
agrees with equality of the weight. Other probes may stay entangled
with their resources. -/
theorem block_decides {u j : ℕ} (hj : j ≤ u) (x : Fin u → Bool)
    (b : Probes u → Bool) (v : (k : Probes u) → Coset u k.val → Bool)
    (h : block j x b v ≠ 0) :
    (∀ k, b k = false) ↔ weight x = j := by
  have nonzero (k : Probes u) : amplitude k.val j x (b k) (v k) ≠ 0 := by
    intro zero
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ k) zero
  constructor
  · intro clear
    by_contra ne
    obtain ⟨_, cap, half⟩ := WeightTest.distinguishing_probe (weight_le x) hj ne
    let k : Probes u := ⟨_, Nat.lt_of_succ_le cap⟩
    apply nonzero k
    rw [clear k]
    exact amplitude_false_zero _ _ _ half _
  · intro eq k
    cases hb : b k with
    | false => rfl
    | true =>
      exact (nonzero k (hb ▸ amplitude_true_zero _ _ _ eq _)).elim

/-- The all-zero XOR and the weight-equality XOR agree pointwise after
the probe bank, including for arbitrary input and target amplitudes. -/
theorem xor_on_support {u j : ℕ} (hj : j ≤ u) (ψ : (Fin u → Bool) → Bool → ℂ)
    (x : Fin u → Bool) (y : Bool) (b : Probes u → Bool)
    (v : (k : Probes u) → Coset u k.val → Bool) :
    ψ x (xor y (decide (∀ k, b k = false))) * block j x b v =
      ψ x (xor y (decide (weight x = j))) * block j x b v := by
  by_cases h : block j x b v = 0
  · simp [h]
  · have eq := block_decides hj x b v h
    by_cases hit : weight x = j
    · simp [hit, eq.mpr hit]
    · have nc : ¬ ∀ k, b k = false := fun clear => hit (eq.mp clear)
      simp [hit, nc]

abbrev Resources (u : ℕ) := (k : Probes u) × Coset u k.val
instance resourcesDecEq (u : ℕ) : DecidableEq (Resources u) := Classical.decEq _
abbrev Readout (u : ℕ) := Probes u ⊕ Unit
abbrev Wires (u : ℕ) := Readout u ⊕ (Fin u ⊕ Resources u)
abbrev Data (u : ℕ) := Fin u ⊕ Unit

def dataBits {u : ℕ} (x : Wires u → Bool) : Fin u → Bool := fun i => x (.inr (.inl i))
def targetBit {u : ℕ} (x : Wires u → Bool) : Bool := x (.inl (.inr ()))
def probeBits {u : ℕ} (x : Wires u → Bool) : Probes u → Bool := fun k => x (.inl (.inl k))
def resourceBits {u : ℕ} (x : Wires u → Bool) (k : Probes u) : Coset u k.val → Bool :=
  fun i => x (.inr (.inr ⟨k, i⟩))

/-- Logical input, with zero probes and all supplied signed cosets. -/
def input {u : ℕ} (ψ : Ket (Data u)) : Ket (Wires u) := fun x =>
  if ∀ k, probeBits x k = false then
    ψ (Sum.elim (dataBits x) (fun _ => targetBit x)) *
      ∏ k : Probes u, SumCoset.signed (u + 1) k.val (resourceBits x k)
  else 0

/-- State immediately after the probe bank. -/
def computed {u : ℕ} (j : ℕ) (ψ : Ket (Data u)) : Ket (Wires u) := fun x =>
  ψ (Sum.elim (dataBits x) (fun _ => targetBit x)) *
    block j (dataBits x) (probeBits x) (resourceBits x)

def weightXor {u : ℕ} (j : ℕ) (ψ : Ket (Data u)) : Ket (Data u) := fun v =>
  ψ (Sum.elim (v ∘ Sum.inl) (fun _ => xor (v (.inr ())) (decide (weight (v ∘ Sum.inl) = j))))

def zeroXor {u : ℕ} (x : Wires u → Bool) : Wires u → Bool :=
  Sum.elim (SmallArithmetic.zeroWord (x ∘ Sum.inl)) (x ∘ Sum.inr)

theorem readout_exact {u j : ℕ} (hj : j ≤ u) (ψ : Ket (Data u)) :
    computed j ψ ∘ zeroXor = computed j (weightXor j ψ) := by
  funext x
  exact xor_on_support hj (fun v y => ψ (Sum.elim v (fun _ => y)))
    (dataBits x) (targetBit x) (probeBits x) (resourceBits x)


private theorem run_padded {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    [Fintype B] (p : Program (L ⊕ A)) (ψ : Ket (L ⊕ A)) :
    run (appendWork (B := B) p)
      (relabel (Equiv.sumAssoc L A B) (cleanInput ψ)) =
      relabel (Equiv.sumAssoc L A B) (cleanInput (run p ψ)) := by
  rw [appendWork, rename_run, clean_tensor, parallel_run, run_nil, ← clean_tensor]

theorem clean_scale {L A : Type} [Fintype A] (z : ℂ) (φ : Ket L) :
    cleanInput (A := A) (z • φ) = z • cleanInput φ := by
  funext x
  by_cases zero : ∀ a : A, x (.inr a) = false <;> simp [cleanInput, zero]

/-- Use a supplied clean readout. The probe phase cancels under the native
inverse and the readout's common phase is retained. -/
theorem finish_with_readout {u j : ℕ} (hj : j ≤ u) (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire))
    (probePhase : ℂ)
    (compute : ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) =
      cleanInput (computed j (probePhase • ψ)))
    (b : Paper.Composition.Register) (z : Program (Readout u ⊕ b.Wire)) (readPhase : ℂ)
    (ez : ∀ φ, run z (cleanInput φ) = cleanInput (readPhase • SmallArithmetic.zeroTest φ)) :
    ∃ q : Program (Wires u ⊕ (a.Wire ⊕ b.Wire)),
      depth q ≤ 5 * depth p + depth z ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) =
        readPhase • cleanInput (input (weightXor j ψ)) := by
  let c := SubtractionWrite.carrySpectator (J := Fin u ⊕ Resources u) z
  have read (φ : Ket (Wires u)) : run c (cleanInput φ) = cleanInput (readPhase • (φ ∘ zeroXor)) :=
    SubtractionWrite.carrySpectator_scaled z SmallArithmetic.zeroWord readPhase ez φ
  let middle := onSharedData ([] : Program (Wires u ⊕ a.Wire)) c
  let q := appendWork p ++ middle ++ appendWork (B := b.Wire) (Inverse.program p)
  have pad_depth (r : Program (Wires u ⊕ a.Wire)) :
      depth (appendWork (B := b.Wire) r) = depth r := by
    simp only [appendWork, depth, List.length_map]
    exact (parallel_depth r []).trans (max_zero _)
  have cdepth : depth c = depth z := by
    simp only [c, SubtractionWrite.carrySpectator, depth, List.length_map]
    exact (parallel_depth z []).trans (max_zero _)
  refine ⟨q, ?_, fun ψ => ?_⟩
  · have dm : depth middle = depth c := (onSharedData_depth _ _).trans (Nat.zero_add _)
    have h₁ := pad_depth p
    have h₂ := (pad_depth (Inverse.program p)).trans (Inverse.depth_program p)
    simp only [q, depth, List.length_append] at h₁ h₂ dm cdepth ⊢
    omega
  · have lift (ξ : Ket (Data u)) :
        run (appendWork (B := b.Wire) p) (cleanInput (input ξ)) =
          cleanInput (computed j (probePhase • ξ)) := by
      rw [← nested_input (A := a.Wire) (B := b.Wire) (input ξ),
        run_padded, compute, nested_input]
    have mid (φ : Ket (Wires u)) :
        run middle (cleanInput φ) = cleanInput (readPhase • (φ ∘ zeroXor)) :=
      onSharedData_exact _ _ id _ (fun _ => rfl) read φ
    dsimp only [q]
    rw [run_append, run_append, lift, mid, readout_exact hj]
    rw [show weightXor j (probePhase • ψ) = probePhase • weightXor j ψ from rfl,
      clean_scale, ← lift, ← linearRun_apply, map_smul, linearRun_apply]
    rw [← nested_input (A := a.Wire) (B := b.Wire) (input (weightXor j ψ)),
      run_padded, run_padded, Inverse.cancel, nested_input]

/-- Attach the all-zero readout and the exact inverse to a native probe
bank. The result restores every supplied signed coset and zero probe,
including when some probes were entangled with their resource registers. -/
theorem finish {u j : ℕ} (hj : j ≤ u) (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire))
    (compute : ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) = cleanInput (computed j ψ)) :
    ∃ (b : Paper.Composition.Register) (q : Program (Wires u ⊕ (a.Wire ⊕ b.Wire))),
      depth q ≤ 5 * depth p + SmallArithmetic.depthBudget (Nat.clog 2 (u + 1)) ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) = cleanInput (input (weightXor j ψ)) := by
  obtain ⟨b, z, _, dz, _, ez⟩ := SmallArithmetic.all_zero (Nat.clog 2 (u + 1))
  obtain ⟨q, dq, eq⟩ := finish_with_readout hj a p 1
    (fun ψ => by simpa only [one_smul] using compute ψ) b z 1
    (fun φ => by simpa only [one_smul] using ez φ)
  exact ⟨b, q, dq.trans (Nat.add_le_add_left dz _), fun ψ => by simpa only [one_smul] using eq ψ⟩

end

end DepthReduction.Exact.WeightProbe
