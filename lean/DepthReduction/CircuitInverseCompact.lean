module

public import DepthReduction.RoundUndo

/-! # Native inversion with idle correction clocks removed -/

@[expose] public section

namespace DepthReduction.Circuit.Inverse

open Pairing.PreparationUndo

variable {W : Type} [DecidableEq W]

/-- Remove a correction clock when it has no gates. The source clock itself
is retained so that one clock suffices for each Hadamard or fanout layer. -/
def compactLayer (l : Layer W) : Program W :=
  ((layer l).take 3).filter (fun correction => !correction.gates.isEmpty) ++ [reversed l]

/-- The native inverse emits only correction clocks containing gates. -/
def compact : Program W → Program W
  | [] => []
  | l :: p => compact p ++ compactLayer l

private theorem run_filter_nonempty (p : Program W) (ψ : Ket W) :
    run (p.filter (fun l => !l.gates.isEmpty)) ψ = run p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    cases hg : l.gates with
    | nil => simp [hg, run_cons, sweep_nil, ih]
    | cons g gs => simp [hg, run_cons, ih]

theorem compactLayer_exact (l : Layer W) (ψ : Ket W) : run (compactLayer l) ψ = run (layer l) ψ := by
  rw [compactLayer, run_append, run_filter_nonempty]
  rfl

/-- Exact on the whole register, including when the source has dirty work. -/
theorem compact_cancel (p : Program W) (ψ : Ket W) : run (compact p) (run p ψ) = ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => rw [compact, run_append, run_cons, ih, compactLayer_exact, cancel_layer]

theorem compact_append (p q : Program W) : compact (p ++ q) = compact q ++ compact p := by
  induction p with
  | nil => simp [compact]
  | cons l p ih => simp [compact, ih, List.append_assoc]

/-- Whether a gate needs a phase correction when it is inverted. -/
def phaseGate : Gate W → Bool
  | .S _ | .T _ => true
  | _ => false

/-- Whether the clock contains an S or T gate. -/
def phaseClock (l : Layer W) : Bool := l.gates.any phaseGate

@[simp] theorem phaseGate_rename {V : Type} [DecidableEq V] (e : W ↪ V) (g : Gate W) :
    phaseGate (g.rename e) = phaseGate g := by
  cases g <;> rfl

@[simp] theorem phaseClock_rename {V : Type} [DecidableEq V] (e : W ↪ V) (l : Layer W) :
    phaseClock (l.rename e) = phaseClock l := by
  simp [phaseClock, Layer.rename, List.any_map, Function.comp_def]

@[simp] theorem phaseClock_idle : phaseClock (idle : Layer W) = false := rfl

@[simp] theorem phaseClock_parallel {V : Type} [DecidableEq V] (l : Layer W) (r : Layer V) :
    phaseClock (parallelLayer l r) = (phaseClock l || phaseClock r) := by
  change (((l.rename Function.Embedding.inl).gates ++ (r.rename Function.Embedding.inr).gates).any
      phaseGate) = _
  rw [List.any_append]
  exact congrArg₂ (· || ·) (phaseClock_rename _ l) (phaseClock_rename _ r)

theorem phaseClock_off_iff (l : Layer W) : phaseClock l = false ↔ ∀ g ∈ l.gates, Reflection g := by
  rw [phaseClock, List.any_eq_false]
  apply forall_congr'
  intro g
  cases g <;> simp [phaseGate, Reflection]

private theorem correction_empty (l : Layer W) (b : Bool) (h : phaseClock l = false) :
    (correctionLayer (reversed l) b).gates = [] := by
  rw [phaseClock_off_iff] at h
  change (l.gates.reverse.filterMap (corrector b)) = []
  rw [List.filterMap_eq_nil_iff]
  intro g hg
  have hr := h g (List.mem_reverse.mp hg)
  cases g <;> simp_all [Reflection, corrector]

theorem compactLayer_depth_reflection (l : Layer W) (h : phaseClock l = false) :
    depth (compactLayer l) = 1 := by
  simp [compactLayer, layer, depth, correction_empty l false h, correction_empty l true h]

theorem compactLayer_depth (l : Layer W) : depth (compactLayer l) ≤ 1 + 3 * (phaseClock l).toNat := by
  cases h : phaseClock l with
  | false => simp [compactLayer_depth_reflection l h]
  | true =>
    have hle := List.length_filter_le (fun c : Layer W => !c.gates.isEmpty) ((layer l).take 3)
    have ht : ((layer l).take 3).length = 3 := rfl
    simp only [compactLayer, depth, List.length_append, List.length_singleton, h, Bool.toNat_true] at *
    omega

/-- The inverse pays at most three extra clocks per phase-bearing source clock. -/
theorem compact_depth (p : Program W) :
    depth (compact p) ≤ depth p + 3 * (p.countP phaseClock) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons l p ih =>
    have h := compactLayer_depth l
    rw [compact]
    simp only [depth, List.length_append, List.length_cons] at *
    cases hp : phaseClock l <;> simp [hp] at * <;> omega

theorem compact_depth_le (p : Program W) : depth (compact p) ≤ 4 * depth p := by
  have h := compact_depth p
  have hh := List.countP_le_length (p := phaseClock) (l := p)
  change (compact p).length ≤ 4 * p.length
  unfold depth at h
  omega

theorem compact_depth_reflection (p : Program W) (h : reflectionProgram p) :
    depth (compact p) = depth p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have hl := (phaseClock_off_iff l).mpr (h l (by simp))
    have hsub : reflectionProgram p := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have eq : depth (compact (l :: p)) = depth (compact p) + depth (compactLayer l) :=
      List.length_append
    rw [eq, compactLayer_depth_reflection l hl, ih hsub]
    rfl

private theorem correction_last_empty (l : Layer W)
    (h : ∀ g ∈ l.gates, ∀ i, g ≠ Gate.T i) :
    (correctionLayer (reversed l) true).gates = [] := by
  change (l.gates.reverse.filterMap (corrector true)) = []
  rw [List.filterMap_eq_nil_iff]
  intro g hg
  cases g with
  | T i => exact False.elim (h (.T i) (List.mem_reverse.mp hg) i rfl)
  | H | S | cnot | fanout => rfl

theorem compactLayer_depth_noT (l : Layer W) (h : ∀ g ∈ l.gates, ∀ i, g ≠ Gate.T i) :
    depth (compactLayer l) ≤ 1 + 2 * (phaseClock l).toNat := by
  cases hp : phaseClock l
  · simp [compactLayer_depth_reflection l hp]
  · let a := correctionLayer (reversed l) false
    let b := correctionLayer (reversed l) true
    have hb : b.gates = [] := correction_last_empty l h
    have he : (layer l).take 3 = [a, a] ++ [b] := rfl
    have hf := List.length_filter_le (fun c : Layer W => !c.gates.isEmpty) [a, a]
    unfold compactLayer depth
    rw [he, List.filter_append]
    simpa [hb] using Nat.add_le_add_right hf 1

theorem compact_depth_noT (p : Program W) (h : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ i, g ≠ Gate.T i) :
    depth (compact p) ≤ depth p + 2 * (p.countP phaseClock) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons l p ih =>
    have hl := compactLayer_depth_noT l (h l (by simp))
    have hz := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [compact]
    simp only [depth, List.length_append, List.length_cons] at *
    cases hp : phaseClock l <;> simp [hp] at * <;> omega

end DepthReduction.Circuit.Inverse
