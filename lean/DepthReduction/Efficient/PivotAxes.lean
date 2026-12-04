module

public import DepthReduction.Efficient.PivotSchedule
public import DepthReduction.ExtractionOrdering
public import DepthReduction.GraphPhase

/-! # Axes rotated by the optimized pivot schedule -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit Slots

variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def frameSign (g : Graph V q) (s : ℕ) (x : V → Bool) : ℂ :=
  ∏ e : Port g, if (g.stage e.val.1).val < s then phase (x e.val.1 && x e.val.2) else 1

/-- The input sign on one pivot is the parity of its earlier anticommuting
neighbors. -/
noncomputable def axisSign (g : Graph V q) (v : V) (x : V → Bool) : ℂ :=
  ∏ e : Port g, if e.val.2 = v then phase (x e.val.1) else 1

/-- Toggle the selected pivot and retain every other bit. -/
def flipPivot (v : V) (x : V → Bool) : V → Bool :=
  Function.update x v (!x v)

private theorem frameSign_flip (g : Graph V q) (v : V) (x : V → Bool) :
    frameSign g (g.stage v).val (flipPivot v x) =
      axisSign g v x * frameSign g (g.stage v).val x := by
  rw [frameSign,axisSign,frameSign,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have order : (g.stage e.val.1).val < (g.stage e.val.2).val := e.property.2
  by_cases dst : e.val.2 = v
  · have src : e.val.1 ≠ v := by intro h; rw [h,dst] at order; omega
    rw [dst] at order
    cases h₁ : x e.val.1 <;> cases h₂ : x v <;>
      simp [dst,flipPivot,phase,order,Function.update_of_ne src,h₁,h₂]
  · by_cases src : e.val.1 = v
    · simp [src,dst]
    · simp [dst,flipPivot,Function.update_of_ne src]

/-- Conjugating X by the prior edges adds Z on all its earlier anticommuting
neighbors. -/
noncomputable def pivotAxis (g : Graph V q) (v : V) (ψ : Ket V) : Ket V :=
  fun x => axisSign g v x * ψ (flipPivot v x)

private noncomputable def wireX (v : V) (ψ : Ket V) : Ket V := fun x => ψ (flipPivot v x)

omit [DecidableEq V] in
private theorem sign_sq (g : Graph V q) (s : ℕ) (x : V → Bool) :
    frameSign g s x * frameSign g s x = 1 := by
  simpa [graphFrame,frameSign] using
    congrFun (graphFrame_involution g s (fun _ => 1)) x

/-- Conjugation only involves edges which have already been emitted. -/
private theorem frameWireX (g : Graph V q) (v : V) (ψ : Ket V) :
    graphFrame g (g.stage v).val (wireX v (graphFrame g (g.stage v).val ψ)) =
      pivotAxis g v ψ := by
  funext x
  change frameSign g (g.stage v).val x *
    (frameSign g (g.stage v).val (flipPivot v x) * ψ (flipPivot v x)) = _
  rw [frameSign_flip]
  change _ = axisSign g v x * ψ (flipPivot v x)
  linear_combination (axisSign g v x * ψ (flipPivot v x)) * sign_sq g (g.stage v).val x

/-- The two coefficients of a T rotation expressed using the identity and
its Pauli axis. -/
noncomputable def axisCoefficient (flipped : Bool) : ℂ :=
  if flipped then (1 - eighthRoot) / 2 else (1 + eighthRoot) / 2

private noncomputable def rotateWire (v : V) (ψ : Ket V) : Ket V :=
  (Gate.H v).act ((Gate.T v).act ((Gate.H v).act ψ))

omit [Fintype V] in
private theorem rotateWire_exact (v : V) (ψ : Ket V) (x : V → Bool) :
    rotateWire v ψ x = axisCoefficient false * ψ x + axisCoefficient true * wireX v ψ x := by
  conv_rhs => rw [show ψ x = ψ (Function.update x v (x v)) from
    congrArg ψ (Function.update_eq_self v x).symm]
  cases bit : x v <;>
    simp [rotateWire,Gate.act,Slots.H,phase,axisCoefficient,wireX,flipPivot,bit,
      Function.update_idem] <;>
    first
    | linear_combination (ψ (Function.update x v false) + ψ (Function.update x v true) -
        eighthRoot * (ψ (Function.update x v false) - ψ (Function.update x v true))) * scale_sq
    | linear_combination (ψ (Function.update x v false) + ψ (Function.update x v true) +
        eighthRoot * (ψ (Function.update x v false) - ψ (Function.update x v true))) * scale_sq

/-- A T rotation about one pivot's previous-neighbor Pauli axis. -/
noncomputable def axisRotation (g : Graph V q) (v : V) (ψ : Ket V) : Ket V :=
  fun x => axisCoefficient false * ψ x + axisCoefficient true * pivotAxis g v ψ x

private theorem frame_rotateWire (g : Graph V q) (v : V) (ψ : Ket V) :
    graphFrame g (g.stage v).val (rotateWire v (graphFrame g (g.stage v).val ψ)) =
      axisRotation g v ψ := by
  funext x
  change frameSign g (g.stage v).val x * rotateWire v (graphFrame g (g.stage v).val ψ) x = _
  rw [rotateWire_exact,mul_add]
  have commute (a b : ℂ) : frameSign g (g.stage v).val x * (a * b) =
      a * (frameSign g (g.stage v).val x * b) := mul_left_comm ..
  rw [commute,commute]
  change axisCoefficient false * graphFrame g (g.stage v).val (graphFrame g (g.stage v).val ψ) x +
    axisCoefficient true * graphFrame g (g.stage v).val
      (wireX v (graphFrame g (g.stage v).val ψ)) x = _
  rw [graphFrame_involution,frameWireX]
  rfl

omit [Fintype V] in
private theorem move_single (v : V) (vs : List V) (fresh : v ∉ vs)
    (g h : V → Gate V) (hg : ∀ u, (g u).support = {u}) (hh : ∀ u, (h u).support = {u})
    (ψ : Ket V) :
    (g v).act (sweep (vs.map h) ψ) = sweep (vs.map h) ((g v).act ψ) := by
  simpa only [sweep_cons,sweep_nil] using
    ExtractionOrdering.sweep_commute [g v] (vs.map h) (by
      intro a ha b hb
      obtain rfl : a = g v := by simpa using ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
      rw [hg,hh]
      simpa [Finset.disjoint_singleton] using show v ≠ u from fun eq => fresh (eq ▸ hu)) ψ

omit [Fintype V] in
private theorem rotateWire_mask (vs : List V) (nd : vs.Nodup) (ψ : Ket V) :
    sweep (vs.map Gate.H) (sweep (vs.map Gate.T) (sweep (vs.map Gate.H) ψ)) =
      vs.foldl (fun χ v => rotateWire v χ) ψ := by
  induction vs generalizing ψ with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,sweep_cons,List.foldl_cons]
    have fresh := (List.nodup_cons.mp nd).1
    rw [move_single v vs fresh Gate.T Gate.H (fun _ => rfl) (fun _ => rfl),
      move_single v vs fresh Gate.H Gate.T (fun _ => rfl) (fun _ => rfl),
      move_single v vs fresh Gate.H Gate.H (fun _ => rfl) (fun _ => rfl),ih nd.of_cons]
    rfl

private theorem axis_fold (g : Graph V q) (s : ℕ) (vs : List V)
    (now : ∀ v ∈ vs, (g.stage v).val = s) (ψ : Ket V) :
    graphFrame g s (vs.foldl (fun χ v => rotateWire v χ) (graphFrame g s ψ)) =
      vs.foldl (fun χ v => axisRotation g v χ) ψ := by
  induction vs generalizing ψ with
  | nil => exact graphFrame_involution g s ψ
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have one : graphFrame g s (rotateWire v (graphFrame g s ψ)) = axisRotation g v ψ :=
      (now v (by simp)) ▸ frame_rotateWire g v ψ
    rw [← one,← ih (fun u hu => now u (by simp [hu])),graphFrame_involution]

/-- The conjugated stage implements one rotation on each pivot with that
stage, in the circuit layer's ordering. -/
theorem axisStep_exact (g : Graph V q) (s : ℕ) (ψ : Ket V) :
    axisStep g s ψ = (Finset.univ.filter (fun i => (g.stage i).val = s)).toList.foldl
      (fun χ v => axisRotation g v χ) ψ := by
  simp only [axisStep,logicalRotation,startClock,logicalLayer,singleLayer,ite_true,
    Bool.false_eq_true,ite_false]
  rw [rotateWire_mask _ (Finset.nodup_toList _)]
  exact axis_fold g s _ (by simp) ψ

/-- The remaining graph Clifford can be erased in five native clocks on the
already-clean port register. Alternatively its gates may be compiled as
part of the last exterior Clifford. -/
noncomputable def clearFrame (g : Graph V q) : Program (Wires g) :=
  GraphPhase.compile (fun e : Port g => e.val.1) (fun e => e.val.2)

theorem clearFrame_depth (g : Graph V q) : depth (clearFrame g) = 5 := rfl

theorem clearFrame_exact (g : Graph V q) (ψ : Ket V) :
    run (clearFrame g) (cleanInput ψ) = cleanInput (graphFrame g q ψ) := by
  rw [clearFrame,GraphPhase.exact_action]
  congr 1
  funext x
  have earlier (e : Port g) : (g.stage e.val.1).val < q := (g.stage e.val.1).isLt
  simp only [GraphPhase.phase,graphFrame,earlier,ite_true,Bool.and_comm]

/-- Exact clean execution for the chronological product of the pivot axes. -/
theorem pivotSchedule_exact (g : Graph V (q+1)) (ψ : Ket V) :
    run (entry g ++ middle g ++ exit g ++ clearFrame g) (cleanInput ψ) =
      cleanInput ((List.range (q+1)).foldl (fun χ s =>
        (Finset.univ.filter (fun i => (g.stage i).val = s)).toList.foldl
          (fun φ v => axisRotation g v φ) χ) ψ) := by
  rw [run_append,axisSchedule_exact,clearFrame_exact,graphFrame_involution]
  simp only [axisStep_exact]

end DepthReduction.Efficient.Pivots
