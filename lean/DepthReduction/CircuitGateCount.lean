module

public import DepthReduction.CircuitInverse

/-! # Gate-count accounting for ordinary circuit composition -/

@[expose] public section

namespace DepthReduction.Circuit

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def gateCount (p : Program A) : ℕ := (p.map (fun l => l.gates.length)).sum

@[simp] theorem gateCount_nil : gateCount ([] : Program A) = 0 := rfl

@[simp] theorem gateCount_cons (l : Layer A) (p : Program A) :
    gateCount (l :: p) = l.gates.length + gateCount p := rfl

@[simp] theorem gateCount_append (p q : Program A) :
    gateCount (p ++ q) = gateCount p + gateCount q := by
  simp [gateCount]

@[simp] theorem gateCount_rename (e : A ↪ B) (p : Program A) :
    gateCount (p.map (Layer.rename e)) = gateCount p := by
  induction p with
  | nil => rfl
  | cons l p ih => simp [Layer.rename, ih]

@[simp] theorem gateCount_serial (gs : List (Gate A)) :
    gateCount (serial gs) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [serial] at ih ⊢; omega

private theorem gateCount_parallelLayer (l : Layer A) (r : Layer B) :
    (parallelLayer l r).gates.length = l.gates.length + r.gates.length := by
  simp [parallelLayer, Layer.rename]

private theorem gateCount_parallel_left_idle (p : Program A) :
    gateCount (p.map (parallelLayer · (idle : Layer B))) = gateCount p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have iz : (idle : Layer B).gates.length = 0 := rfl
    simp only [List.map_cons, gateCount_cons, gateCount_parallelLayer, iz, add_zero, ih]

@[simp] theorem gateCount_parallel (p : Program A) (q : Program B) :
    gateCount (parallel p q) = gateCount p + gateCount q := by
  induction p generalizing q with
  | nil =>
    simp only [parallel, gateCount_nil, zero_add]
    induction q with
    | nil => rfl
    | cons l q ih => simpa [gateCount_parallelLayer, idle] using congrArg (l.gates.length + ·) ih
  | cons l p ih =>
    cases q with
    | nil =>
      have iz : (idle : Layer B).gates.length = 0 := rfl
      simp only [parallel, gateCount_cons, gateCount_nil, gateCount_parallelLayer, iz, add_zero,
        gateCount_parallel_left_idle]
    | cons r q =>
      simp only [parallel, gateCount_cons, gateCount_parallelLayer, ih]
      omega

theorem gateCount_inverse (p : Program A) : gateCount (Inverse.program p) ≤ 4 * gateCount p := by
  induction p with
  | nil => simp [Inverse.program]
  | cons l p ih =>
    have h (b : Bool) : (Inverse.correctionLayer (Inverse.reversed l) b).gates.length ≤ l.gates.length := by
      simpa [Inverse.correctionLayer, Inverse.reversed] using
        List.length_filterMap_le (f := Inverse.corrector b) (l := l.gates.reverse)
    have rev : (Inverse.reversed l).gates.length = l.gates.length := List.length_reverse
    simp only [Inverse.program, Inverse.layer, gateCount_append, gateCount_cons, gateCount_nil, rev]
    have f := h false
    have t := h true
    omega

end DepthReduction.Circuit
