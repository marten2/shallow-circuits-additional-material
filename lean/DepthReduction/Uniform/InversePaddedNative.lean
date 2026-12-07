module

public import DepthReduction.CircuitInverse
public import DepthReduction.Uniform.CircuitEncoding

/-! # Native inversion with a fixed-width correction record for each gate -/

@[expose] public section

namespace DepthReduction.Uniform.InversePaddedNative

open Circuit CircuitCode

variable {W : Type} [DecidableEq W]

/-- Every native gate has a distinguished port in its support. -/
def anchor : Gate W → W
  | .H j | .S j | .T j | .cnot j _ _ | .fanout j _ _ => j

theorem anchor_mem (g : Gate W) : anchor g ∈ g.support := by
  cases g <;> simp [anchor,Gate.support]

/-- Absent phase corrections are empty fanouts on a source port. This
keeps one ordered gate record for every input gate on every output clock. -/
def corrected (last : Bool) (g : Gate W) : Gate W :=
  (Inverse.corrector last g).getD (.fanout (anchor g) ∅ (by simp))

theorem corrected_support (last : Bool) (g : Gate W) :
    (corrected last g).support ⊆ g.support := by
  cases g <;> cases last <;> simp [corrected,Inverse.corrector,anchor,Gate.support]

def correction (last : Bool) (l : Layer W) : Layer W :=
  ⟨l.gates.map (corrected last),List.pairwise_map.mpr (l.disjoint.imp
    (fun h => Disjoint.mono (corrected_support last _) (corrected_support last _) h))⟩

private theorem correctSweep (last : Bool) (gs : List (Gate W)) (ψ : Ket W) :
    sweep (gs.map (corrected last)) ψ = sweep (gs.filterMap (Inverse.corrector last)) ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,sweep_cons,ih,List.filterMap_cons]
    cases h : Inverse.corrector last g with
    | none =>
      have idle : (corrected last g).act ψ = ψ := by
        funext x
        simp only [corrected,h,Option.getD_none,Gate.act]
        congr 1
      rw [idle]
    | some c => simp [corrected,h,sweep_cons]

def layer (l : Layer W) : Program W :=
  let r := Inverse.reversed l
  [correction false r,correction false r,correction true r,r]

/-- An exact inverse of a native clock list with four output clocks for
each input clock and one output gate per input gate in every clock. -/
def program (p : Program W) : Program W := p.reverse.flatMap layer

theorem layer_exact (l : Layer W) (ψ : Ket W) :
    run (layer l) ψ = run (Inverse.layer l) ψ := by
  simp only [layer,Inverse.layer,run_cons,run_nil]
  let gs := (Inverse.reversed l).gates
  change sweep gs (sweep (gs.map (corrected true)) (sweep (gs.map (corrected false))
    (sweep (gs.map (corrected false)) ψ))) = _
  rw [correctSweep,correctSweep,correctSweep]
  rfl

theorem program_exact (p : Program W) (ψ : Ket W) :
    run (program p) ψ = run (Inverse.program p) ψ := by
  induction p with
  | nil => rfl
  | cons l q ih =>
    rw [program,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      run_append,layer_exact,Inverse.program,run_append]
    exact congrArg (run (Inverse.layer l)) ih

theorem program_cancel (p : Program W) (ψ : Ket W) :
    run (program p) (run p ψ) = ψ := by
  rw [program_exact,Inverse.cancel]

theorem program_depth (p : Program W) : depth (program p) = 4*depth p := by
  simp [program,depth,List.length_flatMap,layer,Nat.mul_comm]

private theorem corrected_rename {V : Type} [DecidableEq V] (f : W ↪ V)
    (last : Bool) (g : Gate W) :
    (corrected last g).rename f = corrected last (g.rename f) := by
  cases g <;> cases last <;> simp [corrected,Inverse.corrector,anchor,Gate.rename]

private theorem layer_congr {l r : Layer W} (h : l.gates = r.gates) : l = r := by
  cases l
  cases r
  cases h
  rfl

private theorem correction_rename {V : Type} [DecidableEq V] (f : W ↪ V)
    (last : Bool) (l : Layer W) :
    (correction last l).rename f = correction last (l.rename f) := by
  apply layer_congr
  simp [correction,Layer.rename,List.map_map,Function.comp_def,corrected_rename]

private theorem reversed_rename {V : Type} [DecidableEq V] (f : W ↪ V) (l : Layer W) :
    (Inverse.reversed l).rename f = Inverse.reversed (l.rename f) := by
  apply layer_congr
  simp [Inverse.reversed,Layer.rename]

private theorem layer_rename {V : Type} [DecidableEq V] (f : W ↪ V) (l : Layer W) :
    (layer l).map (Layer.rename f) = layer (l.rename f) := by
  simp [layer,correction_rename,reversed_rename]

theorem program_rename {V : Type} [DecidableEq V] (f : W ↪ V) (p : Program W) :
    (program p).map (Layer.rename f) = program (p.map (Layer.rename f)) := by
  simp only [program,List.map_flatMap,← List.map_reverse,List.flatMap_map,layer_rename]

/-- The gate record version of the same padded correction. -/
def correctionCode (last : Bool) : GateCode → GateCode
  | .S j => if last then .fanout j [] else .S j
  | .T j => .S j
  | .H j | .cnot j _ | .fanout j _ => .fanout j []

theorem correctionCode_encode {w : ℕ} (last : Bool) (g : Gate (Fin w)) :
    correctionCode last (GateCode.encode g) = GateCode.encode (corrected last g) := by
  cases g <;> cases last <;>
    simp [correctionCode,GateCode.encode,corrected,Inverse.corrector,anchor]

def clockCode (r : List GateCode) : List (List GateCode) :=
  [r.reverse.map (correctionCode false),r.reverse.map (correctionCode false),
   r.reverse.map (correctionCode true),r.reverse]

def code (c : CircuitCode) : CircuitCode :=
  ⟨c.width,c.clocks.reverse.flatMap clockCode⟩

theorem code_encode {w : ℕ} (p : Program (Fin w)) : code (encode p) = encode (program p) := by
  have one (l : Layer (Fin w)) :
      clockCode (l.gates.map GateCode.encode) = (layer l).map (fun c => c.gates.map GateCode.encode) := by
    simp [clockCode,layer,correction,Inverse.reversed,List.map_reverse,List.map_map,
      Function.comp_def,correctionCode_encode]
  simp only [code,encode,program,← List.map_reverse,List.flatMap_map,List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro l _
  exact one l

end DepthReduction.Uniform.InversePaddedNative
