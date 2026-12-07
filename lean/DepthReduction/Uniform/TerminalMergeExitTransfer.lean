module

public import DepthReduction.ExtractionClifford
public import DepthReduction.Parallel

/-! # Phase-exact binary transfer of the ordered exit corrections -/

@[expose] public section

namespace DepthReduction.Uniform.ExitTransfer

open Circuit

variable {W : Type} [DecidableEq W]

/-- A controlled Pauli in the physical chart. The control is the selected
record port, and the target is the old wire receiving the correction. -/
structure Axis (W : Type) where
  port : W
  data : W
  distinct : port ≠ data
  x : Bool

def Axis.gates (a : Axis W) : List (Gate W) :=
  if a.x then [.cnot a.port a.data a.distinct]
  else [.H a.data,.cnot a.port a.data a.distinct,.H a.data]

def program (us : List (Axis W)) : Program W :=
  serial (us.flatMap Axis.gates)

/-- The input coordinate queried when evaluating one output coefficient. -/
def Axis.pull (a : Axis W) (w : W → Bool) : W → Bool :=
  if a.x then Function.update w a.data (xor (w a.data) (w a.port)) else w

def Axis.sign (a : Axis W) (w : W → Bool) : Bool :=
  !a.x && w a.port && w a.data

private theorem update_flip (c d : W) (w : W → Bool) :
    flipTargets c {d} w = Function.update w d (xor (w d) (w c)) := by
  funext j
  by_cases same : j = d <;> simp [same,flipTargets,Function.update_of_ne]

private theorem cz_apply (c d : W) (different : c ≠ d) (ψ : Ket W) (w : W → Bool) :
    sweep [.H d,.cnot c d different,.H d] ψ w = Slots.phase (w c && w d) * ψ w := by
  simp only [sweep_cons,sweep_nil,Gate.act,update_flip,Function.update_self,Function.update_of_ne different,
    Function.update_idem]
  cases hc : w c <;> cases hd : w d <;>
    simp [Slots.H,Slots.phase,hc,hd,Function.update_idem]
  all_goals first
    | rw [← hd,Function.update_eq_self]; linear_combination (2*ψ w) * Slots.scale_sq
    | rw [← hd,Function.update_eq_self]; linear_combination -(2*ψ w) * Slots.scale_sq

theorem Axis.coefficient (a : Axis W) (ψ : Ket W) (w : W → Bool) :
    sweep a.gates ψ w = Slots.phase (a.sign w) * ψ (a.pull w) := by
  by_cases active : a.x = true
  · simp [Axis.gates,Axis.pull,Axis.sign,active,Gate.act,sweep_cons,sweep_nil,Slots.phase,update_flip]
  · have zero : a.x = false := Bool.eq_false_iff.mpr active
    simpa only [Axis.gates,Axis.pull,Axis.sign,zero,Bool.false_eq_true,ite_false,Bool.not_false,
      Bool.true_and] using cz_apply a.port a.data a.distinct ψ w

/-- The scan is backward in clock order. It updates the queried bit
word and accumulates the quadratic signs at their actual times. -/
def transfer (us : List (Axis W)) (y : W → Bool) : (W → Bool) × Bool :=
  us.foldr (fun a z => (a.pull z.1, xor z.2 (a.sign z.1))) (y,false)

theorem transfer_cons (a : Axis W) (as : List (Axis W)) (y : W → Bool) :
    transfer (a::as) y = (a.pull (transfer as y).1, xor (transfer as y).2 (a.sign (transfer as y).1)) := rfl

private theorem phase_xor (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

/-- One exact coefficient formula for the full correction chain on
arbitrary kets. There is no untracked global phase. -/
theorem run_transfer (us : List (Axis W)) (ψ : Ket W) (y : W → Bool) :
    run (program us) ψ y = Slots.phase (transfer us y).2 * ψ (transfer us y).1 := by
  induction us generalizing ψ with
  | nil => simp [program,transfer,serial,run,Slots.phase]
  | cons a as ih =>
    simp only [program,List.flatMap_cons,run_serial,sweep_append,transfer_cons]
    have tail := ih (sweep a.gates ψ)
    rw [program,run_serial] at tail
    rw [tail,Axis.coefficient,phase_xor,mul_assoc]

/-- Put one extracted axis on its actual physical endpoints. -/
def placeAxis {A R : Type} (e : A ⊕ R ↪ W) (a : ExtractionClifford.Axis A R) : Axis W :=
  ⟨e (.inr a.port),e (.inl a.data),e.injective.ne (by simp),a.x⟩

theorem placedInteractions {A R : Type} [DecidableEq A] [DecidableEq R]
    (e : A ⊕ R ↪ W) (as : List (ExtractionClifford.Axis A R)) :
    program (as.map (placeAxis e)) = (ExtractionClifford.interactions as).map (Layer.rename e) := by
  have one (a : ExtractionClifford.Axis A R) :
      (placeAxis e a).gates = a.gates.map (Gate.rename e) := by
    cases a with | mk data port x => cases x <;> rfl
  unfold program ExtractionClifford.interactions
  rw [List.flatMap_map]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,one,serial,List.map_append,List.map_map] at ih ⊢
    rw [ih]
    simp only [Function.comp_def,Layer.rename,List.map_singleton]

end DepthReduction.Uniform.ExitTransfer
