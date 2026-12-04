module

public import DepthReduction.FourierSlots

/-! # Physical fanout circuit model

A clock layer carries the disjoint-support condition. The clean implementation
relation compares linear extensions on the joint logical and ancillary space
using one global phase for every input, including an arbitrary reference.
-/

@[expose] public section

namespace DepthReduction.Circuit

variable {ι : Type*} [DecidableEq ι]

abbrev Ket (ι : Type*) := (ι → Bool) → ℂ

inductive Gate (ι : Type*) [DecidableEq ι] where
  | H (wire : ι)
  | S (wire : ι)
  | T (wire : ι)
  | cnot (control target : ι) (distinct : control ≠ target)
  | fanout (control : ι) (targets : Finset ι) (separate : control ∉ targets)

def Gate.support : Gate ι → Finset ι
  | .H q | .S q | .T q => {q}
  | .cnot c q _ => {c,q}
  | .fanout c qs _ => insert c qs

def flipTargets (c : ι) (qs : Finset ι) (x : ι → Bool) (j : ι) :=
  if j ∈ qs then xor (x j) (x c) else x j

theorem flipTargets_twice (c : ι) (qs : Finset ι) (safe : c ∉ qs) :
    Function.Involutive (flipTargets c qs) := by
  intro x
  funext j
  by_cases h : j ∈ qs <;> simp [flipTargets, safe, h]

noncomputable def eighthRoot : ℂ := Slots.scale * (1 + Complex.I)

noncomputable def Gate.act : Gate ι → Ket ι → Ket ι
  | .H q, ψ => fun x => Slots.H (fun b => ψ (Function.update x q b)) (x q)
  | .S q, ψ => fun x => (if x q then Complex.I else 1) * ψ x
  | .T q, ψ => fun x => (if x q then eighthRoot else 1) * ψ x
  | .cnot c q _, ψ => fun x => ψ (flipTargets c {q} x)
  | .fanout c qs _, ψ => fun x => ψ (flipTargets c qs x)

theorem fanout_self_inverse (c : ι) (qs : Finset ι) (hc : c ∉ qs) (ψ : Ket ι) :
    (Gate.fanout c qs hc).act ((Gate.fanout c qs hc).act ψ) = ψ := by
  funext x
  exact congrArg ψ (flipTargets_twice c qs hc x)

structure Layer (ι : Type*) [DecidableEq ι] where
  gates : List (Gate ι)
  disjoint : gates.Pairwise (fun g h => Disjoint g.support h.support)

abbrev Program (ι : Type*) [DecidableEq ι] := List (Layer ι)

noncomputable def run (program : Program ι) (ψ : Ket ι) :=
  program.foldl (fun state layer => layer.gates.foldl (fun v g => g.act v) state) ψ

def depth (program : Program ι) := program.length

/-- Append zero workspace on the disjoint union of logical and ancillary wires. -/
def cleanInput {L A : Type*} [Fintype A] (ψ : Ket L) (x : L ⊕ A → Bool) : ℂ :=
  if ∀ a, x (.inr a) = false then ψ (x ∘ Sum.inl) else 0

def Clean {L A : Type*} [Fintype A] [DecidableEq L] [DecidableEq A]
    (program : Program (L ⊕ A)) (U : Ket L → Ket L) : Prop :=
  ∃ phase : ℂ, ‖phase‖ = 1 ∧
    ∀ ψ, run program (cleanInput ψ) = phase • cleanInput (U ψ)

theorem clean_with_reference {L A S : Type*} [Fintype A] [DecidableEq L] [DecidableEq A]
    {program : Program (L ⊕ A)} {U : Ket L → Ket L} (h : Clean program U) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ (Ψ : S → Ket L) (s : S),
      run program (cleanInput (Ψ s)) = phase • cleanInput (U (Ψ s)) := by
  obtain ⟨c,hc,action⟩ := h
  exact ⟨c,hc,fun Ψ s => action (Ψ s)⟩

end DepthReduction.Circuit
