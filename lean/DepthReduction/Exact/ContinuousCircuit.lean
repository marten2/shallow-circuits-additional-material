module

public import DepthReduction.Exact.ObliviousAA
public import DepthReduction.GeneralClifford

/-! # Continuous gates and local layers on the native wire model -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit
open ObliviousAA (RegisterKet)

noncomputable section

/-- A local unitary on k wires, as an isometric linear equivalence. -/
abbrev LocalUnitary (k : ℕ) := RegisterKet (Fin k) ≃ₗᵢ[ℂ] RegisterKet (Fin k)

inductive CGate (W : Type) [DecidableEq W] where
  | native (g : Gate W)
  | phase (q : W) (angle : ℝ)
  | local (k : ℕ) (ports : Fin k ↪ W) (U : LocalUnitary k)
  | mcx (controls : Finset W) (target : W) (fresh : target ∉ controls)
  | cnz (controls : Finset W) (target : W) (fresh : target ∉ controls)

variable {W : Type} [DecidableEq W]

def CGate.support : CGate W → Finset W
  | .native g => g.support
  | .phase q _ => {q}
  | .local _ p _ => Finset.univ.map p
  | .mcx c t _ | .cnz c t _ => insert t c

def overwrite {k : ℕ} (p : Fin k ↪ W) (x : W → Bool) (v : Fin k → Bool) (i : W) : Bool :=
  if h : i ∈ Set.range p then v ((Equiv.ofInjective p p.injective).symm ⟨i,h⟩) else x i

theorem overwrite_on {k : ℕ} (p : Fin k ↪ W) (x : W → Bool) (v : Fin k → Bool) :
    overwrite p x v ∘ p = v := by
  funext i
  have h : p i ∈ Set.range p := ⟨i,rfl⟩
  rw [Function.comp_apply,overwrite,dite_eq_left h]
  exact congrArg v ((Equiv.ofInjective p p.injective).symm_apply_apply i)

theorem overwrite_off {k : ℕ} (p : Fin k ↪ W) (x : W → Bool) (v : Fin k → Bool)
    (i : W) (h : i ∉ Set.range p) : overwrite p x v i = x i := by
  rw [overwrite,dite_eq_right h]

/-- Pull back a controlled NOT on its target, or multiply by the selected
controlled sign. A local unitary acts on the slice with spectator bits
held fixed. -/
def CGate.act (g : CGate W) (ψ : Ket W) : Ket W :=
  match g with
  | .native g => g.act ψ
  | .phase q θ => fun x => (if x q then Complex.exp (Complex.I * θ) else 1) * ψ x
  | .local _ p U => fun x =>
    U (WithLp.toLp 2 (fun v => ψ (overwrite p x v))) (x ∘ p)
  | .mcx cs t _ => fun x =>
    ψ (Function.update x t (xor (x t) (decide (∀ j ∈ cs, x j = true))))
  | .cnz cs t _ => fun x =>
    Slots.phase (x t && decide (∀ j ∈ cs, x j = true)) * ψ x

structure CLayer (W : Type) [DecidableEq W] where
  gates : List (CGate W)
  disjoint : gates.Pairwise (fun a b => Disjoint a.support b.support)

abbrev CProgram (W : Type) [DecidableEq W] := List (CLayer W)

def csweep (gs : List (CGate W)) (ψ : Ket W) : Ket W :=
  gs.foldl (fun x g => g.act x) ψ

def crun (p : CProgram W) (ψ : Ket W) : Ket W :=
  p.foldl (fun x l => csweep l.gates x) ψ

def cdepth (p : CProgram W) : ℕ := p.length

def CClean {L A : Type} [DecidableEq L] [DecidableEq A] [Fintype A]
    (p : CProgram (L ⊕ A)) (F : Ket L → Ket L) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ, crun p (cleanInput ψ) = z • cleanInput (F ψ)

def CLayer.ofNative (l : Circuit.Layer W) : CLayer W :=
  ⟨l.gates.map CGate.native,l.disjoint.map _ (fun _ _ h => h)⟩

def ofNative (p : Program W) : CProgram W := p.map CLayer.ofNative

theorem crun_ofNative (p : Program W) (ψ : Ket W) : crun (ofNative p) ψ = run p ψ := by
  have clock (gs : List (Gate W)) (χ : Ket W) : csweep (gs.map CGate.native) χ = Circuit.sweep gs χ := by
    induction gs generalizing χ with
    | nil => rfl
    | cons g gs ih => exact ih (g.act χ)
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change crun (ofNative p) (csweep (l.gates.map CGate.native) ψ) = _
    rw [clock,ih,run_cons]

theorem cdepth_ofNative (p : Program W) : cdepth (ofNative p) = depth p := List.length_map _

theorem cclean_ofNative {L A : Type} [DecidableEq L] [DecidableEq A] [Fintype A]
    (p : Program (L ⊕ A)) (F : Ket L → Ket L) : CClean (ofNative p) F ↔ Clean p F := by
  simp only [CClean,Clean,crun_ofNative]

/-- Local quantum layers can be modeled directly by their disjoint
supports, with a bound of one or two on the local arity. -/
def CLayer.Local (k : ℕ) (l : CLayer W) : Prop :=
  ∀ g ∈ l.gates, g.support.card ≤ k

/-- A magic-hierarchy presentation has a fixed number of local layers
separated by Clifford programs, with a final Clifford program. -/
structure MagicPresentation (W : Type) [DecidableEq W] where
  stages : List (Program W × CLayer W)
  tail : Program W
  clifford : ∀ s ∈ stages, GeneralClifford.IsClifford s.1
  localLayer : ∀ s ∈ stages, CLayer.Local 2 s.2
  tailClifford : GeneralClifford.IsClifford tail

def MagicPresentation.flatten (m : MagicPresentation W) : CProgram W :=
  m.stages.flatMap (fun s => ofNative s.1 ++ [s.2]) ++ ofNative m.tail

def MagicLevel (p : CProgram W) (k : ℕ) : Prop :=
  ∃ m : MagicPresentation W, m.stages.length ≤ k ∧ m.flatten = p

end

end DepthReduction.Exact
