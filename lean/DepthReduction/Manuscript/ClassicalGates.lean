module

public import DepthReduction.Exact.FanoutExpansion
public import DepthReduction.Manuscript.PathBudget
public import DepthReduction.CircuitGateCount

/-! # Exact ordinary XOR writes of binary Boolean gates -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit Exact.FanoutExpansion

variable {W : Type} [DecidableEq W]

def writeBit (a b t : W) (f : Bool → Bool → Bool) (x : W → Bool) : W → Bool :=
  Function.update x t (xor (x t) (f (x a) (x b)))

theorem writeBit_twice (a b t : W) (ha : a ≠ t) (hb : b ≠ t) (f : Bool → Bool → Bool) :
    Function.Involutive (writeBit a b t f) := by
  intro x
  funext j
  by_cases e : j = t
  · subst j
    simp only [writeBit, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
    cases x t <;> cases f (x a) (x b) <;> rfl
  · simp [writeBit,Function.update_of_ne e]

private theorem write_combine (a b t : W) (ha : a ≠ t) (hb : b ≠ t)
    (f g : Bool → Bool → Bool) (x : W → Bool) :
    writeBit a b t f (writeBit a b t g x) =
      writeBit a b t (fun p q => xor (f p q) (g p q)) x := by
  funext j
  by_cases e : j = t
  · subst j
    simp only [writeBit, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
    cases x t <;> cases f (x a) (x b) <;> cases g (x a) (x b) <;> rfl
  · simp [writeBit,Function.update_of_ne e]

private theorem single_cnot (a b t : W) (ha : a ≠ t) (ψ : Ket W) :
    run (serial [Gate.cnot a t ha]) ψ = ψ ∘ writeBit a b t (fun x _ => x) := by
  funext x
  rw [run_serial,sweep_cons,sweep_nil]
  change ψ (cnotWord a t x) = _
  apply congrArg ψ
  funext j
  by_cases e : j = t
  · subst j
    rw [cnotWord_at]
    simp [writeBit]
  · rw [cnotWord_off e]
    exact (Function.update_of_ne e ..).symm

private theorem single_right (a b t : W) (hb : b ≠ t) (ψ : Ket W) :
    run (serial [Gate.cnot b t hb]) ψ = ψ ∘ writeBit a b t (fun _ x => x) := by
  have act := single_cnot b a t hb ψ
  exact act

private theorem single_x (a b t : W) (ψ : Ket W) :
    run (serial (xGate t)) ψ = ψ ∘ writeBit a b t (fun _ _ => true) := by
  funext x
  rw [run_serial,xGate_act]
  cases h : x t <;> simp [writeBit,h]

private theorem ordinary_serial (gs : List (Gate W)) (h : ∀ g ∈ gs, IsOrdinary g) :
    OrdinaryProgram (serial gs) := by
  intro l hl g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  have e : g = q := List.mem_singleton.mp hg
  exact e.symm ▸ h q hq

private theorem toffoli_ordinary (a b t : W) (hab : a ≠ b) (ha : a ≠ t) (hb : b ≠ t) :
    OrdinaryProgram (serial (toffoli a b t hab ha hb)) := by
  apply ordinary_serial
  intro g hg
  simp [toffoli,ccz,pairPhase,triplePhase,signedT] at hg
  aesop (add simp IsOrdinary)

private theorem anf (f : Bool → Bool → Bool) (x y : Bool) :
    xor (xor (xor (f false false)
      ((xor (f true false) (f false false)) && x))
      ((xor (f false true) (f false false)) && y))
      ((xor (xor (xor (f true true) (f true false)) (f false true)) (f false false)) && x && y)
      = f x y := by
  cases h₀ : f false false <;> cases h₁ : f true false <;>
  cases h₂ : f false true <;> cases h₃ : f true true <;>
  cases x <;> cases y <;> simp_all

private theorem selected {a b t : W} (s : Bool) (p : Program W) (f : Bool → Bool → Bool)
    (act : ∀ ψ, run p ψ = ψ ∘ writeBit a b t f) :
    ∀ ψ, run (if s then p else []) ψ = ψ ∘ writeBit a b t (fun x y => s && f x y) := by
  intro ψ
  cases s
  · rw [ite_eq_right (by decide : ¬ false = true),run_nil]
    funext x
    simp [writeBit]
  · simpa using act ψ

private theorem selected_depth (s : Bool) (p : Program W) :
    depth (if s then p else []) ≤ depth p := by
  cases s <;> simp [depth]

private theorem selected_ord (s : Bool) (p : Program W) (h : OrdinaryProgram p) :
    OrdinaryProgram (if s then p else []) := by
  cases s
  · simp [OrdinaryProgram]
  · exact h

/-- The coefficient of the product in the binary algebraic normal form.
It is zero for XOR, NOT and wires, and one for AND. -/
def nonlinear (f : Bool → Bool → Bool) : Bool :=
  xor (xor (xor (f true true) (f true false)) (f false true)) (f false false)

/-- A binary truth table writes into a separate target on an arbitrary
ambient ket. The two control wires and target are distinct. -/
theorem binary_gate_path_cost (a b t : W) (hab : a ≠ b) (ha : a ≠ t) (hb : b ≠ t)
    (f : Bool → Bool → Bool) :
    ∃ p : Program W, depth p ≤ 43 ∧ gateCount p = depth p ∧ OrdinaryProgram p ∧
      PathBudget.Bound p (fun _ => 0) (fun _ => if nonlinear f then 43 else 0) ∧
      ∀ ψ, run p ψ = ψ ∘ writeBit a b t f := by
  let c₀ := f false false
  let c₁ := xor (f true false) c₀
  let c₂ := xor (f false true) c₀
  let c₃ := nonlinear f
  let p₀ := serial (xGate t)
  let p₁ := serial [Gate.cnot a t ha]
  let p₂ := serial [Gate.cnot b t hb]
  let p₃ := serial (toffoli a b t hab ha hb)
  let p := (if c₀ then p₀ else []) ++ (if c₁ then p₁ else []) ++
    (if c₂ then p₂ else []) ++ (if c₃ then p₃ else [])
  have depthCap : depth p ≤ 43 := by
    have d₀ := selected_depth c₀ p₀
    have d₁ := selected_depth c₁ p₁
    have d₂ := selected_depth c₂ p₂
    have d₃ := selected_depth c₃ p₃
    change depth (if c₀ then p₀ else []) ≤ 4 at d₀
    change depth (if c₁ then p₁ else []) ≤ 1 at d₁
    change depth (if c₂ then p₂ else []) ≤ 1 at d₂
    change depth (if c₃ then p₃ else []) ≤ 37 at d₃
    simp only [p,depth,List.length_append] at *
    omega
  refine ⟨p,depthCap,?_,?_,?_,?_⟩
  · have count (s : Bool) (gs : List (Gate W)) :
        gateCount (if s then serial gs else []) = depth (if s then serial gs else []) := by
      cases s
      · rfl
      · change gateCount (serial gs) = depth (serial gs)
        rw [gateCount_serial]
        exact (List.length_map _).symm
    simp only [p, p₀, p₁, p₂, p₃, gateCount_append, count, depth, List.length_append]
  · have o₀ : OrdinaryProgram p₀ := by
      apply ordinary_serial
      intro g h
      simp [xGate,zGate] at h
      aesop (add simp IsOrdinary)
    have o₁ : OrdinaryProgram p₁ := ordinary_serial _ (by intro g h; cases List.mem_singleton.mp h; trivial)
    have o₂ : OrdinaryProgram p₂ := ordinary_serial _ (by intro g h; cases List.mem_singleton.mp h; trivial)
    exact ordinary_append (ordinary_append (ordinary_append (selected_ord _ _ o₀)
      (selected_ord _ _ o₁)) (selected_ord _ _ o₂))
      (selected_ord _ _ (toffoli_ordinary a b t hab ha hb))
  · cases h : nonlinear f
    · apply PathBudget.noT
      change GeneralClifford.IsClifford p
      unfold GeneralClifford.IsClifford
      intro l hl g hg i
      have noT (qs : List (Gate W)) (ok : ∀ g ∈ qs, g ≠ .T i) :
          ∀ l ∈ serial qs, ∀ g ∈ l.gates, g ≠ .T i := by
        intro l hl g hg
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
        obtain rfl := List.mem_singleton.mp hg
        exact ok _ hu
      have hn : c₃ = false := h
      simp only [p,hn,Bool.false_eq_true,ite_false,List.append_nil,List.mem_append] at hl
      rcases hl with (h₀|h₁)|h₂
      · cases hc : c₀
        · simp [hc] at h₀
        · simp only [hc,ite_true] at h₀
          exact noT _ (by intro g hg; simp [xGate,zGate] at hg; aesop) _ h₀ _ hg
      · cases hc : c₁
        · simp [hc] at h₁
        · simp only [hc,ite_true] at h₁
          exact noT _ (by simp) _ h₁ _ hg
      · cases hc : c₂
        · simp [hc] at h₂
        · simp only [hc,ite_true] at h₂
          exact noT _ (by simp) _ h₂ _ hg
    · exact PathBudget.weaken (PathBudget.depth_bound p) (fun _ => le_rfl) (fun _ => depthCap)
  · intro ψ
    have e₀ := selected c₀ p₀ (fun _ _ => true) (single_x a b t)
    have e₁ := selected c₁ p₁ (fun x _ => x) (single_cnot a b t ha)
    have e₂ := selected c₂ p₂ (fun _ x => x) (single_right a b t hb)
    have e₃ := selected c₃ p₃ (fun x y => x && y) (fun ψ => by
      rw [run_serial]; exact funext (toffoli_act a b t hab ha hb ψ))
    simp only [p,run_append,e₀,e₁,e₂,e₃]
    funext x
    simp only [Function.comp_apply,write_combine a b t ha hb]
    apply congrArg ψ
    unfold writeBit
    have e : xor (c₀ && true) (xor (c₁ && x a) (xor (c₂ && x b)
        (c₃ && (x a && x b)))) = f (x a) (x b) := by
      simpa only [c₀,c₁,c₂,c₃,nonlinear,Bool.and_true,Bool.and_assoc,Bool.xor_assoc] using anf f (x a) (x b)
    exact congrArg (fun z => Function.update x t (xor (x t) z)) e

theorem binary_gate_path (a b t : W) (hab : a ≠ b) (ha : a ≠ t) (hb : b ≠ t)
    (f : Bool → Bool → Bool) :
    ∃ p : Program W, depth p ≤ 43 ∧ OrdinaryProgram p ∧
      PathBudget.Bound p (fun _ => 0) (fun _ => if nonlinear f then 43 else 0) ∧
      ∀ ψ, run p ψ = ψ ∘ writeBit a b t f := by
  obtain ⟨p, d, _, o, budget, act⟩ := binary_gate_path_cost a b t hab ha hb f
  exact ⟨p, d, o, budget, act⟩

/-- A binary truth table writes into a separate target on an arbitrary ket. -/
theorem binary_gate (a b t : W) (hab : a ≠ b) (ha : a ≠ t) (hb : b ≠ t)
    (f : Bool → Bool → Bool) :
    ∃ p : Program W, depth p ≤ 43 ∧ OrdinaryProgram p ∧
      ∀ ψ, run p ψ = ψ ∘ writeBit a b t f := by
  obtain ⟨p,d,o,_,act⟩ := binary_gate_path a b t hab ha hb f
  exact ⟨p,d,o,act⟩

end DepthReduction.Manuscript.Classical
