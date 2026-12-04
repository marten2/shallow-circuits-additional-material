module

public import DepthReduction.Efficient.TerminalHotPlaced
public import DepthReduction.Efficient.TerminalLiveInput

/-! # A factory for the catalysts on a terminal polynomial's actual wires -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank FamilyPreparation GeneralClifford
open Catalyst.SignResource (Rows)
open Factory.Schedule.Rows.CodedPlacement.Terminal

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

abbrev CatalystExtra (k : ℕ) := HotScratch k ⊕ NegativeHotScratch k

def localFactoryLayout (k : ℕ) :
    (HotWires k ⊕ CatalystExtra k) ⊕ (Rows k ⊕ Scratch k) ≃ Physical k ⊕ CatalystExtra k where
  toFun
    | .inl (.inl h) => .inl (.inl (.inr h))
    | .inl (.inr e) => .inr e
    | .inr (.inl m) => .inl (.inl (.inl m))
    | .inr (.inr s) => .inl (.inr s)
  invFun
    | .inl (.inl (.inr h)) => .inl (.inl h)
    | .inl (.inl (.inl m)) => .inr (.inl m)
    | .inl (.inr s) => .inr (.inr s)
    | .inr e => .inl (.inr e)
  left_inv := by rintro ((h|e)|(m|s)) <;> rfl
  right_inv := by rintro (((m|h)|s)|e) <;> rfl

def localFactoryPlace (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra k)) :
    Program (Physical k ⊕ CatalystExtra k) :=
  (parallel p ([] : Program (Rows k ⊕ Scratch k))).map (Layer.rename (localFactoryLayout k).toEmbedding)

private theorem local_factory_depth (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra k)) :
    depth (localFactoryPlace k p) = depth p := by
  simp only [localFactoryPlace, depth, List.length_map]
  change depth (parallel p ([] : Program (Rows k ⊕ Scratch k))) = depth p
  rw [parallel_depth, show depth ([] : Program (Rows k ⊕ Scratch k)) = 0 from rfl, Nat.max_zero]

private theorem local_factory_append (k : ℕ) (p q : Program (HotWires k ⊕ CatalystExtra k)) :
    localFactoryPlace k (p ++ q) = localFactoryPlace k p ++ localFactoryPlace k q := by
  have pad (r : Program (HotWires k ⊕ CatalystExtra k)) :
      parallel r ([] : Program (Rows k ⊕ Scratch k)) = r.map (parallelLayer · idle) := by cases r <;> rfl
  simp only [localFactoryPlace, pad, List.map_append]

private theorem local_factory_clifford (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra k))
    (h : IsClifford p) : IsClifford (localFactoryPlace k p) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ h (by simp [IsClifford]))

private theorem local_factory_state (k : ℕ) (state : Ket (HotWires k)) :
    relabel (localFactoryLayout k)
      (tensor (cleanInput (A := CatalystExtra k) state) (basis (fun _ : Rows k ⊕ Scratch k => false))) =
    tensor (cleanInput (A := Scratch k) (tensor (basis (fun _ : Rows k => false)) state))
      (basis (fun _ : CatalystExtra k => false)) := by
  classical
  rw [clean_tensor, clean_tensor]
  funext x
  have zeros : (fun w : Rows k ⊕ Scratch k => x ((localFactoryLayout k) (.inr w))) = (fun _ => false) ↔
      (fun w : Rows k => x (.inl (.inl (.inl w)))) = (fun _ => false) ∧
      (fun w : Scratch k => x (.inl (.inr w))) = (fun _ => false) := by
    constructor
    · intro h
      exact ⟨funext fun w => congrFun h (.inl w), funext fun w => congrFun h (.inr w)⟩
    · rintro ⟨hm,hs⟩
      funext w
      cases w with
      | inl m => exact congrFun hm m
      | inr s => exact congrFun hs s
  change state (fun w => x (.inl (.inl (.inr w)))) *
      basis (fun _ => false) (fun w : CatalystExtra k => x (.inr w)) *
      basis (fun _ => false) (fun w : Rows k ⊕ Scratch k => x (localFactoryLayout k (.inr w))) =
    basis (fun _ => false) (fun w : Rows k => x (.inl (.inl (.inl w)))) *
      state (fun w => x (.inl (.inl (.inr w)))) *
      basis (fun _ => false) (fun w : Scratch k => x (.inl (.inr w))) *
      basis (fun _ => false) (fun w : CatalystExtra k => x (.inr w))
  by_cases hm : (fun w : Rows k => x (.inl (.inl (.inl w)))) = fun _ => false <;>
    by_cases hs : (fun w : Scratch k => x (.inl (.inr w))) = fun _ => false <;>
    simp [basis, zeros, hm, hs]

private theorem local_factory_run (k : ℕ) (p : Program (HotWires k ⊕ CatalystExtra k))
    (ψ : Ket (HotWires k ⊕ CatalystExtra k)) :
    run (localFactoryPlace k p) (relabel (localFactoryLayout k)
      (tensor ψ (basis fun _ : Rows k ⊕ Scratch k => false))) =
    relabel (localFactoryLayout k)
      (tensor (run p ψ) (basis fun _ : Rows k ⊕ Scratch k => false)) := by
  rw [localFactoryPlace, rename_run, parallel_run, run_nil]

variable {A : Type}

abbrev LocalFactoryWire (t : Monomial A) := MonomialWire t ⊕ CatalystExtra t.2.length

def localPrefix (t : Monomial A) : Program (LocalFactoryWire t) :=
  localFactoryPlace t.2.length (placedHotPrefix t.2.length Function.Embedding.inl)

def localTail (t : Monomial A) : Program (LocalFactoryWire t) :=
  localFactoryPlace t.2.length (placedHotTail t.2.length Function.Embedding.inl)

def localInverseExterior (t : Monomial A) : Program (LocalFactoryWire t) :=
  localFactoryPlace t.2.length (placedHotInverseExterior t.2.length Function.Embedding.inr)

def localInverseSuffix (t : Monomial A) : Program (LocalFactoryWire t) :=
  localFactoryPlace t.2.length (placedHotInverseSuffix t.2.length Function.Embedding.inr)

private theorem tensor_zero {U V : Type} :
    tensor (basis (fun _ : U => false)) (basis (fun _ : V => false)) = basis (fun _ => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero {U V : Type} (e : U ≃ V) :
    relabel e (basis (fun _ => false)) = basis (fun _ => false) := by
  classical
  funext x
  have h : x ∘ e = (fun _ => false) ↔ x = fun _ => false := by
    exact ⟨fun eq => funext fun w => by simpa using congrFun eq (e.symm w), fun eq => by subst x; rfl⟩
  simp only [relabel, basis, h]

def localReady (t : Monomial A) : Ket (LocalFactoryWire t) :=
  tensor (monomialCatalyst t) (basis fun _ => false)

theorem local_prepare_exact (t : Monomial A) (lo : 3 ≤ t.2.length+1) :
    run (localPrefix t ++ localTail t) (basis fun _ => false) = localReady t := by
  rw [localPrefix, localTail, ← local_factory_append, ← relabel_zero (localFactoryLayout t.2.length),
    ← tensor_zero, local_factory_run, placed_hot_exact t.2.length lo, local_factory_state]
  rfl

theorem local_clear_exact (t : Monomial A) (lo : 3 ≤ t.2.length+1) :
    run (localInverseExterior t ++ localInverseSuffix t) (localReady t) = basis (fun _ => false) := by
  rw [localInverseExterior, localInverseSuffix, ← local_factory_append]
  conv_lhs => arg 2; rw [show localReady t = _ from (local_factory_state t.2.length _).symm]
  rw [local_factory_run, placed_clear_hot_exact t.2.length lo, tensor_zero, relabel_zero]

theorem local_prefix_depth (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    depth (localPrefix t) ≤ 36 := by
  rw [localPrefix, local_factory_depth]
  exact placed_hot_prefix_depth _ lo hi _

theorem local_tail_depth (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    depth (localTail t) ≤ 15 := by
  rw [localTail, local_factory_depth]
  exact placed_hot_tail_depth _ lo hi _

theorem local_inverse_exterior_depth (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    depth (localInverseExterior t) ≤ 15 := by
  rw [localInverseExterior, local_factory_depth]
  exact placed_hot_inverse_exterior_depth _ lo hi _

theorem local_inverse_suffix_depth (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    depth (localInverseSuffix t) ≤ 36 := by
  rw [localInverseSuffix, local_factory_depth]
  exact placed_hot_inverse_suffix_depth _ lo hi _

theorem local_tail_clifford (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    IsClifford (localTail t) :=
  local_factory_clifford _ _ (placed_hot_tail_clifford _ lo hi _)

theorem local_inverse_exterior_clifford (t : Monomial A) (lo : 3 ≤ t.2.length+1) (hi : t.2.length+1 ≤ 10) :
    IsClifford (localInverseExterior t) :=
  local_factory_clifford _ _ (placed_hot_inverse_exterior_clifford _ lo hi _)

end
end DepthReduction.Efficient.TerminalBellBank
