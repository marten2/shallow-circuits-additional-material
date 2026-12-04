module

public import DepthReduction.Efficient.Probe
public import DepthReduction.Efficient.FastCubicStage
public import DepthReduction.NativeChoi
public import DepthReduction.Spectator

/-! # Native controlled edges and X reads of the six-qubit detector -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix
open Circuit Bank Seed Seed.Native

variable {C : Type} [DecidableEq C] [Fintype C]

abbrev Ports := Fin 6
abbrev Register (C : Type) := C ⊕ Ports

/-- The three sites on each rail are the endpoint, intermediate and central qubit. -/
def addresses : Efficient.Probe (Register C) :=
  ⟨fun b => .inr (if b then 1 else 0), fun b => .inr (if b then 3 else 2),
    fun b => .inr (if b then 5 else 4)⟩

def signs (controls : List C) : Poly (Register C) :=
  let es := (addresses (C := C)).edges (controls.map Sum.inl)
  es.map fun (c,a,b) => c.toList ++ [a,b]

omit [Fintype C] [DecidableEq C] in
theorem signs_degree (controls : List C) : degreeLE (signs controls) 3 := by
  intro t ht
  obtain ⟨⟨c,a,b⟩,_,rfl⟩ := List.mem_map.mp ht
  cases c <;> simp

omit [Fintype C] [DecidableEq C] in
theorem signs_nonempty (controls : List C) : ∀ t ∈ signs controls, t ≠ [] := by
  intro t ht
  obtain ⟨⟨c,a,b⟩,_,rfl⟩ := List.mem_map.mp ht
  cases c <;> simp

omit [Fintype C] [DecidableEq C] in
theorem signs_graph (controls : List C) (v : Register C → Bool) :
    eval (signs controls) v = addresses.graphBit (controls.map Sum.inl) v := by
  unfold signs Efficient.Probe.graphBit
  generalize (addresses (C := C)).edges (controls.map Sum.inl) = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨c,a,b⟩
    cases c <;>
      simp only [List.map_cons,eval,Junction.parity,List.foldr_cons] at * <;> rw [ih] <;>
      simp [Bool.and_assoc]

abbrev Work (controls : List C) := CubicStage.Fast.Work (signs controls)

noncomputable def runReadout (controls : List C) : Program (Register C ⊕ Work controls) :=
  CubicStage.Fast.compile (signs controls) ++
    parallel (parallel ([] : Program C) [allH 6]) []

private theorem hadamard_matrix {n : ℕ} (ψ : Ket (Fin n)) (y : Word n) :
    run [allH n] ψ y = Slots.scale^n * ∑ x, character x y * ψ x := by
  classical
  have expand : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext a
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [← linearRun_apply,expand,map_sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,run_singleton,hadamard_basis,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact Fourier readout for the native graph. The controls are coherent;
each control slice sees precisely the corresponding five-edge phase. -/
theorem runReadout_exact (controls : List C) (ψ : Ket (Register C)) (c : C → Bool) (y : Word 6) :
    run (runReadout controls) (cleanInput ψ) (Sum.elim (Sum.elim c y) (fun _ => false)) =
      Slots.scale^6 * ∑ x, character x y *
        (Slots.phase (addresses.graphBit (controls.map Sum.inl) (Sum.elim c x)) * ψ (Sum.elim c x)) := by
  rw [runReadout,run_append,CubicStage.Fast.exact_action _ (signs_degree controls)
    (signs_nonempty controls),logical_action]
  have readClean (φ : Ket (Register C)) :
      cleanInput φ (Sum.elim (Sum.elim c y) (fun _ : Work controls => false)) =
        φ (Sum.elim c y) := by
    simp [cleanInput]
  rw [readClean]
  have view := congrFun
    (Spectator.parallel_right_slice [allH 6] (NativeBank.action (signs controls) ψ) c) y
  change run (parallel ([] : Program C) [allH 6]) (NativeBank.action (signs controls) ψ)
    (Sum.elim c y) = _ at view
  rw [view,hadamard_matrix]
  simp only [Spectator.rightSlice,NativeBank.action,signs_graph]

theorem runReadout_depth (controls : List C) : depth (runReadout controls) = 10 := by
  have h := CubicStage.Fast.compile_depth (signs controls)
  change (CubicStage.Fast.compile (signs controls)).length + 1 = 10
  exact congrArg (· + 1) h

end DepthReduction.Efficient.ProbeSix
