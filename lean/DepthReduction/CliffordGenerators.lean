module

public import DepthReduction.PauliRigidity
public import DepthReduction.CliffordFactorReadout

/-! # Single-wire generators for physically equal binary tableaus

The rows of the two circuits can differ syntactically. Their binary matrices
determine the same Pauli on the output, with a unit scalar for each circuit.
-/

@[expose] public section
namespace DepthReduction.CliffordFactor
open Seed Circuit PauliRigidity

/-- Removing T leaves any sequence of Clifford gates unchanged. -/
theorem cliffordGates_fixed (gs : List (Gate (Fin n))) (h : ∀ g ∈ gs, ∀ i, g ≠ .T i) :
    cliffordGates gs = gs := by
  apply List.filter_eq_self.mpr
  intro g hg
  cases g <;> first | rfl | exact False.elim ((h _ hg _) rfl)

theorem clifford_flatten (p : Program (Fin n)) (h : ∀ l ∈ p, ∀ g ∈ l.gates, ∀ i, g ≠ .T i) :
    cliffordGates (p.flatMap Layer.gates) = p.flatMap Layer.gates := by
  apply cliffordGates_fixed
  intro g hg
  obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hg
  exact h l hl g hm

theorem Factors.clifford_fixed (F : Factors n) : cliffordGates F.gates = F.gates := by
  apply cliffordGates_fixed
  intro g hg q eq
  subst g
  simp only [Factors.gates,List.mem_append] at hg
  have H_only (m : Fin n → Bool) : Gate.T q ∉ (hadamardLayer m).gates := by simp [hadamardLayer]
  rcases hg with ((h|h)|h)|h
  · exact H_only _ h
  · exact F.aOK _ h
  · exact H_only _ h
  · exact F.bOK _ h

private def generator (i : Fin n) (a : Axis) : PauliBits n := fun j => decide (j = (i,a))

private theorem x_generator (i : Fin n) : pauliAct (generator i .X) = X i := by
  funext ψ y
  have shift : shiftedBits (generator i .X) y = PauliRigidity.flip i y := by
    funext j
    by_cases h : j = i <;> simp [shiftedBits,PauliRigidity.flip,generator,Function.update_of_ne,h]
  simp [pauliAct,shift,signWeight,generator,X,Slots.phase]

private theorem z_generator (i : Fin n) : pauliAct (generator i .Z) = Z i := by
  funext ψ y
  have weight : signWeight (generator i .Z) y = Slots.phase (y i) := by
    rw [signWeight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have one : ∏ j ∈ Finset.univ.erase i, Slots.phase (generator i .Z (j,.Z) && y j) = 1 :=
      Finset.prod_eq_one (fun j hj => by simp [generator,Finset.ne_of_mem_erase hj,Slots.phase])
    rw [one]; simp [generator]
  have shift : shiftedBits (generator i .Z) y = y := by funext j; simp [shiftedBits,generator]
  simp only [pauliAct,Z,weight,shift]

private theorem common (gs hs : List (Gate (Fin n))) (gfix : cliffordGates gs = gs)
    (hfix : cliffordGates hs = hs) (same : gateProduct gs = gateProduct hs) (v : PauliBits n) :
    ∃ T : Ket (Fin n) → Ket (Fin n), ∃ s t : ℂ, s ≠ 0 ∧ ∀ ψ,
      run (serial gs) (pauliAct v ψ) = s • T (run (serial gs) ψ) ∧
      run (serial hs) (pauliAct v ψ) = t • T (run (serial hs) ψ) := by
  let rows (xs : List (Gate (Fin n))) := xs.foldl (fun r g => transferGate g r) (fun i => [i])
  have hrow := readout_eq (rows gs) (rows hs)
    ((product_eq_rows gs).trans (same.trans (product_eq_rows hs).symm)) v
  have base : rowBits (fun i => [i]) v = v := by funext i; simp [rowBits,Junction.parity]
  obtain ⟨s,unit,one⟩ := list_transport gs (fun i => [i]) v
  obtain ⟨t,_,two⟩ := list_transport hs (fun i => [i]) v
  refine ⟨pauliAct (rowBits (rows hs) v),s,t,fun h => by simp [h] at unit,?_⟩
  intro ψ
  simp only [run_serial]
  constructor
  · rw [← hrow]
    simpa only [rows,base,gfix] using one ψ
  · simpa only [rows,base,hfix] using two ψ

theorem common_x (gs hs : List (Gate (Fin n))) (gfix : cliffordGates gs = gs)
    (hfix : cliffordGates hs = hs) (same : gateProduct gs = gateProduct hs) (i : Fin n) :
    ∃ T : Ket (Fin n) → Ket (Fin n), ∃ s t : ℂ, s ≠ 0 ∧ ∀ ψ,
      run (serial gs) (X i ψ) = s • T (run (serial gs) ψ) ∧
      run (serial hs) (X i ψ) = t • T (run (serial hs) ψ) := by
  simpa only [x_generator] using common gs hs gfix hfix same (generator i .X)

theorem common_z (gs hs : List (Gate (Fin n))) (gfix : cliffordGates gs = gs)
    (hfix : cliffordGates hs = hs) (same : gateProduct gs = gateProduct hs) (i : Fin n) :
    ∃ T : Ket (Fin n) → Ket (Fin n), ∃ s t : ℂ, s ≠ 0 ∧ ∀ ψ,
      run (serial gs) (Z i ψ) = s • T (run (serial gs) ψ) ∧
      run (serial hs) (Z i ψ) = t • T (run (serial hs) ψ) := by
  simpa only [z_generator] using common gs hs gfix hfix same (generator i .Z)

end DepthReduction.CliffordFactor
