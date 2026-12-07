module

public import DepthReduction.Exact.LocalSynthesis

/-! # A flat, constant-length input for one-qubit synthesis -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosEuler

open Circuit

noncomputable section

private theorem occupies_wire (g : CGate (Fin 1)) (hg : g.NativePhase) :
    (0 : Fin 1) ∈ g.support := by
  cases g with
  | native a =>
    cases a <;> simp [CGate.support, Gate.support, Fin.eq_zero]
  | phase q θ => simp [CGate.support, Fin.eq_zero]
  | «local» | mcx | cnz => exact False.elim hg

private theorem layer_length_le_one (l : CLayer (Fin 1))
    (ok : ∀ g ∈ l.gates, g.NativePhase) : l.gates.length ≤ 1 := by
  cases l with
  | mk gs disjoint =>
    rcases gs with _ | ⟨a, _ | ⟨b, gs⟩⟩
    · simp
    · simp
    · exfalso
      have hd := (List.pairwise_cons.mp disjoint).1 b (by simp)
      exact Finset.disjoint_left.mp hd (occupies_wire a (ok a (by simp)))
        (occupies_wire b (ok b (by simp)))

private theorem flat_length (p : CProgram (Fin 1)) (ok : NativePhase p) :
    (p.flatMap CLayer.gates).length ≤ cdepth p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons l p ih =>
    have hd := layer_length_le_one l (ok l (by simp))
    have hp := ih (fun l hl => ok l (List.mem_cons_of_mem _ hl))
    simpa only [List.flatMap_cons, List.length_append, cdepth, List.length_cons,
      Nat.add_comm 1 p.length] using Nat.add_le_add hd hp

private theorem flat_action {W : Type} [DecidableEq W] (p : CProgram W) (ψ : Ket W) :
    csweep (p.flatMap CLayer.gates) ψ = crun p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change (l.gates ++ p.flatMap CLayer.gates).foldl (fun x g => g.act x) ψ =
      crun p (csweep l.gates ψ)
    rw [List.foldl_append]
    exact ih _

/-- Every one-qubit unitary is a common phase times a serial list of
at most five native/phase gates. Flattening the verified one-wire
schedule only drops clock boundaries and preserves its action. -/
theorem one_qubit_flat (U : LocalUnitary 1) :
    ∃ (gs : List (CGate (Fin 1))) (z : ℂ), (∀ g ∈ gs, g.NativePhase) ∧
      ‖z‖ = 1 ∧ gs.length ≤ 5 ∧
      ∀ ψ : Ket (Fin 1), csweep gs ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  obtain ⟨p, z, ok, hz, depth, action⟩ := LocalSynthesis.one_qubit U
  refine ⟨p.flatMap CLayer.gates, z, ?_, hz, (flat_length p ok).trans depth, ?_⟩
  · intro g hg
    obtain ⟨l, hl, hg⟩ := List.mem_flatMap.mp hg
    exact ok l hl g hg
  · intro ψ
    exact (flat_action p ψ).trans (action ψ)

end

end DepthReduction.Exact.VasconcelosEuler
