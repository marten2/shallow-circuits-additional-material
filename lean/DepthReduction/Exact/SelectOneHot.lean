module

public import DepthReduction.Exact.SelectSlots
public import DepthReduction.Exact.OrdinarySelect

/-! # Exact SELECT on the one-hot address sector -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit SmallRegister
open Paper.Composition (Register)

private theorem cleanInput_sum {J W A : Type} [Fintype J] [Fintype A] (ψ : J → Ket W) :
    cleanInput (A := A) (∑ j, ψ j) = ∑ j, cleanInput (A := A) (ψ j) := by
  funext x
  by_cases h : ∀ i : A, x (.inr i) = false <;> simp [cleanInput,h]

/-- Dispatch arbitrary coherently selected native branches. Both slot
and compiler work are cleaned, and the one-hot word is preserved.
The source count charges each original gate once. -/
theorem native_select_one_hot :
    ∃ C K B : ℕ, ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (p : J → Program I) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program (DemuxWires J I ⊕ R.Wire)),
        depth q ≤ K*d+10*(70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ 2*(B*(Fintype.card J*Fintype.card I)) +
          ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) * (Fintype.card I*C+2) ∧
        ∀ ψ : J → Ket I, run q (cleanInput (demuxSector demuxInput ψ)) =
          cleanInput (demuxSector demuxInput (fun j => run (p j) (ψ j))) := by
  obtain ⟨B,H⟩ := coherent_demux_sector
  obtain ⟨C,K,M⟩ := controlled_slots_routed
  refine ⟨C,K,B,fun {J I} _ _ _ _ p d hd => ?_⟩
  obtain ⟨A,u,du,wu,hu⟩ := H (J := J) (I := I)
  obtain ⟨S,v,dv,wv,hv⟩ := M p d hd
  let q := onSharedData (onSharedData u v) (Inverse.compact u)
  let R := (A.sum S).sum A
  have sector (ψ : J → Ket I) : demuxSector demuxOutput ψ = ∑ j, routedSlotKet j (ψ j) := by
    simp only [demuxSector,routedSlotKet_expansion]
  have mid (ψ : J → Ket I) : run v (cleanInput (demuxSector demuxOutput ψ)) =
      cleanInput (demuxSector demuxOutput (fun j => run (p j) (ψ j))) := by
    simp only [sector,cleanInput_sum]
    rw [← linearRun_apply,map_sum]
    simp only [linearRun_apply,hv]
  refine ⟨R,q,?_,?_,fun ψ => ?_⟩
  · change depth (onSharedData (onSharedData u v) (Inverse.compact u)) ≤ _
    rw [onSharedData_depth,onSharedData_depth]
    have undo := Inverse.compact_depth_le u
    omega
  · change Fintype.card ((A.Wire ⊕ S.Wire) ⊕ A.Wire) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum]
    omega
  · exact OrdinarySelect.onSharedData_exact_at _ _ _ _ _
      (OrdinarySelect.onSharedData_exact_at _ _ _ _ _ (hu ψ).1 (mid ψ))
      (hu (fun j => run (p j) (ψ j))).2

end DepthReduction.Exact.Select
