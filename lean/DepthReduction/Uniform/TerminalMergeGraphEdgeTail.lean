module

public import DepthReduction.Uniform.TerminalMergeGraphEdgeLayout

/-! # The fresh suffix following graph scratch -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The suffix after every classified graph scratch position. -/
def graphTail {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) : ℕ :=
  endpointTail h rows + Fintype.card (GraphPort c)

private def graphRank {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old) :
    GraphPort c ≃ Fin (Fintype.card (GraphPort c)) :=
  descriptorRank (graphPortKey old) (graphPortKey_injective old inj)

private theorem graphPort_at {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (i : Fin (Fintype.card (GraphPort c))) :
    (graphFreshNumbering h rows old inj (graphPortRes ((graphRank old inj).symm i))).val = endpointTail h rows + i.val := by
  rw [graphFreshNumbering_port_eq h rows order old inj, ← descriptorRank_val _ (graphPortKey_injective old inj)]
  change _ + (graphRank old inj ((graphRank old inj).symm i)).val = _
  rw [Equiv.apply_symm_apply]

theorem graphTail_fits {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : graphTail h rows ≤ Fintype.card (Res c) := by
  unfold graphTail
  by_cases empty : Fintype.card (GraphPort c) = 0
  · simpa only [empty,Nat.add_zero] using endpointTail_fits h rows old inj
  · let i : Fin (Fintype.card (GraphPort c)) := ⟨Fintype.card (GraphPort c) - 1,by omega⟩
    have room := (graphFreshNumbering h rows old inj (graphPortRes ((graphRank old inj).symm i))).isLt
    rw [graphPort_at h rows order old inj i] at room
    change endpointTail h rows + (Fintype.card (GraphPort c) - 1) < Fintype.card (Res c) at room
    omega

theorem graphFreshNumbering_tail {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (late : endpointTail h rows ≤ (endpointFreshNumbering h rows old inj r).val)
    (off : ∀ p : GraphPort c, graphPortRes p ≠ r) : graphTail h rows ≤ (graphFreshNumbering h rows old inj r).val := by
  let E := endpointFreshNumbering h rows old inj
  let G := graphFreshNumbering h rows old inj
  have low : endpointTail h rows ≤ (G r).val := by
    by_contra ht
    have short := Nat.lt_of_not_ge ht
    have first : (E (E.symm (G r))).val < endpointTail h rows := by rwa [Equiv.apply_symm_apply]
    have same := graphFreshNumbering_prefix h rows old inj (E.symm (G r)) first
    change G (E.symm (G r)) = E (E.symm (G r)) at same
    rw [Equiv.apply_symm_apply] at same
    have eq := G.injective same
    rw [eq] at first
    exact (Nat.not_lt_of_ge late first).elim
  by_contra stop
  have room := Nat.lt_of_not_ge stop
  change (G r).val < endpointTail h rows + Fintype.card (GraphPort c) at room
  let i : Fin (Fintype.card (GraphPort c)) := ⟨(G r).val-endpointTail h rows,by omega⟩
  have exactIndex := graphPort_at h rows order old inj i
  have add : endpointTail h rows + i.val = (G r).val := Nat.add_sub_of_le low
  rw [add] at exactIndex
  exact off _ (G.injective (Fin.ext exactIndex))


end

end DepthReduction.Uniform.TerminalMergeReceiver
