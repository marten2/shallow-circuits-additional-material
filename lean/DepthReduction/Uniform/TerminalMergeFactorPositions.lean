module

public import DepthReduction.Uniform.TerminalMergeSecondFactorChart
public import DepthReduction.Uniform.TerminalMergeRecursiveNames

/-! # Physical position names in the source-factor chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords

noncomputable section

def factorPositionCode {c : ActiveChain} (old : c.Register → ℕ) : Pos c → ℕ
  | .inl a => Nat.pair 0 (old a)
  | .inr (.inl w) => Nat.pair 1 (factorPairName old w)
  | .inr (.inr (.inl ⟨w,k⟩)) => Nat.pair 2 (Nat.pair (factorPairName old w) k.val)
  | .inr (.inr (.inr (.inl x))) => Nat.pair 3 (retName old x)
  | .inr (.inr (.inr (.inr w))) => Nat.pair 4 ((Fintype.equivFin (PassScratch c)) w).val

theorem factorPositionCode_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (factorPositionCode old) := by
  intro p q eq
  rcases p with a | w | ⟨w,k⟩ | r | x <;> rcases q with a' | w' | ⟨w',k'⟩ | r' | x' <;>
    simp [factorPositionCode, (factorPairName_injective old inj).eq_iff,
      (retName_injective old inj).eq_iff, inj.eq_iff] at eq ⊢
  · exact eq
  · exact eq
  · obtain ⟨rfl, hn⟩ := eq
    exact ⟨rfl, heq_of_eq (Fin.ext hn)⟩
  · exact eq
  · exact (Fintype.equivFin _).injective (Fin.ext eq)

private theorem factorWireName_readSet {P : Pair.PairData} (code : P.Y → ℕ) (w : PairWire P) :
    decide (3 ≤ (Nat.unpair (factorWireName code w)).1) = w.readSet := by
  cases w <;> simp [factorWireName,pairWireName,PairWire.readSet]

/-- The factor encoding replaces only the inner ordinal within the pair
identifier. The outgoing cut predicate can read the existing numeric tags. -/
theorem numericMergeCut_factorPosition {c : ActiveChain} (old : c.Register → ℕ)
    (boundary : ℕ) {w : Pos c} (named : ∃ n, positionName old w = some n) :
    numericMergeCut boundary (factorPositionCode old w) = mergeCut c boundary w := by
  rcases w with a | w | ⟨w,k⟩ | x | s
  · simp [numericMergeCut,factorPositionCode,mergeCut]
  · simp [numericMergeCut,factorPositionCode,mergeCut,factorPairName,factorWireName_readSet]
  · simp [numericMergeCut,factorPositionCode,mergeCut,factorPairName]
  · simp [numericMergeCut,factorPositionCode,mergeCut,retName]
  · rcases named with ⟨n,h⟩
    contradiction

theorem factorPositionCode_copy_slot {c : ActiveChain} (old : c.Register → ℕ)
    (w : PairRes c) (i : Fin ((receivers c w).length - 1 + 1)) :
    factorPositionCode old (slotPosition w (finSuccEquiv _ i)) =
      copyName (factorPairName old w) (receivers c w).length i.val := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · rw [finSuccEquiv_zero]
    simp [slotPosition, factorPositionCode, headPos, copyName]
  · rw [finSuccEquiv_succ]
    simp [slotPosition, factorPositionCode, copyAt, copyName, k.isLt]

theorem receiverRelabel_factorCopyName {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (old : c.Register → ℕ)
    {w : PairRes c} {d : Receiver c} (hd : d ∈ receivers c w) :
    factorPositionCode old (receiverRelabel h (copyPos w d)) =
      copyName (factorPairName old w) (orderedReceivers banks w).length
        ((orderedReceivers banks w).idxOf d) := by
  rw [copyPos_eq_slotPosition hd, receiverRelabel_slotPosition]
  unfold receiverSlotPerm
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, factorPositionCode_copy_slot,
    (orderedReceivers_perm h w).length_eq]
  congr 1
  exact reservedRank_idxOf (receivers_nodup w) (List.nodup_dedup _)
    (orderedReceivers_perm h w).symm hd

end

end DepthReduction.Uniform.TerminalMergeReceiver
