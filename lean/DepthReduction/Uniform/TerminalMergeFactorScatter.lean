module

public import DepthReduction.Uniform.TerminalMergeFactorEvents
public import DepthReduction.Uniform.TerminalMergeReceiverTransportQuery
public import DepthReduction.Uniform.TerminalMergeReceiverFamily

/-! # Receiver and family queries in emitted source order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge TerminalMergeBanks TerminalNameFlatten ShorProductCoefficientStream

noncomputable section

/-- The order-sensitive receiver query uses the occurrence emitted by the
source machine and returns the transported physical position. -/
theorem factorReceiverAtOccurrence {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c))
    (w : PairRes c) (d : Receiver c) (i : Fin (factorEvents old banks).length)
    (event : (factorEvents old banks)[i.val] = (factorPairName old w + 1, receiverName old d)) :
    receiverCopyAtOccurrence.eval (eventTape (factorEvents old banks)) i.val =
      factorPositionCode old (receiverRelabel h (copyPos w d)) := by
  let es := factorEvents old banks
  let t := eventTape es
  let owner := factorPairName old w + 1
  have hit := destination_at_occurrence es i
  rw [event] at hit
  change (destinations es owner)[(destinations (es.take i.val) owner).length]? =
    some (receiverName old d) at hit
  obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : owner < (t.length+2)^1 := by
    have room := (eventField_bound es es[i.val] (List.getElem_mem i.isLt)).1
    rw [event] at room
    change owner ≤ t.length at room
    simp only [pow_one]
    omega
  have chart := factorDestinations_dedup old inj banks w
  have member : receiverName old d ∈ (orderedReceivers banks w).map (receiverName old) := by
    rw [← chart,List.mem_dedup,← hv]
    exact List.getElem_mem hi
  obtain ⟨d',hd',e⟩ := List.mem_map.mp member
  have same := receiverName_injective old inj e
  subst d'
  have hd : d ∈ receivers c w := (orderedReceivers_perm h w).mem_iff.mp hd'
  rw [receiverRelabel_factorCopyName h old hd,receiverCopyAtOccurrence_indexed es i,event]
  change (receiverCopyQuery 1).eval t (addressOf t 1 owner
    (destinations (es.take i.val) owner).length) = _
  rw [receiverCopyQuery_eval 1 es owner bound ⟨_,hi⟩,hv]
  change (destinations es owner).dedup = _ at chart
  rw [chart,List.length_map,idxOf_map_injective (receiverName old) (receiverName_injective old inj)]
  simp [owner]

theorem factorReceiverAtOccurrence_source {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (source : Transducer) (t : Input)
    (exactBanks : source.output t = nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old)))))
    (w : PairRes c) (d : Receiver c) (i : Fin (factorEvents old banks).length)
    (event : (factorEvents old banks)[i.val] = (factorPairName old w + 1, receiverName old d)) :
    receiverCopyAtOccurrence.eval ((factorEventTape source).output t) i.val =
      factorPositionCode old (receiverRelabel h (copyPos w d)) := by
  rw [factorEventTape_symbolic old source t banks exactBanks]
  exact factorReceiverAtOccurrence old inj h w d i event

theorem factorCopyFamilyCount {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (w : PairRes c) (degree : ℕ)
    (bound : factorPairName old w + 1 < ((eventTape (factorEvents old banks)).length+2)^degree) :
    (copyFamilyCount degree).eval (eventTape (factorEvents old banks)) (factorPairName old w + 1) =
      (copyWires w).length := by
  rw [copyFamilyCount_eval _ _ _ bound,factorDestinations_dedup old inj banks,
    List.length_map,(orderedReceivers_perm h w).length_eq]
  simp [copyWires,Nat.add_comm]

theorem factorCopyFamilyName {c : ActiveChain} (old : c.Register → ℕ)
    (banks : List (Poly (Sym c))) (w : PairRes c) (degree : ℕ) (i : Fin (copyWires w).length)
    (bound : factorPairName old w + 1 < ((eventTape (factorEvents old banks)).length+2)^degree)
    (fit : i.val < ((eventTape (factorEvents old banks)).length+2)^1) :
    (copyFamilyName degree).eval (eventTape (factorEvents old banks))
        (addressOf (eventTape (factorEvents old banks)) 1 (factorPairName old w + 1) i.val) =
      factorPositionCode old (copyWires w)[i.val] := by
  rw [copyFamilyName_eval _ _ _ _ bound fit,Nat.add_sub_cancel]
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => rfl
  | succ i =>
    have inside : i < ((receivers c w).length-1) := by simpa [copyWires] using hi
    simp [copyWires,copyAt,factorPositionCode,List.finRange,List.getElem_ofFn]

end

end DepthReduction.Uniform.TerminalMergeReceiver
