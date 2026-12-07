module

public import DepthReduction.Uniform.TerminalMergeReceiverOccurrence
public import DepthReduction.Uniform.TerminalMergeReceiverTransport

/-! # Bounded lookup in the emitted receiver order

The receiver lookup reads the occurrence tape literally from left to right.
The proof connects its returned name to the wire relabeling induced by the
same emitted symbolic banks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript ShorProductCoefficientStream

theorem destinations_orderedReceivers {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : List (Poly (Merge.Sym c))) (w : Merge.PairRes c) :
    (destinations (symbolicEvents old banks) (ownerKey old w)).dedup =
      (orderedReceivers banks w).map (receiverName old) := by
  rw [destinations_symbolicEvents old inj, List.dedup_map_of_injective (receiverName_injective old inj)]
  rfl

/-- At the emitted occurrence of a receiver, the existing bounded query
returns the name of the corresponding transported physical wire. Its
global index uses the emitted term and literal order. -/
theorem receiverCopyAtOccurrence_transported {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c))
    (w : Merge.PairRes c) (d : Merge.Receiver c) (i : Fin (symbolicEvents old banks).length)
    (event : (symbolicEvents old banks)[i.val] = (ownerKey old w, receiverName old d)) :
    positionName old (receiverRelabel h (Merge.copyPos w d)) =
      some (receiverCopyAtOccurrence.eval (eventTape (symbolicEvents old banks)) i.val) := by
  let es := symbolicEvents old banks
  let t := eventTape es
  have hit := destination_at_occurrence es i
  rw [event] at hit
  change (destinations es (ownerKey old w))[(destinations (es.take i.val) (ownerKey old w)).length]? =
    some (receiverName old d) at hit
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : ownerKey old w < (t.length + 2)^1 := by
    have b := (eventField_bound es es[i.val] (List.getElem_mem i.isLt)).1
    rw [event] at b
    change ownerKey old w ≤ t.length at b
    simp only [pow_one]
    omega
  have hnames := destinations_orderedReceivers old inj banks w
  have hmem : receiverName old d ∈ (orderedReceivers banks w).map (receiverName old) := by
    rw [← hnames, List.mem_dedup, ← hv]
    exact List.getElem_mem hi
  obtain ⟨d', hd', e⟩ := List.mem_map.mp hmem
  have he : d' = d := receiverName_injective old inj e
  subst d'
  have hd : d ∈ Merge.receivers c w := (orderedReceivers_perm h w).mem_iff.mp hd'
  rw [receiverRelabel_copyName h old hd, receiverCopyAtOccurrence_indexed es i, event]
  change _ = some ((receiverCopyQuery 1).eval t (addressOf t 1 (ownerKey old w)
    (destinations (es.take i.val) (ownerKey old w)).length))
  rw [receiverCopyQuery_eval 1 es (ownerKey old w) bound ⟨_, hi⟩, hv]
  change (destinations es (ownerKey old w)).dedup = _ at hnames
  rw [hnames, List.length_map, idxOf_map_injective (receiverName old) (receiverName_injective old inj)]
  simp [ownerKey]

end DepthReduction.Uniform.TerminalMergeReceiver
