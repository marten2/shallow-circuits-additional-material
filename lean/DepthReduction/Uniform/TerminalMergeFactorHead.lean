module

public import DepthReduction.Uniform.TerminalMergeFactorPositions
public import DepthReduction.Manuscript.MergePassAuxU

/-! # Naked position reads have no destination-copy ambiguity -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge Pair PairData

private def HeadOK {c : ActiveChain} (s : Sym c) : Prop :=
  ∀ w, s = .wire w → isCopied w.2.val = false

private theorem headOK_dataPos (c : ActiveChain) (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) :
    HeadOK (dataPosN c J hJ a) := by
  cases J
  · intro w e
    cases e
  · rename_i J
    by_cases h : isTwoSided c (J+1) a.val.val = true
    · simp only [dataPosN,dite_eq_left h]
      intro w e
      cases e
      rfl
    · simp only [dataPosN,dite_eq_right h]
      intro w e
      cases e

private theorem headOK_pairPos (c : ActiveChain) (J : Fin (nPairs c))
    (w : PairWire (pairData c J)) (copy : isCopied w = false) : HeadOK (pairPos c J w) := by
  cases w
  case data a => exact headOK_dataPos c J J.isLt a
  all_goals
    intro w' e
    cases e
    exact copy

private theorem headOK_recvOr (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (w : PairWire (pairData c J)) : HeadOK (recvOr c J d w) := by
  unfold recvOr
  split
  · intro w' e
    cases e
  · rename_i h
    apply headOK_pairPos
    cases w <;> simp [isCopied,PairWire.isData,PairWire.dataY] at h ⊢

private theorem headOK_ownSym (c : ActiveChain) (J : Fin (nPairs c)) (w : PairWire (pairData c J)) :
    HeadOK (ownSym c J w) := by
  unfold ownSym
  split
  · intro w' e
    cases e
  · rename_i h
    apply headOK_pairPos
    cases w <;> simp [isCopied,PairWire.isData,PairWire.dataY] at h ⊢

private theorem headOK_m2AtR (c : ActiveChain) (K : Fin (nPairs c)) (dOf) (a) :
    Reads (m2AtR c K dOf a) HeadOK := by
  have hm : ∀ x Sin, Reads (mInR c K x Sin) HeadOK := fun x Sin =>
    reads_rename _ fun w => headOK_recvOr c K _ w
  have hx : ∀ i S u, Reads (xshR c K i S u) HeadOK := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hm _ _
  have hz : ∀ i S u, Reads (zshR c K i S u) HeadOK := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => hm _ _
  exact reads_sum_map fun x _ => reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit (headOK_recvOr c K _ _)) (hz _ _ _)) (hz _ _ _))
      (reads_add (reads_add (reads_lit (headOK_recvOr c K _ _)) (hx _ _ _)) (hx _ _ _))

private theorem headOK_retWriter (c : ActiveChain) (K : Fin (nPairs c)) : Reads (retWriter c K) HeadOK := by
  apply reads_sum_map
  intro x _
  refine reads_mul ?_ (reads_lit (fun w e => by cases e))
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => headOK_recvOr c K _ w
  · exact reads_sum_map fun _ _ => reads_rename _ fun w => headOK_recvOr c K _ w
  · exact headOK_m2AtR c K _ _
  · exact headOK_m2AtR c K _ _

private theorem headOK_aInSym (c : ActiveChain) (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J)
    (ctx : LabelCtx) : Reads (aInSym c J hJ a ctx) HeadOK := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · exact reads_add (reads_lit (headOK_pairPos c _ _ rfl)) (headOK_m2AtR c ⟨J, by omega⟩ _ _)
    · exact reads_nil _

private theorem headOK_v0Sym (c : ActiveChain) (J : Fin (nPairs c)) (a) (ctx) :
    Reads (v0Sym c J a ctx) HeadOK :=
  reads_add (reads_lit (headOK_pairPos c _ _ rfl)) (headOK_aInSym c J J.2 a ctx)

private theorem headOK_labelSym (c : ActiveChain) (J : Fin (nPairs c)) (i p) :
    Reads (labelSym c J i p) HeadOK := by
  unfold labelSym
  split
  · exact headOK_v0Sym c J _ _
  · exact reads_lit (headOK_pairPos c _ _ rfl)

private theorem headOK_switchSymL (c : ActiveChain) (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    Reads (switchSymL c J l q) HeadOK := by
  cases l with
  | beta1 a => exact reads_lit (headOK_pairPos c _ _ rfl)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (headOK_pairPos c _ _ rfl)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact headOK_labelSym c J _ _
    · exact reads_nil _

private theorem headOK_dCombSym (c : ActiveChain) (J : Fin (nPairs c)) : Reads (dCombSym c J) HeadOK := by
  apply reads_sum
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ =>
      reads_mul (headOK_labelSym c J _ _) (reads_rename _ fun w => headOK_ownSym c J w)
  · apply reads_sum_map
    intro z _
    apply reads_mul (headOK_switchSymL c J _ _)
    unfold Manuscript.rename dqR
    intro term mem
    obtain ⟨mid,hm,rfl⟩ := List.mem_map.mp mem
    intro s hit
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hit
    obtain ⟨u,rfl⟩ := mem_edgePoly hm hw
    exact headOK_pairPos c J _ rfl
  · exact reads_sum_map fun a _ =>
      reads_mul (headOK_v0Sym c J _ _) (reads_lit (headOK_ownSym c J _))

/-- A direct `.wire` read in the actual symbolic polynomial is on a wire
with no copies. Its head therefore stays fixed under receiver transport. -/
theorem symBanks_wire_not_copied (c : ActiveChain) {w : PairRes c}
    (mem : Sym.wire w ∈ (symBanks c).flatten.flatten) : isCopied w.2.val = false := by
  have rows : ∀ p ∈ symBanks c, Reads p HeadOK := by
    intro p hp
    simp only [symBanks,List.mem_append,List.mem_map,List.mem_finRange,true_and,List.mem_singleton] at hp
    rcases hp with ⟨J,rfl⟩ | rfl
    · apply reads_add (headOK_dCombSym c J)
      split_ifs
      · exact reads_nil _
      · exact headOK_retWriter c _
    · unfold symLast
      split_ifs
      · exact headOK_retWriter c _
      · exact reads_nil _
  obtain ⟨term,ht,hw⟩ := List.mem_flatten.mp mem
  obtain ⟨p,hp,ht⟩ := List.mem_flatten.mp ht
  exact rows p hp term ht _ hw w rfl

theorem receiverRelabel_head_of_not_copied {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (w : PairRes c) (copy : isCopied w.2.val = false) :
    receiverRelabel h (headPos w) = headPos w := by
  have zero : (receivers c w).length - 1 = 0 := Merge.nCopies_eq_zero copy
  change receiverRelabel h (slotPosition w none) = slotPosition w none
  rw [receiverRelabel_slotPosition]
  cases same : receiverSlotPerm h w none with
  | none => rfl
  | some i => exact False.elim (by have lt := i.isLt; omega)

end DepthReduction.Uniform.TerminalMergeReceiver
