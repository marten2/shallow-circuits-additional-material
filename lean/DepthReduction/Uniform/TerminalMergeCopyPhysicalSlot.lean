module

public import DepthReduction.Uniform.TerminalMergeFactorDescriptorRank
public import DepthReduction.Uniform.TerminalMergeCopyHadamardEmit

/-! # Resolve an emitted head or destination copy on the actual physical chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode
  TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries TerminalMergeSchedule TerminalSerializedChain TerminalMergeBanks ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

def emittedSlotNameQuery (owner slot : Query) : Query :=
  chooseQuery (eqQuery slot (smallQuery 0)) (pairQuery (smallQuery 1) owner)
    (pairQuery (smallQuery 2) (pairQuery owner (.arithAt .sub slot (smallQuery 1))))

theorem emittedSlotNameQuery_eval (owner slot : Query) (t : Input) (i : ℕ) :
    (emittedSlotNameQuery owner slot).eval t i =
      if slot.eval t i = 0 then Nat.pair 1 (owner.eval t i)
      else Nat.pair 2 (Nat.pair (owner.eval t i) (slot.eval t i - 1)) := by
  have guard : (eqQuery slot (smallQuery 0)).eval t i = (decide (slot.eval t i = 0)).toNat := by
    rw [eqQuery_eval,smallQuery_eval]
  rw [emittedSlotNameQuery,chooseQuery_eval _ _ _ _ _ (by rw [guard]; exact Bool.toNat_le _),guard]
  by_cases zero : slot.eval t i = 0 <;>
    simp [zero,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval]

/-- The selected numeric slot is measured in emitted receiver order.
The actual resource is obtained by undoing the receiver relabel before
applying the ambient placement. -/
def emittedCopyPhysicalSlot (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : PairRes s.chain) (j : Fin (nCopies s.chain w+1)) :
    Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  retireAmbient s h rows (.inr (copySlotResource w ((receiverSlotPerm h w).symm (finSuccEquiv _ j))))

theorem emittedCopyPhysicalSlot_injective (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : PairRes s.chain) : Function.Injective (emittedCopyPhysicalSlot s h rows w) := by
  have rank : Function.Injective (copySlotResource w) := by
    intro a b eq
    cases a <;> cases b <;> simp [copySlotResource] at eq ⊢
    exact eq
  exact (retireAmbient s h rows).injective.comp (Sum.inr_injective.comp
    (rank.comp ((receiverSlotPerm h w).symm.injective.comp (finSuccEquiv _).injective)))

private theorem slotResource_position {c : ActiveChain} (w : PairRes c) (a : FamilySlot w) :
    (Sum.inr (copySlotResource w a) : Pos c) = slotPosition w a := by
  cases a <;> rfl

theorem emittedCopyPhysicalSlot_eval (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer) (oldWidth owner slot : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Copied s.chain) (j : Fin (nCopies s.chain w.val+1))
    (ownerVal : owner.eval t i = factorPairName old w.val) (slotVal : slot.eval t i = j.val) :
    (mergeFactorDescriptorPositionQuery k banks oldWidth (emittedSlotNameQuery owner slot)).eval t i =
      (emittedCopyPhysicalSlot s h rows w.val j).val := by
  let b := finSuccEquiv _ j
  let a := (receiverSlotPerm h w.val).symm b
  let pos := copySlotResource w.val a
  have target : (emittedSlotNameQuery owner slot).eval t i = factorPositionCode old (slotPosition w.val b) := by
    rw [emittedSlotNameQuery_eval,ownerVal,slotVal,factorPositionCode_copy_slot]
    unfold copyName
    by_cases zero : j.val = 0
    · simp [zero]
    · have hpos : 0 < j.val := by omega
      have inside : j.val-1 < (receivers s.chain w.val).length-1 := by
        have fit := j.isLt
        change j.val < (receivers s.chain w.val).length-1+1 at fit
        omega
      simp [zero,hpos,inside]
  have positive : 0 < (receivers s.chain w.val).length := by
    have nonempty := w.property
    change 0 < (receivers s.chain w.val).length-1 at nonempty
    omega
  have liveBefore : (Sum.inr pos : Pos s.chain) ∈ (mergeChain s.chain).wires := by
    rw [slotResource_position]
    exact familySlot_in_merge w.val positive a
  have live := (retireRoster_mem_of_transport h rows order pos).mpr liveBefore
  have chart : factorPositionCode old (.inr (resourceRelabel h pos)) = factorPositionCode old (slotPosition w.val b) := by
    rw [← receiverRelabel_fresh,slotResource_position,receiverRelabel_slotPosition]
    simp [a]
  exact mergeFactorDescriptorPositionQuery_retire_eval k s h rows old inj banks oldWidth _ t i room
    bankExact oldWidthExact pos live (target.trans chart.symm)

/-- Read the number of copies of an emitted head from the original symbolic
event stream. The zero-based owner code is the same one as in the
physical factor chart. -/
@[no_expose] def emittedCopyCountQuery (source : Transducer) (owner : Query) : Query :=
  .arithAt .sub (.reindex (queryThrough (receiverCountQuery 1) (factorEventTape source))
    (.arithAt .add owner (smallQuery 1))) (smallQuery 1)

theorem emittedCopyCountQuery_eval {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (old : c.Register → ℕ) (inj : Function.Injective old)
    (source : Transducer) (t : Input)
    (sourceExact : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))))
    (w : Copied c) (owner : Query) (i : ℕ) (own : owner.eval t i = factorPairName old w.val) :
    (emittedCopyCountQuery source owner).eval t i = nCopies c w.val := by
  let es := factorEvents old bs
  let a := factorPairName old w.val + 1
  have receiversNonempty : 0 < (receivers c w.val).length := by
    have copies := w.property
    change 0 < (receivers c w.val).length-1 at copies
    omega
  have order := orderedReceivers_perm h w.val
  have existsReceiver : 0 < (destinations es a).dedup.length := by
    change 0 < (destinations (factorEvents old bs) (factorPairName old w.val + 1)).dedup.length
    rw [factorDestinations_dedup old inj bs,List.length_map,order.length_eq]
    exact receiversNonempty
  have ownerBound : a < ((eventTape es).length+2)^1 := by
    let d := (destinations es a).dedup[0]
    have found : d ∈ destinations es a := List.mem_dedup.mp (List.getElem_mem existsReceiver)
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp found
    have eqOwner : e.1 = a := by
      by_contra miss
      simp [miss] at eq
    have bound := (eventField_bound es e he).1
    rw [eqOwner] at bound
    rw [pow_one]
    omega
  change (receiverCountQuery 1).eval ((factorEventTape source).output t)
      (owner.eval t i+(smallQuery 1).eval t i) - (smallQuery 1).eval t i = _
  rw [smallQuery_eval,own,factorEventTape_symbolic old source t bs sourceExact,receiverCountQuery_eval _ _ _ ownerBound,
    factorDestinations_dedup old inj bs,List.length_map,order.length_eq]

end

end DepthReduction.Uniform.TerminalMergeReceiver
