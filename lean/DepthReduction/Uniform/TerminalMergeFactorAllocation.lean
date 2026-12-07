module

public import DepthReduction.Uniform.TerminalMergeFactorPositions
public import DepthReduction.Uniform.TerminalMergeFreshAllocation

/-! # Physical merge allocation in the emitted factor chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode
  TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The factor-coded emitted bank after receiver placement. -/
def factorEncodedBanks {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ) : NamedBanks :=
  encodedBanks (transportedChain bs h) (factorPositionCode old)

private theorem factor_position_tag {c : ActiveChain} (old : c.Register → ℕ) (f : Bool) (tag : ℕ)
    (w : Merge.Pos c) : hasMergeTag f tag (factorPositionCode old w) = hasMergeTag f tag (positionCode old w) := by
  rcases w with a | w | ⟨w,j⟩ | b | x <;> simp [factorPositionCode,positionCode,hasMergeTag]

private theorem factor_tag_count {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (f : Bool) (tag : ℕ) :
    ((flatNames (factorEncodedBanks h old)).filter (hasMergeTag f tag)).dedup.length =
      ((flatNames ((transportedBanks bs h).map (encodePosPoly old))).filter (hasMergeTag f tag)).dedup.length := by
  rw [← transportedBanks_encoded h old, factorEncodedBanks, flatNames_encodedBanks, flatNames_encodedBanks,
    List.filter_map,List.filter_map, List.dedup_map_of_injective (factorPositionCode_injective old inj),
    List.dedup_map_of_injective (positionCode_injective old inj), List.length_map,List.length_map]
  congr 2
  apply List.filter_congr
  intro w _
  exact factor_position_tag old f tag w

theorem factorCopyNames_card {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) :
    ((flatNames (factorEncodedBanks h old)).filter (hasMergeTag false 2)).dedup.length =
      Fintype.card (Merge.Copy c) := by
  rw [factor_tag_count h old inj,activeCopyNames_card h old inj]

theorem emittedFactorCopyWidth {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (t : Input)
    (bankExact : banks.output t = nestedNameTape (factorEncodedBanks h old)) :
    (mergeTagCount false 2 banks).eval t 0 = Fintype.card (Merge.Copy c) := by
  rw [mergeTagCount_eval _ _ banks t _ bankExact,factorCopyNames_card h old inj]

/-- The same full allocation query checks directly against the source-factor bank. -/
theorem sourceFreshWidthQuery_factor_eval {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (t : Input)
    (bankExact : banks.output t = nestedNameTape (factorEncodedBanks h old))
    (pairWidth retiredWidth scratchWidth : Query)
    (exactPair : pairWidth.eval t 0 = Fintype.card (Merge.PairRes c))
    (exactRetired : retiredWidth.eval t 0 = Fintype.card (Merge.RetT c))
    (exactScratch : scratchWidth.eval t 0 = Fintype.card (Merge.PassScratch c)) :
    (sourceFreshWidthQuery banks pairWidth retiredWidth scratchWidth).eval t 0 =
      Fintype.card (Merge.Res c) := by
  change pairWidth.eval t 0 + ((mergeTagCount false 2 banks).eval t 0 +
    (retiredWidth.eval t 0 + scratchWidth.eval t 0)) = _
  rw [exactPair, emittedFactorCopyWidth h old inj banks t bankExact, exactRetired, exactScratch,
    mergeFreshWidth_eq]

private theorem old_factor_mem {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ) (i : ℕ) :
    Nat.pair 0 i ∈ flatNames (factorEncodedBanks h old) ↔
      Nat.pair 0 i ∈ flatNames ((transportedBanks bs h).map (encodePosPoly old)) := by
  rw [← transportedBanks_encoded h old, factorEncodedBanks, flatNames_encodedBanks, flatNames_encodedBanks]
  simp only [List.mem_map]
  constructor <;> rintro ⟨(a | w | ⟨w,k⟩ | r | x), hp, eq⟩
  all_goals first | exact ⟨Sum.inl a,hp,eq⟩ | simp [factorPositionCode,positionCode] at eq

private theorem mergeLiveMask_factor {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (active oldWidth i : ℕ) :
    let orig := flatNames ((transportedBanks bs h).map (encodePosPoly old))
    let fac := flatNames (factorEncodedBanks h old)
    mergeLiveMask fac active oldWidth ((fac.filter (hasMergeTag true 0)).dedup.length) i =
      mergeLiveMask orig active oldWidth ((orig.filter (hasMergeTag true 0)).dedup.length) i := by
  dsimp only
  rw [factor_tag_count h old inj]
  unfold mergeLiveMask
  split
  · rw [decide_eq_decide.mpr (old_factor_mem h old i)]
  · rfl

/-- The factor bank yields the physical active mask for the actual pass. -/
theorem mergeFactorActivePhysicalMask_eval (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (banks : Transducer) (activeOld oldWidth freshWidth : Query) (input : Input)
    (bankExact : banks.output input = nestedNameTape (factorEncodedBanks h (oldMergeOrdinal s.chain)))
    (oldActiveExact : activeOld.eval input 0 = (activeNames s.chain).length)
    (oldWidthExact : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshWidthExact : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire +
        Fintype.card (Merge.Res s.chain))) :
    (mergeLiveMaskQuery (Query.addLengths oldWidth freshWidth).outputDegree
      banks activeOld oldWidth).eval input i.val =
      (@decide ((mergeFreshAmbient s h).symm i ∈ Set.range (Merge.mergeEmitter.placeOver s))
        (Classical.propDecidable _)).toNat := by
  have total := (Query.addLengths oldWidth freshWidth).eval_lt input 0
  change oldWidth.eval input 0 + freshWidth.eval input 0 <
    (input.length+2)^(Query.addLengths oldWidth freshWidth).outputDegree at total
  rw [oldWidthExact, freshWidthExact] at total
  rw [mergeLiveMaskQuery_eval _ _ _ _ _ _ bankExact i.val (i.isLt.trans total),
    oldActiveExact, oldWidthExact, mergeLiveMask_factor h _ (oldMergeOrdinal_injective s.chain),
    activeFreshNames_codes h _ (oldMergeOrdinal_injective s.chain), List.length_map]
  have exactSlot := mergeLiveMask_apply s h ((mergeFreshAmbient s h).symm i)
  rw [Equiv.apply_symm_apply] at exactSlot
  exact congrArg Bool.toNat exactSlot

/-- Resolve an unused physical wire directly from the actual factor bank. -/
theorem mergeFactorSpectatorPositionQuery_eval (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (banks : Transducer) (activeOld oldWidth freshWidth : Query) (input : Input)
    (bankExact : banks.output input = nestedNameTape (factorEncodedBanks h (oldMergeOrdinal s.chain)))
    (oldActiveExact : activeOld.eval input 0 = (activeNames s.chain).length)
    (oldWidthExact : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshWidthExact : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (k : Fin (spectatorSlots Merge.mergeEmitter s (mergeFreshAmbient s h)).length) :
    (mergeSpectatorPositionQuery banks activeOld oldWidth freshWidth).eval input k.val =
      ((mergeFreshAmbient s h)
        ((spectatorNumbering Merge.mergeEmitter s (mergeFreshAmbient s h)).symm k).val).val := by
  unfold mergeSpectatorPositionQuery
  apply spectatorUnrankQuery_eval
  · change oldWidth.eval input 0 + freshWidth.eval input 0 = _
    rw [oldWidthExact, freshWidthExact]
  · intro i
    have placed := mergeFactorActivePhysicalMask_eval s h banks activeOld oldWidth freshWidth input bankExact
      oldActiveExact oldWidthExact freshWidthExact i
    exact placed.trans (congrArg Bool.toNat (decide_eq_decide.mpr Iff.rfl))


end

end DepthReduction.Uniform.TerminalMergeReceiver
