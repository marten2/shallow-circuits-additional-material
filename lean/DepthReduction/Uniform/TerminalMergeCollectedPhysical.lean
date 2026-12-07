module

public import DepthReduction.Uniform.TerminalMergeCollectedAddressRoute

/-! # Dense physical coordinates for the active collected entry chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNameRank

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

section Ordinary

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

abbrev ordinaryActiveSeedWidth := (activeNames (ordinaryBodyState p).chain).length

abbrev ordinaryOriginCopyWidth (i : ℕ) :=
  (eliminationCopyCount (rawFirstMergeSuccessor 12)).eval (operandTapeAt (Input.ofList (encode p).bits) i) 0

abbrev ordinaryCollectedDenseWidth (k : ℕ) :=
  routedPreparationWidth (ordinaryPreparationSet p ord k) n +
    (ordinaryActiveSeedWidth p + ∑ i : Fin k, ordinaryOriginCopyWidth p i.val)

/-- The first seed span uses the ordinary active order. Unused relay
coordinates remain in the containing chart as idle spectator wires. -/
def ordinaryActiveSeedPort :
    Fin (ordinaryActiveSeedWidth p) ↪ ordinarySeedExtra p :=
  ((activeDepthLayout (ordinaryBodyState p).chain).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans (ordinarySeedNameEmbedding p ord)

def ordinaryDenseExtraChart (k : ℕ) :
    Fin (ordinaryActiveSeedWidth p + ∑ i : Fin k, ordinaryOriginCopyWidth p i.val) ↪
      ordinaryCollectedOriginExtra p k :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((ordinaryActiveSeedPort p ord).sumMap (finSigmaFinEquiv (n := fun i : Fin k =>
      ordinaryOriginCopyWidth p i.val)).symm.toEmbedding)

def ordinaryDenseCollectedChart (k : ℕ) :
    Fin (ordinaryCollectedDenseWidth p ord k) ↪
      CollectedAmbient (ordinaryPreparationSet p ord k) n (Extra := ordinaryCollectedOriginExtra p k) :=
  finSumFinEquiv.symm.toEmbedding.trans ((Function.Embedding.refl _).sumMap (ordinaryDenseExtraChart p ord k))

def ordinaryDenseSeedPort (k : ℕ) (r : Fin (ordinaryActiveSeedWidth p)) :
    Fin (ordinaryCollectedDenseWidth p ord k) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inl r)))

def ordinaryDenseCopyPort (k : ℕ) (i : Fin k) (r : ordinaryOriginCopies p i.val) :
    Fin (ordinaryCollectedDenseWidth p ord k) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finSigmaFinEquiv ⟨i,r⟩))))

def ordinaryDenseResourcePort (k : ℕ) (i : Fin k) (r : Fin ((ordinaryPreparationSet p ord k i).freshWidth)) :
    Fin (ordinaryCollectedDenseWidth p ord k) :=
  let ops := ordinaryPreparationSet p ord k
  finSumFinEquiv (.inl (batchTransferLayout ops n
    (.inl (.inr ⟨i,(ops i).extracted.fresh.symm r⟩))))

theorem ordinaryDenseSeedPort_val (k : ℕ) (r : Fin (ordinaryActiveSeedWidth p)) :
    (ordinaryDenseSeedPort p ord k r).val = routedPreparationWidth (ordinaryPreparationSet p ord k) n+r.val := rfl

theorem ordinaryDenseCopyPort_val (k : ℕ) (i : Fin k) (r : ordinaryOriginCopies p i.val) :
    (ordinaryDenseCopyPort p ord k i r).val =
      routedPreparationWidth (ordinaryPreparationSet p ord k) n + ordinaryActiveSeedWidth p +
      (∑ j : Fin i.val, ordinaryOriginCopyWidth p j.val) + r.val := by
  change routedPreparationWidth (ordinaryPreparationSet p ord k) n +
      (ordinaryActiveSeedWidth p + (finSigmaFinEquiv (n := fun j : Fin k => ordinaryOriginCopyWidth p j.val) ⟨i,r⟩).val) = _
  rw [finSigmaFinEquiv_apply]
  change _ + (_ + ((∑ j : Fin i.val, ordinaryOriginCopyWidth p j.val) + r.val)) = _
  omega

theorem ordinaryDenseResourcePort_val (k : ℕ) (i : Fin k) (r : Fin ((ordinaryPreparationSet p ord k i).freshWidth)) :
    let ops := ordinaryPreparationSet p ord k
    (ordinaryDenseResourcePort p ord k i r).val =
      n + (∑ j, (ops j).decoded.width) + (∑ j : Fin i.val, (ops (Fin.castLE i.isLt.le j)).freshWidth) + r.val := by
  intro ops
  change (batchTransferLayout ops n (.inl (.inr ⟨i,(ops i).extracted.fresh.symm r⟩))).val = _
  rw [batchTransferLayout_destination,Equiv.apply_symm_apply]

theorem ordinaryDenseCollectedChart_seed (k : ℕ) (r : Fin (ordinaryActiveSeedWidth p)) :
    ordinaryDenseCollectedChart p ord k (ordinaryDenseSeedPort p ord k r) =
      .inr (.inl (ordinaryActiveSeedPort p ord r)) := by
  simp only [ordinaryDenseCollectedChart,ordinaryDenseExtraChart,ordinaryDenseSeedPort,
    Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  change Sum.inr (((ordinaryActiveSeedPort p ord).sumMap (finSigmaFinEquiv (n := fun i : Fin k =>
    ordinaryOriginCopyWidth p i.val)).symm.toEmbedding) (finSumFinEquiv.symm (finSumFinEquiv (.inl r)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem ordinaryDenseCollectedChart_copy (k : ℕ) (i : Fin k) (r : ordinaryOriginCopies p i.val) :
    ordinaryDenseCollectedChart p ord k (ordinaryDenseCopyPort p ord k i r) = .inr (.inr ⟨i,r⟩) := by
  simp only [ordinaryDenseCollectedChart,ordinaryDenseExtraChart,ordinaryDenseCopyPort,
    Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  let e := finSigmaFinEquiv (n := fun i : Fin k => ordinaryOriginCopyWidth p i.val)
  change Sum.inr (((ordinaryActiveSeedPort p ord).sumMap e.symm.toEmbedding)
    (finSumFinEquiv.symm (finSumFinEquiv (.inr (e ⟨i,r⟩))))) = _
  rw [Equiv.symm_apply_apply]
  change Sum.inr (Sum.inr (e.symm (e ⟨i,r⟩))) = _
  rw [Equiv.symm_apply_apply]

theorem ordinaryDenseCollectedChart_resource (k : ℕ) (i : Fin k)
    (r : (ordinaryPreparationSet p ord k i).resource) :
    let ops := ordinaryPreparationSet p ord k
    ordinaryDenseCollectedChart p ord k (ordinaryDenseResourcePort p ord k i ((ops i).extracted.fresh r)) =
      .inl (batchTransferLayout ops n (.inl (.inr ⟨i,r⟩))) := by
  intro ops
  simp only [ordinaryDenseCollectedChart,ordinaryDenseResourcePort,
    Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  change Sum.inl (batchTransferLayout ops n (.inl (.inr ⟨i,(ops i).extracted.fresh.symm ((ops i).extracted.fresh r)⟩))) = _
  rw [Equiv.symm_apply_apply]

private theorem nestedNameTape_injective : Function.Injective nestedNameTape := by
  intro x y h
  have pieces := congrArg Input.toList h
  simp only [nestedNameTape,Input.toList_ofList] at pieces
  let get := getList (getList getNat)
  have getTerm : ∀ a rest, getList getNat (putTerm a ++ rest) = some (a,rest) :=
    getList_putList putNat getNat getNat_putNat
  have getBank : ∀ a rest, get (putBank a ++ rest) = some (a,rest) :=
    getList_putList putTerm _ getTerm
  have eq := congrArg (fun z => getList get (z ++ [])) pieces
  rw [getList_putList putBank get getBank,getList_putList putBank get getBank,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.1

/-- The resource rank in an origin record is the extraction rank used
by the prepared resource transfer. Both are pinned to the same bytes. -/
theorem ordinaryOriginResourceRank (i : ℕ) :
    let a := ordinaryRoundOriginOperand p ord i
    let h := (ordinaryRoundOriginStep p ord i).permutation
    let rows := factorExpandedBanks h
    let old := fun w : a.state.chain.Register => a.name w.val
    let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
    a.extracted.fresh = extractionFreshNumbering h rows (factorExpandedBanks_perm h) old oldInj := by
  intro a h rows old oldInj
  obtain ⟨bs,g,symbolic,numbering⟩ := a.extracted.source_numbering
  have emit := (ordinaryRoundOriginStep p ord i).symbolic
  have encodedInj : Function.Injective (List.map (List.map (List.map (factorSymbolicName old)))) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (factorSymbolicName_injective old oldInj)))
  have same := encodedInj (nestedNameTape_injective (symbolic.symm.trans emit))
  subst bs
  exact numbering

theorem ordinaryDensePlacement_seed (k : ℕ) (hk : 0 < k)
    (w : (ordinaryBodyState p).chain.Register) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨0,hk⟩
    let x := (ordinarySeedOldChart p ord hk).symm (.inl w)
    ordinaryDenseCollectedChart p ord k (ordinaryDenseSeedPort p ord k (activeDepthLayout _ w)) =
      collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (.inl x) := by
  intro ops i x
  rw [ordinaryDenseCollectedChart_seed]
  change Sum.inr (Sum.inl (ordinaryActiveSeedPort p ord (activeDepthLayout _ w))) =
    collectedPreviousChart ops n i
      (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
        (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
        (ordinaryRoundOriginPrefix p ord k 0 hk x))
  rw [ordinaryRoundOriginPrefix_zero_apply,ordinarySeedOrigins_active]
  have old : ordinaryActiveSeedPort p ord (activeDepthLayout _ w) = ordinarySeedNameEmbedding p ord w.val := by
    change ordinarySeedNameEmbedding p ord ((activeDepthLayout (ordinaryBodyState p).chain).symm
      (activeDepthLayout _ w)).val = _
    rw [Equiv.symm_apply_apply]
  rw [old]
  rfl

theorem ordinaryDensePlacement_previous_resource (k j : ℕ) (hk : j+1 < k)
    (w : (ordinaryRoundOriginOperand p ord (j+1)).state.old.Wire)
    (r : (ordinaryRoundOriginOperand p ord j).resource)
    (origin : ordinarySuccessorOriginEmbedding p ord j w = .inr (.inl r)) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨j+1,hk⟩
    let u : Fin k := ⟨j,by omega⟩
    ordinaryDenseCollectedChart p ord k (ordinaryDenseResourcePort p ord k u ((ops u).extracted.fresh r)) =
      collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (.inl w) := by
  intro ops i u
  rw [ordinaryDenseCollectedChart_resource]
  change _ = collectedPreviousChart ops n i
    (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
      (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
      (ordinaryRoundOriginPrefix p ord k (j+1) hk w))
  rw [ordinaryRoundOriginPrefix_succ_apply,origin]
  rfl

theorem ordinaryDensePlacement_previous_copy (k j : ℕ) (hk : j+1 < k)
    (w : (ordinaryRoundOriginOperand p ord (j+1)).state.old.Wire)
    (r : ordinaryOriginCopies p j)
    (origin : ordinarySuccessorOriginEmbedding p ord j w = .inr (.inr r)) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨j+1,hk⟩
    let u : Fin k := ⟨j,by omega⟩
    ordinaryDenseCollectedChart p ord k (ordinaryDenseCopyPort p ord k u r) =
      collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (.inl w) := by
  intro ops i u
  rw [ordinaryDenseCollectedChart_copy]
  change _ = collectedPreviousChart ops n i
    (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
      (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
      (ordinaryRoundOriginPrefix p ord k (j+1) hk w))
  rw [ordinaryRoundOriginPrefix_succ_apply,origin]
  rfl

end Ordinary

end

end DepthReduction.Uniform.TerminalMergeReceiver
