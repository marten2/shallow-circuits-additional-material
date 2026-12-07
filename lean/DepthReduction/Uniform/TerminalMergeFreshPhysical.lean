module

public import DepthReduction.Uniform.TerminalMergeFreshLayout

/-! # The exact active mask on the merge's physical chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize PairingQueries ShorProductCoefficientStream
  ShorCRTBankRank TerminalNamedCut

noncomputable section

open scoped Classical

set_option backward.isDefEq.respectTransparency false

private theorem filter_dedup {A : Type} [DecidableEq A] (f : A → Bool) (xs : List A) :
    (xs.filter f).dedup = xs.dedup.filter f := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
      by_cases h : f x = true <;> by_cases hx : x ∈ t <;>
        simp [List.mem_filter, h, hx, ih]

private theorem freshCodes_filter {c : ActiveChain} (old : c.Register → ℕ) (xs : List (Merge.Pos c)) :
    (xs.map (positionCode old)).filter (hasMergeTag true 0) =
      (xs.filterMap freshPart).map (fun w => positionCode old (.inr w)) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
      rcases w with a | p | ⟨p,k⟩ | r | s <;> simp [positionCode, freshPart, hasMergeTag, ih]

theorem activeFreshNames_codes {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) :
    ((flatNames ((transportedBanks bs h).map (encodePosPoly old))).filter (hasMergeTag true 0)).dedup =
      (activeFreshNames h).map (fun w => positionCode old (.inr w)) := by
  rw [filter_dedup, ← transportedBanks_encoded h old, flatNames_encodedBanks,
    List.dedup_map_of_injective (positionCode_injective old inj), freshCodes_filter]
  rfl

theorem emittedActiveFreshCount {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (input : Input)
    (bankExact : banks.output input =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly old))) :
    (mergeTagCount true 0 banks).eval input 0 = (activeFreshNames h).length := by
  rw [mergeTagCount_eval _ _ banks input _ bankExact, activeFreshNames_codes h old inj,
    List.length_map]

/-- Incoming data names are their actual next-frame old data ordinals. -/
def oldMergeOrdinal (c : ActiveChain) (a : c.Register) : ℕ := (activeDepthLayout c a).val

theorem oldMergeOrdinal_injective (c : ActiveChain) : Function.Injective (oldMergeOrdinal c) :=
  Fin.val_injective.comp (activeDepthLayout c).injective

/-- Rank the old active coordinates, then the carried spectators, and
then the fresh block with its active prefix. -/
def mergeFreshAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire +
        Fintype.card (Merge.Res s.chain)) :=
  (Equiv.sumCongr
    (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (freshMergeNumbering h)).trans finSumFinEquiv

private theorem mergePlaceOver_mem (s : RoundState)
    (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire) :
    w ∈ Set.range (Merge.mergeEmitter.placeOver s) ↔
      match w with
      | .inl (.inl a) => Sum.inl a ∈ (Merge.mergeChain s.chain).wires
      | .inl (.inr _) => False
      | .inr f => Sum.inr f ∈ (Merge.mergeChain s.chain).wires := by
  rcases w with (a | v) | f
  · constructor
    · rintro ⟨⟨w,hw⟩, eq⟩
      cases w <;> simp [Merge.mergeEmitter, Emitter.placeOver] at eq
      case inl x => subst x; exact hw
    · intro ha
      exact ⟨⟨.inl a, ha⟩, rfl⟩
  · constructor
    · rintro ⟨⟨w,_⟩, eq⟩
      cases w <;> simp [Merge.mergeEmitter, Emitter.placeOver] at eq
    · exact False.elim
  · constructor
    · rintro ⟨⟨w,hw⟩, eq⟩
      cases w <;> simp [Merge.mergeEmitter, Emitter.placeOver] at eq
      case inr x => subst x; exact hw
    · intro hf
      exact ⟨⟨.inr f, hf⟩, rfl⟩

theorem oldMergeSlot_present {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (a : c.Register) :
    Nat.pair 0 (oldMergeOrdinal c a) ∈
      flatNames ((transportedBanks bs h).map (encodePosPoly (oldMergeOrdinal c))) ↔
      Sum.inl a ∈ (Merge.mergeChain c).wires := by
  rw [← transportedBanks_encoded, flatNames_encodedBanks]
  change positionCode (oldMergeOrdinal c) (.inl a) ∈ _ ↔ _
  rw [List.mem_map_of_injective (positionCode_injective _ (oldMergeOrdinal_injective c)),
    ← List.mem_toFinset]
  exact transported_wires h (.inl a)

def mergeLiveMask (names : List ℕ) (activeWidth oldWidth freshActive i : ℕ) : Bool :=
  if i < activeWidth then decide (Nat.pair 0 i ∈ names)
  else decide (oldWidth ≤ i ∧ i - oldWidth < freshActive)

theorem mergeLiveMask_apply (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire) :
    mergeLiveMask (flatNames ((transportedBanks bs h).map (encodePosPoly (oldMergeOrdinal s.chain))))
      (activeNames s.chain).length ((activeNames s.chain).length + Fintype.card s.spectators.Wire)
      (activeFreshNames h).length (mergeFreshAmbient s h w).val =
      @decide (w ∈ Set.range (Merge.mergeEmitter.placeOver s)) (Classical.propDecidable _) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [@decide_eq_true_eq _ (Classical.propDecidable _), mergePlaceOver_mem]
  rcases w with (a | v) | f
  · have width : oldMergeOrdinal s.chain a < (activeNames s.chain).length :=
      (activeDepthLayout s.chain a).isLt
    change mergeLiveMask _ _ _ _ (oldMergeOrdinal s.chain a) = true ↔ _
    rw [mergeLiveMask, ite_eq_left width, decide_eq_true_eq]
    exact oldMergeSlot_present h a
  · let u := (Fintype.equivFin s.spectators.Wire v).val
    have bound := (Fintype.equivFin s.spectators.Wire v).isLt
    change mergeLiveMask _ _ _ _ ((activeNames s.chain).length + u) = true ↔ False
    rw [mergeLiveMask, ite_eq_right (by omega), decide_eq_true_eq]
    constructor
    · intro he
      change u < Fintype.card s.spectators.Wire at bound
      omega
    · exact False.elim
  · change mergeLiveMask _ _ _ _
      (((activeNames s.chain).length + Fintype.card s.spectators.Wire) +
        (freshMergeNumbering h f).val) = true ↔ _
    rw [mergeLiveMask, ite_eq_right (by omega), decide_eq_true_eq]
    simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
    exact freshMergeNumbering_bounds h f

private def maskAddress (k : ℕ) : Query := .counter ⟨0,k,.set 0 .position⟩

private theorem maskAddress_eval (k : ℕ) (t : Input) (i : ℕ)
    (hi : i < (t.length+2)^k) : (maskAddress k).eval t i = i := by
  change i % (t.length+2)^(k+1) = i
  exact Nat.mod_eq_of_lt (hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Interpret the active mask from the emitted names. The old data
block uses its original ordinal, and the active fresh wires form a
prefix of the new resource block. -/
@[no_expose] def mergeLiveMaskQuery (k : ℕ) (banks : Transducer) (activeOld oldWidth : Query) : Query :=
  let pos := maskAddress k
  let active := Query.reindex activeOld (smallQuery 0)
  let old := Query.reindex oldWidth (smallQuery 0)
  let liveFresh := Query.reindex (mergeTagCount true 0 banks) (smallQuery 0)
  let inResource := notQuery (lessQuery pos old)
  let inFreshPrefix := lessQuery (.arithAt .sub pos old) liveFresh
  chooseQuery (lessQuery pos active) (oldMergeSlotMask k banks) (andQuery inResource inFreshPrefix)

theorem mergeLiveMaskQuery_eval (k : ℕ) (banks : Transducer) (activeOld oldWidth : Query)
    (t : Input) (values : NamedBanks) (bankExact : banks.output t = nestedNameTape values)
    (i : ℕ) (hi : i < (t.length+2)^k) :
    (mergeLiveMaskQuery k banks activeOld oldWidth).eval t i =
      (mergeLiveMask (flatNames values) (activeOld.eval t 0) (oldWidth.eval t 0)
        ((flatNames values).filter (hasMergeTag true 0)).dedup.length i).toNat := by
  let pos := maskAddress k
  let active := Query.reindex activeOld (smallQuery 0)
  let old := Query.reindex oldWidth (smallQuery 0)
  let liveFresh := Query.reindex (mergeTagCount true 0 banks) (smallQuery 0)
  let inResource := notQuery (lessQuery pos old)
  let inFreshPrefix := lessQuery (.arithAt .sub pos old) liveFresh
  have hp : pos.eval t i = i := maskAddress_eval k t i hi
  have ha : active.eval t i = activeOld.eval t 0 := by
    change activeOld.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  have ho : old.eval t i = oldWidth.eval t 0 := by
    change oldWidth.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  have hFresh : liveFresh.eval t i = ((flatNames values).filter (hasMergeTag true 0)).dedup.length := by
    change (mergeTagCount true 0 banks).eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval, mergeTagCount_eval _ _ banks t values bankExact]
  have hOld : (lessQuery pos active).eval t i = (decide (i < activeOld.eval t 0)).toNat := by
    rw [lessQuery_eval, hp, ha]
  have hFreshPos : inFreshPrefix.eval t i =
      (decide (i - oldWidth.eval t 0 < ((flatNames values).filter (hasMergeTag true 0)).dedup.length)).toNat := by
    rw [lessQuery_eval, hFresh]
    change (decide (pos.eval t i - old.eval t i < _)).toNat = _
    rw [hp, ho]
  have hRes : inResource.eval t i = (decide (oldWidth.eval t 0 ≤ i)).toNat := by
    have e := notQuery_eval (a := lessQuery pos old) (input := t) (pos := i)
      (show (lessQuery pos old).eval t i = (decide (i < oldWidth.eval t 0)).toNat by
        rw [lessQuery_eval, hp, ho])
    rw [e]
    by_cases side : i < oldWidth.eval t 0
    · simp [side, Nat.not_le_of_gt side]
    · simp [side, Nat.le_of_not_gt side]
  change (chooseQuery (lessQuery pos active) (oldMergeSlotMask k banks)
    (andQuery inResource inFreshPrefix)).eval t i = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [hOld]; exact Bool.toNat_le _), hOld]
  by_cases h0 : i < activeOld.eval t 0
  · simp [h0, mergeLiveMask, oldMergeSlotMask_eval k banks t values bankExact i hi]
  · rw [andQuery_eval hRes hFreshPos]
    by_cases h1 : oldWidth.eval t 0 ≤ i <;> simp [h0, h1, mergeLiveMask]

/-- The mask agrees with placement of every active wire of the actual
merge pass, for any exact width and emitted-bank streams. -/
theorem mergeActivePhysicalMask_eval (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (banks : Transducer) (activeOld oldWidth freshWidth : Query) (input : Input)
    (bankExact : banks.output input =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly (oldMergeOrdinal s.chain))))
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
    oldActiveExact, oldWidthExact, ← mergeTagCount_eval true 0 banks input _ bankExact,
    emittedActiveFreshCount h _ (oldMergeOrdinal_injective s.chain) banks input bankExact]
  have exactSlot := mergeLiveMask_apply s h ((mergeFreshAmbient s h).symm i)
  rw [Equiv.apply_symm_apply] at exactSlot
  exact congrArg Bool.toNat exactSlot

theorem mergeLiveMaskQuery_workspace (k : ℕ) (banks : Transducer) (activeOld oldWidth : Query) :
    ∃ C, ∀ n, (mergeLiveMaskQuery k banks activeOld oldWidth).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (mergeLiveMaskQuery k banks activeOld oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
