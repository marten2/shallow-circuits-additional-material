module

public import DepthReduction.Uniform.TerminalMergeMiddleAction
public import DepthReduction.Uniform.TerminalMergeExteriorNames

/-! # Resolve an emitted child descriptor on the common physical merge layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Paper.Composition Manuscript Merge CircuitCode TerminalInput TerminalNameRank TerminalMergeRecords TerminalNameFlatten
  TerminalSerializedChain TerminalMergeSchedule TerminalSeedSerialize TerminalMergeBanks TerminalNamedCut
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def oldRankCount : Query := .reindex exteriorOldCount (smallQuery 0)

private def oldRankContribution (k : ℕ) (target : Query) : Query :=
  let d := oldRankCount.outputDegree
  let j := packedOffset k d
  let x := compactRankNameQuery d exteriorOldNames (positionQuery d)
  .arithAt .mul j (eqQuery (.reindex x j) (.reindex target (packedRequest k d)))

/-- Find the incoming physical rank of a supplied source wire name. -/
@[no_expose] def middleOldRankQuery (k : ℕ) (target : Query) : Query :=
  indexedAllocationSum k oldRankCount (oldRankContribution k target)

theorem middleOldRankQuery_eval (k : ℕ) (target : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (i : ℕ)
    (room : i < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (a : c.Register) (value : target.eval (mergeTape cuts (encodedBanks c name)) i = name a.val) :
    (middleOldRankQuery k target).eval (mergeTape cuts (encodedBanks c name)) i =
      (activeDepthLayout c a).val := by
  let t := mergeTape cuts (encodedBanks c name)
  let d := oldRankCount.outputDegree
  have count : oldRankCount.eval t i = (activeNames c).length := by
    change exteriorOldCount.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
    exact exteriorOldCount_eval c name inj cuts
  rw [middleOldRankQuery,indexedAllocationSum_eval _ _ _ _ _ room,count,← Fin.sum_univ_eq_sum_range]
  let q := activeDepthLayout c a
  have each (j : Fin (activeNames c).length) :
      (oldRankContribution k target).eval t (addressOf t d i j.val) = if j = q then j.val else 0 := by
    have fit : j.val < (t.length+2)^d := j.isLt.trans (count ▸ oldRankCount.eval_lt t i)
    obtain ⟨parent,slot⟩ := packedSplit_eval k d t i j.val room fit
    change (packedOffset k d).eval t _ * (eqQuery _ _).eval t _ = _
    rw [slot,eqQuery_eval]
    change j.val * (decide ((compactRankNameQuery d exteriorOldNames (positionQuery d)).eval t
      ((packedOffset k d).eval t _) = target.eval t ((packedRequest k d).eval t _))).toNat = _
    rw [slot,parent,value,exteriorOldNames,compactRankOldName_eval d (positionQuery d) c name inj cuts j.val fit j
      (positionQuery_eval d t _ fit)]
    have same : name ((activeDepthLayout c).symm j).val = name a.val ↔ j = q := by
      rw [inj.eq_iff,← Subtype.ext_iff]
      exact (activeDepthLayout c).symm_apply_eq
    by_cases h : j = q
    · simp only [decide_eq_true (same.mpr h),Bool.toNat_true,Nat.mul_one,ite_eq_left h]
    · simp only [decide_eq_false (fun eq => h (same.mp eq)),Bool.toNat_false,Nat.mul_zero,ite_eq_right h]
  rw [Finset.sum_congr rfl fun j _ => each j]
  simp [q]

@[no_expose] def middleDescriptorQuery (k : ℕ) (banks : Transducer) (oldWidth target : Query) : Query :=
  chooseQuery (eqQuery (firstAt target) (smallQuery 0)) (middleOldRankQuery k (secondAt target))
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)

theorem middleDescriptorQuery_eval (k : ℕ) (banks : Transducer) (oldWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (widthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (x : (factorChildChain rows).Register) (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) i =
      factorPositionCode (fun a : s.chain.Register => name a.val) x.val) :
    (middleDescriptorQuery k banks oldWidth target).eval (mergeTape cuts (encodedBanks s.chain name)) i =
      (factorMiddleLayout s h rows order (fun a => name a.val) (inj.comp Subtype.val_injective) (.inl x)).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let tag := eqQuery (firstAt target) (smallQuery 0)
  rw [middleDescriptorQuery,chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
    eqQuery_eval,firstAt_eval,code,smallQuery_eval]
  rcases x with ⟨a | r,live⟩
  · simp only [factorPositionCode,Nat.unpair_pair,decide_true,Bool.toNat_true,ite_true]
    rw [factorMiddleLayout_old]
    apply middleOldRankQuery_eval k _ s.chain name inj cuts i room a
    rw [secondAt_eval,code]
    simp [factorPositionCode]
  · have off : (Nat.unpair (factorPositionCode old (.inr r))).1 ≠ 0 := by
      rcases r with w | ⟨w,j⟩ | b | x <;> simp [factorPositionCode]
    rw [decide_eq_false off]
    exact factorMiddleLayout_fresh_query s h rows order old (inj.comp Subtype.val_injective)
      k banks oldWidth target t i room bankExact widthExact r live code

/-- Resolve a compact active child rank on the raw parent input. -/
@[no_expose] def middleCompactQuery (k : ℕ) (banks : Transducer) (oldWidth rank : Query) : Query :=
  middleDescriptorQuery k banks oldWidth (compactRankNameQuery k (flattenNameTape.comp banks) rank)

theorem middleCompactQuery_eval (k : ℕ) (banks : Transducer) (oldWidth rank : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (widthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (x : (factorChildChain rows).Register) (key : rank.eval (mergeTape cuts (encodedBanks s.chain name)) i =
      (activeDepthLayout (factorChildChain rows) x).val) :
    (middleCompactQuery k banks oldWidth rank).eval (mergeTape cuts (encodedBanks s.chain name)) i =
      (factorMiddleLayout s h rows order (fun a => name a.val) (inj.comp Subtype.val_injective) (.inl x)).val := by
  let d := factorChildChain rows
  let old := fun a : s.chain.Register => name a.val
  let desc := factorPositionCode old
  let ns := flatNames (encodedBanks d desc)
  let t := mergeTape cuts (encodedBanks s.chain name)
  let j := activeDepthLayout d x
  have same : ns.dedup = (activeNames d).map desc := by
    rw [show ns = flatNames (encodedBanks d desc) from rfl,flatNames_encodedBanks,
      List.dedup_map_of_injective (factorPositionCode_injective old (inj.comp Subtype.val_injective))]
    rfl
  have live : j.val < ns.dedup.length := by rw [same,List.length_map]; exact j.isLt
  have stream : (flattenNameTape.comp banks).output t = nameTape ns := by
    rw [Transducer.comp_output,bankExact,flattenNameTape_run]
  apply middleDescriptorQuery_eval k banks oldWidth _ s name inj cuts h rows order bankExact widthExact i room x
  rw [compactRankNameQuery_eval k _ rank t i room ns stream ⟨j.val,live⟩ key]
  have atRank := congrArg Subtype.val ((activeDepthLayout d).symm_apply_apply x)
  change ns.dedup[j.val] = desc x.val
  simp only [same,List.getElem_map]
  apply congrArg desc
  change (activeNames d)[(activeDepthLayout d x).val] = x.val
  simp only [activeDepthLayout_symm,List.get_eq_getElem] at atRank
  exact atRank

end

end DepthReduction.Uniform.TerminalMergeReceiver
