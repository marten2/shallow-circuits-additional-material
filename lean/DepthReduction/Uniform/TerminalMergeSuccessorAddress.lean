module

public import DepthReduction.Uniform.TerminalMergeCompactSuccessor
public import DepthReduction.Uniform.TerminalMergeMiddleAddress

/-! # Resolve an active post-elimination rank on the raw parent input -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalNameRank TerminalNamedCut
  TerminalOrdinaryElimination ShorWideStream PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- Read the pre-compaction descriptor associated with a compact
post-elimination active rank. This is a query on the raw parent tape. -/
def rawSuccessorDescriptor (bound k : ℕ) (rank : Query) : Query :=
  compactRankNameQuery k (exteriorOldNames.comp (rawFirstMergeSuccessor bound)) rank

theorem rawSuccessorDescriptor_eval (bound k : ℕ) (rank : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (a : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).Register)
    (key : rank.eval (mergeTape cuts (encodedBanks s.chain name)) i = (activeDepthLayout _ a).val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    (rawSuccessorDescriptor bound k rank).eval t i =
      eliminatedName (c := factorChildChain (factorExpandedBanks h)) (factorPositionCode old) a.val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let d := factorChildChain (factorExpandedBanks h)
  let child := Elim.elimChain d
  let rawName : child.Name → ℕ := eliminatedName (c := d) (factorPositionCode old)
  let rawBanks := encodedBanks child rawName
  let names := flatNames rawBanks
  let j := activeDepthLayout child a
  have nameInj : Function.Injective rawName := eliminatedName_injective (c := d)
    (factorPositionCode old) (factorPositionCode_injective old (inj.comp Subtype.val_injective))
  obtain ⟨bytes,_,_,_,_⟩ := rawFirstMergeSuccessor_output bound s name inj cuts h symbolic
  have stream : (exteriorOldNames.comp (rawFirstMergeSuccessor bound)).output t = nameTape names := by
    rw [Transducer.comp_output,show (rawFirstMergeSuccessor bound).output t = _ from bytes,
      exteriorOldNames,Transducer.comp_output,exteriorInputBanks_output,flattenNameTape_run]
  have order : names.dedup = (activeNames child).map rawName := by
    rw [show names = flatNames (encodedBanks child rawName) from rfl,flatNames_encodedBanks,
      List.dedup_map_of_injective nameInj]
    rfl
  have fits : j.val < names.dedup.length := by
    rw [order,List.length_map]
    exact j.isLt
  change (rawSuccessorDescriptor bound k rank).eval t i = rawName a.val
  rw [rawSuccessorDescriptor,compactRankNameQuery_eval k _ rank t i room names stream ⟨j.val,fits⟩ key]
  have atRank := congrArg Subtype.val ((activeDepthLayout child).symm_apply_apply a)
  simp only [order,List.getElem_map,Fin.val_mk]
  apply congrArg rawName
  simpa only [activeDepthLayout_symm,List.get_eq_getElem] using atRank

/-- Resolve an active child wire that survives from the parent physical
layout. Elimination copies instead use a separate suffix allocation. -/
def rawSuccessorOldPosition (bound k : ℕ) (oldWidth rank : Query) : Query :=
  middleDescriptorQuery k (rawExteriorBanks bound) oldWidth (secondAt (rawSuccessorDescriptor bound k rank))

theorem rawSuccessorOldPosition_eval (bound k : ℕ) (oldWidth rank : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (a : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).Register)
    (key : rank.eval (mergeTape cuts (encodedBanks s.chain name)) i = (activeDepthLayout _ a).val)
    (w : (factorChildChain (factorExpandedBanks h)).Register) (survives : a.val = .inl w) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    (rawSuccessorOldPosition bound k oldWidth rank).eval t i =
      (factorMiddleLayout s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old
        (inj.comp Subtype.val_injective) (.inl w)).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have bank : (rawExteriorBanks bound).output t = nestedNameTape
      (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,show (rawMergedBanks bound).output t = _ from symbolic]
    exact factorPhysicalBanks_output old (inj.comp Subtype.val_injective) h
  rw [rawSuccessorOldPosition]
  apply middleDescriptorQuery_eval k (rawExteriorBanks bound) oldWidth _ s name inj cuts h _
    (factorExpandedBanks_perm h) bank width i room w
  rw [secondAt_eval,rawSuccessorDescriptor_eval bound k rank s name inj cuts h symbolic i room a key,
    survives]
  simp [eliminatedName]

theorem rawSuccessorDescriptor_workspace (bound k : ℕ) (rank : Query) :
    ∃ C, ∀ n, (rawSuccessorDescriptor bound k rank).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawSuccessorDescriptor bound k rank).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
