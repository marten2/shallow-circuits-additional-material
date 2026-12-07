module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalRoute
public import DepthReduction.Uniform.TerminalMergePreparationFamily

/-! # Source-derived origins of a compact successor's old wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalSeedSerialize TerminalSerializedChain TerminalMergeChildElimination
  TerminalNamedCut TerminalCompose TerminalNameRank PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- Inherited old wires, the parent round's permanent resources, and
the new read-only copies occupy three disjoint parts of the chart. -/
abbrev SuccessorOldOrigin (s : RoundState) (rows : List (Poly (Pos s.chain))) :=
  s.old.Wire ⊕ (Res s.chain ⊕ Elim.roCopies (factorChildChain rows))

section Geometry

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
  (h : List.Forall₂ List.Perm bs (symBanks s.chain))
  (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
  (old : s.chain.Register → ℕ) (inj : Function.Injective old)

def successorOriginChart (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows)))) :
    SuccessorOldOrigin s rows ≃ Fin (CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain rows))) :=
  (Equiv.sumAssoc s.old.Wire (Res s.chain) (Elim.roCopies (factorChildChain rows))).symm.trans
    ((Equiv.sumCongr (extractionAmbient s h rows order old inj) copies).trans finSumFinEquiv)

/-- Classify a successor wire using the same chart as its raw physical
merge and elimination programs. -/
def successorOldOrigins (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows)))) :
    (Elim.elimEmitter.advance (factorChildState s rows)).old.Wire ≃ SuccessorOldOrigin s rows :=
  (successorLayout (factorMiddleLayout s h rows order old inj) copies).trans
    (successorOriginChart s h rows order old inj copies).symm

theorem successorOldOrigins_chart (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    (w : (Elim.elimEmitter.advance (factorChildState s rows)).old.Wire) :
    successorOriginChart s h rows order old inj copies (successorOldOrigins s h rows order old inj copies w) =
      successorLayout (factorMiddleLayout s h rows order old inj) copies w := by
  simp only [successorOldOrigins,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem successorOldOrigins_copy (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    (r : Elim.roCopies (factorChildChain rows)) :
    successorOldOrigins s h rows order old inj copies (.inl ⟨.inr r,Elim.inr_mem_wires r⟩) =
      .inr (.inr r) := by
  apply (successorOriginChart s h rows order old inj copies).injective
  apply Fin.ext
  rw [successorOldOrigins_chart,factorSuccessor_active_copy]
  rfl

def successorOriginRecord (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows)))) :
    SuccessorOldOrigin s rows → ℕ
  | .inl w => Nat.pair 0 ((retainedLayout s.chain s.spectators (Fintype.equivFin _)) w).val
  | .inr (.inl r) => Nat.pair 1 (extractionFreshNumbering h rows order old inj r).val
  | .inr (.inr r) => Nat.pair 2 (copies r).val

end Geometry

def successorOriginCode (oldWidth parentWidth physical : ℕ) : ℕ :=
  if physical < oldWidth then Nat.pair 0 physical
  else if physical < parentWidth then Nat.pair 1 (physical-oldWidth)
  else Nat.pair 2 (physical-parentWidth)

theorem successorOriginCode_chart (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    (origin : SuccessorOldOrigin s rows) :
    successorOriginCode ((activeNames s.chain).length + Fintype.card s.spectators.Wire)
      (CanonicalMergeOldWidth s) (successorOriginChart s h rows order old inj copies origin).val =
      successorOriginRecord s h rows order old inj copies origin := by
  let o := (activeNames s.chain).length + Fintype.card s.spectators.Wire
  let f := Fintype.card (Res s.chain)
  rcases origin with w | (r | r)
  · let i := retainedLayout s.chain s.spectators (Fintype.equivFin _) w
    change successorOriginCode o (o+f) i.val = Nat.pair 0 i.val
    rw [successorOriginCode,ite_eq_left i.isLt]
  · let i := extractionFreshNumbering h rows order old inj r
    change successorOriginCode o (o+f) (o+i.val) = Nat.pair 1 i.val
    rw [successorOriginCode,ite_eq_right (by omega),ite_eq_left (Nat.add_lt_add_left i.isLt _),
      Nat.add_sub_cancel_left]
  · let i := copies r
    change successorOriginCode o (o+f) (o+f+i.val) = Nat.pair 2 i.val
    rw [successorOriginCode,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-- The value is obtained by rereading the parent tape. The first field
is a tag, and the second is the rank in the chosen origin interval. -/
@[no_expose] def successorOriginQuery (bound k : ℕ) (oldWidth rank : Query) : Query :=
  let old := .reindex oldWidth (smallQuery 0)
  let parent := successorParentWidth bound oldWidth
  let pos := successorActivePosition bound k oldWidth rank
  chooseQuery (lessQuery pos old) (pairQuery (smallQuery 0) pos)
    (chooseQuery (lessQuery pos parent)
      (pairQuery (smallQuery 1) (.arithAt .sub pos old))
      (pairQuery (smallQuery 2) (.arithAt .sub pos parent)))

theorem successorOriginQuery_code (bound k : ℕ) (oldWidth rank : Query) (t : Input) (i : ℕ) :
    (successorOriginQuery bound k oldWidth rank).eval t i =
      successorOriginCode (oldWidth.eval t 0) ((successorParentWidth bound oldWidth).eval t i)
        ((successorActivePosition bound k oldWidth rank).eval t i) := by
  let old := Query.reindex oldWidth (smallQuery 0)
  let parent := successorParentWidth bound oldWidth
  let pos := successorActivePosition bound k oldWidth rank
  have ho : old.eval t i = oldWidth.eval t 0 := by
    change oldWidth.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  rw [successorOriginQuery,successorOriginCode,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
    lessQuery_eval,ho]
  by_cases a : pos.eval t i < oldWidth.eval t 0
  · rw [ite_eq_left a,show (decide (pos.eval t i < oldWidth.eval t 0)).toNat = 1 by simp [a],ite_eq_left rfl,
      pairQuery_eval,smallQuery_eval]
  · rw [ite_eq_right a,show (decide (pos.eval t i < oldWidth.eval t 0)).toNat = 0 by simp [a],
      ite_eq_right (by decide : (0 : ℕ) ≠ 1),
      chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
    by_cases b : pos.eval t i < parent.eval t i
    · rw [ite_eq_left b,show (decide (pos.eval t i < parent.eval t i)).toNat = 1 by simp [b],ite_eq_left rfl,
        pairQuery_eval,smallQuery_eval]
      change Nat.pair 1 (pos.eval t i-old.eval t i) = _
      rw [ho]
    · rw [ite_eq_right b,show (decide (pos.eval t i < parent.eval t i)).toNat = 0 by simp [b],
        ite_eq_right (by decide : (0 : ℕ) ≠ 1),pairQuery_eval,smallQuery_eval]
      rfl

theorem successorOriginQuery_eval (bound k : ℕ) (oldWidth rank : Query) (a : PreparationOperand bound oldWidth)
    {bs : List (Poly (Merge.Sym a.state.chain))} (h : List.Forall₂ List.Perm bs (symBanks a.state.chain))
    (symbolic : (rawMergedBanks bound).output a.tape =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun w : a.state.chain.Register => a.name w.val))))))
    (i : ℕ) (room : i < (a.tape.length+2)^k)
    (w : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).Register)
    (key : rank.eval a.tape i = (activeDepthLayout _ w).val) :
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let old := fun w : a.state.chain.Register => a.name w.val
    let oldInj := a.injectiveName.comp Subtype.val_injective
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    (successorOriginQuery bound k oldWidth rank).eval a.tape i =
      successorOriginRecord a.state h rows order old oldInj copies
        (successorOldOrigins a.state h rows order old oldInj copies (.inl w)) := by
  intro rows order old oldInj copies
  let s := a.state
  let t := a.tape
  have width : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire :=
    a.widthExact
  have oldBank : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have fresh : (rawExteriorFreshWidth bound).eval t 0 = Fintype.card (Res s.chain) :=
    rawExteriorFreshWidth_eval bound s.chain a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree h oldBank
  have parentWidth (p : ℕ) : (successorParentWidth bound oldWidth).eval t p = CanonicalMergeOldWidth s := by
    rw [successorParentWidth_eval,width,fresh]
  have positionValue : (successorActivePosition bound k oldWidth rank).eval t i =
      (successorLayout (a := factorChildState s rows) (factorMiddleLayout s h rows order old oldInj)
        copies (.inl w)).val :=
    successorActivePosition_eval bound k oldWidth rank s a.name a.injectiveName a.cuts h symbolic a.widthExact
      parentWidth i room w key
  rw [successorOriginQuery_code,width,parentWidth,
    positionValue,← successorOldOrigins_chart]
  exact successorOriginCode_chart _ _ _ _ _ _ _ _

@[no_expose] def successorOriginTape (bound : ℕ) (oldWidth : Query) : Transducer :=
  let count := successorTerminalActiveWidth bound
  let k := count.outputDegree
  indexedRecordList count (indexedUnaryValue k (successorOriginQuery bound k oldWidth (positionQuery k)))

theorem successorOriginTape_output (bound : ℕ) (oldWidth : Query) (a : PreparationOperand bound oldWidth)
    {bs : List (Poly (Merge.Sym a.state.chain))} (h : List.Forall₂ List.Perm bs (symBanks a.state.chain))
    (symbolic : (rawMergedBanks bound).output a.tape =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun w : a.state.chain.Register => a.name w.val)))))) :
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let old := fun w : a.state.chain.Register => a.name w.val
    let oldInj := a.injectiveName.comp Subtype.val_injective
    let d := factorChildChain rows
    let c := Elim.elimChain d
    let copies := eliminationPostCopyNumbering d (factorPositionCode old) (factorPositionCode_injective old oldInj)
    let records := (List.finRange (activeNames c).length).map fun i =>
      successorOriginRecord a.state h rows order old oldInj copies
        (successorOldOrigins a.state h rows order old oldInj copies (.inl ((activeDepthLayout c).symm i)))
    (successorOriginTape bound oldWidth).output a.tape = nameTape records := by
  intro rows order old oldInj d c copies records
  let t := a.tape
  let count := successorTerminalActiveWidth bound
  let k := count.outputDegree
  let rank := positionQuery k
  let value := successorOriginQuery bound k oldWidth rank
  let w := (activeNames c).length
  obtain ⟨compact,_,_,_,_,compactInj,_⟩ :=
    rawCompactMergeSuccessor_output bound a.state a.name a.injectiveName a.cuts h symbolic
  have size : count.eval t 0 = w := by
    rw [successorTerminalActiveWidth_eval,show (rawCompactMergeSuccessor bound).output t = _ from compact]
    exact exteriorOldCount_eval c _ compactInj _
  have fit (i : Fin w) : i.val < (t.length+2)^k := i.isLt.trans (size ▸ count.eval_lt t 0)
  have vals : (List.finRange w).map Fin.val = List.range w := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  change (indexedRecordList count (indexedUnaryValue k value)).output t = _
  rw [indexedRecordList_output,size,← vals,List.flatMap_map]
  change Input.ofList (putNat w ++ _) = Input.ofList (putNat records.length ++ records.flatMap putNat)
  rw [show records.length = w by simp [records,w],show records.flatMap putNat = _ from List.flatMap_map ..]
  congr 2
  apply List.flatMap_congr
  intro i _
  let r := (activeDepthLayout c).symm i
  have key : rank.eval t i.val = (activeDepthLayout c r).val := by
    rw [positionQuery_eval _ _ _ (fit i),Equiv.apply_symm_apply]
  rw [indexedUnaryValue_output _ _ _ _ (fit i),Input.toList_ofList,
    successorOriginQuery_eval bound k oldWidth rank a h symbolic i.val (fit i) r key]

/-- Fixed code on the original ordinary encoding. The table contains one
tagged origin per successor active rank, including empty tables. -/
@[no_expose] def ordinaryFirstSuccessorOrigins : Transducer :=
  (successorOriginTape 12 exteriorOldCount).comp ordinaryBodyOperand

theorem ordinaryFirstSuccessorOrigins_workspace :
    ∃ B, ∀ N, ordinaryFirstSuccessorOrigins.workspaceBits N ≤ B*Nat.clog 2 (N+2) :=
  ⟨_,ordinaryFirstSuccessorOrigins.workspaceBits_le⟩

/-- In the first successor the query runs on the original source. Its
decoded origin table and the actual round-one preparation share the
same witness for the emitted parent bank order. -/
theorem ordinaryFirstSuccessorOrigins_output {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (two : 1 < k) :
    let a := ordinaryPreparationSet p ord k ⟨0,by omega⟩
    let b := ordinaryPreparationSet p ord k ⟨1,two⟩
    let root := Input.ofList (encode p).bits
    ∃ (bs : List (Poly (Merge.Sym a.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks a.state.chain)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let old := fun w : a.state.chain.Register => a.name w.val
      let oldInj := a.injectiveName.comp Subtype.val_injective
      let d := factorChildChain rows
      let c := Elim.elimChain d
      let copies := eliminationPostCopyNumbering d (factorPositionCode old) (factorPositionCode_injective old oldInj)
      b.state.chain = c ∧
      (rawMergedBanks 12).output a.tape =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      ordinaryFirstSuccessorOrigins.output root =
        nameTape ((List.finRange (activeNames c).length).map fun i =>
          successorOriginRecord a.state h rows order old oldInj copies
            (successorOldOrigins a.state h rows order old oldInj copies (.inl ((activeDepthLayout c).symm i)))) := by
  intro a b root
  let seed := ordinaryCompactSeed p ord
  have zero : a = compactPreparationOperand seed := by
    change compactPreparationOperand (compactMergeRun seed 0) = _
    rw [compactMergeRun_zero]
  let stepSpec := fun x : CompactMergeOperand =>
    ∃ (bs : List (Poly (Merge.Sym x.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks x.state.chain)),
      (rawMergedBanks 12).output x.tape =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun w : x.state.chain.Register => x.name w.val))))) ∧
      (compactMergeRun seed 1).state = Elim.elimEmitter.advance (factorChildState x.state (factorExpandedBanks h))
  have fromSeed : stepSpec (compactMergeRun seed 0) := compactMergeRun_succ_source seed 0
  rw [compactMergeRun_zero] at fromSeed
  have emitted : ordinaryBodyOperand.output root = a.tape := ordinaryCompactRoundEmitter_output p ord 0
  rw [zero] at emitted ⊢
  obtain ⟨bs,h,symbolic,state⟩ := fromSeed
  refine ⟨bs,h,congrArg RoundState.chain state,symbolic,?_⟩
  rw [ordinaryFirstSuccessorOrigins,Transducer.comp_output,emitted]
  exact successorOriginTape_output 12 exteriorOldCount (compactPreparationOperand seed) h symbolic

end

end DepthReduction.Uniform.TerminalMergeReceiver
