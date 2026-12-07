module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminal
public import DepthReduction.Uniform.TerminalMergeSuccessorAddress
public import DepthReduction.Uniform.TerminalMergeChildCopyAddress

/-! # Route an emitted terminal successor onto the actual parent layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain SerializedCircuitRoute PairingQueries
  ShorWideStream TerminalMergeChildElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The old ambient width of the parent is unaffected by the successor. -/
@[no_expose] def successorParentWidth (bound : ℕ) (oldWidth : Query) : Query :=
  .reindex (.addLengths oldWidth (rawExteriorFreshWidth bound)) (smallQuery 0)

/-- The additional interval for read-only elimination of the child. -/
@[no_expose] def successorFramedWidth (bound : ℕ) (oldWidth : Query) : Query :=
  .addLengths (successorParentWidth bound oldWidth) (eliminationCopyCount (rawFirstMergeSuccessor bound))

@[no_expose] def successorTerminalActiveWidth (bound : ℕ) : Query :=
  .reindex (queryThrough exteriorOldCount (rawCompactMergeSuccessor bound)) (smallQuery 0)

theorem successorParentWidth_eval (bound : ℕ) (oldWidth : Query) (t : Input) (i : ℕ) :
    (successorParentWidth bound oldWidth).eval t i =
      oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 := by
  rw [successorParentWidth,Query.eval,smallQuery_eval]
  rfl

theorem successorFramedWidth_eval (bound : ℕ) (oldWidth : Query) (t : Input) (i : ℕ) :
    (successorFramedWidth bound oldWidth).eval t i = (successorParentWidth bound oldWidth).eval t 0 +
      (eliminationCopyCount (rawFirstMergeSuccessor bound)).eval t 0 := by
  rw [successorFramedWidth]
  rfl

theorem successorTerminalActiveWidth_eval (bound : ℕ) (t : Input) (i : ℕ) :
    (successorTerminalActiveWidth bound).eval t i =
      exteriorOldCount.eval ((rawCompactMergeSuccessor bound).output t) 0 := by
  rw [successorTerminalActiveWidth,Query.eval,smallQuery_eval]
  rfl

/-- The nonactive portion of the terminal child circuit is its private
compiler workspace, placed strictly after the elimination copies. -/
@[no_expose] def successorTerminalWidth (bound : ℕ) (oldWidth : Query) : Query :=
  let logical := successorTerminalActiveWidth bound
  let compiled := declaredCircuitWidth (rawSuccessorTerminal bound)
  .addLengths (successorFramedWidth bound oldWidth) (.arithAt .sub compiled logical)

/-- Recover the physical coordinate of an active eliminated name, selecting
its live parent address or its ranked eliminated-copy address. -/
@[no_expose] def successorActivePosition (bound k : ℕ) (oldWidth rank : Query) : Query :=
  let desc := rawSuccessorDescriptor bound k rank
  let original := eqQuery (firstAt desc) (smallQuery 0)
  let copy := eliminationCopyAddress k (rawFirstMergeSuccessor bound) (successorParentWidth bound oldWidth) desc
  chooseQuery original (rawSuccessorOldPosition bound k oldWidth rank) copy

/-- Remap only valid local ordinals. Nonwire fields from the serializer's
lookup fall outside this interval and are independently preserved. -/
@[no_expose] def successorTerminalPort (bound : ℕ) (oldWidth : Query) (q : Query) : Query :=
  let logical := successorTerminalActiveWidth bound
  let compiled := declaredCircuitWidth (rawSuccessorTerminal bound)
  let k := q.outputDegree
  let active := .reindex (successorActivePosition bound k oldWidth (positionQuery k)) q
  let privatePort := Query.arithAt .add (successorFramedWidth bound oldWidth) (.arithAt .sub q logical)
  chooseQuery (lessQuery q compiled) (chooseQuery (lessQuery q logical) active privatePort) (smallQuery 0)

/-- The physical compiler for the terminal child on the parent operand. -/
@[no_expose] def rawPlacedSuccessorTerminal (bound : ℕ) (oldWidth : Query) : Transducer :=
  routeCircuit (rawSuccessorTerminal bound) (successorTerminalWidth bound oldWidth)
    (successorTerminalPort bound oldWidth)

theorem successorActivePosition_eval (bound k : ℕ) (oldWidth rank : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (parentWidth : ∀ i, (successorParentWidth bound oldWidth).eval (mergeTape cuts (encodedBanks s.chain name)) i =
      CanonicalMergeOldWidth s)
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (a : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).Register)
    (key : rank.eval (mergeTape cuts (encodedBanks s.chain name)) i = (activeDepthLayout _ a).val) :
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let prev := factorChildState s rows
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let e := factorMiddleLayout s h rows order old oldInj
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    (successorActivePosition bound k oldWidth rank).eval (mergeTape cuts (encodedBanks s.chain name)) i =
      (successorLayout (a := prev) e copies (.inl a)).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let d := factorChildChain rows
  let source := factorPositionCode old
  let sourceInj := factorPositionCode_injective old oldInj
  let e := factorMiddleLayout s h rows order old oldInj
  let copies := eliminationPostCopyNumbering d source sourceInj
  let desc := rawSuccessorDescriptor bound k rank
  let test := eqQuery (firstAt desc) (smallQuery 0)
  have exactName : desc.eval t i = eliminatedName source a.val :=
    rawSuccessorDescriptor_eval bound k rank s name inj cuts h symbolic i room a key
  have testEval : test.eval t i = (decide ((Nat.unpair (eliminatedName source a.val)).1 = 0)).toNat := by
    rw [eqQuery_eval,firstAt_eval,exactName,smallQuery_eval]
  change (chooseQuery test (rawSuccessorOldPosition bound k oldWidth rank)
    (eliminationCopyAddress k (rawFirstMergeSuccessor bound) (successorParentWidth bound oldWidth) desc)).eval t i =
    (successorLayout (a := factorChildState s rows) e copies (.inl a)).val
  rw [chooseQuery_eval _ _ _ _ _ (by rw [testEval]; exact Bool.toNat_le _),testEval]
  rcases a with ⟨w | r,live⟩
  · simp only [eliminatedName,Nat.unpair_pair,decide_true,Bool.toNat_true,ite_true]
    rw [rawSuccessorOldPosition_eval bound k oldWidth rank s name inj cuts h symbolic width
      i room ⟨.inl w,live⟩ key w rfl]
    exact (factorSuccessor_active_old s h rows order old oldInj copies w live).symm
  · simp only [eliminatedName,Nat.unpair_pair,one_ne_zero,decide_false,Bool.toNat_false,zero_ne_one,ite_false]
    obtain ⟨post,_,_,_,_⟩ := rawFirstMergeSuccessor_output bound s name inj cuts h symbolic
    have postEq : (rawFirstMergeSuccessor bound).output t =
        mergeTape (encodedCuts (Elim.elimChain d) (eliminatedName source)) (rewrittenBanks d source) := post
    have copyKey : desc.eval t i = eliminationCopyKey source r := exactName
    rw [eliminationCopyAddress_eval k _ _ _ t i room d source sourceInj (factorChildChain_IsHD h rows order) postEq r copyKey,
      parentWidth,postEq,← eliminationPostCopyNumbering_val d source sourceInj]
    exact (factorSuccessor_active_copy s h rows order old oldInj copies r live).symm

/-- The physically relocated terminal child is clean on the entire
post-elimination successor register, including arbitrary spectators. -/
theorem rawPlacedSuccessorTerminal_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (base : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let a := factorChildState s rows
    let b := Elim.elimEmitter.advance a
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let e := factorMiddleLayout s h rows order old oldInj
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain rows))
    let chart := successorLayout (a := a) e copies
    ∃ (d : ℕ) (P : Program (Fin (m+d))),
      read ((rawPlacedSuccessorTerminal bound oldWidth).output t).toList = some ⟨m+d,P⟩ ∧
      depth P ≤ 4*bankDepthBound ∧
      ∀ ψ : Ket b.old.Wire,
        let room := Nat.le_add_right m d
        run P (cleanPrefix room (relabel chart ψ)) = cleanPrefix room (relabel chart (execute b.steps ψ)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let a := factorChildState s rows
  let b := Elim.elimEmitter.advance a
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old oldInj
  let pre := factorChildChain rows
  let source := factorPositionCode old
  let sourceInj := factorPositionCode_injective old oldInj
  let copies := eliminationPostCopyNumbering pre source sourceInj
  let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies pre)
  let chart := successorLayout (a := a) e copies
  let c := Elim.elimChain pre
  let n := (activeNames c).length
  obtain ⟨d,P,bytes,decoded,dep,act⟩ := rawSuccessorTerminal_exact bound s name inj cuts h symbolic base
  let physical : Fin (n+d) ↪ Fin (m+d) := activeChildPlacement b chart d
  let D := P.map (Layer.rename physical)
  let W := m+d
  let addr (j : ℕ) : ℕ := if fit : j < n+d then (physical ⟨j,fit⟩).val else 0
  have oldBank : (rawExteriorBanks bound).output t = nestedNameTape (encodedBanks pre source) := by
    rw [rawExteriorBanks,Transducer.comp_output,show (rawMergedBanks bound).output t = _ from symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have parentWidth (i : ℕ) : (successorParentWidth bound oldWidth).eval t i = CanonicalMergeOldWidth s := by
    rw [successorParentWidth,Query.eval,smallQuery_eval]
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [width,rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h oldBank]
  obtain ⟨post,_,_,_,_⟩ := rawFirstMergeSuccessor_output bound s name inj cuts h symbolic
  have postEq : (rawFirstMergeSuccessor bound).output t =
      mergeTape (encodedCuts (Elim.elimChain pre) (eliminatedName source)) (rewrittenBanks pre source) := post
  have count := eliminationCopyCount_eval (rawFirstMergeSuccessor bound) t pre source sourceInj
    (factorChildChain_IsHD h rows order) postEq
  have framed (i : ℕ) : (successorFramedWidth bound oldWidth).eval t i = m := by
    change (successorParentWidth bound oldWidth).eval t 0 + (eliminationCopyCount (rawFirstMergeSuccessor bound)).eval t 0 = _
    rw [parentWidth,count]
  obtain ⟨compact,_,_,_,_,compactInj,_⟩ := rawCompactMergeSuccessor_output bound s name inj cuts h symbolic
  have logical (i : ℕ) : (successorTerminalActiveWidth bound).eval t i = n := by
    rw [successorTerminalActiveWidth,Query.eval,smallQuery_eval]
    change exteriorOldCount.eval ((rawCompactMergeSuccessor bound).output t) 0 = _
    rw [show (rawCompactMergeSuccessor bound).output t = _ from compact]
    exact exteriorOldCount_eval c _ compactInj _
  have compiled (i : ℕ) : (declaredCircuitWidth (rawSuccessorTerminal bound)).eval t i = n+d :=
    declaredCircuitWidth_eval _ _ P decoded i
  have total (i : ℕ) : (successorTerminalWidth bound oldWidth).eval t i = W := by
    change (successorFramedWidth bound oldWidth).eval t 0 +
      ((declaredCircuitWidth (rawSuccessorTerminal bound)).eval t 0 - (successorTerminalActiveWidth bound).eval t 0) = _
    rw [framed,compiled,logical,Nat.add_sub_cancel_left]
  have perm (q : Query) (i : ℕ) : (successorTerminalPort bound oldWidth q).eval t i = addr (q.eval t i) := by
    let j := q.eval t i
    rw [successorTerminalPort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,compiled]
    by_cases valid : j < n+d
    · rw [show (decide (q.eval t i < n+d)).toNat = 1 by simp [j,valid],ite_eq_left rfl]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,logical]
      rw [show addr j = (physical ⟨j,valid⟩).val by simp only [addr,dite_eq_left valid]]
      by_cases active : j < n
      · rw [show (decide (q.eval t i < n)).toNat = 1 by simp [j,active],ite_eq_left rfl]
        let r : c.Register := (activeDepthLayout c).symm ⟨j,active⟩
        have rank : (activeDepthLayout c r).val = j := by simp [r]
        have pos : (positionQuery q.outputDegree).eval t j = (activeDepthLayout c r).val := by
          rw [positionQuery_eval _ _ _ (q.eval_lt t i),rank]
        change (successorActivePosition bound q.outputDegree oldWidth (positionQuery q.outputDegree)).eval t j = _
        rw [successorActivePosition_eval bound q.outputDegree oldWidth _ s name inj cuts h symbolic width parentWidth
          j (q.eval_lt t i) r pos]
        have split : (⟨j,valid⟩ : Fin (n+d)) = finSumFinEquiv (.inl (⟨j,active⟩ : Fin n)) := Fin.ext rfl
        rw [split]
        exact (activeChildPlacement_active b chart d ⟨j,active⟩).symm
      · rw [show (decide (q.eval t i < n)).toNat = 0 by simp [j,active],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
        let δ : Fin d := ⟨j-n,by omega⟩
        have split : (⟨j,valid⟩ : Fin (n+d)) = finSumFinEquiv (.inr δ) :=
          Fin.ext (by change j = n+(j-n); omega)
        rw [split]
        change (successorFramedWidth bound oldWidth).eval t i + (j-(successorTerminalActiveWidth bound).eval t i) = _
        rw [framed,logical]
        exact (activeChildPlacement_work b chart d δ).symm
    · rw [show (decide (q.eval t i < n+d)).toNat = 0 by simp [j,valid],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      rw [smallQuery_eval,show addr j = 0 by simp only [addr,dite_eq_right valid]]
  have boundAddr (j : ℕ) (_ : j < (encode P).bits.length) : addr j ≤ W := by
    unfold addr
    split
    · exact (physical _).isLt.le
    · exact Nat.zero_le _
  have agree (j : Fin (n+d)) : addr j.val = (physical j).val := by
    simp only [addr,dite_eq_left j.isLt]
  refine ⟨d,D,?_,?_,?_⟩
  · exact routeCircuit_read _ _ _ t (encode P) W addr P physical bytes total perm boundAddr agree (decode_encode P)
  · simpa only [D,depth,List.length_map] using dep
  · exact activeChildPlacement_clean b chart P act

end

end DepthReduction.Uniform.TerminalMergeReceiver
