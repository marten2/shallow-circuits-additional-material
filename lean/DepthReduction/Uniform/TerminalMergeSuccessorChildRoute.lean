module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalRoute
public import DepthReduction.Uniform.TerminalMergeSuccessorActiveRecords

/-! # Route a transcript-retaining successor onto the actual parent layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain SerializedCircuitRoute PairingQueries
  ShorWideStream TerminalMergeChildElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Run a child compiler on the derived compact successor and stream its
gates back to the raw parent's physical coordinates. -/
def successorChildSource (bound : ℕ) (child : Transducer) : Transducer :=
  child.comp (rawCompactMergeSuccessor bound)

theorem successorChildSource_output (bound : ℕ) (child : Transducer) (t : Input) :
    (successorChildSource bound child).output t = child.output ((rawCompactMergeSuccessor bound).output t) :=
  Transducer.comp_output _ _ _

@[no_expose] def successorChildWidth (bound : ℕ) (oldWidth : Query) (child : Transducer) : Query :=
  .addLengths (successorFramedWidth bound oldWidth) (.arithAt .sub
    (declaredCircuitWidth (successorChildSource bound child)) (successorTerminalActiveWidth bound))

/-- The gate-address map treats private and transcript wires alike. They
are distinct consecutive regions in the typed clean-boundary proof. -/
@[no_expose] def successorChildPort (bound : ℕ) (oldWidth : Query) (child : Transducer) (q : Query) : Query :=
  let logical := successorTerminalActiveWidth bound
  let compiled := declaredCircuitWidth (successorChildSource bound child)
  let k := q.outputDegree
  let active := .reindex (successorActivePosition bound k oldWidth (positionQuery k)) q
  let other := Query.arithAt .add (successorFramedWidth bound oldWidth) (.arithAt .sub q logical)
  chooseQuery (lessQuery q compiled) (chooseQuery (lessQuery q logical) active other) (smallQuery 0)

@[no_expose] def rawPlacedSuccessorChild (bound : ℕ) (oldWidth : Query) (child : Transducer) : Transducer :=
  routeCircuit (successorChildSource bound child) (successorChildWidth bound oldWidth child)
    (successorChildPort bound oldWidth child)

/-- Expose the exact emitted bytes, preserving the child’s original
fanout-target order through the source-derived relocation. -/
theorem rawPlacedSuccessorChild_coded (bound : ℕ) (oldWidth : Query) (child : Transducer) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {d r : ℕ} (p : Program (Fin (((activeNames (Elim.elimChain
      (factorChildChain (factorExpandedBanks h)))).length+d)+r)))
    (decoded : read ((successorChildSource bound child).output
      (mergeTape cuts (encodedBanks s.chain name))).toList =
        some ⟨_,p⟩) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let a := factorChildState s rows
    let b := Elim.elimEmitter.advance a
    let old := fun w : s.chain.Register => name w.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let e := factorMiddleLayout s h rows order old oldInj
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain rows))
    let chart := successorLayout (a := a) e copies
    let physical := activeChildPlacementRecords b chart d r
    let addr := fun j : ℕ => if fit : j < (activeNames (Elim.elimChain (factorChildChain rows))).length+d+r
      then (physical ⟨j,fit⟩).val else 0
    ∃ c : CircuitCode,
      (successorChildSource bound child).output t = Input.ofList c.bits ∧
      c.width = (activeNames (Elim.elimChain (factorChildChain rows))).length+d+r ∧
      (rawPlacedSuccessorChild bound oldWidth child).output t =
        Input.ofList (⟨(m+d)+r,c.clocks.map (List.map (GateCode.mapWires addr))⟩ : CircuitCode).bits := by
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
  obtain ⟨clocks,bytes,codeDec⟩ := decodedWidthSource (successorChildSource bound child) t p decoded
  let physical : Fin ((n+d)+r) ↪ Fin ((m+d)+r) := activeChildPlacementRecords b chart d r
  let code : CircuitCode := ⟨(n+d)+r,clocks⟩
  let W := (m+d)+r
  let addr (j : ℕ) : ℕ := if fit : j < (n+d)+r then (physical ⟨j,fit⟩).val else 0
  have oldBank : (rawExteriorBanks bound).output t = nestedNameTape (encodedBanks pre source) := by
    rw [rawExteriorBanks,Transducer.comp_output,show (rawMergedBanks bound).output t = _ from symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have parentWidth (i : ℕ) : (successorParentWidth bound oldWidth).eval t i = CanonicalMergeOldWidth s := by
    rw [successorParentWidth_eval,width,rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h oldBank]
  obtain ⟨post,_,_,_,_⟩ := rawFirstMergeSuccessor_output bound s name inj cuts h symbolic
  have postEq : (rawFirstMergeSuccessor bound).output t =
      mergeTape (encodedCuts (Elim.elimChain pre) (eliminatedName source)) (rewrittenBanks pre source) := post
  have count := eliminationCopyCount_eval (rawFirstMergeSuccessor bound) t pre source sourceInj
    (factorChildChain_IsHD h rows order) postEq
  have framed (i : ℕ) : (successorFramedWidth bound oldWidth).eval t i = m := by
    rw [successorFramedWidth_eval,parentWidth,count]
  obtain ⟨compact,_,_,_,_,compactInj,_⟩ := rawCompactMergeSuccessor_output bound s name inj cuts h symbolic
  have logical (i : ℕ) : (successorTerminalActiveWidth bound).eval t i = n := by
    rw [successorTerminalActiveWidth_eval,show (rawCompactMergeSuccessor bound).output t = _ from compact]
    exact exteriorOldCount_eval c _ compactInj _
  have compiled (i : ℕ) : (declaredCircuitWidth (successorChildSource bound child)).eval t i = (n+d)+r :=
    declaredCircuitWidth_eval _ _ p decoded i
  have total (i : ℕ) : (successorChildWidth bound oldWidth child).eval t i = W := by
    change (successorFramedWidth bound oldWidth).eval t 0 +
      ((declaredCircuitWidth (successorChildSource bound child)).eval t 0 - (successorTerminalActiveWidth bound).eval t 0) = _
    rw [framed,compiled,logical]
    dsimp [W]
    omega
  have perm (q : Query) (i : ℕ) : (successorChildPort bound oldWidth child q).eval t i = addr (q.eval t i) := by
    let j := q.eval t i
    rw [successorChildPort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,compiled]
    by_cases valid : j < (n+d)+r
    · rw [show (decide (q.eval t i < (n+d)+r)).toNat = 1 by simp [j,valid],ite_eq_left rfl]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,logical]
      rw [show addr j = (physical ⟨j,valid⟩).val by simp only [addr,dite_eq_left valid]]
      change _ = (activeChildPlacementRecords b chart d r ⟨j,valid⟩).val
      rw [activeChildPlacementRecords_value]
      change _ = if h : j < n then (chart (.inl ((activeDepthLayout c).symm ⟨j,h⟩))).val else m+(j-n)
      by_cases active : j < n
      · rw [show (decide (q.eval t i < n)).toNat = 1 by simp [j,active],ite_eq_left rfl]
        rw [dite_eq_left active]
        let u : c.Register := (activeDepthLayout c).symm ⟨j,active⟩
        have rank : (activeDepthLayout c u).val = j := by simp [u]
        have pos : (positionQuery q.outputDegree).eval t j = (activeDepthLayout c u).val := by
          rw [positionQuery_eval _ _ _ (q.eval_lt t i),rank]
        change (successorActivePosition bound q.outputDegree oldWidth (positionQuery q.outputDegree)).eval t j = _
        rw [successorActivePosition_eval bound q.outputDegree oldWidth _ s name inj cuts h symbolic width parentWidth
          j (q.eval_lt t i) u pos]
      · rw [show (decide (q.eval t i < n)).toNat = 0 by simp [j,active],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
        rw [dite_eq_right active]
        change (successorFramedWidth bound oldWidth).eval t i + (j-(successorTerminalActiveWidth bound).eval t i) = _
        rw [framed,logical]
    · rw [show (decide (q.eval t i < (n+d)+r)).toNat = 0 by simp [j,valid],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      rw [smallQuery_eval,show addr j = 0 by simp only [addr,dite_eq_right valid]]
  have boundAddr (j : ℕ) (_ : j < code.bits.length) : addr j ≤ W := by
    unfold addr
    split
    · exact (physical _).isLt.le
    · exact Nat.zero_le _
  exact ⟨code,bytes,rfl,routeCircuit_output _ _ _ t code W addr bytes total perm boundAddr⟩

/-- A physically routed child has the same clocks with numbered wires. The
child compiler receives the checked compact operand derived from the source;
there is no supplied address table for either active or auxiliary wires. -/
theorem rawPlacedSuccessorChild_read (bound : ℕ) (oldWidth : Query) (child : Transducer) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {d r : ℕ} (p : Program (Fin (((activeNames (Elim.elimChain
      (factorChildChain (factorExpandedBanks h)))).length+d)+r)))
    (decoded : read ((successorChildSource bound child).output
      (mergeTape cuts (encodedBanks s.chain name))).toList =
        some ⟨_,p⟩) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let a := factorChildState s rows
    let b := Elim.elimEmitter.advance a
    let old := fun w : s.chain.Register => name w.val
    have oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let e := factorMiddleLayout s h rows order old oldInj
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain rows))
    let chart := successorLayout (a := a) e copies
    read ((rawPlacedSuccessorChild bound oldWidth child).output t).toList =
      some ⟨(m+d)+r,p.map (Layer.rename (activeChildPlacementRecords b chart d r))⟩ := by
  obtain ⟨code,bytes,codeWidth,placed⟩ := rawPlacedSuccessorChild_coded bound oldWidth child s name inj cuts table hd hro degree h symbolic width p decoded
  let t := mergeTape cuts (encodedBanks s.chain name)
  let a := factorChildState s (factorExpandedBanks h)
  let b := Elim.elimEmitter.advance a
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e := factorMiddleLayout s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
  let copies := eliminationPostCopyNumbering (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
    (factorPositionCode_injective old oldInj)
  let chart := successorLayout (a := a) e copies
  let n := (activeNames (Elim.elimChain (factorChildChain (factorExpandedBanks h)))).length+d+r
  let W := (CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain (factorExpandedBanks h)))+d)+r
  let physical : Fin n ↪ Fin W := activeChildPlacementRecords b chart d r
  let addr := fun j : ℕ => if fit : j < n then (physical ⟨j,fit⟩).val else 0
  rcases code with ⟨w,clocks⟩
  change w = n at codeWidth
  subst w
  have sourceDec : (⟨n,clocks⟩ : CircuitCode).decode = some p := by
    change read ((successorChildSource bound child).output t).toList = some ⟨n,p⟩ at decoded
    rw [bytes,Input.toList_ofList,read_bits] at decoded
    cases hc : (⟨n,clocks⟩ : CircuitCode).decode with
    | none => simp [hc] at decoded
    | some q =>
      simp only [hc,Option.map_some,Option.some.injEq,Sigma.mk.injEq,heq_eq_eq] at decoded
      exact congrArg some decoded.2
  have moved := ShorIntervalSource.clocks_decode_rename physical addr
    (fun j => by simp only [addr,dite_eq_left j.isLt]) clocks p sourceDec
  change read ((rawPlacedSuccessorChild bound oldWidth child).output t).toList = some ⟨W,p.map (Layer.rename physical)⟩
  rw [placed,Input.toList_ofList,read_bits]
  change (List.mapM (decodeClock W) (clocks.map (List.map (GateCode.mapWires addr)))).map (@Sigma.mk ℕ (fun w => Program (Fin w)) W) = _
  rw [moved]
  rfl

theorem rawPlacedSuccessorChild_workspace (bound : ℕ) (oldWidth : Query) (child : Transducer) :
    ∃ C, ∀ n, (rawPlacedSuccessorChild bound oldWidth child).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPlacedSuccessorChild bound oldWidth child).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
