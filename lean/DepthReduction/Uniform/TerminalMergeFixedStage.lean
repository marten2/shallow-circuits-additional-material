module

public import DepthReduction.Uniform.TerminalMergeFixedCompiler
public import DepthReduction.Uniform.TerminalMergeVirtualPair

/-! # A fixed local compiler stage on two virtual tape views

The child byte stream and the raw parent operand are two distinct read-only
views. The compiled stage has fixed query syntax even when the child was
produced by arbitrarily many earlier stage calls.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain SerializedCircuitRoute PairingQueries
  ShorWideStream TerminalMergeChildElimination SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "left" => TerminalMergeVirtualPair.left
local notation "right" => TerminalMergeVirtualPair.right
local notation "frame" => TerminalMergeVirtualPair.frame

private theorem left_eval (q : Query) (t child : Input) (i : ℕ) :
    (queryThrough q left).eval (frame t child) i = q.eval t i := by
  change q.eval (TerminalMergeVirtualPair.left.output (frame t child)) i = _
  rw [TerminalMergeVirtualPair.left_output]

private def frameWidth (bound : ℕ) (oldWidth : Query) : Query :=
  queryThrough (successorFramedWidth bound oldWidth) left

private def logicalWidth (bound : ℕ) : Query :=
  queryThrough (successorTerminalActiveWidth bound) left

private def stagePlacedWidth (bound : ℕ) (oldWidth : Query) : Query :=
  .addLengths (frameWidth bound oldWidth) (.arithAt .sub (declaredCircuitWidth right) (logicalWidth bound))

private def stagePort (bound : ℕ) (oldWidth q : Query) : Query :=
  let logical := logicalWidth bound
  let k := (successorTerminalActiveWidth bound).outputDegree
  let live := .reindex (queryThrough (successorActivePosition bound k oldWidth (positionQuery k)) left) q
  let aux := Query.arithAt .add (frameWidth bound oldWidth) (.arithAt .sub q logical)
  chooseQuery (lessQuery q (declaredCircuitWidth right))
    (chooseQuery (lessQuery q logical) live aux) (smallQuery 0)

@[no_expose] def pairedPlacedChild (bound : ℕ) (oldWidth : Query) : Transducer :=
  routeCircuit right (stagePlacedWidth bound oldWidth) (stagePort bound oldWidth)

/-- Replacing the child query syntax by its virtual bytes leaves every
routed gate field identical, including the ordering of fanout targets. -/
theorem pairedPlacedChild_output (bound : ℕ) (oldWidth : Query) (child : Transducer) (s : RoundState)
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
      (mergeTape cuts (encodedBanks s.chain name))).toList = some ⟨_,p⟩) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    (pairedPlacedChild bound oldWidth).output (frame t ((successorChildSource bound child).output t)) =
      (rawPlacedSuccessorChild bound oldWidth child).output t := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let sub := (successorChildSource bound child).output t
  let u := frame t sub
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let a := factorChildState s rows
  let b := Elim.elimEmitter.advance a
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e := factorMiddleLayout s h rows order old oldInj
  let pre := factorChildChain rows
  let source := factorPositionCode old
  let sourceInj := factorPositionCode_injective old oldInj
  let copies := eliminationPostCopyNumbering pre source sourceInj
  let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies pre)
  let chart := successorLayout (a := a) e copies
  let c := Elim.elimChain pre
  let n := (activeNames c).length
  let physical : Fin ((n+d)+r) ↪ Fin ((m+d)+r) := activeChildPlacementRecords b chart d r
  let W := (m+d)+r
  let addr (j : ℕ) : ℕ := if fit : j < (n+d)+r then (physical ⟨j,fit⟩).val else 0
  obtain ⟨code,bytes,codeWidth,placed⟩ :=
    rawPlacedSuccessorChild_coded bound oldWidth child s name inj cuts table hd hro degree h symbolic width p decoded
  have sourceBytes : TerminalMergeVirtualPair.right.output u = Input.ofList code.bits := (TerminalMergeVirtualPair.right_output _ _).trans bytes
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
  have framedRaw (i : ℕ) : (successorFramedWidth bound oldWidth).eval t i = m := by
    rw [successorFramedWidth_eval,parentWidth,count]
  obtain ⟨compact,_,_,_,_,compactInj,_⟩ := rawCompactMergeSuccessor_output bound s name inj cuts h symbolic
  have logicalRaw (i : ℕ) : (successorTerminalActiveWidth bound).eval t i = n := by
    rw [successorTerminalActiveWidth_eval,show (rawCompactMergeSuccessor bound).output t = _ from compact]
    exact exteriorOldCount_eval c _ compactInj _
  have framed (i : ℕ) : (frameWidth bound oldWidth).eval u i = m :=
    (left_eval _ _ _ _).trans (framedRaw i)
  have logical (i : ℕ) : (logicalWidth bound).eval u i = n :=
    (left_eval _ _ _ _).trans (logicalRaw i)
  have compiled (i : ℕ) : (declaredCircuitWidth right).eval u i = (n+d)+r :=
    declaredCircuitWidth_eval right u p (by rw [TerminalMergeVirtualPair.right_output]; exact decoded) i
  have total (i : ℕ) : (stagePlacedWidth bound oldWidth).eval u i = W := by
    change (frameWidth bound oldWidth).eval u 0 +
      ((declaredCircuitWidth right).eval u 0 - (logicalWidth bound).eval u 0) = _
    rw [framed,compiled,logical]
    dsimp [W]
    omega
  have perm (q : Query) (i : ℕ) : (stagePort bound oldWidth q).eval u i = addr (q.eval u i) := by
    let j := q.eval u i
    rw [stagePort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,compiled]
    by_cases valid : j < (n+d)+r
    · rw [show (decide (q.eval u i < (n+d)+r)).toNat = 1 by simp [j,valid],ite_eq_left rfl]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,logical]
      rw [show addr j = (physical ⟨j,valid⟩).val by simp only [addr,dite_eq_left valid]]
      change _ = (activeChildPlacementRecords b chart d r ⟨j,valid⟩).val
      rw [activeChildPlacementRecords_value]
      change _ = if h : j < n then (chart (.inl ((activeDepthLayout c).symm ⟨j,h⟩))).val else m+(j-n)
      by_cases active : j < n
      · rw [show (decide (q.eval u i < n)).toNat = 1 by simp [j,active],ite_eq_left rfl]
        rw [dite_eq_left active]
        let k := (successorTerminalActiveWidth bound).outputDegree
        have small : j < (t.length+2)^k :=
          active.trans (logicalRaw 0 ▸ (successorTerminalActiveWidth bound).eval_lt t 0)
        let v : c.Register := (activeDepthLayout c).symm ⟨j,active⟩
        have rank : (activeDepthLayout c v).val = j := by simp [v]
        have pos : (positionQuery k).eval t j = (activeDepthLayout c v).val := by
          rw [positionQuery_eval _ _ _ small,rank]
        change (queryThrough (successorActivePosition bound k oldWidth (positionQuery k)) left).eval u j = _
        rw [left_eval,successorActivePosition_eval bound k oldWidth _ s name inj cuts h symbolic width parentWidth
          j small v pos]
      · rw [show (decide (q.eval u i < n)).toNat = 0 by simp [j,active],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
        rw [dite_eq_right active]
        change (frameWidth bound oldWidth).eval u i + (j-(logicalWidth bound).eval u i) = _
        rw [framed,logical]
    · rw [show (decide (q.eval u i < (n+d)+r)).toNat = 0 by simp [j,valid],ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      rw [smallQuery_eval,show addr j = 0 by simp only [addr,dite_eq_right valid]]
  have boundAddr (j : ℕ) (_ : j < code.bits.length) : addr j ≤ W := by
    unfold addr
    split
    · exact (physical _).isLt.le
    · exact Nat.zero_le _
  change (pairedPlacedChild bound oldWidth).output u = _
  have route := routeCircuit_output right (stagePlacedWidth bound oldWidth) (stagePort bound oldWidth)
    u code W addr sourceBytes total perm boundAddr
  unfold pairedPlacedChild
  exact route.trans placed.symm

def pairedFramedChild (bound : ℕ) (oldWidth : Query) : Transducer :=
  let placed := pairedPlacedChild bound oldWidth
  let total := declaredCircuitWidth placed
  let enter := prefixCircuitEmitter ((rawChildEliminationClocks false bound oldWidth).comp left) total
  let leave := prefixCircuitEmitter ((rawChildEliminationClocks true bound oldWidth).comp left) total
  serialGen enter (serialGen placed leave)

/-- The fixed byte stage emits the parent preparation, its source-routed
child, and exact cleanup from the two read-only views. -/
def pairedMergeStage (bound : ℕ) (oldWidth : Query) : Transducer :=
  let start := (rawNativeMergePrefix bound oldWidth).comp left
  let last := (rawNativeMergeSuffix bound oldWidth).comp left
  let first := maximumSerialCircuitEmitter start (pairedFramedChild bound oldWidth)
  serialGen first (prefixCircuitEmitter last (declaredCircuitWidth first))

private theorem composed_left (m : Transducer) (t sub : Input) :
    (m.comp left).output (frame t sub) = m.output t := by
  rw [Transducer.comp_output,TerminalMergeVirtualPair.left_output]

private theorem pairedFramedChild_congr (bound : ℕ) (oldWidth : Query) (child : Transducer)
    (t sub : Input)
    (placed : (pairedPlacedChild bound oldWidth).output (frame t sub) =
      (rawPlacedSuccessorChild bound oldWidth child).output t) :
    (pairedFramedChild bound oldWidth).output (frame t sub) =
      (rawFramedSuccessorChild bound oldWidth child).output t := by
  unfold pairedFramedChild rawFramedSuccessorChild
  dsimp only
  have total := declaredCircuitWidth_congr _ _ _ _ placed 0 0
  apply serialGen_congr _ _ _ _ _ _
  · exact prefixCircuitEmitter_congr _ _ _ _ _ _ (composed_left _ _ _) total
  · exact serialGen_congr _ _ _ _ _ _ placed
      (prefixCircuitEmitter_congr _ _ _ _ _ _ (composed_left _ _ _) total)

private theorem pairedMergeStage_congr (bound : ℕ) (oldWidth : Query) (child : Transducer)
    (t sub : Input)
    (mid : (pairedFramedChild bound oldWidth).output (frame t sub) =
      (rawFramedSuccessorChild bound oldWidth child).output t) :
    (pairedMergeStage bound oldWidth).output (frame t sub) =
      (rawMergeWithPlacedChild bound oldWidth (rawFramedSuccessorChild bound oldWidth child)).output t := by
  unfold pairedMergeStage
  rw [rawMergeWithPlacedChild_eq]
  dsimp only
  have first := maximumSerialCircuitEmitter_congr ((rawNativeMergePrefix bound oldWidth).comp left)
    (pairedFramedChild bound oldWidth) (rawNativeMergePrefix bound oldWidth)
    (rawFramedSuccessorChild bound oldWidth child) (frame t sub) t (composed_left _ _ _) mid
  apply serialGen_congr _ _ _ _ _ _ first
  exact prefixCircuitEmitter_congr _ _ _ _ _ _ (composed_left _ _ _)
    (declaredCircuitWidth_congr _ _ _ _ first 0 0)

theorem pairedMergeStage_output (bound : ℕ) (oldWidth : Query) (child : Transducer) (s : RoundState)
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
      (mergeTape cuts (encodedBanks s.chain name))).toList = some ⟨_,p⟩) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    (pairedMergeStage bound oldWidth).output (frame t ((successorChildSource bound child).output t)) =
      (rawMergeWithPlacedChild bound oldWidth (rawFramedSuccessorChild bound oldWidth child)).output t :=
  pairedMergeStage_congr bound oldWidth child _ _ (pairedFramedChild_congr bound oldWidth child _ _
    (pairedPlacedChild_output bound oldWidth child s name inj cuts table hd hro degree h symbolic width p decoded))

theorem pairedMergeStage_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (pairedMergeStage bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(pairedMergeStage bound oldWidth).workspaceBits_le⟩

/-- Byte-level specification with two fixed operators. The recursive child
and raw operand are virtual tape values; this definition is the reference
semantics for a streaming interpreter. -/
def fixedViewCompiler : ℕ → Input → Input
  | 0, t => (rawNativeTerminal exteriorOldCount).output t
  | j+1, t =>
    (pairedMergeStage 12 exteriorOldCount).output
      (frame t (fixedViewCompiler j ((rawCompactMergeSuccessor 12).output t)))

/-- The two-view recursion yields the actual compiler bytes at every
allowed cutoff. In particular no externally supplied child circuit is
part of the source contract. -/
theorem fixedViewCompiler_output (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks c name)
    fixedViewCompiler j t = (rawFixedMergeCompiler j).output t := by
  induction j generalizing c cuts with
  | zero =>
    change fixedViewCompiler 0 (mergeTape cuts (encodedBanks c name)) = _
    rw [fixedViewCompiler,rawFixedMergeCompiler_zero]
  | succ j ih =>
    let t := mergeTape cuts (encodedBanks c name)
    let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
    let child := rawFixedMergeCompiler j
    have oldWidth : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
      rw [exteriorOldCount_eval c name inj cuts,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
        Nat.add_zero]
    obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output 12 c name inj cuts table hd hro degree
    let before := factorChildChain (factorExpandedBanks h)
    let after := Elim.elimChain before
    let childName := compactMergeName after (eliminatedName (c := before) (factorPositionCode (fun x => name x.val)))
    let nextTape := mergeTape (encodedCuts after childName) (encodedBanks after childName)
    obtain ⟨out,nextTable,nextHD,nextRO,nextDegree,nextInj,_⟩ :=
      rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
    have next : (rawCompactMergeSuccessor 12).output t = nextTape := out
    have nextEnd : pairCount^[j] after.banks.length ≤ 4 := by
      change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
      rw [(rawSuccessor_counts h).2.2,← Function.iterate_succ_apply]
      exact terminal
    have nextDegree' : DegreeLE after 12 := fun b hb a ha => (nextDegree b hb a ha).trans (by decide)
    have replay := ih after childName nextInj (encodedCuts after childName) nextTable nextHD nextRO
      nextDegree' nextEnd
    obtain ⟨r,p,_,decoded,_⟩ := rawFixedMergeCompiler_exact j after childName nextInj _ nextTable nextHD nextRO
      nextDegree' nextEnd (fun _ => rfl)
    have readChild : read ((successorChildSource 12 child).output t).toList = some ⟨_,p⟩ := by
      rw [successorChildSource_output,next]
      exact decoded
    have stageEq := pairedMergeStage_output 12 exteriorOldCount child s name inj cuts table hd hro degree
      h symbolic oldWidth (d := 0) p readChild
    change fixedViewCompiler (j+1) t = _
    rw [fixedViewCompiler,next]
    change fixedViewCompiler j nextTape = child.output nextTape at replay
    rw [replay,rawFixedMergeCompiler_succ,← stageEq,successorChildSource_output,next]

end

end DepthReduction.Uniform.TerminalMergeReceiver
