module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalJoin
public import DepthReduction.Uniform.TerminalMergePrepChartPrefix
public import DepthReduction.Uniform.TerminalMergeGraphToBody

/-! # Emit the complete first physical merge from zero pair resources -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks TerminalCompose
  TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] Merge.decRes

/-- Use one common numbered prefix for the two complete merge segments. -/
@[no_expose] def rawFirstNativeMerge (bound : ℕ) (oldWidth : Query) : Transducer :=
  maximumSerialCircuitEmitter (rawTelSwapSchedule bound oldWidth) (rawMergeGraphToBody bound oldWidth)

/-- One complete physical merge from an arbitrary old ket with all fresh
wires zero. The exit retains only the manuscript round's resource records;
private preparation, controlled-write and terminal work returns to zero. -/
theorem rawFirstNativeMerge_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let n := CanonicalMergeOldWidth s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N : ℕ) (fits : n ≤ N) (p : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawFirstNativeMerge bound oldWidth).output t).toList = some ⟨N,p⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run p (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fits (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,tail,bank,readTail,actTail⟩ :=
    rawMergeGraphToBody_read bound oldWidth s name inj cuts table hd hro degree oldExact
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let ss := physicalMiddleSteps s h rows order old oldInj
  let A := alignedPrepAmbient s h rows order old oldInj
  let E := canonicalTelAmbient s h rows order old oldInj
  let n := CanonicalMergeOldWidth s
  let d := n+privateWidth ss
  let m := CanonicalMergeWidth s
  let reach : n ≤ m := Nat.le_add_right ..
  let fitsTail : n ≤ d := Nat.le_add_right ..
  obtain ⟨w,prep,fitsPrep,readPrep,_,actPrep⟩ :=
    rawTelSwapSchedule_exact bound oldWidth s name inj cuts table hd hro degree h bank oldExact
  let W := max w d
  let preFit : w ≤ W := le_max_left ..
  let postFit : d ≤ W := le_max_right ..
  let fits : n ≤ W := reach.trans (fitsPrep.trans preFit)
  let pre := prep.map (Layer.rename (Fin.castLEEmb preFit))
  let post := tail.map (Layer.rename (Fin.castLEEmb postFit))
  have decoded := maximumSerialCircuitEmitter_read _ _ t prep tail readPrep readTail
  refine ⟨bs,h,W,fits,pre++post,bank,decoded,fun ψ => ?_⟩
  let init := NativeBank.basis (fun _ : Res s.chain => false)
  let start := relabel A (tensor ψ init)
  let next := relabel A (tensor ψ (run (ι := Res s.chain) (beforeMergeGraph s.chain) init))
  let finish := relabel (extractionAmbient s h rows order old oldInj)
    (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)
  have prepAction : run prep (cleanPrefix (reach.trans fitsPrep) start) =
      cleanPrefix (reach.trans fitsPrep) next := by
    have graph := actPrep ψ
    change run prep (cleanPrefix fitsPrep (relabel E (catalystZeroPad (tensor ψ init)))) =
      cleanPrefix fitsPrep (relabel E (catalystZeroPad (tensor ψ (run (ι := Res s.chain) (beforeMergeGraph s.chain) init)))) at graph
    rw [canonicalTelAmbient_cleanPrefix,canonicalTelAmbient_cleanPrefix,cleanPrefix_trans,cleanPrefix_trans] at graph
    exact graph
  have tailAction : run tail (cleanPrefix fitsTail next) = cleanPrefix fitsTail finish := by
    change run tail (relabel (writePrefixLayout n d fitsTail) (cleanInput next)) =
      relabel (writePrefixLayout n d fitsTail) (cleanInput finish)
    rw [writePrefixLayout_chain_clean ss,writePrefixLayout_chain_clean ss]
    exact actTail ψ
  change run (pre ++ post) (cleanPrefix fits start) = cleanPrefix fits finish
  rw [run_append,cleanPrefix_lift (reach.trans fitsPrep) preFit prep start next prepAction]
  exact cleanPrefix_lift fitsTail postFit tail next finish tailAction

/-- On raw ordinary circuit bytes, the first merge needs no supplied bank,
cut, numbering, or initialized fresh resource. -/
@[no_expose] def ordinaryFirstNativeMerge : Transducer :=
  (rawFirstNativeMerge 4 exteriorOldCount).comp ordinaryBodyOperand

/-- The decoded first merge of an ordinary circuit has exact action on the
whole old register and returns all extra execution scratch to zero. -/
theorem ordinaryFirstNativeMerge_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let s := ordinaryBodyState p
    let t := Input.ofList (encode p).bits
    let name := ordinaryBodyName p
    let old := fun a : s.chain.Register => name a.val
    let oldInj := (ordinaryBodyName_injective p).comp Subtype.val_injective
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (N : ℕ) (fits : CanonicalMergeOldWidth s ≤ N) (q : Program (Fin N)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        read (ordinaryFirstNativeMerge.output t).toList = some ⟨N,q⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run q (cleanPrefix fits (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
            cleanPrefix fits (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records)) := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let cuts := emittedEliminatedCuts p
  have source : ordinaryBodyOperand.output (Input.ofList (encode p).bits) =
      mergeTape cuts (encodedBanks s.chain name) := ordinaryEliminatedRaw_output p ordinary
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← source,ordinaryBodyOperand_width p ordinary,show Fintype.card s.spectators.Wire = 0 by
      exact Fintype.card_pempty,Nat.add_zero]
  obtain ⟨bs,h,N,fits,q,_,decoded,action⟩ := rawFirstNativeMerge_read 4 exteriorOldCount s name
    (ordinaryBodyName_injective p) cuts (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width
  refine ⟨bs,h,N,fits,q,?_,action⟩
  rw [ordinaryFirstNativeMerge,Transducer.comp_output,source]
  exact decoded

/-- The actual width of the decoded first merge is polynomial in the
original bit encoding, including every appended scratch wire. -/
theorem ordinaryFirstNativeMerge_width {t : Input} {N : ℕ} (p : Program (Fin N))
    (decoded : read (ordinaryFirstNativeMerge.output t).toList = some ⟨N,p⟩) :
    N < (t.length+2)^ordinaryFirstNativeMerge.lengthQuery.outputDegree := by
  have width : N ≤ (ordinaryFirstNativeMerge.output t).length := by
    simpa only [Input.toList,List.length_ofFn] using readWidth_le_length _ p decoded
  exact width.trans_lt (ordinaryFirstNativeMerge.output_length_lt t)

theorem ordinaryFirstNativeMerge_workspace :
    ∃ C, ∀ size, ordinaryFirstNativeMerge.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,ordinaryFirstNativeMerge.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
