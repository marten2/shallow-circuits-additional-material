module

public import DepthReduction.Uniform.TerminalMergeGraphBoundary
public import DepthReduction.Uniform.TerminalMergePrepWriteAtBoundary
public import DepthReduction.Uniform.TerminalMergeNativeBodyEmit
public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.TerminalMergeCatalystPlacement

/-! # Source-emitted graph, writer, and merge body on one chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition
  TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule TerminalMergeBanks TerminalCompose
  TerminalOrdinaryElimination SerializedSeedNames SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] Merge.decRes

/-- Serialize the physical graph and writer before the body, which uses
one additional work interval. -/
@[no_expose] def rawMergeGraphToBody (bound : ℕ) (oldWidth : Query) : Transducer :=
  let body := rawNativeMergeBody bound oldWidth
  let front := serialGen (rawGraphPreparationSerializer bound oldWidth) (rawWriteOnAmbient bound oldWidth)
  serialGen (prefixCircuitEmitter front (declaredCircuitWidth body)) body

/-- Starting at the actual shared graph boundary, the emitted circuit
performs the rest of the merge and cleans its appended workspace. -/
theorem rawMergeGraphToBody_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := CanonicalMergeOldWidth s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := alignedPrepAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ∃ (p : Program (Fin (N+privateWidth ss))),
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((rawMergeGraphToBody bound oldWidth).output t).toList = some ⟨N+privateWidth ss,p⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run p (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (ι := Res s.chain) (beforeMergeGraph s.chain) (NativeBank.basis fun _ => false)))))) =
          relabel (chainLayout ss) (cleanInput (relabel leave
            (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,code,body,bank,bytes,_,readBody,actBody⟩ :=
    rawNativeMergeBody_bank_read bound oldWidth s name inj cuts table hd hro degree oldExact
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let ss := physicalMiddleSteps s h rows order old oldInj
  let chart := alignedPrepAmbient s h rows order old oldInj
  let place := Function.Embedding.inr.trans chart.toEmbedding
  let cap := (graphKeyLimitQuery bound).eval t 0
  let gr := physicalGraphPreparation old oldInj place cap
  let N := CanonicalMergeOldWidth s
  let D := privateWidth ss
  let fit : N ≤ N+D := Nat.le_add_right _ _
  let e := Fin.castLEEmb fit
  obtain ⟨writer,readWriter,_,actWriter⟩ :=
    rawWriteOnAmbient_beforePairs bound oldWidth s name inj cuts table hd hro degree oldExact h bank
  have graphBytes := rawGraphPreparationSerializer_output bound oldWidth s name inj cuts table hd hro
    degree h bank oldExact
  have readGraph : read ((rawGraphPreparationSerializer bound oldWidth).output t).toList = some ⟨N,gr⟩ := by
    rw [graphBytes,Input.toList_ofList,read_encode_bits]
  have decodedBody : read ((rawNativeMergeBody bound oldWidth).output t).toList = some ⟨N+D,body⟩ := by
    rw [bytes,Input.toList_ofList]
    exact readBody
  have both := serialGen_read _ _ t N gr writer readGraph readWriter
  have width := declaredCircuitWidth_eval _ t body decodedBody 0
  have widened := prefixCircuitEmitter_read _ _ t (gr ++ writer) fit both width
  refine ⟨bs,h,(gr ++ writer).map (Layer.rename e) ++ body,bank,?_,fun ψ => ?_⟩
  · exact serialGen_read _ _ t (N+D) _ _ widened decodedBody
  · have graphAction := physicalGraph_beforeWrite old oldInj chart cap
      (fun p => graphKeyLimitQuery_covers bound s.chain name cuts hd hro degree 0 p) ψ
    rw [run_append,← writePrefixLayout_chain_clean ss,prefixCircuit_logical,run_append,
      graphAction,actWriter ψ,writePrefixLayout_chain_clean ss]
    exact actBody ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
