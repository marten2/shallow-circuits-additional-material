module

public import DepthReduction.Uniform.TerminalMergeTransferControl
public import DepthReduction.Uniform.TerminalMergeTransferRows

/-! # The source transfer stream and its physical action -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TransferExecutor Bank Exact.ParallelKetFamilies BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def ordinaryTransferValue (root : Input) (field : PreparationWidthField) (i : ℕ) : ℕ :=
  field.query.eval (operandTapeAt root i) 0

private theorem finRangeVals (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i a b
    simp

/-- Identify the byte writer's numerical setup and round-major order
with the actual extraction geometry. -/
theorem ordinaryTransferQueryCode_eq {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    transferQueryCode (ordinaryTransferValue root) n k =
      transferRowsCode (routedPreparationWidth ops n) (ordinaryTransferPairList p ord k) := by
  intro root ops
  let value := ordinaryTransferValue root
  have prefixExact (f : PreparationWidthField) (r : ℕ) :
      transferPrefix value f r = ∑ i, f.width (ordinaryPreparationSet p ord r i) := by
    rw [transferPrefix,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => f.eval_operand p ord i
  have width :
      n + transferPrefix value .declared k + transferPrefix value .fresh k =
        routedPreparationWidth ops n := by
    rw [prefixExact,prefixExact]
    rfl
  have pairs :
      (List.range k).flatMap (transferCodePairs value n k) = ordinaryTransferPairList p ord k := by
    rw [ordinaryTransferPairList_coordinates]
    rw [← finRangeVals, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    change (List.range (value .fresh i.val)).map _ = _
    rw [show value .fresh i.val = (ops i).freshWidth from PreparationWidthField.fresh.eval_operand p ord i]
    rw [← finRangeVals,List.map_map]
    apply List.map_congr_left
    intro r _
    obtain ⟨src,dst⟩ := ordinaryTransferQueries_eval p ord i r
    obtain ⟨atSrc,atDst⟩ := ordinaryTransfer_observed_endpoints p ord i r
    simp only [Function.comp_def]
    apply Prod.ext
    · simp only
      rw [src,atSrc,prefixExact]
      rfl
    · simp only
      rw [dst,atDst,prefixExact,prefixExact]
  unfold transferQueryCode transferRowsCode transferWireRow
  change CircuitCode.mk (n + transferPrefix value .declared k + transferPrefix value .fresh k) _ = _
  rw [width,pairs]
  rfl

/-- The runtime derives both the round count and the live width from
the source encoding. The family slice may include any prefix of its
available resource preparations. -/
@[no_expose] def ordinaryTransferTick (C E k : ℕ) (root : Input) :=
  tick (transferStep k) (transferResume (TerminalSerializedChain.logicalWidthQuery.eval root 0))
    (widthHandler C E (ordinaryMergeRoundCount.eval root 0) root)

/-- On the ordinary shallow entry point, one fixed machine writes the
three native CNOT layers. The serialized rows decode on the actual
extraction layout and agree with the physical transfer on every ket. -/
theorem ordinaryTransfer_emits_clean (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k, k ≤ j+1 →
        let ops := ordinaryPreparationSet p ord k
        let W := routedPreparationWidth ops n
        let runTick := ordinaryTransferTick C E k root
        let χ := productKet fun i => (ops i).outputResource
        let z := NativeBank.basis (fun _ : StagedResource ops => false)
        let q := NativeBank.basis (fun _ : StagedPad ops => false)
        ∃ (bytes : List Bool) (last : TransferControl) (out : Program (Fin W)),
          TransferExecutor.Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
          read bytes = some ⟨W,out⟩ ∧ depth out = 3 ∧
          (∀ ψ, run out ψ = run (batchResourceTransfer ops n) ψ) ∧
          ∀ ψ : Ket (Fin n),
            run out (relabel (batchDestinationLayout ops n) (tensor (tensor ψ (tensor χ q)) z)) =
              relabel (batchDestinationLayout ops n) (tensor (tensor ψ (tensor z q)) χ) := by
  obtain ⟨C,E,h⟩ := ordinaryWidthHandler_realizes K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k hk ops W runTick χ z q
  have nHeader : TerminalSerializedChain.logicalWidthQuery.eval root 0 = n := by
    change TerminalSerializedChain.logicalWidthQuery.eval (Input.ofList
      (putNat n ++ putList (putList putGate) (encode p).clocks)) 0 = n
    exact TerminalNamedCut.readFirstUnary _ _
  let f := ordinaryTransferValue root
  have handler : (widthHandler C E j root).Realizes (specifiedAnswer f k) := by
    intro r value answerEq
    have fit : r.2 ≤ k := by
      by_contra no
      simp [specifiedAnswer,no] at answerEq
    have known : widthAnswer j root r = some value := by
      simpa only [specifiedAnswer,widthAnswer,fit,fit.trans hk,ite_true,transferPrefix,f,ordinaryTransferValue]
        using answerEq
    have real : (widthHandler C E j root).Realizes (ordinaryWidthAnswer p ord j) := h p ord shallow
    rw [← ordinaryWidthAnswer_eq p ord j] at real
    exact real _ _ known
  obtain ⟨last,done,trace⟩ := SourceRuns.lower handler (transferControl_exact f n k)
  have stepEq : runTick = tick (transferStep k) (transferResume n) (widthHandler C E j root) := by
    change tick (transferStep k) (transferResume (TerminalSerializedChain.logicalWidthQuery.eval root 0)) _ = _
    rw [nHeader]
  rw [← stepEq] at trace
  obtain ⟨out,decoded,depth,action,clean⟩ := ordinaryTransferRows_clean p ord k
  refine ⟨(transferQueryCode f n k).bits,last,out,trace,?_,?_,depth,action,clean⟩
  · rw [stepEq]; simp only [tick,done]
  · rw [ordinaryTransferQueryCode_eq p ord k,read_bits,decoded]
    rfl

/-- Substitute a decoded emitted transfer in the actual parallel
preparation. The resource slots and all zero fields are the same as in
the checked preparation-and-route program. -/
theorem attachDecodedTransfer {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
    (live : ℕ) (tr : Program (Fin (routedPreparationWidth ops live)))
    (d : depth tr = 3) (action : ∀ ψ, run tr ψ = run (batchResourceTransfer ops live) ψ) :
    let prep := ((parallel (preparationFamilyProgram ops live)
      ([] : Program (Fin (∑ i, (ops i).freshWidth)))).map (Layer.rename finSumFinEquiv.toEmbedding))
    depth (prep ++ tr) ≤ 65 + Manuscript.Pair.catDepth (max b 5) ∧
      ∀ ψ, run (prep ++ tr) ψ = run (batchPrepareAndRoute ops live) ψ := by
  intro prep
  constructor
  · have eq : depth (prep ++ tr) = depth (batchPrepareAndRoute ops live) := by
      change depth (prep ++ tr) = depth (prep ++ batchResourceTransfer ops live)
      simp only [depth,List.length_append]
      exact congrArg (prep.length + ·) (d.trans (batchResourceTransfer_depth ops live).symm)
    rw [eq]
    exact batchPrepareAndRoute_depth ops live
  · intro ψ
    change run (prep ++ tr) ψ = run (prep ++ batchResourceTransfer ops live) ψ
    rw [run_append,run_append,action]

end

end DepthReduction.Uniform.TerminalMergeReceiver
