module

public import DepthReduction.Uniform.TerminalMergeOverlaySource
public import DepthReduction.Uniform.TerminalMergeOverlayReplies

/-! # The single runtime stream of transfer and collected input clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Circuit.TerminalChain Manuscript Merge
open MergeViewDriver TransferExecutor
open ShorCountTree (nativeGateFields)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- All six serialized clocks come from one runtime-round controller.
The byte trace decodes on the common physical chart and realizes the
full transfer followed by the ordered entry product. -/
theorem ordinaryRuntimeOverlay_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E k : ℕ)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    let ops := ordinaryPreparationSet p ord k
    let runTick := ordinaryOverlayTick C E k root
    ∃ (bytes : List Bool) (last : RuntimeEntryOverlay.Control) (q : Program (Fin W)),
      Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
        read bytes = some ⟨W,q⟩ ∧ depth q = 6 ∧
        ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
          run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord k) (batchResourceTransfer ops n)) ξ := by
  intro root W ops runTick
  let j := ordinaryMergeRoundCount.eval root 0
  let N := fun i : Fin k => CanonicalMergeOldWidth (ops i).state
  let round := fun i : Fin k => (⟨i.val,i.isLt.trans_le valid⟩ : Fin (j+1))
  have readRound (i : Fin k) := ordinaryOverlayRound_of_fits p ord C E j valid i fits
  choose src trace size three parsed alphabet using readRound
  obtain ⟨width,existsAddr⟩ := RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid
  choose e ports chart using existsAddr
  let entry := fun i : Fin k => (src i).map (Layer.rename (e i))
  let rows := ordinaryOverlayRows p ord entry
  have placement (i : Fin k) := ordinaryCompactEntry_route p ord i (src i) (parsed i) (e i) (chart i)
  have readCount (i : Fin k) (c : ℕ) {row : List GateCode}
      (known : (encode (src i)).clocks[c]? = some row) :
      CallRuns (RuntimeCompactEntry.handler C E j root).step
        ((RuntimeCompactEntry.handler C E j root).start (.count i.val c)) row.length := by
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp known
    exact RuntimeCompactEntry.handler_count_exact C E j root (round i) (encode (src i))
      ⟨c,hc⟩ (trace i) (size i)
  have readField (i : Fin k) (c g f : ℕ) {row : List GateCode} {gate : GateCode} {v : ℕ}
      (rc : (encode (src i)).clocks[c]? = some row) (rg : row[g]? = some gate)
      (rf : (nativeGateFields gate)[f]? = some v) :
      CallRuns (RuntimeCompactEntry.handler C E j root).step
        ((RuntimeCompactEntry.handler C E j root).start (.field i.val c g f)) v := by
    obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp rc
    obtain ⟨hg,rfl⟩ := List.getElem?_eq_some_iff.mp rg
    obtain ⟨hf,rfl⟩ := List.getElem?_eq_some_iff.mp rf
    have legalRow (row : List GateCode) (inProgram : row ∈ (encode (src i)).clocks)
        (gate : GateCode) (inRow : gate ∈ row) : RuntimeEntryOverlay.Legal gate := by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inProgram
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp inRow
      exact (alphabet i l hl u hu).legal
    have allowed := legalRow _ (List.getElem_mem hc) _ (List.getElem_mem hg)
    have small : f < 3 := by
      rcases allowed with ⟨q,h⟩ | ⟨q,r,h⟩
      · rw [h] at hf
        change f < 2 at hf
        omega
      · rw [h] at hf
        exact hf
    exact RuntimeCompactEntry.handler_field_exact C E j root (round i) (encode (src i))
      ⟨c,hc⟩ ⟨g,hg⟩ ⟨f,hf⟩ small (trace i) (size i)
  have transferExact := RuntimeTransfer.sourceHandler_realizes C E j root k valid fits
  have realized := RuntimeEntryOverlay.sourceHandler_realizes
    (RuntimeAddress.handler C E j root)
    (RuntimeTransfer.handler (widthHandler C E j root) (TerminalSerializedChain.logicalWidthQuery.eval root 0) k)
    (RuntimeCompactEntry.handler C E j root) RuntimeCompactEntry.Request.count RuntimeCompactEntry.Request.field
    (ordinaryTransferValue root) (TerminalSerializedChain.logicalWidthQuery.eval root 0) N src e
    three alphabet width ports transferExact readCount readField
  have spec : RuntimeEntryOverlay.sourceRows (ordinaryTransferValue root)
      (TerminalSerializedChain.logicalWidthQuery.eval root 0) src e = rows := by
    rw [ordinaryOverlayLiveWidth p]
    rfl
  rw [spec] at realized
  have legal : ∀ c < 6, ∀ r < k, ∀ g ∈ rows c r, RuntimeEntryOverlay.Legal g := by
    intro c _ r hr g used
    rw [← spec] at used
    exact RuntimeEntryOverlay.sourceRows_legal _ _ src e alphabet c r hr used
  obtain ⟨last,done,writes⟩ := SourceRuns.lower realized
    (RuntimeEntryOverlay.control_exact_bounded W k rows legal)
  obtain ⟨q,readBack,depth,act⟩ := ordinaryOverlay_read p ord entry (fun i => (placement i).1)
    (fun i => (placement i).2.1) (fun i => (placement i).2.2)
  refine ⟨(RuntimeEntryOverlay.code W k rows).bits,last,q,writes,?_,readBack,depth,act⟩
  change TransferExecutor.tick (RuntimeEntryOverlay.step k) RuntimeEntryOverlay.resume (ordinaryOverlayHandler C E j k root)
    (.ready last) = none
  simp only [TransferExecutor.tick,done]

/-- Fixed padding constants suffice uniformly over runtime-selected
prefixes of ordinary shallow sources. -/
theorem ordinaryRuntimeOverlay_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      ∀ k, k ≤ ordinaryMergeRoundCount.eval root 0+1 →
        let W := ordinaryCollectedDenseWidth p ord k
        let ops := ordinaryPreparationSet p ord k
        let runTick := ordinaryOverlayTick C E k root
        ∃ (bytes : List Bool) (last : RuntimeEntryOverlay.Control) (q : Program (Fin W)),
          Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
            read bytes = some ⟨W,q⟩ ∧ depth q = 6 ∧
            ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
              run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord k) (batchResourceTransfer ops n)) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root k valid
  let j := ordinaryMergeRoundCount.eval root 0
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact ordinaryRuntimeOverlay_exact_of_fits p ord C E k valid
    (paddedCompilerGraphFits_of_bound j C E root bound)

end

end DepthReduction.Uniform.TerminalMergeReceiver
