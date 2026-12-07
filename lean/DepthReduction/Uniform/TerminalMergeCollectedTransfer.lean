module

public import DepthReduction.Uniform.TerminalMergeCollectedPhysicalSource
public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.TerminalMergeVirtualPair

/-! # The routed transfer occupies the unchanged prefix of the dense entry chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript.Pair ShorWideStream TerminalMergeSchedule TerminalSeedSerialize TerminalNamedCut
  TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Chart

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)

/-- The extra seed and copy registers are appended after all transfer wires. -/
abbrev ordinaryDenseTransferPrefix :
    Fin (routedPreparationWidth (ordinaryPreparationSet p ord k) n) ↪
      Fin (ordinaryCollectedDenseWidth p ord k) := Fin.castLEEmb (Nat.le_add_right _ _)

theorem ordinaryDenseTransferPrefix_chart :
    (ordinaryDenseTransferPrefix p ord k).trans (ordinaryDenseCollectedChart p ord k) =
      Function.Embedding.inl := by
  ext v
  change (ordinaryDenseCollectedChart p ord k) (finSumFinEquiv (.inl v)) = .inl v
  simp [ordinaryDenseCollectedChart]

/-- Permanent transfer destinations are exactly the resource addresses used by
the dense local entry, with the same extraction ranks. -/
theorem ordinaryDenseTransferPrefix_destination (i : Fin k)
    (r : Fin ((ordinaryPreparationSet p ord k i).freshWidth)) :
    let ops := ordinaryPreparationSet p ord k
    ordinaryDenseTransferPrefix p ord k
      (batchTransferLayout ops n (.inl (.inr ⟨i,(ops i).extracted.fresh.symm r⟩))) =
        ordinaryDenseResourcePort p ord k i r := by
  intro ops
  apply Fin.ext
  rfl

/-- The decoded transfer on the extended chart has the original action,
including on arbitrary kets entangled with the seed and copy coordinates. -/
theorem ordinaryDenseTransfer_action
    (tr : Program (Fin (routedPreparationWidth (ordinaryPreparationSet p ord k) n)))
    (action : ∀ ψ, run tr ψ = run (batchResourceTransfer (ordinaryPreparationSet p ord k) n) ψ) :
    let lift := ordinaryDenseTransferPrefix p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    ∀ ξ, run ((tr.map (Layer.rename lift)).map (Layer.rename chart)) ξ =
      run ((batchResourceTransfer (ordinaryPreparationSet p ord k) n).map
        (Layer.rename Function.Embedding.inl)) ξ := by
  intro lift chart ξ
  rw [map_rename_rename,ordinaryDenseTransferPrefix_chart]
  exact renameRun_congr Function.Embedding.inl tr _ action ξ

end Chart

/-- Read the original source on the left and the already-emitted transfer
tape on the right. Only the width header changes. -/
@[no_expose] def ordinaryDenseTransferFrame (k : ℕ) : Transducer :=
  prefixCircuitEmitter TerminalMergeVirtualPair.right
    (.reindex (queryThrough (ordinaryDenseWidthQuery k) TerminalMergeVirtualPair.left) (smallQuery 0))

/-- The address rows of the transfer tape decode unchanged under the computed
dense header. The proof accepts the emitted bytes directly. -/
theorem ordinaryDenseTransferFrame_read {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) (bytes : List Bool)
    (tr : Program (Fin (routedPreparationWidth (ordinaryPreparationSet p ord k) n)))
    (parsed : read bytes = some ⟨routedPreparationWidth (ordinaryPreparationSet p ord k) n,tr⟩) :
    let t := TerminalMergeVirtualPair.frame (Input.ofList (encode p).bits) (Input.ofList bytes)
    read ((ordinaryDenseTransferFrame k).output t).toList =
      some ⟨ordinaryCollectedDenseWidth p ord k,tr.map (Layer.rename (ordinaryDenseTransferPrefix p ord k))⟩ := by
  intro t
  let width := Query.reindex (queryThrough (ordinaryDenseWidthQuery k) TerminalMergeVirtualPair.left) (smallQuery 0)
  have exactWidth : width.eval t 0 = ordinaryCollectedDenseWidth p ord k := by
    change (ordinaryDenseWidthQuery k).eval (TerminalMergeVirtualPair.left.output t) ((smallQuery 0).eval t 0) = _
    rw [smallQuery_eval,show TerminalMergeVirtualPair.left.output t = _ from TerminalMergeVirtualPair.left_output _ _]
    exact ordinaryDenseWidthQuery_eval p ord k 0
  have exactBytes : read (TerminalMergeVirtualPair.right.output t).toList =
      some ⟨routedPreparationWidth (ordinaryPreparationSet p ord k) n,tr⟩ := by
    simpa only [t,TerminalMergeVirtualPair.right_output,Input.toList_ofList] using parsed
  exact prefixCircuitEmitter_read _ width t tr (Nat.le_add_right _ _) exactBytes exactWidth

/-- Recover the clean transfer controller's production bytes and decode their
width-only lift on the same numeric chart as the routed compact entries. -/
theorem ordinaryDenseTransfer_emits (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k, k ≤ j+1 →
        let ops := ordinaryPreparationSet p ord k
        let W := ordinaryCollectedDenseWidth p ord k
        let tick := ordinaryTransferTick C E k root
        ∃ (bytes : List Bool) (last : TransferControl) (tr : Program (Fin W)),
          Runs tick (.ready .start) bytes (.ready last) ∧ tick (.ready last) = none ∧
          read ((ordinaryDenseTransferFrame k).output (TerminalMergeVirtualPair.frame root (Input.ofList bytes))).toList =
            some ⟨W,tr⟩ ∧ depth tr = 3 ∧
          ∀ ξ, run (tr.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
            run ((batchResourceTransfer ops n).map (Layer.rename Function.Embedding.inl)) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryTransfer_emits_clean K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k fit ops W tick
  obtain ⟨bytes,last,tr,writes,done,parsed,dep,act,_⟩ := h p ord shallow k fit
  let dense := tr.map (Layer.rename (ordinaryDenseTransferPrefix p ord k))
  exact ⟨bytes,last,dense,writes,done,ordinaryDenseTransferFrame_read p ord k bytes tr parsed,
    by simpa only [dense,depth,List.length_map] using dep,ordinaryDenseTransfer_action p ord k tr act⟩

/-- The portion of transfer clock `c` allocated to round `r`. -/
def transferClockBlock (value : PreparationWidthField → ℕ → ℕ) (n k c r : ℕ) : List GateCode :=
  transferWireRow (decide (c = 1)) (transferCodePairs value n k r)

/-- The grouped records have exactly the byte writer's order in each of its
three transfer rows. -/
theorem transferQueryCode_clocks_grouped (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) :
    (transferQueryCode value n k).clocks =
      (List.range 3).map (fun c => (List.range k).flatMap (transferClockBlock value n k c)) := by
  have grouped (a : ℕ) :
      transferWireRow (decide (a = 1)) ((List.range k).flatMap (transferCodePairs value n k)) =
        (List.range k).flatMap (transferClockBlock value n k a) := by
    change List.map _ ((List.range k).flatMap (transferCodePairs value n k)) = _
    rw [List.map_flatMap]
    rfl
  rw [show List.range 3 = [0,1,2] from rfl]
  change [transferWireRow (decide (0 = 1)) _,transferWireRow (decide (1 = 1)) _,
    transferWireRow (decide (2 = 1)) _] = _
  exact congrArg₂ List.cons (grouped 0)
    (congrArg₂ List.cons (grouped 1) (congrArg₂ List.cons (grouped 2) rfl))

/-- The grouped rows under the dense width header decode to the clean
transfer on the shared numeric chart. Gate addresses are unchanged. -/
theorem ordinaryDenseTransferRows_read {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let W := ordinaryCollectedDenseWidth p ord k
    let clocks := (List.range 3).map (fun c => (List.range k).flatMap
      (transferClockBlock (ordinaryTransferValue root) n k c))
    ∃ tr : Program (Fin W),
      read (⟨W,clocks⟩ : CircuitCode).bits = some ⟨W,tr⟩ ∧ depth tr = 3 ∧
      ∀ ξ, run (tr.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
        run ((batchResourceTransfer ops n).map (Layer.rename Function.Embedding.inl)) ξ := by
  intro root ops W clocks
  let c := transferQueryCode (ordinaryTransferValue root) n k
  obtain ⟨tr,h,dep,act⟩ := ordinaryTransferRows_read p ord k
  have parsed : read c.bits = some ⟨routedPreparationWidth ops n,tr⟩ := by
    change read (transferQueryCode (ordinaryTransferValue root) n k).bits = _
    rw [ordinaryTransferQueryCode_eq p ord k]
    exact h
  let t := TerminalMergeVirtualPair.frame root (Input.ofList c.bits)
  have parsedWide := ordinaryDenseTransferFrame_read p ord k c.bits tr parsed
  let width := Query.reindex (queryThrough (ordinaryDenseWidthQuery k) TerminalMergeVirtualPair.left) (smallQuery 0)
  have exactWidth : width.eval t 0 = W := by
    change (ordinaryDenseWidthQuery k).eval (TerminalMergeVirtualPair.left.output t) ((smallQuery 0).eval t 0) = _
    rw [smallQuery_eval,show TerminalMergeVirtualPair.left.output t = _ from TerminalMergeVirtualPair.left_output _ _]
    exact ordinaryDenseWidthQuery_eval p ord k 0
  have newBytes : (ordinaryDenseTransferFrame k).output t = Input.ofList (⟨W,clocks⟩ : CircuitCode).bits := by
    change (prefixCircuitEmitter TerminalMergeVirtualPair.right width).output t = _
    rw [prefixCircuitEmitter_coded _ width t c (TerminalMergeVirtualPair.right_output _ _),exactWidth]
    rw [show c.clocks = clocks from transferQueryCode_clocks_grouped ..]
  refine ⟨tr.map (Layer.rename (ordinaryDenseTransferPrefix p ord k)),?_,?_,
    ordinaryDenseTransfer_action p ord k tr act⟩
  · change read ((ordinaryDenseTransferFrame k).output t).toList = _ at parsedWide
    rwa [newBytes,Input.toList_ofList] at parsedWide
  · simpa only [depth,List.length_map] using dep

end

end DepthReduction.Uniform.TerminalMergeReceiver
