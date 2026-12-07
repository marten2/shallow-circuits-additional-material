module

public import DepthReduction.Uniform.TerminalMergeCollectedEntry
public import DepthReduction.Manuscript.Relay.Pass

/-! # Origins of the first ordinary operand's old wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Paper.Composition TerminalOrdinaryElimination
  TerminalInput TerminalNamedCut TerminalSeedSerialize SerializedSeedNames TerminalNameFlatten TerminalMergeRecords
  TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n : ℕ} (p : Program (Fin n))

/-- The extra sites of the first merge are the actual relay resource and
its first read-only-elimination copies. The original data register is not
part of either bank. -/
abbrev ordinarySeedExtra := (Relay.resource (ofOrdinary p)).Wire ⊕ Elim.roCopies (orderedRelayChain p)

/-- Match the operative byte order to the manuscript’s relay support. -/
def orderedRelayRegisterEquiv (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (orderedRelayChain p).Register ≃ (relayChain (ofOrdinary p)).Register where
  toFun a := ⟨a.val,orderedRelay_wires p ord ▸ a.property⟩
  invFun a := ⟨a.val,(orderedRelay_wires p ord).symm ▸ a.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Keep each old relay register wire at its original physical site,
and put each read-only copy at its own actual monomial-copy site. -/
def ordinarySeedNameEmbedding (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    Elim.EName (orderedRelayChain p) ↪ ordinarySeedExtra p :=
  ((orderedRelayRegisterEquiv p ord).toEmbedding.trans Function.Embedding.inl).sumMap
    (Function.Embedding.refl _)

/-- The substrate for the first elimination keeps the original data and
relay auxiliary wires as spectators, even when they are absent from banks. -/
def ordinarySeedRetainedState : RoundState :=
  ⟨orderedRelayChain p,Relay.spectators (ofOrdinary p)⟩

/-- Identifies the new collected coordinate order with the full relay and
elimination register before any inactive wires are suppressed. -/
def ordinarySeedPhysicalLayout (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    Fin n ⊕ ordinarySeedExtra p ≃ Elim.NW (ordinarySeedRetainedState p) :=
  (Equiv.sumAssoc (Fin n) (Relay.resource (ofOrdinary p)).Wire (Elim.roCopies (orderedRelayChain p))).symm.trans
    ((Relay.layout (ofOrdinary p)).trans
      (Equiv.sumCongr (orderedRelayRegisterEquiv p ord).symm (Equiv.refl _)) |>.sumCongr (Equiv.refl _))

theorem ordinarySeedPhysicalLayout_data (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (q : Fin n) :
    ordinarySeedPhysicalLayout p ord (.inl q) = .inl (.inr (.inl q)) := rfl

theorem ordinarySeedPhysicalLayout_name (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (a : Elim.EName (orderedRelayChain p)) :
    ordinarySeedPhysicalLayout p ord (.inr (ordinarySeedNameEmbedding p ord a)) =
      Elim.iota (ordinarySeedRetainedState p) a := by
  cases a with
  | inl a =>
    change Sum.inl (Sum.inl ((orderedRelayRegisterEquiv p ord).symm ((orderedRelayRegisterEquiv p ord) a))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  | inr _ => rfl

/-- No runtime choice of relay or copy origin is made. The inactive
spectator summand in the compact ordinary operand is empty. -/
def ordinarySeedOldChart (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) {k : ℕ} (positive : 0 < k) :
    (ordinaryPreparationSet p ord k ⟨0,positive⟩).state.old.Wire ≃
      ((Elim.elimChain (orderedRelayChain p)).Register ⊕ PEmpty) := by
  have same : (ordinaryPreparationSet p ord k ⟨0,positive⟩).state = ordinaryBodyState p := by
    simp only [ordinaryPreparationSet,compactMergeRun_zero]
    rfl
  exact Equiv.cast (congrArg (fun s : RoundState => s.old.Wire) same)

/-- Interpret the compact seed's wires on the full relay and elimination
register rather than on a separate dummy old bank. -/
def ordinarySeedOrigins (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) {k : ℕ} (positive : 0 < k) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨0,positive⟩
    (ops i).state.old.Wire ↪ PreviousSites ops n i (Extra := ordinarySeedExtra p) := by
  intro ops i
  let e : (Elim.elimChain (orderedRelayChain p)).Register ↪ ordinarySeedExtra p :=
    (Function.Embedding.subtype _).trans (ordinarySeedNameEmbedding p ord)
  refine (ordinarySeedOldChart p ord positive).toEmbedding.trans
    ⟨Sum.elim (fun a => .inr (.inr (e a))) PEmpty.elim,?_⟩
  rintro (a|a) (d|d) h
  · exact congrArg Sum.inl (e.injective (Sum.inr.inj (Sum.inr.inj h)))
  · exact d.elim
  · exact a.elim
  · exact a.elim

theorem ordinarySeedOrigins_active (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) {k : ℕ} (positive : 0 < k)
    (a : (Elim.elimChain (orderedRelayChain p)).Register) :
    ordinarySeedOrigins p ord positive ((ordinarySeedOldChart p ord positive).symm (.inl a)) =
      .inr (.inr (ordinarySeedNameEmbedding p ord a.val)) := by
  unfold ordinarySeedOrigins
  rw [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply]
  rfl

theorem ordinarySeedCollectedPlacement_active
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) {k : ℕ} (positive : 0 < k)
    (a : (Elim.elimChain (orderedRelayChain p)).Register) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨0,positive⟩
    let b := ops i
    let v := (ordinarySeedOldChart p ord positive).symm (.inl a)
    collectedRoundPlacement ops n i (ordinarySeedOrigins p ord positive)
      (b.extractionBase b.extracted.fresh (.inl v)) =
      .inr (ordinarySeedNameEmbedding p ord a.val) := by
  intro ops i b v
  rw [collectedRoundPlacement_old,ordinarySeedOrigins_active]
  rfl

/-- Resolve the old wire's true relay/copy descriptor on the original
ordinary tape, including the precise ordered monomial of a copied wire. -/
@[no_expose] def ordinarySeedOldNameQuery : Query :=
  let d := exteriorOldCount.outputDegree
  queryThrough (compactRankNameQuery d (flattenNameTape.comp exteriorInputBanks) (positionQuery d)) ordinaryBodyOperand

theorem ordinarySeedOldNameQuery_eval (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (a : (ordinaryBodyState p).chain.Register) :
    (ordinarySeedOldNameQuery).eval (Input.ofList (encode p).bits) (activeDepthLayout (ordinaryBodyState p).chain a).val =
      ordinaryBodyName p a.val := by
  let c := (ordinaryBodyState p).chain
  let t := mergeTape (emittedEliminatedCuts p) (encodedBanks c (ordinaryBodyName p))
  let i := activeDepthLayout c a
  let d := exteriorOldCount.outputDegree
  have size := exteriorOldCount_eval c (ordinaryBodyName p) (ordinaryBodyName_injective p) (emittedEliminatedCuts p)
  have room : i.val < (t.length+2)^d := i.isLt.trans (size ▸ exteriorOldCount.eval_lt t 0)
  change (compactRankNameQuery d (flattenNameTape.comp exteriorInputBanks) (positionQuery d)).eval
    (ordinaryBodyOperand.output (Input.ofList (encode p).bits)) i.val = _
  rw [show ordinaryBodyOperand.output (Input.ofList (encode p).bits) = t from ordinaryEliminatedRaw_output p ord]
  rw [compactRankOldName_eval d _ c (ordinaryBodyName p) (ordinaryBodyName_injective p)
    (emittedEliminatedCuts p) i.val room i (positionQuery_eval _ _ _ room)]
  simp [i]

/-- The first local input exterior uses a concrete source-determined origin
map. Its declared input width and full Clifford action are verified. -/
theorem ordinarySeedCollectedEntry_read (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    {k : ℕ} (positive : 0 < k) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨0,positive⟩
    let old := ordinarySeedOrigins p ord positive
    let N := CanonicalMergeOldWidth (ops i).state
    ∃ input : Program (Fin N),
      read (((rawPhysicalExteriorCode false 12 exteriorOldCount).comp ordinaryBodyOperand).output
        (Input.ofList (encode p).bits)).toList = some ⟨N,input⟩ ∧
      let placed := input.map (Layer.rename (collectedRoundPlacement ops n i old))
      CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i old) ξ := by
  intro ops i old N
  obtain ⟨input,h,cliff,act⟩ := collectedEntry_read ops n i old
  refine ⟨input,?_,cliff,act⟩
  have tape : ordinaryBodyOperand.output (Input.ofList (encode p).bits) = (ops i).tape :=
    ordinaryCompactRoundEmitter_output p ord 0
  rw [Transducer.comp_output,tape]
  exact h

/-- Put the first local exterior after the actual source-emitted transfer
on the shared seed and permanent resource register. All placements now
come from the original ordinary circuit. -/
theorem ordinarySeedCollectedEntry_afterEmittedTransfer (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k (positive : 0 < k), k ≤ j+1 →
        let ops := ordinaryPreparationSet p ord k
        let i : Fin k := ⟨0,positive⟩
        let old := ordinarySeedOrigins p ord positive
        let N := CanonicalMergeOldWidth (ops i).state
        let runTick := ordinaryTransferTick C E k root
        let A := CollectedAmbient ops n (Extra := ordinarySeedExtra p)
        ∃ (bytes : List Bool) (last : TransferControl)
          (tr : Program (Fin (routedPreparationWidth ops n))) (input : Program (Fin N)),
          TransferExecutor.Runs runTick (.ready .start) bytes (.ready last) ∧ runTick (.ready last) = none ∧
          read bytes = some ⟨routedPreparationWidth ops n,tr⟩ ∧ depth tr = 3 ∧
          read (((rawPhysicalExteriorCode false 12 exteriorOldCount).comp ordinaryBodyOperand).output root).toList =
            some ⟨N,input⟩ ∧
          let entry := input.map (Layer.rename (collectedRoundPlacement ops n i old))
          let ref := (batchResourceTransfer ops n).map (Layer.rename (Function.Embedding.inl : _ ↪ A))
          CliffordProgram (ref ++ entry) ∧ ∀ ξ : Ket A,
            run ((tr.map (Layer.rename (Function.Embedding.inl : _ ↪ A))) ++ entry) ξ =
              run (ref ++ collectedEntryProgram ops n i old) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryTransfer_emits_clean K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k positive hk ops i old N runTick A
  obtain ⟨bytes,last,tr,writes,done,readTr,depthTr,transfer,_⟩ := h p ord shallow k hk
  obtain ⟨input,readIn,cliff,action⟩ := collectedEntry_afterTransfer ops n i old tr transfer
  refine ⟨bytes,last,tr,input,writes,done,readTr,depthTr,?_,cliff,action⟩
  have tape : ordinaryBodyOperand.output root = (ops i).tape := ordinaryCompactRoundEmitter_output p ord 0
  rwa [Transducer.comp_output,tape]

end
end DepthReduction.Uniform.TerminalMergeReceiver
