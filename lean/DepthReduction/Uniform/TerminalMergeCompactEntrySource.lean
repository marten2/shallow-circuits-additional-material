module

public import DepthReduction.Uniform.TerminalMergeCompactEntryDecode
public import DepthReduction.Uniform.TerminalMergeCompactBellEmit
public import DepthReduction.Uniform.TerminalMergeCollectedPhysicalRead

/-! # The three-clock local Clifford decodes from the ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace PreparationOperand

theorem readCompactEntryOnExtraction {b : ℕ} {w : Query} (a : PreparationOperand b w) :
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawCompactPhysicalEnterCode b w).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,p⟩ ∧ depth p = 3 ∧
      ∀ ξ : Ket (a.state.old.Wire ⊕ a.resource),
        run p (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh)
            (run (ι := Wl a.state.chain a.state.spectators.Wire)
              (enterProg a.state.chain a.state.spectators.Wire) ξ) := by
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let p := physicalCompactEnter a.state h rows old inj a.hadamard a.noReadOnly
  have bytes := rawCompactPhysicalEnterCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  have clocks : compactExteriorInputClocks a.state h old inj = (encode p).clocks :=
    (physicalCompactEnter_clocks a.state h rows old inj a.hadamard a.noReadOnly).symm
  change (rawCompactPhysicalEnterCode b w).output a.tape = _ at bytes
  rw [clocks] at bytes
  have emitted : (rawCompactPhysicalEnterCode b w).output a.tape = Input.ofList (encode p).bits := bytes
  refine ⟨p,?_,rfl,?_⟩
  · rw [emitted,Input.toList_ofList,read_encode_bits]
  · intro ξ
    rw [trace.2]
    exact (physicalCompactEnter_run a.state h rows old inj a.hadamard a.noReadOnly _).trans
      (exteriorEnterOnExtractionChart_action a.state h rows (factorExpandedBanks_perm h) old inj ξ)

end PreparationOperand

/-- Select the actual ordinary round and read its compact input program.
The byte count and action are established on the same extraction chart. -/
theorem ordinaryCompactEntryAt_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    let a := (ordinaryPreparationSet p ord k) i
    let root := Input.ofList (encode p).bits
    ∃ q : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output (operandTapeAt root i.val)).toList =
        some ⟨CanonicalMergeOldWidth a.state,q⟩ ∧ depth q = 3 ∧
      ∀ ξ : Ket (a.state.old.Wire ⊕ a.resource),
        run q (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh)
            (run (ι := Wl a.state.chain a.state.spectators.Wire)
              (enterProg a.state.chain a.state.spectators.Wire) ξ) := by
  intro a root
  rw [show operandTapeAt root i.val = a.tape from ordinaryCompactRoundEmitter_output p ord i.val]
  exact a.readCompactEntryOnExtraction

@[no_expose] def ordinaryCompactLocalEntryEmitter (i : ℕ) : Transducer :=
  (rawCompactPhysicalEnterCode 12 exteriorOldCount).comp (compactRoundEmitter ordinaryBodyOperand i)

/-- Source-derived relocation of a compact entry to permanent numeric addresses. -/
@[no_expose] def ordinaryDenseCompactEntryEmitter (k i : ℕ) : Transducer :=
  let localCode := ordinaryCompactLocalEntryEmitter i
  routeCircuit localCode (ordinaryDenseWidthQuery k) (ordinaryDenseRoutePort localCode k i)

theorem ordinaryDenseCompactEntryEmitter_workspace (k i : ℕ) :
    ∃ C, ∀ L, (ordinaryDenseCompactEntryEmitter k i).workspaceBits L ≤ C*Nat.clog 2 (L+2) :=
  ⟨_,(ordinaryDenseCompactEntryEmitter k i).workspaceBits_le⟩

/-- The selected three-clock Clifford entry emitted on global numeric wires.
Both the local circuit and its port addresses are read from the ordinary
source. The family length and selected round are code indices. -/
theorem ordinaryDenseCompactEntry_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let old := ordinaryCollectedRoundOrigins p ord k i
    let W := ordinaryCollectedDenseWidth p ord k
    let globalCode := ordinaryDenseCompactEntryEmitter k i.val
    ∃ (q : Program (Fin W)),
      read (globalCode.output root).toList = some ⟨W,q⟩ ∧ depth q = 3 ∧
      ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
        run (collectedEntryProgram ops n i old) ξ := by
  intro root ops old W globalCode
  let localCode := ordinaryCompactLocalEntryEmitter i.val
  obtain ⟨localProg,hread,hdepth,action⟩ := ordinaryCompactEntryAt_read p ord i
  have parsed : read (localCode.output root).toList =
      some ⟨CanonicalMergeOldWidth (ops i).state,localProg⟩ := by
    simpa only [localCode,ordinaryCompactLocalEntryEmitter,Transducer.comp_output,operandTapeAt] using hread
  obtain ⟨address,numbered,chart⟩ := ordinaryDenseEmitterRoute_read p ord i localCode parsed
  refine ⟨localProg.map (Layer.rename address),numbered,by simpa [depth] using hdepth,?_⟩
  let a := ops i
  let e : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
    a.extractionBase a.extracted.fresh
  let right := enterProg a.state.chain a.state.spectators.Wire
  let f := collectedRoundPlacement ops n i old
  have localAct (ψ : Ket (Fin (CanonicalMergeOldWidth a.state))) :
      run localProg ψ = run (right.map (Layer.rename e.toEmbedding)) ψ := by
    let ξ := relabel e.symm ψ
    have same := (action ξ).trans (rename_run e right ξ).symm
    rwa [Kernels.relabel_relabel_symm] at same
  intro ξ
  rw [map_rename_rename,chart,renameRun_congr f localProg _ localAct ξ,map_rename_rename]
  unfold collectedEntryProgram
  congr 1
  apply rename_congr
  intro v
  change collectedRoundFrame ops n i old (e.symm (e v)) = collectedRoundFrame ops n i old v
  rw [Equiv.symm_apply_apply]

end

end DepthReduction.Uniform.TerminalMergeReceiver
