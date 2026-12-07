module

public import DepthReduction.Uniform.TerminalMergeExitPreParallel
public import DepthReduction.Uniform.TerminalMergeCompactExit

/-! # The 26-clock clean realization of the actual selected exit product -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair
open Paper.Composition TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
open TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The selected four-clock routing program is produced from the source
and uses the old and fresh wires of the real extraction chart. -/
theorem PreparationOperand.compactPre_supported {b : ℕ} {w : Query} (a : PreparationOperand b w) :
    let chart : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
      a.extractionBase a.extracted.fresh
    let ref := (preProg a.state.chain a.state.spectators.Wire).map (Layer.rename chart.toEmbedding)
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      (rawCompactPhysicalPreCode b w).output a.tape = Input.ofList (encode p).bits ∧ depth p = 4 ∧
        (∀ v, Relay.Touches p v → Relay.Touches ref v) ∧ ∀ ξ, run p ξ = run ref ξ := by
  intro chart ref
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let p := physicalCompactPre a.state a.hadamard h rows old inj order
  have chartEq : chart = extractionAmbient a.state h rows order old inj := by
    change a.extractionBase a.extracted.fresh = _
    rw [trace.2]
    rfl
  have bytes := rawCompactPhysicalPreCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  refine ⟨p,bytes,physicalCompactPre_depth ..,?_,?_⟩
  · intro v touch
    change Relay.Touches ((preProg c a.state.spectators.Wire).map (Layer.rename chart.toEmbedding)) v
    rw [chartEq]
    exact physicalCompactPre_touches_abstract a.state a.hadamard h rows old inj order touch
  · intro ξ
    change run p ξ = run ((preProg c a.state.spectators.Wire).map (Layer.rename chart.toEmbedding)) ξ
    rw [chartEq]
    exact physicalCompactPre_run_abstract a.state a.hadamard h rows old inj order ξ

/-- The locally emitted compact pre can be placed on the common collected
chart with support inside its original pre-program. -/
theorem ordinaryExitPre_compact {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k) :
    let ops := ordinaryPreparationSet p ord k
    let a := ops i
    let dest := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i)
    ∃ localProg : Program (Fin (CanonicalMergeOldWidth a.state)),
      read ((rawCompactPhysicalPreCode 12 exteriorOldCount).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,localProg⟩ ∧ depth localProg = 4 ∧
        let q := localProg.map (Layer.rename dest)
        (∀ v, Relay.Touches q v → Relay.Touches (ordinaryPlacedExitPre p ord k i) v) ∧
        ∀ ξ, run q ξ = run (ordinaryPlacedExitPre p ord k i) ξ := by
  intro ops a dest
  let chart : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
    a.extractionBase a.extracted.fresh
  let ref := (preProg a.state.chain a.state.spectators.Wire).map (Layer.rename chart.toEmbedding)
  obtain ⟨q,bytes,dep,uses,act⟩ := a.compactPre_supported
  have refEq : ref.map (Layer.rename dest) = ordinaryPlacedExitPre p ord k i := by
    unfold ref ordinaryPlacedExitPre
    rw [map_rename_rename]
    apply rename_congr
    intro v
    change collectedRoundFrame ops n i _ (chart.symm (chart v)) = collectedRoundFrame ops n i _ v
    rw [Equiv.symm_apply_apply]
  refine ⟨q,?_,dep,?_,?_⟩
  · rw [bytes,Input.toList_ofList,read_encode_bits]
  · intro v used
    obtain ⟨z,hz,rfl⟩ := Relay.touches_rename dest q used
    rw [← refEq]
    obtain ⟨l,hl,g,hg,hw⟩ := uses z hz
    refine ⟨l.rename dest,List.mem_map_of_mem hl,g.rename dest,List.mem_map_of_mem hg,?_⟩
    rw [Gate.support_rename]
    exact Finset.mem_map.mpr ⟨z,hw,rfl⟩
  · intro ξ
    rw [renameRun_congr dest q ref act ξ,refEq]

/-- Every selected gathered exit has a phase-one, clean implementation of
constant depth. The bound includes all pre-routing and output swaps. The
correction circuit is assembled from the exact linear and phase tables. -/
theorem ordinaryExit_compile {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let V := Fintype.card (OrdinaryEntryAmbient p ord k)
    ∃ q : Program (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k)),
      depth q ≤ 26 ∧
        Fintype.card (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k)) ≤
          2*V+(10+V)*V^2 ∧
        ∀ ψ, run q (cleanInput ψ) =
          cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ψ) := by
  apply ordinaryExit_compile_of_compactPre
  intro i
  obtain ⟨q,_,d,s,a⟩ := ordinaryExitPre_compact p ord i
  refine ⟨_,?_,s,a⟩
  exact ((Relay.depth_rename _ _).trans d).le

/-- The compact exit implements the very circuit decoded from the original
source's terminating runtime stream. Its fixed depth is a realization
bound. The terminating trace still emits the ordered serial circuit. -/
theorem ordinaryExit_compile_runtime (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      ∀ k, k ≤ ordinaryMergeRoundCount.eval root 0+1 →
        let W := ordinaryCollectedDenseWidth p ord k
        let V := Fintype.card (OrdinaryEntryAmbient p ord k)
        let step := ordinaryExitTick C E k root
        ∃ (bytes : List Bool) (last : RuntimeExit.Control) (serialExit : Program (Fin W))
            (compact : Program (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k))),
          Runs step (.ready .start) bytes (.ready last) ∧ step (.ready last) = none ∧
            read bytes = some ⟨W,serialExit⟩ ∧ depth compact ≤ 26 ∧
            Fintype.card (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k)) ≤
              2*V+(10+V)*V^2 ∧
            ∀ ψ, run compact (cleanInput ψ) =
              cleanInput (run (serialExit.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ψ) := by
  obtain ⟨C,E,stream⟩ := ordinaryRuntimeExit_exact K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root k valid W V step
  obtain ⟨bytes,last,raw,trace,done,decode,_,action⟩ := stream p ord shallow k valid
  obtain ⟨compact,dep,width,exact_⟩ := ordinaryExit_compile p ord k
  exact ⟨bytes,last,raw,compact,trace,done,decode,dep,width,fun ψ => by rw [exact_,action]⟩


end
end DepthReduction.Uniform.TerminalMergeReceiver
