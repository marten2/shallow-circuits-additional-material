module

public import DepthReduction.Efficient.InterleavedRestoration141
public import DepthReduction.Efficient.FastChoi7
public import DepthReduction.Efficient.FoldedCliffordTurn

/-! # Interleaved restoration with Cuts 1, 2, 3 and phase-general Choi schedules (`FastChoi7`)

Generalizes `InterleavedRestoration141` from unit-phase `ChoiSchedule` to
`ChoiSchedulePhase choiDepth` (allowing a unit global phase `ζ`, `‖ζ‖ = 1`),
plugging in `Relay.prepareResources7` (`fastChoi7Schedule : ChoiSchedulePhase 7`)
to lower the Choi preparation floor from `26 + 3 = 29` to `7 + 3 = 10` layers.

Key theorems:
- `Turn.ChoiSchedulePhase`, `Turn.fastChoi7Schedule : ChoiSchedulePhase 7`
- `Turn.run_with_relocated_cleanup_phase_core` / `run_with_relocated_cleanup_fast_core`
- `Pivots.NamedClocks.compile_with_factories_phase` / `compile_with_factories_fast`
- `Turn.compile_folded_pass_phase` / `compile_folded_pass_fast` (arbitrary `Active`
  targets, no `HadamardOnly` or `ss.length ≤ 3` restriction)
- `Turn.certified_clock_turn_phase` / `certified_clock_turn_fast`
- `Turn.certified_terminal_factories_phase_with` / `certified_terminal_factories_fast_with`
- `CliffordTurn.certified_clifford_clock_turn_phase` / `certified_clifford_clock_turn_fast`

Universal depth bound with `fastChoi7Schedule`:
`depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) + max 8 budget`
(e.g., `99` layers at `budget = 23, n = 6`, `111` layers at `budget = 23, n = 8`). -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Paper Paper.Composition Paper.Restoration NativeBank
open DepthReduction.Efficient.PivotRelayOverlap
open DepthReduction.Efficient.Relay.EntrancePrefill
open DepthReduction.Efficient.Relay.ExitPrefill
open DepthReduction.Efficient.Relay.Overlap141

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

/-- Any circuit preparing both Choi states of an exterior pair `s` within
`choiDepth` layers up to a unit global phase `ζ` (`‖ζ‖ = 1`). -/
structure ChoiSchedulePhase (choiDepth : ℕ) where
  prep : ∀ {n : ℕ} (s : Relay.Exterior n), Program s.Scratch
  depth_le : ∀ {n : ℕ} (s : Relay.Exterior n), depth (prep s) ≤ choiDepth
  exact : ∀ {n : ℕ} (s : Relay.Exterior n),
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Circuit.run (prep s) (Relay.vacuum s.Scratch) =
        ζ • Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)

/-- Lift an exact (phase-1) `ChoiSchedule` into `ChoiSchedulePhase`. -/
def ChoiSchedule.toPhase {choiDepth : ℕ} (c : ChoiSchedule choiDepth) :
    ChoiSchedulePhase choiDepth where
  prep s := c.prep s
  depth_le s := c.depth_le s
  exact s := ⟨1, by simp, by simp [c.exact s]⟩

/-- 7-layer Choi schedule using `Relay.prepareResources7` (`FastChoi7`). -/
def fastChoi7Schedule : ChoiSchedulePhase 7 where
  prep s := Relay.prepareResources7 s
  depth_le s := (Relay.prepare_resources7_depth s).le
  exact s := Relay.prepare_resources7_exact s

private theorem relabel_cancel_phase {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_scale_phase {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

private theorem tensor_smul_right_phase {A B : Type} (z : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor ψ (z • φ) = z • tensor ψ φ := by
  funext x
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vacuum_pair_phase (A B : Type) [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext x
  cases x <;> rfl

private theorem padded_relabel_phase {L A B : Type} [Fintype A] [Fintype B]
    (e : L ⊕ A ≃ L ⊕ B) (fixed : ∀ x, e (.inl x) = .inl x) (ψ : Ket L) :
    relabel e (cleanInput ψ) = cleanInput ψ := by
  have data (w : L ⊕ B → Bool) : (w ∘ e) ∘ Sum.inl = w ∘ Sum.inl :=
    funext fun x => congrArg w (fixed x)
  have zero (w : L ⊕ B → Bool) : (∀ a : A, w (e (.inr a)) = false) ↔ ∀ b : B, w (.inr b) = false := by
    constructor
    · intro h b
      obtain ⟨a, ha⟩ := e.surjective (.inr b)
      cases a with
      | inl l => rw [fixed] at ha; cases ha
      | inr a => exact ha ▸ h a
    · intro h a
      obtain ⟨b, hb⟩ := Relay.fixed_right e fixed a
      rw [hb]
      exact h b
  funext w
  simp only [relabel, cleanInput, data, Function.comp_apply, zero]

private def oldFirstPhase {L R W K : Type} (e : L ⊕ R ≃ W) :
    W ⊕ (W ⊕ K) ≃ L ⊕ (R ⊕ (W ⊕ K)) :=
  ((Equiv.sumAssoc W W K).symm.trans ((Equiv.sumCongr (Equiv.sumComm W W) (Equiv.refl K)).trans
    (Equiv.sumAssoc W W K))).trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumAssoc L R _))

private theorem pack_returned_phase {L R W K : Type} [Fintype R] [Fintype W] [Fintype K]
    (e : L ⊕ R ≃ W) (ψ : Ket L) :
    relabel (oldFirstPhase (K := K) e)
      (tensor (Relay.vacuum W) (tensor (relabel e (tensor ψ (Relay.vacuum R))) (Relay.vacuum K))) =
      cleanInput ψ := by
  rw [clean_tensor, ← show Relay.vacuum (R ⊕ (W ⊕ K)) = NativeBank.basis _ from rfl,
    vacuum_pair_phase R (W ⊕ K), vacuum_pair_phase W K]
  have new (w : W) : oldFirstPhase (K := K) e (.inl w) = .inr (.inr (.inl w)) := rfl
  have data (l : L) : oldFirstPhase (K := K) e (.inr (.inl (e (.inl l)))) = .inl l := by
    simp [oldFirstPhase]
  have resources (r : R) : oldFirstPhase (K := K) e (.inr (.inl (e (.inr r)))) = .inr (.inl r) := by
    simp [oldFirstPhase]
  have rest (k : K) : oldFirstPhase e (.inr (.inr k)) = .inr (.inr (.inr k)) := rfl
  funext x
  simp only [relabel, tensor, Function.comp_def, new, data, resources, rest]
  ring

private theorem exitClocks_padRight_phase {A : Type} [DecidableEq A] {p : Program A}
    (hc : Factory.Schedule.TreeClock.ExitClocks p) (k : ℕ) :
    Factory.Schedule.TreeClock.ExitClocks (p ++ List.replicate k idle) := by
  constructor
  · simpa only [tick_padRight] using hc.firstT
  · simpa only [tick_padRight] using hc.secondHClear
  · simpa only [tick_padRight] using hc.thirdClear

private theorem cleanup_on_tensor_phase {L R W : Type} [DecidableEq L] [DecidableEq R]
    [Fintype W] [DecidableEq W] (s : Relay.Exterior (Fintype.card W)) (e : L ⊕ R ≃ W)
    (p : Program R) (ψ : Ket L) (ρ : Ket R) (η : Ket (W ⊕ Relay.HandoffRest s)) :
    let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
    let f := r.trans (Fintype.equivFin W).toEmbedding
    let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
      (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
    Circuit.run (livePrefix s (p.map (Layer.rename f))) (tensor (relabel e (tensor ψ ρ)) η) =
      tensor (relabel e (tensor ψ (Circuit.run p ρ))) η := by
  let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
  let f := r.trans (Fintype.equivFin W).toEmbedding
  let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
    (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
  have same : f.trans (Fintype.equivFin W).symm.toEmbedding = r := by
    ext i
    exact Equiv.symm_apply_apply _ _
  have pad : parallel ([] : Program L) p = p.map (Layer.rename Function.Embedding.inr) := by
    simp [parallel, parallelLayer, idle, Layer.rename]
  have mapped : (p.map (Layer.rename f)).map (Layer.rename (Fintype.equivFin W).symm.toEmbedding) =
      (parallel ([] : Program L) p).map (Layer.rename e.toEmbedding) := by
    simp [pad, List.map_map, Function.comp_def, rename_layer_trans, same, r]
  change Circuit.run (livePrefix s (p.map (Layer.rename f))) (tensor (relabel e (tensor ψ ρ)) η) = _
  rw [livePrefix, mapped, parallel_run, rename_run, parallel_run, run_nil, run_nil]

private theorem entry_on_tensor_phase {L R W : Type} [DecidableEq L] [DecidableEq R]
    [Fintype W] [DecidableEq W] (s : Relay.Exterior (Fintype.card W)) (e : L ⊕ R ≃ W)
    (p : Program R) (ψ : Ket L) (ρ : Ket R) (η : Ket s.Scratch) :
    let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
    let f := r.trans (Fintype.equivFin W).toEmbedding
    let namedEntry := (entryPair s).trans (numbering s).symm.toEmbedding
    Circuit.run ((p.map (Layer.rename f)).map (Layer.rename (liveOf namedEntry)))
      (tensor (relabel e (tensor ψ ρ)) η) =
      tensor (relabel e (tensor ψ (Circuit.run p ρ))) η := by
  let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
  let f := r.trans (Fintype.equivFin W).toEmbedding
  let namedEntry := (entryPair s).trans (numbering s).symm.toEmbedding
  have embEq : f.trans (liveOf namedEntry) = r.trans Function.Embedding.inl := by
    ext i
    simp [f, r, liveOf, namedEntry, entryPair_inl, numbering]
  have pad : parallel ([] : Program L) p = p.map (Layer.rename Function.Embedding.inr) := by
    simp [parallel, parallelLayer, idle, Layer.rename]
  have padLeft (q : Program W) : parallel q ([] : Program s.Scratch) =
      q.map (Layer.rename Function.Embedding.inl) := by
    have layerEq (l : Layer W) :
        parallelLayer l (idle : Layer s.Scratch) = l.rename Function.Embedding.inl := by
      apply layer_eq
      simp [parallelLayer, idle, Layer.rename]
    cases q with
    | nil => rfl
    | cons l q => simp only [parallel, List.map_cons, layerEq]
  have mapped : (p.map (Layer.rename f)).map (Layer.rename (liveOf namedEntry)) =
      parallel ((parallel ([] : Program L) p).map (Layer.rename e.toEmbedding)) ([] : Program s.Scratch) := by
    rw [pad, padLeft, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply, rename_layer_trans, embEq, r]
  change Circuit.run ((p.map (Layer.rename f)).map (Layer.rename (liveOf namedEntry))) _ = _
  rw [mapped, parallel_run, rename_run, parallel_run, run_nil, run_nil]

/-- Unified Cut 1 + exit-boundary engine, parameterized by any core schedule
`(Lout, coreOut, coreBody)` and any phase-general `ChoiSchedulePhase choiDepth`. -/
theorem run_with_relocated_cleanup_phase_core {L R W : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (choiDepth : ℕ) (choi : ChoiSchedulePhase choiDepth)
    (e : L ⊕ R ≃ W) (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) (choiDepth + 3)) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (undo : Circuit.run unprep ρ = Relay.vacuum R)
    (left mid right : Program W) (leftCliff : GeneralClifford.IsClifford left)
    (rightCliff : GeneralClifford.IsClifford right)
    (Lout : (Relay.numberedExteriors left right leftCliff rightCliff).Physical ≃
      Fin (Fintype.card W) ⊕ (Fin (Fintype.card W) ⊕
        Relay.HandoffRest (Relay.numberedExteriors left right leftCliff rightCliff)))
    (hOld : ∀ i, Lout (.inl i) = .inr (.inl i))
    (coreOut : Relay.Core (Fintype.card W) ↪
      (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (hLive : ∀ i, Lout (coreOut (.inr (.inl (.inl i)))) = .inl i)
    (coreBody : Program (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (coreExact : ∀ ψ : Ket (Fin (Fintype.card W)),
      relabel Lout (Circuit.run ([enterBell0 _] ++ coreBody ++ [Relay.flipLayer.rename coreOut])
        ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ)) =
      relabel (Relay.numberedExteriors left right leftCliff rightCliff).handoffLayout
        (Circuit.run ((Relay.numberedExteriors left right leftCliff rightCliff).handoff
          (GeneralClifford.numbered mid))
          ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ)))
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (exactAction : ∀ ψ, β • Circuit.run right (Circuit.run mid (Circuit.run left
      (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) = relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q U ∧
      depth q = max (depth prep) (choiDepth + 3) + depth coreBody + max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200 * (Fintype.card W) ^ 2 + 47 * Fintype.card W := by
  let s := Relay.numberedExteriors left right leftCliff rightCliff
  let B := max (depth prep) (choiDepth + 3)
  have hB3 : 3 ≤ B := by dsimp [B]; omega
  let prepPadded := prep ++ List.replicate (B - depth prep) idle
  have hPrepPadLen : depth prepPadded = B := by
    simp only [prepPadded, depth, List.length_append, List.length_replicate, B]; omega
  have hPrepPadRun : Circuit.run prepPadded (Relay.vacuum R) = Circuit.run prep (Relay.vacuum R) :=
    run_padRight prep _ _
  let pSufR : EntranceSuffix prepPadded :=
    EntranceSuffix.ofEntranceClocks hB3 hPrepPadLen (prepClocks.padRight _)
  let unprepPadded := unprep ++ List.replicate (3 - depth unprep) idle
  have hUnprepPadLen : depth unprepPadded = max 3 (depth unprep) := by
    simp only [unprepPadded, depth, List.length_append, List.length_replicate]; omega
  have hUnprepPadRun : Circuit.run unprepPadded ρ = Relay.vacuum R := by
    rw [run_padRight]; exact undo
  let exPrefR : CleanupPrefix unprepPadded :=
    CleanupPrefix.ofExitClocks (exitClocks_padRight_phase exitClocks _) (by rw [hUnprepPadLen]; omega)
  let a : Register := ⟨R ⊕ s.Scratch, inferInstance, inferInstance⟩
  let E := (Equiv.sumAssoc L R s.Scratch).symm.trans (Equiv.sumCongr e (Equiv.refl s.Scratch))
  let namedLout : W ⊕ s.Scratch ≃ W ⊕ (W ⊕ Relay.HandoffRest s) :=
    (numbering s).trans (Lout.trans (unnumberOutput s))
  let exit := E.trans namedLout
  let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
    (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
  let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
  let f := r.trans (Fintype.equivFin W).toEmbedding
  let pSuf := pSufR.rename f
  let c := exPrefR.rename f
  let namedEntry : (Fin (Fintype.card W) ⊕ Fin (Fintype.card W)) ↪ W ⊕ s.Scratch :=
    (entryPair s).trans (numbering s).symm.toEmbedding
  let namedCoreOut : Relay.Core (Fintype.card W) ↪ W ⊕ s.Scratch :=
    coreOut.trans (numbering s).symm.toEmbedding
  let preEarly := parallel ([] : Program L) (parallel pSufR.prefixProg (choi.prep s))
  let enBound := entranceBoundary namedEntry pSuf.selected pSuf.first pSuf.second pSuf.third
    pSuf.separate pSuf.phase
  let namedCore := coreBody.map (Layer.rename (numbering s).symm.toEmbedding)
  let exBound := boundary namedCoreOut c.selected c.first c.second c.third c.phase c.separate
  let middleFolded := (enBound ++ namedCore ++ exBound).map (Layer.rename E.symm.toEmbedding)
  let post := (Relay.selectiveReturn e.symm exPrefR.rest (Relay.retireHandoff s)).map
    (Layer.rename exit.symm.toEmbedding)
  let earlyOut : Program R := [exPrefR.first, exPrefR.second, exPrefR.third]
  let ρ' := Circuit.run earlyOut ρ
  have finishes : Circuit.run exPrefR.rest ρ' = Relay.vacuum R := by
    rw [← run_append]
    exact (congrArg (fun q => Circuit.run q ρ) exPrefR.tape).symm.trans hUnprepPadRun
  obtain ⟨ζ, ζunit, hChoiExact⟩ := choi.exact s
  obtain ⟨γ, γunit, relayPrepared⟩ := s.prepare_exact
  have nonzero : β ≠ 0 := by intro h; simp [h] at βunit
  refine ⟨a, preEarly ++ middleFolded ++ post,
    ⟨ζ * (γ * β⁻¹), by rw [norm_mul, norm_mul, norm_inv, ζunit, γunit, βunit, inv_one, mul_one, one_mul], ?_⟩,
    ?_, ?_⟩
  · intro ψ
    have readyEarly : Circuit.run preEarly (cleanInput ψ) =
        ζ • tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
          (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) := by
      change Circuit.run (parallel ([] : Program L) (parallel pSufR.prefixProg (choi.prep s))) (cleanInput ψ) = _
      rw [clean_tensor, show (basis fun _ : R ⊕ s.Scratch => false) = Relay.vacuum (R ⊕ s.Scratch) from rfl,
        vacuum_pair_phase, parallel_run, parallel_run, run_nil, hChoiExact,
        tensor_smul_right_phase, tensor_smul_right_phase]
    have renamed (ξ : Ket R) (η : Ket s.Scratch) :
        relabel E (tensor ψ (tensor ξ η)) = tensor (relabel e (tensor ψ ξ)) η := by
      funext x; exact (mul_assoc ..).symm
    have hLayoutPrefix (p : Program (Fin (Fintype.card W))) :
        p.map (Layer.rename (liveInto namedCoreOut)) =
          (livePrefix s p).map (Layer.rename namedLout.symm.toEmbedding) := by
      have pad (q : Program W) : parallel q ([] : Program (W ⊕ Relay.HandoffRest s)) =
          q.map (parallelLayer · idle) := by cases q <;> rfl
      simp only [livePrefix, pad, List.map_map]
      apply List.map_congr_left
      intro l _
      apply layer_eq
      simp only [Function.comp_apply, parallelLayer, Layer.rename, idle, List.map_nil,
        List.append_nil, List.map_map]
      apply List.map_congr_left
      intro g _
      simp only [Function.comp_apply, rename_trans]
      apply congrArg (fun emb : Fin (Fintype.card W) ↪ (W ⊕ s.Scratch) => g.rename emb)
      ext i
      apply namedLout.injective
      change (unnumberOutput s) (Lout ((numbering s) ((numbering s).symm (coreOut (.inr (.inl (.inl i))))))) = _
      rw [Equiv.apply_symm_apply, hLive i]
      simp [unnumberOutput]
    have namedCoreAction (χ : Ket W) :
        relabel namedLout
          (Circuit.run ([(Relay.RailDelay.copyLayer Finset.univ).rename namedEntry] ++ namedCore ++
            [Relay.flipLayer.rename namedCoreOut])
            (tensor χ (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))) =
        γ • tensor (Circuit.run right (Circuit.run mid (Circuit.run left χ)))
          (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      let numE := numbering s
      let eW := Fintype.equivFin W
      have renProg :
          [(Relay.RailDelay.copyLayer Finset.univ).rename namedEntry] ++ namedCore ++
            [Relay.flipLayer.rename namedCoreOut] =
          ([enterBell0 s] ++ coreBody ++ [Relay.flipLayer.rename coreOut]).map
            (Layer.rename numE.symm.toEmbedding) := by
        simp only [namedCore, namedCoreOut, enterBell0, List.map_append, List.map_cons,
          List.map_nil, rename_layer_trans, numE, namedEntry]
      have inp : relabel numE (tensor χ (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) =
          γ • s.prepared (relabel eW χ) := by
        have hprep := relayPrepared (relabel eW χ)
        rw [show s.prepare = parallel [] (Relay.prepareResources s) from rfl, clean_tensor,
          parallel_run, run_nil] at hprep
        exact hprep
      have returned (q : Program s.Physical) (v : Ket (W ⊕ s.Scratch)) :
          relabel numE (Circuit.run (q.map (Layer.rename numE.symm.toEmbedding)) v) =
            Circuit.run q (relabel numE v) := by
        have cancelRight (u : Ket s.Physical) : relabel numE (relabel numE.symm u) = u := by
          simpa only [Equiv.symm_symm] using relabel_cancel_phase numE.symm u
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel_phase numE v]
        rw [rename_run, cancelRight]
      rw [renProg]
      change relabel (unnumberOutput s) (relabel Lout (relabel numE
        (Circuit.run (([enterBell0 s] ++ coreBody ++ [Relay.flipLayer.rename coreOut]).map
          (Layer.rename numE.symm.toEmbedding)) _))) = _
      rw [returned, inp, ← linearRun_apply, map_smul, linearRun_apply,
        relabel_scale_phase, relabel_scale_phase, coreExact (relabel eW χ), s.handoff_factorization]
      have renAct (p : Program W) (φ : Ket W) :
          Circuit.run (GeneralClifford.numbered p) (relabel eW φ) = relabel eW (Circuit.run p φ) :=
        rename_run ..
      change γ • relabel (unnumberOutput s)
        (tensor (Circuit.run (GeneralClifford.numbered right)
            (Circuit.run (GeneralClifford.numbered mid)
              (Circuit.run (GeneralClifford.numbered left) (relabel eW χ))))
          (tensor (Relay.vacuum (Fin (Fintype.card W))) (Relay.handoffResidual s))) = _
      rw [renAct, renAct, renAct]
      congr 1
      have zeroW : relabel eW.symm (Relay.vacuum (Fin (Fintype.card W))) = Relay.vacuum W := by
        classical
        funext w
        have h : w ∘ eW.symm = (fun _ => false) ↔ w = fun _ => false := by
          constructor
          · intro h; funext i; simpa [Function.comp_apply] using congrFun h (eW i)
          · rintro rfl; rfl
        simp [relabel, Relay.vacuum, basis, h]
      change tensor (relabel eW.symm (relabel eW (Circuit.run right (Circuit.run mid (Circuit.run left χ)))))
        (tensor (relabel eW.symm (Relay.vacuum (Fin (Fintype.card W)))) (Relay.handoffResidual s)) = _
      rw [relabel_cancel_phase eW, zeroW]
    have coreOutState :
        relabel exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (ζ * (γ * β⁻¹)) • tensor (relabel e (tensor (U ψ) ρ'))
            (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      rw [readyEarly, ← linearRun_apply, map_smul, linearRun_apply, relabel_scale_phase,
        show (ζ * (γ * β⁻¹)) • _ = ζ • ((γ * β⁻¹) • _) from (smul_smul ..).symm]
      congr 1
      have unscale :
          Circuit.run right (Circuit.run mid (Circuit.run left
            (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
            β⁻¹ • relabel e (tensor (U ψ) ρ) := by
        rw [← exactAction ψ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
      rw [← relabel_cancel_phase E (tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))), renamed]
      change relabel exit (Circuit.run ((enBound ++ namedCore ++ exBound).map (Layer.rename E.symm.toEmbedding)) _) = _
      rw [rename_run, show exit = E.trans namedLout from rfl]
      change relabel namedLout (relabel E (relabel E.symm _)) = _
      rw [show ∀ v : Ket (W ⊕ s.Scratch), relabel E (relabel E.symm v) = v from relabel_cancel_phase E.symm]
      change relabel namedLout (Circuit.run (enBound ++ namedCore ++ exBound) _) = _
      rw [run_append, run_append, entranceBoundary_exact namedEntry pSuf.selected pSuf.first
        pSuf.second pSuf.third pSuf.separate pSuf.safe pSuf.phase,
        boundary_exact namedCoreOut c.selected c.first c.second c.third c.phase c.separate c.safe]
      have entryEval :
          Circuit.run ([pSuf.first, pSuf.second, pSuf.third].map (Layer.rename (liveOf namedEntry)))
            (tensor (relabel e (tensor ψ (Circuit.run pSufR.prefixProg (Relay.vacuum R))))
              (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) =
          tensor (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R))))
            (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)) := by
        have hMap : [pSuf.first, pSuf.second, pSuf.third] =
            [pSufR.first, pSufR.second, pSufR.third].map (Layer.rename f) := rfl
        rw [hMap, entry_on_tensor_phase s e [pSufR.first, pSufR.second, pSufR.third] ψ
          (Circuit.run pSufR.prefixProg (Relay.vacuum R))]
        rw [← run_append, ← pSufR.tape, hPrepPadRun]
      rw [run_append, entryEval]
      rw [hLayoutPrefix [c.first, c.second, c.third]]
      change relabel namedLout (Circuit.run
        ([Relay.flipLayer.rename namedCoreOut] ++
          (livePrefix s [c.first, c.second, c.third]).map (Layer.rename namedLout.symm.toEmbedding)) _) = _
      rw [run_append]
      have placedOut (χ : Ket (W ⊕ s.Scratch)) :
          relabel namedLout (Circuit.run
            ((livePrefix s [c.first, c.second, c.third]).map (Layer.rename namedLout.symm.toEmbedding)) χ) =
            Circuit.run (livePrefix s [c.first, c.second, c.third]) (relabel namedLout χ) := by
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel_phase namedLout χ]
        rw [rename_run]
        simpa only [Equiv.symm_symm] using relabel_cancel_phase namedLout.symm _
      rw [placedOut, ← run_append, ← run_append, ← List.append_assoc, namedCoreAction, unscale]
      have moveFactor (η : Ket (W ⊕ Relay.HandoffRest s)) (χ : Ket W) :
          tensor (β⁻¹ • χ) η = β⁻¹ • tensor χ η := by
        funext x; simp only [tensor, Pi.smul_apply, smul_eq_mul]; ring
      rw [moveFactor, ← linearRun_apply, map_smul, map_smul, linearRun_apply, smul_smul]
      congr 1
      have hMapOut : [c.first, c.second, c.third] = earlyOut.map (Layer.rename f) := rfl
      rw [hMapOut]
      exact cleanup_on_tensor_phase s e earlyOut (U ψ) ρ _
    have returnAction :
        Circuit.run post (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (ζ * (γ * β⁻¹)) • relabel exit.symm
            (tensor (Relay.vacuum W)
              (tensor (relabel e (tensor (U ψ) (Relay.vacuum R)))
                (Relay.vacuum (Relay.HandoffRest s)))) := by
      conv_lhs => arg 2; rw [← relabel_cancel_phase exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))), coreOutState]
      change Circuit.run ((Relay.selectiveReturn e.symm exPrefR.rest (Relay.retireHandoff s)).map
        (Layer.rename exit.symm.toEmbedding)) _ = _
      have ret := Relay.selective_return_exact e.symm exPrefR.rest (Relay.retireHandoff s) (U ψ) ρ'
        (Relay.handoffResidual s) finishes (Relay.retire_handoff_exact s)
      rw [Equiv.symm_symm] at ret
      rw [rename_run, ← linearRun_apply, map_smul, linearRun_apply, ret, relabel_scale_phase]
    rw [run_append, run_append, returnAction]
    have ecomp : ∀ x : L, ((oldFirstPhase (K := Relay.HandoffRest s) e).symm.trans exit.symm) (.inl x) = .inl x := by
      intro x
      apply exit.injective
      change exit (exit.symm ((oldFirstPhase e).symm (.inl x))) = exit (.inl x)
      rw [Equiv.apply_symm_apply]
      change Sum.inr (Sum.inl (e (.inl x))) = (unnumberOutput s) (Lout (.inl (Fintype.equivFin W (e (.inl x)))))
      rw [hOld]
      simp [unnumberOutput]
    congr 1
    let returned := tensor (Relay.vacuum W)
      (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))
    change relabel exit.symm returned = _
    rw [← relabel_cancel_phase (oldFirstPhase (K := Relay.HandoffRest s) e) returned, pack_returned_phase]
    exact padded_relabel_phase _ ecomp _
  · have hPreLen : depth pSufR.prefixProg = B - 3 := by
      have h := pSufR.prefix_depth
      rw [hPrepPadLen] at h; omega
    have hPreEarly : depth preEarly = B - 3 := by
      change depth (parallel ([] : Program L) (parallel pSufR.prefixProg (choi.prep s))) = _
      rw [parallel_depth, parallel_depth, show depth ([] : Program L) = 0 from rfl, Nat.zero_max, hPreLen]
      have hChoi := choi.depth_le s
      have : choiDepth ≤ B - 3 := by dsimp [B]; omega
      omega
    have hMidFold : depth middleFolded = 3 + depth coreBody + 3 := by
      rw [show depth middleFolded = depth (enBound ++ namedCore ++ exBound) from List.length_map _]
      have dEn : depth enBound = 3 := entranceBoundary_depth ..
      have dEx : depth exBound = 3 := boundary_depth ..
      have dCore : depth namedCore = depth coreBody := List.length_map _
      simp only [depth, List.length_append] at *
      omega
    have hPost : depth post = max 5 (depth exPrefR.rest) := by
      have hren : depth post = depth (Relay.selectiveReturn e.symm exPrefR.rest (Relay.retireHandoff s)) :=
        List.length_map _
      rw [hren, Relay.selective_return_depth, Relay.retire_handoff_depth]
      omega
    have hRest : depth exPrefR.rest + 3 = max 3 (depth unprep) := by
      have h := exPrefR.rest_depth
      rw [hUnprepPadLen] at h; exact h
    calc
      depth (preEarly ++ middleFolded ++ post) = depth preEarly + depth middleFolded + depth post := by
        simp only [depth, List.length_append]
      _ = B + depth coreBody + max 8 (depth unprep) := by
        rw [hPreEarly, hMidFold, hPost]; omega
  · change Fintype.card (L ⊕ (R ⊕ s.Scratch)) ≤ _
    let numbered := Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl s.Scratch)
    rw [Fintype.card_congr (E.trans numbered)]
    exact s.total_width

/-- Fast 7-layer Choi specialization of `run_with_relocated_cleanup_phase_core`
(`choiDepth = 7`, floor `choiDepth + 3 = 10`). -/
theorem run_with_relocated_cleanup_fast_core {L R W : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (e : L ⊕ R ≃ W) (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) 10) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (undo : Circuit.run unprep ρ = Relay.vacuum R)
    (left mid right : Program W) (leftCliff : GeneralClifford.IsClifford left)
    (rightCliff : GeneralClifford.IsClifford right)
    (Lout : (Relay.numberedExteriors left right leftCliff rightCliff).Physical ≃
      Fin (Fintype.card W) ⊕ (Fin (Fintype.card W) ⊕
        Relay.HandoffRest (Relay.numberedExteriors left right leftCliff rightCliff)))
    (hOld : ∀ i, Lout (.inl i) = .inr (.inl i))
    (coreOut : Relay.Core (Fintype.card W) ↪
      (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (hLive : ∀ i, Lout (coreOut (.inr (.inl (.inl i)))) = .inl i)
    (coreBody : Program (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (coreExact : ∀ ψ : Ket (Fin (Fintype.card W)),
      relabel Lout (Circuit.run ([enterBell0 _] ++ coreBody ++ [Relay.flipLayer.rename coreOut])
        ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ)) =
      relabel (Relay.numberedExteriors left right leftCliff rightCliff).handoffLayout
        (Circuit.run ((Relay.numberedExteriors left right leftCliff rightCliff).handoff
          (GeneralClifford.numbered mid))
          ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ)))
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (exactAction : ∀ ψ, β • Circuit.run right (Circuit.run mid (Circuit.run left
      (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) = relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q U ∧
      depth q = max (depth prep) 10 + depth coreBody + max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200 * (Fintype.card W) ^ 2 + 47 * Fintype.card W :=
  run_with_relocated_cleanup_phase_core 7 fastChoi7Schedule e prep unprep prepClocks exitClocks
    ρ undo left mid right leftCliff rightCliff Lout hOld coreOut hLive coreBody coreExact
    U β βunit exactAction

end
end DepthReduction.Efficient.Turn

/-! ## `NamedClocks` compilation with phase-general / 7-layer Choi schedules -/

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit NativeBank
open DepthReduction.Efficient.PivotRelayOverlap
open DepthReduction.Efficient.Relay.EntrancePrefill
open DepthReduction.Efficient.Relay.ExitPrefill
open DepthReduction.Efficient.Relay.Overlap141
open DepthReduction.Efficient.Turn (ChoiSchedulePhase fastChoi7Schedule run_with_relocated_cleanup_phase_core)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A L R : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

private theorem tensor_vacuum_pair_phase (I J : Type) [Fintype I] [Fintype J] :
    Relay.vacuum (I ⊕ J) = tensor (Relay.vacuum I) (Relay.vacuum J) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem clean_tensor_scalar_phase {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    z • cleanInput (A := J) ψ = cleanInput (z • ψ) := by
  funext w
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- Compile any positive-length named T-clock tape with Cuts 1, 2, 3 and a
phase-general `ChoiSchedulePhase choiDepth`. -/
theorem compile_with_factories_phase {q choiDepth : ℕ} (choi : ChoiSchedulePhase choiDepth)
    (c : NamedClocks A (q + 1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) (choiDepth + 3)) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out ≤ max (depth prep) (choiDepth + 3) + (10 + max (q + 1 + 5 * q) 10) +
        max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200 * c.liveCount ^ 2 + 47 * c.liveCount := by
  let E : L ⊕ (R ⊕ c.Workspace) ≃ A ⊕ c.Workspace :=
    (Equiv.sumAssoc L R c.Workspace).symm.trans (Equiv.sumCongr e (Equiv.refl c.Workspace))
  let pre : Program (R ⊕ c.Workspace) := Circuit.parallel prep []
  let post : Program (R ⊕ c.Workspace) := Circuit.parallel unprep []
  let σ := tensor ρ (Relay.vacuum c.Workspace)
  have preDepth : depth pre = depth prep := by
    change depth (Circuit.parallel prep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  have postDepth : depth post = depth unprep := by
    change depth (Circuit.parallel unprep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  have assembled (ψ : Ket L) (χ : Ket R) :
      relabel E (tensor ψ (tensor χ (Relay.vacuum c.Workspace))) =
        cleanInput (relabel e (tensor ψ χ)) := by
    rw [clean_tensor]
    funext w
    exact (mul_assoc ..).symm
  have clearAll : run post σ = Relay.vacuum (R ⊕ c.Workspace) := by
    change run (Circuit.parallel unprep []) (tensor ρ (Relay.vacuum c.Workspace)) = _
    rw [parallel_run, clear, run_nil, tensor_vacuum_pair_phase R c.Workspace]
  have exactAction (ψ : Ket L) :
      β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
        (tensor ψ (run pre (Relay.vacuum (R ⊕ c.Workspace))))))) =
        relabel E (tensor (U ψ) σ) := by
    change β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
      (tensor ψ (run (Circuit.parallel prep []) (Relay.vacuum (R ⊕ c.Workspace))))))) = _
    rw [tensor_vacuum_pair_phase R c.Workspace, parallel_run, run_nil, assembled, ← run_append, ← run_append,
      ← List.append_assoc, c.pivot_exact, clean_tensor_scalar_phase, action]
    exact (assembled (U ψ) ρ).symm
  have preClocks : EntranceClocks (max (depth pre) (choiDepth + 3)) pre := by
    rw [preDepth]
    exact prepClocks.parallel (EntranceClocks.nil (by omega))
  have postClocks : Factory.Schedule.TreeClock.ExitClocks post :=
    exitClocks.parallel Factory.Schedule.TreeClock.ExitClocks.nil
  let s := Relay.numberedExteriors c.firstPivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
  by_cases hq : 2 ≤ q
  · let ι : Pivots.Wires c.number.normalize.graph ↪ Fin (Fintype.card (A ⊕ c.Workspace)) :=
      (namedPivotEmbed c).trans (Fintype.equivFin (A ⊕ c.Workspace)).toEmbedding
    have hMidEq : GeneralClifford.numbered c.middlePivot =
        (Pivots.middle c.number.normalize.graph).map (Layer.rename ι) := by
      rw [GeneralClifford.numbered, named_middlePivot_eq c, List.map_map]
      apply List.map_congr_left
      intro l _
      exact rename_layer_trans _ _ l
    obtain ⟨a, out, clean, dep, wid⟩ :=
      run_with_relocated_cleanup_phase_core choiDepth choi E pre post preClocks postClocks σ clearAll
        c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
        (overlappedLayout s) (overlapped_layout_old s) (overlappedCoreInto s)
        (overlapped_layout_live s) (overlappedCore s c.number.normalize.graph ι)
        (fun ψ => by rw [hMidEq]; exact overlappedCore_exact s c.number.normalize.graph hq ι ψ)
        U β βunit exactAction
    refine ⟨a, out, clean, ?_, wid⟩
    rw [dep, preDepth, postDepth, overlappedCore_depth s c.number.normalize.graph hq ι]
    omega
  · obtain ⟨a, out, clean, dep, wid⟩ :=
      run_with_relocated_cleanup_phase_core choiDepth choi E pre post preClocks postClocks σ clearAll
        c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
        (exitHandoffLayout s) (exit_layout_old s) (coreInto s) (exit_layout_live s)
        (shortCore s (GeneralClifford.numbered c.middlePivot))
        (fun ψ => shortCore_exact s (GeneralClifford.numbered c.middlePivot) (s.prepared ψ))
        U β βunit exactAction
    refine ⟨a, out, clean, ?_, wid⟩
    have dMid : depth (GeneralClifford.numbered c.middlePivot) = q + 1 + 5 * q := by
      simpa only [GeneralClifford.numbered, depth, List.length_map] using c.middlePivot_depth
    rw [dep, preDepth, postDepth, shortCore_depth, dMid]
    omega

/-- Compile any positive-length named T-clock tape with Cuts 1, 2, 3 and
`fastChoi7Schedule` (`choiDepth = 7`, floor `10`). -/
theorem compile_with_factories_fast {q : ℕ}
    (c : NamedClocks A (q + 1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) 10) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out ≤ max (depth prep) 10 + (10 + max (q + 1 + 5 * q) 10) +
        max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200 * c.liveCount ^ 2 + 47 * c.liveCount :=
  compile_with_factories_phase fastChoi7Schedule c e prep unprep prepClocks exitClocks ρ clear
    U β βunit action

end
end DepthReduction.Efficient.Pivots.NamedClocks

/-! ## Generic folded-pass compiler (both `TerminalChain` and `CliffordChain`) -/

namespace DepthReduction.Efficient.Turn

open Circuit NativeBank Paper Paper.Composition Paper.Restoration Pivots
open GeneralClifford (IsClifford)
open DepthReduction.Efficient.Relay.EntrancePrefill
open Factory.Schedule.TreeClock (ExitClocks)

noncomputable section

set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

private theorem run_scale_phase {W : Type} [DecidableEq W]
    (p : Program W) (z : ℂ) (ψ : Ket W) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

private theorem scalar_tensor_phase {A B : Type} (z : ℂ) (ψ : Ket A) (ρ : Ket B) :
    tensor (z • ψ) ρ = z • tensor ψ ρ := by
  funext x
  exact mul_assoc ..

/-- Universal Cuts 1, 2, 3 + phase-general Choi compiler for ANY folded pass
`s : Chain (flagged label p) y` (no restriction to `TerminalChain`,
`HadamardOnly`, or `ss.length ≤ 3`). Works identically for Hadamard-separated
chains and arbitrary Clifford-separated chains (`CliffordChain`). -/
theorem compile_folded_pass_phase (budget n choiDepth : ℕ)
    (choi : ChoiSchedulePhase choiDepth) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (y : Active) (s : Chain (flagged label p) y) (cliff : s.cliffords)
    (size : ℕ) (b : Register) (ρ : Ket b.Wire)
    (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
    (prepClocks : EntranceClocks (max (max 6 budget) (choiDepth + 3)) factory.prepare)
    (tape : NamedClocks (y.Wire ⊕ b.Wire) n) (z : ℂ)
    (width : Fintype.card (y.Wire ⊕ b.Wire) ≤ size) (zunit : ‖z‖ = 1)
    (sectorTurn : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      Circuit.run tape.program (tensor (passPrefix s.fold (tensor ψ (basis fun _ => true))) ρ) =
        z • tensor (passPrefix s.fold (tensor φ (basis fun _ => false))) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) (choiDepth + 3) + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size := by
  let u := s.fold
  let dataFlags := L ⊕ Flags F
  let resources := u.resource.Wire ⊕ b.Wire
  let E : dataFlags ⊕ resources ≃ y.Wire ⊕ b.Wire :=
    combinedLayout u.layout (Equiv.refl (y.Wire ⊕ b.Wire))
  let e := (Equiv.sumAssoc L (Flags F) resources).symm.trans E
  let pre := parallel (initFlags F) factory.prepare
  let post := parallel ([] : Program (Flags F)) factory.cleanup
  let start := ((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel factory.finish).rename E.toEmbedding
  let stop := ((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel factory.startCleanup).rename E.toEmbedding
  let enter := parallel u.before ([] : Program b.Wire)
  let exit := parallel (Inverse.program u.before) ([] : Program b.Wire)
  let data := (parallel (cliffordPart p) ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map
    (Layer.rename e.toEmbedding)
  have enterClifford : IsClifford enter :=
    CubicStage.clifford_parallel _ _ (s.fold_cliffords cliff).1.general (by simp [IsClifford])
  have exitClifford : IsClifford exit :=
    CubicStage.clifford_parallel _ _ (inverse_clifford u.before (s.fold_cliffords cliff).1.general)
      (by simp [IsClifford])
  have dataClifford : IsClifford data :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (zero_clifford p) (by simp [IsClifford]))
  let clocks : NamedClocks (y.Wire ⊕ b.Wire) ((1 + n) + 1) :=
    ((((start.append (.ofClifford enter enterClifford)).append tape).append
      (.ofClifford exit exitClifford)).append stop).append (.ofClifford data dataClifford)
  let prepared := tensor (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) ρ
  let residual := Circuit.run factory.startCleanup.program prepared
  let vacuum := tensor (Relay.vacuum (Flags F)) residual
  have init : depth pre ≤ max 6 budget := by
    change depth (parallel (initFlags F) factory.prepare) ≤ max 6 budget
    rw [parallel_depth, initFlags_depth]
    exact max_le (by omega) (factory.prep_depth.trans (Nat.le_max_right ..))
  have clearDepth : depth post ≤ budget := by
    change depth (parallel ([] : Program (Flags F)) factory.cleanup) ≤ budget
    rw [parallel_depth]
    exact max_le (Nat.zero_le _) factory.cleanup_depth
  have clear : Circuit.run post vacuum = Relay.vacuum (Flags F ⊕ resources) := by
    change Circuit.run (parallel ([] : Program (Flags F)) factory.cleanup)
      (tensor (Relay.vacuum (Flags F)) residual) = _
    rw [parallel_run, run_nil, show Circuit.run factory.cleanup residual = Relay.vacuum resources
      from factory.restored, vacuum_sum (Flags F) resources]
  have factor (ψ : Ket L) (v : Bool) (η : Ket resources) :
      relabel e (tensor ψ (tensor (basis fun _ : Flags F => v) η)) =
        relabel E (tensor (tensor ψ (basis fun _ : Flags F => v)) η) := by
    funext w; exact (mul_assoc ..).symm
  have supplied (ψ : Ket L) (v : Bool) :
      relabel E (tensor (tensor ψ (basis fun _ : Flags F => v)) prepared) =
        tensor (preparedRegister label p u (tensor ψ (basis fun _ => v))) ρ := by
    rw [show E = combinedLayout u.layout (Equiv.refl (y.Wire ⊕ b.Wire)) from rfl]
    exact combined_tensor u.layout (Equiv.refl (y.Wire ⊕ b.Wire)) _ _ _
  have ready : Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)) =
      tensor (basis fun _ : Flags F => true) (Circuit.run factory.prepare (Relay.vacuum resources)) := by
    change Circuit.run (parallel (initFlags F) factory.prepare)
      (Relay.vacuum (Flags F ⊕ resources)) = _
    rw [vacuum_sum, parallel_run, initFlags_uniform]
  have resourceAction (χ : Ket dataFlags) (η : Ket resources) (c : NamedClocks resources 1) :
      Circuit.run (((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel c).rename E.toEmbedding).program
        (relabel E (tensor χ η)) = relabel E (tensor χ (Circuit.run c.program η)) := by
    rw [NamedClocks.rename_exact, NamedClocks.parallel_idle_exact]
  have exactAction (ψ : Ket L) :
      z⁻¹ • Circuit.run clocks.program
        (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources))))) =
        relabel e (tensor (Circuit.run p ψ) vacuum) := by
    have surj : Function.Surjective (linearRun (cliffordPart p)) :=
      LinearMap.injective_iff_surjective.mp ((show Function.LeftInverse
        (linearRun (Inverse.program (cliffordPart p))) (linearRun (cliffordPart p)) from fun ψ => by
          simp only [linearRun_apply, Inverse.cancel]).injective)
    obtain ⟨φ, same⟩ := surj (Circuit.run p ψ)
    rw [linearRun_apply] at same
    have entered :
        Circuit.run enter (Circuit.run start.program
          (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)))))) =
        tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ := by
      rw [ready, factor, show start = _ from rfl, resourceAction, factory.prepared, supplied]
      change Circuit.run (parallel u.before ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil]
      rfl
    have turned := sectorTurn ψ φ same
    have exited :
        Circuit.run exit (Circuit.run tape.program (tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ)) =
          z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared) := by
      rw [turned, run_scale_phase, supplied]
      change z • Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil, passPrefix, Inverse.cancel]
      rfl
    have finished :
        Circuit.run data (Circuit.run stop.program
          (z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared))) =
        z • relabel e (tensor (Circuit.run p ψ) vacuum) := by
      rw [run_scale_phase, run_scale_phase, show stop = _ from rfl, resourceAction, ← factor]
      change z • Circuit.run ((parallel (cliffordPart p)
        ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map (Layer.rename e.toEmbedding))
        (relabel e (tensor φ vacuum)) = _
      rw [rename_run, parallel_run, run_nil, same]
    have nz : z ≠ 0 := by intro h; simp [h] at zunit
    simp only [clocks, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [entered, exited, finished, smul_smul, inv_mul_cancel₀ nz, one_smul]
  have unit : ‖z⁻¹‖ = 1 := by rw [norm_inv, zunit, inv_one]
  let B := max (max 6 budget) (choiDepth + 3)
  let preB := pre ++ List.replicate (B - depth pre) idle
  have hPreBLen : depth preB = B := by
    have hInit : pre.length ≤ max 6 budget := init
    simp only [preB, depth, List.length_append, List.length_replicate, B]
    omega
  have hPreBMax : max (depth preB) (choiDepth + 3) = B := by
    rw [hPreBLen]; dsimp [B]; omega
  have hPreBRun : Circuit.run preB (Relay.vacuum (Flags F ⊕ resources)) =
      Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)) := run_padRight pre _ _
  have hPreBClocks : EntranceClocks (max (depth preB) (choiDepth + 3)) preB := by
    rw [hPreBMax]
    exact ((entrance_clocks_initFlags F (by omega)).parallel prepClocks).padRight _
  have safeExit : ExitClocks post := ExitClocks.nil.parallel (factory.cleanup_clocks rfl)
  have exactActionB (ψ : Ket L) :
      z⁻¹ • Circuit.run clocks.program
        (relabel e (tensor ψ (Circuit.run preB (Relay.vacuum (Flags F ⊕ resources))))) =
        relabel e (tensor (Circuit.run p ψ) vacuum) := by
    rw [hPreBRun]; exact exactAction ψ
  obtain ⟨a, q, clean, dep, wid⟩ :=
    clocks.compile_with_factories_phase choi e preB post hPreBClocks safeExit vacuum clear
      (Circuit.run p) z⁻¹ unit exactActionB
  have count : 1 + n + 1 = n + 2 := by omega
  have gap : 1 + n = n + 1 := Nat.add_comm _ _
  rw [hPreBMax, count, gap] at dep
  refine ⟨a, q, clean, ?_, wid.trans ?_⟩
  · exact dep.trans (Nat.add_le_add_left (max_le_max le_rfl clearDepth) _)
  · have capacity : 1 + n + 1 ≤ 12 := by omega
    have live : clocks.liveCount ≤ size + 12 * size + (12 * size) ^ 2 :=
      clocks.liveCount_le_for_clocks.trans (by gcongr)
    unfold twelveClockWidth
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left live 2)) (Nat.mul_le_mul_left _ live)

/-- Fast 7-layer Choi specialization of `compile_folded_pass_phase`:
`depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) + max 8 budget`. -/
theorem compile_folded_pass_fast (budget n : ℕ) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (y : Active) (s : Chain (flagged label p) y) (cliff : s.cliffords)
    (size : ℕ) (b : Register) (ρ : Ket b.Wire)
    (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
    (prepClocks : EntranceClocks (max (max 6 budget) 10) factory.prepare)
    (tape : NamedClocks (y.Wire ⊕ b.Wire) n) (z : ℂ)
    (width : Fintype.card (y.Wire ⊕ b.Wire) ≤ size) (zunit : ‖z‖ = 1)
    (sectorTurn : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      Circuit.run tape.program (tensor (passPrefix s.fold (tensor ψ (basis fun _ => true))) ρ) =
        z • tensor (passPrefix s.fold (tensor φ (basis fun _ => false))) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size :=
  compile_folded_pass_phase budget n 7 fastChoi7Schedule limit label p y s cliff size b ρ
    factory prepClocks tape z width zunit sectorTurn

/-- Phase-general `certified_clock_turn` for `TerminalChain.Step` chains. -/
theorem certified_clock_turn_phase (budget n choiDepth : ℕ)
    (choi : ChoiSchedulePhase choiDepth) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (size : ℕ)
    (realize : ∀ turn : SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
        (_prepClocks : EntranceClocks (max (max 6 budget) (choiDepth + 3)) factory.prepare)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
              (ss.map TerminalChain.Step.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) (choiDepth + 3) + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size := by
  obtain ⟨turn, _, sectors⟩ := folded_turn_sectors label p r ss s cliff hall small
  obtain ⟨b, ρ, factory, prepClocks, tape, z, width, zunit, exactTape⟩ := realize turn
  exact compile_folded_pass_phase budget n choiDepth choi limit label p (banks r ss) s cliff
    size b ρ factory prepClocks tape z width zunit (fun ψ φ same => by
      rw [exactTape, sectors ψ φ same])

/-- Fast 7-layer Choi `certified_clock_turn` for `TerminalChain.Step` chains:
`depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) + max 8 budget`. -/
theorem certified_clock_turn_fast (budget n : ℕ) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (size : ℕ)
    (realize : ∀ turn : SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
        (_prepClocks : EntranceClocks (max (max 6 budget) 10) factory.prepare)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
              (ss.map TerminalChain.Step.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size :=
  certified_clock_turn_phase budget n 7 fastChoi7Schedule limit label p r ss s cliff hall small
    size realize

/-- Phase-general `certified_terminal_factories` over `budget`, `n`, and `choiDepth`. -/
theorem certified_terminal_factories_phase_with (budget n choiDepth : ℕ)
    (choi : ChoiSchedulePhase choiDepth) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) budget true)
    (pairingClocks : EntranceClocks (max (max 6 budget) (choiDepth + 3)) pairing.prepare)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (stage : ∀ turn : SignedPauli r.Wire,
      ∃ (U : Ket r.Wire → Ket r.Wire) (t : FactoryStage r.Wire n U),
        depth t.prep ≤ budget ∧
        EntranceClocks (max (max 6 budget) (choiDepth + 3)) t.prep ∧
        depth t.suffix + 1 ≤ budget ∧
        Fintype.card t.Work ≤ foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum ∧
        ∀ ψ, turn.scalar • U ψ = Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
          (ss.map TerminalChain.Step.bank)) ψ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) (choiDepth + 3) + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) := by
  apply certified_clock_turn_phase budget n choiDepth choi limit label p r ss s cliff hall small
    (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum)
  intro turn
  obtain ⟨U, terminal, prepDepth, termClocks, suffixDepth, width, exactTurn⟩ := stage turn
  let b : Register := ⟨terminal.Work, terminal.finite, terminal.eq⟩
  let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
  let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
  let cleanup := idle :: terminal.suffix
  let factory : FactorySplit terminal.ready budget true := {
    prepare := terminal.prep
    finish := finish
    startCleanup := startCleanup
    cleanup := cleanup
    prep_depth := prepDepth
    cleanup_depth := by simpa [cleanup, depth] using suffixDepth
    cleanup_clocks _ := ExitClocks.frontIdle terminal.suffix
    prepared := by
      simp only [finish, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.prepared
    restored := by
      simp only [startCleanup, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      simpa [cleanup, run_cons, idle, Relay.vacuum] using terminal.clear }
  refine ⟨b, terminal.ready, pairing.parallel factory, pairingClocks.parallel termClocks,
    terminal.clocks, turn.scalar⁻¹, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left width _
  · rw [norm_inv, turn.unit, inv_one]
  · intro ψ
    have nz : turn.scalar ≠ 0 := by intro bad; simpa [bad] using turn.unit
    rw [terminal.exact_action, ← exactTurn ψ, scalar_tensor_phase, smul_smul, inv_mul_cancel₀ nz, one_smul]

/-- Fast 7-layer Choi `certified_terminal_factories` over `budget` and `n ≤ 10`. -/
theorem certified_terminal_factories_fast_with (budget n : ℕ) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) budget true)
    (pairingClocks : EntranceClocks (max (max 6 budget) 10) pairing.prepare)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (stage : ∀ turn : SignedPauli r.Wire,
      ∃ (U : Ket r.Wire → Ket r.Wire) (t : FactoryStage r.Wire n U),
        depth t.prep ≤ budget ∧
        EntranceClocks (max (max 6 budget) 10) t.prep ∧
        depth t.suffix + 1 ≤ budget ∧
        Fintype.card t.Work ≤ foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum ∧
        ∀ ψ, turn.scalar • U ψ = Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
          (ss.map TerminalChain.Step.bank)) ψ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_phase_with budget n 7 fastChoi7Schedule limit label p r ss s cliff
    pairing pairingClocks hall small stage

end
end DepthReduction.Efficient.Turn

/-! ## Arbitrary Clifford-boundary turn compiler with Cuts 1, 2, 3 + `FastChoi7` -/

namespace DepthReduction.Efficient.CliffordTurn

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open Pivots (NamedClocks)
open DepthReduction.Efficient.Relay.EntrancePrefill
open DepthReduction.Efficient.Turn (ChoiSchedulePhase fastChoi7Schedule compile_folded_pass_phase)

noncomputable section

set_option synthInstance.maxSize 8192

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Compile a folded pass ending in an arbitrary `CliffordStep` chain (no
`HadamardOnly` or `ss.length ≤ 3` restriction) with Cuts 1, 2, 3 and a
phase-general `ChoiSchedulePhase choiDepth`. -/
theorem certified_clifford_clock_turn_phase (budget n choiDepth : ℕ)
    (choi : ChoiSchedulePhase choiDepth) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords)
    (size : ℕ)
    (realize : ∀ turn : Turn.SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
        (_prepClocks : EntranceClocks (max (max 6 budget) (choiDepth + 3)) factory.prepare)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (Turn.schedule (cliffordCut ss) turn.mask turn.weight true 0
              (ss.map CliffordStep.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) (choiDepth + 3) + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth size := by
  obtain ⟨turn, sectors⟩ := folded_turn_sectors label p r ss s cliff
  obtain ⟨b, ρ, factory, prepClocks, tape, z, width, zunit, exactTape⟩ := realize turn
  exact compile_folded_pass_phase budget n choiDepth choi limit label p (CliffordChain.banks r ss)
    s cliff size b ρ factory prepClocks tape z width zunit (fun ψ φ same => by
      rw [exactTape, sectors ψ φ same])

/-- Fast 7-layer Choi `CliffordStep` turn compiler:
`depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) + max 8 budget`
(e.g. `99` layers at `budget = 23, n = 6`, and `111` layers at `budget = 23, n = 8`). -/
theorem certified_clifford_clock_turn_fast (budget n : ℕ) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords)
    (size : ℕ)
    (realize : ∀ turn : Turn.SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget true)
        (_prepClocks : EntranceClocks (max (max 6 budget) 10) factory.prepare)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (Turn.schedule (cliffordCut ss) turn.mask turn.weight true 0
              (ss.map CliffordStep.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 10 + (10 + max (n + 2 + 5 * (n + 1)) 10) +
        max 8 budget ∧ Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth size :=
  certified_clifford_clock_turn_phase budget n 7 fastChoi7Schedule limit label p r ss s cliff
    size realize

end
end DepthReduction.Efficient.CliffordTurn
