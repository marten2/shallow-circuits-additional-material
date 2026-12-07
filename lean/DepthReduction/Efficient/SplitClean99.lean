module

public import DepthReduction.Efficient.FactoryTSlots23
public import DepthReduction.Efficient.TrackC2AssemblyCore
public import DepthReduction.Efficient.Direct99Theorem
public import DepthReduction.Efficient.Direct138Envelopes
public import DepthReduction.Manuscript.DepthCompiler

/-! # Split-clean depth-99 compilation and 22-T-clock native depth-99 theorem (`SplitClean99`)

Combines exact T-clock slot tracking (`FactoryTSlots23`), Track C2 pairing and
3-to-2 terminal collapse (`TrackC2AssemblyCore`), and 7-layer Clifford Choi
preparation (`FastChoi7`) to prove:

1. **`direct138 : Manuscript.DepthCompiler`**: Stage-1 manuscript depth compiler
   at depth `hStar = 138` backed by `direct_138_envelopes` and `direct_138_manuscript`.
2. **Clifford & T-clock certifications** for all relay components
   (`prepareResources7`, `retireHandoff`, `returnIntoZero`, `enterBell0`, `leaveRear`,
   `overlappedRear`, `enterFullBody`, `leaveFront`, `enterBody`, `leaveBody`,
   `cleanup`), `Pivots.middle`, `Relay.Overlap141.overlappedCore`, and
   `Relay.Overlap141.shortCore`.
3. **Aligned `PreparedCliffordChain23TSlots` & `TrackC2EngineTSlots`** using
   `FactoryTSlots23.spatialAtAligned` and `pairingPassOfProvider_tslots` /
   `collapse32OfProvider_tslots`.
4. **`direct_99_stage2_tClocks_22`**: pure native depth-99 compilation of any
   depth-≤-138 circuit using at most **22** T-bearing clocks (`7 + 8 + 7 = 22`).
5. **`SplitClean`, `compile_folded_pass_split`, `splitClean99_stage2`, and
   `SplitClean.ofStage1`**: separates ancilla-only `prep` (exact depth `42`,
   `TSlots prepSlots8`), logical-plus-ancilla `mid` (exact depth `45`, `tClocks ≤ 6`),
   and ancilla-only `unprep` (depth `≤ 42`, `TSlots unprepSlots8`) with polynomial
   total wire count.
-/

@[expose] public section

namespace DepthReduction.Efficient.SplitClean99

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open GeneralClifford (IsClifford)
open FactoryTSlots23 (hasT tClocks TSlots prepSlots7 cleanSlots7 prepSlots8 unprepSlots8
  prepSlots7_card cleanSlots7_card prepSlots8_card unprepSlots8_card
  hasT_idle hasT_eq_true_iff hasT_eq_false_iff hasT_rename hasT_reversed hasT_parallelLayer
  hasT_of_clifford getD_eq_getElem?_getD getD_of_length_le getD_rename getD_parallel
  getD_append_left getD_append_right tClocks_nil tClocks_cons tClocks_append tClocks_rename
  tClocks_of_clifford tClocks_le_card tClocks_parallel_left_clifford
  tClocks_parallel_right_clifford tClocks_padRight)
open Pivots (NamedClocks)
open PivotRelayOverlap
open Relay.EntrancePrefill
open Relay.ExitPrefill
open Relay.Overlap141
open TerminalBellBank (terminal23WidthFactor)
open Turn (twelveClockWidth passPrefix preparedRegister)
open CliffordTurn
open TwoStage

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-! ## 1. Stage-1 `Manuscript.DepthCompiler` at depth 138 (`direct138`) -/

section Direct138Compiler

private theorem scale_width_138 (a n d : ℕ) :
    a * ((n + 1) * (7 * d + 1)) ^ 8 ≤ (a * 7 ^ 8) * ((n + 1) * (d + 1)) ^ 8 := by
  have h : (n + 1) * (7 * d + 1) ≤ 7 * ((n + 1) * (d + 1)) := by
    rw [Nat.mul_left_comm 7]
    apply Nat.mul_le_mul_left
    omega
  calc
    _ ≤ a * (7 * ((n + 1) * (d + 1))) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

/-- Stage-1 `Manuscript.DepthCompiler` with depth cap `hStar = 138`, mirroring
`Manuscript.DepthCompiler.direct144` via `direct_138_envelopes` and `direct_138_manuscript`. -/
def direct138 : Manuscript.DepthCompiler where
  hStar := 138
  widthFactor := (5000000 * Efficient.poly144Scale ^ 4) * 7 ^ 8
  ordinaryExponent := Efficient.exp144
  spreadExponent := 98 * Efficient.spreadExp144
  ordinary n p ho := by
    obtain ⟨R, q, hq, dq, wq⟩ := Efficient.direct_138_envelopes.1 n p ho
    refine ⟨R, q, hq, dq.trans (min_le_right ..), wq.trans ?_⟩
    unfold Efficient.poly144
    rw [← Nat.mul_assoc 5000000]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    have h : 1 ≤ 7 ^ 8 := by decide
    exact (by simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (5000000 * Efficient.poly144Scale ^ 4) h)
  spread n b s h := by
    obtain ⟨R, q, hq, dq, wq⟩ := Efficient.direct_138_manuscript s h
    refine ⟨R, q, hq, dq.trans (min_le_right ..), wq.trans ?_⟩
    unfold Efficient.poly144
    rw [← Nat.mul_assoc 5000000]
    exact Nat.mul_le_mul_right _ (scale_width_138 _ _ _)

end Direct138Compiler

/-! ## 2. Clifford and T-clock lemmas for relays, `FastChoi7`, `Pivots`, and overlap cores -/

section CliffordAndTClocks

private theorem isClifford_nil {W : Type} [DecidableEq W] :
    IsClifford ([] : Program W) := by
  intro l hl
  cases hl

private theorem isClifford_singleton {W : Type} [DecidableEq W] {l : Layer W}
    (h : hasT l = false) : IsClifford [l] := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hasT_eq_false_iff.mp h

private theorem isClifford_cons {W : Type} [DecidableEq W] {l : Layer W} {p : Program W}
    (hl : hasT l = false) (hp : IsClifford p) : IsClifford (l :: p) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hmem
  · exact hasT_eq_false_iff.mp hl
  · exact hp r hmem

private theorem isClifford_overlap {W A B : Type} [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (e : W ≃ A ⊕ B) {p : Program A} {q : Program B}
    (hp : IsClifford p) (hq : IsClifford q) :
    IsClifford (ScheduleGlues.overlap e p q) :=
  CubicStage.map_clifford _ (CubicStage.clifford_parallel p q hp hq)

private theorem hasT_scatter {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (src : B → Option A) : hasT (Scatter.layer src) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem isClifford_scatter {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (src : B → Option A) : IsClifford [Scatter.layer src] :=
  isClifford_singleton (hasT_scatter src)

private theorem hasT_allH (n : ℕ) : hasT (Seed.Native.allH n) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem hasT_hadamardLayer {n : ℕ} (m : Fin n → Bool) :
    hasT (CliffordFactor.hadamardLayer m) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem hasT_uniformLayer {A : Type} [Fintype A] [DecidableEq A] :
    hasT (SignedCube.uniformLayer (A := A)) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem hasT_graphPhase_boundary {A B : Type} [DecidableEq A] [DecidableEq B]
    (bs : List B) (nd : bs.Nodup) :
    hasT (CoherentWrite.boundary (A := A) bs nd) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem isClifford_graphPhase_ports {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (u : B → A) :
    IsClifford (GraphPhase.ports u) :=
  isClifford_cons (hasT_graphPhase_boundary _ _)
    (isClifford_cons (hasT_scatter _)
      (isClifford_singleton (hasT_graphPhase_boundary _ _)))

private theorem isClifford_linearWriteFast_fanin {B E : Type} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (target : E → B) :
    IsClifford (LinearWriteFast.fanin target) := by
  have hb : hasT (LinearWriteFast.faninBoundary B E) = false := by
    unfold LinearWriteFast.faninBoundary
    rw [hasT_parallelLayer, hasT_uniformLayer, hasT_reversed, hasT_uniformLayer]
    rfl
  exact isClifford_cons hb
    (isClifford_cons (hasT_scatter _)
      (isClifford_singleton (by rw [hasT_reversed, hb])))

private theorem isClifford_fastCliffordPhase_compile {A : Type} [DecidableEq A] [Fintype A]
    (ws : List (ExteriorClifford.Word A)) :
    IsClifford (FastCliffordPhase.compile ws) := by
  have hs : IsClifford [FastCliffordPhase.sLayer (A := A)] := by
    apply isClifford_singleton
    rw [hasT_eq_false_iff]
    intro g hg q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    cases hq
  have hmid : IsClifford (FastCliffordPhase.middle A) :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (isClifford_graphPhase_ports _) hs)
  exact CubicStage.clifford_append
    (CubicStage.clifford_append (isClifford_scatter _) hmid)
    (isClifford_scatter _)

private theorem isClifford_compile7 {n : ℕ} (p : Program (Fin n)) (hp : IsClifford p) :
    IsClifford (FastCliffordState7.compile7 p hp) := by
  unfold FastCliffordState7.compile7
  exact CubicStage.clifford_append
    (CubicStage.clifford_append
      (CubicStage.clifford_parallel _ _ (isClifford_singleton (hasT_hadamardLayer _)) isClifford_nil)
      (isClifford_fastCliffordPhase_compile _))
    (CubicStage.clifford_parallel _ _ (isClifford_singleton (hasT_hadamardLayer _)) isClifford_nil)

/-- `Relay.prepareResources7` is pure Clifford (`0` T gates). -/
theorem prepareResources7_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.prepareResources7 s) := by
  have hslot : ∀ (p : Program (Fin n)) (cl : IsClifford p), IsClifford (Relay.prepareSlot7 p cl) := by
    intro p cl
    unfold Relay.prepareSlot7 Relay.prepareChoi7 FastCliffordState7.compileW7OriginalWork
      FastCliffordState7.compile7OriginalWork
    exact isClifford_overlap _
      (CubicStage.map_clifford _
        (CubicStage.map_clifford _
          (CubicStage.clifford_parallel _ _ (isClifford_compile7 _ _) isClifford_nil)))
      isClifford_nil
  exact CubicStage.clifford_parallel _ _ (hslot s.first s.first_clifford)
    (hslot s.last s.last_clifford)

/-- `Relay.cleanup` is pure Clifford (`0` T gates). -/
theorem cleanup_clifford {n : ℕ} (p : Program (Fin n)) :
    IsClifford (Relay.cleanup p) := by
  unfold Relay.cleanup Relay.writeMask
  refine CubicStage.clifford_append (CubicStage.clifford_append ?_ (isClifford_scatter _)) ?_
  · exact CubicStage.clifford_parallel _ _ isClifford_nil
      (CubicStage.clifford_parallel _ _ isClifford_nil
        (CubicStage.clifford_parallel _ _ (isClifford_linearWriteFast_fanin _) isClifford_nil))
  · exact CubicStage.clifford_parallel _ _
      (isClifford_singleton (by rw [hasT_reversed, hasT_uniformLayer])) isClifford_nil

/-- `Relay.retireHandoff` is pure Clifford (`0` T gates). -/
theorem retireHandoff_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.retireHandoff s) :=
  CubicStage.clifford_parallel _ _ isClifford_nil (cleanup_clifford s.last)

/-- `Relay.returnIntoZero` is pure Clifford (`0` T gates). -/
theorem returnIntoZero_clifford (L : Type) [Fintype L] [DecidableEq L] :
    IsClifford (Relay.returnIntoZero L) := by
  unfold Relay.returnIntoZero Reversible.swapRegisters
  exact isClifford_cons (by rw [hasT_rename, hasT_scatter]) (isClifford_scatter _)

private theorem hasT_copyLayer {A : Type} [DecidableEq A] (selected : Finset A) :
    hasT (Relay.RailDelay.copyLayer selected) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases hq

/-- `Relay.EntrancePrefill.enterBell0` is pure Clifford. -/
theorem enterBell0_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford [Relay.EntrancePrefill.enterBell0 s] :=
  isClifford_singleton (by rw [Relay.EntrancePrefill.enterBell0, hasT_rename, hasT_copyLayer])

private theorem hasT_flipLayer {n : ℕ} :
    hasT (Relay.flipLayer (n := n)) = false := by
  rw [Relay.flipLayer, hasT_rename, hasT_scatter]

/-- `Relay.ExitPrefill.leaveRear` is pure Clifford. -/
theorem leaveRear_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford [Relay.ExitPrefill.leaveRear s] :=
  isClifford_singleton (by rw [Relay.ExitPrefill.leaveRear, hasT_rename, hasT_flipLayer])

/-- `Relay.Overlap141.overlappedRear` is pure Clifford. -/
theorem overlappedRear_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford [Relay.Overlap141.overlappedRear s] :=
  isClifford_singleton (by rw [Relay.Overlap141.overlappedRear, hasT_rename, hasT_flipLayer])

private theorem isClifford_correctionClocks {n : ℕ} :
    IsClifford (Relay.correctionClocks (n := n)) := by
  have hs : IsClifford [Relay.singleLayer (n := n)] := by
    apply isClifford_singleton
    rw [hasT_eq_false_iff]
    intro g hg q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    cases hq
  unfold Relay.correctionClocks Relay.phaseLive Relay.writeMask
  exact CubicStage.clifford_parallel _ _ (isClifford_graphPhase_ports _)
    (CubicStage.clifford_parallel _ _ (isClifford_linearWriteFast_fanin _)
      (CubicStage.clifford_parallel _ _ (isClifford_graphPhase_ports _) hs))

private theorem hasT_bellTail (n : ℕ) :
    hasT (Relay.EntrancePrefill.bellTail n) = false := by
  unfold Relay.EntrancePrefill.bellTail
  rw [hasT_parallelLayer, hasT_parallelLayer, hasT_allH, hasT_idle]
  rfl

private theorem isClifford_exitPrefill_correction {n : ℕ} (p : Program (Fin n)) :
    IsClifford (Relay.ExitPrefill.correction p) := by
  unfold Relay.ExitPrefill.correction Relay.ExitPrefill.load
  exact CubicStage.clifford_append
    (isClifford_singleton (by rw [hasT_rename, hasT_scatter]))
    (CubicStage.clifford_parallel _ _ isClifford_nil isClifford_correctionClocks)

private theorem isClifford_correctProgram {n : ℕ} (p : Program (Fin n)) :
    IsClifford (Relay.correctProgram p) := by
  unfold Relay.correctProgram Relay.copyRoles
  exact CubicStage.clifford_append (isClifford_scatter _)
    (CubicStage.clifford_parallel _ _ isClifford_nil
      (CubicStage.clifford_append isClifford_correctionClocks (isClifford_singleton hasT_flipLayer)))

/-- `Relay.EntrancePrefill.enterFullBody` is pure Clifford. -/
theorem enterFullBody_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.EntrancePrefill.enterFullBody s) :=
  isClifford_overlap _
    (CubicStage.clifford_append (isClifford_singleton (hasT_bellTail n))
      (isClifford_correctProgram s.first))
    isClifford_nil

/-- `Relay.ExitPrefill.leaveFront` is pure Clifford. -/
theorem leaveFront_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.ExitPrefill.leaveFront s) := by
  have hbell : IsClifford (Seed.Native.bellProgram (n := n) id) :=
    CubicStage.clifford_append (isClifford_scatter _)
      (CubicStage.clifford_parallel _ _ (isClifford_singleton (hasT_allH n)) isClifford_nil)
  exact isClifford_overlap _
    (CubicStage.clifford_append
      (CubicStage.clifford_parallel _ _ hbell isClifford_nil)
      (isClifford_exitPrefill_correction s.last))
    isClifford_nil

/-- `Relay.EntrancePrefill.enterBody` is pure Clifford. -/
theorem enterBody_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.EntrancePrefill.enterBody s) :=
  isClifford_overlap _
    (CubicStage.clifford_append (isClifford_singleton (hasT_bellTail n))
      (isClifford_exitPrefill_correction s.first))
    isClifford_nil

/-- `Relay.EntrancePrefill.leaveBody` is pure Clifford. -/
theorem leaveBody_clifford {n : ℕ} (s : Relay.Exterior n) :
    IsClifford (Relay.EntrancePrefill.leaveBody s) :=
  isClifford_overlap _
    (CubicStage.clifford_append (isClifford_singleton (hasT_bellTail n))
      (isClifford_exitPrefill_correction s.last))
    isClifford_nil

theorem initFlags_clifford (F : Type) [Fintype F] [DecidableEq F] :
    IsClifford (Relay.EntrancePrefill.initFlags F) := by
  unfold Relay.EntrancePrefill.initFlags Circuit.serial Circuit.xGate Circuit.zGate
  refine CubicStage.clifford_append ?_ (isClifford_scatter _)
  intro l hl g hg q hq
  subst hq
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp at hg

/-! ### T-clock bounds for `Pivots.middle`, `overlappedCore`, and `shortCore` -/

private theorem hasT_singleLayer_true {W : Type} [DecidableEq W] (ws : Finset W) :
    hasT (Pivots.singleLayer ws true) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  cases hq

private theorem hasT_pivotLayer_true {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V q) (s : ℕ) :
    hasT (Pivots.pivotLayer g s true) = false := by
  rw [Pivots.pivotLayer, hasT_rename, hasT_singleLayer_true]

private theorem hasT_stars {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V q) (s : ℕ) (outgoing : Bool) :
    hasT (Pivots.stars g s outgoing) = false :=
  hasT_scatter _

private theorem hasT_portH {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V q) (s : ℕ) :
    hasT (Pivots.portH g s) = false := by
  rw [Pivots.portH, hasT_rename, hasT_singleLayer_true]

private theorem tClocks_transition_le_one {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V q) (s : ℕ) :
    tClocks (Pivots.transition g s) ≤ 1 := by
  unfold Pivots.transition
  simp only [tClocks_cons, tClocks_nil, hasT_pivotLayer_true, hasT_stars, hasT_portH,
    Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero]
  cases hasT (Pivots.pivotLayer g (s + 1) false) <;> decide

private theorem tClocks_flatMap_transition_le {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V q) (ss : List ℕ) :
    tClocks (ss.flatMap (Pivots.transition g)) ≤ ss.length := by
  induction ss with
  | nil => simp [tClocks_nil]
  | cons s ss ih =>
    rw [List.flatMap_cons, tClocks_append, List.length_cons]
    have h1 := tClocks_transition_le_one g s
    omega

/-- `Pivots.middle g` on a `(q + 1)`-stage graph has at most `q + 1` T-bearing clocks. -/
theorem pivots_middle_tClocks {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (g : Pivots.Graph V (q + 1)) :
    tClocks (Pivots.middle g) ≤ q + 1 := by
  rw [Pivots.middle, tClocks_cons]
  have htail := tClocks_flatMap_transition_le g (List.range q)
  rw [List.length_range] at htail
  cases hasT (Pivots.pivotLayer g 0 false) <;> simp <;> omega

private theorem hasT_mergeLayers {W : Type} [DecidableEq W] (l₁ l₂ : Layer W)
    (dis : ∀ f ∈ l₁.gates, ∀ g ∈ l₂.gates, Disjoint f.support g.support) :
    hasT (PivotRelayOverlap.mergeLayers l₁ l₂ dis) = (hasT l₁ || hasT l₂) := by
  unfold hasT PivotRelayOverlap.mergeLayers
  exact List.any_append

private theorem hasT_stageHFanOutLayer {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) (s : ℕ) :
    hasT (PivotRelayOverlap.stageHFanOutLayer g ι s) = false := by
  rw [hasT_eq_false_iff]
  intro f hf x hx
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> cases hx

private theorem hasT_stageHFanInLayer {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) (s : ℕ) :
    hasT (PivotRelayOverlap.stageHFanInLayer g ι s) = false := by
  rw [hasT_eq_false_iff]
  intro f hf x hx
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> cases hx

private theorem hasT_stageRevCnotLayer {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) (s : ℕ) :
    hasT (PivotRelayOverlap.stageRevCnotLayer g ι s) = false := by
  rw [hasT_eq_false_iff]
  intro f hf x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  cases hx

private theorem hasT_stageRightHLayer {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) (s : ℕ) :
    hasT (PivotRelayOverlap.stageRightHLayer g ι s) = false := by
  rw [hasT_eq_false_iff]
  intro f hf x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  cases hx

private theorem tClocks_cut2Front_le_one {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) :
    tClocks (PivotRelayOverlap.cut2Front g ι) ≤ 1 := by
  unfold PivotRelayOverlap.cut2Front
  simp only [tClocks_cons, tClocks_nil, hasT_mergeLayers, hasT_stageHFanOutLayer,
    hasT_rename, hasT_stars, hasT_stageRevCnotLayer, hasT_portH, hasT_stageRightHLayer,
    Bool.or_self, Bool.false_eq_true, ite_false, Nat.add_zero]
  cases hasT (Relay.RailDelay.copyLayer (stageW g ι 0)ᶜ) || hasT (stageTHLayer g ι 0) <;> decide

private theorem tClocks_cut3Back_le_one {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ W) :
    tClocks (PivotRelayOverlap.cut3Back g ι) ≤ 1 := by
  unfold PivotRelayOverlap.cut3Back
  simp only [tClocks_cons, tClocks_nil, hasT_mergeLayers, hasT_stageHFanInLayer,
    hasT_rename, hasT_stars, hasT_stageRevCnotLayer, hasT_portH, hasT_stageRightHLayer,
    Bool.or_self, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero]
  cases hasT (stageTHLayer g ι q) || hasT (Relay.RailDelay.copyLayer (stageW g ι q)ᶜ) <;> decide

private theorem tClocks_middleCenter_le {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (hq : 2 ≤ q) :
    tClocks (PivotRelayOverlap.middleCenter g) ≤ q - 1 := by
  unfold PivotRelayOverlap.middleCenter
  rw [tClocks_append, tClocks_append]
  have hhead : tClocks [Pivots.pivotLayer g 1 true, Pivots.pivotLayer g 1 false] ≤ 1 := by
    simp only [tClocks_cons, tClocks_nil, hasT_pivotLayer_true, Bool.false_eq_true, ite_false,
      Nat.zero_add, Nat.add_zero]
    cases hasT (Pivots.pivotLayer g 1 false) <;> decide
  have hmid := tClocks_flatMap_transition_le g (List.range' 1 (q - 2))
  rw [List.length_range'] at hmid
  have htail : tClocks [Pivots.pivotLayer g (q - 1) true] = 0 := by
    simp [tClocks_cons, tClocks_nil, hasT_pivotLayer_true]
  omega

/-- Cut 2 + Cut 3 `overlappedCore` on a `(q + 1)`-stage graph (`2 ≤ q`) has at most
`q + 1` T-bearing clocks. -/
theorem overlappedCore_tClocks {n q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (s : Relay.Exterior n) (g : Pivots.Graph V (q + 1)) (hq : 2 ≤ q)
    (ι : Pivots.Wires g ↪ Fin n) :
    tClocks (Relay.Overlap141.overlappedCore s g ι) ≤ q + 1 := by
  unfold Relay.Overlap141.overlappedCore
  rw [tClocks_append, tClocks_of_clifford (enterBody_clifford s), Nat.zero_add, tClocks_rename,
    tClocks_append, tClocks_append, tClocks_of_clifford (leaveBody_clifford s), Nat.add_zero,
    tClocks_rename]
  have htail :
      tClocks (ScheduleGlues.overlap s.middleLayout
        (s.middle ((middleCenter g).map (Layer.rename ι)) ++
          (cut3Back g ι).map (Layer.rename (middleExitPair s)))
        (Relay.cleanup s.first)) =
      tClocks (middleCenter g) + tClocks (cut3Back g ι) := by
    rw [ScheduleGlues.overlap, tClocks_rename,
      tClocks_parallel_right_clifford (cleanup_clifford s.first), tClocks_append,
      Relay.Exterior.middle, tClocks_parallel_right_clifford isClifford_nil,
      tClocks_parallel_right_clifford isClifford_nil, tClocks_rename, tClocks_rename]
  rw [htail]
  have hc2 := tClocks_cut2Front_le_one g ι
  have hmc := tClocks_middleCenter_le g hq
  have hc3 := tClocks_cut3Back_le_one g ι
  omega

/-- For a single-clock `NamedClocks A 1`, its `shortCore` execution wrapped with
`enterBell0` and `leaveRear` has exact depth `19` and its only possible T-clock
lies at slot `{7}`. -/
theorem shortCore_one_clock_tslots {A : Type} [Fintype A] [DecidableEq A]
    (c : NamedClocks A 1) :
    let s := Relay.numberedExteriors c.firstPivot c.lastPivot
      c.firstPivot_clifford c.lastPivot_clifford
    let p := ([Relay.EntrancePrefill.enterBell0 s] ++
      Relay.Overlap141.shortCore s (GeneralClifford.numbered c.middlePivot) ++
      [Relay.ExitPrefill.leaveRear s]).map
        (Layer.rename (Relay.ExitPrefill.numbering s).symm.toEmbedding)
    depth p = 19 ∧ TSlots ({7} : Finset ℕ) p := by
  intro s p
  have hmLen : depth (GeneralClifford.numbered c.middlePivot) = 1 := by
    have h := c.middlePivot_depth
    simpa only [GeneralClifford.numbered, depth, List.length_map] using h
  constructor
  · have hsc := Relay.Overlap141.shortCore_depth s (GeneralClifford.numbered c.middlePivot)
    rw [hmLen] at hsc
    dsimp only [p]
    simp only [depth, List.length_map, List.length_append, List.length_singleton]
    change 1 + depth (Relay.Overlap141.shortCore s (GeneralClifford.numbered c.middlePivot)) + 1 = 19
    omega
  · dsimp only [p]
    apply TSlots.rename
    have hsplit :
        [Relay.EntrancePrefill.enterBell0 s] ++
          Relay.Overlap141.shortCore s (GeneralClifford.numbered c.middlePivot) ++
          [Relay.ExitPrefill.leaveRear s] =
        ([Relay.EntrancePrefill.enterBell0 s] ++ Relay.EntrancePrefill.enterFullBody s) ++
          (ScheduleGlues.overlap s.middleLayout
            (s.middle (GeneralClifford.numbered c.middlePivot)) (Relay.cleanup s.first) ++
          (Relay.ExitPrefill.leaveFront s ++ [Relay.ExitPrefill.leaveRear s])) := by
      simp [Relay.Overlap141.shortCore, List.append_assoc]
    rw [hsplit]
    have hpreCliff : IsClifford ([Relay.EntrancePrefill.enterBell0 s] ++
        Relay.EntrancePrefill.enterFullBody s) :=
      CubicStage.clifford_append (enterBell0_clifford s) (enterFullBody_clifford s)
    have hpreLen : ([Relay.EntrancePrefill.enterBell0 s] ++
        Relay.EntrancePrefill.enterFullBody s).length = 7 := by
      change 1 + depth (Relay.EntrancePrefill.enterFullBody s) = 7
      rw [Relay.EntrancePrefill.enterFullBody_depth]
    have hmidTS : TSlots ({0} : Finset ℕ)
        (ScheduleGlues.overlap s.middleLayout
          (s.middle (GeneralClifford.numbered c.middlePivot)) (Relay.cleanup s.first)) := by
      rw [ScheduleGlues.overlap]
      apply TSlots.rename
      refine TSlots.parallel ?_ (TSlots.clifford (cleanup_clifford s.first))
      rw [Relay.Exterior.middle]
      refine TSlots.parallel (TSlots.parallel ?_ TSlots.nil) TSlots.nil
      intro i hi
      cases i with
      | zero => exact Finset.mem_singleton_self 0
      | succ k =>
        rw [getD_of_length_le _ (by change depth _ ≤ k + 1; omega)] at hi
        simp at hi
    have hpostCliff : IsClifford (Relay.ExitPrefill.leaveFront s ++
        [Relay.ExitPrefill.leaveRear s]) :=
      CubicStage.clifford_append (leaveFront_clifford s) (leaveRear_clifford s)
    have htailTS : TSlots ({0} : Finset ℕ)
        (ScheduleGlues.overlap s.middleLayout
          (s.middle (GeneralClifford.numbered c.middlePivot)) (Relay.cleanup s.first) ++
        (Relay.ExitPrefill.leaveFront s ++ [Relay.ExitPrefill.leaveRear s])) := by
      have h := hmidTS.append (TSlots.clifford (S := ∅) hpostCliff)
      exact h.mono (by simp)
    have hfull := (TSlots.clifford (S := ∅) hpreCliff).append htailTS
    rw [hpreLen] at hfull
    exact hfull.mono (by decide)

/-! ### T-clock preservation across `entranceBoundary` and `ExitPrefill.boundary` -/

private theorem hasT_railDelay_layer {A : Type} [DecidableEq A]
    (selected : Finset A) (clock : Layer A) :
    hasT (Relay.RailDelay.layer selected clock) = hasT clock := by
  unfold hasT Relay.RailDelay.layer
  rw [List.any_map]
  apply List.any_congr rfl
  intro g
  cases g <;> rfl

private theorem tClocks_mergeHead_singleton {W : Type} [DecidableEq W]
    (l r : Layer W)
    (cross : ∀ f ∈ l.gates, ∀ g ∈ ([r].headD idle).gates, Disjoint f.support g.support)
    (hl : hasT l = false) :
    tClocks (Factory.Schedule.mergeHead l [r] cross) = tClocks [r] := by
  unfold Factory.Schedule.mergeHead
  simp only [List.headD_cons, List.tail_cons, tClocks_cons, tClocks_nil]
  have hmerge : hasT (⟨l.gates ++ r.gates,
      List.pairwise_append.mpr ⟨l.disjoint, r.disjoint, cross⟩⟩ : Layer W) = hasT r := by
    change (l.gates ++ r.gates).any _ = r.gates.any _
    rw [List.any_append]
    change (hasT l || hasT r) = hasT r
    rw [hl, Bool.false_or]
  rw [hmerge]

private theorem hasT_flipOn {n : ℕ} (is : Finset (Fin n)) :
    hasT (Relay.ExitPrefill.flipOn is) = false := by
  rw [hasT_eq_false_iff]
  intro g hg q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  cases hq

theorem tClocks_entranceBoundary {n : ℕ} {W : Type} [DecidableEq W]
    (e : (Fin n ⊕ Fin n) ↪ W) (selected : Finset (Fin n))
    (one two three : Layer (Fin n))
    (firstDisj : ∀ g ∈ one.gates, Disjoint g.support selected)
    (lastPure : ∀ g ∈ three.gates, ∃ i ∈ selected, g = .T i) :
    tClocks (Relay.EntrancePrefill.entranceBoundary e selected one two three firstDisj lastPure) =
      tClocks [one, two, three] := by
  unfold Relay.EntrancePrefill.entranceBoundary
  rw [tClocks_append, tClocks_append,
    tClocks_mergeHead_singleton _ _ _ (by rw [hasT_rename, hasT_copyLayer]),
    tClocks_mergeHead_singleton _ _ _ (by rw [hasT_rename, hasT_copyLayer])]
  simp only [tClocks_cons, tClocks_nil, hasT_rename, hasT_railDelay_layer]
  omega

theorem tClocks_exitBoundary {n : ℕ} {W : Type} [DecidableEq W]
    (e : Relay.Core n ↪ W) (selected : Finset (Fin n))
    (one two three : Layer (Fin n))
    (pure : ∀ g ∈ one.gates, ∃ i ∈ selected, g = .T i)
    (last : ∀ g ∈ three.gates, Disjoint g.support selected) :
    tClocks (Relay.ExitPrefill.boundary e selected one two three pure last) =
      tClocks [one, two, three] := by
  unfold Relay.ExitPrefill.boundary Relay.ExitPrefill.interleave
  rw [tClocks_append, tClocks_append,
    tClocks_mergeHead_singleton _ _ _ (by rw [hasT_rename, hasT_flipOn]),
    tClocks_mergeHead_singleton _ _ _ (by rw [hasT_rename, hasT_flipOn])]
  simp only [tClocks_cons, tClocks_nil, hasT_rename, hasT_railDelay_layer]
  omega

end CliffordAndTClocks

/-! ## 3. Aligned `PreparedCliffordChain23TSlots`, `TrackC2EngineTSlots`, and seed reduction -/

section AlignedChainEngine

/-- A `PreparedCliffordChain23` bundle additionally certifying `TSlots prepSlots7`
on factory preparation and `TSlots cleanSlots7` on factory cleanup. -/
structure PreparedCliffordChain23TSlots {L F : Type} [Fintype L] [DecidableEq L]
    [Fintype F] [DecidableEq F] (label : L → Flags F) (p : Program L)
    (r : Paper.Composition.Register) (ss : List (CliffordStep r.Wire)) where
  bundle : PreparedCliffordChain23 label p r ss
  prep_tslots : TSlots prepSlots7 bundle.factory.prepare
  clean_tslots : TSlots cleanSlots7 bundle.factory.cleanup

/-- Extend a `PreparedCliffordChain23TSlots` by one budget-23 pass preserving
both `EntranceClocks 23` and `prepSlots7` / `cleanSlots7` T-slots. -/
def PreparedCliffordChain23TSlots.appendPass {L F : Type} [Fintype L] [DecidableEq L]
    [Fintype F] [DecidableEq F] {label : L → Flags F} {p : Program L}
    {r r' : Paper.Composition.Register} {ss : List (CliffordStep r.Wire)}
    {ss' : List (CliffordStep r'.Wire)}
    (c : PreparedCliffordChain23TSlots label p r ss)
    (step : Paper.Composition.Pass (CliffordChain.banks r ss) (CliffordChain.banks r' ss'))
    (stepCliff : step.cliffords)
    (stepFactory : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true)
    (stepEnt : EntranceClocks 23 stepFactory.prepare)
    (stepPrepTS : TSlots prepSlots7 stepFactory.prepare)
    (stepCleanTS : TSlots cleanSlots7 stepFactory.cleanup) :
    PreparedCliffordChain23TSlots label p r' ss' where
  bundle := c.bundle.appendPass step stepCliff stepFactory stepEnt
  prep_tslots :=
    (FactoryTSlots23.FactorySplit.appendPass_tslots c.bundle.s.fold step
      c.bundle.factory stepFactory ⟨c.prep_tslots, c.clean_tslots⟩ ⟨stepPrepTS, stepCleanTS⟩).1
  clean_tslots :=
    (FactoryTSlots23.FactorySplit.appendPass_tslots c.bundle.s.fold step
      c.bundle.factory stepFactory ⟨c.prep_tslots, c.clean_tslots⟩ ⟨stepPrepTS, stepCleanTS⟩).2

/-- Budget-23 Track C2 engine whose pairing passes and 3-to-2 terminal collapse
certify `TSlots prepSlots7` on preparation and `TSlots cleanSlots7` on cleanup. -/
structure TrackC2EngineTSlots where
  passConst : ℕ
  passExp : ℕ
  passConst_pos : 1 ≤ passConst
  passExp_pos : 1 ≤ passExp
  pairingPass : ∀ (c : RichChain),
    (∀ st ∈ c.steps, Bank.degreeLE st.bank 8) →
    ∃ (c' : RichChain)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks c'.reg c'.toCliffordSteps)),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        TSlots prepSlots7 f.prepare ∧
        TSlots cleanSlots7 f.cleanup ∧
        c'.steps.length = pairCount c.steps.length ∧
        (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
        Direct99.totalSize c' ≤ passConst * (Direct99.totalSize c + 1) ^ passExp
  collapseConst : ℕ
  collapseExp : ℕ
  collapse32 : ∀ (c : RichChain),
    c.steps.length = 3 →
    (∀ st ∈ c.steps, Bank.degreeLE st.bank 8) →
    ∃ (r' : Paper.Composition.Register) (st0 st1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st0, st1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        TSlots prepSlots7 f.prepare ∧
        TSlots cleanSlots7 f.cleanup ∧
        Bank.degreeLE st0.bank 8 ∧
        Bank.degreeLE st1.bank 9 ∧
        Fintype.card r'.Wire + st0.bank.length + st1.bank.length ≤
          collapseConst * (Direct99.totalSize c + 1) ^ collapseExp

/-- Concrete depth-99 `TrackC2EngineTSlots` backed by `pairKernelProvider99`. -/
def trackC2EngineTSlots99 : TrackC2EngineTSlots where
  passConst := TrackC2.Assembly.assemblyPassConst
  passExp := TrackC2.Assembly.assemblyPassExp
  passConst_pos := TrackC2.Assembly.assemblyPassConst_pos
  passExp_pos := TrackC2.Assembly.assemblyPassExp_pos
  pairingPass := TrackC2.Assembly.pairingPassOfProvider_tslots pairKernelProvider99
  collapseConst := TrackC2.Assembly.assemblyCollapseConst
  collapseExp := TrackC2.Assembly.assemblyCollapseExp
  collapse32 := TrackC2.Assembly.collapse32OfProvider_tslots pairKernelProvider99

private theorem spatial_seed_degree_four_tslots {k : ℕ} (q : Program (Fin k)) :
    ∀ st ∈ (Seed.Native.Spatial.roundState q).steps, Bank.degreeLE st.bank 4 := by
  have bankDeg : ∀ b ∈ (Seed.Native.Spatial.roundState q).chain.banks, Bank.degreeLE b 4 := by
    intro b hb
    exact Seed.emit_degree 0 (fun _ => []) (q.map Seed.ofPhysical) (by simp [Bank.degreeLE]) b hb
  intro st hs t ht
  change st ∈ (Seed.Native.Spatial.roundState q).chain.steps.map
    (retain (Seed.Native.Spatial.roundState q).spectators) at hs
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
  obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp ht
  simpa only [List.length_map] using
    (Seed.Native.Spatial.roundState q).chain.steps_by_arity 4 bankDeg orig horig term hterm

private theorem seed_mass_bound_tslots {k b : ℕ} (q : Program (Fin k))
    (small : Seed.Native.Spread.Bound (b + 2) q) :
    15 * k * q.length + 3 * k +
      ((Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).map List.length).sum ≤
      200 * k * (q.length + 1) * (b + 2) := by
  obtain ⟨sites, _⟩ := Seed.Native.Spread.initial_bounds q b small
  have hD : 1 ≤ q.length + 1 := by omega
  calc
    _ ≤ 15 * k * q.length + 3 * k + (q.length * (2 * k * ((1 + 6 * (b + 2)) * 9)) + 12 * k) :=
      Nat.add_le_add_left sites _
    _ ≤ 15 * k * (q.length + 1) + 3 * (k * (q.length + 1)) +
        ((q.length + 1) * (2 * k * ((7 * (b + 2)) * 9)) + 12 * (k * (q.length + 1))) := by
      have hk := Nat.le_mul_of_pos_right k hD
      have hb : 1 + 6 * (b + 2) ≤ 7 * (b + 2) := by omega
      gcongr <;> omega
    _ = k * (q.length + 1) * (30 + 126 * (b + 2)) := by ring
    _ ≤ k * (q.length + 1) * (200 * (b + 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- Lift any budget-23 source pass targeting `Seed.Native.Spatial.source q` into a
`PreparedCliffordChain23TSlots` using `FactoryTSlots23.spatialAtAligned`. -/
theorem encoded_to_clifford_seed_23_tslots {L F : Type} [Fintype L] [DecidableEq L]
    [Fintype F] [DecidableEq F] {k : ℕ}
    (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (Circuit.run encoded.prep (Relay.vacuum encoded.resource.Wire)) 23 true)
    (ent : EntranceClocks 23 factory.prepare)
    (hfp : TSlots prepSlots7 factory.prepare)
    (hfc : TSlots cleanSlots7 factory.cleanup) :
    let seed := Seed.Native.Spatial.roundState q
    let ss := liftTerminalSteps seed.steps (spatial_seed_hadamard q)
    Nonempty (PreparedCliffordChain23TSlots label p seed.old ss) ∧
    (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
    (∀ st ∈ ss, PureHadamardBoundary st) ∧
    ss.length = q.length + 1 ∧
    Fintype.card seed.old.Wire = 15 * k * q.length + 3 * k ∧
    (ss.map fun st => st.bank.length).sum =
      ((Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).map List.length).sum := by
  intro seed ss
  obtain ⟨record, contract⟩ := Seed.Native.Spatial.native_contracts q
  let p2 := Seed.Native.Spatial.pass q record contract
  let p3 := liftTerminalPass seed.old seed.steps (spatial_seed_hadamard q)
  let c1 : Chain (flagged label p) (Seed.Native.Spatial.source q) := Chain.first encoded
  let c2 : Chain (flagged label p) seed.model := c1.snoc p2
  let c3 : Chain (flagged label p) (CliffordChain.banks seed.old ss) := c2.snoc p3
  let f2 := FactoryTSlots23.spatialAtAligned q record contract
  let f3 := liftTerminalPass_factory seed.old seed.steps (spatial_seed_hadamard q) 23
  let f12 := FactorySplit.appendPass c1.fold p2 factory f2
  let f123 := FactorySplit.appendPass c2.fold p3 f12 f3
  have e2 : EntranceClocks 23 f2.prepare :=
    FactoryTSlots23.spatialAtAligned_entrance q record contract
  have e3 : EntranceClocks 23 f3.prepare :=
    liftTerminalPass_entrance seed.old seed.steps (spatial_seed_hadamard q) (by decide)
  have e12 : EntranceClocks 23 f12.prepare :=
    appendPass_entrance_clocks_any c1.fold p2 factory f2 ent e2
  have e123 : EntranceClocks 23 f123.prepare :=
    appendPass_entrance_clocks_any c2.fold p3 f12 f3 e12 e3
  have hts2 : TSlots prepSlots7 f2.prepare ∧ TSlots cleanSlots7 f2.cleanup :=
    ⟨FactoryTSlots23.spatialAtAligned_prep_tslots q record contract,
     FactoryTSlots23.spatialAtAligned_cleanup_tslots q record contract⟩
  have hts3 : TSlots prepSlots7 f3.prepare ∧ TSlots cleanSlots7 f3.cleanup :=
    ⟨TSlots.nil, TSlots.nil⟩
  have hts12 := FactoryTSlots23.FactorySplit.appendPass_tslots c1.fold p2 factory f2 ⟨hfp, hfc⟩ hts2
  have hts123 := FactoryTSlots23.FactorySplit.appendPass_tslots c2.fold p3 f12 f3 hts12 hts3
  let b : PreparedCliffordChain23 label p seed.old ss :=
    { s := c3
      cliff := ⟨⟨cliff, Seed.Native.Spatial.pass_cliffords q record contract⟩,
        liftTerminalPass_cliffords seed.old seed.steps (spatial_seed_hadamard q)⟩
      factory := f123
      ent := e123 }
  let bundleTS : PreparedCliffordChain23TSlots label p seed.old ss :=
    { bundle := b
      prep_tslots := hts123.1
      clean_tslots := hts123.2 }
  refine ⟨⟨bundleTS⟩,
    liftTerminalSteps_degree seed.steps (spatial_seed_hadamard q) (spatial_seed_degree_four_tslots q),
    liftTerminalSteps_pure_hadamard seed.steps (spatial_seed_hadamard q), ?_, ?_, ?_⟩
  · rw [liftTerminalSteps_length]
    change (seed.chain.steps.map (retain seed.spectators)).length = q.length + 1
    rw [List.length_map, seed.chain.steps_length]
    change (Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).length = q.length + 1
    rw [Seed.emit_length, List.length_map]
  · exact (Fintype.card_congr (Seed.Native.Spatial.split q)).trans
      (Seed.Native.Spatial.register_width k q.length)
  · rw [liftTerminalSteps_bank_lengths]
    change (seed.steps.map fun st => st.bank.length).sum = seed.chain.sites
    simpa only [RoundState.steps, List.map_map, Function.comp_def, retain, List.length_map]
      using seed.chain.steps_sites

/-- Aligned mirror of `SpreadToCliffordSeed.spread_full_to_clifford_seed` carrying
`TSlots prepSlots7` and `TSlots cleanSlots7` on the seed factory. -/
theorem spread_full_to_clifford_seed_tslots {W : ℕ}
    (s : Seed.Native.Spread.Source W (2 * W)) :
    ∃ (r : Paper.Composition.Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23TSlots OrdinaryFlag.label s.flatten r ss) ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 4) ∧
      (∀ st ∈ ss, PureHadamardBoundary st) ∧
      ss.length ≤ 100 * (s.tDepth + 1) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        40000000 * (W + 1) ^ 3 * (s.tDepth + 1) ^ 2 := by
  let q := s.stage.numbered
  let f1 : FactorySplit (Circuit.run s.stage.toPass.prep
      (Relay.vacuum s.stage.toPass.resource.Wire)) 23 true :=
    SeedFactorySplit.clifford _ (SeedFactorySplit.spread_preparation_clifford s)
  have e1 : EntranceClocks 23 f1.prepare := EntranceClocks.nil (by decide)
  obtain ⟨bundle, hdeg, hhad, hlen, hcard, hsites⟩ :=
    encoded_to_clifford_seed_23_tslots OrdinaryFlag.label s.flatten q
      s.stage.toPass s.stage.pass_cliffords f1 e1 TSlots.nil TSlots.nil
  obtain ⟨_, time, width, _, _⟩ := s.physical_limits
  have hd : q.length + 1 ≤ 100 * (s.tDepth + 1) := by
    unfold depth Seed.Native.Spread.Source.clocks at time
    dsimp only [q]
    omega
  have hw : Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) ≤
      1000 * (W + 1) ^ 2 * (s.tDepth + 1) := by
    apply width.trans
    unfold Seed.Native.Spread.Source.wires Seed.Native.Spread.Source.widthPerClifford
    let sq := (W + 1) ^ 2
    have hW : W ≤ sq := by dsimp [sq]; nlinarith
    have h1 : 1 ≤ sq := Nat.one_le_pow 2 (W + 1) (by omega)
    have hCliff : 69 * (2 * W) + 86 * (2 * W) ^ 2 + 2 * W * (2 * W) ≤ 486 * sq := by
      dsimp [sq]; nlinarith
    have hD : 1 ≤ s.tDepth + 1 := by omega
    calc
      _ ≤ 2 * ((2 * W + 1) + (s.tDepth + 1) * (486 * sq) + s.tDepth * W) := by gcongr
      _ ≤ 2 * (3 * sq + (s.tDepth + 1) * (486 * sq) + (s.tDepth + 1) * sq) := by
        gcongr <;> omega
      _ ≤ 1000 * sq * (s.tDepth + 1) := by
        have hconst := Nat.le_mul_of_pos_right (3 * sq) hD
        nlinarith only [hconst, Nat.zero_le (sq * (s.tDepth + 1))]
      _ = _ := by dsimp [sq]
  refine ⟨_, _, bundle, hdeg, hhad, hlen.le.trans hd, ?_⟩
  rw [hcard, hsites]
  have hMass := seed_mass_bound_tslots q (s.stage.numbered_support (s.resources).2.2.2)
  calc
    _ ≤ 200 * Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire) *
          (q.length + 1) * (2 * W + 2) := hMass
    _ ≤ 200 * (1000 * (W + 1) ^ 2 * (s.tDepth + 1)) * (100 * (s.tDepth + 1)) * (2 * (W + 1)) := by
      have h2w : 2 * W + 2 = 2 * (W + 1) := by omega
      rw [h2w]
      gcongr
    _ = 40000000 * (W + 1) ^ 3 * (s.tDepth + 1) ^ 2 := by ring

/-- Iterate `E.pairingPass` `k` times while preserving `PreparedCliffordChain23TSlots`. -/
theorem TrackC2EngineTSlots.iteratePairing (E : TrackC2EngineTSlots)
    {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {label : L → Flags F} {p : Program L}
    (k : ℕ) (c : RichChain)
    (bundle : PreparedCliffordChain23TSlots label p c.reg c.toCliffordSteps)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (c' : RichChain),
      Nonempty (PreparedCliffordChain23TSlots label p c'.reg c'.toCliffordSteps) ∧
      c'.steps.length = pairCount^[k] c.steps.length ∧
      (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
      Direct99.totalSize c' ≤
        Direct99.iterConst E.passConst E.passExp k *
          (Direct99.totalSize c + 1) ^ Direct99.iterExp E.passExp k := by
  induction k with
  | zero =>
    refine ⟨c, ⟨bundle⟩, rfl, hdeg, ?_⟩
    simp only [Direct99.iterConst, Direct99.iterExp, pow_one, Nat.one_mul]
    exact Nat.le_succ _
  | succ k ih =>
    obtain ⟨c₁, ⟨bundle₁⟩, hlen₁, hdeg₁, hsize₁⟩ := ih
    obtain ⟨c₂, step, stepCliff, f, fEnt, fTp, fTc, hlen₂, hdeg₂, hsize₂⟩ := E.pairingPass c₁ hdeg₁
    refine ⟨c₂, ⟨bundle₁.appendPass step stepCliff f fEnt fTp fTc⟩, ?_, hdeg₂, ?_⟩
    · rw [hlen₂, hlen₁, Function.iterate_succ_apply']
    · exact Direct99.poly_comp_step hsize₁ hsize₂

/-- Project a `TrackC2EngineTSlots` to a plain `Direct99.TrackC2Engine`. -/
def TrackC2EngineTSlots.toEngine (E : TrackC2EngineTSlots) : Direct99.TrackC2Engine where
  passConst := E.passConst
  passExp := E.passExp
  passConst_pos := E.passConst_pos
  passExp_pos := E.passExp_pos
  pairingPass c hdeg := by
    obtain ⟨c', step, hcliff, f, hent, _, _, hlen, hdeg', hsz⟩ := E.pairingPass c hdeg
    exact ⟨c', step, hcliff, f, hent, hlen, hdeg', hsz⟩
  collapseConst := E.collapseConst
  collapseExp := E.collapseExp
  collapse32 c hlen hdeg := by
    obtain ⟨r', st0, st1, step, hcliff, f, hent, _, _, hdeg0, hdeg1, hsz⟩ := E.collapse32 c hlen hdeg
    exact ⟨r', st0, st1, step, hcliff, f, hent, hdeg0, hdeg1, hsz⟩

private theorem preTurnMass_congr {E₁ E₂ : Direct99.TrackC2Engine}
    (h1 : E₁.passConst = E₂.passConst) (h2 : E₁.passExp = E₂.passExp)
    (h3 : E₁.collapseConst = E₂.collapseConst) (h4 : E₁.collapseExp = E₂.collapseExp) :
    Direct99.preTurnMassConst E₁ = Direct99.preTurnMassConst E₂ ∧
    Direct99.preTurnMassExp E₁ = Direct99.preTurnMassExp E₂ := by
  unfold Direct99.preTurnMassConst Direct99.preTurnMassExp
    Direct99.afterPairingConst Direct99.afterPairingExp
  rw [h1, h2, h3, h4]
  exact ⟨rfl, rfl⟩

/-- Generic reduction of any full-spread source of T-depth `≤ 138` through an
abstract `TrackC2EngineTSlots` to a length-`≤ 2` Clifford chain (`allDeg ≤ 9`,
`outerDeg ≤ 8`) carrying `PreparedCliffordChain23TSlots`. -/
theorem TrackC2EngineTSlots.reduceSpread138 (E : TrackC2EngineTSlots)
    (W : ℕ) (s : Seed.Native.Spread.Source W (2 * W))
    (ht : s.tDepth ≤ 138) :
    ∃ (r : Paper.Composition.Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23TSlots OrdinaryFlag.label s.flatten r ss) ∧
      ss.length ≤ 2 ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 9) ∧
      (∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        Direct99.preTurnMassConst E.toEngine *
          (W + 1) ^ Direct99.preTurnMassExp E.toEngine := by
  obtain ⟨r₀, ss₀, ⟨bundle₀⟩, hdeg4, hhad, hlen₀, hmass₀⟩ := spread_full_to_clifford_seed_tslots s
  let c₀ : RichChain := ⟨r₀, liftPureHadamardSteps ss₀ hhad⟩
  have hc₀_steps : c₀.toCliffordSteps = ss₀ :=
    liftPureHadamardSteps_toCliffordSteps ss₀ hhad
  let bundleRich₀ : PreparedCliffordChain23TSlots OrdinaryFlag.label s.flatten c₀.reg c₀.toCliffordSteps :=
    hc₀_steps.symm ▸ bundle₀
  have hdeg8₀ : ∀ st ∈ c₀.steps, Bank.degreeLE st.bank 8 := by
    intro st hst
    have hmem : st.toCliffordStep ∈ ss₀ := by
      rw [← hc₀_steps]
      exact List.mem_map.mpr ⟨st, hst, rfl⟩
    exact Bank.degree_mono (hdeg4 st.toCliffordStep hmem) (by decide)
  have hc₀_len : c₀.steps.length ≤ 13900 := by
    have h1 : c₀.steps.length = ss₀.length := by
      rw [← RichChain.toCliffordSteps_length, hc₀_steps]
    rw [h1]
    exact hlen₀.trans (by omega)
  have hc₀_size : Direct99.totalSize c₀ ≤ Direct99.seed138MassConst * (W + 1) ^ 3 := by
    have hEq : c₀.mass = Fintype.card r₀.Wire + (ss₀.map fun st => st.bank.length).sum := by
      unfold RichChain.mass
      rw [← RichChain.toCliffordSteps_bank_sum, hc₀_steps]
    have hmass_le : c₀.mass ≤ 40000000 * (W + 1) ^ 3 * 139 ^ 2 := by
      rw [hEq]
      exact hmass₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have hlen_le : c₀.steps.length ≤ (W + 1) ^ 3 * 139 ^ 2 := by
      have h1 : 1 ≤ (W + 1) ^ 3 := Nat.one_le_pow 3 (W + 1) (Nat.succ_pos W)
      have h2 : 13900 ≤ 139 ^ 2 := by decide
      calc
        c₀.steps.length ≤ 13900 := hc₀_len
        _ ≤ 139 ^ 2 := h2
        _ = 1 * 139 ^ 2 := (Nat.one_mul _).symm
        _ ≤ (W + 1) ^ 3 * 139 ^ 2 := Nat.mul_le_mul_right _ h1
    calc
      Direct99.totalSize c₀ = c₀.mass + c₀.steps.length := rfl
      _ ≤ 40000000 * (W + 1) ^ 3 * 139 ^ 2 + (W + 1) ^ 3 * 139 ^ 2 :=
            Nat.add_le_add hmass_le hlen_le
      _ = Direct99.seed138MassConst * (W + 1) ^ 3 := by unfold Direct99.seed138MassConst; ring
  obtain ⟨c₁₄, ⟨bundle₁₄⟩, hlen₁₄, hdeg₁₄, hsize₁₄⟩ :=
    E.iteratePairing 14 c₀ bundleRich₀ hdeg8₀
  have hc₁₄_len : c₁₄.steps.length ≤ 3 :=
    hlen₁₄.le.trans (Direct99.pairCount_iter_14_le_three hc₀_len)
  have hc₁₄_size :
      Direct99.totalSize c₁₄ ≤
        Direct99.afterPairingConst E.toEngine *
          (W + 1) ^ Direct99.afterPairingExp E.toEngine :=
    Direct99.poly_comp_step hc₀_size hsize₁₄
  by_cases hle2 : c₁₄.steps.length ≤ 2
  · have hsmall : c₁₄.toCliffordSteps.length ≤ 2 := by
      rw [RichChain.toCliffordSteps_length]
      exact hle2
    have hdeg8_cliff : ∀ st ∈ c₁₄.toCliffordSteps, Bank.degreeLE st.bank 8 := by
      intro st hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hst
      exact hdeg₁₄ r hr
    have hallDeg : ∀ st ∈ c₁₄.toCliffordSteps, Bank.degreeLE st.bank 9 := fun st hst =>
      Bank.degree_mono (hdeg8_cliff st hst) (by decide)
    have houterDeg : ∀ st ∈ c₁₄.toCliffordSteps.dropLast, Bank.degreeLE st.bank 8 := fun st hst =>
      hdeg8_cliff st ((List.dropLast_sublist _).subset hst)
    have hstep : Fintype.card c₁₄.reg.Wire + c₁₄.totalMonomials ≤
        (E.toEngine.collapseConst + 1) *
          (Direct99.totalSize c₁₄ + 1) ^ max E.toEngine.collapseExp 1 := by
      change c₁₄.mass ≤ _
      calc
        c₁₄.mass ≤ Direct99.totalSize c₁₄ := Nat.le_add_right _ _
        _ ≤ Direct99.totalSize c₁₄ + 1 := Nat.le_succ _
        _ = 1 * (Direct99.totalSize c₁₄ + 1) ^ 1 := by simp
        _ ≤ (E.toEngine.collapseConst + 1) *
              (Direct99.totalSize c₁₄ + 1) ^ max E.toEngine.collapseExp 1 :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _))
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hmassFin : Fintype.card c₁₄.reg.Wire + c₁₄.totalMonomials ≤
        Direct99.preTurnMassConst E.toEngine *
          (W + 1) ^ Direct99.preTurnMassExp E.toEngine :=
      Direct99.poly_comp_step hc₁₄_size hstep
    refine ⟨c₁₄.reg, c₁₄.toCliffordSteps, ⟨bundle₁₄⟩, hsmall, hallDeg, houterDeg, ?_⟩
    rw [RichChain.toCliffordSteps_bank_sum]
    exact hmassFin
  · have heq3 : c₁₄.steps.length = 3 := by omega
    obtain ⟨r', st0, st1, step, stepCliff, f, fEnt, fTp, fTc, hdeg0, hdeg1, hcolMass⟩ :=
      E.collapse32 c₁₄ heq3 hdeg₁₄
    let bundleFin := bundle₁₄.appendPass step stepCliff f fEnt fTp fTc
    have hallDeg : ∀ st ∈ [st0, st1], Bank.degreeLE st.bank 9 := by
      intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact Bank.degree_mono hdeg0 (by decide)
      · exact hdeg1
    have houterDeg : ∀ st ∈ [st0, st1].dropLast, Bank.degreeLE st.bank 8 := by
      intro st hst
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hst
      exact hst ▸ hdeg0
    have hstep : Fintype.card r'.Wire + (st0.bank.length + st1.bank.length) ≤
        (E.toEngine.collapseConst + 1) *
          (Direct99.totalSize c₁₄ + 1) ^ max E.toEngine.collapseExp 1 := by
      calc
        Fintype.card r'.Wire + (st0.bank.length + st1.bank.length)
            = Fintype.card r'.Wire + st0.bank.length + st1.bank.length := (Nat.add_assoc ..).symm
        _ ≤ E.toEngine.collapseConst *
              (Direct99.totalSize c₁₄ + 1) ^ E.toEngine.collapseExp := hcolMass
        _ ≤ (E.toEngine.collapseConst + 1) *
              (Direct99.totalSize c₁₄ + 1) ^ max E.toEngine.collapseExp 1 :=
            Nat.mul_le_mul (Nat.le_succ _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hmassFin : Fintype.card r'.Wire + (st0.bank.length + st1.bank.length) ≤
        Direct99.preTurnMassConst E.toEngine *
          (W + 1) ^ Direct99.preTurnMassExp E.toEngine :=
      Direct99.poly_comp_step hc₁₄_size hstep
    refine ⟨r', [st0, st1], ⟨bundleFin⟩, le_rfl, hallDeg, houterDeg, ?_⟩
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using hmassFin

/-- Concrete instantiation of `TrackC2EngineTSlots.reduceSpread138` at `trackC2EngineTSlots99`
carrying the exact `preTurnMassConst trackC2Engine99` mass bound. -/
theorem reduceSpread138_tslots (W : ℕ) (s : Seed.Native.Spread.Source W (2 * W))
    (ht : s.tDepth ≤ 138) :
    ∃ (r : Paper.Composition.Register) (ss : List (CliffordStep r.Wire)),
      Nonempty (PreparedCliffordChain23TSlots OrdinaryFlag.label s.flatten r ss) ∧
      ss.length ≤ 2 ∧
      (∀ st ∈ ss, Bank.degreeLE st.bank 9) ∧
      (∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) ∧
      Fintype.card r.Wire + (ss.map fun st => st.bank.length).sum ≤
        Direct99.preTurnMassConst trackC2Engine99 *
          (W + 1) ^ Direct99.preTurnMassExp trackC2Engine99 := by
  obtain ⟨r, ss, hb, hsmall, hall, houter, hmass⟩ :=
    trackC2EngineTSlots99.reduceSpread138 W s ht
  have heq := preTurnMass_congr
    (E₁ := trackC2EngineTSlots99.toEngine) (E₂ := trackC2Engine99) rfl rfl rfl rfl
  rw [heq.1, heq.2] at hmass
  exact ⟨r, ss, hb, hsmall, hall, houter, hmass⟩

end AlignedChainEngine

/-! ## 4. Pure native depth-99 compilation with `tClocks ≤ 22` -/

section NativeTClocks22

private theorem relabel_cancel_sc {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_scale_sc {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

private theorem tensor_smul_left_sc {A B : Type} (z : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (z • ψ) φ = z • tensor ψ φ := by
  funext x
  simp only [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem tensor_smul_right_sc {A B : Type} (z : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor ψ (z • φ) = z • tensor ψ φ := by
  funext x
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

private theorem run_scale_sc {W : Type} [DecidableEq W] (p : Program W) (z : ℂ) (ψ : Ket W) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

private theorem vacuum_pair_sc (A B : Type) [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext x
  cases x <;> rfl

private theorem vacuum_relabel_sc {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) :
    relabel e (Relay.vacuum A) = Relay.vacuum B := by
  classical
  funext x
  have h : x ∘ e = (fun _ => false) ↔ x = fun _ => false := by
    constructor
    · intro hz
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hz (e.symm i)
    · rintro rfl; rfl
  simp [relabel, Relay.vacuum, basis, h]

private theorem padded_relabel_sc {L A B : Type} [Fintype A] [Fintype B]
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

private def oldFirstSC {L R W K : Type} (e : L ⊕ R ≃ W) :
    W ⊕ (W ⊕ K) ≃ L ⊕ (R ⊕ (W ⊕ K)) :=
  ((Equiv.sumAssoc W W K).symm.trans ((Equiv.sumCongr (Equiv.sumComm W W) (Equiv.refl K)).trans
    (Equiv.sumAssoc W W K))).trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumAssoc L R _))

private theorem pack_returned_sc {L R W K : Type} [Fintype R] [Fintype W] [Fintype K]
    (e : L ⊕ R ≃ W) (ψ : Ket L) :
    relabel (oldFirstSC (K := K) e)
      (tensor (Relay.vacuum W) (tensor (relabel e (tensor ψ (Relay.vacuum R))) (Relay.vacuum K))) =
      cleanInput ψ := by
  rw [clean_tensor, ← show Relay.vacuum (R ⊕ (W ⊕ K)) = NativeBank.basis _ from rfl,
    vacuum_pair_sc R (W ⊕ K), vacuum_pair_sc W K]
  have new (w : W) : oldFirstSC (K := K) e (.inl w) = .inr (.inr (.inl w)) := rfl
  have data (l : L) : oldFirstSC (K := K) e (.inr (.inl (e (.inl l)))) = .inl l := by
    simp [oldFirstSC]
  have resources (r : R) : oldFirstSC (K := K) e (.inr (.inl (e (.inr r)))) = .inr (.inl r) := by
    simp [oldFirstSC]
  have rest (k : K) : oldFirstSC e (.inr (.inr k)) = .inr (.inr (.inr k)) := rfl
  funext x
  simp only [relabel, tensor, Function.comp_def, new, data, resources, rest]
  ring

private theorem exitClocks_padRight_sc {A : Type} [DecidableEq A] {p : Program A}
    (hc : Factory.Schedule.TreeClock.ExitClocks p) (k : ℕ) :
    Factory.Schedule.TreeClock.ExitClocks (p ++ List.replicate k idle) := by
  constructor
  · simpa only [tick_padRight] using hc.firstT
  · simpa only [tick_padRight] using hc.secondHClear
  · simpa only [tick_padRight] using hc.thirdClear

private theorem cleanup_on_tensor_sc {L R W : Type} [DecidableEq L] [DecidableEq R]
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

private theorem entry_on_tensor_sc {L R W : Type} [DecidableEq L] [DecidableEq R]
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

private theorem tClocks_selectiveReturn_sc {W L R K : Type} [Fintype W] [Fintype L] [Fintype R]
    [Fintype K] [DecidableEq W] [DecidableEq L] [DecidableEq R] [DecidableEq K]
    (e : W ≃ L ⊕ R) (unprep : Program R) (retire : Program K) (hret : IsClifford retire) :
    tClocks (Relay.selectiveReturn e unprep retire) = tClocks unprep := by
  unfold Relay.selectiveReturn ScheduleGlues.overlap
  rw [tClocks_rename, tClocks_parallel_left_clifford (returnIntoZero_clifford L),
    tClocks_parallel_right_clifford hret, tClocks_parallel_right_clifford isClifford_nil]

/-- Fast 7-layer Choi core engine tracking exact `tClocks`:
`tClocks q = tClocks prep + tClocks coreBody + tClocks unprep`. -/
private theorem run_with_relocated_cleanup_fast_core_tClocks {L R W : Type}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (e : L ⊕ R ≃ W) (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) 10) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (undo : Circuit.run unprep ρ = Relay.vacuum R)
    (left mid right : Program W) (leftCliff : IsClifford left) (rightCliff : IsClifford right)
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
    ∃ (a : Paper.Composition.Register) (q : Program (L ⊕ a.Wire)),
      Clean q U ∧
      depth q = max (depth prep) 10 + depth coreBody + max 8 (depth unprep) ∧
      tClocks q = tClocks prep + tClocks coreBody + tClocks unprep ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200 * (Fintype.card W) ^ 2 + 47 * Fintype.card W := by
  let s := Relay.numberedExteriors left right leftCliff rightCliff
  let B := max (depth prep) 10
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
    CleanupPrefix.ofExitClocks (exitClocks_padRight_sc exitClocks _) (by rw [hUnprepPadLen]; omega)
  let a : Paper.Composition.Register := ⟨R ⊕ s.Scratch, inferInstance, inferInstance⟩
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
  let preEarly := parallel ([] : Program L) (parallel pSufR.prefixProg (Relay.prepareResources7 s))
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
  obtain ⟨ζ, ζunit, hChoiExact⟩ := Relay.prepare_resources7_exact s
  obtain ⟨γ, γunit, relayPrepared⟩ := s.prepare_exact
  have nonzero : β ≠ 0 := by intro h; simp [h] at βunit
  refine ⟨a, preEarly ++ middleFolded ++ post,
    ⟨ζ * (γ * β⁻¹), by rw [norm_mul, norm_mul, norm_inv, ζunit, γunit, βunit, inv_one, mul_one, one_mul], ?_⟩,
    ?_, ?_, ?_⟩
  · intro ψ
    have readyEarly : Circuit.run preEarly (cleanInput ψ) =
        ζ • tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
          (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) := by
      change Circuit.run (parallel ([] : Program L)
        (parallel pSufR.prefixProg (Relay.prepareResources7 s))) (cleanInput ψ) = _
      rw [clean_tensor, show (basis fun _ : R ⊕ s.Scratch => false) = Relay.vacuum (R ⊕ s.Scratch) from rfl,
        vacuum_pair_sc, parallel_run, parallel_run, run_nil, hChoiExact,
        tensor_smul_right_sc, tensor_smul_right_sc]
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
          simpa only [Equiv.symm_symm] using relabel_cancel_sc numE.symm u
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel_sc numE v]
        rw [rename_run, cancelRight]
      rw [renProg]
      change relabel (unnumberOutput s) (relabel Lout (relabel numE
        (Circuit.run (([enterBell0 s] ++ coreBody ++ [Relay.flipLayer.rename coreOut]).map
          (Layer.rename numE.symm.toEmbedding)) _))) = _
      rw [returned, inp, run_scale_sc, relabel_scale_sc, relabel_scale_sc,
        coreExact (relabel eW χ), s.handoff_factorization]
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
      have zeroW : relabel eW.symm (Relay.vacuum (Fin (Fintype.card W))) = Relay.vacuum W :=
        vacuum_relabel_sc eW.symm
      change tensor (relabel eW.symm (relabel eW (Circuit.run right (Circuit.run mid (Circuit.run left χ)))))
        (tensor (relabel eW.symm (Relay.vacuum (Fin (Fintype.card W)))) (Relay.handoffResidual s)) = _
      rw [relabel_cancel_sc eW, zeroW]
    have coreOutState :
        relabel exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (ζ * (γ * β⁻¹)) • tensor (relabel e (tensor (U ψ) ρ'))
            (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      rw [readyEarly, run_scale_sc, relabel_scale_sc,
        show (ζ * (γ * β⁻¹)) • _ = ζ • ((γ * β⁻¹) • _) from (smul_smul ..).symm]
      congr 1
      have unscale :
          Circuit.run right (Circuit.run mid (Circuit.run left
            (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
            β⁻¹ • relabel e (tensor (U ψ) ρ) := by
        rw [← exactAction ψ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
      rw [← relabel_cancel_sc E (tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))), renamed]
      change relabel exit (Circuit.run ((enBound ++ namedCore ++ exBound).map (Layer.rename E.symm.toEmbedding)) _) = _
      rw [rename_run, show exit = E.trans namedLout from rfl]
      change relabel namedLout (relabel E (relabel E.symm _)) = _
      rw [show ∀ v : Ket (W ⊕ s.Scratch), relabel E (relabel E.symm v) = v from relabel_cancel_sc E.symm]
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
        rw [hMap, entry_on_tensor_sc s e [pSufR.first, pSufR.second, pSufR.third] ψ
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
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel_sc namedLout χ]
        rw [rename_run]
        simpa only [Equiv.symm_symm] using relabel_cancel_sc namedLout.symm _
      rw [placedOut, ← run_append, ← run_append, ← List.append_assoc, namedCoreAction, unscale]
      rw [tensor_smul_left_sc, run_scale_sc, run_scale_sc, smul_smul]
      congr 1
      have hMapOut : [c.first, c.second, c.third] = earlyOut.map (Layer.rename f) := rfl
      rw [hMapOut]
      exact cleanup_on_tensor_sc s e earlyOut (U ψ) ρ _
    have returnAction :
        Circuit.run post (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (ζ * (γ * β⁻¹)) • relabel exit.symm
            (tensor (Relay.vacuum W)
              (tensor (relabel e (tensor (U ψ) (Relay.vacuum R)))
                (Relay.vacuum (Relay.HandoffRest s)))) := by
      conv_lhs => arg 2; rw [← relabel_cancel_sc exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))), coreOutState]
      change Circuit.run ((Relay.selectiveReturn e.symm exPrefR.rest (Relay.retireHandoff s)).map
        (Layer.rename exit.symm.toEmbedding)) _ = _
      have ret := Relay.selective_return_exact e.symm exPrefR.rest (Relay.retireHandoff s) (U ψ) ρ'
        (Relay.handoffResidual s) finishes (Relay.retire_handoff_exact s)
      rw [Equiv.symm_symm] at ret
      rw [rename_run, run_scale_sc, ret, relabel_scale_sc]
    rw [run_append, run_append, returnAction]
    have ecomp : ∀ x : L, ((oldFirstSC (K := Relay.HandoffRest s) e).symm.trans exit.symm) (.inl x) = .inl x := by
      intro x
      apply exit.injective
      change exit (exit.symm ((oldFirstSC e).symm (.inl x))) = exit (.inl x)
      rw [Equiv.apply_symm_apply]
      change Sum.inr (Sum.inl (e (.inl x))) = (unnumberOutput s) (Lout (.inl (Fintype.equivFin W (e (.inl x)))))
      rw [hOld]
      simp [unnumberOutput]
    congr 1
    let returned := tensor (Relay.vacuum W)
      (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))
    change relabel exit.symm returned = _
    rw [← relabel_cancel_sc (oldFirstSC (K := Relay.HandoffRest s) e) returned, pack_returned_sc]
    exact padded_relabel_sc _ ecomp _
  · have hPreLen : depth pSufR.prefixProg = B - 3 := by
      have h := pSufR.prefix_depth
      rw [hPrepPadLen] at h; omega
    have hPreEarly : depth preEarly = B - 3 := by
      change depth (parallel ([] : Program L) (parallel pSufR.prefixProg (Relay.prepareResources7 s))) = _
      rw [parallel_depth, parallel_depth, show depth ([] : Program L) = 0 from rfl, Nat.zero_max, hPreLen,
        Relay.prepare_resources7_depth]
      dsimp [B]; omega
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
  · have htPreEarly : tClocks preEarly = tClocks pSufR.prefixProg := by
      dsimp only [preEarly]
      rw [tClocks_parallel_left_clifford isClifford_nil,
        tClocks_parallel_right_clifford (prepareResources7_clifford s)]
    have htEn : tClocks enBound = tClocks [pSufR.first, pSufR.second, pSufR.third] := by
      dsimp only [enBound]
      rw [tClocks_entranceBoundary]
      have hmap : [pSuf.first, pSuf.second, pSuf.third] =
          [pSufR.first, pSufR.second, pSufR.third].map (Layer.rename f) := rfl
      rw [hmap, tClocks_rename]
    have htEx : tClocks exBound = tClocks [exPrefR.first, exPrefR.second, exPrefR.third] := by
      dsimp only [exBound]
      rw [tClocks_exitBoundary]
      have hmap : [c.first, c.second, c.third] =
          [exPrefR.first, exPrefR.second, exPrefR.third].map (Layer.rename f) := rfl
      rw [hmap, tClocks_rename]
    have htPost : tClocks post = tClocks exPrefR.rest := by
      dsimp only [post]
      rw [tClocks_rename, tClocks_selectiveReturn_sc _ _ _ (retireHandoff_clifford s)]
    have htPrepSum : tClocks pSufR.prefixProg + tClocks [pSufR.first, pSufR.second, pSufR.third] =
        tClocks prep := by
      have h := congrArg tClocks pSufR.tape
      rw [tClocks_padRight, tClocks_append] at h
      exact h.symm
    have htUnprepSum : tClocks [exPrefR.first, exPrefR.second, exPrefR.third] + tClocks exPrefR.rest =
        tClocks unprep := by
      have h := congrArg tClocks exPrefR.tape
      change tClocks (unprep ++ List.replicate (3 - depth unprep) idle) =
        tClocks ([exPrefR.first, exPrefR.second, exPrefR.third] ++ exPrefR.rest) at h
      rw [tClocks_padRight, tClocks_append] at h
      exact h.symm
    rw [tClocks_append, tClocks_append, htPreEarly, htPost]
    dsimp only [middleFolded]
    rw [tClocks_rename, tClocks_append, tClocks_append, htEn, htEx]
    dsimp only [namedCore]
    rw [tClocks_rename]
    omega
  · change Fintype.card (L ⊕ (R ⊕ s.Scratch)) ≤ _
    let numbered := Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl s.Scratch)
    rw [Fintype.card_congr (E.trans numbered)]
    exact s.total_width

private theorem clean_tensor_scalar_sc {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    z • cleanInput (A := J) ψ = cleanInput (z • ψ) := by
  funext w
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem compile_with_factories_fast_tClocks {A L R : Type}
    [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {q : ℕ} (hq : 2 ≤ q)
    (c : NamedClocks A (q + 1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R)
    (prepClocks : EntranceClocks (max (depth prep) 10) prep)
    (exitClocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (clear : Circuit.run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • Circuit.run c.program (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out ≤ max (depth prep) 10 + (10 + (q + 1 + 5 * q)) + max 8 (depth unprep) ∧
      tClocks out ≤ tClocks prep + (q + 1) + tClocks unprep ∧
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
  have clearAll : Circuit.run post σ = Relay.vacuum (R ⊕ c.Workspace) := by
    change Circuit.run (Circuit.parallel unprep []) (tensor ρ (Relay.vacuum c.Workspace)) = _
    rw [parallel_run, clear, run_nil, vacuum_pair_sc R c.Workspace]
  have exactAction (ψ : Ket L) :
      β • Circuit.run c.lastPivot (Circuit.run c.middlePivot (Circuit.run c.firstPivot (relabel E
        (tensor ψ (Circuit.run pre (Relay.vacuum (R ⊕ c.Workspace))))))) =
        relabel E (tensor (U ψ) σ) := by
    change β • Circuit.run c.lastPivot (Circuit.run c.middlePivot (Circuit.run c.firstPivot (relabel E
      (tensor ψ (Circuit.run (Circuit.parallel prep []) (Relay.vacuum (R ⊕ c.Workspace))))))) = _
    rw [vacuum_pair_sc R c.Workspace, parallel_run, run_nil, assembled, ← run_append, ← run_append,
      ← List.append_assoc, c.pivot_exact, clean_tensor_scalar_sc, action]
    exact (assembled (U ψ) ρ).symm
  have preClocks : EntranceClocks (max (depth pre) 10) pre := by
    rw [preDepth]
    exact prepClocks.parallel (EntranceClocks.nil (by omega))
  have postClocks : Factory.Schedule.TreeClock.ExitClocks post :=
    exitClocks.parallel Factory.Schedule.TreeClock.ExitClocks.nil
  let s := Relay.numberedExteriors c.firstPivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
  let ι : Pivots.Wires c.number.normalize.graph ↪ Fin (Fintype.card (A ⊕ c.Workspace)) :=
    (namedPivotEmbed c).trans (Fintype.equivFin (A ⊕ c.Workspace)).toEmbedding
  have hMidEq : GeneralClifford.numbered c.middlePivot =
      (Pivots.middle c.number.normalize.graph).map (Layer.rename ι) := by
    rw [GeneralClifford.numbered, named_middlePivot_eq c, List.map_map]
    apply List.map_congr_left
    intro l _
    exact rename_layer_trans _ _ l
  obtain ⟨a, out, clean, dep, htc, wid⟩ :=
    run_with_relocated_cleanup_fast_core_tClocks E pre post preClocks postClocks σ clearAll
      c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
      (overlappedLayout s) (overlapped_layout_old s) (overlappedCoreInto s)
      (overlapped_layout_live s) (overlappedCore s c.number.normalize.graph ι)
      (fun ψ => by rw [hMidEq]; exact overlappedCore_exact s c.number.normalize.graph hq ι ψ)
      U β βunit exactAction
  refine ⟨a, out, clean, ?_, ?_, wid⟩
  · rw [dep, preDepth, postDepth, overlappedCore_depth s c.number.normalize.graph hq ι]
  · have hpreT : tClocks pre = tClocks prep := tClocks_parallel_right_clifford isClifford_nil
    have hpostT : tClocks post = tClocks unprep := tClocks_parallel_right_clifford isClifford_nil
    have hcoreT := overlappedCore_tClocks s c.number.normalize.graph hq ι
    rw [htc, hpreT, hpostT]
    omega

private theorem compile_folded_pass_fast_tClocks_22 {L F : Type}
    [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    (label : L → Flags F) (p : Program L)
    (y : Active) (s : Chain (flagged label p) y) (cliff : s.cliffords)
    (size : ℕ) (b : Paper.Composition.Register) (ρ : Ket b.Wire)
    (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) 23 true)
    (prepClocks : EntranceClocks 23 factory.prepare)
    (prepTS : TSlots prepSlots7 factory.prepare)
    (cleanTS : TSlots cleanSlots7 factory.cleanup)
    (tape : NamedClocks (y.Wire ⊕ b.Wire) 6) (z : ℂ)
    (width : Fintype.card (y.Wire ⊕ b.Wire) ≤ size) (zunit : ‖z‖ = 1)
    (sectorTurn : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      Circuit.run tape.program (tensor (passPrefix s.fold (tensor ψ (basis fun _ => true))) ρ) =
        z • tensor (passPrefix s.fold (tensor φ (basis fun _ => false))) ρ) :
    ∃ (a : Paper.Composition.Register) (q : Program (L ⊕ a.Wire)),
      Clean q (Circuit.run p) ∧
      depth q ≤ 99 ∧
      tClocks q ≤ 22 ∧
      Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size := by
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
    CubicStage.clifford_parallel _ _ (s.fold_cliffords cliff).1.general isClifford_nil
  have exitClifford : IsClifford exit :=
    CubicStage.clifford_parallel _ _ (Pivots.inverse_clifford u.before (s.fold_cliffords cliff).1.general)
      isClifford_nil
  have dataClifford : IsClifford data :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (zero_clifford p) isClifford_nil)
  let clocks : NamedClocks (y.Wire ⊕ b.Wire) ((1 + 6) + 1) :=
    ((((start.append (.ofClifford enter enterClifford)).append tape).append
      (.ofClifford exit exitClifford)).append stop).append (.ofClifford data dataClifford)
  let prepared := tensor (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) ρ
  let residual := Circuit.run factory.startCleanup.program prepared
  let vac := tensor (Relay.vacuum (Flags F)) residual
  have init : depth pre ≤ 23 := by
    change depth (parallel (initFlags F) factory.prepare) ≤ 23
    rw [parallel_depth, initFlags_depth]
    exact max_le (by decide) factory.prep_depth
  have clearDepth : depth post ≤ 23 := by
    change depth (parallel ([] : Program (Flags F)) factory.cleanup) ≤ 23
    rw [parallel_depth]
    exact max_le (Nat.zero_le _) factory.cleanup_depth
  have clear : Circuit.run post vac = Relay.vacuum (Flags F ⊕ resources) := by
    change Circuit.run (parallel ([] : Program (Flags F)) factory.cleanup)
      (tensor (Relay.vacuum (Flags F)) residual) = _
    rw [parallel_run, run_nil, show Circuit.run factory.cleanup residual = Relay.vacuum resources
      from factory.restored, vacuum_pair_sc (Flags F) resources]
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
    rw [vacuum_pair_sc, parallel_run, initFlags_uniform]
  have resourceAction (χ : Ket dataFlags) (η : Ket resources) (c : NamedClocks resources 1) :
      Circuit.run (((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel c).rename E.toEmbedding).program
        (relabel E (tensor χ η)) = relabel E (tensor χ (Circuit.run c.program η)) := by
    rw [NamedClocks.rename_exact, NamedClocks.parallel_idle_exact]
  have exactAction (ψ : Ket L) :
      z⁻¹ • Circuit.run clocks.program
        (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources))))) =
        relabel e (tensor (Circuit.run p ψ) vac) := by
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
      rw [turned, run_scale_sc, supplied]
      change z • Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil, passPrefix, Inverse.cancel]
      rfl
    have finished :
        Circuit.run data (Circuit.run stop.program
          (z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared))) =
        z • relabel e (tensor (Circuit.run p ψ) vac) := by
      rw [run_scale_sc, run_scale_sc, show stop = _ from rfl, resourceAction, ← factor]
      change z • Circuit.run ((parallel (cliffordPart p)
        ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map (Layer.rename e.toEmbedding))
        (relabel e (tensor φ vac)) = _
      rw [rename_run, parallel_run, run_nil, same]
    have nz : z ≠ 0 := by intro h; simp [h] at zunit
    simp only [clocks, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [entered, exited, finished, smul_smul, inv_mul_cancel₀ nz, one_smul]
  have unit : ‖z⁻¹‖ = 1 := by rw [norm_inv, zunit, inv_one]
  let pre23 := pre ++ List.replicate (23 - depth pre) idle
  have hPre23Len : depth pre23 = 23 := by
    have hInit : pre.length ≤ 23 := init
    simp only [pre23, depth, List.length_append, List.length_replicate]
    omega
  have hPre23Max : max (depth pre23) 10 = 23 := by
    rw [hPre23Len]; decide
  have hPre23Run : Circuit.run pre23 (Relay.vacuum (Flags F ⊕ resources)) =
      Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)) := run_padRight pre _ _
  have hPre23Clocks : EntranceClocks (max (depth pre23) 10) pre23 := by
    rw [hPre23Max]
    exact ((entrance_clocks_initFlags F (by decide)).parallel prepClocks).padRight _
  have safeExit : Factory.Schedule.TreeClock.ExitClocks post :=
    Factory.Schedule.TreeClock.ExitClocks.nil.parallel (factory.cleanup_clocks rfl)
  have exactAction23 (ψ : Ket L) :
      z⁻¹ • Circuit.run clocks.program
        (relabel e (tensor ψ (Circuit.run pre23 (Relay.vacuum (Flags F ⊕ resources))))) =
        relabel e (tensor (Circuit.run p ψ) vac) := by
    rw [hPre23Run]; exact exactAction ψ
  obtain ⟨a, q, clean, dep, htc, wid⟩ :=
    compile_with_factories_fast_tClocks (q := 7) (by decide) clocks e pre23 post
      hPre23Clocks safeExit vac clear (Circuit.run p) z⁻¹ unit exactAction23
  have htPre : tClocks pre23 ≤ 7 := by
    dsimp only [pre23, pre]
    rw [tClocks_padRight, tClocks_parallel_left_clifford (initFlags_clifford F)]
    exact (tClocks_le_card prepTS).trans_eq prepSlots7_card
  have htPost : tClocks post ≤ 7 := by
    dsimp only [post]
    rw [tClocks_parallel_left_clifford isClifford_nil]
    exact (tClocks_le_card cleanTS).trans_eq cleanSlots7_card
  refine ⟨a, q, clean, ?_, ?_, wid.trans ?_⟩
  · rw [hPre23Max] at dep
    have hmax : max 8 (depth post) ≤ 23 := max_le (by decide) clearDepth
    omega
  · omega
  · have capacity : 7 + 1 ≤ 12 := by decide
    have live : clocks.liveCount ≤ size + 12 * size + (12 * size) ^ 2 :=
      clocks.liveCount_le_for_clocks.trans (by gcongr)
    unfold twelveClockWidth
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left live 2))
      (Nat.mul_le_mul_left _ live)

private theorem certified_terminal_99_tClocks_22 {L F : Type}
    [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {label : L → Flags F} {p : Program L}
    {r : Paper.Composition.Register} {ss : List (CliffordStep r.Wire)}
    (c : PreparedCliffordChain23TSlots label p r ss)
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, Bank.degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (Circuit.run p) ∧
      depth out ≤ 99 ∧
      tClocks out ≤ 22 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        twelveClockWidth (Fintype.card r.Wire +
          terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum) := by
  obtain ⟨turn, sectors⟩ := CliffordTurn.folded_turn_sectors label p r ss c.bundle.s c.bundle.cliff
  obtain ⟨U, terminal, time, ex, en, tp, tc, width, exactTurn⟩ :=
    FactoryTSlots23.folded_clifford_stage_six_23_with_tslots turn ss small allDeg outerDeg
  let b : Paper.Composition.Register := ⟨terminal.Work, terminal.finite, terminal.eq⟩
  let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
  let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
  let factory : FactorySplit terminal.ready 23 true := {
    prepare := terminal.prep
    finish := finish
    startCleanup := startCleanup
    cleanup := terminal.suffix
    prep_depth := time.1
    cleanup_depth := time.2
    cleanup_clocks _ := ex
    prepared := by
      simp only [finish, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.prepared
    restored := by
      simp only [startCleanup, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.clear }
  have htsBoth := FactoryTSlots23.FactorySplit.parallel_tslots c.bundle.factory factory
    ⟨c.prep_tslots, c.clean_tslots⟩ ⟨tp, tc⟩
  refine compile_folded_pass_fast_tClocks_22 label p (CliffordChain.banks r ss)
    c.bundle.s c.bundle.cliff
    (Fintype.card r.Wire +
      terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum)
    b terminal.ready (c.bundle.factory.parallel factory)
    (c.bundle.ent.parallel en) htsBoth.1 htsBoth.2 terminal.clocks turn.scalar⁻¹
    ?_ ?_ ?_
  · rw [Fintype.card_sum]
    dsimp only [Pivots.terminal23WidthFactor] at width
    exact Nat.add_le_add_left width (Fintype.card r.Wire)
  · rw [norm_inv, turn.unit, inv_one]
  · intro ψ φ same
    have nz : turn.scalar ≠ 0 := by intro bad; simpa [bad] using turn.unit
    have hU : U (passPrefix c.bundle.s.fold (tensor ψ (basis fun _ => true))) =
        turn.scalar⁻¹ • passPrefix c.bundle.s.fold (tensor φ (basis fun _ => false)) := by
      have h := exactTurn (passPrefix c.bundle.s.fold (tensor ψ (basis fun _ => true)))
      rw [sectors ψ φ same] at h
      have h2 := congrArg (turn.scalar⁻¹ • ·) h
      simpa only [smul_smul, inv_mul_cancel₀ nz, one_smul] using h2
    rw [terminal.exact_action, hU, tensor_smul_left_sc]

private theorem twelveClockWidth_stage2_bound (E : Direct99.TrackC2Engine) {A B W : ℕ}
    (h : A + B ≤ Direct99.preTurnMassConst E * (W + 1) ^ Direct99.preTurnMassExp E) :
    twelveClockWidth (A + terminal23WidthFactor * (2 + 2 ^ 9) * B) ≤
      E.toStage2Compiler.polyConst * (W + 1) ^ E.toStage2Compiler.polyExp :=
  Direct99.twelveClockWidth_poly_bound h

/-- **Pure native depth-99 compilation with at most 22 T-clocks** (`7 + 8 + 7 = 22`)
for every depth-≤-138 native circuit on `Fin W`, matching the exact polynomial width
bound of `stage2Compiler99`. -/
theorem direct_99_stage2_tClocks_22 (W : ℕ) (c : Program (Fin W)) (hc : c.length ≤ 138) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin W ⊕ a.Wire)),
      Clean out (Circuit.run c) ∧
      depth out ≤ 99 ∧
      tClocks out ≤ 22 ∧
      Fintype.card (Fin W ⊕ a.Wire) ≤
        stage2Compiler99.polyConst * (W + 1) ^ stage2Compiler99.polyExp := by
  obtain ⟨s, hrun, ht⟩ := TwoStage.native_to_spread_source c
  obtain ⟨r, ss, ⟨bundleTS⟩, hsmall, hallDeg, houterDeg, hmass⟩ :=
    reduceSpread138_tslots W s (ht.trans hc)
  obtain ⟨a, out, ⟨ζ, hζ, hact⟩, hdep, htc, hwid⟩ :=
    certified_terminal_99_tClocks_22 bundleTS hsmall hallDeg houterDeg
  refine ⟨a, out, ⟨ζ, hζ, fun ψ => by simpa only [hrun] using hact ψ⟩, hdep, htc, ?_⟩
  exact hwid.trans (twelveClockWidth_stage2_bound trackC2Engine99 hmass)

end NativeTClocks22

/-! ## 5. `SplitClean` structure, `compile_folded_pass_split`, `splitClean99_stage2`, and `SplitClean.ofStage1` -/

section SplitCleanSection

set_option backward.isDefEq.respectTransparency true

/-- Split clean compilation separating:
- ancilla-only `prep` (exact depth `42`, T-clocks in `prepSlots8`, card 8),
- logical-plus-ancilla `mid` (exact depth `45`, at most `6` T-bearing clocks),
- ancilla-only `unprep` (depth `≤ 42`, T-clocks in `unprepSlots8`, card 8). -/
structure SplitClean {L : Type} [Fintype L] [DecidableEq L] (U : Ket L → Ket L) where
  work : Paper.Composition.Register
  prep : Program work.Wire
  mid : Program (L ⊕ work.Wire)
  unprep : Program work.Wire
  residual : Ket work.Wire
  phase : ℂ
  unit : ‖phase‖ = 1
  mid_exact : ∀ ψ : Ket L,
    Circuit.run mid (tensor ψ (Circuit.run prep (Relay.vacuum work.Wire))) =
      phase • tensor (U ψ) residual
  unprep_exact : Circuit.run unprep residual = Relay.vacuum work.Wire
  prep_depth : depth prep = 42
  prep_tslots : TSlots prepSlots8 prep
  mid_depth : depth mid = 45
  mid_tClocks : tClocks mid ≤ 6
  unprep_depth : depth unprep ≤ 42
  unprep_tslots : TSlots unprepSlots8 unprep

/-- Polynomial width bound for `compile_folded_pass_split`. -/
def splitWidthBound (size : ℕ) : ℕ := 3 * Turn.twelveClockWidth size

/-! ### Generic wire-restriction and single-relay execution helpers -/

/-- Any equivalence `e : L ⊕ A ≃ L ⊕ B` fixing `.inl` restricts to an equivalence `A ≃ B`. -/
private def restrictRight {L A B : Type} (e : L ⊕ A ≃ L ⊕ B)
    (hfix : ∀ l, e (.inl l) = .inl l) : A ≃ B :=
  Relay.scratchPart e hfix

private theorem restrictRight_sumCongr {L A B : Type} (e : L ⊕ A ≃ L ⊕ B)
    (hfix : ∀ l, e (.inl l) = .inl l) :
    Equiv.sumCongr (Equiv.refl L) (restrictRight e hfix) = e := by
  apply Equiv.ext
  rintro (l | a)
  · exact (hfix l).symm
  · exact (Classical.choose_spec (Relay.fixed_right e hfix a)).symm

private theorem relabel_refl_sc {A : Type} (ψ : Ket A) :
    relabel (Equiv.refl A) ψ = ψ := rfl

private theorem relabel_trans_sc {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := rfl

private theorem relabel_sumCongr_tensor {A₁ A₂ B₁ B₂ : Type}
    (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂) (ψ : Ket A₁) (φ : Ket A₂) :
    relabel (Equiv.sumCongr e₁ e₂) (tensor ψ φ) = tensor (relabel e₁ ψ) (relabel e₂ φ) := rfl

private theorem relabel_sumAssoc_tensor {A B C : Type} (ψ : Ket A) (φ : Ket B) (χ : Ket C) :
    relabel (Equiv.sumAssoc A B C) (tensor (tensor ψ φ) χ) = tensor ψ (tensor φ χ) := by
  funext x
  exact mul_assoc ..

private theorem relabel_sumAssoc_symm_tensor {A B C : Type} (ψ : Ket A) (φ : Ket B) (χ : Ket C) :
    relabel (Equiv.sumAssoc A B C).symm (tensor ψ (tensor φ χ)) = tensor (tensor ψ φ) χ := by
  funext x
  exact (mul_assoc ..).symm

/-- Exact semantics of running a named relay with `coreBody` and output layout `Lout`
on `tensor χ (run (prepareResources s) (vacuum s.Scratch))`. -/
private theorem named_relay_core_exact {W : Type} [Fintype W] [DecidableEq W]
    (left mid right : Program W) (leftCliff : IsClifford left) (rightCliff : IsClifford right)
    (Lout : (Relay.numberedExteriors left right leftCliff rightCliff).Physical ≃
      Fin (Fintype.card W) ⊕ (Fin (Fintype.card W) ⊕
        Relay.HandoffRest (Relay.numberedExteriors left right leftCliff rightCliff)))
    (coreOut : Relay.Core (Fintype.card W) ↪
      (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (coreBody : Program (Relay.numberedExteriors left right leftCliff rightCliff).Physical)
    (coreExact : ∀ ψ : Ket (Fin (Fintype.card W)),
      relabel Lout (Circuit.run ([enterBell0 _] ++ coreBody ++ [Relay.flipLayer.rename coreOut])
        ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ)) =
      relabel (Relay.numberedExteriors left right leftCliff rightCliff).handoffLayout
        (Circuit.run ((Relay.numberedExteriors left right leftCliff rightCliff).handoff
          (GeneralClifford.numbered mid))
          ((Relay.numberedExteriors left right leftCliff rightCliff).prepared ψ))) :
    let s := Relay.numberedExteriors left right leftCliff rightCliff
    let namedLout : W ⊕ s.Scratch ≃ W ⊕ (W ⊕ Relay.HandoffRest s) :=
      (numbering s).trans (Lout.trans (unnumberOutput s))
    let prog : Program (W ⊕ s.Scratch) :=
      ([enterBell0 s] ++ coreBody ++ [Relay.flipLayer.rename coreOut]).map
        (Layer.rename (numbering s).symm.toEmbedding)
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ χ : Ket W,
      relabel namedLout
        (Circuit.run prog (tensor χ (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))) =
      γ • tensor (Circuit.run right (Circuit.run mid (Circuit.run left χ)))
        (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
  intro s namedLout prog
  obtain ⟨γ, γunit, relayPrepared⟩ := s.prepare_exact
  refine ⟨γ, γunit, fun χ => ?_⟩
  let numE := numbering s
  let eW := Fintype.equivFin W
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
      simpa only [Equiv.symm_symm] using relabel_cancel_sc numE.symm u
    conv_lhs => arg 2; arg 2; rw [← relabel_cancel_sc numE v]
    rw [rename_run, cancelRight]
  change relabel (unnumberOutput s) (relabel Lout (relabel numE (Circuit.run prog _))) = _
  rw [returned, inp, run_scale_sc, relabel_scale_sc, relabel_scale_sc,
    coreExact (relabel eW χ), s.handoff_factorization]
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
  have zeroW : relabel eW.symm (Relay.vacuum (Fin (Fintype.card W))) = Relay.vacuum W :=
    vacuum_relabel_sc eW.symm
  change tensor (relabel eW.symm (relabel eW (Circuit.run right (Circuit.run mid (Circuit.run left χ)))))
    (tensor (relabel eW.symm (Relay.vacuum (Fin (Fintype.card W)))) (Relay.handoffResidual s)) = _
  rw [relabel_cancel_sc eW, zeroW]

/-- Exact action of running a single-clock `NamedClocks R 1` through `shortCore`. -/
private theorem shortCore_one_clock_exact {R : Type} [Fintype R] [DecidableEq R]
    (c : NamedClocks R 1) :
    let s := Relay.numberedExteriors c.firstPivot c.lastPivot
      c.firstPivot_clifford c.lastPivot_clifford
    let prog : Program ((R ⊕ c.Workspace) ⊕ s.Scratch) :=
      ([enterBell0 s] ++ shortCore s (GeneralClifford.numbered c.middlePivot) ++ [leaveRear s]).map
        (Layer.rename (numbering s).symm.toEmbedding)
    let eOut : (R ⊕ c.Workspace) ⊕ s.Scratch ≃
        R ⊕ (c.Workspace ⊕ ((R ⊕ c.Workspace) ⊕ Relay.HandoffRest s)) :=
      (namedExitHandoffLayout s).trans
        (Equiv.sumAssoc R c.Workspace ((R ⊕ c.Workspace) ⊕ Relay.HandoffRest s))
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ χ : Ket R,
      relabel eOut
        (Circuit.run prog
          (tensor (tensor χ (Relay.vacuum c.Workspace))
            (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))) =
      γ • tensor (Circuit.run c.program χ)
        (tensor (Relay.vacuum c.Workspace)
          (tensor (Relay.vacuum (R ⊕ c.Workspace)) (Relay.handoffResidual s))) := by
  intro s prog eOut
  obtain ⟨γ, γunit, hact⟩ :=
    named_relay_core_exact c.firstPivot c.middlePivot c.lastPivot
      c.firstPivot_clifford c.lastPivot_clifford
      (exitHandoffLayout s) (coreInto s)
      (shortCore s (GeneralClifford.numbered c.middlePivot))
      (fun ψ => shortCore_exact s (GeneralClifford.numbered c.middlePivot) (s.prepared ψ))
  refine ⟨γ, γunit, fun χ => ?_⟩
  have hpiv : Circuit.run c.lastPivot (Circuit.run c.middlePivot
      (Circuit.run c.firstPivot (tensor χ (Relay.vacuum c.Workspace)))) =
      tensor (Circuit.run c.program χ) (Relay.vacuum c.Workspace) := by
    have hclean : tensor χ (Relay.vacuum c.Workspace) = cleanInput χ := (clean_tensor χ).symm
    rw [hclean, ← run_append, ← run_append, ← List.append_assoc, c.pivot_exact, clean_tensor]
    rfl
  change relabel (Equiv.sumAssoc R c.Workspace _)
    (relabel (namedExitHandoffLayout s) (Circuit.run prog _)) = _
  dsimp only [prog, namedExitHandoffLayout, leaveRear]
  rw [hact (tensor χ (Relay.vacuum c.Workspace)), hpiv, relabel_scale_sc, relabel_sumAssoc_tensor]

/-- Explicit decomposition of `((L ⊕ R_0) ⊕ ((L ⊕ R_0) ⊕ K))` isolating the old `L`
(first) and new `L` (second) on the left, while pulling the new `R` factor out of `R_0`. -/
private def midReturnSplit (L F R Wk K : Type) :
    ((L ⊕ ((Flags F ⊕ R) ⊕ Wk)) ⊕ ((L ⊕ ((Flags F ⊕ R) ⊕ Wk)) ⊕ K)) ≃
      (L ⊕ L) ⊕ (R ⊕ ((Flags F ⊕ Wk) ⊕ (((Flags F ⊕ R) ⊕ Wk) ⊕ K))) where
  toFun
    | .inl (.inl l) => .inl (.inr l)
    | .inl (.inr (.inl (.inl f))) => .inr (.inr (.inl (.inl f)))
    | .inl (.inr (.inl (.inr r))) => .inr (.inl r)
    | .inl (.inr (.inr w)) => .inr (.inr (.inl (.inr w)))
    | .inr (.inl (.inl l)) => .inl (.inl l)
    | .inr (.inl (.inr rest)) => .inr (.inr (.inr (.inl rest)))
    | .inr (.inr k) => .inr (.inr (.inr (.inr k)))
  invFun
    | .inl (.inl l) => .inr (.inl (.inl l))
    | .inl (.inr l) => .inl (.inl l)
    | .inr (.inl r) => .inl (.inr (.inl (.inr r)))
    | .inr (.inr (.inl (.inl f))) => .inl (.inr (.inl (.inl f)))
    | .inr (.inr (.inl (.inr w))) => .inl (.inr (.inr w))
    | .inr (.inr (.inr (.inl rest))) => .inr (.inl (.inr rest))
    | .inr (.inr (.inr (.inr k))) => .inr (.inr k)
  left_inv := by
    rintro ((l | ((f | r) | w)) | ((l | rest) | k)) <;> rfl
  right_inv := by
    rintro ((l | l) | (r | ((f | w) | (rest | k)))) <;> rfl

private theorem midReturnSplit_tensor {L F R Wk K : Type} [Fintype L] [Fintype F]
    [Fintype R] [Fintype Wk]
    (ψ : Ket L) (φ : Ket L) (fl : Ket (Flags F)) (ρ : Ket R) (wk : Ket Wk) (k : Ket K) :
    relabel (midReturnSplit L F R Wk K)
      (tensor (tensor ψ (tensor (tensor fl ρ) wk))
        (tensor (tensor φ (Relay.vacuum ((Flags F ⊕ R) ⊕ Wk))) k)) =
      tensor (tensor φ ψ)
        (tensor ρ (tensor (tensor fl wk)
          (tensor (Relay.vacuum ((Flags F ⊕ R) ⊕ Wk)) k))) := by
  funext x
  simp only [relabel, tensor, Function.comp_def, midReturnSplit, Equiv.coe_fn_mk]
  ring

/-- Reassociate `((L ⊕ L) ⊕ (R ⊕ M)) ⊕ N ≃ L ⊕ (R ⊕ (L ⊕ (M ⊕ N)))`, keeping the
first `L` (old logical wire) fixed at `.inl l`. -/
private def postReturnReassoc (L R M N : Type) :
    (((L ⊕ L) ⊕ (R ⊕ M)) ⊕ N) ≃ L ⊕ (R ⊕ (L ⊕ (M ⊕ N))) where
  toFun
    | .inl (.inl (.inl l)) => .inl l
    | .inl (.inl (.inr l)) => .inr (.inr (.inl l))
    | .inl (.inr (.inl r)) => .inr (.inl r)
    | .inl (.inr (.inr m)) => .inr (.inr (.inr (.inl m)))
    | .inr n => .inr (.inr (.inr (.inr n)))
  invFun
    | .inl l => .inl (.inl (.inl l))
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr (.inl l)) => .inl (.inl (.inr l))
    | .inr (.inr (.inr (.inl m))) => .inl (.inr (.inr m))
    | .inr (.inr (.inr (.inr n))) => .inr n
  left_inv := by
    rintro ((((l | l) | (r | m)) | n)) <;> rfl
  right_inv := by
    rintro (l | (r | (l | (m | n)))) <;> rfl

private theorem postReturnReassoc_tensor {L R M N : Type}
    (ψ₁ ψ₂ : Ket L) (ρ : Ket R) (μ : Ket M) (ν : Ket N) :
    relabel (postReturnReassoc L R M N)
      (tensor (tensor (tensor ψ₁ ψ₂) (tensor ρ μ)) ν) =
      tensor ψ₁ (tensor ρ (tensor ψ₂ (tensor μ ν))) := by
  funext x
  simp only [relabel, tensor, Function.comp_def, postReturnReassoc, Equiv.coe_fn_mk]
  ring

/-- Regroup `L ⊕ (Flags F ⊕ ((R ⊕ FinRest) ⊕ (Wk ⊕ Scr))) ≃ (((L ⊕ (Flags F ⊕ R)) ⊕ Wk) ⊕ Scr) ⊕ FinRest`. -/
private def midInputShuffle (L F R FinRest Wk Scr : Type) :
    L ⊕ (Flags F ⊕ ((R ⊕ FinRest) ⊕ (Wk ⊕ Scr))) ≃
      (((L ⊕ (Flags F ⊕ R)) ⊕ Wk) ⊕ Scr) ⊕ FinRest where
  toFun
    | .inl l => .inl (.inl (.inl (.inl l)))
    | .inr (.inl f) => .inl (.inl (.inl (.inr (.inl f))))
    | .inr (.inr (.inl (.inl r))) => .inl (.inl (.inl (.inr (.inr r))))
    | .inr (.inr (.inl (.inr fr))) => .inr fr
    | .inr (.inr (.inr (.inl w))) => .inl (.inl (.inr w))
    | .inr (.inr (.inr (.inr sc))) => .inl (.inr sc)
  invFun
    | .inl (.inl (.inl (.inl l))) => .inl l
    | .inl (.inl (.inl (.inr (.inl f)))) => .inr (.inl f)
    | .inl (.inl (.inl (.inr (.inr r)))) => .inr (.inr (.inl (.inl r)))
    | .inl (.inl (.inr w)) => .inr (.inr (.inr (.inl w)))
    | .inl (.inr sc) => .inr (.inr (.inr (.inr sc)))
    | .inr fr => .inr (.inr (.inl (.inr fr)))
  left_inv := by
    rintro (l | (f | ((r | fr) | (w | sc)))) <;> rfl
  right_inv := by
    rintro (((((l | (f | r)) | w) | sc) | fr)) <;> rfl

private theorem midInputShuffle_tensor {L F R FinRest Wk Scr : Type}
    (ψ : Ket L) (fl : Ket (Flags F)) (ρ : Ket R) (fr : Ket FinRest)
    (wk : Ket Wk) (sc : Ket Scr) :
    relabel (midInputShuffle L F R FinRest Wk Scr)
      (tensor ψ (tensor fl (tensor (tensor ρ fr) (tensor wk sc)))) =
      tensor (tensor (tensor (tensor ψ (tensor fl ρ)) wk) sc) fr := by
  funext x
  simp only [relabel, tensor, Function.comp_def, midInputShuffle, Equiv.coe_fn_mk]
  ring

/-- Regroup `(R ⊕ MidRest) ⊕ (Wk ⊕ Scr) ≃ ((R ⊕ Wk) ⊕ Scr) ⊕ MidRest`. -/
private def stopInputShuffle (R MidRest Wk Scr : Type) :
    (R ⊕ MidRest) ⊕ (Wk ⊕ Scr) ≃ ((R ⊕ Wk) ⊕ Scr) ⊕ MidRest where
  toFun
    | .inl (.inl r) => .inl (.inl (.inl r))
    | .inl (.inr m) => .inr m
    | .inr (.inl w) => .inl (.inl (.inr w))
    | .inr (.inr sc) => .inl (.inr sc)
  invFun
    | .inl (.inl (.inl r)) => .inl (.inl r)
    | .inl (.inl (.inr w)) => .inr (.inl w)
    | .inl (.inr sc) => .inr (.inr sc)
    | .inr m => .inl (.inr m)
  left_inv := by rintro ((r | m) | (w | sc)) <;> rfl
  right_inv := by rintro ((((r | w) | sc) | m)) <;> rfl

private theorem stopInputShuffle_tensor {R MidRest Wk Scr : Type}
    (ρ : Ket R) (μ : Ket MidRest) (wk : Ket Wk) (sc : Ket Scr) :
    relabel (stopInputShuffle R MidRest Wk Scr)
      (tensor (tensor ρ μ) (tensor wk sc)) =
      tensor (tensor (tensor ρ wk) sc) μ := by
  funext x
  simp only [relabel, tensor, Function.comp_def, stopInputShuffle, Equiv.coe_fn_mk]
  ring

private theorem midFull_symm_trans_returnFull
    {L MidWork StopScratch A FinRest C D : Type}
    (eMidIn : L ⊕ MidWork ≃ A ⊕ FinRest)
    (f : A ≃ C ⊕ D) :
    let eMidFull : L ⊕ (MidWork ⊕ StopScratch) ≃ A ⊕ (FinRest ⊕ StopScratch) :=
      (Equiv.sumAssoc L MidWork StopScratch).symm.trans
        ((Equiv.sumCongr eMidIn (Equiv.refl StopScratch)).trans
          (Equiv.sumAssoc A FinRest StopScratch))
    let eReturnFull : L ⊕ (MidWork ⊕ StopScratch) ≃ C ⊕ (D ⊕ (FinRest ⊕ StopScratch)) :=
      (Equiv.sumAssoc L MidWork StopScratch).symm.trans
        ((Equiv.sumCongr (eMidIn.trans (Equiv.sumCongr f (Equiv.refl FinRest)))
          (Equiv.refl StopScratch)).trans
          ((Equiv.sumAssoc (C ⊕ D) FinRest StopScratch).trans
            (Equiv.sumAssoc C D (FinRest ⊕ StopScratch))))
    eMidFull.symm.trans eReturnFull =
      (Equiv.sumAssoc A FinRest StopScratch).symm.trans
        ((Equiv.sumCongr (Equiv.sumCongr f (Equiv.refl FinRest)) (Equiv.refl StopScratch)).trans
          ((Equiv.sumAssoc (C ⊕ D) FinRest StopScratch).trans
            (Equiv.sumAssoc C D (FinRest ⊕ StopScratch)))) := by
  intro eMidFull eReturnFull
  apply Equiv.ext
  rintro (a | (fr | st)) <;>
    simp [eMidFull, eReturnFull]

private theorem returnFull_symm_eq
    {L MidWork StopScratch R M N : Type}
    (eMidToReturn : L ⊕ MidWork ≃ ((L ⊕ L) ⊕ (R ⊕ M)) ⊕ N)
    (workAfterMid : MidWork ≃ R ⊕ (L ⊕ (M ⊕ N)))
    (hEq : Equiv.sumCongr (Equiv.refl L) workAfterMid =
      eMidToReturn.trans (postReturnReassoc L R M N)) :
    let eReturnFull : L ⊕ (MidWork ⊕ StopScratch) ≃ (L ⊕ L) ⊕ ((R ⊕ M) ⊕ (N ⊕ StopScratch)) :=
      (Equiv.sumAssoc L MidWork StopScratch).symm.trans
        ((Equiv.sumCongr eMidToReturn (Equiv.refl StopScratch)).trans
          ((Equiv.sumAssoc ((L ⊕ L) ⊕ (R ⊕ M)) N StopScratch).trans
            (Equiv.sumAssoc (L ⊕ L) (R ⊕ M) (N ⊕ StopScratch))))
    eReturnFull.symm =
      ((Equiv.sumAssoc (L ⊕ L) (R ⊕ M) (N ⊕ StopScratch)).symm.trans
        (Equiv.sumAssoc ((L ⊕ L) ⊕ (R ⊕ M)) N StopScratch).symm).trans
        ((Equiv.sumCongr (postReturnReassoc L R M N) (Equiv.refl StopScratch)).trans
          ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl L) workAfterMid.symm)
            (Equiv.refl StopScratch)).trans
            (Equiv.sumAssoc L MidWork StopScratch))) := by
  intro eReturnFull
  have hW : Equiv.sumCongr (Equiv.refl L) workAfterMid.symm =
      (postReturnReassoc L R M N).symm.trans eMidToReturn.symm := by
    have h := congrArg Equiv.symm hEq
    simpa only [Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.symm_trans] using h
  rw [hW]
  apply Equiv.ext
  rintro (a | (b | (n | st))) <;>
    simp [eReturnFull]

@[instance_reducible]
private def exteriorScratchFintype {n : ℕ} (s : Relay.Exterior n) : Fintype s.Scratch :=
  inferInstance

@[instance_reducible]
private def exteriorScratchDecEq {n : ℕ} (s : Relay.Exterior n) : DecidableEq s.Scratch :=
  inferInstance

@[instance_reducible]
private def handoffRestFintype {n : ℕ} (s : Relay.Exterior n) : Fintype (Relay.HandoffRest s) :=
  inferInstance

@[instance_reducible]
private def handoffRestDecEq {n : ℕ} (s : Relay.Exterior n) : DecidableEq (Relay.HandoffRest s) :=
  inferInstance

/-- **Main split-clean compilation of a folded 6-clock pass** at factory budget 23:
- `prep`: depth `42`, `TSlots prepSlots8` (ancilla-only: factory prep + Choi7 + `cFin`),
- `mid`: depth `45`, `tClocks ≤ 6` (6-clock `onlineClocks` via `overlappedCore` + `returnIntoZero`),
- `unprep`: depth `≤ 42`, `TSlots unprepSlots8` (ancilla-only: `cStop` + factory cleanup + retire all 3 relays),
- total wires `≤ splitWidthBound size = 3 * twelveClockWidth size`. -/
theorem compile_folded_pass_split {L F : Type}
    [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    (label : L → Flags F) (p : Program L)
    (y : Active) (s : Chain (flagged label p) y) (cliff : s.cliffords)
    (size : ℕ) (b : Paper.Composition.Register) (ρ : Ket b.Wire)
    (factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) 23 true)
    (prepTS : TSlots prepSlots7 factory.prepare)
    (cleanTS : TSlots cleanSlots7 factory.cleanup)
    (tape : NamedClocks (y.Wire ⊕ b.Wire) 6) (z : ℂ)
    (width : Fintype.card (y.Wire ⊕ b.Wire) ≤ size) (zunit : ‖z‖ = 1)
    (sectorTurn : ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
      Circuit.run tape.program (tensor (passPrefix s.fold (tensor ψ (basis fun _ => true))) ρ) =
        z • tensor (passPrefix s.fold (tensor φ (basis fun _ => false))) ρ) :
    ∃ sc : SplitClean (Circuit.run p),
      Fintype.card (L ⊕ sc.work.Wire) ≤ splitWidthBound size := by
  let u := s.fold
  let R := u.resource.Wire ⊕ b.Wire
  let _ : DecidableEq R := @instDecidableEqSum u.resource.Wire b.Wire inferInstance inferInstance
  let _ : Fintype R := @instFintypeSum u.resource.Wire b.Wire inferInstance inferInstance
  let W0 := y.Wire ⊕ b.Wire
  let _ : DecidableEq W0 := @instDecidableEqSum y.Wire b.Wire inferInstance inferInstance
  let _ : Fintype W0 := @instFintypeSum y.Wire b.Wire inferInstance inferInstance
  let E : (L ⊕ Flags F) ⊕ R ≃ W0 := combinedLayout u.layout (Equiv.refl W0)
  let e : L ⊕ (Flags F ⊕ R) ≃ W0 := (Equiv.sumAssoc L (Flags F) R).symm.trans E
  let prepared : Ket R := tensor (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) ρ
  let residual0 : Ket R := Circuit.run factory.startCleanup.program prepared
  -- 1. Three relay exteriors: `cFin` (1 clock), `onlineClocks` (6 clocks), `cStop` (1 clock)
  let cFin : NamedClocks R 1 := factory.finish
  let WFin := R ⊕ cFin.Workspace
  let _ : DecidableEq WFin := @instDecidableEqSum R cFin.Workspace inferInstance inferInstance
  let _ : Fintype WFin := @instFintypeSum R cFin.Workspace inferInstance inferInstance
  let sFin := Relay.numberedExteriors cFin.firstPivot cFin.lastPivot
    cFin.firstPivot_clifford cFin.lastPivot_clifford
  let _ : DecidableEq sFin.Scratch := exteriorScratchDecEq sFin
  let _ : Fintype sFin.Scratch := exteriorScratchFintype sFin
  let _ : DecidableEq (Relay.HandoffRest sFin) := handoffRestDecEq sFin
  let _ : Fintype (Relay.HandoffRest sFin) := handoffRestFintype sFin
  let FinBlock := WFin ⊕ sFin.Scratch
  let _ : DecidableEq FinBlock := @instDecidableEqSum WFin sFin.Scratch inferInstance inferInstance
  let _ : Fintype FinBlock := @instFintypeSum WFin sFin.Scratch inferInstance inferInstance
  let FinRest := cFin.Workspace ⊕ (WFin ⊕ Relay.HandoffRest sFin)
  let _ : DecidableEq FinRest := @instDecidableEqSum cFin.Workspace (WFin ⊕ Relay.HandoffRest sFin)
    inferInstance (@instDecidableEqSum WFin (Relay.HandoffRest sFin) inferInstance inferInstance)
  let _ : Fintype FinRest := @instFintypeSum cFin.Workspace (WFin ⊕ Relay.HandoffRest sFin)
    inferInstance (@instFintypeSum WFin (Relay.HandoffRest sFin) inferInstance inferInstance)
  let eFinOut : FinBlock ≃ R ⊕ FinRest :=
    (namedExitHandoffLayout sFin).trans (Equiv.sumAssoc R cFin.Workspace (WFin ⊕ Relay.HandoffRest sFin))
  let enter := parallel u.before ([] : Program b.Wire)
  let exit := parallel (Inverse.program u.before) ([] : Program b.Wire)
  let data := (parallel (cliffordPart p) ([] : Program (Flags F ⊕ R))).map (Layer.rename e.toEmbedding)
  have enterClifford : IsClifford enter :=
    CubicStage.clifford_parallel _ _ (s.fold_cliffords cliff).1.general isClifford_nil
  have exitClifford : IsClifford exit :=
    CubicStage.clifford_parallel _ _ (Pivots.inverse_clifford u.before (s.fold_cliffords cliff).1.general)
      isClifford_nil
  have dataClifford : IsClifford data :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (zero_clifford p) isClifford_nil)
  let onlineClocks : NamedClocks W0 6 :=
    ((NamedClocks.ofClifford enter enterClifford).append tape).append
      (NamedClocks.ofClifford (exit ++ data) (CubicStage.clifford_append exitClifford dataClifford))
  let WMid := W0 ⊕ onlineClocks.Workspace
  let _ : DecidableEq WMid := @instDecidableEqSum W0 onlineClocks.Workspace inferInstance inferInstance
  let _ : Fintype WMid := @instFintypeSum W0 onlineClocks.Workspace inferInstance inferInstance
  let sMid := Relay.numberedExteriors onlineClocks.firstPivot onlineClocks.lastPivot
    onlineClocks.firstPivot_clifford onlineClocks.lastPivot_clifford
  let _ : DecidableEq sMid.Scratch := exteriorScratchDecEq sMid
  let _ : Fintype sMid.Scratch := exteriorScratchFintype sMid
  let _ : DecidableEq (Relay.HandoffRest sMid) := handoffRestDecEq sMid
  let _ : Fintype (Relay.HandoffRest sMid) := handoffRestFintype sMid
  let MidScratch := onlineClocks.Workspace ⊕ sMid.Scratch
  let _ : DecidableEq MidScratch := @instDecidableEqSum onlineClocks.Workspace sMid.Scratch
    inferInstance inferInstance
  let _ : Fintype MidScratch := @instFintypeSum onlineClocks.Workspace sMid.Scratch
    inferInstance inferInstance
  let cStop : NamedClocks R 1 := factory.startCleanup
  let WStop := R ⊕ cStop.Workspace
  let _ : DecidableEq WStop := @instDecidableEqSum R cStop.Workspace inferInstance inferInstance
  let _ : Fintype WStop := @instFintypeSum R cStop.Workspace inferInstance inferInstance
  let sStop := Relay.numberedExteriors cStop.firstPivot cStop.lastPivot
    cStop.firstPivot_clifford cStop.lastPivot_clifford
  let _ : DecidableEq sStop.Scratch := exteriorScratchDecEq sStop
  let _ : Fintype sStop.Scratch := exteriorScratchFintype sStop
  let _ : DecidableEq (Relay.HandoffRest sStop) := handoffRestDecEq sStop
  let _ : Fintype (Relay.HandoffRest sStop) := handoffRestFintype sStop
  let StopScratch := cStop.Workspace ⊕ sStop.Scratch
  let _ : DecidableEq StopScratch := @instDecidableEqSum cStop.Workspace sStop.Scratch
    inferInstance inferInstance
  let _ : Fintype StopScratch := @instFintypeSum cStop.Workspace sStop.Scratch
    inferInstance inferInstance
  let StopRest := cStop.Workspace ⊕ (WStop ⊕ Relay.HandoffRest sStop)
  let _ : DecidableEq StopRest := @instDecidableEqSum cStop.Workspace (WStop ⊕ Relay.HandoffRest sStop)
    inferInstance (@instDecidableEqSum WStop (Relay.HandoffRest sStop) inferInstance inferInstance)
  let _ : Fintype StopRest := @instFintypeSum cStop.Workspace (WStop ⊕ Relay.HandoffRest sStop)
    inferInstance (@instFintypeSum WStop (Relay.HandoffRest sStop) inferInstance inferInstance)
  let eStopOut : (WStop ⊕ sStop.Scratch) ≃ R ⊕ StopRest :=
    (namedExitHandoffLayout sStop).trans (Equiv.sumAssoc R cStop.Workspace (WStop ⊕ Relay.HandoffRest sStop))
  -- 2. Ancilla register `work`
  let MidWork := Flags F ⊕ (FinBlock ⊕ MidScratch)
  let _ : DecidableEq MidWork := @instDecidableEqSum (Flags F) (FinBlock ⊕ MidScratch)
    inferInstance (@instDecidableEqSum FinBlock MidScratch inferInstance inferInstance)
  let _ : Fintype MidWork := @instFintypeSum (Flags F) (FinBlock ⊕ MidScratch)
    inferInstance (@instFintypeSum FinBlock MidScratch inferInstance inferInstance)
  let WorkWire := MidWork ⊕ StopScratch
  let _ : DecidableEq WorkWire := @instDecidableEqSum MidWork StopScratch inferInstance inferInstance
  let _ : Fintype WorkWire := @instFintypeSum MidWork StopScratch inferInstance inferInstance
  let work : Paper.Composition.Register := ⟨WorkWire, inferInstance, inferInstance⟩
  -- 3. `prep` program on `WorkWire` (23 + 19 = 42 layers, `TSlots prepSlots8`)
  let prep23 : Program R := factory.prepare ++ List.replicate (23 - depth factory.prepare) idle
  have hPrep23Len : depth prep23 = 23 := by
    have hle : depth factory.prepare ≤ 23 := factory.prep_depth
    simp only [prep23, depth, List.length_append, List.length_replicate] at hle ⊢
    omega
  have hPrep23TS : TSlots prepSlots7 prep23 := prepTS.padRight _
  let prepPhase1 : Program WorkWire :=
    parallel
      (parallel (initFlags F)
        (parallel
          (parallel (parallel prep23 ([] : Program cFin.Workspace)) (Relay.prepareResources7 sFin))
          (parallel ([] : Program onlineClocks.Workspace) (Relay.prepareResources7 sMid))))
      (parallel ([] : Program cStop.Workspace) (Relay.prepareResources7 sStop))
  let runFin : Program FinBlock :=
    ([enterBell0 sFin] ++ shortCore sFin (GeneralClifford.numbered cFin.middlePivot) ++
      [leaveRear sFin]).map (Layer.rename (numbering sFin).symm.toEmbedding)
  let prepPhase2 : Program WorkWire :=
    parallel
      (parallel ([] : Program (Flags F)) (parallel runFin ([] : Program MidScratch)))
      ([] : Program StopScratch)
  let prep : Program WorkWire := prepPhase1 ++ prepPhase2
  have hPrep1Len : depth prepPhase1 = 23 := by
    dsimp only [prepPhase1]
    rw [parallel_depth, parallel_depth, parallel_depth, parallel_depth, parallel_depth,
      parallel_depth, parallel_depth, initFlags_depth, hPrep23Len,
      Relay.prepare_resources7_depth, Relay.prepare_resources7_depth, Relay.prepare_resources7_depth]
    rfl
  have hRunFinProps := shortCore_one_clock_tslots cFin
  have hPrep2Len : depth prepPhase2 = 19 := by
    dsimp only [prepPhase2]
    rw [parallel_depth, parallel_depth, parallel_depth]
    have hrf : depth runFin = 19 := hRunFinProps.1
    rw [hrf]
    rfl
  have hPrepDepth : depth prep = 42 := by
    dsimp only [prep]
    simp only [depth, List.length_append]
    change depth prepPhase1 + depth prepPhase2 = 42
    rw [hPrep1Len, hPrep2Len]
  have hPrepTS : TSlots prepSlots8 prep := by
    have h1 : TSlots prepSlots7 prepPhase1 :=
      ((TSlots.clifford (initFlags_clifford F)).parallel
        (((hPrep23TS.parallel TSlots.nil).parallel
            (TSlots.clifford (prepareResources7_clifford sFin))).parallel
          (TSlots.nil.parallel (TSlots.clifford (prepareResources7_clifford sMid))))).parallel
        (TSlots.nil.parallel (TSlots.clifford (prepareResources7_clifford sStop)))
    have h2 : TSlots ({7} : Finset ℕ) prepPhase2 :=
      (TSlots.nil.parallel (hRunFinProps.2.parallel TSlots.nil)).parallel TSlots.nil
    have h := h1.append h2
    have hlen1 : prepPhase1.length = 23 := hPrep1Len
    rw [hlen1] at h
    exact h.mono (by decide)
  -- 4. Wire equivalences for `mid` and `unprep`
  let eWMid : WMid ≃ L ⊕ ((Flags F ⊕ R) ⊕ onlineClocks.Workspace) :=
    (Equiv.sumCongr e.symm (Equiv.refl onlineClocks.Workspace)).trans
      (Equiv.sumAssoc L (Flags F ⊕ R) onlineClocks.Workspace)
  let eMidIn : L ⊕ MidWork ≃ (WMid ⊕ sMid.Scratch) ⊕ FinRest :=
    (Equiv.sumCongr (Equiv.refl L)
      (Equiv.sumCongr (Equiv.refl (Flags F))
        (Equiv.sumCongr eFinOut (Equiv.refl MidScratch)))).trans <|
    (midInputShuffle L F R FinRest onlineClocks.Workspace sMid.Scratch).trans <|
    Equiv.sumCongr
      (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl onlineClocks.Workspace)) (Equiv.refl sMid.Scratch))
      (Equiv.refl FinRest)
  let namedMidOut : WMid ⊕ sMid.Scratch ≃ WMid ⊕ (WMid ⊕ Relay.HandoffRest sMid) :=
    (numbering sMid).trans ((overlappedLayout sMid).trans (unnumberOutput sMid))
  let MidOnlyRest := (Flags F ⊕ onlineClocks.Workspace) ⊕
    (((Flags F ⊕ R) ⊕ onlineClocks.Workspace) ⊕ Relay.HandoffRest sMid)
  let _ : DecidableEq MidOnlyRest := @instDecidableEqSum
    (Flags F ⊕ onlineClocks.Workspace)
    (((Flags F ⊕ R) ⊕ onlineClocks.Workspace) ⊕ Relay.HandoffRest sMid)
    (@instDecidableEqSum (Flags F) onlineClocks.Workspace inferInstance inferInstance)
    (@instDecidableEqSum ((Flags F ⊕ R) ⊕ onlineClocks.Workspace) (Relay.HandoffRest sMid)
      (@instDecidableEqSum (Flags F ⊕ R) onlineClocks.Workspace
        (@instDecidableEqSum (Flags F) R inferInstance inferInstance) inferInstance)
      inferInstance)
  let _ : Fintype MidOnlyRest := @instFintypeSum
    (Flags F ⊕ onlineClocks.Workspace)
    (((Flags F ⊕ R) ⊕ onlineClocks.Workspace) ⊕ Relay.HandoffRest sMid)
    (@instFintypeSum (Flags F) onlineClocks.Workspace inferInstance inferInstance)
    (@instFintypeSum ((Flags F ⊕ R) ⊕ onlineClocks.Workspace) (Relay.HandoffRest sMid)
      (@instFintypeSum (Flags F ⊕ R) onlineClocks.Workspace
        (@instFintypeSum (Flags F) R inferInstance inferInstance) inferInstance)
      inferInstance)
  let eMidToReturn : L ⊕ MidWork ≃ ((L ⊕ L) ⊕ (R ⊕ MidOnlyRest)) ⊕ FinRest :=
    eMidIn.trans <|
    Equiv.sumCongr
      (namedMidOut.trans <|
        (Equiv.sumCongr eWMid (Equiv.sumCongr eWMid (Equiv.refl (Relay.HandoffRest sMid)))).trans
          (midReturnSplit L F R onlineClocks.Workspace (Relay.HandoffRest sMid)))
      (Equiv.refl FinRest)
  let MidRest := L ⊕ (MidOnlyRest ⊕ FinRest)
  let _ : DecidableEq MidRest := @instDecidableEqSum L (MidOnlyRest ⊕ FinRest)
    inferInstance (@instDecidableEqSum MidOnlyRest FinRest inferInstance inferInstance)
  let _ : Fintype MidRest := @instFintypeSum L (MidOnlyRest ⊕ FinRest)
    inferInstance (@instFintypeSum MidOnlyRest FinRest inferInstance inferInstance)
  let eAfterReturn : L ⊕ MidWork ≃ L ⊕ (R ⊕ MidRest) :=
    eMidToReturn.trans (postReturnReassoc L R MidOnlyRest FinRest)
  have hAfterReturnFix : ∀ l : L, eAfterReturn (.inl l) = .inl l := by
    intro l
    have h1 : eMidIn (.inl l) = .inl (.inl (.inl (e (.inl l)))) := rfl
    have h2 : namedMidOut (.inl (.inl (e (.inl l)))) = .inr (.inl (.inl (e (.inl l)))) := by
      simp only [namedMidOut, numbering, unnumberOutput, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, overlapped_layout_old, Equiv.symm_apply_apply]
    have h3 : eWMid (.inl (e (.inl l))) = .inl l := by
      dsimp only [eWMid]
      rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
      rfl
    change postReturnReassoc L R MidOnlyRest FinRest
      ((Equiv.sumCongr _ (Equiv.refl FinRest)) (eMidIn (.inl l))) = .inl l
    rw [h1]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.trans_apply, h2, h3]
    rfl
  let workAfterMid : MidWork ≃ R ⊕ MidRest := restrictRight eAfterReturn hAfterReturnFix
  have hWorkAfterMidEq : Equiv.sumCongr (Equiv.refl L) workAfterMid = eAfterReturn :=
    restrictRight_sumCongr eAfterReturn hAfterReturnFix
  -- 5. `mid` program on `L ⊕ WorkWire` (43 + 2 = 45 layers, `tClocks ≤ 6`)
  let ιMid : Pivots.Wires onlineClocks.number.normalize.graph ↪ Fin (Fintype.card WMid) :=
    (namedPivotEmbed onlineClocks).trans (Fintype.equivFin WMid).toEmbedding
  have hMidEq : GeneralClifford.numbered onlineClocks.middlePivot =
      (Pivots.middle onlineClocks.number.normalize.graph).map (Layer.rename ιMid) := by
    rw [GeneralClifford.numbered, named_middlePivot_eq onlineClocks, List.map_map]
    apply List.map_congr_left
    intro l _
    exact rename_layer_trans _ _ l
  let runMidCore : Program (WMid ⊕ sMid.Scratch) :=
    ([enterBell0 sMid] ++ overlappedCore sMid onlineClocks.number.normalize.graph ιMid ++
      [overlappedRear sMid]).map (Layer.rename (numbering sMid).symm.toEmbedding)
  let eMidFull : L ⊕ WorkWire ≃ (WMid ⊕ sMid.Scratch) ⊕ (FinRest ⊕ StopScratch) :=
    (Equiv.sumAssoc L MidWork StopScratch).symm.trans <|
    (Equiv.sumCongr eMidIn (Equiv.refl StopScratch)).trans
      (Equiv.sumAssoc (WMid ⊕ sMid.Scratch) FinRest StopScratch)
  let midStep1 : Program (L ⊕ WorkWire) :=
    (parallel runMidCore ([] : Program (FinRest ⊕ StopScratch))).map
      (Layer.rename eMidFull.symm.toEmbedding)
  let eReturnFull : L ⊕ WorkWire ≃ (L ⊕ L) ⊕ ((R ⊕ MidOnlyRest) ⊕ (FinRest ⊕ StopScratch)) :=
    (Equiv.sumAssoc L MidWork StopScratch).symm.trans <|
    (Equiv.sumCongr eMidToReturn (Equiv.refl StopScratch)).trans <|
    (Equiv.sumAssoc ((L ⊕ L) ⊕ (R ⊕ MidOnlyRest)) FinRest StopScratch).trans
      (Equiv.sumAssoc (L ⊕ L) (R ⊕ MidOnlyRest) (FinRest ⊕ StopScratch))
  let midStep2 : Program (L ⊕ WorkWire) :=
    (parallel (Relay.returnIntoZero L)
      ([] : Program ((R ⊕ MidOnlyRest) ⊕ (FinRest ⊕ StopScratch)))).map
      (Layer.rename eReturnFull.symm.toEmbedding)
  let mid : Program (L ⊕ WorkWire) := midStep1 ++ midStep2
  have hMidStep1Len : depth midStep1 = 43 := by
    have hco := overlappedCore_depth sMid onlineClocks.number.normalize.graph (by decide : 2 ≤ 5) ιMid
    have h1 : depth midStep1 = depth runMidCore := by
      dsimp only [midStep1]
      rw [show depth ((parallel runMidCore ([] : Program (FinRest ⊕ StopScratch))).map _) =
        depth (parallel runMidCore ([] : Program (FinRest ⊕ StopScratch))) from List.length_map ..]
      rw [parallel_depth]
      exact Nat.max_zero _
    have h2 : depth runMidCore = 1 + depth (overlappedCore sMid onlineClocks.number.normalize.graph ιMid) + 1 := by
      dsimp only [runMidCore]
      simp only [depth, List.length_map, List.length_append, List.length_singleton]
    omega
  have hMidStep2Len : depth midStep2 = 2 := by
    dsimp only [midStep2]
    rw [show depth ((parallel (Relay.returnIntoZero L) _).map _) =
      depth (parallel (Relay.returnIntoZero L) _) from List.length_map ..]
    rw [parallel_depth, Relay.return_into_zero_depth]
    rfl
  have hMidDepth : depth mid = 45 := by
    dsimp only [mid]
    simp only [depth, List.length_append]
    change depth midStep1 + depth midStep2 = 45
    rw [hMidStep1Len, hMidStep2Len]
  have hMidTClocks : tClocks mid ≤ 6 := by
    have h1 : tClocks midStep1 ≤ 6 := by
      dsimp only [midStep1, runMidCore]
      rw [tClocks_rename, tClocks_parallel_right_clifford isClifford_nil, tClocks_rename,
        tClocks_append, tClocks_append, tClocks_of_clifford (enterBell0_clifford sMid),
        tClocks_of_clifford (overlappedRear_clifford sMid), Nat.zero_add, Nat.add_zero]
      exact overlappedCore_tClocks sMid onlineClocks.number.normalize.graph (by decide : 2 ≤ 5) ιMid
    have h2 : tClocks midStep2 = 0 := by
      dsimp only [midStep2]
      rw [tClocks_rename, tClocks_parallel_right_clifford isClifford_nil,
        tClocks_of_clifford (returnIntoZero_clifford L)]
    dsimp only [mid]
    rw [tClocks_append, h2, Nat.add_zero]
    exact h1
  -- 6. `unprep` program on `WorkWire` (`19 + max (depth factory.cleanup) 5 ≤ 42`, `TSlots unprepSlots8`)
  let eToStop : WorkWire ≃ (WStop ⊕ sStop.Scratch) ⊕ MidRest :=
    (Equiv.sumCongr workAfterMid (Equiv.refl StopScratch)).trans
      (stopInputShuffle R MidRest cStop.Workspace sStop.Scratch)
  let runStop : Program (WStop ⊕ sStop.Scratch) :=
    ([enterBell0 sStop] ++ shortCore sStop (GeneralClifford.numbered cStop.middlePivot) ++
      [leaveRear sStop]).map (Layer.rename (numbering sStop).symm.toEmbedding)
  let unprepPhase1 : Program WorkWire :=
    (parallel runStop ([] : Program MidRest)).map (Layer.rename eToStop.symm.toEmbedding)
  let eClean : WorkWire ≃ R ⊕ (StopRest ⊕ MidRest) :=
    eToStop.trans ((Equiv.sumCongr eStopOut (Equiv.refl MidRest)).trans
      (Equiv.sumAssoc R StopRest MidRest))
  let retireFin : Program FinRest :=
    parallel ([] : Program cFin.Workspace) (parallel ([] : Program WFin) (Relay.retireHandoff sFin))
  let retireMidOnly : Program MidOnlyRest :=
    parallel ([] : Program (Flags F ⊕ onlineClocks.Workspace))
      (parallel ([] : Program ((Flags F ⊕ R) ⊕ onlineClocks.Workspace)) (Relay.retireHandoff sMid))
  let retireMidRest : Program MidRest :=
    parallel ([] : Program L) (parallel retireMidOnly retireFin)
  let retireStop : Program StopRest :=
    parallel ([] : Program cStop.Workspace) (parallel ([] : Program WStop) (Relay.retireHandoff sStop))
  let unprepPhase2 : Program WorkWire :=
    (parallel factory.cleanup (parallel retireStop retireMidRest)).map
      (Layer.rename eClean.symm.toEmbedding)
  let unprep : Program WorkWire := unprepPhase1 ++ unprepPhase2
  have hRunStopProps := shortCore_one_clock_tslots cStop
  have hUnprep1Len : depth unprepPhase1 = 19 := by
    dsimp only [unprepPhase1]
    rw [show depth ((parallel runStop ([] : Program MidRest)).map _) =
      depth (parallel runStop ([] : Program MidRest)) from List.length_map ..]
    rw [parallel_depth, show depth ([] : Program MidRest) = 0 from rfl, Nat.max_zero]
    exact hRunStopProps.1
  have hRetireFinCliff : IsClifford retireFin :=
    CubicStage.clifford_parallel _ _ isClifford_nil
      (CubicStage.clifford_parallel _ _ isClifford_nil (retireHandoff_clifford sFin))
  have hRetireMidCliff : IsClifford retireMidRest :=
    CubicStage.clifford_parallel _ _ isClifford_nil
      (CubicStage.clifford_parallel _ _
        (CubicStage.clifford_parallel _ _ isClifford_nil
          (CubicStage.clifford_parallel _ _ isClifford_nil (retireHandoff_clifford sMid)))
        hRetireFinCliff)
  have hRetireStopCliff : IsClifford retireStop :=
    CubicStage.clifford_parallel _ _ isClifford_nil
      (CubicStage.clifford_parallel _ _ isClifford_nil (retireHandoff_clifford sStop))
  have hUnprep2Len : depth unprepPhase2 ≤ 23 := by
    have hcl : depth factory.cleanup ≤ 23 := factory.cleanup_depth
    have hRF : depth retireFin = 5 := by
      dsimp only [retireFin]
      rw [parallel_depth, parallel_depth, Relay.retire_handoff_depth]; rfl
    have hRMO : depth retireMidOnly = 5 := by
      dsimp only [retireMidOnly]
      rw [parallel_depth, parallel_depth, Relay.retire_handoff_depth]; rfl
    have hRMR : depth retireMidRest = 5 := by
      dsimp only [retireMidRest]
      rw [parallel_depth, parallel_depth, hRMO, hRF]; rfl
    have hRS : depth retireStop = 5 := by
      dsimp only [retireStop]
      rw [parallel_depth, parallel_depth, Relay.retire_handoff_depth]; rfl
    dsimp only [unprepPhase2]
    rw [show depth ((parallel factory.cleanup (parallel retireStop retireMidRest)).map _) =
      depth (parallel factory.cleanup (parallel retireStop retireMidRest)) from List.length_map ..]
    rw [parallel_depth, parallel_depth, hRS, hRMR]
    omega
  have hUnprepDepth : depth unprep ≤ 42 := by
    dsimp only [unprep]
    simp only [depth, List.length_append]
    change depth unprepPhase1 + depth unprepPhase2 ≤ 42
    omega
  have hUnprepTS : TSlots unprepSlots8 unprep := by
    have h1 : TSlots ({7} : Finset ℕ) unprepPhase1 :=
      (hRunStopProps.2.parallel TSlots.nil).rename _
    have h2 : TSlots cleanSlots7 unprepPhase2 :=
      (cleanTS.parallel ((TSlots.clifford hRetireStopCliff).parallel
        (TSlots.clifford hRetireMidCliff))).rename _
    have h := h1.append h2
    have hlen1 : unprepPhase1.length = 19 := hUnprep1Len
    rw [hlen1] at h
    exact h.mono (by decide)
  -- 7. Exact semantics of `prep`, `mid`, and `unprep`
  obtain ⟨ζFin, hζFin, hChoiFin⟩ := Relay.prepare_resources7_exact sFin
  obtain ⟨ζMid, hζMid, hChoiMid⟩ := Relay.prepare_resources7_exact sMid
  obtain ⟨ζStop, hζStop, hChoiStop⟩ := Relay.prepare_resources7_exact sStop
  obtain ⟨γFin, hγFin, hFinAct⟩ := shortCore_one_clock_exact cFin
  obtain ⟨γStop, hγStop, hStopAct⟩ := shortCore_one_clock_exact cStop
  obtain ⟨γMid, hγMid, hMidRelayAct⟩ :=
    named_relay_core_exact onlineClocks.firstPivot onlineClocks.middlePivot onlineClocks.lastPivot
      onlineClocks.firstPivot_clifford onlineClocks.lastPivot_clifford
      (overlappedLayout sMid) (overlappedCoreInto sMid)
      (overlappedCore sMid onlineClocks.number.normalize.graph ιMid)
      (fun ψ => by rw [hMidEq]; exact overlappedCore_exact sMid onlineClocks.number.normalize.graph (by decide) ιMid ψ)
  let finRes : Ket FinRest :=
    tensor (Relay.vacuum cFin.Workspace)
      (tensor (Relay.vacuum WFin) (Relay.handoffResidual sFin))
  let midOnlyRes : Ket MidOnlyRest :=
    tensor (tensor (Relay.vacuum (Flags F)) (Relay.vacuum onlineClocks.Workspace))
      (tensor (Relay.vacuum ((Flags F ⊕ R) ⊕ onlineClocks.Workspace)) (Relay.handoffResidual sMid))
  let midRestKet : Ket MidRest := tensor (Relay.vacuum L) (tensor midOnlyRes finRes)
  let stopPrepKet : Ket StopScratch :=
    tensor (Relay.vacuum cStop.Workspace)
      (Circuit.run (Relay.prepareResources sStop) (Relay.vacuum sStop.Scratch))
  let stopRes : Ket StopRest :=
    tensor (Relay.vacuum cStop.Workspace)
      (tensor (Relay.vacuum WStop) (Relay.handoffResidual sStop))
  let prepCoreKet : Ket WorkWire :=
    tensor
      (tensor (basis fun _ : Flags F => true)
        (tensor (relabel eFinOut.symm (tensor prepared finRes))
          (tensor (Relay.vacuum onlineClocks.Workspace)
            (Circuit.run (Relay.prepareResources sMid) (Relay.vacuum sMid.Scratch)))))
      stopPrepKet
  let residualCoreKet : Ket WorkWire :=
    tensor (relabel workAfterMid.symm (tensor prepared midRestKet)) stopPrepKet
  have hγStop_ne : γStop ≠ 0 := by intro h0; simp [h0] at hγStop
  -- 7a. `prep` evaluation
  have hPrepEval :
      Circuit.run prep (Relay.vacuum WorkWire) =
        (ζFin * ζMid * ζStop * γFin) • prepCoreKet := by
    have hP1 :
        Circuit.run prepPhase1 (Relay.vacuum WorkWire) =
          (ζFin * ζMid * ζStop) •
            tensor
              (tensor (basis fun _ : Flags F => true)
                (tensor
                  (tensor (tensor (Circuit.run factory.prepare (Relay.vacuum R)) (Relay.vacuum cFin.Workspace))
                    (Circuit.run (Relay.prepareResources sFin) (Relay.vacuum sFin.Scratch)))
                  (tensor (Relay.vacuum onlineClocks.Workspace)
                    (Circuit.run (Relay.prepareResources sMid) (Relay.vacuum sMid.Scratch)))))
              stopPrepKet := by
      have hFinVac : Relay.vacuum FinBlock =
          tensor (tensor (Relay.vacuum R) (Relay.vacuum cFin.Workspace)) (Relay.vacuum sFin.Scratch) := by
        change Relay.vacuum (WFin ⊕ sFin.Scratch) = _
        rw [vacuum_pair_sc WFin sFin.Scratch]
        change tensor (Relay.vacuum (R ⊕ cFin.Workspace)) _ = _
        rw [vacuum_pair_sc R cFin.Workspace]
      have hMidVac : Relay.vacuum MidScratch =
          tensor (Relay.vacuum onlineClocks.Workspace) (Relay.vacuum sMid.Scratch) :=
        vacuum_pair_sc onlineClocks.Workspace sMid.Scratch
      have hStopVac : Relay.vacuum StopScratch =
          tensor (Relay.vacuum cStop.Workspace) (Relay.vacuum sStop.Scratch) :=
        vacuum_pair_sc cStop.Workspace sStop.Scratch
      have hWorkVac : Relay.vacuum WorkWire =
          tensor (tensor (Relay.vacuum (Flags F)) (tensor (Relay.vacuum FinBlock) (Relay.vacuum MidScratch)))
            (Relay.vacuum StopScratch) := by
        change Relay.vacuum (MidWork ⊕ StopScratch) = _
        rw [vacuum_pair_sc MidWork StopScratch]
        change tensor (Relay.vacuum (Flags F ⊕ (FinBlock ⊕ MidScratch))) _ = _
        rw [vacuum_pair_sc (Flags F) (FinBlock ⊕ MidScratch), vacuum_pair_sc FinBlock MidScratch]
      rw [hWorkVac, hFinVac, hMidVac, hStopVac]
      dsimp only [prepPhase1, prep23]
      rw [parallel_run, parallel_run, parallel_run, parallel_run, parallel_run, parallel_run, parallel_run,
        run_nil, run_nil, run_nil, initFlags_uniform, run_padRight,
        hChoiFin, hChoiMid, hChoiStop]
      simp only [tensor_smul_right_sc, tensor_smul_left_sc, smul_smul]
      exact congrArg (· • _) (by ring)
    have hFinState :
        Circuit.run runFin
          (tensor (tensor (Circuit.run factory.prepare (Relay.vacuum R)) (Relay.vacuum cFin.Workspace))
            (Circuit.run (Relay.prepareResources sFin) (Relay.vacuum sFin.Scratch))) =
        γFin • relabel eFinOut.symm (tensor prepared finRes) := by
      have h := hFinAct (Circuit.run factory.prepare (Relay.vacuum R))
      have hprepEq : Circuit.run cFin.program (Circuit.run factory.prepare (Relay.vacuum R)) = prepared :=
        factory.prepared
      rw [hprepEq] at h
      have hback := congrArg (relabel eFinOut.symm) h
      rw [relabel_cancel_sc, relabel_scale_sc] at hback
      exact hback
    dsimp only [prep]
    rw [run_append, hP1, run_scale_sc]
    dsimp only [prepPhase2]
    rw [parallel_run, parallel_run, parallel_run, run_nil, run_nil, run_nil, hFinState,
      tensor_smul_left_sc, tensor_smul_right_sc, tensor_smul_left_sc, smul_smul]
  -- 7b. `onlineClocks` exact action on `relabel e (tensor ψ (tensor (basis true) prepared))`
  have hOnlineAct : ∀ ψ : Ket L,
      Circuit.run onlineClocks.program
        (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared))) =
      z • relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)) := by
    intro ψ
    have factor (χ : Ket L) (v : Bool) (η : Ket R) :
        relabel e (tensor χ (tensor (basis fun _ : Flags F => v) η)) =
          relabel E (tensor (tensor χ (basis fun _ : Flags F => v)) η) := by
      funext w; exact (mul_assoc ..).symm
    have supplied (χ : Ket L) (v : Bool) :
        relabel E (tensor (tensor χ (basis fun _ : Flags F => v)) prepared) =
          tensor (preparedRegister label p u (tensor χ (basis fun _ => v))) ρ := by
      rw [show E = combinedLayout u.layout (Equiv.refl W0) from rfl]
      exact combined_tensor u.layout (Equiv.refl W0) _ _ _
    have surj : Function.Surjective (linearRun (cliffordPart p)) :=
      LinearMap.injective_iff_surjective.mp ((show Function.LeftInverse
        (linearRun (Inverse.program (cliffordPart p))) (linearRun (cliffordPart p)) from fun χ => by
          simp only [linearRun_apply, Inverse.cancel]).injective)
    obtain ⟨φ, same⟩ := surj (Circuit.run p ψ)
    rw [linearRun_apply] at same
    have h1 : Circuit.run enter (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared))) =
        tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ := by
      rw [factor, supplied]
      dsimp only [enter]
      rw [parallel_run, run_nil]
      rfl
    have h2 := sectorTurn ψ φ same
    have h3 : Circuit.run exit (z • tensor (passPrefix u (tensor φ (basis fun _ => false))) ρ) =
        z • relabel e (tensor φ (tensor (Relay.vacuum (Flags F)) prepared)) := by
      rw [run_scale_sc]
      apply congrArg (z • ·)
      change Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire))
        (tensor (Circuit.run u.before (preparedRegister label p u (tensor φ (basis fun _ => false)))) ρ) = _
      rw [parallel_run, run_nil, Inverse.cancel, ← supplied φ false, ← factor φ false prepared]
      rfl
    have h4 : Circuit.run data (z • relabel e (tensor φ (tensor (Relay.vacuum (Flags F)) prepared))) =
        z • relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)) := by
      rw [run_scale_sc]
      apply congrArg (z • ·)
      dsimp only [data]
      rw [rename_run, parallel_run, run_nil, same]
    simp only [onlineClocks, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [h1, h2, h3, h4]
  -- 7c. `mid` evaluation on `tensor ψ prepCoreKet`
  have hMidCoreEval : ∀ ψ : Ket L,
      Circuit.run mid (tensor ψ prepCoreKet) = (γMid * z) • tensor (Circuit.run p ψ) residualCoreKet := by
    intro ψ
    have hIn :
        relabel eMidFull (tensor ψ prepCoreKet) =
          tensor
            (tensor
              (tensor (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared)))
                (Relay.vacuum onlineClocks.Workspace))
              (Circuit.run (Relay.prepareResources sMid) (Relay.vacuum sMid.Scratch)))
            (tensor finRes stopPrepKet) := by
      dsimp only [eMidFull, eMidIn, prepCoreKet]
      rw [relabel_trans_sc, relabel_trans_sc, relabel_sumAssoc_symm_tensor,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_trans_sc, relabel_trans_sc, relabel_sumCongr_tensor,
        relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        show relabel eFinOut (relabel eFinOut.symm (tensor prepared finRes)) = tensor prepared finRes from
          relabel_cancel_sc eFinOut.symm _,
        midInputShuffle_tensor, relabel_sumCongr_tensor,
        relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_sumAssoc_tensor]
    have hStep1 :
        Circuit.run midStep1 (tensor ψ prepCoreKet) =
          (γMid * z) • relabel eMidFull.symm
            (tensor
              (relabel namedMidOut.symm
                (tensor
                  (tensor (relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)))
                    (Relay.vacuum onlineClocks.Workspace))
                  (tensor (Relay.vacuum WMid) (Relay.handoffResidual sMid))))
              (tensor finRes stopPrepKet)) := by
      dsimp only [midStep1]
      conv_lhs => arg 2; rw [← relabel_cancel_sc eMidFull (tensor ψ prepCoreKet), hIn]
      rw [rename_run, parallel_run, run_nil]
      have hMidExec := hMidRelayAct
        (tensor (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared)))
          (Relay.vacuum onlineClocks.Workspace))
      have hpiv :
          Circuit.run onlineClocks.lastPivot (Circuit.run onlineClocks.middlePivot
            (Circuit.run onlineClocks.firstPivot
              (tensor (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared)))
                (Relay.vacuum onlineClocks.Workspace)))) =
          z • tensor (relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)))
            (Relay.vacuum onlineClocks.Workspace) := by
        have hcl : tensor (relabel e (tensor ψ (tensor (basis fun _ : Flags F => true) prepared)))
            (Relay.vacuum onlineClocks.Workspace) = cleanInput _ := (clean_tensor _).symm
        rw [hcl, ← run_append, ← run_append, ← List.append_assoc, onlineClocks.pivot_exact,
          hOnlineAct ψ, clean_tensor, tensor_smul_left_sc]
        rfl
      rw [hpiv, tensor_smul_left_sc, smul_smul] at hMidExec
      have hback := congrArg (relabel namedMidOut.symm) hMidExec
      rw [relabel_cancel_sc, relabel_scale_sc] at hback
      dsimp only [runMidCore, overlappedRear]
      rw [hback, tensor_smul_left_sc, relabel_scale_sc]
    have hBridge :
        relabel eReturnFull
          (relabel eMidFull.symm
            (tensor
              (relabel namedMidOut.symm
                (tensor
                  (tensor (relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)))
                    (Relay.vacuum onlineClocks.Workspace))
                  (tensor (Relay.vacuum WMid) (Relay.handoffResidual sMid))))
              (tensor finRes stopPrepKet))) =
        tensor (tensor (Relay.vacuum L) (Circuit.run p ψ))
          (tensor (tensor prepared midOnlyRes) (tensor finRes stopPrepKet)) := by
      have hEq1 : eMidFull.symm.trans eReturnFull =
          (Equiv.sumAssoc (WMid ⊕ sMid.Scratch) FinRest StopScratch).symm.trans
            ((Equiv.sumCongr
              (Equiv.sumCongr
                (namedMidOut.trans
                  ((Equiv.sumCongr eWMid (Equiv.sumCongr eWMid (Equiv.refl (Relay.HandoffRest sMid)))).trans
                    (midReturnSplit L F R onlineClocks.Workspace (Relay.HandoffRest sMid))))
                (Equiv.refl FinRest))
              (Equiv.refl StopScratch)).trans
              ((Equiv.sumAssoc ((L ⊕ L) ⊕ (R ⊕ MidOnlyRest)) FinRest StopScratch).trans
                (Equiv.sumAssoc (L ⊕ L) (R ⊕ MidOnlyRest) (FinRest ⊕ StopScratch)))) :=
        midFull_symm_trans_returnFull eMidIn _
      rw [← relabel_trans_sc, hEq1]
      rw [relabel_trans_sc, relabel_trans_sc, relabel_trans_sc, relabel_sumAssoc_symm_tensor,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_trans_sc, relabel_trans_sc,
        show relabel namedMidOut (relabel namedMidOut.symm _) = _ from relabel_cancel_sc namedMidOut.symm _]
      have hW1 : relabel eWMid
          (tensor (relabel e (tensor (Circuit.run p ψ) (tensor (Relay.vacuum (Flags F)) prepared)))
            (Relay.vacuum onlineClocks.Workspace)) =
          tensor (Circuit.run p ψ) (tensor (tensor (Relay.vacuum (Flags F)) prepared)
            (Relay.vacuum onlineClocks.Workspace)) := by
        dsimp only [eWMid]
        rw [relabel_trans_sc, relabel_sumCongr_tensor, relabel_cancel_sc,
          relabel_refl_sc, relabel_sumAssoc_tensor]
      have hW2 : relabel eWMid (Relay.vacuum WMid) =
          tensor (Relay.vacuum L) (Relay.vacuum ((Flags F ⊕ R) ⊕ onlineClocks.Workspace)) := by
        rw [vacuum_relabel_sc, vacuum_pair_sc]
      rw [relabel_sumCongr_tensor, relabel_sumCongr_tensor, hW1, hW2,
        relabel_refl_sc,
        midReturnSplit_tensor, relabel_sumAssoc_tensor, relabel_sumAssoc_tensor]
    have hAfter :
        relabel eReturnFull.symm
          (tensor (tensor (Circuit.run p ψ) (Relay.vacuum L))
            (tensor (tensor prepared midOnlyRes) (tensor finRes stopPrepKet))) =
        tensor (Circuit.run p ψ) residualCoreKet := by
      have hEq2 : eReturnFull.symm =
          ((Equiv.sumAssoc (L ⊕ L) (R ⊕ MidOnlyRest) (FinRest ⊕ StopScratch)).symm.trans
            (Equiv.sumAssoc ((L ⊕ L) ⊕ (R ⊕ MidOnlyRest)) FinRest StopScratch).symm).trans
            ((Equiv.sumCongr (postReturnReassoc L R MidOnlyRest FinRest) (Equiv.refl StopScratch)).trans
              ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl L) workAfterMid.symm) (Equiv.refl StopScratch)).trans
                (Equiv.sumAssoc L MidWork StopScratch))) :=
        returnFull_symm_eq eMidToReturn workAfterMid hWorkAfterMidEq
      rw [hEq2, relabel_trans_sc, relabel_trans_sc, relabel_trans_sc, relabel_trans_sc,
        relabel_sumAssoc_symm_tensor, relabel_sumAssoc_symm_tensor, relabel_sumCongr_tensor,
        relabel_refl_sc,
        postReturnReassoc_tensor, relabel_sumCongr_tensor,
        relabel_refl_sc,
        relabel_sumCongr_tensor, relabel_refl_sc,
        relabel_sumAssoc_tensor]
    dsimp only [mid]
    rw [run_append, hStep1, run_scale_sc]
    apply congrArg ((γMid * z) • ·)
    have hret := (relabel_cancel_sc eReturnFull _).symm.trans (congrArg (relabel eReturnFull.symm) hBridge)
    rw [hret]
    dsimp only [midStep2]
    rw [rename_run, parallel_run, Relay.return_into_zero_exact, run_nil, hAfter]
  -- 7d. `unprep` evaluation on `residualCoreKet`
  have hUnprepCoreEval :
      Circuit.run unprep residualCoreKet = γStop • Relay.vacuum WorkWire := by
    have hInStop :
        relabel eToStop residualCoreKet =
          tensor
            (tensor (tensor prepared (Relay.vacuum cStop.Workspace))
              (Circuit.run (Relay.prepareResources sStop) (Relay.vacuum sStop.Scratch)))
            midRestKet := by
      dsimp only [eToStop, residualCoreKet, stopPrepKet]
      rw [relabel_trans_sc, relabel_sumCongr_tensor,
        show relabel workAfterMid (relabel workAfterMid.symm _) = _ from relabel_cancel_sc workAfterMid.symm _,
        relabel_refl_sc,
        stopInputShuffle_tensor]
    have hStep1 :
        Circuit.run unprepPhase1 residualCoreKet =
          γStop • relabel eClean.symm (tensor residual0 (tensor stopRes midRestKet)) := by
      dsimp only [unprepPhase1]
      conv_lhs => arg 2; rw [← relabel_cancel_sc eToStop residualCoreKet, hInStop]
      rw [rename_run, parallel_run, run_nil]
      have hS := hStopAct prepared
      have hback := congrArg (relabel eStopOut.symm) hS
      rw [relabel_cancel_sc, relabel_scale_sc] at hback
      rw [hback, tensor_smul_left_sc, relabel_scale_sc]
      apply congrArg (γStop • ·)
      conv_rhs =>
        dsimp only [eClean]
        rw [Equiv.symm_trans, Equiv.symm_trans, Equiv.sumCongr_symm, Equiv.refl_symm,
          relabel_trans_sc, relabel_trans_sc, relabel_sumAssoc_symm_tensor, relabel_sumCongr_tensor,
          relabel_refl_sc]
    have hRetStop : Circuit.run retireStop stopRes = Relay.vacuum StopRest := by
      dsimp only [retireStop, stopRes, StopRest]
      rw [parallel_run, parallel_run, run_nil, run_nil, Relay.retire_handoff_exact,
        ← vacuum_pair_sc, ← vacuum_pair_sc]
    have hRetFin : Circuit.run retireFin finRes = Relay.vacuum FinRest := by
      dsimp only [retireFin, finRes, FinRest]
      rw [parallel_run, parallel_run, run_nil, run_nil, Relay.retire_handoff_exact,
        ← vacuum_pair_sc, ← vacuum_pair_sc]
    have hRetMid : Circuit.run retireMidRest midRestKet = Relay.vacuum MidRest := by
      dsimp only [retireMidRest, retireMidOnly, midRestKet, midOnlyRes, MidRest, MidOnlyRest]
      rw [parallel_run, parallel_run, parallel_run, parallel_run, run_nil, run_nil, run_nil,
        Relay.retire_handoff_exact, hRetFin,
        ← vacuum_pair_sc, ← vacuum_pair_sc, ← vacuum_pair_sc, ← vacuum_pair_sc, ← vacuum_pair_sc]
    dsimp only [unprep]
    rw [run_append, hStep1, run_scale_sc]
    apply congrArg (γStop • ·)
    dsimp only [unprepPhase2]
    rw [rename_run, parallel_run, parallel_run, factory.restored, hRetStop, hRetMid,
      ← vacuum_pair_sc, ← vacuum_pair_sc, vacuum_relabel_sc]
  -- 8. Width bound `≤ 3 * twelveClockWidth size`
  have hWidth : Fintype.card (L ⊕ WorkWire) ≤ splitWidthBound size := by
    have hRle : Fintype.card R ≤ size := by
      have h1 : Fintype.card (L ⊕ (Flags F ⊕ R)) = Fintype.card W0 := Fintype.card_congr e
      have hw : Fintype.card W0 ≤ size := width
      rw [Fintype.card_sum, Fintype.card_sum] at h1
      omega
    have hMidCard : Fintype.card (WMid ⊕ sMid.Scratch) ≤ twelveClockWidth size := by
      have htot := sMid.total_width
      rw [← Fintype.card_congr (numbering sMid)] at htot
      have hlive : onlineClocks.liveCount ≤ size + 12 * size + (12 * size) ^ 2 := by
        have h6 := onlineClocks.liveCount_le_for_clocks
        have hcap : 5 + 1 ≤ 12 := by decide
        exact h6.trans (by gcongr)
      unfold twelveClockWidth
      exact htot.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlive 2))
        (Nat.mul_le_mul_left _ hlive))
    have hFinCard : Fintype.card FinRest ≤ twelveClockWidth size := by
      have hle : Fintype.card FinRest ≤ Fintype.card FinBlock := by
        have hc : Fintype.card FinBlock = Fintype.card R + Fintype.card FinRest :=
          (Fintype.card_congr eFinOut).trans (Fintype.card_sum (α := R) (β := FinRest))
        omega
      have htot := sFin.total_width
      rw [← Fintype.card_congr (numbering sFin)] at htot
      have hlive : cFin.liveCount ≤ size + 12 * size + (12 * size) ^ 2 := by
        have h1 := cFin.liveCount_le_for_clocks
        have hcap : 0 + 1 ≤ 12 := by decide
        exact h1.trans (by gcongr)
      unfold twelveClockWidth
      exact hle.trans (htot.trans (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlive 2))
        (Nat.mul_le_mul_left _ hlive)))
    have hStopCard : Fintype.card StopScratch ≤ twelveClockWidth size := by
      have hle : Fintype.card StopScratch ≤ Fintype.card (WStop ⊕ sStop.Scratch) := by
        dsimp only [StopScratch, WStop]
        simp only [Fintype.card_sum]
        omega
      have htot := sStop.total_width
      rw [← Fintype.card_congr (numbering sStop)] at htot
      have hlive : cStop.liveCount ≤ size + 12 * size + (12 * size) ^ 2 := by
        have h1 := cStop.liveCount_le_for_clocks
        have hcap : 0 + 1 ≤ 12 := by decide
        exact h1.trans (by gcongr)
      unfold twelveClockWidth
      exact hle.trans (htot.trans (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlive 2))
        (Nat.mul_le_mul_left _ hlive)))
    have hSum : Fintype.card (L ⊕ WorkWire) =
        Fintype.card (WMid ⊕ sMid.Scratch) + (Fintype.card FinRest + Fintype.card StopScratch) :=
      (Fintype.card_congr eMidFull).trans
        ((Fintype.card_sum (α := WMid ⊕ sMid.Scratch) (β := FinRest ⊕ StopScratch)).trans
          (congrArg _ (Fintype.card_sum (α := FinRest) (β := StopScratch))))
    rw [hSum, splitWidthBound]
    omega
  -- 9. Package `SplitClean`
  let phase : ℂ := (ζFin * ζMid * ζStop * γFin) * (γMid * z) * γStop
  have hPhaseUnit : ‖phase‖ = 1 := by
    dsimp only [phase]
    simp only [norm_mul, hζFin, hζMid, hζStop, hγFin, hγMid, zunit, hγStop, mul_one]
  refine ⟨{
    work := work
    prep := prep
    mid := mid
    unprep := unprep
    residual := γStop⁻¹ • residualCoreKet
    phase := phase
    unit := hPhaseUnit
    mid_exact := fun ψ => by
      rw [hPrepEval, tensor_smul_right_sc, run_scale_sc, hMidCoreEval ψ,
        tensor_smul_right_sc, smul_smul, smul_smul]
      exact congrArg (· • _) (by dsimp only [phase]; rw [mul_assoc _ γStop, mul_inv_cancel₀ hγStop_ne, mul_one])
    unprep_exact := by
      rw [run_scale_sc, hUnprepCoreEval, smul_smul, inv_mul_cancel₀ hγStop_ne, one_smul]
    prep_depth := hPrepDepth
    prep_tslots := hPrepTS
    mid_depth := hMidDepth
    mid_tClocks := hMidTClocks
    unprep_depth := hUnprepDepth
    unprep_tslots := hUnprepTS
  }, hWidth⟩

private theorem splitClean99_of_bundle {L F : Type}
    [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {label : L → Flags F} {p : Program L}
    {r : Paper.Composition.Register} {ss : List (CliffordStep r.Wire)}
    (c : PreparedCliffordChain23TSlots label p r ss)
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, Bank.degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) :
    ∃ sc : SplitClean (Circuit.run p),
      Fintype.card (L ⊕ sc.work.Wire) ≤
        splitWidthBound (Fintype.card r.Wire +
          terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum) := by
  obtain ⟨turn, sectors⟩ := CliffordTurn.folded_turn_sectors label p r ss c.bundle.s c.bundle.cliff
  obtain ⟨U, terminal, time, ex, _, tp, tc, width, exactTurn⟩ :=
    FactoryTSlots23.folded_clifford_stage_six_23_with_tslots turn ss small allDeg outerDeg
  let b : Paper.Composition.Register := ⟨terminal.Work, terminal.finite, terminal.eq⟩
  let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
  let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
  let factory : FactorySplit terminal.ready 23 true := {
    prepare := terminal.prep
    finish := finish
    startCleanup := startCleanup
    cleanup := terminal.suffix
    prep_depth := time.1
    cleanup_depth := time.2
    cleanup_clocks _ := ex
    prepared := by
      simp only [finish, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.prepared
    restored := by
      simp only [startCleanup, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.clear }
  have htsBoth := FactoryTSlots23.FactorySplit.parallel_tslots c.bundle.factory factory
    ⟨c.prep_tslots, c.clean_tslots⟩ ⟨tp, tc⟩
  refine compile_folded_pass_split label p (CliffordChain.banks r ss)
    c.bundle.s c.bundle.cliff
    (Fintype.card r.Wire +
      terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum)
    b terminal.ready (c.bundle.factory.parallel factory)
    htsBoth.1 htsBoth.2 terminal.clocks turn.scalar⁻¹
    ?_ ?_ ?_
  · rw [Fintype.card_sum]
    dsimp only [Pivots.terminal23WidthFactor] at width
    exact Nat.add_le_add_left width (Fintype.card r.Wire)
  · rw [norm_inv, turn.unit, inv_one]
  · intro ψ φ same
    have nz : turn.scalar ≠ 0 := by intro bad; simpa [bad] using turn.unit
    have hU : U (passPrefix c.bundle.s.fold (tensor ψ (basis fun _ => true))) =
        turn.scalar⁻¹ • passPrefix c.bundle.s.fold (tensor φ (basis fun _ => false)) := by
      have h := exactTurn (passPrefix c.bundle.s.fold (tensor ψ (basis fun _ => true)))
      rw [sectors ψ φ same] at h
      have h2 := congrArg (turn.scalar⁻¹ • ·) h
      simpa only [smul_smul, inv_mul_cancel₀ nz, one_smul] using h2
    rw [terminal.exact_action, hU, tensor_smul_left_sc]

/-- Engine-parameterized polynomial width constant `3 * E.toStage2Compiler.polyConst`. -/
def splitClean99ConstOf (E : Direct99.TrackC2Engine) : ℕ :=
  3 * E.toStage2Compiler.polyConst

/-- Engine-parameterized polynomial width exponent `E.toStage2Compiler.polyExp`. -/
def splitClean99ExpOf (E : Direct99.TrackC2Engine) : ℕ :=
  E.toStage2Compiler.polyExp

private theorem split_width_bound_of_engine (E : Direct99.TrackC2Engine) {card A B W : ℕ}
    (hwid : card ≤ splitWidthBound (A + terminal23WidthFactor * (2 + 2 ^ 9) * B))
    (hmass : A + B ≤ Direct99.preTurnMassConst E * (W + 1) ^ Direct99.preTurnMassExp E) :
    card ≤ splitClean99ConstOf E * (W + 1) ^ splitClean99ExpOf E :=
  hwid.trans ((Nat.mul_le_mul_left 3 (Direct99.twelveClockWidth_poly_bound hmass)).trans_eq
    (Nat.mul_assoc 3 E.toStage2Compiler.polyConst ((W + 1) ^ E.toStage2Compiler.polyExp)).symm)

/-- Polynomial width constant for `splitClean99_stage2` and `SplitClean.ofStage1`. -/
def splitClean99Const : ℕ := splitClean99ConstOf trackC2Engine99

/-- Polynomial width exponent for `splitClean99_stage2` and `SplitClean.ofStage1`. -/
def splitClean99Exp : ℕ := splitClean99ExpOf trackC2Engine99

/-- Stage-2 split-clean compilation of any depth-≤-138 native circuit on `Fin W`:
`prep` depth `42` (`prepSlots8`), `mid` depth `45` (`tClocks ≤ 6`), `unprep` depth `≤ 42`
(`unprepSlots8`), and total wire count `≤ splitClean99Const * (W + 1) ^ splitClean99Exp`. -/
theorem splitClean99_stage2 (W : ℕ) (c : Program (Fin W)) (hc : c.length ≤ 138) :
    ∃ sc : SplitClean (Circuit.run c),
      Fintype.card (Fin W ⊕ sc.work.Wire) ≤
        splitClean99Const * (W + 1) ^ splitClean99Exp := by
  obtain ⟨s, hrun, ht⟩ := TwoStage.native_to_spread_source c
  obtain ⟨r, ss, ⟨bundleTS⟩, hsmall, hallDeg, houterDeg, hmass⟩ :=
    reduceSpread138_tslots W s (ht.trans hc)
  obtain ⟨sc, hwid⟩ := splitClean99_of_bundle bundleTS hsmall hallDeg houterDeg
  refine ⟨{
    work := sc.work
    prep := sc.prep
    mid := sc.mid
    unprep := sc.unprep
    residual := sc.residual
    phase := sc.phase
    unit := sc.unit
    mid_exact := fun ψ => by simpa only [hrun] using sc.mid_exact ψ
    unprep_exact := sc.unprep_exact
    prep_depth := sc.prep_depth
    prep_tslots := sc.prep_tslots
    mid_depth := sc.mid_depth
    mid_tClocks := sc.mid_tClocks
    unprep_depth := sc.unprep_depth
    unprep_tslots := sc.unprep_tslots
  }, ?_⟩
  exact split_width_bound_of_engine trackC2Engine99 hwid hmass

/-- Compose any clean depth-≤-138 implementation on `L` with `splitClean99_stage2`
to produce a `SplitClean U` on `L`. -/
theorem SplitClean.ofClean138 {L : Type} [Fintype L] [DecidableEq L]
    {U : Ket L → Ket L} {W₁ : ℕ}
    {a₁ : Paper.Composition.Register} {c₁ : Program (L ⊕ a₁.Wire)}
    (hc₁ : Clean c₁ U) (hd₁ : depth c₁ ≤ 138) (hw₁ : Fintype.card (L ⊕ a₁.Wire) ≤ W₁) :
    ∃ sc : SplitClean U,
      Fintype.card (L ⊕ sc.work.Wire) ≤
        splitClean99Const * (W₁ + 1) ^ splitClean99Exp := by
  obtain ⟨ζ₁, hζ₁, hact₁⟩ := hc₁
  let W := Fintype.card (L ⊕ a₁.Wire)
  let e : L ⊕ a₁.Wire ≃ Fin W := Fintype.equivFin (L ⊕ a₁.Wire)
  let c₁' : Program (Fin W) := c₁.map (Layer.rename e.toEmbedding)
  have hd₁' : c₁'.length ≤ 138 := by simpa [c₁', depth] using hd₁
  obtain ⟨sc2, hwid2⟩ := splitClean99_stage2 W c₁' hd₁'
  let work : Paper.Composition.Register := ⟨a₁.Wire ⊕ sc2.work.Wire, inferInstance, inferInstance⟩
  let f : Fin W ⊕ sc2.work.Wire ≃ L ⊕ work.Wire :=
    (Equiv.sumCongr e.symm (Equiv.refl sc2.work.Wire)).trans (Equiv.sumAssoc L a₁.Wire sc2.work.Wire)
  let prep : Program work.Wire := parallel ([] : Program a₁.Wire) sc2.prep
  let mid : Program (L ⊕ work.Wire) := sc2.mid.map (Layer.rename f.toEmbedding)
  let unprep : Program work.Wire := parallel ([] : Program a₁.Wire) sc2.unprep
  let residual : Ket work.Wire := tensor (Relay.vacuum a₁.Wire) sc2.residual
  have hf_tensor (χ : Ket L) (η : Ket sc2.work.Wire) :
      relabel f (tensor (relabel e (cleanInput (A := a₁.Wire) χ)) η) =
        tensor χ (tensor (Relay.vacuum a₁.Wire) η) := by
    dsimp only [f]
    rw [relabel_trans_sc, relabel_sumCongr_tensor, relabel_cancel_sc,
      relabel_refl_sc, clean_tensor,
      relabel_sumAssoc_tensor]
    rfl
  refine ⟨{
    work := work
    prep := prep
    mid := mid
    unprep := unprep
    residual := residual
    phase := sc2.phase * ζ₁
    unit := by rw [norm_mul, sc2.unit, hζ₁, mul_one]
    mid_exact := fun ψ => by
      have hprepRun : Circuit.run prep (Relay.vacuum work.Wire) =
          tensor (Relay.vacuum a₁.Wire) (Circuit.run sc2.prep (Relay.vacuum sc2.work.Wire)) := by
        dsimp only [prep, work]
        rw [vacuum_pair_sc a₁.Wire sc2.work.Wire, parallel_run, run_nil]
      rw [hprepRun, ← hf_tensor ψ (Circuit.run sc2.prep (Relay.vacuum sc2.work.Wire))]
      dsimp only [mid]
      rw [rename_run, sc2.mid_exact, relabel_scale_sc]
      have hrun1 : Circuit.run c₁' (relabel e (cleanInput (A := a₁.Wire) ψ)) =
          ζ₁ • relabel e (cleanInput (A := a₁.Wire) (U ψ)) := by
        dsimp only [c₁']
        rw [rename_run, hact₁ ψ, relabel_scale_sc]
      rw [hrun1, tensor_smul_left_sc, relabel_scale_sc, hf_tensor (U ψ) sc2.residual, smul_smul]
    unprep_exact := by
      dsimp only [unprep, residual, work]
      rw [parallel_run, run_nil, sc2.unprep_exact, ← vacuum_pair_sc a₁.Wire sc2.work.Wire]
    prep_depth := by
      dsimp only [prep]
      rw [parallel_depth, show depth ([] : Program a₁.Wire) = 0 from rfl, Nat.zero_max, sc2.prep_depth]
    prep_tslots := by
      rw [← Finset.empty_union prepSlots8]
      exact TSlots.nil.parallel sc2.prep_tslots
    mid_depth := by
      simpa only [mid, depth, List.length_map] using sc2.mid_depth
    mid_tClocks := by
      simpa only [mid, tClocks_rename] using sc2.mid_tClocks
    unprep_depth := by
      dsimp only [unprep]
      rw [parallel_depth, show depth ([] : Program a₁.Wire) = 0 from rfl, Nat.zero_max]
      exact sc2.unprep_depth
    unprep_tslots := by
      rw [← Finset.empty_union unprepSlots8]
      exact TSlots.nil.parallel sc2.unprep_tslots
  }, ?_⟩
  rw [Fintype.card_congr f.symm]
  exact hwid2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw₁ 1) _))

/-- Compose any Stage-1 depth-≤-138 `Paper.implementsWithin` certificate with
`splitClean99_stage2` to obtain a `SplitClean (Circuit.run p)` with polynomial width. -/
theorem SplitClean.ofStage1 {n W₁ : ℕ} {p : Program (Fin n)}
    (h₁ : Paper.implementsWithin p 138 W₁) :
    ∃ sc : SplitClean (Circuit.run p),
      Fintype.card (Fin n ⊕ sc.work.Wire) ≤
        splitClean99Const * (W₁ + 1) ^ splitClean99Exp := by
  obtain ⟨a₁, c₁, hc₁, hd₁, hw₁⟩ := h₁
  exact SplitClean.ofClean138 hc₁ hd₁ hw₁

end SplitCleanSection

end
end DepthReduction.Efficient.SplitClean99
