module

public import DepthReduction.Efficient.PivotRelayOverlap
public import DepthReduction.Efficient.InterleavedRestoration
public import DepthReduction.Efficient.TerminalFactoryRealization
public import DepthReduction.Efficient.FusedChoi

/-! # Interleaved restoration with Cuts 1, 2, and 3 (144 → 141 layers)

Combines all three zero-width relay cuts:
1. **Cut 1**: Absorbs `s.first`'s leading Bell CNOT into the last 3 clocks of
   factory preparation (whenever `choiDepth + 3 ≤ budget`).
2. **Cut 2**: Absorbs `s.first`'s deferred exit flip into the first 5 clocks of
   `middlePivot` (for `q ≥ 2`), running `cleanup s.first` on Clocks 5..9.
3. **Cut 3**: Absorbs `s.last`'s leading Bell CNOT into the last 5 clocks of
   `middlePivot` (for `q ≥ 2`), leaving `s.last`'s body at 5 layers and its
   final flip absorbed into `unprep[0..2]` via existing `ExitPrefill.boundary`.

Parameterized over `budget`, `n` (terminal T clocks), and `choiDepth` (default 26)
so downstream drops in `n`, `choiDepth`, and `budget` plug directly into the
depth bound:
`max (max 6 budget) (choiDepth + 3) + (10 + max (n + 2 + 5 * (n + 1)) 10) + max 8 budget`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Relay.Overlap141

open Circuit NativeBank Seed Seed.Native
open DepthReduction.Efficient.PivotRelayOverlap
open DepthReduction.Efficient.Relay.EntrancePrefill
open DepthReduction.Efficient.Relay.ExitPrefill

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem relabel_back {A B : Type} (e : A ≃ B) (φ : Ket A) :
    relabel e.symm (relabel e φ) = φ := by
  funext w
  apply congrArg φ
  funext j
  simp [Function.comp_def]

private theorem relabel_forth {A B : Type} (e : A ≃ B) (φ : Ket B) :
    relabel e (relabel e.symm φ) = φ := by
  simpa only [Equiv.symm_symm] using relabel_back e.symm φ

private theorem left_only {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (Layer.rename Function.Embedding.inl) := by
  have layerEq (l : Layer A) :
      parallelLayer l (idle : Layer B) = l.rename Function.Embedding.inl := by
    apply layer_eq
    simp [parallelLayer, idle, Layer.rename]
  cases p with
  | nil => rfl
  | cons l p => simp only [parallel, List.map_cons, layerEq]

section ExteriorCore

variable {n : ℕ} (s : Exterior n)

/-- Post-`enterExchange` output layout for the Cut 2 + Cut 3 overlapped core. -/
def overlappedLayout : s.Physical ≃ Fin n ⊕ (Fin n ⊕ HandoffRest s) :=
  (enterExchange s).trans (exitHandoffLayout s)

def overlappedCoreInto : Core n ↪ s.Physical :=
  (coreInto s).trans (enterExchange s).symm.toEmbedding

def overlappedRear : Layer s.Physical :=
  flipLayer.rename (overlappedCoreInto s)

theorem overlapped_layout_old (i : Fin n) : overlappedLayout s (.inl i) = .inr (.inl i) := rfl

theorem overlapped_layout_live (i : Fin n) :
    overlappedLayout s (overlappedCoreInto s (.inr (.inl (.inl i)))) = .inl i := by
  simp only [overlappedLayout, overlappedCoreInto, Equiv.trans_apply,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  exact exit_layout_live s i

/-- The Cut 2 + Cut 3 overlapped core on `s.Physical`, for a pivot graph with
`q ≥ 2` transitions (so Cut 2 and Cut 3 occupy disjoint clock ranges). -/
def overlappedCore {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ Fin n) : Program s.Physical :=
  let cut2Step := (cut2Front g ι).map (Layer.rename (middleEnterPair s))
  let middleRest : Program s.Middle :=
    s.middle ((middleCenter g).map (Layer.rename ι)) ++
    (cut3Back g ι).map (Layer.rename (middleExitPair s))
  let middleTailStep := ScheduleGlues.overlap s.middleLayout middleRest (cleanup s.first)
  let afterEnter := cut2Step ++ middleTailStep ++ leaveBody s
  enterBody s ++ afterEnter.map (Layer.rename (enterExchange s).symm.toEmbedding)

theorem overlappedCore_depth {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (hq : 2 ≤ q) (ι : Pivots.Wires g ↪ Fin n) :
    depth (overlappedCore s g ι) = 10 + (q + 1 + 5 * q) := by
  unfold overlappedCore
  have d1 : depth (enterBody s) = 5 := enterBody_depth s
  have d2 : depth ((cut2Front g ι).map (Layer.rename (middleEnterPair s))) = 5 := by
    simpa [depth] using cut2Front_depth g ι
  have dMidC : depth (s.middle ((middleCenter g).map (Layer.rename ι))) = 6 * q - 9 := by
    rw [s.middle_depth]
    simpa [depth] using middleCenter_depth g hq
  have dCut3 : depth ((cut3Back g ι).map (Layer.rename (middleExitPair s))) = 5 := by
    simpa [depth] using cut3Back_depth g ι
  have dRest : depth (s.middle ((middleCenter g).map (Layer.rename ι)) ++
      (cut3Back g ι).map (Layer.rename (middleExitPair s))) = 6 * q - 4 := by
    simp only [depth, List.length_append] at *
    omega
  have dTail : depth (ScheduleGlues.overlap s.middleLayout
      (s.middle ((middleCenter g).map (Layer.rename ι)) ++
        (cut3Back g ι).map (Layer.rename (middleExitPair s))) (cleanup s.first)) = 6 * q - 4 := by
    rw [ScheduleGlues.overlap_depth, dRest, cleanup_depth]
    omega
  have dLeave : depth (leaveBody s) = 5 := leaveBody_depth s
  simp only [depth, List.length_append, List.length_map] at *
  omega

private theorem middle_as_rename (p : Program (Fin n)) :
    s.middle p = p.map (Layer.rename (Function.Embedding.inl.trans Function.Embedding.inl)) := by
  simp only [Exterior.middle, left_only, List.map_map]
  apply List.map_congr_left
  intro l _
  exact rename_layer_trans _ _ l

private theorem overlap_middle_empty (p : Program (Fin n)) :
    ScheduleGlues.overlap s.middleLayout (s.middle p) [] =
      p.map (Layer.rename (Function.Embedding.inl.trans (middleEnterPair s))) := by
  simp only [ScheduleGlues.overlap, left_only, middle_as_rename, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, rename_layer_trans]
  congr 1

private theorem overlap_middle_exit_bell :
    ScheduleGlues.overlap s.middleLayout
      [(RailDelay.copyLayer Finset.univ).rename (middleExitPair s)] [] = [leaveBell0 s] := by
  simp only [ScheduleGlues.overlap, left_only, List.map_cons, List.map_nil, rename_layer_trans]
  congr 1
  simp only [leaveBell0, exitPair_eq_middle]
  congr 1

private theorem middle_rename_cut3 {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ Fin n) (p : Program (Pivots.Wires g)) :
    (p.map (Layer.rename (ιL ι))).map (Layer.rename (middleExitPair s)) =
      s.middle (p.map (Layer.rename ι)) := by
  rw [middle_as_rename, List.map_map, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, rename_layer_trans]
  congr 1

private theorem middle_rename_cut2 {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (ι : Pivots.Wires g ↪ Fin n) (p : Program (Pivots.Wires g)) :
    (p.map (Layer.rename (ιL ι))).map (Layer.rename (middleEnterPair s)) =
      ScheduleGlues.overlap s.middleLayout (s.middle (p.map (Layer.rename ι))) [] := by
  rw [overlap_middle_empty, List.map_map, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, rename_layer_trans]
  congr 1

theorem overlappedCore_exact {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (g : Pivots.Graph V (q + 1)) (hq : 2 ≤ q) (ι : Pivots.Wires g ↪ Fin n) (ψ : Ket (Fin n)) :
    relabel (overlappedLayout s)
      (run ([enterBell0 s] ++ overlappedCore s g ι ++ [overlappedRear s]) (s.prepared ψ)) =
      relabel s.handoffLayout
        (run (s.handoff ((Pivots.middle g).map (Layer.rename ι))) (s.prepared ψ)) := by
  let _ : DecidableEq s.OutWork := FastCliffordState.workWEq _ (choi_clifford s.last s.last_clifford)
  let _ : DecidableEq s.InWork := FastCliffordState.workWEq _ (choi_clifford s.first s.first_clifford)
  let _ : Fintype s.OutWork := FastCliffordState.workWFinite _ (choi_clifford s.last s.last_clifford)
  let _ : Fintype s.InWork := FastCliffordState.workWFinite _ (choi_clifford s.first s.first_clifford)
  let mF := (middleFront g).map (Layer.rename ι)
  let mC := (middleCenter g).map (Layer.rename ι)
  let mB := (middleBack g).map (Layer.rename ι)
  have mSplit : (Pivots.middle g).map (Layer.rename ι) = mF ++ mC ++ mB := by
    rw [middle_split_ge_two g hq, List.map_append, List.map_append]
  let cut2Step := (cut2Front g ι).map (Layer.rename (middleEnterPair s))
  let middleRest : Program s.Middle :=
    s.middle mC ++ (cut3Back g ι).map (Layer.rename (middleExitPair s))
  let middleTailStep := ScheduleGlues.overlap s.middleLayout middleRest (cleanup s.first)
  let afterEnter := cut2Step ++ middleTailStep ++ leaveBody s
  let π₁ := enterExchange s
  have rearEq : overlappedRear s = (leaveRear s).rename π₁.symm.toEmbedding := by
    simp only [overlappedRear, overlappedCoreInto, leaveRear, rename_layer_trans, π₁]
  have fullMap :
      afterEnter.map (Layer.rename π₁.symm.toEmbedding) ++ [overlappedRear s] =
        (afterEnter ++ [leaveRear s]).map (Layer.rename π₁.symm.toEmbedding) := by
    simp [rearEq]
  let φ₀ := run ([enterBell0 s] ++ enterBody s) (s.prepared ψ)
  let φ₁ := relabel π₁ φ₀
  -- Step 1: Enter flip after exchange produces `s.enter`
  have enterStep : run [(RailDelay.copyLayer Finset.univ).rename (middleEnterPair s)] φ₁ =
      run s.enter (s.prepared ψ) := by
    rw [← enterFlip_after_exchange s φ₁]
    change run [(enterFlip s).rename π₁.toEmbedding] (relabel π₁ φ₀) = _
    rw [show [(enterFlip s).rename π₁.toEmbedding] = [enterFlip s].map (Layer.rename π₁.toEmbedding) from rfl,
      rename_run, ← run_append]
    exact enter_prefill_split_exact s (s.prepared ψ)
  -- Step 2: Cut 2 runs `enterFlip'` then `mF` on `s.Middle`
  have step2 : run cut2Step φ₁ =
      relabel s.middleLayout.symm
        (tensor (s.middleState (run mF (run s.first ψ))) (retiredState s.first)) := by
    have c2 := RailDelay.run_renamed_eq (middleEnterPair s) (cut2Front g ι)
      (RailDelay.copyLayer Finset.univ :: (middleFront g).map (Layer.rename (ιL ι)))
      (cut2Front_exact g ι) φ₁
    change run cut2Step φ₁ = _
    rw [c2, List.map_cons, run_cons]
    change run (((middleFront g).map (Layer.rename (ιL ι))).map (Layer.rename (middleEnterPair s)))
      (run [(RailDelay.copyLayer Finset.univ).rename (middleEnterPair s)] φ₁) = _
    rw [enterStep, middle_rename_cut2]
    have enterFac := s.enter_exact ψ
    conv_lhs => arg 2; rw [← relabel_back s.middleLayout (run s.enter (s.prepared ψ)), enterFac]
    rw [ScheduleGlues.overlap_exact, s.middle_exact, run_nil]
  -- Step 3: `middleTailStep` runs `mC ++ mB` + `leaveBell0` in parallel with `cleanup s.first`
  have step3 : run middleTailStep (run cut2Step φ₁) =
      run [leaveBell0 s]
        (relabel s.middleLayout.symm
          (cleanInput (s.middleState (run (mF ++ mC ++ mB) (run s.first ψ))))) := by
    rw [step2]
    change run (ScheduleGlues.overlap s.middleLayout middleRest (cleanup s.first)) _ = _
    rw [ScheduleGlues.overlap_exact, cleanup_exact s.first]
    have restRun :
        run middleRest (s.middleState (run mF (run s.first ψ))) =
          run [(RailDelay.copyLayer Finset.univ).rename (middleExitPair s)]
            (s.middleState (run (mF ++ mC ++ mB) (run s.first ψ))) := by
      rw [run_append, s.middle_exact]
      have c3 := RailDelay.run_renamed_eq (middleExitPair s) (cut3Back g ι)
        ((middleBack g).map (Layer.rename (ιL ι)) ++ [RailDelay.copyLayer Finset.univ])
        (cut3Back_exact g ι) (s.middleState (run mC (run mF (run s.first ψ))))
      rw [c3, List.map_append, List.map_cons, List.map_nil, run_append,
        middle_rename_cut3, s.middle_exact, run_append, run_append]
    rw [restRun]
    have pullBell :
        relabel s.middleLayout.symm
          (tensor (run [(RailDelay.copyLayer Finset.univ).rename (middleExitPair s)]
            (s.middleState (run (mF ++ mC ++ mB) (run s.first ψ)))) (basis fun _ : Retired n => false)) =
        run [leaveBell0 s] (relabel s.middleLayout.symm
          (tensor (s.middleState (run (mF ++ mC ++ mB) (run s.first ψ))) (basis fun _ : Retired n => false))) := by
      rw [← overlap_middle_exit_bell s, ScheduleGlues.overlap_exact, run_nil]
    rw [pullBell, ← clean_tensor]
  -- Step 4: `leaveBody ++ [leaveRear]` finishes `s.leave`, matching `s.handoff`
  have step4 :
      relabel (exitHandoffLayout s) (run (afterEnter ++ [leaveRear s]) φ₁) =
        relabel s.handoffLayout (run (s.handoff (mF ++ mC ++ mB)) (s.prepared ψ)) := by
    have splitAfter : afterEnter ++ [leaveRear s] =
        (cut2Step ++ middleTailStep) ++ (leaveBody s ++ [leaveRear s]) := by
      simp [afterEnter, List.append_assoc]
    rw [splitAfter, run_append (cut2Step ++ middleTailStep), run_append cut2Step, step3, ← run_append]
    rw [show [leaveBell0 s] ++ (leaveBody s ++ [leaveRear s]) =
        [leaveBell0 s] ++ leaveBody s ++ [leaveRear s] from by simp]
    change relabel s.handoffLayout (relabel (exchange s)
      (run ([leaveBell0 s] ++ leaveBody s ++ [leaveRear s]) _)) = _
    rw [leave_prefill_split_exact]
    -- Compare with `s.handoff`:
    have handEq : run (s.handoff (mF ++ mC ++ mB)) (s.prepared ψ) =
        run s.leave (relabel s.middleLayout.symm
          (cleanInput (s.middleState (run (mF ++ mC ++ mB) (run s.first ψ))))) := by
      rw [Exterior.handoff, run_append,
        ScheduleGlues.after_cleanup s.middleLayout s.enter _ _ _ _ _
          (s.enter_exact ψ) (cleanup_exact s.first), s.middle_exact]
    rw [handEq]
  -- Step 5: Pull across `π₁`
  have progSplit :
      [enterBell0 s] ++ overlappedCore s g ι ++ [overlappedRear s] =
        ([enterBell0 s] ++ enterBody s) ++
          (afterEnter ++ [leaveRear s]).map (Layer.rename π₁.symm.toEmbedding) := by
    change [enterBell0 s] ++ (enterBody s ++ afterEnter.map (Layer.rename π₁.symm.toEmbedding)) ++
        [overlappedRear s] = _
    rw [List.append_assoc [enterBell0 s] (enterBody s), List.append_assoc, List.append_assoc,
      fullMap, ← List.append_assoc]
  rw [progSplit, mSplit, run_append]
  change relabel (exitHandoffLayout s)
    (relabel π₁ (run ((afterEnter ++ [leaveRear s]).map (Layer.rename π₁.symm.toEmbedding)) φ₀)) = _
  conv_lhs => arg 2; arg 2; arg 2; rw [← relabel_back π₁ φ₀]
  rw [rename_run, relabel_forth π₁]
  exact step4

/-- Fallback core for `q < 2` (using Cut 1 + ExitPrefill only, depth `12 + max (depth m) 5`). -/
def shortCore (m : Program (Fin n)) : Program s.Physical :=
  enterFullBody s ++ ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first) ++
    leaveFront s

theorem shortCore_depth (m : Program (Fin n)) :
    depth (shortCore s m) = 12 + max (depth m) 5 := by
  have dMid := ScheduleGlues.overlap_depth s.middleLayout (s.middle m) (cleanup s.first)
  rw [s.middle_depth, cleanup_depth] at dMid
  have dEn := enterFullBody_depth s
  have dLv := leave_front_depth s
  simp only [shortCore, depth, List.length_append] at *
  omega

theorem shortCore_exact (m : Program (Fin n)) (φ : Ket s.Physical) :
    relabel (exitHandoffLayout s)
      (run ([enterBell0 s] ++ shortCore s m ++ [leaveRear s]) φ) =
      relabel s.handoffLayout (run (s.handoff m) φ) := by
  have split1 : [enterBell0 s] ++ shortCore s m ++ [leaveRear s] =
      (([enterBell0 s] ++ enterFullBody s) ++
        ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first)) ++
        (leaveFront s ++ [leaveRear s]) := by
    simp [shortCore, List.append_assoc]
  rw [split1, Exterior.handoff,
    run_append (([enterBell0 s] ++ enterFullBody s) ++
      ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first)),
    run_append ([enterBell0 s] ++ enterFullBody s),
    enter_full_split_exact,
    run_append (s.enter ++ ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first)),
    run_append s.enter]
  change relabel s.handoffLayout (relabel (exchange s) (run (leaveFront s ++ [leaveRear s]) _)) = _
  rw [leave_front_exact]

end ExteriorCore

end
end DepthReduction.Efficient.Relay.Overlap141

/-! ## Parameterized Choi schedule and Cut 1 + Cut 2 + Cut 3 restoration -/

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
`choiDepth` layers. Parameterizing over `choiDepth` allows future Choi depth
reductions (e.g. 26 → 6) to plug directly into the 141-layer schedule. -/
structure ChoiSchedule (choiDepth : ℕ) where
  prep : ∀ {n : ℕ} (s : Relay.Exterior n), Program s.Scratch
  depth_le : ∀ {n : ℕ} (s : Relay.Exterior n), depth (prep s) ≤ choiDepth
  exact : ∀ {n : ℕ} (s : Relay.Exterior n),
    Circuit.run (prep s) (Relay.vacuum s.Scratch) =
      Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)

/-- Default 26-layer Choi schedule using `Relay.prepareResourcesFused`. -/
def fusedChoiSchedule : ChoiSchedule 26 where
  prep s := Relay.prepareResourcesFused s
  depth_le s := (Relay.prepare_resources_fused_depth s).le
  exact s := Relay.prepare_resources_fused_eq s

private theorem relabel_cancel {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_scale {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

private theorem vacuum_pair (A B : Type) [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext x
  cases x <;> rfl

private theorem padded_relabel {L A B : Type} [Fintype A] [Fintype B]
    (e : L ⊕ A ≃ L ⊕ B) (fixed : ∀ x, e (.inl x) = .inl x) (ψ : Ket L) :
    relabel e (cleanInput ψ) = cleanInput ψ := by
  have data (w : L ⊕ B → Bool) : (w ∘ e) ∘ Sum.inl = w ∘ Sum.inl := funext fun x => congrArg w (fixed x)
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

private def oldFirst {L R W K : Type} (e : L ⊕ R ≃ W) :
    W ⊕ (W ⊕ K) ≃ L ⊕ (R ⊕ (W ⊕ K)) :=
  ((Equiv.sumAssoc W W K).symm.trans ((Equiv.sumCongr (Equiv.sumComm W W) (Equiv.refl K)).trans
    (Equiv.sumAssoc W W K))).trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumAssoc L R _))

private theorem pack_returned {L R W K : Type} [Fintype R] [Fintype W] [Fintype K]
    (e : L ⊕ R ≃ W) (ψ : Ket L) :
    relabel (oldFirst (K := K) e)
      (tensor (Relay.vacuum W) (tensor (relabel e (tensor ψ (Relay.vacuum R))) (Relay.vacuum K))) =
      cleanInput ψ := by
  rw [clean_tensor, ← show Relay.vacuum (R ⊕ (W ⊕ K)) = NativeBank.basis _ from rfl,
    vacuum_pair R (W ⊕ K), vacuum_pair W K]
  have new (w : W) : oldFirst (K := K) e (.inl w) = .inr (.inr (.inl w)) := rfl
  have data (l : L) : oldFirst (K := K) e (.inr (.inl (e (.inl l)))) = .inl l := by simp [oldFirst]
  have resources (r : R) : oldFirst (K := K) e (.inr (.inl (e (.inr r)))) = .inr (.inl r) := by simp [oldFirst]
  have rest (k : K) : oldFirst e (.inr (.inr k)) = .inr (.inr (.inr k)) := rfl
  funext x
  simp only [relabel, tensor, Function.comp_def, new, data, resources, rest]
  ring

private theorem exitClocks_padRight {A : Type} [DecidableEq A] {p : Program A}
    (hc : Factory.Schedule.TreeClock.ExitClocks p) (k : ℕ) :
    Factory.Schedule.TreeClock.ExitClocks (p ++ List.replicate k idle) := by
  constructor
  · simpa only [tick_padRight] using hc.firstT
  · simpa only [tick_padRight] using hc.secondHClear
  · simpa only [tick_padRight] using hc.thirdClear

private theorem cleanup_on_tensor {L R W : Type} [DecidableEq L] [DecidableEq R]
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

private theorem entry_on_tensor {L R W : Type} [DecidableEq L] [DecidableEq R]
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
`(Lout, coreOut, coreBody)` between `enterBell0 s` and `flipLayer.rename coreOut`,
and any `ChoiSchedule choiDepth`. -/
theorem run_with_relocated_cleanup_141_core {L R W : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (choiDepth : ℕ) (choi : ChoiSchedule choiDepth)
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
    CleanupPrefix.ofExitClocks (exitClocks_padRight exitClocks _) (by rw [hUnprepPadLen]; omega)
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
  obtain ⟨γ, γunit, relayPrepared⟩ := s.prepare_exact
  have nonzero : β ≠ 0 := by intro h; simp [h] at βunit
  refine ⟨a, preEarly ++ middleFolded ++ post,
    ⟨γ * β⁻¹, by rw [norm_mul, norm_inv, γunit, βunit, inv_one, one_mul], ?_⟩, ?_, ?_⟩
  · intro ψ
    have readyEarly : Circuit.run preEarly (cleanInput ψ) =
        tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
          (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) := by
      change Circuit.run (parallel ([] : Program L) (parallel pSufR.prefixProg (choi.prep s))) (cleanInput ψ) = _
      rw [clean_tensor, show (basis fun _ : R ⊕ s.Scratch => false) = Relay.vacuum (R ⊕ s.Scratch) from rfl,
        vacuum_pair, parallel_run, parallel_run, run_nil, choi.exact s]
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
          simpa only [Equiv.symm_symm] using relabel_cancel numE.symm u
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel numE v]
        rw [rename_run, cancelRight]
      rw [renProg]
      change relabel (unnumberOutput s) (relabel Lout (relabel numE
        (Circuit.run (([enterBell0 s] ++ coreBody ++ [Relay.flipLayer.rename coreOut]).map
          (Layer.rename numE.symm.toEmbedding)) _))) = _
      rw [returned, inp, ← linearRun_apply, map_smul, linearRun_apply, relabel_scale, relabel_scale,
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
      rw [relabel_cancel eW, zeroW]
    have coreOutState :
        relabel exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (γ * β⁻¹) • tensor (relabel e (tensor (U ψ) ρ'))
            (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      have unscale :
          Circuit.run right (Circuit.run mid (Circuit.run left
            (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
            β⁻¹ • relabel e (tensor (U ψ) ρ) := by
        rw [← exactAction ψ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
      rw [readyEarly, ← relabel_cancel E (tensor ψ (tensor (Circuit.run pSufR.prefixProg (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))), renamed]
      change relabel exit (Circuit.run ((enBound ++ namedCore ++ exBound).map (Layer.rename E.symm.toEmbedding)) _) = _
      rw [rename_run, show exit = E.trans namedLout from rfl]
      change relabel namedLout (relabel E (relabel E.symm _)) = _
      rw [show ∀ v : Ket (W ⊕ s.Scratch), relabel E (relabel E.symm v) = v from relabel_cancel E.symm]
      change relabel namedLout (Circuit.run (enBound ++ namedCore ++ exBound) _) = _
      rw [run_append, run_append, entranceBoundary_exact namedEntry pSuf.selected pSuf.first
        pSuf.second pSuf.third pSuf.separate pSuf.safe pSuf.phase,
        boundary_exact namedCoreOut c.selected c.first c.second c.third c.phase c.separate c.safe]
      -- Simplify entrance:
      have entryEval :
          Circuit.run ([pSuf.first, pSuf.second, pSuf.third].map (Layer.rename (liveOf namedEntry)))
            (tensor (relabel e (tensor ψ (Circuit.run pSufR.prefixProg (Relay.vacuum R))))
              (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) =
          tensor (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R))))
            (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)) := by
        have hMap : [pSuf.first, pSuf.second, pSuf.third] =
            [pSufR.first, pSufR.second, pSufR.third].map (Layer.rename f) := rfl
        rw [hMap, entry_on_tensor s e [pSufR.first, pSufR.second, pSufR.third] ψ
          (Circuit.run pSufR.prefixProg (Relay.vacuum R))]
        rw [← run_append, ← pSufR.tape, hPrepPadRun]
      rw [run_append, entryEval]
      -- Pull exit livePrefix out through namedLout:
      rw [hLayoutPrefix [c.first, c.second, c.third]]
      change relabel namedLout (Circuit.run
        ([Relay.flipLayer.rename namedCoreOut] ++
          (livePrefix s [c.first, c.second, c.third]).map (Layer.rename namedLout.symm.toEmbedding)) _) = _
      rw [run_append]
      have placedOut (χ : Ket (W ⊕ s.Scratch)) :
          relabel namedLout (Circuit.run
            ((livePrefix s [c.first, c.second, c.third]).map (Layer.rename namedLout.symm.toEmbedding)) χ) =
            Circuit.run (livePrefix s [c.first, c.second, c.third]) (relabel namedLout χ) := by
        conv_lhs => arg 2; arg 2; rw [← relabel_cancel namedLout χ]
        rw [rename_run]
        simpa only [Equiv.symm_symm] using relabel_cancel namedLout.symm _
      rw [placedOut, ← run_append, ← run_append, ← List.append_assoc, namedCoreAction, unscale]
      have moveFactor (η : Ket (W ⊕ Relay.HandoffRest s)) (χ : Ket W) :
          tensor (β⁻¹ • χ) η = β⁻¹ • tensor χ η := by
        funext x; simp only [tensor, Pi.smul_apply, smul_eq_mul]; ring
      rw [moveFactor, ← linearRun_apply, map_smul, map_smul, linearRun_apply, smul_smul]
      congr 1
      have hMapOut : [c.first, c.second, c.third] = earlyOut.map (Layer.rename f) := rfl
      rw [hMapOut]
      exact cleanup_on_tensor s e earlyOut (U ψ) ρ _
    have returnAction :
        Circuit.run post (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))) =
          (γ * β⁻¹) • relabel exit.symm
            (tensor (Relay.vacuum W)
              (tensor (relabel e (tensor (U ψ) (Relay.vacuum R)))
                (Relay.vacuum (Relay.HandoffRest s)))) := by
      conv_lhs => arg 2; rw [← relabel_cancel exit (Circuit.run middleFolded (Circuit.run preEarly (cleanInput ψ))), coreOutState]
      change Circuit.run ((Relay.selectiveReturn e.symm exPrefR.rest (Relay.retireHandoff s)).map
        (Layer.rename exit.symm.toEmbedding)) _ = _
      have ret := Relay.selective_return_exact e.symm exPrefR.rest (Relay.retireHandoff s) (U ψ) ρ'
        (Relay.handoffResidual s) finishes (Relay.retire_handoff_exact s)
      rw [Equiv.symm_symm] at ret
      rw [rename_run, ← linearRun_apply, map_smul, linearRun_apply, ret, relabel_scale]
    rw [run_append, run_append, returnAction]
    have ecomp : ∀ x : L, ((oldFirst (K := Relay.HandoffRest s) e).symm.trans exit.symm) (.inl x) = .inl x := by
      intro x
      apply exit.injective
      change exit (exit.symm ((oldFirst e).symm (.inl x))) = exit (.inl x)
      rw [Equiv.apply_symm_apply]
      change Sum.inr (Sum.inl (e (.inl x))) = (unnumberOutput s) (Lout (.inl (Fintype.equivFin W (e (.inl x)))))
      rw [hOld]
      simp [unnumberOutput]
    congr 1
    let returned := tensor (Relay.vacuum W)
      (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))
    change relabel exit.symm returned = _
    rw [← relabel_cancel (oldFirst (K := Relay.HandoffRest s) e) returned, pack_returned]
    exact padded_relabel _ ecomp _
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

end
end DepthReduction.Efficient.Turn

/-! ## `NamedClocks` compilation and `FactoryTurnSchedule141` -/

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit NativeBank
open DepthReduction.Efficient.PivotRelayOverlap
open DepthReduction.Efficient.Relay.EntrancePrefill
open DepthReduction.Efficient.Relay.ExitPrefill
open DepthReduction.Efficient.Relay.Overlap141
open DepthReduction.Efficient.Turn (ChoiSchedule fusedChoiSchedule run_with_relocated_cleanup_141_core)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A L R : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

private theorem tensor_vacuum_pair (I J : Type) [Fintype I] [Fintype J] :
    Relay.vacuum (I ⊕ J) = tensor (Relay.vacuum I) (Relay.vacuum J) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem clean_tensor_scalar {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    z • cleanInput (A := J) ψ = cleanInput (z • ψ) := by
  funext w
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- Compile a positive-length named T-clock tape with all three relay cuts
(Cuts 1, 2, 3) and a parameterized Choi schedule. -/
theorem compile_with_factories_141 {q choiDepth : ℕ} (choi : ChoiSchedule choiDepth)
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
    rw [parallel_run, clear, run_nil, tensor_vacuum_pair R c.Workspace]
  have exactAction (ψ : Ket L) :
      β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
        (tensor ψ (run pre (Relay.vacuum (R ⊕ c.Workspace))))))) =
        relabel E (tensor (U ψ) σ) := by
    change β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
      (tensor ψ (run (Circuit.parallel prep []) (Relay.vacuum (R ⊕ c.Workspace))))))) = _
    rw [tensor_vacuum_pair R c.Workspace, parallel_run, run_nil, assembled, ← run_append, ← run_append,
      ← List.append_assoc, c.pivot_exact, clean_tensor_scalar, action]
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
      run_with_relocated_cleanup_141_core choiDepth choi E pre post preClocks postClocks σ clearAll
        c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
        (overlappedLayout s) (overlapped_layout_old s) (overlappedCoreInto s)
        (overlapped_layout_live s) (overlappedCore s c.number.normalize.graph ι)
        (fun ψ => by rw [hMidEq]; exact overlappedCore_exact s c.number.normalize.graph hq ι ψ)
        U β βunit exactAction
    refine ⟨a, out, clean, ?_, wid⟩
    rw [dep, preDepth, postDepth, overlappedCore_depth s c.number.normalize.graph hq ι]
    omega
  · obtain ⟨a, out, clean, dep, wid⟩ :=
      run_with_relocated_cleanup_141_core choiDepth choi E pre post preClocks postClocks σ clearAll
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

end
end DepthReduction.Efficient.Pivots.NamedClocks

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

private theorem run_scale {W : Type} [DecidableEq W]
    (p : Program W) (z : ℂ) (ψ : Ket W) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

private theorem scalar_tensor {A B : Type} (z : ℂ) (ψ : Ket A) (ρ : Ket B) :
    tensor (z • ψ) ρ = z • tensor ψ ρ := by
  funext x
  exact mul_assoc ..

/-- Fully parameterized Cut 1 + Cut 2 + Cut 3 turn compiler over `budget`,
`n` (terminal T clocks), and `choiDepth` (default 26). -/
theorem certified_clock_turn_141 (budget n choiDepth : ℕ)
    (choi : ChoiSchedule choiDepth) (limit : n ≤ 10)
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
  let u := s.fold
  let dataFlags := L ⊕ Flags F
  let resources := u.resource.Wire ⊕ b.Wire
  let E : dataFlags ⊕ resources ≃ r.Wire ⊕ b.Wire :=
    combinedLayout u.layout (Equiv.refl (r.Wire ⊕ b.Wire))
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
  let clocks : NamedClocks (r.Wire ⊕ b.Wire) ((1 + n) + 1) :=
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
    rw [show E = combinedLayout u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) from rfl]
    exact (combined_tensor u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) _ _ _)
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
    have turned := exactTape (passPrefix u (tensor ψ (basis fun _ => true)))
    rw [sectors ψ φ same] at turned
    have exited :
        Circuit.run exit (Circuit.run tape.program (tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ)) =
          z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared) := by
      rw [turned, run_scale, supplied]
      change z • Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil, passPrefix, Inverse.cancel]
      rfl
    have finished :
        Circuit.run data (Circuit.run stop.program
          (z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared))) =
        z • relabel e (tensor (Circuit.run p ψ) vacuum) := by
      rw [run_scale, run_scale, show stop = _ from rfl, resourceAction, ← factor]
      change z • Circuit.run ((parallel (cliffordPart p)
        ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map (Layer.rename e.toEmbedding))
        (relabel e (tensor φ vacuum)) = _
      rw [rename_run, parallel_run, run_nil, same]
    have nz : z ≠ 0 := by intro h; simp [h] at zunit
    simp only [clocks, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [entered, exited, finished, smul_smul, inv_mul_cancel₀ nz, one_smul]
  have unit : ‖z⁻¹‖ = 1 := by rw [norm_inv, zunit, inv_one]
  -- Pad `pre` up to `B := max (max 6 budget) (choiDepth + 3)` so `EntranceClocks` matches directly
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
    clocks.compile_with_factories_141 choi e preB post hPreBClocks safeExit vacuum clear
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

/-- Fully parameterized terminal-factory compiler over `budget`, `n`, and `choiDepth`. -/
theorem certified_terminal_factories_141_with (budget n choiDepth : ℕ)
    (choi : ChoiSchedule choiDepth) (limit : n ≤ 10)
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
  apply certified_clock_turn_141 budget n choiDepth choi limit label p r ss s cliff hall small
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
    rw [terminal.exact_action, ← exactTurn ψ, scalar_tensor, smul_smul, inv_mul_cancel₀ nz, one_smul]

/-- Concrete 141-layer instantiation (`budget = 35`, `n = 9`, `choiDepth = 26`). -/
theorem certified_terminal_factories_141 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 35 true)
    (pairingClocks : EntranceClocks 35 pairing.prepare)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (last : ss.length ≤ 2 ∨ ∀ st, ss.getLast? = some st → Bank.degreeLE st.bank 4) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 141 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_141_with 35 9 26 fusedChoiSchedule (by decide) label p r ss s cliff
    pairing pairingClocks hall small
    (fun turn => by
      obtain ⟨U, t, timing, width, exactTurn⟩ :=
        folded_factory_stage_short_timing turn ss arity hall small last
      exact ⟨U, t, timing.1.trans (by decide),
        EntranceClocks.of_depth_lt (by decide) (by have := timing.1; omega),
        (Nat.succ_le_succ timing.2).trans (by decide), width, exactTurn⟩)

end
end DepthReduction.Efficient.Turn
