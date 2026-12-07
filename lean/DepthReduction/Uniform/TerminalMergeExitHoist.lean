module

public import DepthReduction.Uniform.TerminalMergeCollectedExitSupport
public import DepthReduction.Efficient.OverlappingPrograms

/-! # Hoist the selected exit routing in deepest-to-outer chronology -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition
  ExtractionClifford Circuit.OverlappingPrograms

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes Classical.propDecidable

/-- In a descending list, each routing program can pass all earlier
corrections if no such correction touches its support. The relative
orders of both routing programs and corrections are preserved. -/
theorem hoistDisjointProgramPrefixes {I W : Type} [DecidableEq W]
    (pre corr : I → Program W) (earlier : I → I → Prop) (chronology : List I)
    (order : chronology.Pairwise earlier)
    (separate : ∀ i j, earlier i j → ∀ w, Relay.Touches (pre j) w → ¬ Relay.Touches (corr i) w)
    (ψ : Ket W) :
    run (chronology.flatMap (fun i => pre i ++ corr i)) ψ =
      run (chronology.flatMap pre ++ chronology.flatMap corr) ψ := by
  induction chronology generalizing ψ with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    have commute (w : W) (used : Relay.Touches (is.flatMap pre) w) : ¬ Relay.Touches (corr i) w := by
      obtain ⟨l,hl,g,hg,hw⟩ := used
      obtain ⟨j,hj,hpre⟩ := List.mem_flatMap.mp hl
      exact separate i j (before j hj) w ⟨l,hpre,g,hg,hw⟩
    simp only [List.flatMap_cons,run_append]
    rw [ih tail,run_append,Relay.run_comm _ _ commute]

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "frame" => fun i : Fin k => collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
local notation "operand" => ordinaryRoundOriginOperand p ord
def ordinarySelectedExitGadget (i : Fin k) : Gadget mergeEmitter (ops i).state :=
  selectedReceiverGadget (operand i.val).state (ordinaryRoundOriginStep p ord i.val).permutation

local notation "selected" => ordinarySelectedExitGadget p ord k

local instance exitHoistFreshDecEq (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  Merge.decRes s.chain

local instance exitHoistWireDecEq (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire :=
  (s.old.sum (mergeEmitter.fresh s)).decidable

/-- Routing and output swaps on the fixed selected receiver chart. -/
def ordinaryPlacedExitPre (i : Fin k) : Program ambient :=
  (preProg (ops i).state.chain (ops i).state.spectators.Wire).map
    (Layer.rename (A := Wl _ _) (frame i))

/-- Corrections use the representatives chosen by the emitted bank order. -/
def ordinaryPlacedExitCorrection (i : Fin k) : Program ambient :=
  let tail : Program (Wl (ops i).state.chain (ops i).state.spectators.Wire) :=
    interactions (selected i).axes.reverse
  tail.map (Layer.rename (A := Wl _ _) (frame i))

/-- The selected exit is the one implemented by the decoded ordinary local
exit on its extraction chart, placed here on the common collected register. -/
def ordinaryPlacedExit (i : Fin k) : Program ambient :=
  (selected i).leave.map (Layer.rename (A := Wl _ _) (frame i))

theorem ordinaryPlacedExit_split (i : Fin k) :
    ordinaryPlacedExit p ord k i = ordinaryPlacedExitPre p ord k i ++ ordinaryPlacedExitCorrection p ord k i := by
  unfold ordinaryPlacedExit ordinaryPlacedExitPre ordinaryPlacedExitCorrection
  let tail : Program (Wl (ops i).state.chain (ops i).state.spectators.Wire) :=
    interactions (selected i).axes.reverse
  change List.map _ (preProg (ops i).state.chain (ops i).state.spectators.Wire ++ tail) = _
  exact List.map_append

/-- The earlier-labelled pre-program is disjoint from any program placed
in a later round. In the adjacent case, a collision would require a cut
resource that the child actually reads, which the pre-program avoids. -/
theorem ordinaryPlacedExitPre_later (i j : Fin k) (lt : i.val < j.val)
    (q : Program (Wl (ops j).state.chain (ops j).state.spectators.Wire))
    (w : ambient) (hi : Relay.Touches (ordinaryPlacedExitPre p ord k i) w) :
    ¬ Relay.Touches (q.map (Layer.rename (A := Wl _ _) (frame j))) w := by
  intro hj
  by_cases near : i.val+1 = j.val
  · have fit : i.val+1 < k := near ▸ j.isLt
    have same : j = (⟨i.val+1,fit⟩ : Fin k) := Fin.ext near.symm
    subst j
    obtain ⟨r,touch,⟨b,cut⟩,read⟩ := collectedExit_adjacent_collision p ord k i.val fit
      (preProg (ops i).state.chain (ops i).state.spectators.Wire) q hi hj
    exact exitPre_cut_not_read _ _ r touch cut read
  · exact collectedExits_gap_disjoint p ord k i j (by omega)
      (preProg (ops i).state.chain (ops i).state.spectators.Wire) q hi hj

/-- In particular, the pre-programs of any two different rounds can be
parallelized even when a pre-program touches an unread cut resource. -/
theorem ordinaryPlacedExitPre_disjoint (i j : Fin k) (different : i ≠ j)
    (w : ambient) (hi : Relay.Touches (ordinaryPlacedExitPre p ord k i) w) :
    ¬ Relay.Touches (ordinaryPlacedExitPre p ord k j) w := by
  intro hj
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => different (Fin.ext h)) with lt | gt
  · exact ordinaryPlacedExitPre_later p ord k i j lt _ w hi hj
  · exact ordinaryPlacedExitPre_later p ord k j i gt _ w hj hi

/-- The common-layout pre-programs satisfy the gate-support condition
used by the verified lockstep parallel scheduler. -/
theorem ordinaryPlacedExitPre_separate (i j : Fin k) (different : i ≠ j) :
    Separate (ordinaryPlacedExitPre p ord k i) (ordinaryPlacedExitPre p ord k j) := by
  intro a ha b hb g hg h hh
  apply Finset.disjoint_left.mpr
  intro w h₁ h₂
  exact ordinaryPlacedExitPre_disjoint p ord k i j different w ⟨a,ha,g,hg,h₁⟩ ⟨b,hb,h,hh,h₂⟩

/-- The recursive evaluator exits its deepest selected round first. -/
def ordinaryExitChronology (k : ℕ) : List (Fin k) := (List.finRange k).reverse

theorem ordinaryExitChronology_descending (k : ℕ) :
    (ordinaryExitChronology k).Pairwise (fun i j => j.val < i.val) :=
  List.pairwise_reverse.mpr (List.pairwise_lt_finRange k)

/-- The actual selected exits admit a two-block schedule on arbitrary
ambient kets. Every placed pre-program occurs before every correction,
with the original deepest-to-outer correction order intact. -/
theorem ordinaryPlacedExits_hoist (ψ : Ket ambient) :
    let chronology := ordinaryExitChronology k
    run (chronology.flatMap (ordinaryPlacedExit p ord k)) ψ =
      run (chronology.flatMap (ordinaryPlacedExitPre p ord k) ++
        chronology.flatMap (ordinaryPlacedExitCorrection p ord k)) ψ := by
  intro chronology
  have split : ordinaryPlacedExit p ord k =
      fun i => ordinaryPlacedExitPre p ord k i ++ ordinaryPlacedExitCorrection p ord k i :=
    funext (ordinaryPlacedExit_split p ord k)
  rw [split]
  apply hoistDisjointProgramPrefixes _ _ (fun i j => j.val < i.val) chronology
    (ordinaryExitChronology_descending k)
  intro i j less w used
  exact ordinaryPlacedExitPre_later p ord k j i less _ w used

end
end DepthReduction.Uniform.TerminalMergeReceiver
