module

public import DepthReduction.Uniform.TerminalMergeExitHoist
public import DepthReduction.Uniform.TerminalMergeExitAxisProvenance
public import DepthReduction.Uniform.TerminalMergeExitPath

/-! # The binary and phase signature of the actual collected exit -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair ExtractionClifford Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "frame" => fun i : Fin k => collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
local instance exitSignatureFreshDecEq (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  Merge.decRes s.chain


/-- The stage of a physical allocation. It is independent of when a
resource is consumed as an old wire. Seed wires have stage zero. -/
def ordinaryExitAllocation : ambient → ℕ
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => i.val+1
  | .inl a => match (collectedResourceLayout ops n).symm a with
    | .inl (.inr ⟨i,_⟩) => i.val+1
    | _ => 0

theorem ordinaryExitAllocation_fresh (i : Fin k) (r : (ops i).resource) :
    ordinaryExitAllocation p ord k (frame i (.inr r)) = i.val+1 := by
  change ordinaryExitAllocation p ord k (ordinaryEntryResource p ord k i r) = _
  simp [ordinaryExitAllocation,ordinaryEntryResource]

theorem ordinaryExitAllocation_old (i : Fin k) (w : (ops i).state.old.Wire) :
    ordinaryExitAllocation p ord k (frame i (.inl w)) = i.val := by
  rcases i with ⟨_ | j,hk⟩
  · obtain ⟨q,hq⟩ := ordinaryEntryOld_seed p ord k hk w
    change ordinaryExitAllocation p ord k (frame ⟨0,hk⟩ (.inl w)) = 0
    rw [hq]
    rfl
  · rcases ordinaryEntryOld_successor p ord k j hk w with ⟨r,hr,_⟩ | ⟨s,hs⟩
    · change ordinaryExitAllocation p ord k (frame ⟨j+1,hk⟩ (.inl w)) = j+1
      rw [hr]
      exact ordinaryExitAllocation_fresh p ord k ⟨j,by omega⟩ r
    · change ordinaryExitAllocation p ord k (frame ⟨j+1,hk⟩ (.inl w)) = j+1
      rw [hs]
      rfl

/-- Each selected physical correction attaches its record to its actual
resource allocation and its target to the corresponding old wire. -/
def ordinaryPlacedExitAxes (i : Fin k) : List (ExitTransfer.Axis ambient) :=
  (ordinarySelectedExitGadget p ord k i).axes.reverse.map (ExitTransfer.placeAxis (frame i))

theorem ordinaryPlacedExitAxes_program (i : Fin k) :
    ExitTransfer.program (ordinaryPlacedExitAxes p ord k i) = ordinaryPlacedExitCorrection p ord k i := by
  exact ExitTransfer.placedInteractions (frame i) (ordinarySelectedExitGadget p ord k i).axes.reverse

/-- The order includes the reverse order inside each frame word and
the deepest-to-outer order of the separately selected rounds. -/
def ordinaryCollectedExitAxes : List (ExitTransfer.Axis ambient) :=
  (ordinaryExitChronology k).flatMap (ordinaryPlacedExitAxes p ord k)

theorem ordinaryCollectedExitAxes_ranked
    (a : ExitTransfer.Axis ambient) (ha : a ∈ ordinaryCollectedExitAxes p ord k) :
    ordinaryExitAllocation p ord k a.data < ordinaryExitAllocation p ord k a.port := by
  obtain ⟨i,_,loc⟩ := List.mem_flatMap.mp ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp loc
  change ordinaryExitAllocation p ord k (frame i (.inl u.data)) <
    ordinaryExitAllocation p ord k (frame i (.inr u.port))
  rw [ordinaryExitAllocation_old,ordinaryExitAllocation_fresh]
  omega

/-- Evaluate any output coefficient of the selected exit product.
The pre-program acts first, then the exact correction signature
specifies the queried coordinate and its sign. -/
theorem ordinaryCollectedExit_signature (ψ : Ket ambient) (y : ambient → Bool) :
    let chronology := ordinaryExitChronology k
    let stages := chronology.flatMap (ordinaryPlacedExitPre p ord k)
    let sig := ExitTransfer.transfer (ordinaryCollectedExitAxes p ord k) y
    run (chronology.flatMap (ordinaryPlacedExit p ord k)) ψ y =
      Slots.phase sig.2 * run stages ψ sig.1 := by
  intro chronology stages sig
  have glue (l : List (Fin k)) :
      ExitTransfer.program (l.flatMap (ordinaryPlacedExitAxes p ord k)) =
        l.flatMap (ordinaryPlacedExitCorrection p ord k) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,← ih,← ordinaryPlacedExitAxes_program]
      unfold ExitTransfer.program
      rw [List.flatMap_append]
      exact List.map_append
  rw [ordinaryPlacedExits_hoist,run_append,← glue]
  exact ExitTransfer.run_transfer _ _ _


/-- Each physical control port occurs at most once in a placed round. -/
theorem ordinaryPlacedExitAxes_ports_nodup (i : Fin k) :
    ((ordinaryPlacedExitAxes p ord k i).map ExitTransfer.Axis.port).Nodup := by
  let f : (ops i).resource ↪ ambient := (Function.Embedding.inr : _ ↪ _).trans (frame i)
  unfold ordinaryPlacedExitAxes
  rw [List.map_map]
  change (((_ : List (ExtractionClifford.Axis _ _))).map (f ∘ ExtractionClifford.Axis.port)).Nodup
  rw [← List.map_map]
  exact (selectedExitAxes_ports_nodup (ordinaryRoundOriginStep p ord i.val).permutation
    (ops i).state.spectators.Wire).map f.injective

/-- All controls are fresh for their individual correction round; distinct
rounds cannot alias even when a fresh port is also a later old target. -/
theorem ordinaryCollectedExitAxes_ports_nodup :
    ((ordinaryCollectedExitAxes p ord k).map ExitTransfer.Axis.port).Nodup := by
  let ports := fun i : Fin k => (ordinaryPlacedExitAxes p ord k i).map ExitTransfer.Axis.port
  have allocated (i : Fin k) (v : ambient) (mem : v ∈ ports i) :
      ordinaryExitAllocation p ord k v = i.val+1 := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ma
    exact ordinaryExitAllocation_fresh p ord k i u.port
  have combine (ls : List (Fin k)) (nd : ls.Nodup) : (ls.flatMap ports).Nodup := by
    induction ls with
    | nil => exact List.nodup_nil
    | cons i ls ih =>
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨ordinaryPlacedExitAxes_ports_nodup p ord k i,ih (List.nodup_cons.mp nd).2,?_⟩
      intro v earlier w later same
      subst w
      obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp later
      have eq := (allocated i v earlier).symm.trans (allocated j v hv)
      exact (List.nodup_cons.mp nd).1 ((Fin.ext (Nat.add_right_cancel eq)).symm ▸ hj)
  rw [ordinaryCollectedExitAxes,List.map_flatMap]
  exact combine _ (List.nodup_reverse.mpr (List.nodup_finRange k))

/-- The selected ordinary corrections have a unique outgoing X edge,
and a strictly decreasing allocation rank along each edge. Hence one
forward perturbation can be read by the scalar path scan. -/
theorem ordinaryCollectedExit_path (source target : ambient) :
    ExitTransfer.forwardBits (ordinaryCollectedExitAxes p ord k) (ExitTransfer.wireBit source) target =
      ExitTransfer.pathInfluence (ordinaryCollectedExitAxes p ord k) source target := by
  apply ExitTransfer.pathInfluence_exact (ordinaryExitAllocation p ord k)
  · exact (ordinaryCollectedExitAxes_ports_nodup p ord k).sublist (ExitTransfer.xPorts_sublist _)
  · intro a ha _
    exact ordinaryCollectedExitAxes_ranked p ord k a ha

/-- This is the binary suffix query used by one diagonal phase: trace
a single source bit through the selected suffix in reverse clock order. -/
theorem ordinaryCollectedExit_suffix_path (cut : ℕ) (source target : ambient) :
    let tail := (ordinaryCollectedExitAxes p ord k).drop cut
    (ExitTransfer.transfer tail (ExitTransfer.wireBit source)).1 target =
      ExitTransfer.pathInfluence tail.reverse source target := by
  intro tail
  have sub : tail.Sublist (ordinaryCollectedExitAxes p ord k) := List.drop_sublist cut _
  have unique : (tail.reverse.map ExitTransfer.Axis.port).Nodup := by
    rw [List.map_reverse,List.nodup_reverse]
    exact (ordinaryCollectedExitAxes_ports_nodup p ord k).sublist (sub.map _)
  rw [← List.reverse_reverse tail,ExitTransfer.transfer_reverse_bits,List.reverse_reverse]
  apply ExitTransfer.pathInfluence_exact (ordinaryExitAllocation p ord k)
  · exact unique.sublist (ExitTransfer.xPorts_sublist _)
  · intro a ha _
    exact ordinaryCollectedExitAxes_ranked p ord k a (sub.subset (List.mem_reverse.mp ha))

end
end DepthReduction.Uniform.TerminalMergeReceiver
