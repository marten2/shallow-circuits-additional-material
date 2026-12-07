module

public import DepthReduction.Uniform.TerminalMergeExitRectangle
public import DepthReduction.Uniform.TerminalMergeCollectedPhysicalRead

/-! # Dense addresses for the source-ordered exit axes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair ExtractionClifford Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def _root_.DepthReduction.Uniform.ExitTransfer.Axis.reindex {A B : Type} (e : A ↪ B) (a : ExitTransfer.Axis A) : ExitTransfer.Axis B :=
  ⟨e a.port,e a.data,e.injective.ne a.distinct,a.x⟩

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

/-- The pre-relocation typed coordinates queried in the raw rectangle tape. -/
def ordinaryRectangleLocalChart (r : ℕ) :
    let a := ordinaryRoundOriginOperand p ord r
    Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
  let a := ordinaryRoundOriginOperand p ord r
  let h := (ordinaryRoundOriginStep p ord r).permutation
  let old := fun w : a.state.chain.Register => a.name w.val
  selectedExtractionAmbient a.state h (factorExpandedBanks h) (factorExpandedBanks_perm h) old
    (a.injectiveName.comp Subtype.val_injective)

def ordinaryRectangleLocalAxes (r : ℕ) :
    List (ExitTransfer.Axis (Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord r).state))) :=
  let a := ordinaryRoundOriginOperand p ord r
  ((List.finRange _).flatMap (extractionSiteAxes a.state.chain a.state.spectators.Wire)).map
    (ExitTransfer.placeAxis (ordinaryRectangleLocalChart p ord r).toEmbedding)

theorem ordinaryRectangleLocalChart_frame (i : Fin k) (v : Wl ((ordinaryPreparationSet p ord k) i).state.chain ((ordinaryPreparationSet p ord k) i).state.spectators.Wire) :
    (fun i : Fin k => collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) i (ordinaryRectangleLocalChart p ord i.val v) = ordinaryRectangleFrame p ord k i v := by
  let a := ordinaryRoundOriginOperand p ord i.val
  let h := (ordinaryRoundOriginStep p ord i.val).permutation
  let f := Equiv.sumCongr (Equiv.refl a.state.old.Wire) (resourceRelabel h).symm
  let e := a.extractionBase a.extracted.fresh
  have eq : ordinaryRectangleLocalChart p ord i.val v = e (f v) := by
    change _ = (a.extractionBase a.extracted.fresh) (f v)
    rw [ordinaryOriginResourceRank p ord i.val]
    rfl
  change (fun i : Fin k => collectedRoundFrame (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) i (e.symm (ordinaryRectangleLocalChart p ord i.val v)) = _
  rw [eq,Equiv.symm_apply_apply]
  rfl

variable (e : (i : Fin k) → Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state) ↪ Fin (ordinaryCollectedDenseWidth p ord k))
variable (route : ∀ (i : Fin k) (w : Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state)), (ordinaryDenseCollectedChart p ord k) (e i w) = (fun i : Fin k => collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) i w)

def ordinaryRectangleDenseAxes (i : Fin k) : List (ExitTransfer.Axis (Fin (ordinaryCollectedDenseWidth p ord k))) :=
  (ordinaryRectangleLocalAxes p ord i.val).map (ExitTransfer.Axis.reindex (A := Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state)) (B := Fin (ordinaryCollectedDenseWidth p ord k)) (e i))

include route in
theorem ordinaryRectangleDense_round_chart (i : Fin k) :
    (ordinaryRectangleDenseAxes p ord k e i).map (ExitTransfer.Axis.reindex (ordinaryDenseCollectedChart p ord k)) = ordinaryRectangleExitAxes p ord k i := by
  unfold ordinaryRectangleDenseAxes ordinaryRectangleLocalAxes ordinaryRectangleExitAxes
  simp only [List.map_map]
  apply List.map_congr_left
  intro u _
  obtain ⟨d,r,x⟩ := u
  unfold Function.comp ExitTransfer.placeAxis ExitTransfer.Axis.reindex
  congr 1 <;> exact (route i _).trans (ordinaryRectangleLocalChart_frame p ord k i _)

def ordinaryRectangleDenseAll : List (ExitTransfer.Axis (Fin (ordinaryCollectedDenseWidth p ord k))) :=
  (ordinaryExitChronology k).flatMap (ordinaryRectangleDenseAxes p ord k e)

include route

theorem ordinaryRectangleDense_all_chart :
    (ordinaryRectangleDenseAll p ord k e).map (ExitTransfer.Axis.reindex (ordinaryDenseCollectedChart p ord k)) = ordinaryRectangleExitAll p ord k := by
  rw [ordinaryRectangleDenseAll,List.map_flatMap,ordinaryRectangleExitAll]
  exact List.flatMap_congr fun i _ => ordinaryRectangleDense_round_chart p ord k e route i

theorem ordinaryRectangleDense_ranked (u : ExitTransfer.Axis (Fin (ordinaryCollectedDenseWidth p ord k))) (hu : u ∈ ordinaryRectangleDenseAll p ord k e) :
    ordinaryExitAllocation p ord k ((ordinaryDenseCollectedChart p ord k) u.data) < ordinaryExitAllocation p ord k ((ordinaryDenseCollectedChart p ord k) u.port) := by
  apply ordinaryRectangleExitAll_ranked p ord k (ExitTransfer.Axis.reindex (ordinaryDenseCollectedChart p ord k) u)
  rw [← ordinaryRectangleDense_all_chart p ord k e route]
  exact List.mem_map_of_mem hu

theorem ordinaryRectangleDense_ports_nodup :
    ((ordinaryRectangleDenseAll p ord k e).map ExitTransfer.Axis.port).Nodup := by
  have full := ordinaryRectangleExitAll_ports_nodup p ord k
  rw [← ordinaryRectangleDense_all_chart p ord k e route,List.map_map] at full
  change ((ordinaryRectangleDenseAll p ord k e).map ((ordinaryDenseCollectedChart p ord k) ∘ ExitTransfer.Axis.port)).Nodup at full
  rw [← List.map_map] at full
  exact full.of_map (ordinaryDenseCollectedChart p ord k)

theorem ordinaryRectangleDense_xPorts_nodup :
    (ExitTransfer.xPorts (ordinaryRectangleDenseAll p ord k e)).Nodup :=
  (ordinaryRectangleDense_ports_nodup p ord k e route).sublist (ExitTransfer.xPorts_sublist _)

omit route in
private theorem transfer_reindex {A B : Type} [DecidableEq A] [DecidableEq B] (f : A ↪ B)
    (us : List (ExitTransfer.Axis A)) (y : B → Bool) :
    (ExitTransfer.transfer us (y ∘ f)).1 = (ExitTransfer.transfer (us.map (ExitTransfer.Axis.reindex f)) y).1 ∘ f ∧
    (ExitTransfer.transfer us (y ∘ f)).2 = (ExitTransfer.transfer (us.map (ExitTransfer.Axis.reindex f)) y).2 := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons a us ih =>
    simp only [List.map_cons,ExitTransfer.transfer_cons,ih.1,ih.2]
    constructor
    · funext i
      cases hx : a.x
      · simp [ExitTransfer.Axis.pull,ExitTransfer.Axis.reindex,hx]
      · by_cases eq : i = a.data
        · subst i
          simp [ExitTransfer.Axis.pull,ExitTransfer.Axis.reindex,hx]
        · simp [ExitTransfer.Axis.pull,ExitTransfer.Axis.reindex,hx,Function.update_of_ne eq,
            Function.update_of_ne (f.injective.ne eq)]
    · rfl

/-- Dense transfer recovers both the routed ambient bit word and the
absolute sign of the manuscript's correction, for every ambient test word. -/
theorem ordinaryRectangleDense_transfer (y : (OrdinaryEntryAmbient p ord k) → Bool) :
    (ExitTransfer.transfer (ordinaryRectangleDenseAll p ord k e) (y ∘ (ordinaryDenseCollectedChart p ord k))).1 =
      (ExitTransfer.transfer (ordinaryCollectedExitAxes p ord k) y).1 ∘ (ordinaryDenseCollectedChart p ord k) ∧
    (ExitTransfer.transfer (ordinaryRectangleDenseAll p ord k e) (y ∘ (ordinaryDenseCollectedChart p ord k))).2 =
      (ExitTransfer.transfer (ordinaryCollectedExitAxes p ord k) y).2 := by
  have eq := transfer_reindex (ordinaryDenseCollectedChart p ord k) (ordinaryRectangleDenseAll p ord k e) y
  rwa [ordinaryRectangleDense_all_chart p ord k e route,ordinaryRectangleExitAll_transfer] at eq

end
end DepthReduction.Uniform.TerminalMergeReceiver
