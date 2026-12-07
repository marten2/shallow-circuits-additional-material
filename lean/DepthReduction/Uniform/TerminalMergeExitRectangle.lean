module

public import DepthReduction.Uniform.TerminalMergeExitSignature
public import DepthReduction.Uniform.TerminalMergeExtractionOrder

/-! # Source rectangle order for the selected exit corrections -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair ExtractionClifford Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes
local instance (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire := Merge.decRes s.chain

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)
local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "frame" => fun i : Fin k => collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)

/-- The selected receiver and the collected placement applied in one embedding. -/
def ordinaryRectangleFrame (i : Fin k) : Wl (ops i).state.chain (ops i).state.spectators.Wire ↪ ambient :=
  let σ := (resourceRelabel (ordinaryRoundOriginStep p ord i.val).permutation).symm
  (Equiv.sumCongr (Equiv.refl _) σ).toEmbedding.trans (frame i)

def ordinaryRectangleExitAxes (i : Fin k) : List (ExitTransfer.Axis ambient) :=
  ((List.finRange _).flatMap (extractionSiteAxes (ops i).state.chain (ops i).state.spectators.Wire)).map
    (ExitTransfer.placeAxis (ordinaryRectangleFrame p ord k i))

private theorem placed_reverse_eq (i : Fin k) : ordinaryPlacedExitAxes p ord k i =
    (mergeAxes (ops i).state.chain (ops i).state.spectators.Wire).reverse.map
      (ExitTransfer.placeAxis (ordinaryRectangleFrame p ord k i)) := by
  change (((mergeAxes _ _).map (selectPort _)).reverse.map (ExitTransfer.placeAxis _)) = _
  rw [← List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro u _
  rfl

theorem ordinaryRectangleExitAxes_perm (i : Fin k) :
    (ordinaryRectangleExitAxes p ord k i).Perm (ordinaryPlacedExitAxes p ord k i) := by
  rw [placed_reverse_eq]
  exact (extractionSiteAxes_perm _ (ops i).hadamard _).map _

theorem ordinaryRectangleExitAxes_run (i : Fin k) (ψ : Ket ambient) :
    run (ExitTransfer.program (ordinaryRectangleExitAxes p ord k i)) ψ =
      run (ExitTransfer.program (ordinaryPlacedExitAxes p ord k i)) ψ := by
  rw [ordinaryRectangleExitAxes,placed_reverse_eq,ExitTransfer.placedInteractions,ExitTransfer.placedInteractions]
  exact renameRun_congr _ _ _ (extractionSiteAxes_action _ (ops i).hadamard _) ψ

def ordinaryRectangleExitAll : List (ExitTransfer.Axis ambient) :=
  (ordinaryExitChronology k).flatMap (ordinaryRectangleExitAxes p ord k)

theorem ordinaryRectangleExitAll_perm :
    (ordinaryRectangleExitAll p ord k).Perm (ordinaryCollectedExitAxes p ord k) :=
  (List.Perm.refl _).flatMap (fun i _ => ordinaryRectangleExitAxes_perm p ord k i)

theorem ordinaryRectangleExitAll_ranked (u : ExitTransfer.Axis ambient) (mem : u ∈ ordinaryRectangleExitAll p ord k) :
    ordinaryExitAllocation p ord k u.data < ordinaryExitAllocation p ord k u.port :=
  ordinaryCollectedExitAxes_ranked p ord k u ((ordinaryRectangleExitAll_perm p ord k).mem_iff.mp mem)

theorem ordinaryRectangleExitAll_ports_nodup :
    ((ordinaryRectangleExitAll p ord k).map ExitTransfer.Axis.port).Nodup :=
  ((ordinaryRectangleExitAll_perm p ord k).map ExitTransfer.Axis.port).nodup_iff.mpr (ordinaryCollectedExitAxes_ports_nodup p ord k)

theorem ordinaryRectangleExitAll_xPorts_nodup :
    (ExitTransfer.xPorts (ordinaryRectangleExitAll p ord k)).Nodup :=
  (ordinaryRectangleExitAll_ports_nodup p ord k).sublist (ExitTransfer.xPorts_sublist _)

private theorem program_append {W : Type} [DecidableEq W] (a b : List (ExitTransfer.Axis W)) :
    ExitTransfer.program (a++b) = ExitTransfer.program a ++ ExitTransfer.program b := by
  simp [ExitTransfer.program,List.flatMap_append,serial]

theorem ordinaryRectangleExitAll_run (ψ : Ket ambient) :
    run (ExitTransfer.program (ordinaryRectangleExitAll p ord k)) ψ =
      run (ExitTransfer.program (ordinaryCollectedExitAxes p ord k)) ψ := by
  suffices ∀ (ls : List (Fin k)) (ξ : Ket ambient),
      run (ExitTransfer.program (ls.flatMap (ordinaryRectangleExitAxes p ord k))) ξ =
      run (ExitTransfer.program (ls.flatMap (ordinaryPlacedExitAxes p ord k))) ξ from this _ _
  intro ls
  induction ls with
  | nil => exact fun _ => rfl
  | cons i ls ih =>
    intro ξ
    simp only [List.flatMap_cons,program_append,run_append]
    rw [ih,ordinaryRectangleExitAxes_run]

private theorem transfer_of_run {W : Type} [DecidableEq W] (a b : List (ExitTransfer.Axis W))
    (eq : ∀ ψ, run (ExitTransfer.program a) ψ = run (ExitTransfer.program b) ψ) (y : W → Bool) :
    ExitTransfer.transfer a y = ExitTransfer.transfer b y := by
  classical
  have coeff (ψ : Ket W) := congrFun (eq ψ) y
  simp only [ExitTransfer.run_transfer] at coeff
  have sign := coeff (fun _ => 1)
  simp only [mul_one] at sign
  apply Prod.ext
  · by_contra diff
    have test := coeff (fun x => if x = (ExitTransfer.transfer a y).1 then 1 else 0)
    simp [Ne.symm diff] at test
    cases h : (ExitTransfer.transfer a y).2 <;> simp [h,Slots.phase] at test
  · cases h : (ExitTransfer.transfer a y).2 <;> cases t : (ExitTransfer.transfer b y).2 <;>
      simp_all [Slots.phase] <;> norm_num at sign

/-- Equality of the binary coordinate and its absolute phase for the whole rectangle stream. -/
theorem ordinaryRectangleExitAll_transfer (y : ambient → Bool) :
    ExitTransfer.transfer (ordinaryRectangleExitAll p ord k) y =
      ExitTransfer.transfer (ordinaryCollectedExitAxes p ord k) y :=
  transfer_of_run _ _ (ordinaryRectangleExitAll_run p ord k) y

end
end DepthReduction.Uniform.TerminalMergeReceiver
