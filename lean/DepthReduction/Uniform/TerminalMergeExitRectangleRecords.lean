module

public import DepthReduction.Uniform.TerminalMergeExitRectangleDense
public import DepthReduction.Uniform.TerminalMergeRuntimeGlobalExitAxis

/-! # The complete dense correction list agrees with the indexed source bytes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript Merge TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def rectangleAxisCode {n : ℕ} (a : ExitTransfer.Axis (Fin n)) : ExitAxisCode :=
  ⟨a.x,a.port.val,a.data.val⟩

theorem ordinaryRectangleLocal_codes {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (r : ℕ) :
    (ordinaryRectangleLocalAxes p ord r).map rectangleAxisCode = RuntimeExitAxis.codes p ord r := by
  unfold ordinaryRectangleLocalAxes RuntimeExitAxis.codes
  rw [List.map_map]
  rfl

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)

theorem ordinaryRectangleDense_codes
    (e : (i : Fin k) → Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state) ↪ Fin (ordinaryCollectedDenseWidth p ord k))
    (address : ∀ (i : Fin k) (v : Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state)), RuntimeAddress.portValue p ord k i.val v.val = (e i v).val)
    (i : Fin k) :
    (ordinaryRectangleDenseAxes p ord k e i).map rectangleAxisCode = GlobalExitAxis.ordinaryRows p ord k i.val := by
  unfold GlobalExitAxis.ordinaryRows ordinaryRectangleDenseAxes
  rw [← ordinaryRectangleLocal_codes,List.map_map,List.map_map]
  apply List.map_congr_left
  intro u _
  change (⟨u.x,(e i u.port).val,(e i u.data).val⟩ : ExitAxisCode) =
    ⟨u.x,RuntimeAddress.portValue p ord k i.val u.port.val,RuntimeAddress.portValue p ord k i.val u.data.val⟩
  rw [address,address]

/-- Every controller record names one typed axis on the dense output. Both
the numerical addresses and the common-ambient placement use the checked
source transducers. -/
theorem ordinaryRectangleDense_records_of_fits (C E j : ℕ)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length) (Input.ofList (encode p).bits))
    (valid : k ≤ j+1) :
    ∃ dense : List (ExitTransfer.Axis (Fin (ordinaryCollectedDenseWidth p ord k))),
      dense.map rectangleAxisCode = RuntimeExit.blocks (GlobalExitAxis.ordinaryRows p ord k) k ∧
      dense.map (ExitTransfer.Axis.reindex (ordinaryDenseCollectedChart p ord k)) = ordinaryRectangleExitAll p ord k ∧
      (dense.map ExitTransfer.Axis.port).Nodup ∧ ∀ u ∈ dense,
        ordinaryExitAllocation p ord k ((ordinaryDenseCollectedChart p ord k) u.data) < ordinaryExitAllocation p ord k ((ordinaryDenseCollectedChart p ord k) u.port) := by
  choose e embedding addr using GlobalExitAxis.ordinaryPortValue_placement_of_fits C E j p ord fits k valid
  have placement (i : Fin k) (w : Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state)) : (ordinaryDenseCollectedChart p ord k) (e i w) = (fun i : Fin k => collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) i w :=
    DFunLike.congr_fun (embedding i) w
  refine ⟨ordinaryRectangleDenseAll p ord k e,?_,ordinaryRectangleDense_all_chart p ord k e placement,
    ordinaryRectangleDense_ports_nodup p ord k e placement,ordinaryRectangleDense_ranked p ord k e placement⟩
  rw [RuntimeExit.blocks_eq_reverse_range,← List.map_coe_finRange_eq_range,← List.map_reverse,
    List.flatMap_map,ordinaryRectangleDenseAll,List.map_flatMap]
  exact List.flatMap_congr fun i _ => ordinaryRectangleDense_codes p ord k e addr i

end
end DepthReduction.Uniform.TerminalMergeReceiver
