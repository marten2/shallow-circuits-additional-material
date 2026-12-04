module

public import DepthReduction.BlockPreparation
public import DepthReduction.Efficient.FastCubicStage

/-! # Faster native preparation of the pairing block

The default matching graph is followed by a quadratic write with one T
clock. The original preparation specification and Fourier slot copy
apply to this circuit on arbitrary input amplitudes.
-/

@[expose] public section

namespace DepthReduction.Efficient.CubicPreparation

open Circuit Pairing Pairing.Preparation Pairing.Shear

set_option synthInstance.maxSize 2048

variable (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire)

abbrev Work :=
  Fin es.length ⊕ CubicStage.Fast.WriteWork (liftedRows ss es ambient)

noncomputable def program : Program (Raw ss es ambient ⊕ Work ss es ambient) :=
  onSharedData (GraphPhase.compile (first ss es ambient) (second ss es ambient))
    (CubicStage.Fast.write (liftedRows ss es ambient))

theorem exact_action (ψ : Ket (Raw ss es ambient)) :
    run (program ss es ambient) (cleanInput ψ) = cleanInput (fun x =>
      GraphPhase.phase (first ss es ambient) (second ss es ambient) (moved ss es ambient x) *
        ψ (moved ss es ambient x)) := by
  rw [program, onSharedData_exact _ _ _ _ (GraphPhase.exact_action _ _)
    (CubicStage.Fast.write_exact _ (row_degree ss es ambient))]
  have old := Pairing.Preparation.exact_action ss es ambient ψ
  rw [Pairing.Preparation.program, onSharedData_exact _ _ _ _ (GraphPhase.exact_action _ _)
    (CoherentWrite.write_exact _)] at old
  apply congrArg cleanInput
  funext x
  have e := congrFun old (Sum.elim x (fun _ => false))
  simpa [cleanInput, Function.comp_def] using e

theorem depth_bound : depth (program ss es ambient) = 16 := by
  rw [program, onSharedData_depth, (GraphPhase.resources ..).2.1, CubicStage.Fast.write_depth]

theorem width_bound :
    Fintype.card (Raw ss es ambient ⊕ Work ss es ambient) ≤
      ambient.card + 3 * es.length + ss.length + 198 * (ss.map fun sw => sw.difference.length).sum := by
  have hextra : Fintype.card (Extra ss es ambient) ≤ 2 * es.length + ambient.card := by
    rw [Fintype.card_coe]
    apply (Finset.card_le_card (Finset.sdiff_subset :
      extraNames ss es ambient ⊆ PreparationGraph.names es ∪ ambient)).trans
    apply (Finset.card_union_le ..).trans
    apply Nat.add_le_add_right
    apply (List.toFinset_card_le _).trans
    exact (Bank.flatten_bound es (fun e => [e.1,e.2]) 2 (by simp)).trans_eq (Nat.mul_comm ..)
  have work := CubicStage.Fast.write_width (liftedRows ss es ambient)
  have count := site_count ss
  rw [edge_count] at count
  simp only [liftedRows,List.length_map] at work
  have data := data_width ss
  simp only [Fintype.card_sum] at work
  simp only [Raw, ReadWire, Work, Fintype.card_sum, Fintype.card_fin]
  omega

section Schedule

open CubicStage GeneralClifford

private theorem graph_clifford {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (u v : B → A) : IsClifford (GraphPhase.compile u v) := by
  intro l hl g hg i
  simp only [GraphPhase.compile, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact scatter_clifford (some ∘ v) (Scatter.layer (some ∘ v)) (List.mem_cons_self ..) g hg i
  · exact boundary_clifford CoherentWrite.controls.reverse
      (List.nodup_reverse.mpr (Finset.nodup_toList Finset.univ)) _ (List.mem_cons_self ..) g hg i
  · exact scatter_clifford (some ∘ u) (Scatter.layer (some ∘ u)) (List.mem_cons_self ..) g hg i
  · exact boundary_clifford CoherentWrite.controls
      (Finset.nodup_toList Finset.univ) _ (List.mem_cons_self ..) g hg i
  · exact scatter_clifford (some ∘ v) (Scatter.layer (some ∘ v)) (List.mem_cons_self ..) g hg i

private theorem pad_as_map {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : Program (A ⊕ B)) :
    appendWork (B := C) p = p.map (fun l =>
      (parallelLayer l idle).rename (Equiv.sumAssoc _ _ _).toEmbedding) := by
  have h : parallel p ([] : Program C) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [appendWork, h, List.map_map]
  rfl

private theorem pad_clifford {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : Program (A ⊕ B)) (h : IsClifford p) : IsClifford (appendWork (B := C) p) :=
  map_clifford _ (clifford_parallel _ _ h (by simp [IsClifford]))

theorem one_t_clock :
    ∃ (before : Program (Raw ss es ambient ⊕ Work ss es ambient))
      (clock : Layer (Raw ss es ambient ⊕ Work ss es ambient))
      (after : Program (Raw ss es ambient ⊕ Work ss es ambient)),
      program ss es ambient = before ++ [clock] ++ after ∧
        IsClifford before ∧ IsClifford after ∧ ∀ g ∈ clock.gates, ∃ i, g = .T i := by
  let rows := liftedRows ss es ambient
  let gd := GraphPhase.compile (first ss es ambient) (second ss es ambient)
  let pre := Fast.front rows ++ Fast.before (writePoly rows)
  let post := Fast.after (writePoly rows) ++ Fast.back rows
  let t := Fast.clock (writePoly rows)
  let clock : Layer (Raw ss es ambient ⊕ Work ss es ambient) :=
    ((parallelLayer t (idle : Layer (Fin es.length))).rename (Equiv.sumAssoc _ _ _).toEmbedding).rename
      swapWork.toEmbedding
  refine ⟨appendWork gd ++ (appendWork pre).map (Layer.rename swapWork.toEmbedding),
    clock, (appendWork post).map (Layer.rename swapWork.toEmbedding), ?_, ?_, ?_, ?_⟩
  · change onSharedData gd (Fast.write rows) = _
    rw [onSharedData, Fast.write_split]
    simp [pre, post, t, clock, pad_as_map, List.map_append, List.append_assoc]
  · exact clifford_append (pad_clifford _ (graph_clifford _ _))
      (map_clifford _ (pad_clifford _ (Fast.write_before_clifford rows)))
  · exact map_clifford _ (pad_clifford _ (Fast.write_after_clifford rows))
  · intro g hg
    simp only [clock, Layer.rename, parallelLayer, idle, List.map_nil, List.append_nil] at hg
    obtain ⟨g₁, h₁, rfl⟩ := List.mem_map.mp hg
    obtain ⟨g₂, h₂, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨g₃, h₃, rfl⟩ := List.mem_map.mp h₂
    obtain ⟨i, rfl⟩ := Fast.clock_only_T _ g₃ h₃
    exact ⟨_, rfl⟩

end Schedule

open SiteCompiler

noncomputable def slotted [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  withSlots (program (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs))
    (fun b : Port cut ls rs => b.1)

theorem slotted_depth [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    depth (slotted cut ls rs) = 19 := by
  rw [slotted, withSlots_depth, depth_bound]

theorem slotted_exact [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (ψ : Ket (PaperRaw cut ls rs)) :
    let st := blockSwitches cut ls rs
    let defEdges := defaultEdges cut ls rs
    let src := fun b : Port cut ls rs => b.1
    run (slotted cut ls rs) (cleanInput (cleanInput ψ)) =
      cleanInput (encoded src (fun x => GraphPhase.phase (first st defEdges (readouts cut ls rs))
        (second st defEdges (readouts cut ls rs)) (moved st defEdges (readouts cut ls rs) x) *
        ψ (moved st defEdges (readouts cut ls rs) x))) :=
  withSlots_exact _ _ _ (exact_action _ _ _) ψ

end DepthReduction.Efficient.CubicPreparation
