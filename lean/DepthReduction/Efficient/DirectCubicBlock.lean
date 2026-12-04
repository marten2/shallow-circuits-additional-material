module

public import DepthReduction.Efficient.CubicPreparation
public import DepthReduction.Efficient.FusedMatchingBlock
public import DepthReduction.Efficient.PivotNumbered

/-! # Forward and inverse one-clock triangular block schedules -/

@[expose] public section
namespace DepthReduction.Efficient.CubicPreparation

open Circuit Circuit.NativeBank GeneralClifford CubicStage Pivots
open Pairing Pairing.Preparation Pairing.PreparationUndo Pairing.RoundLayout

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire)

def graphPart : Program (Raw ss es ambient ⊕ Fin es.length) :=
  GraphPhase.compile (first ss es ambient) (second ss es ambient)

theorem graphPart_clifford : IsClifford (graphPart ss es ambient) := by
  intro l hl g hg i eq
  subst g
  simp only [graphPart, GraphPhase.compile, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact reflection_scatter _ _ List.mem_cons_self _ hg
  · obtain ⟨w, _, h⟩ := List.mem_map.mp hg
    cases h
  · exact reflection_scatter _ _ List.mem_cons_self _ hg
  · obtain ⟨w, _, h⟩ := List.mem_map.mp hg
    cases h
  · exact reflection_scatter _ _ List.mem_cons_self _ hg

/-- Padding a gate layer on a separate register and relabeling its wires
preserves the T-only clock. -/
theorem pad_layer_only_T {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (l : Layer A) (e : A ⊕ B ↪ W) (h : ∀ g ∈ l.gates, ∃ a, g = Gate.T a) :
    ∀ g ∈ ((parallelLayer l (idle : Layer B)).rename e).gates, ∃ w, g = Gate.T w := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  change v ∈ l.gates.map (Gate.rename (Function.Embedding.inl : A ↪ A ⊕ B)) ++ [] at hv
  rw [List.append_nil] at hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  obtain ⟨a,rfl⟩ := h _ hq
  exact ⟨e (.inl a),rfl⟩

theorem rename_layer_only_T {A W : Type} [DecidableEq A] [DecidableEq W]
    (l : Layer A) (e : A ↪ W) (h : ∀ g ∈ l.gates, ∃ a, g = Gate.T a) :
    ∀ g ∈ (l.rename e).gates, ∃ w, g = Gate.T w := by
  intro g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,rfl⟩ := h q hq
  exact ⟨e a,rfl⟩

theorem pad_clifford {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ↪ W) (p : Program A) (h : IsClifford p) :
    IsClifford (p.map (fun l => (parallelLayer l (idle : Layer B)).rename e)) := by
  have padded : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  have shape : (parallel p ([] : Program B)).map (Layer.rename e) =
      p.map (fun l => (parallelLayer l (idle : Layer B)).rename e) := by
    rw [padded, List.map_map]
    rfl
  rw [← shape]
  exact map_clifford _ (clifford_parallel _ _ h (by simp [IsClifford]))

theorem left_clifford {L U V : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V]
    (p : Program (L ⊕ U)) (hp : IsClifford p) : IsClifford (p.map (leftLayer (V := V))) :=
  pad_clifford _ p hp

theorem right_clifford {L U V : Type} [DecidableEq L] [DecidableEq U] [DecidableEq V]
    (p : Program (L ⊕ V)) (hp : IsClifford p) : IsClifford (p.map (rightLayer (U := U))) := by
  have e : p.map (rightLayer (U := U)) = (p.map (leftLayer (V := U))).map
      (Layer.rename swapWork.toEmbedding) := by rw [List.map_map]; rfl
  rw [e]
  exact map_clifford _ (left_clifford p hp)

/-- The same positive-T phase bank runs in both directions because its
clean action is a sign. Only the order of the graph and write changes. -/
def bareClocks (undo : Bool) : NamedClocks (Raw ss es ambient ⊕ Work ss es ambient) 1 :=
  let rows := liftedRows ss es ambient
  let graph := (graphPart ss es ambient).map leftLayer
  let before := (Fast.front rows ++ Fast.before (writePoly rows)).map rightLayer
  let clock := rightLayer (Fast.clock (writePoly rows))
  let after := (Fast.after (writePoly rows) ++ Fast.back rows).map rightLayer
  let graphCliff := left_clifford _ (graphPart_clifford ss es ambient)
  let beforeCliff := right_clifford _ (Fast.write_before_clifford rows)
  let afterCliff := right_clifford _ (Fast.write_after_clifford rows)
  { before := fun _ => if undo then before else graph ++ before
    before_clifford := by
      intro stage
      split
      · exact beforeCliff
      · exact clifford_append graphCliff beforeCliff
    clock := fun _ => clock
    clock_only_T := fun _ => rename_layer_only_T _ _
      (pad_layer_only_T _ _ (Fast.clock_only_T (writePoly rows)))
    after := if undo then after ++ graph else after
    after_clifford := by
      split
      · exact clifford_append afterCliff graphCliff
      · exact afterCliff }

/-- The clean inverse: redo the triangular write, then undo the graph sign. -/
def unprogram : Program (Raw ss es ambient ⊕ Work ss es ambient) :=
  onSharedDataReverse (graphPart ss es ambient) (Fast.write (liftedRows ss es ambient))

theorem bare_forward_schedule : (bareClocks ss es ambient false).program = program ss es ambient := by
  rw [program, shared_map, Fast.write_split]
  simp [NamedClocks.program, bareClocks, graphPart, List.map_append, List.append_assoc]

theorem bare_reverse_schedule : (bareClocks ss es ambient true).program = unprogram ss es ambient := by
  rw [unprogram, shared_reverse_map, Fast.write_split]
  simp [NamedClocks.program, bareClocks, List.map_append, List.append_assoc]

private theorem triangular_involution {A B : Type} [DecidableEq B]
    (f : (A → Bool) → B → Bool) (bs : List B) : Function.Involutive (CoherentWrite.move f bs) := by
  intro x
  funext q
  rcases q with q|q
  · rfl
  · simp [CoherentWrite.move, Function.comp_def]

private theorem graph_square (u v : Fin es.length → Raw ss es ambient) (x : Raw ss es ambient → Bool) :
    GraphPhase.phase u v x * GraphPhase.phase u v x = 1 := by
  rw [GraphPhase.phase, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases (x (v i) && x (u i)) <;> simp [Slots.phase]

theorem unprogram_undo_clean (ψ : Ket (Raw ss es ambient)) :
    run (unprogram ss es ambient) (run (program ss es ambient) (cleanInput ψ)) = cleanInput ψ := by
  let u := first ss es ambient
  let v := second ss es ambient
  let rows := liftedRows ss es ambient
  let g := fun (φ : Ket (Raw ss es ambient)) x => GraphPhase.phase u v x * φ x
  let m := CoherentWrite.move (CoherentWrite.values rows) CoherentWrite.controls
  let write := fun (φ : Ket (Raw ss es ambient)) => φ ∘ m
  have hf : ∀ φ, run (GraphPhase.compile u v) (cleanInput φ) = cleanInput (g φ) := GraphPhase.exact_action u v
  have hm : ∀ φ, run (Fast.write rows) (cleanInput φ) = cleanInput (write φ) :=
    Fast.write_exact rows (row_degree ss es ambient)
  change run (onSharedDataReverse (GraphPhase.compile u v) (Fast.write rows))
    (run (onSharedData (GraphPhase.compile u v) (Fast.write rows)) (cleanInput ψ)) = cleanInput ψ
  rw [onSharedData_exact _ _ _ _ hf hm, onSharedDataReverse_exact _ _ _ _ hf hm]
  apply congrArg cleanInput
  funext x
  change GraphPhase.phase u v x * (GraphPhase.phase u v (m (m x)) * ψ (m (m x))) = ψ x
  have undo : m (m x) = x := triangular_involution _ _ x
  rw [undo, ← mul_assoc, graph_square ss es ambient, one_mul]

section Slots

variable {L S U : Type} [DecidableEq L] [DecidableEq S] [DecidableEq U]
variable [Fintype L] [Fintype S] [Fintype U]

theorem slot_reflections (src : S → L) : reflectionProgram (Preparation.slotProgram src) :=
  reflection_append (reflection_append (reflection_parallel reflection_uniform reflection_nil)
    (reflection_scatter _)) reflection_uniform

theorem reflection_clifford {V : Type} [DecidableEq V] {p : Program V} (hp : reflectionProgram p) :
    IsClifford p := by
  intro l hl g hg i eq
  subst g
  exact hp l hl (.T i) hg

theorem reverse_reflection {V : Type} [DecidableEq V] {p : Program V}
    (hp : reflectionProgram p) : reflectionProgram (PreparationUndo.reverse p) := by
  intro l hl g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact hp r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg)

def slotsAfter (src : S → L) : Program ((L ⊕ S) ⊕ U) := parallel (Preparation.slotProgram src) []

def slotsBefore (src : S → L) : Program ((L ⊕ S) ⊕ U) :=
  parallel (PreparationUndo.reverse (Preparation.slotProgram src)) []

omit [Fintype U] in
theorem slots_after_clifford (src : S → L) : IsClifford (slotsAfter (U := U) src) :=
  reflection_clifford (reflection_parallel (slot_reflections src) reflection_nil)

omit [Fintype U] in
theorem slots_before_clifford (src : S → L) : IsClifford (slotsBefore (U := U) src) :=
  reflection_clifford (reflection_parallel (reverse_reflection (slot_reflections src)) reflection_nil)

omit [Fintype L] [Fintype S] [Fintype U] in
theorem slot_map_clifford (p : Program (L ⊕ U)) (hp : IsClifford p) :
    IsClifford (p.map (slotLayer (S := S))) := pad_clifford _ p hp

def slotClocks (undo : Bool) (src : S → L) (c : NamedClocks (L ⊕ U) 1) :
    NamedClocks ((L ⊕ S) ⊕ U) 1 where
  before i := (if undo then slotsBefore src else []) ++ (c.before i).map slotLayer
  before_clifford i := clifford_append (by split; exact slots_before_clifford src; simp [IsClifford])
    (slot_map_clifford _ (c.before_clifford i))
  clock i := slotLayer (c.clock i)
  clock_only_T i := pad_layer_only_T _ _ (c.clock_only_T i)
  after := c.after.map slotLayer ++ (if undo then [] else slotsAfter src)
  after_clifford := clifford_append (slot_map_clifford _ c.after_clifford)
    (by
      split
      · simp [IsClifford]
      · exact slots_after_clifford src)

private theorem named_one_program {V : Type} [DecidableEq V] (c : NamedClocks V 1) :
    c.program = c.before 0 ++ [c.clock 0] ++ c.after := by simp [NamedClocks.program]

omit [Fintype U] in
theorem slot_clocks_forward (src : S → L) (c : NamedClocks (L ⊕ U) 1) :
    (slotClocks false src c).program = Preparation.withSlots c.program src := by
  rw [named_one_program, slots_map, named_one_program]
  simp [slotClocks, slotsAfter, List.map_append, List.append_assoc]

omit [Fintype U] in
theorem slot_clocks_reverse (src : S → L) (c : NamedClocks (L ⊕ U) 1) :
    (slotClocks true src c).program = PreparationUndo.withUnslots c.program src := by
  rw [named_one_program, unslots_map, named_one_program]
  simp [slotClocks, slotsBefore, List.map_append, List.append_assoc]

omit [Fintype L] [DecidableEq L] [DecidableEq S] [DecidableEq U] in
private theorem exchange_clean
    (ψ : Ket L) : relabel (Preparation.exchange (B := S) (T := U))
      (tensor (cleanInput (A := U) ψ) (basis fun _ => false)) =
      cleanInput (A := U) (cleanInput (A := S) ψ) := by
  rw [← clean_tensor (A := S)]
  funext x
  change (if ∀ s : S, x (.inl (.inr s)) = false then
    (if ∀ w : U, x (.inr w) = false then ψ (fun a => x (.inl (.inl a))) else 0) else 0) =
      if ∀ w : U, x (.inr w) = false then
        (if ∀ s : S, x (.inl (.inr s)) = false then ψ (fun a => x (.inl (.inl a))) else 0) else 0
  by_cases h : ∀ w : U, x (.inr w) = false <;> by_cases k : ∀ v : S, x (.inl (.inr v)) = false <;>
    simp [h,k]

theorem slotted_cancels_clean (p p' : Program (L ⊕ U)) (src : S → L) (ψ : Ket L)
    (h : run p' (run p (cleanInput (A := U) ψ)) = cleanInput ψ) :
    run (PreparationUndo.withUnslots p' src)
      (run (Preparation.withSlots p src) (cleanInput (A := U) (cleanInput (A := S) ψ))) =
      cleanInput (A := U) (cleanInput (A := S) ψ) := by
  have inverseSlots := parallel_undo (reverse_undo (Preparation.slotProgram src) (slot_reflections src))
    (idle_undo (A := U))
  rw [Preparation.withSlots, PreparationUndo.withUnslots, run_append, run_append, inverseSlots,
    ← exchange_clean, rename_run, parallel_run, run_nil, rename_run, parallel_run, run_nil, h]

end Slots

open SiteCompiler

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev SlottedWire := (PaperRaw cut ls rs ⊕ Port cut ls rs) ⊕
  Work (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs)

def slottedClocks (undo : Bool) : NamedClocks (SlottedWire cut ls rs) 1 :=
  slotClocks undo (fun b : Port cut ls rs => b.1)
    (bareClocks (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs) undo)

theorem slotted_clock_forward : (slottedClocks cut ls rs false).program = slotted cut ls rs := by
  rw [slottedClocks, slot_clocks_forward, bare_forward_schedule, slotted]

theorem slotted_clock_reverse : (slottedClocks cut ls rs true).program =
    PreparationUndo.withUnslots (unprogram (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs))
      (fun p : Port cut ls rs => p.1) := by
  rw [slottedClocks, slot_clocks_reverse, bare_reverse_schedule]

theorem slotted_clock_undo_clean (ψ : Ket (PaperRaw cut ls rs)) :
    run (slottedClocks cut ls rs true).program
      (run (slottedClocks cut ls rs false).program (cleanInput (cleanInput ψ))) =
      cleanInput (cleanInput ψ) := by
  rw [slotted_clock_reverse, slotted_clock_forward, slotted]
  exact slotted_cancels_clean _ _ _ ψ (unprogram_undo_clean _ _ _ ψ)

end
end DepthReduction.Efficient.CubicPreparation
