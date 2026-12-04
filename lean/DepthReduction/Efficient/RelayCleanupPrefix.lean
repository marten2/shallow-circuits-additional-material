module

public import DepthReduction.Efficient.RelayExitSchedule
public import DepthReduction.Efficient.RelayRailTree

/-! # A factory prefix suitable for interleaved relay retirement -/

@[expose] public section
namespace DepthReduction.Efficient.Relay.ExitPrefill

open Circuit

noncomputable section

structure CleanupPrefix {W : Type} [DecidableEq W] (p : Program W) where
  selected : Finset W
  first : Layer W
  second : Layer W
  third : Layer W
  rest : Program W
  tape : p = first :: second :: third :: rest
  phase : ∀ g ∈ first.gates, ∃ i ∈ selected, g = .T i
  safe : ∀ g ∈ second.gates, RailDelay.CanDelay selected g
  separate : ∀ g ∈ third.gates, Disjoint g.support selected

namespace CleanupPrefix

variable {W V : Type} [DecidableEq W] [DecidableEq V]

def supportOf (l : Layer W) : Finset W := l.gates.foldr (fun g s => g.support ∪ s) ∅

theorem mem_supportOf (l : Layer W) (q : W) :
    q ∈ supportOf l ↔ ∃ g ∈ l.gates, q ∈ g.support := by
  unfold supportOf
  induction l.gates with
  | nil => simp
  | cons g gs ih => simp [ih, or_and_right, exists_or]

/-- Use the first three clocks of the actual tape. Only its first T wires
need to defer the relay's retirement CNOTs. -/
def ofClocks (p : Program W) (long : 3 ≤ depth p)
    (phase : ∀ g ∈ (p.headD idle).gates, ∃ i, g = .T i)
    (safe : ∀ g ∈ (p.headD idle).gates, ∀ q, Gate.H q ∈ ((p.drop 1).headD idle).gates → q ∉ g.support)
    (sep : ∀ g ∈ (p.headD idle).gates, ∀ h ∈ ((p.drop 2).headD idle).gates,
      Disjoint g.support h.support) : CleanupPrefix p where
  selected := supportOf (p.headD idle)
  first := p.headD idle
  second := (p.drop 1).headD idle
  third := (p.drop 2).headD idle
  rest := p.drop 3
  tape := by
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p⟩⟩⟩ <;> first | rfl | simp [depth] at long
  phase g hg := by
    obtain ⟨q, rfl⟩ := phase g hg
    exact ⟨q, (mem_supportOf _ _).2 ⟨.T q, hg, by simp [Gate.support]⟩, rfl⟩
  safe g hg := by
    cases g <;> try trivial
    intro hq
    obtain ⟨g, h, hs⟩ := (mem_supportOf _ _).1 hq
    exact safe g h _ hg hs
  separate g hg := by
    refine Finset.disjoint_left.mpr fun q hq hsel => ?_
    obtain ⟨f, hf, hit⟩ := (mem_supportOf _ _).1 hsel
    exact Finset.disjoint_left.mp (sep f hf g hg) hit hq

def ofExitClocks {p : Program W} (c : Factory.Schedule.TreeClock.ExitClocks p)
    (long : 3 ≤ depth p) : CleanupPrefix p :=
  ofClocks p long c.firstT c.secondHClear c.thirdClear

def rename {p : Program W} (c : CleanupPrefix p) (e : W ↪ V) :
    CleanupPrefix (p.map (Layer.rename e)) where
  selected := c.selected.map e
  first := c.first.rename e
  second := c.second.rename e
  third := c.third.rename e
  rest := c.rest.map (Layer.rename e)
  tape := congrArg (List.map (Layer.rename e)) c.tape
  phase g hg := by
    change g ∈ c.first.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q, hq, rfl⟩ := c.phase f hf
    exact ⟨e q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩
  safe g hg := by
    change g ∈ c.second.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    have h := c.safe f hf
    cases f <;> simp_all [RailDelay.CanDelay, Gate.rename]
  separate g hg := by
    change g ∈ c.third.gates.map (Gate.rename e) at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [Gate.support_rename] using c.separate f hf

def extendLeft {L : Type} [DecidableEq L] {p : Program W} (c : CleanupPrefix p) :
    CleanupPrefix (parallel ([] : Program L) p) := by
  have h : parallel ([] : Program L) p = p.map (Layer.rename Function.Embedding.inr) := by
    simp [parallel, parallelLayer, idle, Layer.rename]
  exact h ▸ c.rename Function.Embedding.inr

def extendRight {R : Type} [DecidableEq R] {p : Program W} (c : CleanupPrefix p) :
    CleanupPrefix (parallel p ([] : Program R)) := by
  have padded (q : Program W) : parallel q ([] : Program R) = q.map (parallelLayer · idle) := by
    cases q <;> rfl
  have h : parallel p ([] : Program R) = p.map (Layer.rename Function.Embedding.inl) := by
    rw [padded]
    apply List.map_congr_left
    intro l _
    cases l
    simp [parallelLayer, idle, Layer.rename]
  exact h ▸ c.rename Function.Embedding.inl

theorem rest_depth {p : Program W} (c : CleanupPrefix p) : depth c.rest + 3 = depth p := by
  exact (congrArg depth c.tape).symm

end CleanupPrefix
end
end DepthReduction.Efficient.Relay.ExitPrefill
