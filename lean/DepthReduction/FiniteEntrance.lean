module

public import DepthReduction.RoundComposition
public import DepthReduction.RoundEntrance

/-! # Finite entrance circuit for a generated pairing round

Each extracted coordinate is the old active wire carrying the literal. Earlier
spectators stay in the old register. Only the extracted probes are private to
an occurrence.
-/

@[expose] public section

namespace DepthReduction.Paper.Composition.RoundState
open Circuit Bank Pairing Pairing.RoundLayout OccurrenceGraph

noncomputable section

variable (s : RoundState)

/-- An occurring literal has a canonical name in the old finite register. -/
def activeAxis (a : Axis s.chain.banks) : s.chain.Register :=
  ⟨axisData s.chain.banks a,
    s.chain.mem_wires (hp := List.get_mem _ a.1.1) (ht := List.get_mem _ a.1.2) (List.get_mem _ a.2)⟩

def entranceData (a : Axis s.chain.banks) : s.old.Wire := .inl (s.activeAxis a)

theorem entranceData_eq (a b : Axis s.chain.banks) :
    s.entranceData a = s.entranceData b ↔ axisData s.chain.banks a = axisData s.chain.banks b := by
  change Sum.inl (s.activeAxis a) = Sum.inl (s.activeAxis b) ↔ _
  simp only [Sum.inl.injEq,Subtype.ext_iff]
  rfl

/-- All extractions in the paper's order followed by all input-half Bell gates. -/
def entrance : Program (s.old.sum s.fresh).Wire :=
  RoundEntrance.Placed.initial s.chain.banks s.chain.cut s.entranceData

def chronologicalEntrance : Program (s.old.sum s.fresh).Wire :=
  RoundEntrance.Placed.chronological s.chain.banks s.chain.cut s.entranceData

theorem entrance_exact (ψ : Ket (s.old.sum s.fresh).Wire) :
    run s.entrance ψ = run s.chronologicalEntrance ψ :=
  RoundEntrance.Placed.gather_exact s.chain.banks s.chain.cut s.entranceData ψ

/-- Previously retained spectators are absent from every entrance gate. -/
theorem entrance_avoids (spectator : s.spectators.Wire) {l : Layer (s.old.sum s.fresh).Wire}
    (hl : l ∈ s.entrance) {g : Gate (s.old.sum s.fresh).Wire} (hg : g ∈ l.gates) :
    Sum.inl (Sum.inr spectator : s.old.Wire) ∉ g.support := by
  intro hw
  obtain ⟨a,eq⟩ := RoundEntrance.Placed.old_support s.chain.banks s.chain.cut s.entranceData hl hg hw
  cases eq

theorem entrance_clifford : CliffordProgram s.entrance := by
  have h : GeneralClifford.IsClifford s.entrance := RoundEntrance.Placed.initial_clifford s.chain.banks s.chain.cut s.entranceData
  intro l hl g hg
  cases g with
  | T i => exact False.elim (h l hl (.T i) hg i rfl)
  | _ => rfl

end
end DepthReduction.Paper.Composition.RoundState
