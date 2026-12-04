module

public import DepthReduction.Efficient.ProbeSixPhysicalColumns
public import DepthReduction.Efficient.ProbeSixPhysicalWrites
public import DepthReduction.SignSitePorts

/-! # Initial write and Bell input support of the physical six-qubit resource -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Circuit NativeBank Paper.Composition CubicPreparation
open Pairing RoundLayout RoundWriteClocks RoundEntrance.Placed
open OccurrenceGraph (Site term)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- Every physical target of the initial private and terminal Fourier
clock starts at zero in the completed factory state. -/
theorem physical_resource_initial_blank {q : s.fresh.Wire} (initial : q ∈ targets P D startBit)
    (x : (ResourceRegister s (physicalExtra s)).Wire → Bool) (nz : physicalResource s x ≠ 0) :
    x (oldResourceOnPhysical s q) = false := by
  have start := (mem_targets P D startBit q).mp initial
  rcases q with w|q
  · exact direct_resource_initial_blank P D w start (x ∘ physicalFactoryLayout s) nz
  · cases start

/-- Each occupied column keeps its sampled input bit on every named wire
outside the Bell readout graph and its Fourier slots. -/
theorem resource_tuple_fixed_name (t : SignTuples P) (w : RoundLayout.Named P D)
    (outside : ¬ Preparation.Adaptive.readWire w.val)
    (x : (ResourceRegister s (physicalExtra s)).Wire → Bool) (nz : resourceTuple s t x ≠ 0) :
    x (oldResourceOnPhysical s (.inl w)) = sampleWord P D (tupleSamples P t) (.inl w) := by
  let sample := sampleWord P D (tupleSamples P t)
  let input := liftFactoryState P D (Placement.reflectedState P D
    (tensor (basis sample) (basis fun _ => false)))
  exact direct_route_and_cubic_preserve P D w outside (sample (.inl w)) input
    (lifted_reflected_basis_bit P D sample (.inl w)) (x ∘ physicalFactoryLayout s) nz

/-- Blankness of the initial Fourier targets holds separately for every
occupied Choi column. -/
theorem resource_tuple_initial_target_blank (t : SignTuples P) {q : s.fresh.Wire}
    (initial : q ∈ targets P D startBit) (x : (ResourceRegister s (physicalExtra s)).Wire → Bool)
    (nz : resourceTuple s t x ≠ 0) : x (oldResourceOnPhysical s q) = false := by
  have start := (mem_targets P D startBit q).mp initial
  rcases q with w|q
  · change startBit w.val = true at start
    have outside : ¬ Preparation.Adaptive.readWire w.val := by
      generalize w.val = name at start ⊢
      cases name <;> simp_all [Preparation.Adaptive.readWire, startBit]
    exact (resource_tuple_fixed_name s t w outside x nz).trans
      (sample_else P D _ (initial_name_outside_choi P D w start))
  · cases start

/-- The indexed write register is initially blank in every occupied tuple. -/
theorem resource_tuple_initial_blank (t : SignTuples P)
    (x : (ResourceRegister s (physicalExtra s)).Wire → Bool) (nz : resourceTuple s t x ≠ 0)
    (v : PhysicalWrites.Vars s) : x (oldResourceOnPhysical s (PhysicalWrites.oldAddress s v)) = false := by
  have hit : PhysicalWrites.address s v ∈ PhysicalWrites.initialTargets s :=
    Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  rw [PhysicalWrites.initial_targets] at hit
  obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp hit
  have same : q = PhysicalWrites.oldAddress s v := (PhysicalMatrix.terminalEmbed s).injective eq
  exact resource_tuple_initial_target_blank s t (same ▸ hq) x nz

/-- The source bit remains the corresponding bit of the occupied Choi tuple. -/
theorem resource_tuple_source (t : SignTuples P) (v : Site P) (j : Fin (term P v).length)
    (x : (ResourceRegister s (physicalExtra s)).Wire → Bool) (nz : resourceTuple s t x ≠ 0) :
    x (oldResourceOnPhysical s (sourcePort P D ⟨v,j⟩)) = (t v).1 j := by
  exact (resource_tuple_fixed_name s t _ (by intro h; exact h) x nz).trans (source_sample P D t v j)

private theorem choi_ne_probe (id probe : SiteId) (n : ℕ) (c : ChoiBits n) (j : ℕ) :
    choiName id n c ≠ .pauliZ probe j := by
  cases n with
  | zero => exact nomatch c
  | succ k =>
    rcases c with (a|a)|⟨m,i⟩
    · intro e; cases e
    · intro e; cases e
    · by_cases first : id.bank % 2 = 0 <;> simp [choiName, signName, first]

/-- The Pauli extraction probe of every occurrence is blank in each
occupied Choi column before the entrance Clifford. -/
theorem resource_tuple_probe_blank (t : SignTuples P) (a : RoundLayout.Axis P)
    (x : (ResourceRegister s (physicalExtra s)).Wire → Bool) (nz : resourceTuple s t x ≠ 0) :
    x (oldResourceOnPhysical s (RoundEntrance.probePort P D a)) = false := by
  apply (resource_tuple_fixed_name s t _ (by intro h; exact h) x nz).trans
  apply sample_else
  rintro ⟨⟨v,w⟩,eq⟩
  have names : choiName (siteId P v) _ w = .pauliZ (siteId P a.1) a.2 :=
    congrArg Subtype.val (Sum.inl.inj eq)
  exact choi_ne_probe _ _ _ _ _ names

end
end DepthReduction.Efficient.ProbeSix
