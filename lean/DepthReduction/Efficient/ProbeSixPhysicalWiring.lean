module

public import DepthReduction.Efficient.DirectSixFactorySplit
public import DepthReduction.Efficient.ProbeSixPhysicalPass
public import DepthReduction.FiniteExit
public import DepthReduction.ExtractionContraction

/-! # Wire the optimized factory and the old data corrections into one round -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Circuit.HiddenCuts Pairing.RoundLayout Paper.Composition TerminalChain
open Circuit.NativeBank (basis)
open CubicPreparation
open Pivots (NamedClocks)
open OccurrenceGraph (Site term)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem vacuum_rename (e : A ≃ B) : relabel e (Relay.vacuum A) = Relay.vacuum B := by
  funext w
  have zero : w ∘ e = (fun _ => false) ↔ w = fun _ => false := by
    constructor
    · intro h
      funext q
      simpa [Function.comp_def] using congrFun h (e.symm q)
    · rintro rfl
      rfl
  simp [Relay.vacuum, relabel, basis, zero]

def renameFactory {ρ : Ket A} {budget : ℕ} {interleave : Bool} (p : FactorySplit ρ budget interleave) (e : A ≃ B) :
    FactorySplit (relabel e ρ) budget interleave where
  prepare := p.prepare.map (Layer.rename e.toEmbedding)
  finish := p.finish.rename e.toEmbedding
  startCleanup := p.startCleanup.rename e.toEmbedding
  cleanup := p.cleanup.map (Layer.rename e.toEmbedding)
  prep_depth := by simpa [depth] using p.prep_depth
  cleanup_depth := by simpa [depth] using p.cleanup_depth
  cleanup_clocks h := (p.cleanup_clocks h).rename e.toEmbedding
  prepared := by rw [← vacuum_rename e, rename_run, NamedClocks.rename_exact, p.prepared]
  restored := by rw [NamedClocks.rename_exact, rename_run, p.restored, vacuum_rename]

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The scratch retained by the factory on top of the shared named round. -/
def physicalExtra : Paper.Composition.Register :=
  ⟨SixRoundExtra P D ⊕ FactoryExtra P ConjugateExtra, inferInstance, Classical.decEq _⟩

def physicalFactoryLayout : DirectFactoryReg P D ≃ (ResourceRegister s (physicalExtra s)).Wire :=
  Equiv.sumAssoc _ _ _

def physicalResource : Ket (ResourceRegister s (physicalExtra s)).Wire :=
  relabel (physicalFactoryLayout s) (run (paddedCubicClocks P D false).program
    (run (placedSixRoute P D) (preparedReflection P D)))

def physicalFactory (arity : ∀ v : Site P, (term P v).length ≤ 10) :
    FactorySplit (physicalResource s) 35 true :=
  renameFactory (nativeSixFactorySplit P D arity) (physicalFactoryLayout s)

abbrev PhysicalWire := (s.old.sum (ResourceRegister s (physicalExtra s))).Wire

/-- The resource wire names used by the extraction and final correction
are the same as in the original pass. -/
def oldResourceOnPhysical : s.fresh.Wire ↪ (ResourceRegister s (physicalExtra s)).Wire :=
  ((Placement.oldWire P D).trans (Placement.fromPhysical P D)).trans Function.Embedding.inl

def oldOnPhysical : (s.old.sum s.fresh).Wire ↪ PhysicalWire s :=
  (Function.Embedding.refl _).sumMap (oldResourceOnPhysical s)

/-- Lift the initial Fourier targets and the ordered old-data extraction. -/
def physicalEnter : Program (PhysicalWire s) :=
  let init : Program (s.old.sum s.fresh).Wire :=
    parallel ([] : Program s.old.Wire) (Pairing.RoundWriteClocks.prepare P D)
  (init ++ s.entrance).map (Layer.rename (oldOnPhysical s))

theorem physical_enter_clifford : CliffordProgram (physicalEnter s) := by
  apply CliffordProgram.rename
  apply CliffordProgram.append _ s.entrance_clifford
  intro l hl g hg
  obtain rfl : l = parallelLayer (idle : Layer s.old.Wire) (boundary _) := List.mem_singleton.mp hl
  simp only [parallelLayer, idle, Layer.rename, List.map_nil, List.nil_append] at hg
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

def physicalTerminalRead : Program (PhysicalWire s) :=
  s.terminalRead.map (Layer.rename (oldOnPhysical s))

def physicalAxes : List (ExtractionClifford.Axis s.old.Wire (ResourceRegister s (physicalExtra s)).Wire) :=
  s.outputAxes.map fun a => ⟨a.data, oldResourceOnPhysical s a.port, a.x⟩

open ExtractionClifford in
/-- Terminal Fourier readout, removal of the data frame and restoration of
the input basis. The hidden junction reads are scheduled separately. -/
def physicalCorrection : Program (PhysicalWire s) :=
  physicalTerminalRead s ++
    (interactions (physicalAxes s).reverse ++ parallel s.endData [])

theorem physical_correction_clifford : CliffordProgram (physicalCorrection s) := by
  unfold physicalCorrection
  apply CliffordProgram.append (s.terminalRead_clifford.rename _)
  apply CliffordProgram.append _ s.endData_clifford.pad
  have h := ExtractionClifford.clifford (physicalAxes s).reverse
  intro l hl g hg
  cases g with
  | T i => exact False.elim (h l hl (.T i) hg i rfl)
  | _ => rfl

open ExtractionClifford in
theorem physical_frame_word (r : (ResourceRegister s (physicalExtra s)).Wire → Bool)
    (ψ : Ket s.old.Wire) :
    word (physicalAxes s) r ψ = word s.outputAxes (r ∘ oldResourceOnPhysical s) ψ := by
  unfold physicalAxes word
  rw [List.foldl_map]
  rfl

open ExtractionClifford in
/-- The final Clifford removes a frame controlled by the terminal record
with earlier-round and factory work still present in that record. -/
theorem physical_correct_slices (φ : Ket (PhysicalWire s)) (ψ : Ket s.old.Wire)
    (amp : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (branches : ∀ r, slice (run (physicalTerminalRead s) φ) r =
      word (physicalAxes s) r (amp r • conjugatedBanks [] s.steps ψ)) :
    run (physicalCorrection s) φ = tensor (execute s.steps ψ) amp := by
  rw [physicalCorrection, run_append]
  let η := run (physicalTerminalRead s) φ
  change run _ η = _
  have branch (r : (ResourceRegister s (physicalExtra s)).Wire → Bool) :
      slice (run (interactions (physicalAxes s).reverse ++ parallel s.endData []) η) r =
        amp r • execute s.steps ψ := by
    rw [run_append]
    change Spectator.slice (run _ _) r = _
    rw [Spectator.parallel_slice]
    change run s.endData (slice _ r) = _
    rw [restore _ _ _ branches, ← linearRun_apply, map_smul, linearRun_apply]
    exact congrArg (amp r • ·) (restore_basis s.steps [] ψ)
  funext z
  have h := congrFun (branch (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have split : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  simpa only [slice, split, Pi.smul_apply, smul_eq_mul, tensor, mul_comm (amp _)] using h

def spectatorCut (j : ℕ) (w : (nextRound s (physicalExtra s)).spectators.Wire) : Bool :=
  match w.val with
  | .inr (.inl (.inl (.inl a))) => Pairing.nextCut j a.val
  | _ => false

theorem spectator_cut_unique (w : (nextRound s (physicalExtra s)).spectators.Wire)
    (i j : ℕ) (hi : spectatorCut s i w) (hj : spectatorCut s j w) : i = j := by
  obtain ⟨old | (((name | privateWire) | detector) | extra), _⟩ := w
  · cases hi
  · exact Pairing.nextCut_unique hi hj
  · cases hi
  · cases hi
  · cases hi

def physicalSteps : List (Step (PhysicalWire s)) :=
  let r := nextRound s (physicalExtra s)
  (scheduled r.spectators (spectatorCut s) 1 r.chain.steps).map
    (renameStep (roundLayout s (physicalExtra s)))

def hiddenReadout : Layer (PhysicalWire s) :=
  let r := nextRound s (physicalExtra s)
  (parallelLayer (idle : Layer r.chain.Register)
    (collect (spectatorCut s) (spectator_cut_unique s) 1 r.chain.steps.length)).rename
    (roundLayout s (physicalExtra s)).toEmbedding

theorem hidden_readout_clifford : CliffordProgram [hiddenReadout s] := by
  let r := nextRound s (physicalExtra s)
  apply CliffordProgram.rename (p := [parallelLayer (idle : Layer r.chain.Register)
    (collect (spectatorCut s) (spectator_cut_unique s) 1 r.chain.steps.length)])
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  simp only [parallelLayer, idle, Layer.rename, List.map_nil, List.nil_append] at hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨w,rfl⟩ := only_H (spectatorCut s) (spectator_cut_unique s) 1 r.chain.steps.length hu
  rfl

/-- The missing Fourier cuts of unused names can be applied at the end of
the active bank schedule for every joint state. -/
theorem physical_hoist (ψ : Ket (PhysicalWire s)) :
    execute (physicalSteps s) ψ =
      run [hiddenReadout s] (execute (namedSteps s (physicalExtra s)) ψ) := by
  let r := nextRound s (physicalExtra s)
  let e := roundLayout s (physicalExtra s)
  let φ := relabel e.symm ψ
  have label : relabel e φ = ψ := by
    funext y
    apply congrArg ψ
    funext i
    simp [Function.comp_def]
  have src := hoist r.spectators (spectatorCut s) (spectator_cut_unique s) 1 r.chain.steps φ
  rw [← label, physicalSteps, namedSteps, rename_execute, rename_execute]
  change relabel e _ = run
    (([parallelLayer (idle : Layer r.chain.Register)
      (collect (spectatorCut s) (spectator_cut_unique s) 1 r.chain.steps.length)] :
        Program r.old.Wire).map (Layer.rename e.toEmbedding)) (relabel e (execute r.steps φ))
  rw [rename_run]
  exact congrArg (relabel e) src

/-- The only input left to the native stage is its scheduled coefficient
contraction for the concrete resource and the concrete Clifford exteriors. -/
def PhysicalRound.ofPhysicalWiring (arity : ∀ v : Site P, (term P v).length ≤ 10)
    (record : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (exactRound : ∀ ψ, run (physicalCorrection s) (execute (physicalSteps s) (run (physicalEnter s)
      (tensor ψ (physicalResource s)))) = tensor (execute s.steps ψ) record) :
    PhysicalRound s (physicalExtra s) where
  resourceState := physicalResource s
  factory := physicalFactory s arity
  enter := physicalEnter s
  leave := [hiddenReadout s] ++ physicalCorrection s
  enterClifford := physical_enter_clifford s
  leaveClifford := (hidden_readout_clifford s).append (physical_correction_clifford s)
  records := record
  contract ψ := by rw [run_append, ← physical_hoist, exactRound]

open ExtractionClifford in
/-- Matching the computational columns on the shared register suffices
for arbitrary old inputs, with one common record. -/
def PhysicalRound.ofPhysicalBasisBranches (arity : ∀ v : Site P, (term P v).length ≤ 10)
    (record : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (branches : ∀ (x : s.old.Wire → Bool) r,
      slice (run (physicalTerminalRead s) (execute (physicalSteps s)
        (run (physicalEnter s) (tensor (basis x) (physicalResource s))))) r =
      word (physicalAxes s) r (record r • conjugatedBanks [] s.steps (basis x))) :
    PhysicalRound s (physicalExtra s) :=
  PhysicalRound.ofPhysicalWiring s arity record fun ψ => by
    classical
    let f := (linearRun (physicalCorrection s)).comp
      ((executeLinear (physicalSteps s)).comp
        ((linearRun (physicalEnter s)).comp (tensorLinear (A := s.old.Wire) (physicalResource s))))
    let g := (tensorLinear record).comp (executeLinear s.steps)
    have onBasis (x : s.old.Wire → Bool) : f (basis x) = g (basis x) := by
      change linearRun (physicalCorrection s) (executeLinear (physicalSteps s)
        (linearRun (physicalEnter s) (tensor (basis x) (physicalResource s)))) =
        tensor (executeLinear s.steps (basis x)) record
      simp only [linearRun_apply, executeLinear_apply]
      exact physical_correct_slices s _ (basis x) record (branches x)
    have all : ψ = ∑ x, ψ x • basis x := by
      funext y
      simp [Finset.sum_apply, Pi.smul_apply, basis, mul_ite]
    have eq : f ψ = g ψ := by
      rw [all, map_sum, map_sum]
      simp only [map_smul, onBasis]
    change linearRun (physicalCorrection s) (executeLinear (physicalSteps s)
      (linearRun (physicalEnter s) (tensor ψ (physicalResource s)))) =
      tensor (executeLinear s.steps ψ) record at eq
    simpa only [linearRun_apply, executeLinear_apply] using eq

end
end DepthReduction.Efficient.ProbeSix
