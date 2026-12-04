module

public import DepthReduction.Efficient.ProbeSixPhysicalWiring
public import DepthReduction.Efficient.ProbeSixFactoryColumns
public import DepthReduction.PairInputFourier

/-! # Expand the concrete physical round over its occupied Choi tuples -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Circuit.NativeBank CubicPreparation Paper.Composition
open Pairing.RoundLayout (SignTuples codedFactoryAmplitude resourceProduct sampleWord tupleSamples tupleWeight)
open Circuit.TerminalChain (execute executeLinear executeLinear_apply)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The actual routing, cubic write and slot copy on one occupied
tuple of the reflected site factories. -/
def resourceTuple (t : SignTuples P) : Ket (ResourceRegister s (physicalExtra s)).Wire :=
  relabel (physicalFactoryLayout s) (run (paddedCubicClocks P D false).program
    (run (placedSixRoute P D) (liftFactoryState P D (Placement.reflectedState P D
      (tensor (basis (sampleWord P D (tupleSamples P t))) (basis fun _ => false))))))

theorem physical_resource_tuples : physicalResource s = ∑ t : SignTuples P,
    tupleWeight P codedFactoryAmplitude t • resourceTuple s t := by
  let column (ψ : Ket (Placement.FactoryProbe P D)) :=
    liftFactoryState P D ψ
  let χ (t : SignTuples P) := Placement.reflectedState P D
    (tensor (basis (sampleWord P D (tupleSamples P t))) (basis fun _ => false))
  let ρ := Placement.reflectedState P D
    (tensor (resourceProduct P D codedFactoryAmplitude) (basis fun _ => false))
  have expand : column ρ = ∑ t : SignTuples P, tupleWeight P codedFactoryAmplitude t • column (χ t) := by
    have eq := Placement.reflected_tuple_expansion P D codedFactoryAmplitude
    change ρ = ∑ t, tupleWeight P codedFactoryAmplitude t • χ t at eq
    rw [eq]
    funext w
    simp only [column, liftFactoryState, relabel, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  change relabel (physicalFactoryLayout s) (run _ (run _ (column ρ))) = _
  rw [expand, ← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  funext w
  simp only [resourceTuple, column, χ, relabel, Finset.sum_apply, Pi.smul_apply, map_smul, linearRun_apply]

/-- In the full physical schedule the contribution of a tuple is linear,
with the weight fixed by the reflected site factory. -/
theorem physical_readout_tuples (ψ : Ket s.old.Wire) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s)
      (tensor ψ (physicalResource s)))) =
    ∑ t : SignTuples P, tupleWeight P codedFactoryAmplitude t •
      run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s)
        (tensor ψ (resourceTuple s t)))) := by
  have expand : tensor ψ (physicalResource s) = ∑ t : SignTuples P,
      tupleWeight P codedFactoryAmplitude t • tensor ψ (resourceTuple s t) := by
    rw [physical_resource_tuples]
    funext w
    simp only [tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [expand, ← linearRun_apply, ← executeLinear_apply, ← linearRun_apply, map_sum, map_sum, map_sum]
  simp only [map_smul, linearRun_apply, executeLinear_apply]

/-- Physical detector and factory coordinates outside the data extraction. -/
abbrev OutsideExtraction := {w : (ResourceRegister s (physicalExtra s)).Wire //
  w ∉ Set.range (oldResourceOnPhysical s)}

def extractionResourceLayout :
    s.fresh.Wire ⊕ OutsideExtraction s ≃ (ResourceRegister s (physicalExtra s)).Wire :=
  (Equiv.sumCongr
    (Equiv.ofInjective (oldResourceOnPhysical s) (oldResourceOnPhysical s).injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range (oldResourceOnPhysical s)))

def extractionLayout :
    (s.old.sum s.fresh).Wire ⊕ OutsideExtraction s ≃ PhysicalWire s :=
  (Equiv.sumAssoc s.old.Wire s.fresh.Wire (OutsideExtraction s)).trans
    (Equiv.sumCongr (Equiv.refl _) (extractionResourceLayout s))

def resourceSlice (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (outside : OutsideExtraction s → Bool) : Ket s.fresh.Wire :=
  Spectator.slice (relabel (extractionResourceLayout s).symm η) outside

def entrySlice (η : Ket (PhysicalWire s)) (outside : OutsideExtraction s → Bool) :
    Ket (s.old.sum s.fresh).Wire :=
  Spectator.slice (relabel (extractionLayout s).symm η) outside

/-- A fixed detector and factory word is a spectator throughout an
original-register program, even with entanglement across the layout. -/
theorem lifted_old_slice (p : Program (s.old.sum s.fresh).Wire) (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire) (outside : OutsideExtraction s → Bool) :
    entrySlice s (run (p.map (Layer.rename (oldOnPhysical s))) (tensor ψ η)) outside =
      run p (tensor ψ (resourceSlice s η outside)) := by
  let e := extractionLayout s
  have placed : p.map (Layer.rename (oldOnPhysical s)) = (parallel p ([] : Program (OutsideExtraction s))).map
      (Layer.rename e.toEmbedding) := by
    have pad : parallel p ([] : Program (OutsideExtraction s)) = p.map (parallelLayer · idle) := by
      cases p <;> rfl
    rw [pad, List.map_map]
    apply List.map_congr_left
    intro l _
    change l.rename (oldOnPhysical s) = (parallelLayer l (idle : Layer (OutsideExtraction s))).rename e.toEmbedding
    cases l with
    | mk gs nd =>
      simp only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil, List.map_map]
      congr 1
      apply List.map_congr_left
      intro g _
      have wires : (Function.Embedding.inl : (s.old.sum s.fresh).Wire ↪ _).trans e.toEmbedding =
          oldOnPhysical s := by
        ext w
        cases w <;> rfl
      rw [← wires]
      cases g <;> simp [Gate.rename,Finset.map_map]
  have cancel {U V : Type} (u : U ≃ V) (χ : Ket U) : relabel u.symm (relabel u χ) = χ := by
    funext w
    apply congrArg χ
    funext a
    simp [Function.comp_def]
  let src := relabel e.symm (tensor ψ η)
  have input : relabel e src = tensor ψ η := cancel e.symm _
  have action : run (p.map (Layer.rename (oldOnPhysical s))) (tensor ψ η) = relabel e
      (run (parallel p ([] : Program (OutsideExtraction s))) src) := by
    rw [placed, ← input, rename_run]
  rw [action, entrySlice, show extractionLayout s = e from rfl, cancel, Spectator.parallel_slice]
  have source : Spectator.slice (relabel e.symm (tensor ψ η)) outside =
      tensor ψ (resourceSlice s η outside) := by
    funext w
    unfold Spectator.slice relabel tensor resourceSlice
    apply congrArg₂ (· * ·)
    · apply congrArg ψ
      funext q
      rfl
    · apply congrArg η
      funext q
      change Sum.elim w outside ((Equiv.sumAssoc s.old.Wire s.fresh.Wire (OutsideExtraction s)).symm
        (Sum.inr ((extractionResourceLayout s).symm q))) =
        Sum.elim (w ∘ Sum.inr) outside ((extractionResourceLayout s).symm q)
      cases (extractionResourceLayout s).symm q <;> rfl
  rw [source]

/-- A fixed detector and factory word is a spectator throughout the old
data extraction, even when it is entangled with the named resource. -/
theorem physical_entrance_slice (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire) (outside : OutsideExtraction s → Bool) :
    entrySlice s (run (physicalEnter s) (tensor ψ η)) outside =
      run s.entrance (tensor ψ (run (Pairing.RoundWriteClocks.prepare P D) (resourceSlice s η outside))) := by
  unfold physicalEnter
  rw [lifted_old_slice, run_append, parallel_run, run_nil]

open Pairing.RoundEntrance.Placed in
/-- The coefficient of each entrance control word is the original Bell
column evaluated on the corresponding slice of the optimized resource. -/
theorem physical_entrance_columns (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire) (outside : OutsideExtraction s → Bool) :
    entrySlice s (run (physicalEnter s) (tensor ψ η)) outside =
      ∑ t : s.fresh.Wire → Bool, run (frontProbe P D)
        (run (Pairing.RoundWriteClocks.prepare P D) (resourceSlice s η outside)) t •
        tensor (ExtractionClifford.word s.inputAxes t ψ) (s.freshColumn t) := by
  rw [physical_entrance_slice]
  exact tensor_expansion P D s.entranceData ψ _


end
end DepthReduction.Efficient.ProbeSix
