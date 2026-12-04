module

public import DepthReduction.FiniteExit
public import DepthReduction.RoundWidth
public import DepthReduction.BellProbeCopy
public import DepthReduction.NativeBlockBasis
public import DepthReduction.RoundUndo

/-! # Native preparation and exterior circuits of one paper pairing pass

The internal routed Bell links are prepared directly in graph coordinates.
The one-sided Bell basis change on each one-hot register follows the
nondemolition XX/ZZ copies. The default phase, shear and slot encoding
operate on those same physical coordinates.
-/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit OccurrenceGraph Catalyst
noncomputable section
set_option synthInstance.maxSize 2048

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev RawBlock (b : PairIndex ps) := Preparation.PaperRaw (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

def rawBlocks : ((b : PairIndex ps) × RawBlock ps cut b) ↪ Fresh ps cut where
  toFun q := .inl (block ps cut ⟨q.1,.inl q.2⟩)
  inj' := by
    rintro ⟨b,x⟩ ⟨c,y⟩ eq
    have h := (block ps cut).injective (Sum.inl.inj eq)
    cases h
    rfl

def localProbe (b : PairIndex ps) : Program (RawBlock ps cut b) :=
  let c := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  let unique := number_unique (2*b.val+1) (bankAt ps (2*b.val+1))
  ProbeProgram.Links.blockLinks c ls rs unique ++ ProbeProgram.Load.allCopies c ls rs unique ++
    BlockBasis.program c ls rs false

theorem localProbe_depth (b : PairIndex ps) : depth (localProbe ps cut b) ≤ 9 := by
  let c := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  let unique := number_unique (2*b.val+1) (bankAt ps (2*b.val+1))
  have links := ProbeProgram.Links.blockLinks_depth c ls rs unique
  have copy := ProbeProgram.Load.allCopies_depth c ls rs unique
  have had := BlockBasis.depth_program c ls rs false
  change ((ProbeProgram.Links.blockLinks c ls rs unique ++ ProbeProgram.Load.allCopies c ls rs unique) ++ BlockBasis.program c ls rs false).length ≤ 9
  simp only [List.length_append]; change (ProbeProgram.Links.blockLinks c ls rs unique).length ≤ 3 at links
  change (ProbeProgram.Load.allCopies c ls rs unique).length ≤ 5 at copy
  change (BlockBasis.program c ls rs false).length = 1 at had
  omega

def probeStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (RawBlock ps cut) (rawBlocks ps cut) (List.finRange _) (List.nodup_finRange _) (localProbe ps cut)

theorem probeStage_depth : depth (probeStage ps cut) ≤ 9 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun b _ => localProbe_depth ps cut b)

/-- Matrix column of the simultaneous relay stage in the common physical
names. Within each disjoint block the graph-basis Choi links precede the
XX/ZZ copies, which precede the one-sided matching basis change. -/
theorem probeStage_basis (x : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    let e := FamilyPreparation.layout (RawBlock ps cut) (rawBlocks ps cut) ids (List.nodup_finRange _)
    run (probeStage ps cut) (NativeBank.basis x) = relabel e (tensor
      (FamilyPreparation.product (RawBlock ps cut) (fun b =>
        let c := innerCut ps cut b
        let ls := leftSites ps b
        let rs := rightSites ps b
        let unique := number_unique (2*b.val+1) (bankAt ps (2*b.val+1))
        run (BlockBasis.program c ls rs false) (run (ProbeProgram.Load.allCopies c ls rs unique)
          (run (ProbeProgram.Links.blockLinks c ls rs unique) (NativeBank.basis fun q => x (rawBlocks ps cut ⟨b,q⟩))))) ids)
      (NativeBank.basis fun q => x q.val)) := by
  have e := FamilyPreparation.program_basis (RawBlock ps cut) (rawBlocks ps cut) (List.finRange _)
    (List.nodup_finRange _) (localProbe ps cut) x
  simpa only [probeStage,localProbe,run_append] using e

def spareWire : Wire → Bool
  | .station .. | .probeExit .. | .write .. | .terminal .. | .pauliZ .. => true
  | _ => false

private theorem spare_choi (s : SiteId) : ∀ n (x : ChoiBits n), spareWire (choiName s n x) = false
  | 0, x => nomatch x
  | _+1, .inl (.inl _) => rfl
  | _+1, .inl (.inr _) => rfl
  | _+1, .inr (_,_) => by by_cases h : s.bank % 2 = 0 <;> simp [choiName,signName,h,spareWire]

/-- The link and write registers are clean after native sign preparation.
The statement is pointwise and can be used inside the later kernel sums. -/
theorem siteStage_clean_spare (w : Named ps cut) (x : Fresh ps cut → Bool)
    (kind : spareWire w.val = true)
    (h : run (siteStage ps cut) (NativeBank.basis fun _ => false) x ≠ 0) : x (.inl w) = false := by
  classical
  let W := siteFamily ps
  let addr := siteRegisters ps cut
  let ids := siteIndices ps
  let nd := Finset.nodup_toList (Finset.univ : Finset (Site ps))
  have outside : (.inl w : Fresh ps cut) ∉ Set.range (FamilyPreparation.embedding W addr ids nd) := by
    rintro ⟨q,eq⟩
    let z := FamilyPreparation.index W ids q
    change addr z = .inl w at eq
    rcases z with ⟨v,c|t⟩
    · change Sum.inl (choi ps cut ⟨v,c⟩) = Sum.inl w at eq
      have named := congrArg Subtype.val (Sum.inl.inj eq)
      change choiName _ _ c = w.val at named
      have no := spare_choi (siteId ps v) _ c
      rw [named,kind] at no; contradiction
    · cases eq
  let z : FamilyPreparation.Unused W addr ids nd := ⟨.inl w,outside⟩
  rw [siteStage_exact] at h
  let e := FamilyPreparation.layout W addr ids nd
  have v : (x ∘ e ∘ Sum.inr) = (fun _ : FamilyPreparation.Unused W addr ids nd => false) := by
    by_contra bad
    apply h
    change _ * NativeBank.basis (fun _ : FamilyPreparation.Unused W addr ids nd => false) (x ∘ e ∘ Sum.inr) = 0
    rw [NativeBank.basis,ite_eq_right bad,mul_zero]
  exact congrFun v z

theorem siteStage_clean_port (w : Named ps cut) (x : Fresh ps cut → Bool)
    (unused : ProbeProgram.Links.owner w.val ≠ none ∨ RoundWriteClocks.startBit w.val = true)
    (h : run (siteStage ps cut) (NativeBank.basis fun _ => false) x ≠ 0) : x (.inl w) = false := by
  apply siteStage_clean_spare ps cut w x _ h
  rcases w with ⟨w,hw⟩
  cases w <;> simp_all [spareWire,ProbeProgram.Links.owner,RoundWriteClocks.startBit]

def preparation : Program (Fresh ps cut) :=
  siteStage ps cut ++ probeStage ps cut ++ blockStage ps cut ++ RoundWriteClocks.prepare ps cut

/-- The simultaneous probe, slotted block and destination stages. -/
def blockDepthBound := 10 + Preparation.slottedDepthBound

theorem preparation_depth (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    depth (preparation ps cut) ≤ SignResource.depthBudget d + blockDepthBound := by
  have sign := siteStage_depth ps cut d arity
  have probes := probeStage_depth ps cut
  have slots := blockStage_depth ps cut
  have targets := (RoundWriteClocks.depth_clocks ps cut).1
  simp only [preparation,depth,List.length_append,blockDepthBound] at *
  omega

private theorem probeStage_reflections : PreparationUndo.reflectionProgram (probeStage ps cut) := by
  unfold probeStage
  apply PreparationUndo.reflection_family
  intro b
  unfold localProbe BlockBasis.program
  exact PreparationUndo.reflection_append
    (PreparationUndo.reflection_append (PreparationUndo.reflection_blockLinks _ _ _ _)
      (PreparationUndo.reflection_allCopies _ _ _ _)) (PreparationUndo.reflection_boundary _)

private theorem writeStage_reflections :
    PreparationUndo.reflectionProgram (RoundWriteClocks.prepare ps cut) :=
  PreparationUndo.reflection_boundary _

def unblockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _)
    (fun b => PreparationUndo.unslottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b))

theorem unblockStage_undo : PreparationUndo.Undoes (blockStage ps cut) (unblockStage ps cut) :=
  PreparationUndo.family_undo _ _ _ _ (fun _ => PreparationUndo.unslottedPaper_undo _ _ _)

theorem unblockStage_depth : depth (unblockStage ps cut) ≤ Preparation.slottedDepthBound :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => PreparationUndo.unslottedPaper_depth _ _ _)

/-- Reversing the probe, block and destination stages has the same depth
budget as their preparation. -/
def unblockDepthBound := blockDepthBound

/-- Unload the destination and block registers, then release the probe and
sign resources on their original wires. -/
def unpreparation : Program (Fresh ps cut) :=
  (PreparationUndo.reverse (RoundWriteClocks.prepare ps cut) ++
    (unblockStage ps cut ++ PreparationUndo.reverse (probeStage ps cut))) ++ unsiteStage ps cut

theorem unpreparation_exact :
    run (unpreparation ps cut) (run (preparation ps cut) (NativeBank.basis fun _ => false)) =
      NativeBank.basis fun _ => false := by
  have split : preparation ps cut = siteStage ps cut ++
      (probeStage ps cut ++ blockStage ps cut ++ RoundWriteClocks.prepare ps cut) := by
    simp only [preparation,List.append_assoc]
  have cancel := PreparationUndo.append_undo
    (PreparationUndo.append_undo (PreparationUndo.reverse_undo _ (probeStage_reflections ps cut))
      (unblockStage_undo ps cut)) (PreparationUndo.reverse_undo _ (writeStage_reflections ps cut))
  have checked := cancel (run (siteStage ps cut) (NativeBank.basis fun _ => false))
  simp only [run_append] at checked
  simp only [split,unpreparation,run_append]
  rw [checked,unsiteStage_exact]

theorem unpreparation_depth (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    depth (unpreparation ps cut) ≤ SignResource.undoBudget d + unblockDepthBound := by
  have sign := unsiteStage_depth ps cut d arity
  have probes := probeStage_depth ps cut
  have slots := unblockStage_depth ps cut
  have targets := (RoundWriteClocks.depth_clocks ps cut).1
  have reverseProbes := PreparationUndo.reverse_depth (probeStage ps cut)
  have reverseTargets := PreparationUndo.reverse_depth (RoundWriteClocks.prepare ps cut)
  simp only [unpreparation,depth,List.length_append,unblockDepthBound,blockDepthBound] at *
  omega

/-- Every matrix column on the full register after the native sign, relay,
copy, matching, shear, slot and plus stages. Inputs to different stages
may be entangled. -/
theorem preparation_action :
    run (preparation ps cut) (NativeBank.basis fun _ => false) =
      run (RoundWriteClocks.prepare ps cut) (run (blockStage ps cut) (run (probeStage ps cut) (siteState ps cut))) := by
  simp only [preparation,run_append,siteStage_exact]

end
end DepthReduction.Pairing.RoundLayout

namespace DepthReduction.Paper.Composition.RoundState
open Circuit TerminalChain ExtractionClifford Pairing.RoundLayout NativeBank
noncomputable section

variable (s : RoundState)

def prepareRound : Program s.fresh.Wire := preparation s.chain.banks s.chain.cut

/-- The source input here is one basis column of the full retained old
register, so it includes any earlier spectators. -/
def preparedEntry (x : s.old.Wire → Bool) : Ket (s.old.sum s.fresh).Wire :=
  run s.entrance (tensor (basis x) (run s.prepareRound (basis fun _ => false)))

def measuredEntry (x : s.old.Wire → Bool) : Ket (s.old.sum s.fresh).Wire :=
  run s.terminalRead (execute s.scheduledSteps (s.preparedEntry x))

/-- Only a scalar common to the old basis columns remains to be determined
for each transcript. The preparation, entrance, emitted banks and exit are
the fixed native programs; there is no circuit-valued certificate argument. -/
def BasisBranches : Prop :=
  ∀ r : s.fresh.Wire → Bool, ∃ c : ℂ, ∀ x : s.old.Wire → Bool,
    slice (s.measuredEntry x) r = word s.outputAxes r (c • conjugatedBanks [] s.steps (basis x))

def physicalOfBranches (h : s.BasisBranches) : Physical s where
  prepare := s.prepareRound
  enter := s.entrance
  leave := s.exitCircuit
  records := fun r => (h r).choose
  enterClifford := s.entrance_clifford
  leaveClifford := s.exitCircuit_clifford
  unprepare := unpreparation s.chain.banks s.chain.cut
  returns := unpreparation_exact _ _
  contract := by
    classical
    let η : Ket s.fresh.Wire := fun r => (h r).choose
    let init := run s.prepareRound (basis fun _ => false)
    let L := (linearRun s.exitCircuit).comp ((executeLinear s.namedSteps).comp
      ((linearRun s.entrance).comp (tensorLinear init)))
    let R := (tensorLinear η).comp (executeLinear s.steps)
    have left (ψ : Ket s.old.Wire) : L ψ =
        run s.exitCircuit (execute s.namedSteps (run s.entrance (tensor ψ init))) := by
      simp only [L,LinearMap.comp_apply,linearRun_apply,executeLinear_apply]; rfl
    have right (ψ : Ket s.old.Wire) : R ψ = tensor (execute s.steps ψ) η := by
      simp only [R,LinearMap.comp_apply,executeLinear_apply]; rfl
    have col (x : s.old.Wire → Bool) : L (basis x) = R (basis x) := by
      rw [left,right]
      exact s.exit_slices (s.preparedEntry x) (basis x) η (fun r => (h r).choose_spec x)
    intro ψ
    rw [←left,←right]
    have span : ψ = ∑ x, ψ x • basis x := by funext v; simp [Finset.sum_apply,basis,mul_ite]
    rw [span,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro x _; rw [map_smul,map_smul,col]

theorem physicalOfBranches_depth (h : s.BasisBranches) (d : ℕ) (arity : ∀ p ∈ s.chain.banks, Bank.degreeLE p d) :
    depth (s.physicalOfBranches h).prepare ≤ Catalyst.SignResource.depthBudget d + Pairing.RoundLayout.blockDepthBound :=
  preparation_depth _ _ d arity

theorem physicalOfBranches_undepth (h : s.BasisBranches) (d : ℕ) (arity : ∀ p ∈ s.chain.banks, Bank.degreeLE p d) :
    depth (s.physicalOfBranches h).unprepare ≤ Catalyst.SignResource.undoBudget d + Pairing.RoundLayout.unblockDepthBound :=
  unpreparation_depth _ _ d arity

end
end DepthReduction.Paper.Composition.RoundState
