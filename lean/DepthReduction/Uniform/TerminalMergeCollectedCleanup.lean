module

public import DepthReduction.Uniform.TerminalMergeCollectedOverlap
public import DepthReduction.Uniform.InversePaddedNative
public import DepthReduction.DirtyToClean

/-! # Collected preparation, its physical inverse, and matched restoration

The preparation acts on the full collected chart, including the relay
resource wires that need not occur in the dense middle circuit. The
preparation bank is the actual batch of source-selected programs; the
resource transfer belongs to the already emitted entry, not to this bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Manuscript.Pair Exact.ParallelKetFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)

abbrev OrdinaryStagedPreparationWidth := n + ∑ i, preparationBlockWidth (ordinaryPreparationSet p ord k) i
abbrev OrdinaryPermanentWidth := ∑ i : Fin k, (ordinaryPreparationSet p ord k i).freshWidth
abbrev OrdinarySeedCopies := Elim.roCopies (TerminalOrdinaryElimination.orderedRelayChain p)
abbrev OrdinarySuccessorCopies := Σ i : Fin k, ordinaryOriginCopies p i.val

local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "stage" => OrdinaryStagedPreparationWidth p ord k
local notation "permWidth" => OrdinaryPermanentWidth p ord k
abbrev OrdinaryRelayResource := (Relay.resource (ofOrdinary p)).Wire

local notation "seedWidth" => OrdinaryRelayResource p
local notation "scopies" => OrdinarySeedCopies p
local notation "rcopies" => OrdinarySuccessorCopies p k

/-- The placed round preparation leaves the permanent resource suffix
empty until the entry performs its transfer. -/
def ordinaryReadyRounds : Program (Fin (routedPreparationWidth ops n)) :=
  (parallel (preparationFamilyProgram ops n) ([] : Program (Fin permWidth))).map
    (Layer.rename finSumFinEquiv.toEmbedding)

def ordinaryReadySeed : Program (ordinaryCollectedOriginExtra p k) :=
  parallel (parallel (Relay.prep (ofOrdinary p)) ([] : Program scopies)) ([] : Program rcopies)

/-- The initial resource bank and every genuine round preparation can be
run together. The old logical input and elimination copies are untouched. -/
def ordinaryCollectedPreparation : Program ambient :=
  parallel (ordinaryReadyRounds p ord k) (ordinaryReadySeed p k)

/-- A fixed bound since all actual round operands have degree at most 12. -/
def collectedPreparationDepth : ℕ := max 72 (62 + catDepth 12)

theorem ordinaryReadyRounds_depth : depth (ordinaryReadyRounds p ord k) ≤ 62 + catDepth 12 := by
  have d := (preparationFamily_exact ops n (NativeBank.basis fun _ => false)).1
  rw [show max 12 5 = 12 by decide] at d
  change ((parallel (preparationFamilyProgram ops n) ([] : Program (Fin permWidth))).map _).length ≤ _
  rw [List.length_map]
  change depth (parallel (preparationFamilyProgram ops n) ([] : Program (Fin permWidth))) ≤ _
  rw [parallel_depth]
  simpa only [depth,List.length_nil,Nat.max_zero] using d

theorem ordinaryReadySeed_depth : depth (ordinaryReadySeed p k) ≤ 72 := by
  unfold ordinaryReadySeed
  rw [parallel_depth,parallel_depth]
  simp only [depth,List.length_nil,Nat.max_zero]
  exact Relay.prep_depth (ofOrdinary p)

theorem ordinaryCollectedPreparation_depth : depth (ordinaryCollectedPreparation p ord k) ≤ collectedPreparationDepth := by
  rw [ordinaryCollectedPreparation,parallel_depth]
  exact max_le_max (ordinaryReadyRounds_depth p ord k) (ordinaryReadySeed_depth p k) |>.trans_eq (max_comm ..)

/-- The untouched part of the collected register at the input, in physical
order: staging work, permanent resource sites, then relay and copy sites. -/
abbrev OrdinaryCollectedInitWork :=
  ((Σ i : Fin k, Fin (preparationBlockWidth ops i)) ⊕ Fin permWidth) ⊕ ordinaryCollectedOriginExtra p k

def ordinaryCollectedInitLayout : Fin n ⊕ OrdinaryCollectedInitWork p ord k ≃ ambient :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (preparationFamilyLayout ops n) (Equiv.refl _)).trans finSumFinEquiv)) (Equiv.refl _))

/-- What the actual batch produces before the resource transfer. -/
def ordinaryCollectedPrepared (ψ : Ket (Fin n)) : Ket ambient :=
  let χ := productKet fun i => (ops i).outputResource
  let staged := relabel (preparedResourceFamilyLayout ops n)
    (tensor ψ (tensor χ (NativeBank.basis fun _ => false)))
  let routed := relabel finSumFinEquiv (tensor staged (NativeBank.basis fun _ : Fin permWidth => false))
  let seed := tensor (run (Relay.prep (ofOrdinary p)) (NativeBank.basis fun _ => false))
    (NativeBank.basis fun _ : scopies => false)
  tensor routed (tensor seed (NativeBank.basis fun _ : rcopies => false))

private theorem collected_relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (φ : Ket A) :
    relabel (e.trans f) φ = relabel f (relabel e φ) := rfl

private theorem collected_relabel_sum {A B C D : Type} (e : A ≃ B) (f : C ≃ D) (φ : Ket A) (ξ : Ket C) :
    relabel (e.sumCongr f) (tensor φ ξ) = tensor (relabel e φ) (relabel f ξ) := rfl

private theorem collected_relabel_refl {A : Type} (φ : Ket A) : relabel (Equiv.refl A) φ = φ := rfl

private theorem collected_relabel_assoc {A B C : Type} (φ : Ket A) (ξ : Ket B) (η : Ket C) :
    relabel (Equiv.sumAssoc A B C).symm (tensor φ (tensor ξ η)) = tensor (tensor φ ξ) η := by
  funext x
  exact (mul_assoc _ _ _).symm

theorem ordinaryCollectedInitLayout_zero (ψ : Ket (Fin n)) :
    relabel (ordinaryCollectedInitLayout p ord k) (cleanInput ψ) =
      tensor (relabel finSumFinEquiv (tensor
        (relabel (preparationFamilyLayout ops n) (cleanInput ψ))
        (NativeBank.basis fun _ : Fin permWidth => false)))
        (tensor (tensor (NativeBank.basis fun _ : seedWidth => false)
          (NativeBank.basis fun _ : scopies => false)) (NativeBank.basis fun _ : rcopies => false)) := by
  let staged := NativeBank.basis (fun _ : (Σ i : Fin k, Fin (preparationBlockWidth ops i)) => false)
  let permanent := NativeBank.basis (fun _ : Fin permWidth => false)
  let relay := NativeBank.basis (fun _ : seedWidth => false)
  let seedCopies := NativeBank.basis (fun _ : scopies => false)
  let copies := NativeBank.basis (fun _ : rcopies => false)
  have allZero : NativeBank.basis (fun _ : OrdinaryCollectedInitWork p ord k => false) =
      tensor (tensor staged permanent) (tensor (tensor relay seedCopies) copies) := by
    simp only [staged,permanent,relay,seedCopies,copies,tensor_zero_basis]
  rw [clean_tensor,clean_tensor,allZero]
  change relabel _ (tensor ψ (tensor (tensor staged permanent) (tensor (tensor relay seedCopies) copies))) = _
  simp only [ordinaryCollectedInitLayout,collected_relabel_trans,collected_relabel_sum,
    collected_relabel_refl,collected_relabel_assoc]
  rfl

/-- Exact forward preparation, before entry, with zero future copy wires. -/
theorem ordinaryCollectedPreparation_exact (ψ : Ket (Fin n)) :
    run (ordinaryCollectedPreparation p ord k) (relabel (ordinaryCollectedInitLayout p ord k) (cleanInput ψ)) =
      ordinaryCollectedPrepared p ord k ψ := by
  rw [ordinaryCollectedInitLayout_zero,ordinaryCollectedPreparation,parallel_run,ordinaryReadySeed,
    parallel_run,parallel_run,run_nil,run_nil,ordinaryReadyRounds,rename_run,parallel_run,run_nil,
    clean_tensor,(preparationFamily_exact ops n ψ).2]
  rfl

/-- The same preparation geometry is used in reverse. No new resource
wire is needed for these inverse clocks. -/
def ordinaryCollectedUnprepare : Program ambient := InversePaddedNative.program (ordinaryCollectedPreparation p ord k)

theorem ordinaryCollectedUnprepare_depth :
    depth (ordinaryCollectedUnprepare p ord k) ≤ 4*collectedPreparationDepth := by
  rw [ordinaryCollectedUnprepare,InversePaddedNative.program_depth]
  exact Nat.mul_le_mul_left _ (ordinaryCollectedPreparation_depth p ord k)

theorem ordinaryCollectedUnprepare_exact (ψ : Ket (Fin n)) :
    run (ordinaryCollectedUnprepare p ord k) (ordinaryCollectedPrepared p ord k ψ) =
      relabel (ordinaryCollectedInitLayout p ord k) (cleanInput ψ) := by
  rw [← ordinaryCollectedPreparation_exact p ord k ψ,ordinaryCollectedUnprepare,InversePaddedNative.program_cancel]

section MatchedRestoration

open Paper.Restoration

variable {L F R V A : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- A common collected chart suffices for the paper's restoration. The
forward identity must share one transcript on the whole flagged input
register. The supplied reverse only needs to recover the prepared state
on that same sector. The actual physical preparation is then inverted
without adding any work wires. -/
theorem restoreMatchedCollected
    (p : Program L) (label : L → Flags F) (e : (L ⊕ Flags F) ⊕ R ≃ V)
    (prep core recover : Program V) (η : Ket R) (boundary : Program (L ⊕ A))
    (branch : ∀ φ : Ket (L ⊕ Flags F),
      run core (run prep (relabel e (cleanInput φ))) = relabel e (tensor (FlagEncoding.action label p φ) η))
    (recoverExact : ∀ φ : Ket (L ⊕ Flags F),
      run recover (run core (run prep (relabel e (cleanInput φ)))) = run prep (relabel e (cleanInput φ)))
    (boundaryExact : Clean boundary (run (cliffordPart p))) :
    let forward := (prep ++ core).map (Layer.rename e.symm.toEmbedding)
    let reverse := (recover ++ InversePaddedNative.program prep).map (Layer.rename e.symm.toEmbedding)
    Clean (withInverse forward reverse boundary) (run p) ∧
      depth (withInverse forward reverse boundary) =
        6 + depth prep + depth core + depth recover + 4*depth prep + max (depth boundary) 6 := by
  intro forward reverse
  have forth (φ : Ket (L ⊕ Flags F)) :
      run forward (cleanInput φ) = relabel e.symm (run core (run prep (relabel e (cleanInput φ)))) := by
    change run ((prep ++ core).map (Layer.rename e.symm.toEmbedding)) (cleanInput φ) = _
    conv_lhs => arg 2; rw [← Kernels.relabel_symm_relabel e (cleanInput φ)]
    rw [rename_run,run_append]
  have dilation : Dilation forward label p η := by
    intro φ
    rw [forth,branch,Kernels.relabel_symm_relabel]
  have undo (φ : Ket (L ⊕ Flags F)) : run reverse (run forward (cleanInput φ)) = cleanInput φ := by
    rw [forth]
    change run ((recover ++ InversePaddedNative.program prep).map (Layer.rename e.symm.toEmbedding)) _ = _
    rw [rename_run,run_append,recoverExact,InversePaddedNative.program_cancel,Kernels.relabel_symm_relabel]
  refine ⟨dilation.clean_with_inverse undo boundary boundaryExact,?_⟩
  rw [withInverse_depth]
  have inverseDepth := InversePaddedNative.program_depth prep
  simp only [forward,reverse,depth,List.length_map,List.length_append] at inverseDepth ⊢
  omega

/-- An emitted padded native inverse always satisfies the recovery premise.
Specialized reverse stages can use `restoreMatchedCollected` directly to
replace this four-per-clock charge by their own exact depths. -/
theorem restoreMatchedCollected_padded
    (p : Program L) (label : L → Flags F) (e : (L ⊕ Flags F) ⊕ R ≃ V)
    (prep core : Program V) (η : Ket R) (boundary : Program (L ⊕ A))
    (branch : ∀ φ : Ket (L ⊕ Flags F),
      run core (run prep (relabel e (cleanInput φ))) = relabel e (tensor (FlagEncoding.action label p φ) η))
    (boundaryExact : Clean boundary (run (cliffordPart p))) :
    let forward := (prep ++ core).map (Layer.rename e.symm.toEmbedding)
    let reverse := (InversePaddedNative.program core ++ InversePaddedNative.program prep).map
      (Layer.rename e.symm.toEmbedding)
    Clean (withInverse forward reverse boundary) (run p) ∧
      depth (withInverse forward reverse boundary) = 6+5*(depth prep+depth core)+max (depth boundary) 6 := by
  intro forward reverse
  obtain ⟨clean,dep⟩ := restoreMatchedCollected p label e prep core (InversePaddedNative.program core) η boundary
    branch (fun _ => InversePaddedNative.program_cancel core _) boundaryExact
  refine ⟨clean,?_⟩
  rw [InversePaddedNative.program_depth] at dep
  calc
    _ = _ := dep
    _ = _ := by omega

end MatchedRestoration

end

end DepthReduction.Uniform.TerminalMergeReceiver
