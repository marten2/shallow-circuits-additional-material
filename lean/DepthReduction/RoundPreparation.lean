module

public import DepthReduction.RoundLayout
public import DepthReduction.FamilyPreparation
public import DepthReduction.ResourceBanks

/-! # Native block and Choi preparations on the physical round register -/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank OccurrenceGraph Catalyst
set_option synthInstance.maxSize 2048
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev SitePart (n : ℕ) := ChoiBits n ⊕ SiteWork n

noncomputable instance sitePartEq : (n : ℕ) → DecidableEq (SitePart n)
  | 0 => inferInstanceAs (DecidableEq (Empty ⊕ Empty))
  | k+1 => inferInstanceAs (DecidableEq (SignResource.Physical k ⊕ (SignResource.SeedBit k ⊕ SignResource.Work k)))

noncomputable def siteProgram : (n : ℕ) → Program (SitePart n)
  | 0 => []
  | k+1 => (SignResource.prepare k).map (Layer.rename (signLayout k).toEmbedding)

theorem siteProgram_depth (n d : ℕ) (h : n ≤ d) : depth (siteProgram n) ≤ SignResource.depthBudget d := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    change (List.map _ _).length ≤ _
    rw [List.length_map]
    exact Finset.le_sup (f := fun k => depth (SignResource.prepare k)) (Finset.mem_range.mpr (by omega))

noncomputable def localStates : (n : ℕ) → Ket (SitePart n)
  | 0 => basis fun _ => false
  | k+1 => relabel (signLayout k) (cleanInput (tensor (basis fun _ : SignResource.SeedBit k => false) (SignResource.state k)))

theorem site_vacuum (k : ℕ) : basis (fun _ : SitePart (k+1) => false) =
    relabel (signLayout k) (cleanInput (cleanInput (A := SignResource.Physical k)
      (basis fun _ : SignResource.SeedBit k => false))) := by
  let e := signLayout k
  rw [clean_tensor,clean_tensor,← tensor_basis,← tensor_basis]
  change basis _ = relabel e (basis _)
  have z : Sum.elim (Sum.elim (fun _ : SignResource.SeedBit k => false) (fun _ : SignResource.Physical k => false))
      (fun _ : SignResource.Work k => false) = (fun _ => false) := by
    funext q; rcases q with (_|_)|_ <;> rfl
  rw [z]
  funext w
  unfold relabel basis
  have test : (w ∘ e = fun _ => false) ↔ w = fun _ => false := by
    constructor
    · intro h; funext i; simpa using congrFun h (e.symm i)
    · rintro rfl; rfl
  simp [test]

theorem siteProgram_exact (n : ℕ) : run (siteProgram n) (basis fun _ => false) = localStates n := by
  cases n with
  | zero => rfl
  | succ k =>
    let e := signLayout k
    have vac := site_vacuum k
    rw [vac]
    change run ((SignResource.prepare k).map (Layer.rename e.toEmbedding)) _ = _
    rw [rename_run,SignResource.prepare_exact]
    rfl

noncomputable instance freshEq : DecidableEq (Fresh ps cut) := Classical.decEq _

abbrev blockFamily (b : PairIndex ps) := BlockBits ps cut b ⊕ BlockWork ps cut b
abbrev siteFamily (v : Site ps) := SitePart (term ps v).length

noncomputable instance blockFamilyEq (b : PairIndex ps) : DecidableEq (blockFamily ps cut b) := by
  unfold blockFamily BlockBits BlockWork
  infer_instance

noncomputable def blockStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (blockFamily ps cut) (blockRegisters ps cut)
    (List.finRange _) (List.nodup_finRange _)
    (fun b => Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b))

/-- Undo one site preparation on its own wires. -/
noncomputable def unsiteProgram : (n : ℕ) → Program (SitePart n)
  | 0 => []
  | k+1 => (SignResource.unprepare k).map (Layer.rename (signLayout k).toEmbedding)

theorem unsiteProgram_exact (n : ℕ) :
    run (unsiteProgram n) (run (siteProgram n) (basis fun _ => false)) = basis fun _ => false := by
  cases n with
  | zero => rfl
  | succ k =>
    change run ((SignResource.unprepare k).map (Layer.rename (signLayout k).toEmbedding))
      (run ((SignResource.prepare k).map (Layer.rename (signLayout k).toEmbedding)) _) = _
    rw [site_vacuum,rename_run,rename_run,SignResource.unprepare_exact]

theorem unsiteProgram_depth (n d : ℕ) (h : n ≤ d) : depth (unsiteProgram n) ≤ SignResource.undoBudget d := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    change (List.map _ _).length ≤ _
    rw [List.length_map]
    exact Finset.le_sup (f := fun k => depth (SignResource.unprepare k)) (Finset.mem_range.mpr (by omega))

noncomputable def siteIndices := (Finset.univ : Finset (Site ps)).toList

noncomputable def siteStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (siteFamily ps) (siteRegisters ps cut)
    (siteIndices ps) (Finset.nodup_toList _)
    (fun v => siteProgram (term ps v).length)

noncomputable def unsiteStage : Program (Fresh ps cut) :=
  FamilyPreparation.program (siteFamily ps) (siteRegisters ps cut)
    (siteIndices ps) (Finset.nodup_toList _)
    (fun v => unsiteProgram (term ps v).length)

theorem unsiteStage_exact :
    run (unsiteStage ps cut) (run (siteStage ps cut) (basis fun _ => false)) = basis fun _ => false :=
  FamilyPreparation.program_undo _ _ _ _ _ _ _ (fun _ => unsiteProgram_exact _)

theorem unsiteStage_depth (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    depth (unsiteStage ps cut) ≤ SignResource.undoBudget d :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun v _ =>
    unsiteProgram_depth _ _ (arity (ps.get v.1) (List.get_mem ..) (term ps v) (List.get_mem ..)))

theorem blockStage_depth : depth (blockStage ps cut) ≤ Preparation.slottedDepthBound :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun b _ => Preparation.slotted_depth (innerCut ps cut b) (leftSites ps b) (rightSites ps b))

theorem siteStage_depth (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    depth (siteStage ps cut) ≤ SignResource.depthBudget d :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun v _ =>
    siteProgram_depth _ _ (arity (ps.get v.1) (List.get_mem ..) (term ps v) (List.get_mem ..)))

/-- The full coherent tensor of all prepared native site resources, in the
shared register. Every other qubit is in its zero state. -/
noncomputable def siteState : Ket (Fresh ps cut) :=
  let w := siteFamily ps
  let ids := siteIndices ps
  let e := FamilyPreparation.layout w (siteRegisters ps cut) ids (Finset.nodup_toList _)
  relabel e (tensor (FamilyPreparation.product w (fun v => localStates (term ps v).length) ids)
    (basis fun _ => false))

theorem siteStage_exact : run (siteStage ps cut) (basis fun _ => false) = siteState ps cut := by
  have h := FamilyPreparation.program_basis (siteFamily ps) (siteRegisters ps cut)
    (siteIndices ps) (Finset.nodup_toList _) (fun v => siteProgram (term ps v).length)
    (fun _ => false)
  exact h.trans (by simp only [siteProgram_exact,siteState])

/-- The matrix columns of the simultaneous graph, shear and destination-slot
stage, placed on the same wires as the emitted banks. -/
theorem blockStage_basis (x : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    let e := FamilyPreparation.layout (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _)
    run (blockStage ps cut) (basis x) = relabel e (tensor
      (FamilyPreparation.product (blockFamily ps cut) (fun b => run
        (Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
        (basis fun j => x (blockRegisters ps cut ⟨b,j⟩))) ids)
      (basis fun q => x q.val)) :=
  FamilyPreparation.program_basis (blockFamily ps cut) (blockRegisters ps cut) (List.finRange _)
    (List.nodup_finRange _) (fun b => Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) x

end DepthReduction.Pairing.RoundLayout
