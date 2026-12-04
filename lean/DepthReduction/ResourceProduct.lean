module

public import DepthReduction.PreparedWrites

/-! # Scalar products of the native resources on their common named register -/

@[expose] public section
namespace DepthReduction.Circuit.FamilyPreparation
open NativeBank
noncomputable section
variable {I B : Type} (W : I → Type) [∀ i, DecidableEq (W i)]

omit [∀ i, DecidableEq (W i)] in
theorem product_value (ids : List I) (φ : (i : I) → Ket (W i)) (x : ((i : I) × W i) → Bool) :
    product W φ ids (x ∘ index W ids) = (ids.map (fun i => φ i (fun z => x ⟨i,z⟩))).prod := by
  induction ids with
  | nil => rfl
  | cons i ids ih => exact congrArg (φ i (fun z => x ⟨i,z⟩) * ·) ih

def idleEntry (addr : ((i : I) × W i) ↪ B) (ids : List I) (nd : ids.Nodup) (x y : B → Bool) : ℂ :=
  basis (fun q : Unused W addr ids nd => x q.val) (fun q => y q.val)

variable [DecidableEq B]
def entry (addr : ((i : I) × W i) ↪ B) (ids : List I) (nd : ids.Nodup) (p : (i : I) → Program (W i))
    (x y : B → Bool) : ℂ :=
  (ids.map (fun i => run (p i) (basis (fun z => x (addr ⟨i,z⟩))) (fun z => y (addr ⟨i,z⟩)))).prod *
    idleEntry W addr ids nd x y

theorem program_entry (addr : ((i : I) × W i) ↪ B) (ids : List I) (nd : ids.Nodup) (p : (i : I) → Program (W i))
    (x y : B → Bool) : run (program W addr ids nd p) (basis x) y = entry W addr ids nd p x y := by
  rw [program_basis]
  apply congrArg (· * idleEntry W addr ids nd x y)
    (product_value W ids (fun i => run (p i) (basis fun z => x (addr ⟨i,z⟩))) (y ∘ addr))

end
end DepthReduction.Circuit.FamilyPreparation

namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank FamilyPreparation
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def signProduct (t : Fresh ps cut → Bool) : ℂ :=
  let ids := siteIndices ps
  (ids.map (fun v => localStates (OccurrenceGraph.term ps v).length (fun w => t (siteRegisters ps cut ⟨v,w⟩)))).prod *
    idleEntry (siteFamily ps) (siteRegisters ps cut) ids (Finset.nodup_toList _) (fun _ => false) t

theorem sign_product (x : Fresh ps cut → Bool) : siteState ps cut x = signProduct ps cut x := by
  rw [← siteStage_exact]
  have h := program_entry (siteFamily ps) (siteRegisters ps cut) (siteIndices ps) (Finset.nodup_toList _)
    (fun v => siteProgram (OccurrenceGraph.term ps v).length) (fun _ => false) x
  simpa only [siteStage,entry,siteProgram_exact,signProduct] using h

def copyProduct (x y : Fresh ps cut → Bool) : ℂ :=
  entry (RawBlock ps cut) (rawBlocks ps cut) (List.finRange _) (List.nodup_finRange _) (localProbe ps cut) x y

def slotProduct (x y : Fresh ps cut → Bool) : ℂ :=
  entry (blockFamily ps cut) (blockRegisters ps cut) (List.finRange _) (List.nodup_finRange _)
    (fun b => Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) x y

private theorem matrix_sum {W : Type} [DecidableEq W] [Fintype W] (p : Program W) (φ : Ket W) (y : W → Bool) :
    run p φ y = ∑ x, φ x * run p (basis x) y := by
  classical
  have exp : φ = ∑ x, φ x • basis x := by funext z; simp [basis,mul_ite,Finset.sum_apply]
  conv_lhs => rw [← linearRun_apply,exp,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply]

/-- Each sum ranges over actual shared wire values. Unallocated qubits give
spectator deltas; all local Choi, copy, odd-H, shear and slot preparations
contribute their exact native matrix entries on the named site or block. -/
theorem resource_product (y : Fresh ps cut → Bool) :
    beforeWrite ps cut y = ∑ b, (∑ a, signProduct ps cut a * copyProduct ps cut a b) * slotProduct ps cut b y := by
  rw [beforeWrite,matrix_sum]
  apply Finset.sum_congr rfl; intro b _
  apply congrArg₂ (· * ·)
  · rw [matrix_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [sign_product]
    exact congrArg (signProduct ps cut a * ·) (program_entry _ _ _ _ _ a b)
  · exact program_entry _ _ _ _ _ b y

end
end DepthReduction.Pairing.RoundLayout
