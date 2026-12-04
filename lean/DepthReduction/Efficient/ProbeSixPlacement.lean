module

public import DepthReduction.Efficient.ProbeSixGroup
public import DepthReduction.RoundLayout

/-! # Typed placement of six-qubit detectors in a pairing round

The six readout coordinates use their optimized probe names. Selector
copies and compiler scratch are private to each predicate occurrence.
-/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit FamilyPreparation
open Pairing SiteCompiler RoundLayout
open ProbeProgram.Links (Jobs)

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev RoundJob :=
  (b : PairIndex ps) × Jobs (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

def selectors (j : RoundJob ps cut) : List Wire :=
  jobSelectors (innerCut ps cut j.1) (leftSites ps j.1) (rightSites ps j.1) j.2

def name (j : RoundJob ps cut) (p : Ports) : Wire :=
  jobAddress (innerCut ps cut j.1) (leftSites ps j.1) (rightSites ps j.1) j.2 p

theorem name_bank (j : RoundJob ps cut) (p : Ports) :
    (Pairing.owner (name ps cut j p)).bank = 2*j.1.val+1 := by
  change ((rightSites ps j.1).get j.2.1).id.bank = _
  exact site_bank ps (List.get_mem _ j.2.1)

theorem name_injective : Function.Injective
    (fun j : RoundJob ps cut × Ports => name ps cut j.1 j.2) := by
  rintro ⟨⟨b,j⟩,p⟩ ⟨⟨c,k⟩,q⟩ h
  have hbank := congrArg (fun w => (Pairing.owner w).bank) h
  rw [name_bank,name_bank] at hbank
  change 2*b.val+1 = 2*c.val+1 at hbank
  have same : b = c := Fin.ext (by omega)
  subst c
  have hjob : (j,p) = (k,q) :=
    jobs_injective (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))) h
  cases hjob
  rfl

abbrev Control (j : RoundJob ps cut) := Fin (selectors ps cut j).length
abbrev Work (j : RoundJob ps cut) := ProbeSix.Work (List.finRange (selectors ps cut j).length)
abbrev Local (j : RoundJob ps cut) := (Control ps cut j ⊕ Ports) ⊕ Work ps cut j

/-- Keep all existing names and admit the six probe records of every
generated job, including jobs whose routed representation was shorter. -/
def names : Finset Wire :=
  RoundLayout.names ps cut ∪
    ((Finset.univ : Finset (RoundJob ps cut × Ports)).image (fun z => name ps cut z.1 z.2) ∪
      (Finset.univ : Finset (RoundJob ps cut)).biUnion (fun j => (selectors ps cut j).toFinset))

abbrev Named := ↥(names ps cut)
abbrev DetectorPrivate := (j : RoundJob ps cut) × (Control ps cut j ⊕ Work ps cut j)
abbrev Public := Named ps cut ⊕ RoundLayout.Private ps cut
abbrev Physical := Public ps cut ⊕ DetectorPrivate ps cut

noncomputable instance publicEq : DecidableEq (Public ps cut) := Classical.decEq _
noncomputable instance detectorEq : DecidableEq (DetectorPrivate ps cut) := Classical.decEq _
noncomputable instance physicalEq : DecidableEq (Physical ps cut) :=
  inferInstanceAs (DecidableEq (Public ps cut ⊕ DetectorPrivate ps cut))

def oldWire : RoundLayout.Fresh ps cut ↪ Physical ps cut where
  toFun
    | .inl w => .inl (.inl ⟨w.val,Finset.mem_union_left _ w.property⟩)
    | .inr w => .inl (.inr w)
  inj' := by
    intro a b h
    rcases a with a|a <;> rcases b with b|b
    · have hval : a.val = b.val := congrArg (fun w : Named ps cut => (w : Wire))
        (Sum.inl.inj (Sum.inl.inj h))
      exact congrArg Sum.inl (Subtype.ext hval)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))

def portWire : (RoundJob ps cut × Ports) ↪ Named ps cut where
  toFun z := ⟨name ps cut z.1 z.2,Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))⟩
  inj' := fun _ _ h => name_injective ps cut (congrArg Subtype.val h)

def splitLocal :
    ((j : RoundJob ps cut) × Local ps cut j) ≃
      (RoundJob ps cut × Ports) ⊕ DetectorPrivate ps cut where
  toFun
    | ⟨j,.inl (.inl s)⟩ => .inr ⟨j,.inl s⟩
    | ⟨j,.inl (.inr p)⟩ => .inl (j,p)
    | ⟨j,.inr w⟩ => .inr ⟨j,.inr w⟩
  invFun
    | .inl (j,p) => ⟨j,.inl (.inr p)⟩
    | .inr ⟨j,.inl s⟩ => ⟨j,.inl (.inl s)⟩
    | .inr ⟨j,.inr w⟩ => ⟨j,.inr w⟩
  left_inv := by rintro ⟨j,(s|p)|w⟩ <;> rfl
  right_inv := by rintro (⟨j,p⟩|⟨j,s|w⟩) <;> rfl

def embed : ((j : RoundJob ps cut) × Local ps cut j) ↪ Physical ps cut :=
  (splitLocal ps cut).toEmbedding.trans
    (Function.Embedding.sumMap ((portWire ps cut).trans Function.Embedding.inl) (Function.Embedding.refl _))

theorem embed_port (j : RoundJob ps cut) (p : Ports) :
    embed ps cut ⟨j,.inl (.inr p)⟩ = .inl (.inl (portWire ps cut (j,p))) := rfl

theorem embed_selector (j : RoundJob ps cut) (p : Control ps cut j) :
    embed ps cut ⟨j,.inl (.inl p)⟩ = .inr ⟨j,.inl p⟩ := rfl

theorem embed_work (j : RoundJob ps cut) (w : Work ps cut j) :
    embed ps cut ⟨j,.inr w⟩ = .inr ⟨j,.inr w⟩ := rfl

def selectorSource (j : RoundJob ps cut) (p : Control ps cut j) : Named ps cut :=
  ⟨(selectors ps cut j).get p,Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr (List.get_mem ..)⟩))⟩

def copySource : DetectorPrivate ps cut → Option (Public ps cut)
  | ⟨j,.inl p⟩ => some (.inl (selectorSource ps cut j p))
  | ⟨_,.inr _⟩ => none

/-- Fan out every available named selector to its private detector copies. -/
def copyLayer : Layer (Physical ps cut) :=
  Scatter.layer (copySource ps cut)

theorem copy_exact (ψ : Ket (Physical ps cut)) (x : Physical ps cut → Bool) :
    run [copyLayer ps cut] ψ x = ψ (Scatter.copyWord (copySource ps cut) x) := by
  rw [run_singleton,copyLayer,Scatter.layer_act]

theorem copy_selector_zero (x : Physical ps cut → Bool) (j : RoundJob ps cut) (p : Control ps cut j)
    (zero : x (embed ps cut ⟨j,.inl (.inl p)⟩) = false) :
    Scatter.copyWord (copySource ps cut) x (embed ps cut ⟨j,.inl (.inl p)⟩) =
      x (.inl (.inl (selectorSource ps cut j p))) := by
  simp [Scatter.copyWord,embed_selector,copySource,Function.comp_apply] at zero ⊢
  rw [zero,Bool.false_xor]

def jobs : List (RoundJob ps cut) := Finset.univ.toList

theorem jobs_nodup : (jobs ps cut).Nodup := Finset.nodup_toList _

abbrev Unused := FamilyPreparation.Unused (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)

def layout := FamilyPreparation.layout (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)

def localReadout (j : RoundJob ps cut) : Program (Local ps cut j) :=
  runReadout (List.finRange (selectors ps cut j).length)

def readout : Program (Physical ps cut) :=
  FamilyPreparation.program (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
    (localReadout ps cut)

theorem readout_depth : depth (readout ps cut) ≤ 10 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => (runReadout_depth _).le)

theorem readout_exact (χ : (j : RoundJob ps cut) → Ket (Local ps cut j)) (φ : Ket (Unused ps cut)) :
    run (readout ps cut) (relabel (layout ps cut) (tensor (product (Local ps cut) χ (jobs ps cut)) φ)) =
      relabel (layout ps cut) (tensor
        (product (Local ps cut) (fun j => run (localReadout ps cut j) (χ j)) (jobs ps cut)) φ) :=
  FamilyPreparation.program_exact _ _ _ _ _ _ _

end

end DepthReduction.Efficient.ProbeSix.Placement
