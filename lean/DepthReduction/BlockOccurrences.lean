module

public import DepthReduction.RoundLayout
public import DepthReduction.SiteReadoutPartition

/-! # Reindexing block sites by occurrences of the source banks -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank OccurrenceGraph Preparation.SiteReadout
noncomputable section
variable {A : Type} (ps : List (Poly A))

abbrev BlockSite := (b : PairIndex ps) × Index (leftSites ps b) (rightSites ps b)

theorem bank_bound {j : ℕ} (i : Fin (sitesAt ps j).length) : j < ps.length := by
  by_contra! outside
  have h := i.isLt
  simp [sitesAt,number,bankAt,List.getElem?_eq_none outside] at h

def bankOccurrence {j : ℕ} (i : Fin (sitesAt ps j).length) : Site ps :=
  let h := bank_bound ps i
  ⟨⟨j,h⟩,⟨i.val,by simpa [sitesAt,number,bankAt,List.getElem?_eq_getElem h] using i.isLt⟩⟩

theorem bankOccurrence_old {j : ℕ} (i : Fin (sitesAt ps j).length) :
    oldSite ps (bankOccurrence ps i) = (sitesAt ps j).get i := by
  rw [List.get_eq_getElem]
  simp only [sitesAt,number,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  have h := bank_bound ps i
  change oldSite ps (bankOccurrence ps i) = (⟨⟨j,i.val⟩, (bankAt ps j)[i.val]'_⟩ : OldSite A)
  have eq : bankAt ps j = ps[j] := by simp [bankAt,List.getElem?_eq_getElem h]
  simp [eq,oldSite,siteId,term,bankOccurrence]

def occurrenceOf : BlockSite ps → Site ps
  | ⟨_,.inl i⟩ => bankOccurrence ps i
  | ⟨_,.inr i⟩ => bankOccurrence ps i

private theorem occurrence_pair (q : BlockSite ps) : (occurrenceOf ps q).1.val / 2 = q.1.val := by
  obtain ⟨b,i|i⟩ := q
  · change 2*b.val / 2 = b.val; omega
  · change (2*b.val+1) / 2 = b.val; omega

theorem occurrence_injective : Function.Injective (occurrenceOf ps) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have bc : b = c := Fin.ext ((occurrence_pair ps ⟨b,i⟩).symm.trans ((congrArg (fun v : Site ps => v.1.val/2) h).trans (occurrence_pair ps ⟨c,j⟩)))
  subst c
  have same := congrArg (fun v : Site ps => v.1.val) h
  have idx := congrArg (fun v : Site ps => v.2.val) h
  cases i with
  | inl i =>
    cases j with
    | inl j => obtain rfl : i = j := Fin.ext idx; rfl
    | inr j => change 2*b.val = 2*b.val+1 at same; omega
  | inr i =>
    cases j with
    | inr j => obtain rfl : i = j := Fin.ext idx; rfl
    | inl j => change 2*b.val+1 = 2*b.val at same; omega

theorem occurrence_surjective : Function.Surjective (occurrenceOf ps) := by
  rintro ⟨j,i⟩
  let b : PairIndex ps := ⟨j.val/2,by have := j.isLt; omega⟩
  have lift (k : ℕ) (eq : k = j.val) : i.val < (sitesAt ps k).length := by
    subst k; simp [sitesAt,number,bankAt]
  have same (k : ℕ) (eq : k = j.val) : bankOccurrence ps (⟨i.val,lift k eq⟩ : Fin (sitesAt ps k).length) = ⟨j,i⟩ := by
    apply (siteId_injective ps)
    change (⟨k,i.val⟩ : SiteId) = ⟨j.val,i.val⟩
    rw [eq]
  by_cases even : j.val % 2 = 0
  · have eq : 2*b.val = j.val := by dsimp [b]; omega
    exact ⟨⟨b,.inl ⟨_,lift _ eq⟩⟩,same _ eq⟩
  · have eq : 2*b.val+1 = j.val := by dsimp [b]; omega
    exact ⟨⟨b,.inr ⟨_,lift _ eq⟩⟩,same _ eq⟩

def blockOccurrence : BlockSite ps ≃ Site ps :=
  Equiv.ofBijective _ ⟨occurrence_injective ps,occurrence_surjective ps⟩

theorem prod_occurrences {M : Type} [CommMonoid M] (f : Site ps → M) :
    (∏ b : PairIndex ps, ∏ i : Index (leftSites ps b) (rightSites ps b), f (occurrenceOf ps ⟨b,i⟩)) =
      ∏ v : Site ps, f v := by
  exact (Fintype.prod_sigma (fun q : BlockSite ps => f (occurrenceOf ps q))).symm.trans ((blockOccurrence ps).prod_comp f)

end
end DepthReduction.Pairing.RoundLayout
