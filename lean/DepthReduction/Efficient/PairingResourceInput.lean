module

public import DepthReduction.Efficient.PairingRows

/-! # Choi state replacement in a native pairing layout

A replacement resource occupies exactly the existing physical Choi wires.
Basis terms outside these registers are clean before the native relay,
slot and write stages.
-/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank FamilyPreparation OccurrenceGraph
open Preparation.SiteReadout
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Full physical Choi state at a site. -/
def resourceKet (κ : Amplitudes) : (n : ℕ) → Ket (ChoiBits n)
  | 0 => fun _ => 1
  | k+1 => Efficient.Factory.siteState (κ k)

theorem resourceKet_paper (n : ℕ) :
    resourceKet Efficient.Factory.paperAmplitude n = signKet n := by
  cases n with
  | zero => rfl
  | succ k => exact Efficient.Factory.paper_siteState k

theorem resourceKet_tuple (κ : Amplitudes) (n : ℕ) (t : SignTuple n) :
    resourceKet κ n (signTupleWord n t) = resourceEntry κ n t.1 t.2 := by
  cases n <;> rfl

theorem resourceKet_support (κ : Amplitudes) :
    ∀ n (w : ChoiBits n → Bool), resourceKet κ n w ≠ 0 → w ∈ Set.range (signTupleWord n)
  | 0, _w, _ => ⟨⟨(fun i => nomatch i),fun _ => 0⟩,funext fun i => nomatch i⟩
  | _+1, w, h => Efficient.Factory.siteState_supported _ w h

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- Round register populated with one independent resource at each Choi site. -/
def resourceProduct (κ : Amplitudes) (a : Fresh ps cut → Bool) : ℂ :=
  (∏ v : Site ps, resourceKet κ (term ps v).length (sample ps cut a v)) *
    if ∀ q ∉ Set.range (choiAddress ps cut), a q = false then 1 else 0

theorem resourceProduct_clean (κ : Amplitudes) (a : Fresh ps cut → Bool)
    (h : resourceProduct ps cut κ a ≠ 0) {q : Fresh ps cut}
    (outside : q ∉ Set.range (choiAddress ps cut)) : a q = false := by
  unfold resourceProduct at h
  split at h
  · rename_i clean
    exact clean q outside
  · simp at h

theorem resourceProduct_paper (a : Fresh ps cut → Bool) :
    resourceProduct ps cut Efficient.Factory.paperAmplitude a = signProduct ps cut a := by
  by_cases h : signProduct ps cut a = 0
  · rw [h]
    by_contra nz
    have inside : sampleWord ps cut (sample ps cut a) = a := by
      funext w
      by_cases hit : w ∈ Set.range (choiAddress ps cut)
      · obtain ⟨⟨v,q⟩,rfl⟩ := hit
        exact sample_at ps cut _ v q
      · rw [sample_else ps cut _ hit,resourceProduct_clean ps cut _ a nz hit]
    apply nz
    have outside : ∀ q ∉ Set.range (choiAddress ps cut), a q = false :=
      fun q free => resourceProduct_clean ps cut _ a nz free
    simp only [resourceProduct,resourceKet_paper,ite_eq_left outside,mul_one]
    exact (sample_weight ps cut (sample ps cut a)).symm.trans (congrArg (signProduct ps cut) inside |>.trans h)
  · have inside := sample_support ps cut a h
    have outside : ∀ q ∉ Set.range (choiAddress ps cut), a q = false := by
      intro q free
      rw [← congrFun inside q, sample_else ps cut _ free]
    simp only [resourceProduct,resourceKet_paper,ite_eq_left outside,mul_one]
    exact (sample_weight ps cut (sample ps cut a)).symm.trans (congrArg (signProduct ps cut) inside)

def tupleWeight (κ : Amplitudes) (t : SignTuples ps) : ℂ :=
  ∏ v : Site ps, resourceEntry κ (term ps v).length (t v).1 (t v).2

private def tupleAddress : SignTuples ps ↪ (Fresh ps cut → Bool) where
  toFun t := sampleWord ps cut (tupleSamples ps t)
  inj' := by
    intro x y h
    apply (tupleSamples ps).injective
    funext v q
    exact (sample_at ps cut _ v q).symm.trans ((congrFun h (choiAddress ps cut ⟨v,q⟩)).trans
      (sample_at ps cut _ v q))

private theorem tuple_address_weight (κ : Amplitudes) (t : SignTuples ps) :
    resourceProduct ps cut κ (tupleAddress ps cut t) = tupleWeight ps κ t := by
  have s : sample ps cut (tupleAddress ps cut t) = tupleSamples ps t :=
    funext fun v => funext fun q => sample_at ps cut _ v q
  have clean : ∀ q ∉ Set.range (choiAddress ps cut), tupleAddress ps cut t q = false :=
    fun q off => sample_else ps cut _ off
  unfold resourceProduct
  rw [s,ite_eq_left clean,mul_one]
  exact Finset.prod_congr rfl fun v _ => resourceKet_tuple κ _ (t v)

private theorem resourceProduct_support (κ : Amplitudes) (a : Fresh ps cut → Bool)
    (h : resourceProduct ps cut κ a ≠ 0) : a ∈ Set.range (tupleAddress ps cut) := by
  have prod : (∏ v : Site ps, resourceKet κ (term ps v).length (sample ps cut a v)) ≠ 0 :=
    (mul_ne_zero_iff.mp h).1
  choose t eq using fun v => resourceKet_support κ _ (sample ps cut a v)
    (Finset.prod_ne_zero_iff.mp prod v (Finset.mem_univ v))
  refine ⟨t,funext fun w => ?_⟩
  by_cases hit : w ∈ Set.range (choiAddress ps cut)
  · obtain ⟨⟨v,q⟩,rfl⟩ := hit
    exact (sample_at ps cut _ v q).trans (congrFun (eq v) q)
  · exact (sample_else ps cut _ hit).trans (resourceProduct_clean ps cut κ a h hit).symm

/-- Expand the actual Choi resources over their occupied tuple words. -/
theorem sum_resourceTuples (κ : Amplitudes) (f : (Fresh ps cut → Bool) → ℂ) :
    (∑ a, resourceProduct ps cut κ a * f a) =
      ∑ t : SignTuples ps, tupleWeight ps κ t * f (sampleWord ps cut (tupleSamples ps t)) := by
  classical
  let e := tupleAddress ps cut
  have only := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
    (f := fun a => resourceProduct ps cut κ a * f a) (by
      intro a _ away
      by_cases eq : resourceProduct ps cut κ a = 0
      · simp [eq]
      · obtain ⟨t,h⟩ := resourceProduct_support ps cut κ a eq
        exact False.elim (away (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,h⟩)))
  rw [← only,Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg (· * f (e t)) (tuple_address_weight ps cut κ t)


end
end DepthReduction.Pairing.RoundLayout
