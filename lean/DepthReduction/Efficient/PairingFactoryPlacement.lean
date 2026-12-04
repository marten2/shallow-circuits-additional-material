module

public import DepthReduction.Efficient.PairingResourceInput
public import DepthReduction.Efficient.FactoryPlacement

/-! # Pairing resources with separately allocated factory scratch

The extra registers have one copy of the required private work per site.
The preexisting pairing layout and its Choi addresses are reused.
-/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank FamilyPreparation OccurrenceGraph

noncomputable section

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)
variable (extra : ℕ → Type) [∀ n, DecidableEq (extra n)]

abbrev FactoryExtra := (v : Site ps) × extra (term ps v).length

abbrev FactorySite (v : Site ps) := SitePart (term ps v).length ⊕ extra (term ps v).length

noncomputable instance factoryExtraEq : DecidableEq (FactoryExtra ps extra) := inferInstance
noncomputable instance factorySiteEq (v : Site ps) : DecidableEq (FactorySite ps extra v) := inferInstance

def splitFactory : ((v : Site ps) × FactorySite ps extra v) ≃
    ((v : Site ps) × siteFamily ps v) ⊕ FactoryExtra ps extra where
  toFun
    | ⟨v,.inl q⟩ => .inl ⟨v,q⟩
    | ⟨v,.inr q⟩ => .inr ⟨v,q⟩
  invFun
    | .inl ⟨v,q⟩ => ⟨v,.inl q⟩
    | .inr ⟨v,q⟩ => ⟨v,.inr q⟩
  left_inv z := by rcases z with ⟨v,q|q⟩ <;> rfl
  right_inv z := by rcases z with ⟨v,q⟩|⟨v,q⟩ <;> rfl

noncomputable def factoryAddresses :
    ((v : Site ps) × FactorySite ps extra v) ↪ Fresh ps cut ⊕ FactoryExtra ps extra :=
  (splitFactory ps extra).toEmbedding.trans
    ((siteRegisters ps cut).sumMap (Function.Embedding.refl _))

omit [∀ n, DecidableEq (extra n)] in
theorem factoryAddresses_site (v : Site ps) (w : siteFamily ps v) :
    factoryAddresses ps cut extra ⟨v,.inl w⟩ = .inl (siteRegisters ps cut ⟨v,w⟩) := rfl

omit [∀ n, DecidableEq (extra n)] in
theorem factoryAddresses_extra (v : Site ps) (w : extra (term ps v).length) :
    factoryAddresses ps cut extra ⟨v,.inr w⟩ = .inr ⟨v,w⟩ := rfl

noncomputable def factoryStage (p : (v : Site ps) → Program (FactorySite ps extra v)) :
    Program (Fresh ps cut ⊕ FactoryExtra ps extra) :=
  program (FactorySite ps extra) (factoryAddresses ps cut extra)
    (siteIndices ps) (Finset.nodup_toList _) p

theorem factoryStage_depth (p : (v : Site ps) → Program (FactorySite ps extra v)) (d : ℕ)
    (h : ∀ v, depth (p v) ≤ d) : depth (factoryStage ps cut extra p) ≤ d :=
  program_depth _ _ _ _ _ _ (fun v _ => h v)

theorem factoryStage_undo (p u : (v : Site ps) → Program (FactorySite ps extra v))
    (h : ∀ v, run (u v) (run (p v) (basis fun _ => false)) = basis fun _ => false) :
    run (factoryStage ps cut extra u)
      (run (factoryStage ps cut extra p) (basis fun _ => false)) = basis fun _ => false :=
  program_undo _ _ _ _ _ _ _ h

open scoped Classical in
private theorem zero_factors {I : Type} [Fintype I] {F : I → Type} (x : (i : I) → F i → Bool) :
    (∏ i : I, basis (fun _ : F i => false) (x i)) =
      if ∀ i f, x i f = false then (1 : ℂ) else 0 := by
  classical
  have each (i : I) : x i = (fun _ => false) ↔ ∀ f, x i f = false := funext_iff
  by_cases h : ∀ i f, x i f = false
  · simp [basis, each, h]
  · obtain ⟨i,hi⟩ : ∃ i, ¬ ∀ f, x i f = false := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [basis,each,hi])]
    simp [h]

omit [∀ n, DecidableEq (extra n)] in
private theorem scratch_clean (z : Fresh ps cut ⊕ FactoryExtra ps extra → Bool) :
    (∀ q ∉ Set.range (choiAddress ps cut), z (.inl q) = false) ↔
      (∀ (v : Site ps) (w : SiteWork (term ps v).length),
        z (.inl (siteRegisters ps cut ⟨v,.inr w⟩)) = false) ∧
      (∀ q ∉ Set.range (factoryAddresses ps cut extra), z q = false) := by
  constructor
  · intro h
    constructor
    · intro v w
      apply h
      rintro ⟨⟨u,q⟩,eq⟩
      cases eq
    · rintro (q|⟨v,w⟩) away
      · apply h
        rintro ⟨⟨v,w⟩,rfl⟩
        exact away ⟨⟨v,.inl (.inl w)⟩,rfl⟩
      · exact (away ⟨⟨v,.inr w⟩,rfl⟩).elim
  · rintro ⟨clean,rest⟩ q away
    by_cases hit : q ∈ Set.range (siteRegisters ps cut)
    · obtain ⟨⟨v,w|w⟩,rfl⟩ := hit
      · exact (away ⟨⟨v,w⟩,rfl⟩).elim
      · exact clean v w
    · apply rest
      rintro ⟨⟨v,w|w⟩,eq⟩
      · exact hit ⟨⟨v,w⟩,Sum.inl.inj eq⟩
      · cases eq

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 180000 in
/-- Run a family of native factories while keeping the extra work distinct
from the original pairing suffix's wires. -/
theorem factoryStage_exact (κ : Preparation.SiteReadout.Amplitudes) (p : (v : Site ps) → Program (FactorySite ps extra v))
    (h : ∀ v, run (p v) (basis fun _ => false) =
      tensor (tensor (resourceKet κ (term ps v).length) (basis fun _ => false))
        (basis fun _ => false)) :
    run (factoryStage ps cut extra p) (basis fun _ => false) =
      tensor (resourceProduct ps cut κ) (basis fun _ => false) := by
  classical
  funext z
  unfold factoryStage
  refine (program_entry (FactorySite ps extra) (factoryAddresses ps cut extra)
    (siteIndices ps) (Finset.nodup_toList _) p (fun _ => false) z).trans ?_
  simp only [entry,h,siteIndices,Finset.prod_map_toList,tensor,Finset.prod_mul_distrib,
    Function.comp_def,factoryAddresses_site,factoryAddresses_extra]
  rw [idle_full _ _ _ _ (by simp)]
  change ((∏ v, resourceKet κ (term ps v).length (sample ps cut (z ∘ Sum.inl) v)) *
        (∏ v, basis (fun _ : SiteWork (term ps v).length => false)
          (fun w => z (.inl (siteRegisters ps cut ⟨v,.inr w⟩))))) *
        (∏ v, basis (fun _ : extra (term ps v).length => false)
          (fun w => z (.inr ⟨v,w⟩))) *
        (if ∀ q ∉ Set.range (factoryAddresses ps cut extra), z q = false then 1 else 0) =
      resourceProduct ps cut κ (z ∘ Sum.inl) * basis (fun _ => false) (z ∘ Sum.inr)
  rw [zero_factors (fun v w => z (.inl (siteRegisters ps cut ⟨v,.inr w⟩))),
    zero_factors (fun v w => z (.inr ⟨v,w⟩)),resourceProduct]
  simp only [basis,funext_iff,Function.comp_apply,scratch_clean]
  have extClear : (∀ q : FactoryExtra ps extra, z (.inr q) = false) ↔
      ∀ (v : Site ps) (w : extra (term ps v).length), z (.inr ⟨v,w⟩) = false :=
    ⟨fun h v w => h ⟨v,w⟩,fun h ⟨v,w⟩ => h v w⟩
  simp only [extClear]
  by_cases work : ∀ (v : Site ps) (w : SiteWork (term ps v).length),
      z (.inl (siteRegisters ps cut ⟨v,.inr w⟩)) = false <;>
    by_cases clear : ∀ (v : Site ps) (w : extra (term ps v).length), z (.inr ⟨v,w⟩) = false <;>
    simp only [work,clear,forall_true_iff,true_and,false_and,ite_true,ite_false,mul_one,mul_zero,zero_mul]

end
end DepthReduction.Pairing.RoundLayout
