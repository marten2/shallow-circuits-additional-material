module

public import DepthReduction.ProbeSlotColumn

/-! # Resolving the physical sign resource into independent occurrence samples -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank FamilyPreparation Catalyst
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def signKet : (k : ℕ) → Ket (ChoiBits k)
  | 0 => fun _ => 1
  | k+1 => SignResource.state k

theorem sign_scratch : ∀ n, localStates n = tensor (signKet n) (basis fun _ : SiteWork n => false)
  | 0 => by
    funext y
    have eq : y = fun _ => false := by funext q; cases q with | inl z => nomatch z | inr z => nomatch z
    simp [localStates,signKet,tensor,basis,eq]
  | k+1 => by
    funext y
    rw [localStates,clean_tensor]
    let a := fun z : SignResource.SeedBit k => y (.inr (.inl z))
    let b := fun z : SignResource.Work k => y (.inr (.inr z))
    let r := fun z : SignResource.Physical k => y (.inl z)
    have eq : (y ∘ Sum.inr : SiteWork (k+1) → Bool) = (fun _ => false) ↔ (a = fun _ => false) ∧ (b = fun _ => false) := by
      constructor
      · intro h; exact ⟨funext fun q => congrFun h (.inl q),funext fun q => congrFun h (.inr q)⟩
      · rintro ⟨ha,hb⟩; funext q; cases q with
        | inl q => exact congrFun ha q
        | inr q => exact congrFun hb q
    change ((basis (fun _ => false) a * SignResource.state k r) * basis (fun _ => false) b) =
      SignResource.state k r * basis (fun _ => false) (y ∘ Sum.inr)
    simp only [basis,eq]
    by_cases ha : a = fun _ => false <;> by_cases hb : b = fun _ => false <;> simp [ha,hb]

abbrev Samples := (v : OccurrenceGraph.Site ps) → ChoiBits (OccurrenceGraph.term ps v).length → Bool

noncomputable instance samplesFinite : Fintype (Samples ps) := by classical unfold Samples; infer_instance

def choiAddress : Choi ps ↪ Fresh ps cut := (choi ps cut).trans Function.Embedding.inl

def sample (x : Fresh ps cut → Bool) : Samples ps := fun v q => x (choiAddress ps cut ⟨v,q⟩)

def sampleWord (p : Samples ps) : Fresh ps cut → Bool :=
  Function.extend (choiAddress ps cut) (fun q => p q.1 q.2) (fun _ => false)

theorem sample_at (p : Samples ps) (v : OccurrenceGraph.Site ps) (q : ChoiBits (OccurrenceGraph.term ps v).length) :
    sampleWord ps cut p (choiAddress ps cut ⟨v,q⟩) = p v q := (choiAddress ps cut).injective.extend_apply ..

theorem sample_else (p : Samples ps) {w : Fresh ps cut} (free : w ∉ Set.range (choiAddress ps cut)) :
    sampleWord ps cut p w = false := Function.extend_apply' _ _ _ free

def sampleWeight (p : Samples ps) : ℂ := ∏ v, signKet (OccurrenceGraph.term ps v).length (p v)

private theorem localWork (v : OccurrenceGraph.Site ps) (w : SiteWork (OccurrenceGraph.term ps v).length) :
    siteRegisters ps cut ⟨v,Sum.inr w⟩ ∉ Set.range (choiAddress ps cut) := by rintro ⟨⟨u,q⟩,eq⟩; cases eq

private theorem sample_form (x : Fresh ps cut → Bool) :
    signProduct ps cut x = sampleWeight ps (sample ps cut x) *
      ((∏ v : OccurrenceGraph.Site ps, basis (fun _ => false) (fun w => x (siteRegisters ps cut ⟨v,Sum.inr w⟩))) *
        idleEntry (siteFamily ps) (siteRegisters ps cut) (siteIndices ps) (Finset.nodup_toList _) (fun _ => false) x) := by
  simp only [signProduct,siteIndices,Finset.prod_map_toList]
  simp only [sign_scratch,tensor,Finset.prod_mul_distrib]
  rw [mul_assoc]; rfl

theorem sample_weight (p : Samples ps) : signProduct ps cut (sampleWord ps cut p) = sampleWeight ps p := by
  classical
  rw [sample_form]
  have eq : sample ps cut (sampleWord ps cut p) = p := by funext v w; exact sample_at ps cut p v w
  have localZero (v) : (fun w => sampleWord ps cut p (siteRegisters ps cut ⟨v,Sum.inr w⟩)) = (fun _ => false) :=
    funext (fun w => sample_else ps cut p (localWork ps cut v w))
  have outside : ∀ w ∉ Set.range (siteRegisters ps cut), sampleWord ps cut p w = false := by
    intro w h; apply sample_else
    rintro ⟨⟨v,q⟩,rfl⟩; exact h ⟨⟨v,.inl q⟩,rfl⟩
  rw [eq,idle_full _ _ _ _ (by simp [siteIndices])]
  rw [ite_eq_left outside]
  simp only [localZero,basis,ite_true,Finset.prod_const_one,mul_one]

theorem sample_support (x : Fresh ps cut → Bool) (nz : signProduct ps cut x ≠ 0) :
    sampleWord ps cut (sample ps cut x) = x := by
  classical
  rw [sample_form] at nz
  obtain ⟨works,idle⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2
  rw [idle_full _ _ _ _ (by simp [siteIndices])] at idle
  have outside : ∀ w ∉ Set.range (siteRegisters ps cut), x w = false := by
    by_contra h
    exact idle (ite_eq_right h)
  funext w
  by_cases inside : w ∈ Set.range (choiAddress ps cut)
  · obtain ⟨⟨v,q⟩,rfl⟩ := inside; exact sample_at ps cut _ _ _
  rw [sample_else ps cut _ inside]
  by_cases site : w ∈ Set.range (siteRegisters ps cut)
  · obtain ⟨⟨v,q|k⟩,rfl⟩ := site
    · exact False.elim (inside ⟨⟨v,q⟩,rfl⟩)
    · have h := (Finset.prod_ne_zero_iff.mp works) v (Finset.mem_univ v)
      unfold basis at h; split at h
      · rename_i e; exact (congrFun e k).symm
      · contradiction
  · exact (outside w site).symm

/-- The actual sign register contributes one independent physical Choi
word per monomial occurrence with every native seed and scratch qubit zero. -/
theorem sum_sign (F : (Fresh ps cut → Bool) → ℂ) :
    (∑ x, signProduct ps cut x * F x) = ∑ p : Samples ps, sampleWeight ps p * F (sampleWord ps cut p) := by
  classical
  let e : Samples ps ↪ (Fresh ps cut → Bool) := ⟨sampleWord ps cut,fun u v eq => by
    funext i q; exact (sample_at ps cut u i q).symm.trans ((congrFun eq _).trans (sample_at ps cut v i q))⟩
  have h := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun x => signProduct ps cut x * F x) (by
    intro x _ out; by_cases n : signProduct ps cut x = 0
    · simp [n]
    · exact False.elim (out (Finset.mem_map.mpr ⟨sample ps cut x,Finset.mem_univ _,sample_support ps cut x n⟩)))
  rw [←h,Finset.sum_map]
  apply Finset.sum_congr rfl; intro p _
  exact congrArg (· * F (sampleWord ps cut p)) (sample_weight ps cut p)

end
end DepthReduction.Pairing.RoundLayout
