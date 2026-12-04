module

public import DepthReduction.SeedSize
public import DepthReduction.Pass

/-! # Incidence of actual monomial occurrences

Two sites in consecutive banks are incident if they use the same coordinate
on opposite sides of its Hadamard. Repeated monomials occupy distinct sites.
-/

@[expose] public section

namespace DepthReduction.OccurrenceGraph
open Bank

variable {A : Type} [DecidableEq A]
variable (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev Site := (i : Fin ps.length) × Fin (ps.get i).length

def term (p : Site ps) := (ps.get p.1).get p.2

def forward (u v : Site ps) : Prop := u.1.val + 1 = v.1.val ∧
  ∃ a ∈ term ps u, cut v.1.val a = true ∧ a ∈ term ps v

instance (u v : Site ps) : Decidable (forward ps cut u v) :=
  inferInstanceAs (Decidable (_ ∧ ∃ a ∈ term ps u, _ ∧ _))

abbrev graph : Stage where
  Site := Site ps
  finiteSites := inferInstance
  eqSites := inferInstance
  neighbors u := Finset.univ.filter (fun v => forward ps cut u v ∨ forward ps cut v u)
  symmetric _ _ h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.symm⟩

theorem adjacent (u v : Site ps) : v ∈ (graph ps cut).neighbors u ↔
    forward ps cut u v ∨ forward ps cut v u := by
  change _ ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

omit [DecidableEq A] in
theorem sites : Fintype.card (Site ps) = (ps.map List.length).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun l => (l.map List.length).sum) (List.map_get_finRange ps)

theorem graph_sites : Fintype.card (graph ps cut).Site = (ps.map List.length).sum := sites ps

/-- All sites of bank j containing a. Out-of-range banks have no hits. -/
def hits (j : ℕ) (a : A) : Finset (Site ps) :=
  Finset.univ.filter fun p => p.1.val = j ∧ a ∈ term ps p

theorem mem_hits (j : ℕ) (a : A) (v : Site ps) :
    v ∈ hits ps j a ↔ v.1.val = j ∧ a ∈ term ps v := by simp [hits]

/-- Read the hit bound from the actual list, counting duplicates by position. -/
theorem hits_bound_at (a : A) (b j : ℕ) (hh : ∀ p, ps[j]? = some p →
    (p.filter (fun t => a ∈ t)).length ≤ b) : (hits ps j a).card ≤ b := by
  by_cases hj : j < ps.length
  · let i : Fin ps.length := ⟨j,hj⟩
    let p := ps.get i
    let chosen := (List.finRange p.length).filter (fun k => a ∈ p.get k)
    let code (v : ↥(hits ps j a)) : Fin p.length :=
      let same : v.val.1 = i := Fin.ext (Finset.mem_filter.mp v.property).2.1
      ⟨v.val.2.val,by change _ < (ps.get i).length; rw [← same]; exact v.val.2.isLt⟩
    have inj : Function.Injective code := by
      rintro ⟨⟨k,u⟩,hu⟩ ⟨⟨l,v⟩,hv⟩ eq
      have ek : k = i := Fin.ext (Finset.mem_filter.mp hu).2.1
      have el : l = i := Fin.ext (Finset.mem_filter.mp hv).2.1
      subst k; subst l
      exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext (congrArg Fin.val eq)))
    have within (v : ↥(hits ps j a)) : code v ∈ chosen.toFinset := by
      rcases v with ⟨⟨k,u⟩,hu⟩
      have ek : k = i := Fin.ext (Finset.mem_filter.mp hu).2.1
      subst k
      simpa [chosen,code,p,term] using (Finset.mem_filter.mp hu).2.2
    calc
      _ = Fintype.card ↥(hits ps j a) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ↥chosen.toFinset := Fintype.card_le_of_injective
        (fun v => (⟨code v,within v⟩ : ↥chosen.toFinset)) (fun _ _ h => inj (congrArg Subtype.val h))
      _ ≤ chosen.length := (Fintype.card_coe _).le.trans (List.toFinset_card_le chosen)
      _ = (p.filter (fun t => a ∈ t)).length := by
        have e := congrArg (fun q => (q.filter (fun t => a ∈ t)).length) (List.map_get_finRange p)
        simpa only [← List.countP_eq_length_filter,List.countP_map,Function.comp_def,chosen] using e
      _ ≤ _ := hh p (by simp [p,i,List.getElem?_eq_getElem hj])
  · have empty : hits ps j a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have he := (Finset.mem_filter.mp hv).2.1
      exact hj (he ▸ v.1.isLt)
    simp [empty]

theorem hits_bound (a : A) (b : ℕ) (hh : ∀ p ∈ ps, (p.filter (fun t => a ∈ t)).length ≤ b)
    (j : ℕ) : (hits ps j a).card ≤ b :=
  hits_bound_at ps a b j (fun p hp => hh p (List.mem_of_getElem? hp))

theorem degree_bound (d b : ℕ) (arity : ∀ p ∈ ps, degreeLE p d)
    (before : ∀ j a, cut (j+1) a → (hits ps j a).card ≤ b)
    (after : ∀ j a, cut (j+1) a → (hits ps (j+1) a).card ≤ b) :
    (graph ps cut).degree ≤ d*(2*b) := by
  apply Finset.sup_le
  intro u _
  let prev (a : A) := if u.1.val ≠ 0 ∧ cut u.1.val a then hits ps (u.1.val-1) a else ∅
  let next (a : A) := if cut (u.1.val+1) a then hits ps (u.1.val+1) a else ∅
  let vars := (term ps u).toFinset
  have cover : (graph ps cut).neighbors u ⊆ vars.biUnion (fun a => prev a ∪ next a) := by
    intro v hv
    rcases (adjacent ps cut u v).mp hv with ⟨hidx,a,hu,hc,hv⟩ | ⟨hidx,a,hv,hc,hu⟩
    · refine Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr hu,Finset.mem_union_right _ ?_⟩
      simpa only [next,hidx,hc,ite_true] using (mem_hits ps v.1.val a v).mpr ⟨rfl,hv⟩
    · refine Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr hu,Finset.mem_union_left _ ?_⟩
      have pos : u.1.val ≠ 0 := by omega
      have eq : u.1.val - 1 = v.1.val := by omega
      simpa [prev,pos,hc,eq] using (mem_hits ps v.1.val a v).mpr ⟨rfl,hv⟩
  have localCount (a : A) : (prev a ∪ next a).card ≤ 2*b := by
    have pb : (prev a).card ≤ b := by
      unfold prev
      split_ifs with hc
      · have eq : u.1.val - 1 + 1 = u.1.val := by have := hc.1; omega
        exact before _ a (eq ▸ hc.2)
      · simp
    have nb : (next a).card ≤ b := by unfold next; split_ifs with hc; exact after _ a hc; simp
    have := Finset.card_union_le (prev a) (next a)
    omega
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ vars, 2*b := Finset.sum_le_sum (fun a _ => localCount a)
    _ = vars.card*(2*b) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans
      (arity (ps.get u.1) (List.get_mem ..) _ (List.get_mem ..)))

/-- Fill unused template positions by repeating the host. This gives a local
formal edge even at a site with no neighbor on either adjoining cut. -/
def localEdges (s : Stage) : Stage where
  Site := s.Site
  finiteSites := s.finiteSites
  eqSites := s.eqSites
  neighbors v := insert v (s.neighbors v)
  symmetric u v h := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (s.symmetric _ _ h)

theorem local_degree (s : Stage) : (localEdges s).degree ≤ s.degree+1 := by
  apply Finset.sup_le
  intro u _
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (s.degree_bound u) 1)

theorem local_placement (s : Stage) (v : s.Site) : Counting.Valid (localEdges s).neighbors (fun _ => v) :=
  fun _ => Finset.mem_insert_self ..

end DepthReduction.OccurrenceGraph
