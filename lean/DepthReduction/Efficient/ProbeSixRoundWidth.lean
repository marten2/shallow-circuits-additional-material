module

public import DepthReduction.Efficient.DirectSixFactorySplit
public import DepthReduction.Efficient.Width
public import DepthReduction.Efficient.ProbeSixPhysicalPass

/-! # Width of the direct six-qubit pairing layout -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Pairing OccurrenceGraph SiteCompiler
open Pairing.Preparation Pairing.RoundLayout
open ProbeProgram.Links (Jobs Masks Swaps)
open CubicPreparation Paper.Composition

noncomputable section

set_option synthInstance.maxSize 4096

section Blocks

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

private theorem sum_subtype_list {X : Type} [DecidableEq X] (xs : List X) (nd : xs.Nodup) (f : X → ℕ) :
    (∑ i : ↥xs.toFinset, f i.val) = (xs.map f).sum := by
  rw [← Finset.sum_subtype xs.toFinset (fun _ => Iff.rfl), List.sum_toFinset f nd]

private theorem flat_length {X Y : Type} (xs : List X) (f : X → List Y) (n : ℕ)
    (same : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, same x (by simp), ih (fun y hy => same y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

private theorem mask_nodup (k : ℕ) : (subsets k).Nodup :=
  (List.nodup_finRange k).sublists.filter _

private theorem swap_nodup (n : ℕ) (b : Bool) : ((transpositions n b).map Prod.fst).Nodup := by
  simpa only [transpositions, List.map_map, Function.comp_def, List.map_id'] using
    (show (List.range n).Nodup from List.nodup_range).filter (fun j => decide (j < SiteCompiler.A n b j))

private abbrev SiteJobs (r : OldSite A) :=
  (m : Masks r) × Swaps r m × Fin (((right cut ls r).terms m.val).length)

private theorem site_probe_edges (r : OldSite A) :
    (probeEdges r (right cut ls r)).length = 5 * Fintype.card (SiteJobs cut ls r) := by
  let P := right cut ls r
  let m := r.axes.length
  let f (ss : List (Fin m)) := (transpositions (2^m) (ss.length % 2 == 1)).length * (P.terms ss).length
  have card : Fintype.card (SiteJobs cut ls r) = ((subsets m).map f).sum := by
    rw [Fintype.card_sigma, ← sum_subtype_list (subsets m) (mask_nodup m) f]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, List.toFinset_card_of_nodup (swap_nodup ..),
      List.length_map]
  rw [card, Efficient.probeEdges, List.length_flatMap]
  have count (ss : List (Fin m)) :
      ((transpositions (2^m) (ss.length % 2 == 1)).flatMap fun sw =>
        (List.finRange (P.terms ss).length).flatMap fun (i : Fin (P.terms ss).length) =>
          (path r.id (ss.map Fin.val) sw.1 i).edges ((P.terms ss).get i)).length = 5 * f ss := by
    rw [flat_length _ _ ((P.terms ss).length * 5)]
    · simp only [f]
      ring
    · intro sw _
      rw [flat_length _ _ 5 (fun _ _ => rfl), List.length_finRange]
  have distribute (xs : List (List (Fin m))) :
      (xs.map (fun s => 5 * f s)).sum = 5 * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons s xs ih => simp [ih, Nat.mul_add]
  rw [← distribute]
  congr 1
  apply List.map_congr_left
  exact fun s _ => count s

/-- The numbered jobs retain every occurrence, and each contributes exactly
five native graph edges before separating the fixed and controlled edges. -/
theorem probe_edge_count :
    (rs.flatMap fun r => probeEdges r (right cut ls r)).length =
      5 * Fintype.card (Jobs cut ls rs) := by
  calc
    _ = (rs.map fun r => (probeEdges r (right cut ls r)).length).sum := List.length_flatMap
    _ = ∑ i : Fin rs.length, (probeEdges (rs.get i) (right cut ls (rs.get i))).length := by
      conv_lhs => rw [← List.ofFn_get rs, List.map_ofFn, List.sum_ofFn]
      rfl
    _ = _ := by
      rw [Fintype.card_sigma, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => site_probe_edges cut ls (rs.get i))

private theorem switched_cost (xs : List (Option Wire × (Wire × Wire))) :
    ((switchedEdges xs).map fun s => s.difference.length).sum = (switchedEdges xs).length := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨c, e⟩ := row
    simp only [switchedEdges] at ih
    cases c <;> simp [switchedEdges, ih, Nat.add_comm]

private theorem cubic_work_width (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire) :
    Fintype.card (CubicPreparation.Work ss es ambient) ≤
      es.length + 196 * ((ss.map fun sw => sw.difference.length).sum) := by
  have work := CubicStage.Fast.write_width (liftedRows ss es ambient)
  have count := Pairing.Shear.site_count ss
  rw [Pairing.Shear.edge_count] at count
  simp only [liftedRows, List.length_map] at work
  change Fintype.card (Fin es.length ⊕ CubicStage.Fast.WriteWork (liftedRows ss es ambient)) ≤ _
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_left (work.trans (Nat.mul_le_mul_left _ count)) _

private theorem bell_edges_width (d k : ℕ) (h : k ≤ d) (wire : List (Fin k) → ℕ → Wire) :
    (bellEdges k wire).length ≤ 2^d * 2^d := by
  have ordered : 2^k ≤ 2^d := Nat.pow_le_pow_right (by decide) h
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans ordered))
  intro s _
  simpa only [List.length_map] using (matching_size (2^k) (s.length % 2 == 1) false).trans ordered

/-- The direct block adds one private wire per fixed edge and at most
196 workspace wires per switched edge. Bell pairs have bounded arity. -/
theorem six_work_width {d a : ℕ} (I : Interface cut ls rs d a) :
    Fintype.card (SixWork cut ls rs) ≤
      (ls.length + rs.length) * (2^d * 2^d) +
        985 * Fintype.card (Jobs cut ls rs) := by
  let edges := rs.flatMap fun r => probeEdges r (right cut ls r)
  have count : edges.length = 5 * Fintype.card (Jobs cut ls rs) := probe_edge_count cut ls rs
  have left := flatten_bound ls (fun r => bellEdges r.axes.length (Pairing.left r none).bell) (2^d * 2^d)
    (fun r hr => bell_edges_width d _ (I.leftArity r hr) _)
  have right := flatten_bound rs (fun r => bellEdges r.axes.length (Pairing.right cut ls r).bell) (2^d * 2^d)
    (fun r hr => bell_edges_width d _ (I.rightArity r hr) _)
  have fixed : (fixedEdges edges).length ≤ edges.length := List.length_filterMap_le _ _
  have switches : (switchedEdges edges).length ≤ edges.length := List.length_filterMap_le _ _
  have es : (Efficient.defaultEdges cut ls rs).length ≤
      (ls.length + rs.length) * (2^d * 2^d) + edges.length := by
    unfold Efficient.defaultEdges
    rw [List.length_append, show
      (rs.flatMap fun s =>
        bellEdges s.axes.length (Pairing.right cut ls s).bell ++ fixedEdges (probeEdges s (Pairing.right cut ls s))).length =
        (rs.flatMap fun s => bellEdges s.axes.length (Pairing.right cut ls s).bell).length +
          (fixedEdges edges).length from by
      simp [fixedEdges, edges, List.filterMap_flatMap, List.length_flatMap, List.sum_map_add]]
    simpa only [Nat.add_mul, Nat.add_assoc] using Nat.add_le_add left (Nat.add_le_add right fixed)
  have sw : ((CubicPreparation.sixSwitches cut ls rs).map fun s => s.difference.length).sum ≤ edges.length := by
    have eq : CubicPreparation.sixSwitches cut ls rs = switchedEdges edges := by
      simp only [CubicPreparation.sixSwitches, switchedEdges, edges, List.filterMap_flatMap]
    rw [eq, switched_cost]
    exact switches
  apply (cubic_work_width _ _ _).trans
  calc
    _ ≤ ((ls.length + rs.length) * (2^d * 2^d) + edges.length) + 196 * edges.length :=
      Nat.add_le_add es (Nat.mul_le_mul_left _ sw)
    _ = _ := by
      rw [count]
      have add (q j : ℕ) : q + 5*j + 196*(5*j) = q + 985*j := by omega
      exact add _ _

/-- A site contributes at most the product of its masks, transpositions,
and the number of incident predicate occurrences. -/
theorem jobs_width {d a : ℕ} (I : Interface cut ls rs d a) :
    Fintype.card (Jobs cut ls rs) ≤ rs.length * (routeCount d * (a+1)) := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ : Fin rs.length => routeCount d * (a+1)) ?_).trans_eq ?_
  · intro i _
    let r := rs.get i
    let terms := (d*(1+d*leftBudget d))*(a+1)
    have small : 2^r.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) (I.rightArity r (List.get_mem _ i))
    have masks : Fintype.card (Masks r) ≤ 2^d := by
      rw [Fintype.card_coe]
      exact ((List.toFinset_card_le _).trans (subsets_size _)).trans small
    have swaps (m : Masks r) : Fintype.card (Swaps r m) ≤ 2^d := by
      rw [Fintype.card_coe]
      exact (List.toFinset_card_le _).trans
        (by simpa only [List.length_map] using (swaps_size _ _).trans small)
    change Fintype.card (SiteJobs cut ls r) ≤ routeCount d * (a+1)
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Masks r, 2^d * terms := by
        apply Finset.sum_le_sum
        intro m _
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul (swaps m) (I.terms_size r (List.get_mem _ i) _ (List.mem_toFinset.mp m.property))
      _ ≤ 2^d * (2^d * terms) := by
        simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ] using
          Nat.mul_le_mul_right (2^d * terms) masks
      _ = _ := by dsimp [routeCount, terms]; ring
  · simp [Nat.mul_comm, Nat.mul_left_comm]

end Blocks

section Round

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

omit [DecidableEq A] in
theorem pair_site_count :
    (∑ b : PairIndex ps, ((leftSites ps b).length + (rightSites ps b).length)) =
      (ps.map List.length).sum := by
  have counts (bs : List (Poly A)) (k : ℕ) (size : (bs.length+1)/2 = k) :
      (∑ j : Fin k, ((bankAt bs (2*j.val)).length + (bankAt bs (2*j.val+1)).length)) =
        (bs.map List.length).sum := by
    induction bs using List.twoStepInduction generalizing k with
    | nil => subst k; simp
    | singleton p =>
      have hk : k = 1 := by simpa only [List.length_cons, List.length_nil] using size.symm
      rw [hk, Fin.sum_univ_one]
      simp [bankAt]
    | cons_cons p q bs ih =>
      let r := (bs.length+1) / 2
      have kr : k = r+1 := by simp only [List.length_cons] at size; dsimp [r]; omega
      rw [kr, Fin.sum_univ_succ]
      have shift (j : Fin r) : 2*j.succ.val = 2*j.val+2 := by simp; omega
      simp only [shift, bankAt, List.getElem?_cons_succ, List.map_cons, List.sum_cons, Fin.val_zero,
        Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
      have tail := ih r rfl
      change (∑ j : Fin r, ((bs[2*j.val]?.getD []).length + (bs[2*j.val+1]?.getD []).length)) = _ at tail
      rw [tail]
      omega
  simpa only [leftSites, rightSites, sitesAt, number, List.length_map, List.length_zipIdx]
    using counts ps _ rfl

theorem round_jobs_width (d : ℕ) (h : ∀ p ∈ ps, degreeLE p d) :
    Fintype.card (Placement.RoundJob ps cut) ≤
      (ps.map List.length).sum * (routeCount d * ((graph ps cut).degree+1)) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ b : PairIndex ps, ((leftSites ps b).length + (rightSites ps b).length) *
          (routeCount d * ((graph ps cut).degree+1)) := by
      apply Finset.sum_le_sum
      intro b _
      exact (jobs_width _ _ _ (actual_interface ps cut b d h)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    _ = _ := by rw [← Finset.sum_mul, pair_site_count]

theorem six_round_extra_width (d : ℕ) (h : ∀ p ∈ ps, degreeLE p d) :
    Fintype.card (SixRoundExtra ps cut) ≤ (ps.map List.length).sum * (2^d * 2^d) +
      985 * Fintype.card (Placement.RoundJob ps cut) := by
  let localJob (b : PairIndex ps) := Fintype.card (Jobs (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
  calc
    _ = ∑ b : PairIndex ps, Fintype.card (SixRoundWork ps cut b) := Fintype.card_sigma
    _ ≤ ∑ b : PairIndex ps, (((leftSites ps b).length + (rightSites ps b).length) *
        (2^d * 2^d) + 985 * localJob b) :=
      Finset.sum_le_sum (fun b _ => six_work_width _ _ _ (actual_interface ps cut b d h))
    _ = _ := by
      have count : (∑ b : PairIndex ps, localJob b) = Fintype.card (Placement.RoundJob ps cut) :=
        Fintype.card_sigma.symm
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pair_site_count, count]

/-- The retained layout has the old paper register, the additional detector
and block work, the newly emitted coordinates, and the reflected factory work. -/
theorem direct_factory_width_jobs (h : ∀ p ∈ ps, degreeLE p 10) :
    Fintype.card (DirectFactoryReg ps cut) ≤
      Fintype.card (Fresh ps cut) +
        (ps.map List.length).sum * (2^10 * 2^10 + fiveLevelWidthConstant) +
        1977 * Fintype.card (Placement.RoundJob ps cut) +
        10 * (Placement.nextChain ps cut).sites := by
  let L := (ps.map List.length).sum
  let J := Fintype.card (Placement.RoundJob ps cut)
  let N := (Placement.nextChain ps cut).sites
  have raw := Placement.detector_width ps cut
  have readout := Placement.round_resource_width ps cut
  have extra := six_round_extra_width ps cut 10 h
  have arity (v : OccurrenceGraph.Site ps) : (term ps v).length ≤ 10 :=
    h (ps.get v.1) (List.get_mem ps v.1) (term ps v) (List.get_mem (ps.get v.1) v.2)
  have factory := five_level_factory_width ps arity
  have mainCard : Fintype.card (DirectFactoryReg ps cut) =
      Fintype.card (SixRoundReg ps cut) + Fintype.card (FactoryExtra ps ConjugateExtra) :=
    Fintype.card_sum
  have blockCard : Fintype.card (SixRoundReg ps cut) =
      Fintype.card (Placement.RoundResource ps cut) + Fintype.card (SixRoundExtra ps cut) :=
    Fintype.card_sum
  calc
    _ = (Fintype.card (Placement.RoundResource ps cut) + Fintype.card (SixRoundExtra ps cut)) +
          Fintype.card (FactoryExtra ps ConjugateExtra) :=
      mainCard.trans (congrArg (fun n => n + Fintype.card (FactoryExtra ps ConjugateExtra)) blockCard)
    _ ≤ ((Fintype.card (Fresh ps cut) + 992*J) + 10*N) + (L*(2^10*2^10) + 985*J) +
          L*fiveLevelWidthConstant :=
      Nat.add_le_add (Nat.add_le_add (readout.trans (Nat.add_le_add_right raw _)) extra) factory
    _ = _ := by
      have add (base l j n b c : ℕ) :
          ((base + 992*j) + 10*n) + (l*b + 985*j) + l*c =
            base + l*(b+c) + 1977*j + 10*n := by ring
      exact add (Fintype.card (Fresh ps cut)) L J N (2^10*2^10) fiveLevelWidthConstant

private theorem combine_factory_width (F J N L I W V R B : ℕ) (positive : 1 ≤ I)
    (input : F ≤ L * W * I^5) (jobs : J ≤ L * (R * I)) (next : N ≤ L * (B * I^5)) :
    F + L*V + 1977*J + 10*N ≤ L*(W+V+1977*R+10*B)*I^5 := by
  have enough : 1 ≤ I^5 := Nat.one_le_pow _ _ positive
  have linear : I ≤ I^5 := Nat.le_self_pow (by decide) I
  have jobs' : J ≤ L * (R * I^5) :=
    jobs.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ linear))
  have perSite : L * V ≤ L * V * I^5 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (L * V) enough
  calc
    _ ≤ L*W*I^5 + L*V*I^5 + 1977*(L*(R*I^5)) + 10*(L*(B*I^5)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add input perSite) (Nat.mul_le_mul_left _ jobs'))
        (Nat.mul_le_mul_left _ next)
    _ = _ := by ring

end Round

/-- Keep the bound opaque so subsequent arithmetic does not enumerate the
fixed factory scratch coordinates in the kernel. -/
opaque directWidthBudget : {C : ℕ //
    ∀ {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool),
      (∀ p ∈ ps, degreeLE p 10) → Fintype.card (DirectFactoryReg ps cut) ≤
        (ps.map List.length).sum * C * ((graph ps cut).degree+1)^5} := by
  refine ⟨roundWidthConstant 10 + (2^10 * 2^10 + fiveLevelWidthConstant) +
    1977 * routeCount 10 + 10 * blockConstant 10, ?_⟩
  intro A _ ps cut h
  exact (direct_factory_width_jobs ps cut h).trans
    (combine_factory_width (Fintype.card (Fresh ps cut)) (Fintype.card (Placement.RoundJob ps cut))
      (Placement.nextChain ps cut).sites (ps.map List.length).sum ((graph ps cut).degree+1)
      (roundWidthConstant 10) (2^10*2^10+fiveLevelWidthConstant) (routeCount 10) (blockConstant 10)
      (Nat.succ_pos _) (RoundLayout.round_width ps cut 10 h) (round_jobs_width ps cut 10 h)
      (Efficient.rewrite_sites ps cut 10 h))

/-- Uniform cost of the direct six-qubit round, including the reflected
factory and all preserved physical addresses. -/
def directRoundWidthConstant : ℕ := directWidthBudget.val

theorem direct_factory_width {A : Type} [DecidableEq A]
    (ps : List (Poly A)) (cut : ℕ → A → Bool) (h : ∀ p ∈ ps, degreeLE p 10) :
    Fintype.card (DirectFactoryReg ps cut) ≤
      (ps.map List.length).sum * directRoundWidthConstant * ((graph ps cut).degree+1)^5 :=
  directWidthBudget.property ps cut h

/-- A separate physical pass may reassociate or rename the workspace
without changing its cardinality. -/
theorem direct_resource_width (s : RoundState) (extra : Paper.Composition.Register)
    (layout : DirectFactoryReg s.chain.banks s.chain.cut ≃ (ResourceRegister s extra).Wire)
    (h : ∀ p ∈ s.chain.banks, degreeLE p 10) :
    Fintype.card (ResourceRegister s extra).Wire ≤
      s.chain.sites * directRoundWidthConstant * Paper.incidence s.chain^5 := by
  exact (Fintype.card_congr layout.symm).trans_le (direct_factory_width s.chain.banks s.chain.cut h)

theorem direct_next_width (s : RoundState) (extra : Paper.Composition.Register)
    (layout : DirectFactoryReg s.chain.banks s.chain.cut ≃ (ResourceRegister s extra).Wire)
    (h : ∀ p ∈ s.chain.banks, degreeLE p 10) :
    Fintype.card (nextRound s extra).old.Wire ≤
      Fintype.card s.old.Wire + s.chain.sites * directRoundWidthConstant * Paper.incidence s.chain^5 := by
  have count : Fintype.card (s.old.Wire ⊕ (ResourceRegister s extra).Wire) =
      Fintype.card s.old.Wire + Fintype.card (ResourceRegister s extra).Wire := Fintype.card_sum
  exact (Fintype.card_congr (roundLayout s extra)).trans_le
    (count.trans_le (Nat.add_le_add_left (direct_resource_width s extra layout h) (Fintype.card s.old.Wire)))

end
end DepthReduction.Efficient.ProbeSix
