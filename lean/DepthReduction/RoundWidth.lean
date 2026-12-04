module

public import DepthReduction.RoundPreparation
public import DepthReduction.PaperWidth

/-! # The full finite register of one generated paper round

Count the physical names of the new banks, every private destination, and all
site and graph preparation work in terms of the old occurrence graph.
-/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout
open Bank OccurrenceGraph Catalyst

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

private theorem adjacent_interface (i : Fin ps.length) (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    Interface (cut (i.val+1)) (sitesAt ps i.val) (sitesAt ps (i.val+1)) d (graph ps cut).degree := by
  have left : bankAt ps i.val = ps.get i := by simp [bankAt,i.isLt,List.get_eq_getElem]
  unfold sitesAt
  rw [left]
  by_cases next : i.val+1 < ps.length
  · have right : bankAt ps (i.val+1) = ps.get ⟨i.val+1,next⟩ := by simp [bankAt,next,List.get_eq_getElem]
    rw [right]; exact graph_interface ps cut i ⟨_,next⟩ rfl d arity
  · have right : bankAt ps (i.val+1) = [] := by simp [bankAt,List.getElem?_eq_none (Nat.le_of_not_gt next)]
    rw [right]
    exact Interface.emptyRight _ _ d _ (numbered_arity _ _ (arity _ (List.get_mem ..))) (number_unique ..)

theorem actual_interface (b : PairIndex ps) (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    Interface (innerCut ps cut b) (leftSites ps b) (rightSites ps b) d (graph ps cut).degree := by
  have size : b.val < (ps.length + 1)/2 := b.isLt
  exact adjacent_interface ps cut ⟨2*b.val,by omega⟩ d arity

omit [DecidableEq A] in
private theorem pair_count (bs : List (Poly A)) (k : ℕ) (size : (bs.length+1)/2 = k) :
    (∑ j : Fin k, ((bankAt bs (2*j.val)).length + (bankAt bs (2*j.val+1)).length)) =
      (bs.map List.length).sum := by
  induction bs using List.twoStepInduction generalizing k with
  | nil => subst k; simp
  | singleton p =>
    have hk : k = 1 := by simpa only [List.length_cons,List.length_nil] using size.symm
    rw [hk,Fin.sum_univ_one]; simp [bankAt]
  | cons_cons p q bs ih =>
    let r := (bs.length+1) / 2
    have kr : k = r+1 := by simp only [List.length_cons] at size; dsimp [r]; omega
    rw [kr,Fin.sum_univ_succ]
    have shift (j : Fin r) : 2*j.succ.val = 2*j.val+2 := by simp; omega
    simp only [shift,bankAt,List.getElem?_cons_succ,List.map_cons,List.sum_cons,Fin.val_zero,
      Nat.mul_zero,Nat.zero_add,List.getElem?_cons_zero,Option.getD_some]
    have tail := ih r rfl
    change (∑ j : Fin r, ((bs[2*j.val]?.getD []).length + (bs[2*j.val+1]?.getD []).length)) = _ at tail
    rw [tail]; omega

private theorem axis_names_bound (a : Axis ps) (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    (axisNames ps cut a).length ≤ 5 + (graph ps cut).degree := by
  rcases a with ⟨⟨i,j⟩,v⟩
  have I := adjacent_interface ps cut i d arity
  have member : (oldSite ps ⟨i,j⟩) ∈ sitesAt ps i.val := by
    have left : bankAt ps i.val = ps.get i := by simp [bankAt,i.isLt,List.get_eq_getElem]
    unfold sitesAt; rw [left]; unfold number
    refine List.mem_map.mpr ⟨⟨(ps.get i).get j,j.val⟩,?_,rfl⟩
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.get_eq_getElem])
  have dest := I.dest_size _ member
  simp only [axisNames,siteId,List.length_append,List.length_cons,List.length_nil,List.length_map]
  by_cases even : i.val % 2 = 0
  · simp only [even,ite_true]; omega
  · simp [even]

noncomputable def roundWidthConstant (d : ℕ) :=
  12 * blockConstant d + 5*d + Preparation.preparationConstant d + SignResource.wireBudget d

set_option synthInstance.maxSize 2048 in
/-- Counts all newly allocated qubits, including the scratch retained from
native preparations. Repeated occurrences and a padded odd last bank are included. -/
theorem round_width (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    Fintype.card (Fresh ps cut) ≤
      (ps.map List.length).sum * roundWidthConstant d * ((graph ps cut).degree+1)^5 := by
  classical
  let a := (graph ps cut).degree
  let L := (ps.map List.length).sum
  have len (v : Site ps) : (term ps v).length ≤ d := arity _ (List.get_mem ..) _ (List.get_mem ..)
  have axisCard : Fintype.card (Axis ps) ≤ L*d := by
    rw [Fintype.card_sigma]
    simpa [L,sites] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Site ps)))
      (f := fun v => (term ps v).length) (g := fun _ => d) (fun v _ => len v))
  have axes : (∑ b : Axis ps, (axisNames ps cut b).length) ≤ L*d*(5+a) := by
    apply (Finset.sum_le_sum (fun b _ => axis_names_bound ps cut b d arity)).trans
    simpa [a] using Nat.mul_le_mul_right (5+a) axisCard
  have blocks : (∑ b : PairIndex ps, (Fintype.card (BlockBits ps cut b) + Fintype.card (BlockWork ps cut b))) ≤
      L*Preparation.preparationConstant d*(a+1)^2 := by
    have bound (b : PairIndex ps) := Preparation.interface_width (actual_interface ps cut b d arity)
    simp_rw [← Fintype.card_sum]
    apply (Finset.sum_le_sum (fun b _ => bound b)).trans
    rw [← Finset.sum_mul,← Finset.sum_mul]
    have counts := pair_count ps ((ps.length+1)/2) rfl
    simp only [leftSites,rightSites,sitesAt,number,List.length_map,List.length_zipIdx,counts,L,a]
    exact le_rfl
  have sitePartCost (v : Site ps) : Fintype.card (ChoiBits (term ps v).length) + Fintype.card (SiteWork (term ps v).length) ≤
      SignResource.wireBudget d := by
    generalize h : (term ps v).length = n
    cases n with
    | zero => simp [ChoiBits,SiteWork]
    | succ k =>
      rw [← Fintype.card_sum,← Fintype.card_congr (signLayout k)]
      exact Finset.le_sup (f := fun k => Fintype.card (SignResource.Wires k))
        (Finset.mem_range.mpr (by have := len v; omega))
  have sign : (∑ v : Site ps, (Fintype.card (ChoiBits (term ps v).length) + Fintype.card (SiteWork (term ps v).length))) ≤
      L*SignResource.wireBudget d :=
    (Finset.sum_le_sum (fun v _ => sitePartCost v)).trans_eq (by simp [L])
  have activeBound : (nextChain ps cut).wires.card ≤ 12*L*(blockConstant d*(a+1)^5) := by
    rw [← Fintype.card_coe]
    exact (ActiveChain.register_by_arity _ 12 (emit_arity cut 0 _ ps)).trans <|
      (Nat.mul_le_mul_left 12 (rewrite_sites ps cut d arity)).trans_eq (by ring)
  apply (fresh_width ps cut).trans
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add activeBound axes) blocks) sign).trans
  change 12*L*(blockConstant d*(a+1)^5) + L*d*(5+a) + L*Preparation.preparationConstant d*(a+1)^2 +
    L*SignResource.wireBudget d ≤ L*roundWidthConstant d*(a+1)^5
  unfold roundWidthConstant
  ring_nf
  omega

end DepthReduction.Pairing.RoundLayout

namespace DepthReduction.Paper
open Pairing.RoundLayout

/-- Total fresh space retained by every recursive pairing step, including
its private native preparation registers. -/
noncomputable def pairingSpace (c : ActiveChain) :=
  ∑ j ∈ Finset.range (passes c.banks.length),
    let q := step^[j] c
    Fintype.card (Fresh q.banks q.cut)

theorem pairingSpace_bound (c : ActiveChain) (arity : ArityOK c) :
    pairingSpace c ≤ passes c.banks.length *
      (c.sites * roundWidthConstant 12 * (widthBase * (incidence c+1)) ^ (2*(c.banks.length+1)^2)) := by
  let B := widthBase * (incidence c+1)
  let e := (c.banks.length+1)^2
  have each (j : ℕ) (hj : j < passes c.banks.length) :
      let q := step^[j] c
      Fintype.card (Fresh q.banks q.cut) ≤ c.sites * roundWidthConstant 12 * B ^ (2*e) := by
    let q := step^[j] c
    have hd : ArityOK q := by
      cases j with
      | zero => exact arity
      | succ j => simpa only [q,Function.iterate_succ_apply'] using step_arity (step^[j] c)
    apply (round_width q.banks q.cut 12 hd).trans
    change q.sites * roundWidthConstant 12 * (incidence q)^5 ≤ _
    calc
      _ = (q.sites * incidence q^5) * roundWidthConstant 12 := by ring
      _ ≤ (c.sites * B^(2*e)) * roundWidthConstant 12 :=
        Nat.mul_le_mul_right _ (intermediate_work c arity j hj)
      _ = _ := by ring

  apply (Finset.sum_le_sum (fun j hj => each j (Finset.mem_range.mp hj))).trans_eq
  simp [B,e]

private theorem seed_pairingSpace (ls : List (Seed.Layer n)) (L a : ℕ)
    (count : (sourceChain ls).sites ≤ L)
    (degree : (OccurrenceGraph.graph (sourceChain ls).banks (sourceChain ls).cut).degree ≤ a) :
    pairingSpace (sourceChain ls) ≤ passes (ls.length+1) *
      (L * roundWidthConstant 12 * (widthBase*(a+2))^(2*(ls.length+2)^2)) := by
  let c := sourceChain ls
  have h : ArityOK c := fun p hp =>
    Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) ls (by simp [Bank.degreeLE]) p hp) (by decide)
  apply (pairingSpace_bound c h).trans
  rw [show c.banks.length = ls.length+1 from Seed.emit_length ..]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ count)
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right degree 2)

/-- All fresh pairing registers for the ordinary source generator. -/
theorem ordinary_pairingSpace (source : Circuit.Program (Fin n))
    (ord : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    pairingSpace (sourceChain (source.map Seed.ofPhysical)) ≤ passes (source.length+1) *
      ((source.length*(234*n)+12*n) * roundWidthConstant 12 * (widthBase*3746)^(2*(source.length+2)^2)) := by
  simpa only [List.length_map] using seed_pairingSpace (source.map Seed.ofPhysical) _ 3744
    (Seed.ordinary_sites source ord) (Seed.ordinary_degree source ord)

/-- All fresh pairing registers for source layers of bounded symplectic spread. -/
theorem spread_pairingSpace (ls : List (Seed.Layer n)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ ls, ∀ i, (Seed.column l i).length ≤ b) :
    pairingSpace (sourceChain ls) ≤ passes (ls.length+1) *
      ((ls.length*(2*n*((1+6*b)*9))+12*n) * roundWidthConstant 12 *
        (widthBase*(8*max 12 (2*(1+2*b)*((1+6*b)*9))+2))^(2*(ls.length+2)^2)) :=
  seed_pairingSpace ls _ _ (Seed.initial_sites ls b rows) (Seed.spread_degree ls b rows cols)

end DepthReduction.Paper
