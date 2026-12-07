module

public import DepthReduction.Uniform.TerminalMergeSuccessor
public import DepthReduction.Manuscript.Assembly

/-! # Counts of the source-emitted successor

Every emitted monomial occurrence contributes independently to the bounds.
A physical change of receiver heads preserves cut adjacency.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge Manuscript.Compression

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem perm_getEquiv {A : Type} {xs ys : List A} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
  | @cons a xs ys _ ih =>
    obtain ⟨e,he⟩ := ih
    let f := (finSuccEquiv xs.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv ys.length).symm)
    refine ⟨f,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change (a::xs).get 0 = (a::ys).get (f 0)
      have hz : f 0 = 0 := by simp [f]
      simp [hz]
    · change (a::xs).get j.succ = (a::ys).get (f j.succ)
      have hs : f j.succ = (e j).succ := by simp [f]
      rw [hs]
      exact he j
  | swap a b xs =>
    let e : Equiv.Perm (Fin (xs.length+2)) := Equiv.swap 0 1
    refine ⟨e,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e]
    · refine Fin.cases ?_ (fun k => ?_) j
      · have ho : (0 : Fin (xs.length+1)).succ = (1 : Fin (xs.length+2)) := Fin.ext rfl
        change (b::a::xs).get (0 : Fin (xs.length+1)).succ = _
        simp [ho,e]
      · change (b::a::xs).get k.succ.succ = (a::b::xs).get (e k.succ.succ)
        have h0 : k.succ.succ ≠ (0 : Fin (xs.length+2)) := by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h)
        have h1 : k.succ.succ ≠ (1 : Fin (xs.length+2)) := by
          intro h
          have hv : k.val+2 = 1 := congrArg Fin.val h
          omega
        rw [show e k.succ.succ = k.succ.succ by simp [e,Equiv.swap_apply_def,h0,h1]]
        rfl
  | trans _ _ left right =>
    obtain ⟨e,he⟩ := left
    obtain ⟨f,hf⟩ := right
    exact ⟨e.trans f,fun i => (he i).trans (hf (e i))⟩

private theorem bank_sites_equiv {A B : Type} (wire : A ≃ B)
    (xs : List (Poly A)) (ys : List (Poly B))
    (order : List.Forall₂ (fun q p => q.Perm (p.map (List.map wire))) ys xs) :
    ∃ e : OccurrenceGraph.Site ys ≃ OccurrenceGraph.Site xs, ∀ i,
      (e i).1.val = i.1.val ∧ OccurrenceGraph.term ys i = (OccurrenceGraph.term xs (e i)).map wire := by
  let row : Fin ys.length ≃ Fin xs.length := finCongr order.length_eq
  have perm (i : Fin ys.length) : (ys.get i).Perm ((xs.get (row i)).map (List.map wire)) :=
    order.get i.isLt (row i).isLt
  let f (i : Fin ys.length) : Fin (ys.get i).length ≃ Fin (xs.get (row i)).length :=
    (Classical.choose (perm_getEquiv (perm i))).trans (finCongr (List.length_map _))
  refine ⟨Equiv.sigmaCongr row f,fun ⟨i,j⟩ => ⟨rfl,?_⟩⟩
  have get := Classical.choose_spec (perm_getEquiv (perm i)) j
  change (ys.get i).get j = ((xs.get (row i)).get (f i j)).map wire
  simpa only [Equiv.trans_apply,f,finCongr_apply,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using get

/-- Read the degree and site counts in the physical occurrence order. The
site correspondence uses positions, so duplicated monomials count twice. -/
theorem counts_of_bank_permutation {c d : ActiveChain} (wire : c.Name ≃ d.Name)
    (cuts : ∀ i a, d.cut i (wire a) = c.cut i a)
    (order : List.Forall₂ (fun q p => q.Perm (p.map (List.map wire))) d.banks c.banks) :
    d.sites = c.sites ∧ incidence d = incidence c ∧ d.banks.length = c.banks.length := by
  obtain ⟨e,terms⟩ := bank_sites_equiv wire c.banks d.banks order
  let C := OccurrenceGraph.graph c.banks c.cut
  let D := OccurrenceGraph.graph d.banks d.cut
  have forward (u v : D.Site) : OccurrenceGraph.forward d.banks d.cut u v ↔
      OccurrenceGraph.forward c.banks c.cut (e u) (e v) := by
    rw [OccurrenceGraph.forward,OccurrenceGraph.forward,(terms u).1,(terms v).1,(terms u).2,(terms v).2]
    constructor
    · rintro ⟨idx,b,hb,hc,hm⟩
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hb
      rw [cuts] at hc
      obtain ⟨a',ma',eq⟩ := List.mem_map.mp hm
      exact ⟨idx,a,ma,hc,wire.injective eq ▸ ma'⟩
    · rintro ⟨idx,a,hb,hc,hm⟩
      exact ⟨idx,wire a,List.mem_map_of_mem hb,(cuts _ _).trans hc,List.mem_map_of_mem hm⟩
  have adj (u v : D.Site) : v ∈ D.neighbors u ↔ e v ∈ C.neighbors (e u) :=
    (OccurrenceGraph.adjacent _ _ _ _).trans ((or_congr (forward u v) (forward v u)).trans
      (OccurrenceGraph.adjacent _ _ _ _).symm)
  have degree (u : D.Site) : (D.neighbors u).card = (C.neighbors (e u)).card := by
    have same : (D.neighbors u).map e.toEmbedding = C.neighbors (e u) := by
      ext w
      obtain ⟨v,rfl⟩ := e.surjective w
      simp only [Finset.mem_map,Equiv.coe_toEmbedding,Equiv.apply_eq_iff_eq]
      exact (by
        constructor
        · rintro ⟨y,mem,rfl⟩; exact (adj u y).mp mem
        · exact fun mem => ⟨v,(adj u v).mpr mem,rfl⟩)
    rw [← same,Finset.card_map]
  refine ⟨?_,?_,order.length_eq⟩
  · change (d.banks.map List.length).sum = (c.banks.map List.length).sum
    rw [← OccurrenceGraph.sites,← OccurrenceGraph.sites]
    exact Fintype.card_congr e
  · change D.degree + 1 = C.degree + 1
    congr 1
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro u _
      rw [degree]
      exact Finset.le_sup (f := fun v => (C.neighbors v).card) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro w _
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [← degree]
      exact Finset.le_sup (f := fun u => (D.neighbors u).card) (Finset.mem_univ _)

/-- The factor-coded emitted child has the exact manuscript counts,
including after the successor's read-only elimination. -/
theorem rawSuccessor_counts {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) :
    let child := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    child.sites = (mergeChain c).sites ∧ incidence child = incidence (mergeChain c) ∧
      child.banks.length = pairCount c.banks.length := by
  let d := factorChildChain (factorExpandedBanks h)
  let original := mergeChain c
  have order : List.Forall₂ List.Perm d.banks ((mergeBanks c).map (rename (receiverRelabel h))) := by
    have trans {A : Type} {xs ys zs : List (List A)} (xy : List.Forall₂ List.Perm xs ys)
        (yz : List.Forall₂ List.Perm ys zs) : List.Forall₂ List.Perm xs zs := by
      induction xy generalizing zs with
      | nil => cases yz; exact List.Forall₂.nil
      | cons a _ ih => cases yz with | cons b tail => exact List.Forall₂.cons (a.trans b) (ih tail)
    exact trans (factorExpandedBanks_perm h) (transportedBanks_perm h)
  have relations := counts_of_bank_permutation (c := original) (d := d) (receiverRelabel h)
    (receiverRelabel_cut h) (List.forall₂_map_right_iff.mp order)
  change (Elim.elimChain d).sites = original.sites ∧ incidence (Elim.elimChain d) = incidence original ∧
    (Elim.elimChain d).banks.length = pairCount c.banks.length
  rw [Elim.elim_sites,Elim.elim_incidence,Elim.elim_length]
  exact ⟨relations.1,relations.2.1,relations.2.2.trans (merge_length c)⟩

/-- One step of the numerical recurrence for the parsed successor, with no
incidence-tagging premise. These bounds count occurrences before pricing
serialized name fields and work registers. -/
theorem rawSuccessor_recurrence {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c 12) :
    let child := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    child.banks.length = pairCount c.banks.length ∧
      incidence child ≤ bigK 12 * incidence c ^ 4 ∧
      child.sites ≤ bigK 12 * c.sites * incidence c ^ 5 := by
  obtain ⟨sites,inc,length⟩ := rawSuccessor_counts h
  have incidenceBound := Inc.merge_incidence_le hd degree
  have siteBound := merge_sites_le_Kc hd hro degree
  refine ⟨length,?_,?_⟩
  · rw [inc,bigK_eq,Nat.add_mul,Nat.one_mul]
    exact incidenceBound.trans (Nat.add_le_add_left (Nat.one_le_pow _ _ (one_le_incidence c)) _)
  · rw [sites]
    exact siteBound.trans (by gcongr; rw [bigK_eq]; omega)

end

end DepthReduction.Uniform.TerminalMergeReceiver
