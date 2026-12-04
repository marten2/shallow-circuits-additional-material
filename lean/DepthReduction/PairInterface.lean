module

public import DepthReduction.SwitchCount

/-! # Reading the two-bank bounds from the actual occurrence graph -/

@[expose] public section

namespace DepthReduction.Pairing

open Bank OccurrenceGraph

theorem numbered_site (p : Poly α) (b : ℕ) {s : OldSite α} (hs : s ∈ number b p) :
    ∃ i : Fin p.length, s = ⟨⟨b,i.val⟩,p.get i⟩ := by
  obtain ⟨⟨t,i⟩,ht,rfl⟩ := List.mem_map.mp hs
  have h := List.mem_zipIdx ht
  simp only [Nat.zero_add,Nat.sub_zero] at h
  exact ⟨⟨i,h.2.1⟩,by simp [h.2.2]⟩

theorem numbered_arity (p : Poly α) (b : ℕ) (h : degreeLE p d) :
    ∀ s ∈ number b p, s.axes.length ≤ d := by
  intro s hs
  obtain ⟨i,rfl⟩ := numbered_site p b hs
  exact h _ (List.get_mem ..)

variable {α : Type} [DecidableEq α]

private theorem neighbor_filter (ps : List (Poly α)) (cut : ℕ → α → Bool) (i : Fin ps.length)
    (v : Site ps) (test : List α → Bool)
    (neighbor : ∀ k : Fin (ps.get i).length, test ((ps.get i).get k) →
      (⟨i,k⟩ : Site ps) ∈ (graph ps cut).neighbors v) :
    ((ps.get i).filter test).length ≤ (graph ps cut).degree := by
  let p := ps.get i
  let ids := (List.finRange p.length).filter (test ∘ p.get)
  have count : ids.length = (p.filter test).length := by
    simpa only [List.filter_map,List.length_map] using
      congrArg (fun q => (q.filter test).length) (List.map_get_finRange p)
  let enc (k : ↥ids.toFinset) : ↥((graph ps cut).neighbors v) :=
    ⟨⟨i,k.val⟩,neighbor _ (by simpa [ids,p] using k.property)⟩
  have inj : Function.Injective enc := fun k l eq =>
    Subtype.ext (Fin.ext (congrArg (fun z : ↥((graph ps cut).neighbors v) => z.val.2.val) eq))
  calc
    _ = ids.length := count.symm
    _ = ids.toFinset.card := (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
    _ ≤ ((graph ps cut).neighbors v).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc inj
    _ ≤ _ := (graph ps cut).degree_bound v

omit [DecidableEq α] in
private theorem filter_axes (b : ℕ) (p : Poly α) (f : List α → Bool) :
    ((number b p).filter (fun s => f s.axes)).length = (p.filter f).length := by
  simpa only [List.filter_map,List.length_map,Function.comp_def] using
    congrArg (fun q => (q.filter f).length) (number_axes b p)

theorem graph_interface (ps : List (Poly α)) (cut : ℕ → α → Bool) (i j : Fin ps.length)
    (adj : i.val+1 = j.val) (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    Interface (cut j.val) (number i.val (ps.get i)) (number j.val (ps.get j))
      d (graph ps cut).degree := by
  refine ⟨numbered_arity _ _ (arity _ (List.get_mem ..)),numbered_arity _ _ (arity _ (List.get_mem ..)),
    number_unique ..,number_unique ..,?_,?_,?_⟩
  · intro s hs r hr
    obtain ⟨k,rfl⟩ := numbered_site _ _ hs
    obtain ⟨l,rfl⟩ := numbered_site _ _ hr
    intro eq
    have bad : i.val = j.val := congrArg SiteId.bank eq
    omega
  · intro s hs
    obtain ⟨k,rfl⟩ := numbered_site _ _ hs
    let pred (t : List α) := t.any (fun w => cut j.val w && ((ps.get i).get k).contains w)
    change ((number j.val (ps.get j)).filter (fun s => pred s.axes)).length ≤ _
    rw [show ((number j.val (ps.get j)).filter _).length = ((ps.get j).filter pred).length from
      filter_axes j.val (ps.get j) pred]
    apply neighbor_filter ps cut j ⟨i,k⟩
    intro l h
    obtain ⟨w,hr,h⟩ := List.any_eq_true.mp h
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    exact (adjacent ps cut _ _).mpr (Or.inl ⟨adj,w,by simpa [term] using hl,hc,hr⟩)
  · intro r hr
    obtain ⟨l,rfl⟩ := numbered_site _ _ hr
    let pred (t : List α) := ((ps.get j).get l).any (fun w => cut j.val w && t.contains w)
    change ((number i.val (ps.get i)).filter (fun s => pred s.axes)).length ≤ _
    rw [show ((number i.val (ps.get i)).filter _).length = ((ps.get i).filter pred).length from
      filter_axes i.val (ps.get i) pred]
    apply neighbor_filter ps cut i ⟨j,l⟩
    intro k h
    obtain ⟨w,hr,h⟩ := List.any_eq_true.mp h
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    exact (adjacent ps cut _ _).mpr (Or.inr ⟨adj,w,by simpa [term] using hl,hc,hr⟩)

end DepthReduction.Pairing
