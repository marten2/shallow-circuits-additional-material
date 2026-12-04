module

public import DepthReduction.Manuscript.MixedClocks

/-! # Collecting disjoint local ports into a logical register -/

@[expose] public section

namespace DepthReduction.Manuscript
open Circuit Exact

noncomputable section

variable {W : Type} [DecidableEq W]

private def joinEmbedding {A B : Type} (a : A ↪ W) (b : B ↪ W)
    (sep : ∀ i j, a i ≠ b j) : A ⊕ B ↪ W :=
  ⟨Sum.elim a b,by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact congrArg Sum.inr (b.injective h)⟩

omit [DecidableEq W] in
private theorem join_range {A B : Type} (a : A ↪ W) (b : B ↪ W)
    (sep : ∀ i j, a i ≠ b j) :
    Set.range (joinEmbedding a b sep) = Set.range a ∪ Set.range b := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

/-- Collect the given local sites, in order, into a register of exactly
their number of wires. Its image is exactly the union of their supports. -/
theorem collect_local_sites (ss : List (OneSite W))
    (h : ss.Pairwise (fun a b => Disjoint a.gate.support b.gate.support)) :
    ∃ (e : (localWires ss.length).Wire ↪ W) (U : Fin ss.length → LocalUnitary 1),
      (localSites ss.length U).map (OneSite.move e) = ss ∧
      ∀ w, w ∈ Set.range e ↔ ∃ s ∈ ss, w ∈ s.gate.support := by
  induction ss with
  | nil =>
    let e : (localWires 0).Wire ↪ W := ⟨Empty.elim,fun a => a.elim⟩
    refine ⟨e,Fin.elim0,rfl,?_⟩
    intro w
    simp [e,Set.range]
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨e,U,collect,image⟩ := ih ht
    have sep (i : Fin 1) (j : (localWires ss.length).Wire) : s.1 i ≠ e j := by
      intro he
      obtain ⟨r,hr,rmem⟩ := (image (e j)).mp ⟨j,rfl⟩
      have smem : s.1 i ∈ s.gate.support := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact Finset.disjoint_left.mp (hs r hr) smem (he ▸ rmem)
    let f := joinEmbedding s.1 e sep
    refine ⟨f,Fin.cons s.2 U,?_,?_⟩
    · simp only [List.length_cons,localSites,List.map_cons,List.map_map,Fin.cons_zero,Fin.cons_succ]
      congr 1
    · intro w
      rw [join_range]
      constructor
      · rintro (⟨i,rfl⟩|hw)
        · exact ⟨s,by simp,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
        · obtain ⟨r,hr,hmem⟩ := (image w).mp hw
          exact ⟨r,by simp [hr],hmem⟩
      · rintro ⟨r,hr,hmem⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hmem
          exact Or.inl ⟨i,hi⟩
        · exact Or.inr ((image w).mpr ⟨r,hr,hmem⟩)

end
end DepthReduction.Manuscript
