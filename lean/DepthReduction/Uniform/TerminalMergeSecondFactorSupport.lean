module

public import DepthReduction.Manuscript.PairData

/-! # Distinct factor descriptors for the second-stage inner catalysts

A factor's constructor and source coordinates identify it independently
of the list order chosen by the finite-set enumeration in the physical
construction. Distinct positions in that list have distinct descriptors. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Pair PairData SwitchedReadout

noncomputable section

private theorem nodupChunks {α β : Type} (l : List α) (f : α → List β) (nodup : l.Nodup)
    (blocks : ∀ x, (f x).Nodup)
    (unique : ∀ {x y a}, a ∈ f x → a ∈ f y → x = y) :
    (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => blocks x, nodup.imp ?_⟩
  intro x y ne a ha hb
  exact ne (unique ha hb)

abbrev LeftPiece (P : PairData) := Σ i : P.T1, CatalystSplitting.Subsets (P.k1 i)

def factorTag {P : PairData} : Lit P → ℕ
  | .beta1 _ => 0
  | .erase _ => 1
  | .alpha2 _ => 2
  | .pair .. => 3
  | .edge .. => 4

private def leftPieceOf {P : PairData} : Lit P → Option (LeftPiece P)
  | .pair i T _ => some ⟨i,T⟩
  | .edge i T _ _ _ => some ⟨i,T⟩
  | _ => none

def leftFactors (P : PairData) (x : LeftPiece P) : List (Lit P) :=
  ((PairData.evens (P.k1_pos x.1)).map fun u => Lit.pair x.1 x.2 u) ++
    ((Popout.switchEdges (P.k1_pos x.1) x.2).toList.flatMap fun e =>
      x.2.val.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p)

private theorem leftFactors_piece (P : PairData) (x : LeftPiece P) (l : Lit P)
    (h : l ∈ leftFactors P x) : leftPieceOf l = some x := by
  rw [leftFactors,List.mem_append,List.mem_map,List.mem_flatMap] at h
  rcases h with ⟨u,_,rfl⟩ | ⟨e,_,he⟩
  · rfl
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rfl

private theorem leftFactors_nodup (P : PairData) (x : LeftPiece P) : (leftFactors P x).Nodup := by
  rw [leftFactors]
  refine List.Nodup.append ?_ ?_ ?_
  · apply (Finset.nodup_toList _).map
    intro u v h
    simpa only [Lit.pair.injEq,heq_eq_eq,true_and] using h
  · refine nodupChunks _ _ (Finset.nodup_toList _) ?_ ?_
    · intro e
      apply (Finset.nodup_toList _).map
      intro p q h
      simpa only [Lit.edge.injEq,heq_eq_eq,true_and] using h
    · intro e f l h₁ h₂
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h₁
      obtain ⟨q,_,h⟩ := List.mem_map.mp h₂
      have eq (e f : ZMod (2^P.k1 x.1) × ZMod (2^P.k1 x.1)) (p q : Fin (P.k1 x.1))
          (h : Lit.edge x.1 x.2 f.1 f.2 q = Lit.edge x.1 x.2 e.1 e.2 p) : e = f := by
        rw [Lit.edge.injEq] at h
        exact Prod.ext (eq_of_heq h.2.2.1).symm (eq_of_heq h.2.2.2.1).symm
      exact eq e f p q h
  · intro l ha hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hb
    obtain ⟨p,_,h⟩ := List.mem_map.mp he
    cases h

private def firstNative (P : PairData) (x : {a : P.Y // P.side a = .y1}) : List (Lit P) :=
  [Lit.beta1 x.val,Lit.erase x]

private theorem firstNative_tag (P : PairData) (x : {a : P.Y // P.side a = .y1}) (l : Lit P)
    (h : l ∈ firstNative P x) : factorTag l = 0 ∨ factorTag l = 1 := by
  simp only [firstNative,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem firstNative_unique (P : PairData) {x y : {a : P.Y // P.side a = .y1}} {l : Lit P}
    (h : l ∈ firstNative P x) (k : l ∈ firstNative P y) : x = y := by
  simp only [firstNative,List.mem_cons,List.not_mem_nil,or_false] at h k
  rcases h with rfl|rfl <;> rcases k with k|k
  · exact Subtype.ext (Lit.beta1.inj k)
  · cases k
  · cases k
  · exact Lit.erase.inj k

theorem hPrime_nodup (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) :
    (P.hPrime m S).Nodup := by
  unfold PairData.hPrime
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · exact nodupChunks _ (firstNative P) (Finset.nodup_toList _)
      (fun a => by simp [firstNative]) (firstNative_unique P)
  · exact (Finset.nodup_toList _).map
      (show Function.Injective (Lit.alpha2 : P.Y → Lit P) from fun _ _ h => Lit.alpha2.inj h)
  · intro l ha hb
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simpa [factorTag] using firstNative_tag P x (.alpha2 y) hx
  · exact nodupChunks _ (leftFactors P) (Finset.nodup_toList _) (leftFactors_nodup P)
      (fun {x y l} h₁ h₂ => Option.some.inj ((leftFactors_piece P x l h₁).symm.trans (leftFactors_piece P y l h₂)))
  · intro l hab hc
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hc
    have piece := leftFactors_piece P x l hx
    rcases List.mem_append.mp hab with ha|hb
    · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> cases piece
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      cases piece

private theorem hPrime_left_mem (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (f : Lit P) (x : LeftPiece P)
    (owner : leftPieceOf f = some x) :
    f ∈ P.hPrime m S ↔ Odd (P.mult m S x.1 x.2) ∧ f ∈ leftFactors P x := by
  unfold PairData.hPrime
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl <;> cases owner
      · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
        cases owner
    · obtain ⟨y,hy,hf⟩ := List.mem_flatMap.mp h
      have hfy : f ∈ leftFactors P y := hf
      have eq : x = y := Option.some.inj (owner.symm.trans (leftFactors_piece P y f hfy))
      subst y
      exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2,hfy⟩
  · rintro ⟨odd,hf⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,odd⟩),hf⟩

theorem beta1_mem_hPrime (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (a : P.Y) :
    Lit.beta1 a ∈ P.hPrime m S ↔ P.side a = .y1 ∧ Odd (P.s1 m S a) := by
  simp only [PairData.hPrime,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,
    Lit.beta1.injEq,reduceCtorEq,false_or,or_false,exists_false,and_false]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property,hb⟩
  · rintro ⟨side,odd⟩
    exact ⟨⟨a,side⟩,odd,rfl⟩

theorem erase_mem_hPrime (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (a : {a : P.Y // P.side a = .y1}) :
    Lit.erase a ∈ P.hPrime m S ↔ Odd (P.s1 m S a.val) := by
  simp [PairData.hPrime,List.mem_flatMap,List.mem_map]

theorem alpha2_mem_hPrime (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (a : P.Y) :
    Lit.alpha2 a ∈ P.hPrime m S ↔ Odd (P.s2 m S a) := by
  simp [PairData.hPrime,List.mem_flatMap,List.mem_map]

theorem pair_mem_hPrime (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) (u : ZMod (2^P.k1 a)) :
    Lit.pair a T u ∈ P.hPrime m S ↔ Odd (P.mult m S a T) ∧ Popout.oddBit (P.k1_pos a) u = false := by
  rw [hPrime_left_mem P m S (.pair a T u) ⟨a,T⟩ rfl]
  simp [leftFactors,List.mem_flatMap,List.mem_map,PairData.evens,heq_eq_eq]

theorem edge_mem_hPrime (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) (u v : ZMod (2^P.k1 a)) (p : Fin (P.k1 a)) :
    Lit.edge a T u v p ∈ P.hPrime m S ↔
      Odd (P.mult m S a T) ∧ (u,v) ∈ Popout.switchEdges (P.k1_pos a) T ∧ p ∈ T.val := by
  rw [hPrime_left_mem P m S (.edge a T u v p) ⟨a,T⟩ rfl]
  simp only [leftFactors,List.mem_append,List.mem_map,List.mem_flatMap,Finset.mem_toList,reduceCtorEq,
    and_false,exists_false,false_or,Lit.edge.injEq,heq_eq_eq,true_and]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨x,y⟩,he,q,hq,eu,ev,ep⟩
    simp only at eu ev ep
    subst x
    subst y
    subst q
    exact ⟨he,hq⟩
  · rintro ⟨he,hq⟩
    exact ⟨(u,v),he,p,hq,rfl,rfl,rfl⟩

/-- Membership of one switch edge decided by its two possible partners.
The inequality keeps both edges out when the matchings cancel. -/
theorem switchEdges_iff {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (u v : ZMod (2^k)) :
    (u,v) ∈ Popout.switchEdges hk S ↔
      Popout.oddBit hk u = false ∧
      let K := Popout.catReg hk S
      K.B u ≠ (K.A*K.B*K.A) u ∧ (v = K.B u ∨ v = (K.A*K.B*K.A) u) := by
  let K := Popout.catReg hk S
  have hit (M : Equiv.Perm (ZMod (2^k))) :
      (u,v) ∈ K.matchEdges M ↔ Popout.oddBit hk u = false ∧ M u = v := by
    simp only [Register.matchEdges,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨a,ha,rfl,e⟩
      exact ⟨ha,e⟩
    · rintro ⟨hu,hv⟩
      exact ⟨u,hu,rfl,hv⟩
  change (u,v) ∈ symmDiff (K.matchEdges K.B) (K.matchEdges (K.A*K.B*K.A)) ↔ _
  rw [Finset.mem_symmDiff,hit,hit]
  constructor
  · rintro (⟨⟨hu,h⟩,ne⟩|⟨⟨hu,h⟩,ne⟩)
    · exact ⟨hu,fun e => ne ⟨hu,e.symm.trans h⟩,Or.inl h.symm⟩
    · exact ⟨hu,fun e => ne ⟨hu,e.trans h⟩,Or.inr h.symm⟩
  · rintro ⟨hu,ne,e|e⟩
    · exact Or.inl ⟨⟨hu,e.symm⟩,fun a => ne (e.symm.trans a.2.symm)⟩
    · exact Or.inr ⟨⟨hu,e.symm⟩,fun a => ne (a.2.trans e)⟩

end

end DepthReduction.Uniform.TerminalMergeBanks
