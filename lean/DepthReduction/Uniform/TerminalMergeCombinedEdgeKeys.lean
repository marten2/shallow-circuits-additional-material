module

public import DepthReduction.Uniform.TerminalMergeSecondFactorSupport

/-! # Exact switch edge occurrence keys -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Pair PairData TerminalMergeBanks

noncomputable section

open scoped Classical

variable {k : ℕ}

def innerEdgeLive (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (a : ZMod (2^k) × Bool) : Prop :=
  let K := Popout.catReg hk S
  Popout.oddBit hk a.1 = false ∧ K.B a.1 ≠ (K.A*K.B*K.A) a.1

def innerEdgeOf (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (a : ZMod (2^k) × Bool) : ZMod (2^k) × ZMod (2^k) :=
  let K := Popout.catReg hk S
  (a.1, if a.2 then (K.A*K.B*K.A) a.1 else K.B a.1)

theorem innerEdgeOf_injOn (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    Set.InjOn (innerEdgeOf hk S) {a | innerEdgeLive hk S a} := by
  rintro ⟨u,b⟩ h₁ ⟨v,d⟩ _ eq
  have uv : u = v := congrArg Prod.fst eq
  subst v
  have value := congrArg Prod.snd eq
  obtain ⟨_, neq⟩ := h₁
  cases b <;> cases d <;> simp only [innerEdgeOf,Bool.false_eq_true,ite_false,ite_true] at value
  · rfl
  · exact (neq value).elim
  · exact (neq value.symm).elim
  · rfl

theorem innerEdgeOf_mem (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) (a : ZMod (2^k) × Bool)
    (h : innerEdgeLive hk S a) : innerEdgeOf hk S a ∈ Popout.switchEdges hk S := by
  obtain ⟨even,ne⟩ := h
  rcases a with ⟨u,b⟩
  apply (switchEdges_iff hk S u _).mpr
  refine ⟨even,ne,?_⟩
  cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem innerEdgeKeys_perm (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (((Finset.univ.filter (innerEdgeLive hk S)).toList).map (innerEdgeOf hk S)).Perm
      (Popout.switchEdges hk S).toList := by
  have nodup : (((Finset.univ.filter (innerEdgeLive hk S)).toList).map (innerEdgeOf hk S)).Nodup := by
    rw [List.nodup_map_iff_inj_on (Finset.nodup_toList _)]
    intro a ha b hb eq
    exact innerEdgeOf_injOn hk S (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 eq
  apply (List.perm_ext_iff_of_nodup nodup (Finset.nodup_toList _)).mpr
  rintro ⟨u,v⟩
  simp only [List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,live,eq⟩
    exact eq ▸ innerEdgeOf_mem hk S a live
  · intro h
    obtain ⟨even,ne,partner⟩ := (switchEdges_iff hk S u v).mp h
    rcases partner with rfl | rfl
    · exact ⟨(u,false),⟨even,ne⟩,rfl⟩
    · exact ⟨(u,true),⟨even,ne⟩,rfl⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
