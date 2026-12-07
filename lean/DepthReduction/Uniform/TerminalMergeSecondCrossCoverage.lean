module

public import DepthReduction.Uniform.TerminalMergeSecondCrossStream

/-! # Exact coverage of the serialized D₁ factor lanes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks

theorem crossFactors_nodup (kind : CrossFactorKind) (P : PairData)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) :
    (crossFactors kind P m S bound).Nodup := by
  unfold crossFactors
  apply List.Nodup.filterMap _ List.nodup_range
  intro a b f ha hb
  exact (crossFactorAt_info kind P m S bound a f (Option.mem_def.mp ha)).1.symm.trans
    (crossFactorAt_info kind P m S bound b f (Option.mem_def.mp hb)).1

theorem mem_crossFactors_iff (kind : CrossFactorKind) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) (f : Lit (pairData c J)) :
    f ∈ crossFactors kind (pairData c J) m S bound ↔
      f ∈ (pairData c J).hPrime m S ∧ crossFactorLane f = some kind := by
  let P := pairData c J
  rw [crossFactors,List.mem_filterMap]
  constructor
  · rintro ⟨slot,_,ep⟩
    exact ⟨crossFactorAt_valid kind P m S bound slot f ep,(crossFactorAt_info kind P m S bound slot f ep).2⟩
  · rintro ⟨mem,lane⟩
    cases f with
    | beta1 _ | erase _ | alpha2 _ => simp [crossFactorLane] at lane
    | pair a T u =>
      have eq : .pair = kind := Option.some.inj lane
      subst kind
      let p : Fin (P.k1 a) := ⟨0,P.k1_pos a⟩
      have even := (pair_mem_hPrime P m S a T u).mp mem |>.2
      refine ⟨_,List.mem_range.mpr (encodedSlot_inBank c J bound a T p u (leftArity a)),?_⟩
      rw [crossFactorAt_pair P m S bound a T p u (leftArity a) even]
      simp [p]
      exact mem
    | edge a T u v p =>
      let K := P.catK1 a T
      obtain ⟨even,different,partner⟩ := (switchEdges_iff (P.k1_pos a) T u v).mp
        ((edge_mem_hPrime P m S a T u v p).mp mem).2.1
      change K.B u ≠ (K.A*K.B*K.A) u at different
      change v = K.B u ∨ v = (K.A*K.B*K.A) u at partner
      let conjugated := decide (v ≠ K.B u)
      have eq : .edge conjugated = kind := Option.some.inj lane
      subst kind
      have actual : (if conjugated then (K.A*K.B*K.A) u else K.B u) = v := by
        rcases partner with hb|ha
        · simp [conjugated,hb]
        · have nev : v ≠ K.B u := ha ▸ different.symm
          have active : conjugated = true := decide_eq_true nev
          rw [ite_eq_left active,← ha]
      refine ⟨_,List.mem_range.mpr (encodedSlot_inBank c J bound a T p u (leftArity a)),?_⟩
      rw [crossFactorAt_edge conjugated P m S bound a T p u (leftArity a) even,actual]
      simp
      exact mem

theorem crossFactors_perm (kind : CrossFactorKind) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    (crossFactors kind (pairData c J) m S bound).Perm
      (((pairData c J).hPrime m S).filter (fun f => decide (crossFactorLane f = some kind))) := by
  apply (List.perm_ext_iff_of_nodup (crossFactors_nodup kind _ m S bound) ((hPrime_nodup _ m S).filter _)).mpr
  intro f
  simp only [mem_crossFactors_iff kind c J m S bound leftArity,List.mem_filter,decide_eq_true_eq]

end DepthReduction.Uniform.TerminalMergeSchedule
