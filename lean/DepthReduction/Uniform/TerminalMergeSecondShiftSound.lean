module

public import DepthReduction.Uniform.TerminalMergeSecondShiftBank

/-! # Every live slot of the packed κ₂ shift has a manuscript occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver

theorem innerRecordOption_sound (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (subset half arm : ℕ) (row : List (Sym c))
    (picked : innerRecordOption z c J x subset half arm = some row) :
    ∃ S : CatalystSplitting.Subsets ((pairData c J).tOf x+2),
      (if z then 1 else 0) ∈ S.val ∧ row ∈ mInR c J x S := by
  let P := pairData c J
  let k := P.tOf x+2
  by_cases positive : 0 < subset
  · by_cases fit : subset < 2^k
    · by_cases evFit : 2*half < 2^k
      · let S := subsetFromName k subset positive fit
        let u : ZMod (2^k) := (2*half : ℕ)
        rw [innerRecordOption,dite_eq_left positive,dite_eq_left fit,ite_eq_left evFit] at picked
        change (if (if z then 1 else 0) ∈ S.val then
          if arm = 0 then some (innerBaseReadTerm c J x S u)
          else innerSwitchOption (decide (4 ≤ arm)) c J x S u ((arm-1)%3)
          else none) = some row at picked
        have even : Popout.oddBit (Kernels.inner_hk _) u = false := by
          rw [oddBit_eq,show u.val = 2*half from (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt evFit)]
          have mod : (2*half)%2 ≠ 1 := by omega
          exact decide_eq_false mod
        let ready : Fin k := if z then 1 else 0
        by_cases includes : ready ∈ S.val
        · rw [ite_eq_left includes] at picked
          refine ⟨S,includes,?_⟩
          by_cases base : arm = 0
          · rw [ite_eq_left base] at picked
            have eq := Option.some.inj picked
            subst row
            exact innerBaseReadTerm_mem_mInR c J x S u even
          · rw [ite_eq_right base] at picked
            unfold innerSwitchOption at picked
            let p := (arm-1)%3
            by_cases fits : p < P.tOf x
            · rw [dite_eq_left fits] at picked
              let j : Fin (P.tOf x) := ⟨p,fits⟩
              by_cases selected : j.succ.succ ∈ S.val ∧ (P.catIn x S).B u ≠
                ((P.catIn x S).A*(P.catIn x S).B*(P.catIn x S).A) u
              · rw [ite_eq_left selected] at picked
                have eq := Option.some.inj picked
                subst row
                exact innerSwitchReadTerm_mem_mInR _ c J x S _ u selected.1 even selected.2
              · rw [ite_eq_right selected] at picked
                contradiction
            · rw [dite_eq_right fits] at picked
              contradiction
        · rw [ite_eq_right includes] at picked
          contradiction
      · rw [innerRecordOption,dite_eq_left positive,dite_eq_left fit,ite_eq_right evFit] at picked
        contradiction
    · rw [innerRecordOption,dite_eq_left positive,dite_eq_right fit] at picked
      contradiction
  · rw [innerRecordOption,dite_eq_right positive] at picked
    contradiction

theorem innerShiftCandidate_sound (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (bound : ℕ) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (slot : ℕ) (row : List (Sym c)) (swapped : swapAt (pairData c J) m S u = some τ)
    (picked : innerShiftCandidate z c J m S τ bound leftArity slot = some row) :
    row ∈ outerShiftTerms z c J m S u := by
  unfold innerShiftCandidate at picked
  dsimp only at picked
  split at picked
  · rename_i h
    let i : Fin (orderedFactors (pairData c J) m S bound).length := ⟨slot/innerRecordRadix,h⟩
    let k := Classical.choose (orderedFactor_litOf c J m S τ bound leftArity i)
    obtain ⟨T,sel,mem⟩ := innerRecordOption_sound z c J ⟨m,S,τ,k⟩ _ _ _ row picked
    rw [outerShiftTerms_swapAt,swapped]
    apply List.mem_flatMap.mpr
    refine ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨T,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sel⟩),?_⟩
    exact ((innerTerms_perm _ ⟨m,S,τ,k⟩ T).map (List.map (recvOr c J (inRecv c J ⟨m,S,τ,k⟩)))).mem_iff.mpr mem
  · contradiction

end DepthReduction.Uniform.TerminalMergeSchedule
