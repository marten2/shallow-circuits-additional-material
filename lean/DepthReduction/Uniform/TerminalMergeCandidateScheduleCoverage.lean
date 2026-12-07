module

public import DepthReduction.Uniform.TerminalMergeCandidateScheduleBank

/-! # Base-bank coverage of the guarded scheduler

Every typed matching occurrence has its packed address, and every
emitted term lies in the actual manuscript retirement writer for
the two first-stage retirement components.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

theorem digitRoundtrip (bound mono subset literal even : ℕ)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) :
    let s := slotIndex bound mono subset literal even
    let x := s/2^bound
    let y := x/(bound+1)
    y/2^bound = mono ∧ y%2^bound = subset ∧ x%(bound+1) = literal ∧ s%2^bound = even := by
  let q := TerminalSeedSerialize.smallQuery (slotIndex bound mono subset literal even)
  let t := Input.ofList []
  have h := slotFields_eval bound mono subset literal even q t 0 (TerminalSeedSerialize.smallQuery_eval _ _ _)
    hs hl he
  simpa only [monomialOrdinal,subsetOrdinal,literalOrdinal,endpointOrdinal,beforeLiteral,beforeEndpoint,
    Query.eval,Arith.eval,TerminalSeedSerialize.smallQuery_eval,slotModulus_eval,q] using h

theorem slotSpec_encoded (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m)))
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false) :
    slotSpec c J r bound (slotIndex bound m.val.val (subsetName S) p.val (u.val/2)) =
      firstBaseTerm c J r ((pairData c J).wire1 m p) m S p u := by
  let n := (pairData c J).k1 m
  have pFit : p.val < n := p.isLt
  have uFit : u.val < 2^n := u.val_lt
  have powLe : 2^n ≤ 2^bound := Nat.pow_le_pow_right (by decide) degreeFit
  have sFit : subsetName S < 2^n := subsetName_lt S
  have modEven : u.val % 2 ≠ 1 := by rwa [oddBit_eq,decide_eq_false_iff_not] at even
  have e : 2*(u.val/2) = u.val := by omega
  obtain ⟨eqM,eqS,eqP,eqU⟩ := digitRoundtrip bound m.val.val (subsetName S) p.val (u.val/2)
    (sFit.trans_le powLe) (by omega) (by omega)
  unfold slotSpec
  dsimp only at eqM eqS eqP eqU ⊢
  rw [eqM,eqS,eqP,eqU]
  unfold baseSlotSpec
  rw [dite_eq_left m.val.isLt]
  dsimp only
  have valid : inRectangle bound n (subsetName S) p.val (u.val/2) :=
    ⟨degreeFit,pFit,subsetName_positive S,sFit,by omega⟩
  change inRectangle bound ((pairData c J).D1.get m.val).length (subsetName S) p.val (u.val/2) at valid
  rw [dite_eq_left valid]
  have setEq : subsetFromName n (subsetName S) valid.2.2.1 valid.2.2.2.1 = S :=
    subsetName_injective (subsetFromName_spec n (subsetName S) _ _)
  have coordEq : (((2*(u.val/2)):ℕ) : ZMod (2^n)) = u := by rw [e,ZMod.natCast_zmod_val]
  change firstBaseTerm c J r ((pairData c J).wire1 m p) m
    (subsetFromName n (subsetName S) valid.2.2.1 valid.2.2.2.1) p (↑(2*(u.val/2) : ℕ)) = _
  rw [setEq,coordEq]

theorem encodedSlot_inBank (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m)))
    (degreeFit : (pairData c J).k1 m ≤ bound) :
    slotIndex bound m.val.val (subsetName S) p.val (u.val/2) <
      (pairData c J).D1.length*2^bound*(bound+1)*2^bound := by
  have strictly (x y k r : ℕ) (xy : x < y) (rk : r < k) : x*k+r < y*k := by
    calc
      x*k+r < x*k+k := Nat.add_lt_add_left rk _
      _ = (x+1)*k := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ y*k := Nat.mul_le_mul_right _ xy
  have powLe := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) degreeFit
  have sFit := (subsetName_lt S).trans_le powLe
  have pFit := p.isLt
  have uFit := u.val_lt.trans_le powLe
  exact strictly _ _ _ _ (strictly _ _ _ _ (strictly _ _ _ _ m.val.isLt sFit) (by omega)) (by omega)

theorem baseBankSpec_complete (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (p : Fin ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) (term : List (Merge.Sym c))
    (degreeFit : (pairData c J).k1 m ≤ bound) (even : Popout.oddBit ((pairData c J).k1_pos m) u = false)
    (emits : firstBaseTerm c J r ((pairData c J).wire1 m p) m S p u = some term) :
    term ∈ baseBankSpec c J r bound := by
  apply List.mem_filterMap.mpr
  refine ⟨slotIndex bound m.val.val (subsetName S) p.val (u.val/2),List.mem_range.mpr
    (encodedSlot_inBank c J bound m S p u degreeFit),?_⟩
  rw [slotSpec_encoded c J r bound m S p u degreeFit even,emits]

theorem slotSpec_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound slot : ℕ)
    (term : List (Merge.Sym c)) (first : r = .w0Z ∨ r = .w1X)
    (comesFrom : slotSpec c J r bound slot = some term) : term ∈ retWriter c J := by
  unfold slotSpec baseSlotSpec at comesFrom
  dsimp only at comesFrom
  split at comesFrom
  · split at comesFrom
    · refine firstBaseTerm_mem_retWriter c J r _ _ _ _ _ term first ?_ comesFrom
      rw [oddBit_eq,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (Popout.two_dvd_pow (PairData.k1_pos _ _)),
        decide_eq_false_iff_not]
      omega
    · cases comesFrom
  · cases comesFrom

theorem baseBankSpec_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (term : List (Merge.Sym c)) (first : r = .w0Z ∨ r = .w1X)
    (emits : term ∈ baseBankSpec c J r bound) : term ∈ retWriter c J := by
  obtain ⟨s,_,hs⟩ := List.mem_filterMap.mp emits
  exact slotSpec_mem_retWriter c J r bound s term first hs

end DepthReduction.Uniform.TerminalMergeSchedule
