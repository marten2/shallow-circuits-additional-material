module

public import DepthReduction.Uniform.TerminalMergeSecondShiftSound

/-! # Canonical packed visits for the underlying inner-term occurrences -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver

private theorem evenHalve_eq {n : ℕ} (hn : 1 ≤ n) (u : ZMod (2^n))
    (even : Popout.oddBit hn u = false) : 2*(u.val/2) = u.val := by
  rw [oddBit_eq,decide_eq_false_iff_not] at even
  omega

private theorem innerRecordOption_encoded (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (arm : ℕ)
    (includes : (if z then 1 else 0) ∈ S.val) (even : Popout.oddBit (Kernels.inner_hk _) u = false) :
    innerRecordOption z c J x (subsetName S) (u.val/2) arm =
      if arm = 0 then some (innerBaseReadTerm c J x S u)
      else innerSwitchOption (decide (4 ≤ arm)) c J x S u ((arm-1)%3) := by
  let n := (pairData c J).tOf x+2
  have coord : 2*(u.val/2) = u.val := evenHalve_eq (Kernels.inner_hk _) u even
  have p := subsetName_positive S
  have f := subsetName_lt S
  have e : 2*(u.val/2) < 2^n := by
    rw [coord]
    exact u.val_lt
  unfold innerRecordOption
  rw [dite_eq_left p,dite_eq_left f,ite_eq_left e]
  have t : subsetFromName n (subsetName S) p f = S :=
    subsetName_injective (subsetFromName_spec n (subsetName S) p f)
  have v : (((2*(u.val/2)) : ℕ) : ZMod (2^n)) = u := by rw [coord,ZMod.natCast_zmod_val]
  change (if (if z then 1 else 0) ∈ (subsetFromName n (subsetName S) p f).val then
    if arm = 0 then some (innerBaseReadTerm c J x (subsetFromName n (subsetName S) p f) ↑(2*(u.val/2) : ℕ))
    else innerSwitchOption (decide (4 ≤ arm)) c J x (subsetFromName n (subsetName S) p f) ↑(2*(u.val/2) : ℕ) ((arm-1)%3)
    else none) = _
  rw [t,v,ite_eq_left includes]

theorem innerRecordOption_baseSlot (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2)))
    (includes : (if z then 1 else 0) ∈ S.val) (even : Popout.oddBit (Kernels.inner_hk _) u = false) :
    innerRecordOption z c J x (subsetName S) (u.val/2) 0 = some (innerBaseReadTerm c J x S u) := by
  rw [innerRecordOption_encoded z c J x S u 0 includes even,ite_eq_left rfl]

def switchArm (conjugated : Bool) (p : ℕ) : ℕ :=
  (if conjugated then 4 else 1)+p

theorem innerRecordOption_switchSlot (z conjugated : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (p : Fin ((pairData c J).tOf x))
    (includes : (if z then 1 else 0) ∈ S.val) (even : Popout.oddBit (Kernels.inner_hk _) u = false)
    (selected : p.succ.succ ∈ S.val) (different : ((pairData c J).catIn x S).B u ≠
      (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u) :
    innerRecordOption z c J x (subsetName S) (u.val/2) (switchArm conjugated p.val) =
      some (innerSwitchReadTerm conjugated c J x S p u) := by
  let arm := switchArm conjugated p.val
  have arity := innerArity_le_five x
  have pFit := p.isLt
  have positive : arm ≠ 0 := by cases conjugated <;> simp [arm,switchArm]
  have b : decide (4 ≤ arm) = conjugated := by
    cases conjugated
    · exact decide_eq_false (by change ¬4 ≤ 1+p.val; omega)
    · exact decide_eq_true (by change 4 ≤ 4+p.val; omega)
  have slotEq : (arm-1)%3 = p.val := by
    cases conjugated
    · change ((1+p.val)-1)%3 = p.val
      omega
    · change ((4+p.val)-1)%3 = p.val
      omega
  rw [innerRecordOption_encoded z c J x S u arm includes even,ite_eq_right positive,b,slotEq]
  unfold innerSwitchOption
  rw [dite_eq_left p.isLt]
  exact ite_eq_left ⟨selected,different⟩

def packedInnerRecord (ordinal subset half arm : ℕ) : ℕ :=
  ordinal*innerRecordRadix + (subset*16+half)*7+arm

theorem packedInnerRecord_decode (ordinal subset half arm : ℕ)
    (subFit : subset < 32) (halfFit : half < 16) (armFit : arm < 7) :
    let idx := packedInnerRecord ordinal subset half arm
    let inner := idx%innerRecordRadix
    idx/innerRecordRadix = ordinal ∧ inner/(16*7) = subset ∧ inner/7%16 = half ∧ inner%7 = arm := by
  change (ordinal*3584+(subset*16+half)*7+arm)/3584 = ordinal ∧
    ((ordinal*3584+(subset*16+half)*7+arm)%3584)/(16*7) = subset ∧
    ((ordinal*3584+(subset*16+half)*7+arm)%3584)/7%16 = half ∧
    ((ordinal*3584+(subset*16+half)*7+arm)%3584)%7 = arm
  omega

theorem packedInnerRecord_lt (ordinal subset half arm count : ℕ)
    (ordFit : ordinal < count) (subFit : subset < 32) (halfFit : half < 16) (armFit : arm < 7) :
    packedInnerRecord ordinal subset half arm < count*innerRecordRadix := by
  change ordinal*3584+(subset*16+half)*7+arm < count*3584
  omega

/-- Each manuscript factor rank and legal inner coordinate has a canonical
row in the packed factor schedule. Equality of output monomials does not
enter this address recovery. -/
theorem innerShiftCandidate_visit (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (τ : (pairData c J).Tau m S)
    (bound : ℕ) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (k : Fin ((pairData c J).hPrime m S).length) (subset half arm : ℕ)
    (subFit : subset < 32) (halfFit : half < 16) (armFit : arm < 7) :
    ∃ slot < (orderedFactors (pairData c J) m S bound).length*innerRecordRadix,
      innerShiftCandidate z c J m S τ bound leftArity slot =
        innerRecordOption z c J ⟨m,S,τ,k⟩ subset half arm := by
  let P := pairData c J
  let f : Lit P := P.litOf ⟨m,S,τ,k⟩
  have origin : f ∈ P.hPrime m S := List.get_mem _ _
  have now : f ∈ orderedFactors P m S bound :=
    (orderedFactors_perm c J m S bound leftArity).mem_iff.mpr origin
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp now
  let slot := packedInnerRecord i.val subset half arm
  refine ⟨slot,packedInnerRecord_lt _ _ _ _ _ i.isLt subFit halfFit armFit,?_⟩
  obtain ⟨ord,sub,coord,tag⟩ := packedInnerRecord_decode i.val subset half arm subFit halfFit armFit
  unfold innerShiftCandidate
  dsimp only at ord sub coord tag ⊢
  have fits : slot/innerRecordRadix < (orderedFactors P m S bound).length := by
    change packedInnerRecord i.val subset half arm / innerRecordRadix < _
    rw [ord]
    exact i.isLt
  rw [dite_eq_left fits,sub,coord,tag]
  let j : Fin (orderedFactors P m S bound).length := ⟨slot/innerRecordRadix,fits⟩
  have sameOrdinal : j = i := Fin.ext ord
  let other := Classical.choose (orderedFactor_litOf c J m S τ bound leftArity i)
  have otherEq := Classical.choose_spec (orderedFactor_litOf c J m S τ bound leftArity i)
  have same : other = k := (hPrime_nodup P m S).injective_get (otherEq.trans eq)
  change innerRecordOption z c J
    ⟨m,S,τ,Classical.choose (orderedFactor_litOf c J m S τ bound leftArity j)⟩ subset half arm = _
  rw [sameOrdinal]
  change innerRecordOption z c J ⟨m,S,τ,other⟩ subset half arm = _
  rw [same]

end DepthReduction.Uniform.TerminalMergeSchedule
