module

public import DepthReduction.Uniform.TerminalMergePrepTelChart
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # The enlarged catalyst chart on initialized private work -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
attribute [local instance] Merge.decRes

/-- The extra catalyst registers use the same zero-suffix embedding as the
rest of the emitted merge, regardless of the order of its seed/work sites. -/
theorem canonicalTelAmbient_cleanPrefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket ((s.old.sum (Merge.mergeEmitter.fresh s)).Wire)) :
    let A := alignedPrepAmbient s h rows order old inj
    let E := canonicalTelAmbient s h rows order old inj
    relabel E (catalystZeroPad ψ) = cleanPrefix (Nat.le_add_right ..) (relabel A ψ) := by
  let n := CanonicalMergeOldWidth s
  let N := CanonicalMergeWidth s
  let fit : n ≤ N := Nat.le_add_right ..
  let A := alignedPrepAmbient s h rows order old inj
  let E := canonicalTelAmbient s h rows order old inj
  let L := writePrefixLayout n N fit
  funext x
  have front (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire) : E (.inl w) = L (.inl (A w)) :=
    canonicalTelAmbient_old s h rows order old inj w
  have back (r : TelTail s.chain) : n ≤ (E (.inr r)).val := by
    by_contra! less
    let j : Fin n := ⟨(E (.inr r)).val,less⟩
    have same : E (.inl (A.symm j)) = E (.inr r) := by
      rw [front,Equiv.apply_symm_apply]
      exact Fin.ext rfl
    cases E.injective same
  have zeros : (∀ r : TelTail s.chain, x (E (.inr r)) = false) ↔
      ∀ j : Fin (N-n), x (L (.inr j)) = false := by
    rw [writePrefixClean_iff]
    constructor
    · intro hz j last
      obtain ⟨z,rfl⟩ := E.surjective j
      cases z with
      | inl w => rw [front] at last; exact ((A w).isLt.not_ge last).elim
      | inr r => exact hz r
    · exact fun hz r => hz _ (back r)
  have words : x ∘ E ∘ Sum.inl = x ∘ L ∘ Sum.inl ∘ A := funext fun w => congrArg x (front w)
  simp only [catalystZeroPad,cleanPrefix,relabel,cleanInput,Function.comp_apply]
  by_cases hz : ∀ r : TelTail s.chain, x (E (.inr r)) = false
  · rw [if_pos hz,if_pos (zeros.mp hz)]
    exact congrArg ψ words
  · rw [if_neg hz,if_neg (mt zeros.mpr hz)]

end

end DepthReduction.Uniform.TerminalMergeReceiver
