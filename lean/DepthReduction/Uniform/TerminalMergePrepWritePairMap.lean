module

public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalModel

/-! # The simultaneous physical pair-write basis map -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev PairWriteResources (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).Res

/-- Only logical resources of a pair appear in the write permutation. -/
def globalWriteResource (c : ActiveChain) :
    GlobalWriteIn c ⊕ GlobalWriteOut c ↪ PairWriteResources c where
  toFun
    | .inl a => ⟨a.1,(pairData c a.1).uFEa (.inl a.2)⟩
    | .inr b => ⟨b.1,(pairData c b.1).uFEa (.inr b.2)⟩
  inj' := by
    rintro (⟨J,a⟩ | ⟨J,a⟩) (⟨K,b⟩ | ⟨K,b⟩) eq <;>
      obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp eq <;>
      have arg := (pairData c J).uFEa.injective (eq_of_heq same) <;>
      cases arg <;> rfl

theorem globalWriteResource_local (c : ActiveChain) (J : Fin (nPairs c))
    (v : (pairData c J).KinW ⊕ (pairData c J).RecT) :
    globalWriteResource c (Sum.map (Sigma.mk J) (Sigma.mk J) v) =
      ⟨J,(pairData c J).uFEa v⟩ := by cases v <;> rfl

/-- The basis map of the global write in an arbitrary ambient layout. -/
def pairUFMove {W : Type} (c : ActiveChain) (place : PairWriteResources c ↪ W) (x : W → Bool) : W → Bool :=
  let e := (globalWriteResource c).trans place
  glue e (CoherentWrite.move (CoherentWrite.values (globalWriteRows c)) CoherentWrite.controls (x ∘ e)) x

end

end DepthReduction.Uniform.TerminalMergeReceiver
