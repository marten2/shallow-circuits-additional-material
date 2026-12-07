module

public import DepthReduction.Uniform.TerminalMergePrepWriteCleanSlice
public import DepthReduction.Uniform.TerminalMergePrepWritePrefixLayout

/-! # Place the numbered coherent writer and its clean scratch in the full pass -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalOrigins TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- At the actual emitted write boundary all wires after the computed
prefix are available in the standard clean-input state. -/
theorem beforeMergeWrite_factor (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (ψ : Ket s.old.Wire)
    (fits : prepWritePrefix s h rows ≤
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :
    ∃ ξ : Ket (Fin (prepWritePrefix s h rows)),
      relabel (alignedPrepAmbient s h rows order old inj) (tensor ψ
        (run (ι := Res s.chain) (beforeMergeWrite s.chain) (NativeBank.basis fun _ => false))) =
      relabel (writePrefixLayout _ _ fits) (cleanInput ξ) := by
  apply writePrefix_factor
  intro word q late dirty
  exact beforeMergeWrite_clean_suffix s h rows order old inj ψ word q late dirty

end

end DepthReduction.Uniform.TerminalMergeReceiver
