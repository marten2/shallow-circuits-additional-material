module

public import DepthReduction.Uniform.TerminalMergePortPrepFirst

/-! # The source descriptor for the pre-hop wire of a shared port -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalNameFlatten TerminalSeedSerialize PairingQueries

noncomputable section

/-- The extra wire of a shared teleportation port, as a merge resource. -/
def sharedPortPreRes (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (shared : ySide c J a = .y1) : Res c :=
  .inl ⟨J,⟨.pre ⟨a,shared⟩,rfl⟩⟩

/-- Unlike the port and work tags 1 and 2, the pre-hop pair-wire tag is 3. -/
def exteriorPreCode (pair wire : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair (pairQuery (smallQuery 3) wire))

theorem exteriorPreCode_eval (pair wire : Query) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (shared : ySide c J a = .y1) (t : Input) (i : ℕ)
    (pVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (exteriorPreCode pair wire).eval t i = factorPositionCode old (.inr (sharedPortPreRes c J a shared)) := by
  simp only [exteriorPreCode,pairQuery_eval,smallQuery_eval,pVal,wVal]
  rfl

theorem placedTelPort_pre (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (shared : ySide s.chain J a = .y1) :
    placedTelPort s h rows old inj J a (.inr ⟨(),shared⟩) =
      endpointAmbient s h rows old inj (.inr (sharedPortPreRes s.chain J a shared)) := rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
