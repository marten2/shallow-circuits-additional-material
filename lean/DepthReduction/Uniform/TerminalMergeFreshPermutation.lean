module

public import DepthReduction.Uniform.TerminalMergeScratchAllocation

/-! # Exact merge allocation for any occurrence order within a bank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination TerminalSourceOrdinaryFrame
  CircuitCode SerializedSeedNames ShorProductCoefficientStream Efficient TerminalNameFlatten

set_option backward.isDefEq.respectTransparency false

/-- The allocated size depends only on the multiset of literals in each
emitted bank. Rearranging monomial occurrences leaves every tag count exact. -/
theorem mergeTagCount_perm_eval (f : Bool) (tag : ℕ) (banks : Transducer) (t : Input)
    (actual expected : NamedBanks) (bankExact : banks.output t = nestedNameTape actual)
    (perm : List.Forall₂ List.Perm actual expected) :
    (mergeTagCount f tag banks).eval t 0 =
      ((flatNames expected).filter (hasMergeTag f tag)).dedup.length := by
  rw [mergeTagCount_eval f tag banks t actual bankExact]
  clear bankExact
  have allNames : (flatNames actual).Perm (flatNames expected) := by
    induction perm with
    | nil => exact List.Perm.nil
    | @cons left right ls rs head tail ih =>
      have headNames : left.flatten.Perm right.flatten := by
        simpa only [List.flatMap_id] using head.flatMap (f := id) (g := id) (fun _ _ => List.Perm.refl _)
      simpa only [flatNames,List.flatMap_cons] using headNames.append ih
  exact ((allNames.filter (hasMergeTag f tag)).dedup).length_eq

/-- Exact allocated width from ordinary source bytes even when physical
substitution emits the monomial occurrences in a different order. -/
theorem ordinaryFreshWidthQuery_factor_perm_eval {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    {bs : List (Poly (Merge.Sym (Elim.elimChain (orderedRelayChain p))))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks (Elim.elimChain (orderedRelayChain p))))
    (old : (Elim.elimChain (orderedRelayChain p)).Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer) (actual : NamedBanks)
    (bankExact : banks.output (Input.ofList (encode p).bits) = nestedNameTape actual)
    (perm : List.Forall₂ List.Perm actual (factorEncodedBanks h old)) :
    (ordinaryFreshWidthQuery banks).eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.Res (Elim.elimChain (orderedRelayChain p))) := by
  let t := Input.ofList (encode p).bits
  rw [ordinaryFreshWidthQuery_components,ordinaryPairResWidthQuery_eval p ordinary, ordinaryRetiredWidthQuery_eval p ordinary,
    ordinaryPassScratchWidthQuery_eval p ordinary,mergeTagCount_perm_eval false 2 banks t _ _ bankExact perm,
    factorCopyNames_card h old inj,mergeFreshWidth_eq]

end DepthReduction.Uniform.TerminalMergeReceiver
