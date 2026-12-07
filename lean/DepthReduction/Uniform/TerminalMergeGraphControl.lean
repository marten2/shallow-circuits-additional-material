module

public import DepthReduction.Uniform.TerminalMergePrepHeadPosition
public import DepthReduction.Uniform.TerminalMergeGraphEdgeLayout

/-! # Resolve an actual graph edge's control if the head is live -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

def graphControlKey (second : Bool) (edge : Query) : Query :=
  if second then secondAt edge else firstAt edge

def graphControlHead {c : ActiveChain} (second : Bool) (p : GraphPort c) : PairRes c :=
  ⟨p.1, if second then (pairData c p.1).qV p.2 else (pairData c p.1).qU p.2⟩

theorem graphControlKey_eval (second : Bool) (edge : Query) (t : Input) (i : ℕ)
    (c : ActiveChain) (old : c.Register → ℕ) (p : GraphPort c)
    (key : edge.eval t i = graphPortKey old p) :
    (graphControlKey second edge).eval t i =
      factorPositionCode old (.inr (.inl (graphControlHead second p))) := by
  cases second with
  | false =>
    rw [graphControlKey,ite_eq_right (by decide : false ≠ true),firstAt_eval,key]
    simp only [graphPortKey,Nat.unpair_pair,graphControlHead,ite_false,Bool.false_eq_true]
  | true =>
    rw [graphControlKey,ite_eq_left rfl,secondAt_eval,key]
    simp only [graphPortKey,Nat.unpair_pair,graphControlHead,ite_true]

/-- A live control is read from the same head record chosen in the
aligned preparation. The graph source supplies both endpoint descriptors. -/
theorem graphLiveControlPosition_eval (second : Bool) (k : ℕ) (edge : Query)
    (s : RoundState) (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (banks : Transducer) (oldWidth : Query) (t : Input) (r : ℕ) (room : r < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (p : GraphPort s.chain) (live : Sum.inl (graphControlHead second p) ∈ retireRoster rows)
    (code : edge.eval t r = graphPortKey old p) :
    (mergeFactorDescriptorPositionQuery k banks oldWidth (graphControlKey second edge)).eval t r =
      (alignedPrepAmbient s h rows order old inj (.inr (.inl (graphControlHead second p)))).val := by
  let w : Res s.chain := .inl (graphControlHead second p)
  let original := (resourceRelabel h).symm w
  have atHead : resourceRelabel h original = w := (resourceRelabel h).apply_symm_apply _
  have actualLive : resourceRelabel h original ∈ retireRoster rows := by rw [atHead]; exact live
  have exactCode : (graphControlKey second edge).eval t r = factorPositionCode old (.inr (resourceRelabel h original)) := by
    rw [atHead]
    exact graphControlKey_eval second edge t r s.chain old p code
  rw [mergeFactorDescriptorPositionQuery_retire_eval k s h rows old inj banks oldWidth _ t r room
    bankExact oldExact original actualLive exactCode]
  change (retireAmbient s h rows (.inr original)).val = (prepHeadAmbient s h rows order old inj (.inr original)).val
  rw [prepHeadAmbient_active s h rows order old inj original actualLive]

end

end DepthReduction.Uniform.TerminalMergeReceiver
