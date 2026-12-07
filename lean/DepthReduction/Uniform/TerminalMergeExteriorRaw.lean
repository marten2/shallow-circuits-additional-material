module

public import DepthReduction.Uniform.TerminalMergeExteriorResolve
public import DepthReduction.Uniform.TerminalMergeRawRecursive
public import DepthReduction.Uniform.TerminalMergeFreshPermutation
public import DepthReduction.Uniform.TerminalMergeFactorBanks

/-! # Emit the complete input routing clock directly from a raw merge operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSourceNamedFrame TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

def rawExteriorBanks (bound : ℕ) : Transducer :=
  factorPhysicalBanks.comp (rawMergedBanks bound)

def rawExteriorFreshWidth (bound : ℕ) : Query :=
  sourceFreshWidthQuery (rawExteriorBanks bound) (pairResWidthQuery bound)
    retiredWidthQuery (rawPassScratchWidthQuery bound)

/-- The only incoming size is the old frame width, including spectators.
The operand itself determines all fresh allocations and gate data. -/
def rawInputRoutingRow (bound : ℕ) (oldWidth : Query) : Transducer :=
  resolvedInputRoutingRow (rawExteriorBanks bound) oldWidth
    (rawExteriorFreshWidth bound) retiredWidthQuery

private theorem factorChildBankOrder {c : ActiveChain} {rows expected : List (Poly (Pos c))}
    (perm : List.Forall₂ List.Perm rows expected) (old : c.Register → ℕ) :
    List.Forall₂ List.Perm
      (encodedBanks (factorChildChain rows) (factorPositionCode old))
      (encodedBanks (factorChildChain expected) (factorPositionCode old)) := by
  change List.Forall₂ List.Perm (rows.map (List.map (List.map (factorPositionCode old))))
    (expected.map (List.map (List.map (factorPositionCode old))))
  induction perm with
  | nil => exact .nil
  | cons one _ rest => exact .cons (one.map _) rest

set_option maxHeartbeats 650000 in
theorem rawExteriorFreshWidth_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c bound)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c))
    (exactBanks : (rawExteriorBanks bound).output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h))
        (factorPositionCode (fun x : c.Register => name x.val)))) :
    (rawExteriorFreshWidth bound).eval (mergeTape cuts (encodedBanks c name)) 0 = Fintype.card (Res c) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let names := encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
  have order : List.Forall₂ List.Perm names (factorEncodedBanks h old) :=
    factorChildBankOrder (factorExpandedBanks_perm h) old
  change (pairResWidthQuery bound).eval t 0 +
    ((mergeTagCount false 2 (rawExteriorBanks bound)).eval t 0 + (retiredWidthQuery.eval t 0 +
      (rawPassScratchWidthQuery bound).eval t 0)) = _
  rw [pairResWidthQuery_eval bound c name inj cuts table hd hro degree,
    mergeTagCount_perm_eval false 2 (rawExteriorBanks bound) t names _ exactBanks order,
    factorCopyNames_card h old oldInj,retiredWidthQuery_eval c name inj cuts table,
    rawPassScratchWidthQuery_eval bound c name inj cuts table hd hro degree,mergeFreshWidth_eq]

set_option maxHeartbeats 650000 in
theorem rawInputRoutingRow_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      (rawInputRoutingRow bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
        Input.ofList (putList putGate (sortedBoundaryRow
          (physicalInputRoutingCut s h (factorExpandedBanks h)
            (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let names := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have exactBanks : (rawExteriorBanks bound).output t = nestedNameTape names := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have retired := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h exactBanks
  exact ⟨bs,h,resolvedInputRoutingRow_output (rawExteriorBanks bound) oldWidth (rawExteriorFreshWidth bound)
    retiredWidthQuery s name inj cuts table hd h rows exactBanks oldExact fresh retired⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
