module

public import DepthReduction.Uniform.TerminalMergePrepHeadPosition

/-! # Emit the native Hadamard on a Y₀ label target -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

def exteriorLabelPrepCode (pair wire : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair (pairQuery (smallQuery 4) wire))

theorem exteriorLabelPrepCode_eval (pair wire : Query) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (label : ySide c J a = .y0) (t : Input) (i : ℕ)
    (pVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (exteriorLabelPrepCode pair wire).eval t i = factorPositionCode old (.inr (labelHeadRes c J a label)) := by
  simp only [exteriorLabelPrepCode,pairQuery_eval,smallQuery_eval,pVal,wVal]
  rfl

/-- The gate record for this native label preparation, without a clock header. -/
@[no_expose] def labelPrepAt (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) : Transducer :=
  let target := rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorLabelPrepCode pair wire)
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k target)

theorem labelPrepAt_output (bound k : ℕ) (banks : Transducer) (oldWidth retiredWidth pair wire : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (label : ySide s.chain J a = .y0)
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) i = J.val)
    (aVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) i = name a.val.val) :
    indexedOutput k (labelPrepAt bound k banks oldWidth retiredWidth pair wire)
      (mergeTape cuts (encodedBanks s.chain name)) i =
      Input.ofList (putGate (.H ((alignedPrepAmbient s h rows order (fun x : s.chain.Register => name x.val)
        (inj.comp Subtype.val_injective) (.inr (labelHeadRes s.chain J a label))).val))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have code := exteriorLabelPrepCode_eval pair wire s.chain old J a label t i jVal aVal
  have position := rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth _
    s name inj cuts table hd hro degree h rows order bankExact oldExact retExact i room
    ⟨J,⟨.lab ⟨a,label⟩,rfl⟩⟩ (by rfl) code
  rw [labelPrepAt,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,position,Input.append_ofList]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
