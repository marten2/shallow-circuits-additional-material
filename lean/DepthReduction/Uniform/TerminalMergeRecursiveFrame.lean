module

public import DepthReduction.Uniform.TerminalMergeTransportSpectators
public import DepthReduction.Uniform.TerminalMergeRecursiveNames
public import DepthReduction.Uniform.TerminalSourceNamedFrame
public import DepthReduction.Uniform.TerminalIndexedNamed

/-! # Recursive frame metadata after one emitted merge

Subtracting the distinct active names from the placed physical width
gives the outgoing spectator header. The same number is used by the
retained terminal layout.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Bank Manuscript Paper.Composition TerminalNameFlatten TerminalNamedCut
  TerminalMergeRecords TerminalInput TerminalRetainedChain TerminalSerializedChain
  TerminalSourceNamedFrame CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Number of idle physical wires in the next frame, computed from the
current width, allocated fresh wires and exact emitted active names. -/
def nextSpectatorCountQuery (oldWidth freshWidth : Query) (banks : Transducer) : Query :=
  .arithAt .sub (.arithAt .add oldWidth freshWidth) (queryThrough nestedNameCountQuery banks)

theorem nextSpectatorCountQuery_eval
    (oldWidth freshWidth : Query) (banks : Transducer) (input : Input)
    (d : ActiveChain) (name : d.Name → ℕ) (inj : Function.Injective name)
    (exactBanks : banks.output input = nestedNameTape (encodedBanks d name)) :
    (nextSpectatorCountQuery oldWidth freshWidth banks).eval input 0 =
      oldWidth.eval input 0 + freshWidth.eval input 0 - (activeNames d).length := by
  change oldWidth.eval input 0 + freshWidth.eval input 0 -
    nestedNameCountQuery.eval (banks.output input) 0 = _
  rw [exactBanks]
  exact congrArg (oldWidth.eval input 0 + freshWidth.eval input 0 - ·)
    (nestedNameCountQuery_active d name inj)

theorem transportedActiveNames_length {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    (activeNames (transportedChain banks h)).length =
      (activeNames (Merge.mergeChain c)).length := by
  have eq := Fintype.card_congr (((activeDepthLayout (transportedChain banks h)).symm.trans
    (transportedRegisterEquiv h).symm).trans (activeDepthLayout (Merge.mergeChain c)))
  simpa only [Fintype.card_fin] using eq

theorem nextMergeSpectatorCountQuery_eval (s : RoundState)
    {emitted : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (input : Input) (oldWidth freshWidth : Query) (bankStream : Transducer)
    (exactOld : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (exactFresh : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (exactBanks : bankStream.output input =
      nestedNameTape ((transportedBanks emitted h).map (encodePosPoly name))) :
    (nextSpectatorCountQuery oldWidth freshWidth bankStream).eval input 0 =
      (spectatorSlots Merge.mergeEmitter s (mergeAmbientNumbering s)).length := by
  rw [← transportedBanks_encoded h name] at exactBanks
  rw [nextSpectatorCountQuery_eval _ _ _ _ _ _ (positionCode_injective name inj) exactBanks,
    exactOld, exactFresh, transportedActiveNames_length h, mergeSpectatorNumbering_count]

/-- Prefix the proven spectator count to the next named cut and bank
body. Bank numbering and terminal compilation then use the usual named
frame parser without a separately supplied spectator header. -/
def nextMergeFrame (oldWidth freshWidth : Query) (banks body : Transducer) : Transducer :=
  (unaryStream (nextSpectatorCountQuery oldWidth freshWidth banks)).append body

theorem nextMergeFrame_output (s : RoundState) {emitted : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (input : Input) (oldWidth freshWidth : Query) (banks body : Transducer)
    (cuts : List (List ℕ))
    (exactOld : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (exactFresh : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (exactBanks : banks.output input =
      nestedNameTape ((transportedBanks emitted h).map (encodePosPoly name)))
    (exactBody : body.output input =
      nestedNameTape (cuts :: (transportedBanks emitted h).map (encodePosPoly name))) :
    (nextMergeFrame oldWidth freshWidth banks body).output input =
      namedChainInput (spectatorSlots Merge.mergeEmitter s (mergeAmbientNumbering s)).length
        cuts ((transportedBanks emitted h).map (encodePosPoly name)) := by
  rw [nextMergeFrame, Transducer.append_output, unaryStream_output,
    nextMergeSpectatorCountQuery_eval s h name inj input oldWidth freshWidth banks
      exactOld exactFresh exactBanks, exactBody, nestedNameTape, Input.append_ofList, namedChainInput]

/-- The ordered merge and terminal computation now has a specified chart
rather than a spectator-equivalence premise. -/
abbrev numberedMergeThenTerminal (s : RoundState) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    {emitted : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain)) :=
  mergeThenTerminal s hd hro h (mergeSpectatorNumbering s)

theorem numberedMergeThenTerminal_exact (s : RoundState) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) {emitted : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain)) (ψ : Ket s.old.Wire) :
    let p := numberedMergeThenTerminal s hd hro h
    run (p.program (mergeTerminalCore s hd hro h (mergeSpectatorNumbering s))) (cleanInput ψ) =
      tensor (s.model.op ψ) p.transcript :=
  mergeThenTerminal_exact s hd hro h (mergeSpectatorNumbering s) ψ

end

end DepthReduction.Uniform.TerminalMergeReceiver
