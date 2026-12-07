module

public import DepthReduction.Uniform.TerminalMergeFreshCopyWidth
public import DepthReduction.Uniform.TerminalMergeFreshPhysical
public import DepthReduction.Uniform.TerminalMergeFreshWidth

/-! # Compose the allocation counts and spectator lookup of a merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Fresh width, using the emitted copy count alongside the other
three allocation components. -/
def sourceFreshWidthQuery (banks : Transducer) (pairWidth retiredWidth scratchWidth : Query) : Query :=
  .addLengths pairWidth (.addLengths (mergeTagCount false 2 banks)
    (.addLengths retiredWidth scratchWidth))

theorem sourceFreshWidthQuery_eval {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (input : Input)
    (bankExact : banks.output input =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly old)))
    (pairWidth retiredWidth scratchWidth : Query)
    (exactPair : pairWidth.eval input 0 = Fintype.card (Merge.PairRes c))
    (exactRetired : retiredWidth.eval input 0 = Fintype.card (Merge.RetT c))
    (exactScratch : scratchWidth.eval input 0 = Fintype.card (Merge.PassScratch c)) :
    (sourceFreshWidthQuery banks pairWidth retiredWidth scratchWidth).eval input 0 =
      Fintype.card (Merge.Res c) := by
  change pairWidth.eval input 0 + ((mergeTagCount false 2 banks).eval input 0 +
    (retiredWidth.eval input 0 + scratchWidth.eval input 0)) = _
  rw [exactPair, emittedCopyWidth h old inj banks input bankExact, exactRetired, exactScratch,
    mergeFreshWidth_eq]

/-- Resolve a spectator ordinal on the chart which places active fresh
wires first, by reading the merge's emitted banks. -/
def mergeSpectatorPositionQuery (banks : Transducer) (activeOld oldWidth freshWidth : Query) : Query :=
  spectatorUnrankQuery (.addLengths oldWidth freshWidth)
    (mergeLiveMaskQuery (Query.addLengths oldWidth freshWidth).outputDegree banks activeOld oldWidth)

theorem mergeSpectatorPositionQuery_eval (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (banks : Transducer) (activeOld oldWidth freshWidth : Query) (input : Input)
    (bankExact : banks.output input =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly (oldMergeOrdinal s.chain))))
    (exactActiveOld : activeOld.eval input 0 = (activeNames s.chain).length)
    (exactOldWidth : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (exactFreshWidth : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (k : Fin (spectatorSlots Merge.mergeEmitter s (mergeFreshAmbient s h)).length) :
    (mergeSpectatorPositionQuery banks activeOld oldWidth freshWidth).eval input k.val =
      ((mergeFreshAmbient s h)
        ((spectatorNumbering Merge.mergeEmitter s (mergeFreshAmbient s h)).symm k).val).val := by
  unfold mergeSpectatorPositionQuery
  apply spectatorUnrankQuery_eval
  · change oldWidth.eval input 0 + freshWidth.eval input 0 = _
    rw [exactOldWidth, exactFreshWidth]
  · intro i
    have placed := mergeActivePhysicalMask_eval s h banks activeOld oldWidth freshWidth input bankExact
      exactActiveOld exactOldWidth exactFreshWidth i
    exact placed.trans (congrArg Bool.toNat (decide_eq_decide.mpr Iff.rfl))

theorem mergeSpectatorPositionQuery_workspace (banks : Transducer)
    (activeOld oldWidth freshWidth : Query) :
    ∃ C, ∀ n, (mergeSpectatorPositionQuery banks activeOld oldWidth freshWidth).workspaceBits n ≤
      C * Nat.clog 2 (n+2) :=
  ⟨_, (mergeSpectatorPositionQuery banks activeOld oldWidth freshWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
