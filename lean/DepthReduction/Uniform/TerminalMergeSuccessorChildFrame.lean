module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalFrame
public import DepthReduction.Uniform.TerminalMergeSuccessorChildRoute

/-! # Emit the clean middle of a parent with a retained child transcript -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The selected child is executed between the physical entrance fanout and
the Hadamard/fanout exit on the same numbered copies. -/
def rawFramedSuccessorChild (bound : ℕ) (oldWidth : Query) (child : Transducer) : Transducer :=
  let placed := rawPlacedSuccessorChild bound oldWidth child
  let total := declaredCircuitWidth placed
  let enter := prefixCircuitEmitter (rawChildEliminationClocks false bound oldWidth) total
  let leave := prefixCircuitEmitter (rawChildEliminationClocks true bound oldWidth) total
  serialGen enter (serialGen placed leave)

/-- The child transcript remains separate from the erased elimination copies
and private work in the actual native middle emitted from the parent tape. -/
theorem rawFramedSuccessorChild_exact (bound : ℕ) (oldWidth : Query) (child : Transducer) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {d r : ℕ} (p : Program (Fin (((activeNames (Elim.elimChain
      (factorChildChain (factorExpandedBanks h)))).length+d)+r)))
    (decoded : read ((successorChildSource bound child).output
      (mergeTape cuts (encodedBanks s.chain name))).toList = some ⟨_,p⟩)
    (records : Ket (Fin r))
    (action : ∀ ψ : Ket (Elim.elimChain (factorChildChain (factorExpandedBanks h))).Register,
      let c := Elim.elimChain (factorChildChain (factorExpandedBanks h))
      let room := Nat.le_add_right (activeNames c).length d
      run p (withTranscript (cleanPrefix room (relabel (activeDepthLayout c) ψ))
        (NativeBank.basis fun _ => false)) = withTranscript
          (cleanPrefix room (relabel (activeDepthLayout c) (execute c.steps ψ))) records) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let ext := extractionAmbient s h rows (factorExpandedBanks_perm h) old oldInj
    let m := CanonicalMergeOldWidth s + Fintype.card (Elim.roCopies (factorChildChain rows))
    let M := m+d
    ∃ (fit : CanonicalMergeOldWidth s ≤ M) (P : Program (Fin (M+r))),
      read ((rawFramedSuccessorChild bound oldWidth child).output t).toList = some ⟨M+r,P⟩ ∧
      depth P = depth p + 3 ∧
      ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
        run P (withTranscript (cleanPrefix fit (relabel ext ψ)) (NativeBank.basis fun _ => false)) =
          withTranscript (cleanPrefix fit
            (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ))) records := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let a := factorChildState s rows
  let b := Elim.elimEmitter.advance a
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old oldInj
  let ext := extractionAmbient s h rows order old oldInj
  let pre := factorChildChain rows
  let source := factorPositionCode old
  let sourceInj := factorPositionCode_injective old oldInj
  let copies := eliminationPostCopyNumbering pre source sourceInj
  let n := CanonicalMergeOldWidth s
  let k := Fintype.card (Elim.roCopies pre)
  let m := n+k
  let front := [placedEliminationFanout (a := a) e source sourceInj]
  let back := [eliminationHadamardLayer n k,placedEliminationFanout (a := a) e source sourceInj]
  let chart := successorLayout (a := a) e copies
  let P := p.map (Layer.rename (activeChildPlacementRecords b chart d r))
  have readP := rawPlacedSuccessorChild_read bound oldWidth child s name inj cuts table hd hro degree h symbolic width p decoded
  let M := m+d
  let fits : m ≤ M := Nat.le_add_right m d
  let room : n ≤ M := (Nat.le_add_right n k).trans fits
  let limit : m ≤ M+r := fits.trans (Nat.le_add_right M r)
  let lift := Fin.castLEEmb limit
  let F := front.map (Layer.rename lift)
  let B := back.map (Layer.rename lift)
  obtain ⟨readF,actF⟩ := rawChildEliminationClocks_read false bound oldWidth s name inj cuts table hd hro degree width h symbolic
  obtain ⟨readB,actB⟩ := rawChildEliminationClocks_read true bound oldWidth s name inj cuts table hd hro degree width h symbolic
  let middle := rawPlacedSuccessorChild bound oldWidth child
  have wide := declaredCircuitWidth_eval middle t P readP 0
  let total := declaredCircuitWidth middle
  let input := prefixCircuitEmitter (rawChildEliminationClocks false bound oldWidth) total
  let output := prefixCircuitEmitter (rawChildEliminationClocks true bound oldWidth) total
  have f : read (input.output t).toList = some ⟨M+r,F⟩ :=
    prefixCircuitEmitter_read _ _ t front limit readF wide
  have b : read (output.output t).toList = some ⟨M+r,B⟩ :=
    prefixCircuitEmitter_read _ _ t back limit readB wide
  refine ⟨room,F++P++B,?_,?_,?_⟩
  · exact serialGen_read input (serialGen middle output) t (M+r) F (P++B) f
      (serialGen_read middle output t (M+r) P B readP b)
  · change (F++P++B).length = p.length + 3
    simp only [F,P,B,List.length_append,List.length_map,front,back,List.length_cons,List.length_nil]
    omega
  · intro ψ
    have enterExact (ξ : Ket (Fin (M+r))) : run F ξ =
        run ((successorEnter (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action limit front (successorEnter (a := a) e copies) actF ξ
    have leaveExact (ξ : Ket (Fin (M+r))) : run B ξ =
        run ((successorLeave (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action limit back (successorLeave (a := a) e copies) actB ξ
    have middleExact := factorSuccessorActiveMiddle_records s h rows order old oldInj copies p
      (NativeBank.basis fun _ => false) records action ψ
    change run ((successorEnter (a := a) e copies).map (Layer.rename lift) ++ P ++
      (successorLeave (a := a) e copies).map (Layer.rename lift))
      (withTranscript (cleanPrefix room (relabel ext ψ)) (NativeBank.basis fun _ => false)) = _ at middleExact
    rw [run_append,run_append] at middleExact
    change run (F++P++B)
      (withTranscript (cleanPrefix room (relabel ext ψ)) (NativeBank.basis fun _ => false)) = _
    rw [run_append,run_append,enterExact,leaveExact]
    exact middleExact

theorem rawFramedSuccessorChild_workspace (bound : ℕ) (oldWidth : Query) (child : Transducer) :
    ∃ C, ∀ n, (rawFramedSuccessorChild bound oldWidth child).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawFramedSuccessorChild bound oldWidth child).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
