module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalRoute
public import DepthReduction.Uniform.TerminalMergeChildCopyEmit

/-! # Emit the clean middle of a parent with a terminal successor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose SerializedCircuitSerial ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The compact terminal child is executed between the physical entrance
fanout and the Hadamard/fanout exit on the same numbered copies. -/
@[no_expose] def rawFramedSuccessorTerminal (bound : ℕ) (oldWidth : Query) : Transducer :=
  let child := rawPlacedSuccessorTerminal bound oldWidth
  let total := declaredCircuitWidth child
  let enter := prefixCircuitEmitter (rawChildEliminationClocks false bound oldWidth) total
  let leave := prefixCircuitEmitter (rawChildEliminationClocks true bound oldWidth) total
  serialGen enter (serialGen child leave)

/-- Equivalent boundary circuits stay equivalent when the same extra
workspace is present, even if it is entangled with the boundary. -/
theorem liftedBoundary_action {m n : ℕ} (fits : m ≤ n) (p q : Program (Fin m))
    (eq : ∀ ψ, run p ψ = run q ψ) (ξ : Ket (Fin n)) :
    run (p.map (Layer.rename (Fin.castLEEmb fits))) ξ =
      run (q.map (Layer.rename (Fin.castLEEmb fits))) ξ := by
  let e := Fin.castLEEmb fits
  change run (p.map (Layer.rename e)) ξ = run (q.map (Layer.rename e)) ξ
  rw [← placeProg_eq,← placeProg_eq]
  funext x
  rw [placeProg_apply,placeProg_apply,eq]

/-- This actual raw-input middle is the manuscript's parent middle on the
common extraction chart. Copy and terminal work both return to zero. -/
theorem rawFramedSuccessorTerminal_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (width : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (base : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let ext := extractionAmbient s h rows (factorExpandedBanks_perm h) old oldInj
    ∃ (M : ℕ) (fit : CanonicalMergeOldWidth s ≤ M) (P : Program (Fin M)),
      read ((rawFramedSuccessorTerminal bound oldWidth).output t).toList = some ⟨M,P⟩ ∧
      depth P ≤ 4*bankDepthBound+3 ∧
      ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
        run P (cleanPrefix fit (relabel ext ψ)) = cleanPrefix fit
          (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let a := factorChildState s rows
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
  obtain ⟨d,P,readP,dep,actP⟩ :=
    rawPlacedSuccessorTerminal_exact bound oldWidth s name inj cuts table hd hro degree h symbolic width base
  let M := m+d
  let fits : m ≤ M := Nat.le_add_right m d
  let room : n ≤ M := (Nat.le_add_right n k).trans fits
  let lift := Fin.castLEEmb fits
  let F := front.map (Layer.rename lift)
  let B := back.map (Layer.rename lift)
  obtain ⟨readF,actF⟩ := rawChildEliminationClocks_read false bound oldWidth s name inj cuts table hd hro degree width h symbolic
  obtain ⟨readB,actB⟩ := rawChildEliminationClocks_read true bound oldWidth s name inj cuts table hd hro degree width h symbolic
  let middle := rawPlacedSuccessorTerminal bound oldWidth
  have wide := declaredCircuitWidth_eval middle t P readP 0
  let total := declaredCircuitWidth middle
  let input := prefixCircuitEmitter (rawChildEliminationClocks false bound oldWidth) total
  let output := prefixCircuitEmitter (rawChildEliminationClocks true bound oldWidth) total
  have f : read (input.output t).toList = some ⟨M,F⟩ :=
    prefixCircuitEmitter_read _ _ t front fits readF wide
  have b : read (output.output t).toList = some ⟨M,B⟩ :=
    prefixCircuitEmitter_read _ _ t back fits readB wide
  refine ⟨M,room,F++P++B,?_,?_,?_⟩
  · exact serialGen_read input (serialGen middle output) t M F (P++B) f
      (serialGen_read middle output t M P B readP b)
  · change (F++P++B).length ≤ _
    simp only [F,B,List.length_append,List.length_map,front,back,List.length_cons,List.length_nil]
    have lengthDep : P.length ≤ 4*bankDepthBound := dep
    omega
  · intro ψ
    have enterExact (ξ : Ket (Fin M)) : run F ξ =
        run ((successorEnter (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action fits front (successorEnter (a := a) e copies) actF ξ
    have leaveExact (ξ : Ket (Fin M)) : run B ξ =
        run ((successorLeave (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action fits back (successorLeave (a := a) e copies) actB ξ
    have middleExact := factorSuccessorMiddle_clean s h rows order old oldInj copies fits P actP ψ
    change run ((successorEnter (a := a) e copies).map (Layer.rename lift) ++ P ++
      (successorLeave (a := a) e copies).map (Layer.rename lift))
      (cleanPrefix room (relabel ext ψ)) = _ at middleExact
    rw [run_append,run_append] at middleExact
    change run (F++P++B) (cleanPrefix room (relabel ext ψ)) = _
    rw [run_append,run_append,enterExact,leaveExact]
    exact middleExact

/-- Unary width in the emitted header is bounded by the polynomial output
length of the same source transducer. -/
theorem rawFramedSuccessorTerminal_width (bound : ℕ) (oldWidth : Query) {t : Input} {M : ℕ}
    (P : Program (Fin M)) (decoded : read ((rawFramedSuccessorTerminal bound oldWidth).output t).toList = some ⟨M,P⟩) :
    M < (t.length+2)^(rawFramedSuccessorTerminal bound oldWidth).lengthQuery.outputDegree := by
  have width : M ≤ ((rawFramedSuccessorTerminal bound oldWidth).output t).length := by
    simpa only [Input.toList,List.length_ofFn] using readWidth_le_length _ P decoded
  exact width.trans_lt ((rawFramedSuccessorTerminal bound oldWidth).output_length_lt t)

theorem rawFramedSuccessorTerminal_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawFramedSuccessorTerminal bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawFramedSuccessorTerminal bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
