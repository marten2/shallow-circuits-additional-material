module

public import DepthReduction.Uniform.ShorCountTreeNodeAddress

/-! # Exact source bytes for a balanced count-tree merge node -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit CircuitCode ShorCountCombine ShorParityEmit TerminalCompose TerminalSerializedBank
open ShorWideCorrectionTape

/-- The native node serializer emits the encoded program itself. -/
theorem emitNode_output (a b : ℕ) :
    emitNode.output (dimensionTape a b) = Input.ofList (encode (numberedNode a b)).bits := by
  let t := dimensionTape a b
  let h := encode [hadLayer a b]
  let p := encode (terminalBankProgram (numericBank a b))
  have phase : emitPhaseBank.output t = Input.ofList p.bits := by
    rw [emitPhaseBank,Transducer.comp_output,emitBank_output,numericBank_eq]
    rw [terminalBankSerializer_output _ (Bank.degree_mono (numericBank_degree a b) (by decide))]
    exact congrArg (fun c : CircuitCode => Input.ofList c.bits) (terminalBankCode_encode _).symm
  have together := serialGen_output emitHad emitPhaseBank t h p rfl (emitHad_output a b) phase
  have total := serialGen_output (serialGen emitHad emitPhaseBank) emitHad t
    ⟨h.width,h.clocks ++ p.clocks⟩ h rfl together (emitHad_output a b)
  have code : (⟨h.width,(h.clocks ++ p.clocks) ++ h.clocks⟩ : CircuitCode) =
      encode (numberedNode a b) := by
    simp only [h,p,numberedNode,encode,List.map_append]
  change emitNode.output t = _
  rw [← code]
  exact total

/-- The two equal child dimensions are computed from the requested tree
height, with polynomial room supplied by the already numbered tree. -/
@[no_expose] def emitNodeAt (d : Query) : Transducer :=
  let n := Query.reindex ShorCountPrepRadix.twoPowAt d
  emitNode.comp ((emitUnary n).append (emitUnary n))

theorem emitNodeAt_output (d : Query) (t : Input) (h : ℕ) (height : d.eval t 0 = h)
    (room : 2^h ≤ t.length+2) :
    (emitNodeAt d).output t = Input.ofList (encode (numberedNode (size h) (size h))).bits := by
  have n : (Query.reindex ShorCountPrepRadix.twoPowAt d).eval t 0 = size h := by
    change ShorCountPrepRadix.twoPowAt.eval t (d.eval t 0) = _
    rw [height,ShorCountPrepRadix.twoPowAt_eval _ _ room,size_pow]
  rw [emitNodeAt,Transducer.comp_output,Transducer.append_output,emitUnary_output,n,Input.append_ofList]
  exact emitNode_output _ _

theorem emitNodeAt_workspace (d : Query) :
    ∃ C, ∀ n, (emitNodeAt d).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitNodeAt d).workspaceBits_le⟩

/-- Number a port of a native node after placing it at a specific
subtree on its full count-tree frame. -/
theorem placedNode_number (d p j : ℕ) (q : Fin (phaseWidth (size d) (size d))) :
    (numbering ((d+1)+p) (subtreePort (d+1) p j (emittedNodePort d q))).val =
      subtreeBase (d+1) p j + nodeOffset d q.val := by
  rw [numbering_subtreePort,nodePort_number]

end DepthReduction.Uniform.ShorCountTree
