module

public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Stream a circuit with its private workspace after an inserted block -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalCompose TerminalInput TerminalSeedSerialize TerminalNamedCut
  SerializedScan SerializedCircuitSerial TerminalSerializedChain Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def atZero (q : Query) : Query := .reindex q (smallQuery 0)

private theorem atZero_eval (q : Query) (t : Input) (i : ℕ) : (atZero q).eval t i = q.eval t 0 := by
  change q.eval t ((smallQuery 0).eval t i) = _
  rw [smallQuery_eval]

private def shiftedAddress (logical offset width wire : Query) : Query :=
  let moved := chooseQuery (lessQuery wire logical) wire (.arithAt .add wire offset)
  chooseQuery (lessQuery moved width) moved width

private theorem shiftedAddress_eval (logical offset width wire : Query) (t : Input) (i : ℕ) :
    (shiftedAddress logical offset width wire).eval t i =
      min (shiftAfter (logical.eval t i) (offset.eval t i) (wire.eval t i)) (width.eval t i) := by
  unfold shiftedAddress
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _)]
  rw [lessQuery_eval,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
  by_cases before : wire.eval t i < logical.eval t i <;>
    simp [before,shiftAfter,Query.eval,Arith.eval,min_def] <;> split <;> split <;> omega

/-- Insert an idle private block after the logical prefix, relocating
the source circuit's original work behind that block. -/
@[no_expose] def shiftAfterCircuitEmitter (m : Transducer) (logical offset : Query) : Transducer :=
  let n := atZero logical
  let d := atZero offset
  let wide := Query.addLengths (declaredCircuitWidth m) d
  SerializedCircuitRoute.routeCircuit m wide (shiftedAddress n d wide)

theorem shiftAfterCircuitEmitter_read (m : Transducer) (logical offset : Query) (t : Input)
    {n left right : ℕ} (p : Program (Fin (n+right)))
    (decoded : read (m.output t).toList = some ⟨n+right,p⟩)
    (prefixWidth : logical.eval t 0 = n) (inserted : offset.eval t 0 = left) :
    read ((shiftAfterCircuitEmitter m logical offset).output t).toList =
      some ⟨n+(left+right),p.map (Layer.rename (rightEmbedding n left right))⟩ := by
  obtain ⟨clocks,bytes,code⟩ := decodedWidthSource m t p decoded
  let c : CircuitCode := ⟨n+right,clocks⟩
  let wide := Query.addLengths (declaredCircuitWidth m) (atZero offset)
  let N := n+(left+right)
  have size (i : ℕ) : wide.eval t i = N := by
    change (declaredCircuitWidth m).eval t 0 + (atZero offset).eval t 0 = _
    rw [declaredCircuitWidth_eval m t p decoded 0,atZero_eval,inserted]
    simp [N,Nat.add_left_comm,Nat.add_comm]
  let addr := fun j => min (shiftAfter n left j) N
  refine SerializedCircuitRoute.routeCircuit_read m wide _ t c N addr p (rightEmbedding n left right)
    bytes size (fun q i => ?_) (fun j _ => min_le_right _ _) (fun j => ?_) code
  · rw [shiftedAddress_eval,atZero_eval,atZero_eval,prefixWidth,inserted,size]
  · have fits : shiftAfter n left j.val < N := (rightEmbedding n left right j).isLt
    exact min_eq_left fits.le

end

end DepthReduction.Uniform.TerminalMergeReceiver
