module

public import DepthReduction.Uniform.LinearExitEmit
public import DepthReduction.Uniform.TerminalMergeExitLinearTable
public import DepthReduction.Uniform.TerminalMergeExitReplayEmit

/-! # Identify the generated exit incidence transcript with the native serializer -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile.LinearTable

open Circuit CircuitCode ExitTransfer
open LinearExitCircuit (coefficients)

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem wireBit_encode {n : ℕ} (i : Fin n) : LinearNetwork.encode (wireBit i) =
    Pi.single i (1 : ZMod 2) := by
  funext j
  by_cases h : j=i <;> simp [LinearNetwork.encode,wireBit,h]

private theorem matrix_at {n : ℕ} (F : LinearNetwork.Map (Fin n)) (i j : Fin n) :
    LinearNetwork.backward F (wireBit i) j = coefficients F (finProdFinEquiv (i,j)) := by
  simp only [LinearNetwork.backward,wireBit_encode,coefficients,Equiv.symm_apply_apply]

theorem bits_coefficients {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port) (forward : Bool) :
    bits us forward = List.ofFn (coefficients (if forward then (linear us).symm else linear us)) := by
  apply List.ext_getElem (by simp [bits_length])
  intro k hk _
  let u : Fin (n*n) := ⟨k,by simpa only [bits_length] using hk⟩
  let pair := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm u
  have pk : (finProdFinEquiv pair).val = k := congrArg Fin.val (finProdFinEquiv.apply_symm_apply u)
  have row := bits_get us level unique ranked forward pair.1 pair.2
  rw [matrix_at] at row
  have r : coefficients (if forward then (linear us).symm else linear us) (finProdFinEquiv pair) =
      coefficients (if forward then (linear us).symm else linear us) u := by
    exact congrArg _ (Fin.ext pk)
  rw [r] at row
  have left : (bits us forward)[(finProdFinEquiv pair).val]'(by rw [bits_length]; exact (finProdFinEquiv pair).isLt) =
      (bits us forward)[k] := by simp [pk]
  rw [left] at row
  simpa only [List.getElem_ofFn] using row

/-- The table emitted by the source-axis handler is precisely the replay
input for the forward and inverse incidence queries. -/
theorem native_tape {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port) :
    Input.ofList (putNat n ++ bits us true ++ bits us false) =
      LinearExitEmit.tape (coefficients (linear us).symm) (coefficients (linear us)) := by
  rw [bits_coefficients us level unique ranked true,bits_coefficients us level unique ranked false]
  rfl

theorem native_bytes {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port) :
    (LinearExitEmit.emitTape.output (Input.ofList (putNat n ++ bits us true ++ bits us false))).toList =
      (LinearExitEmit.code (coefficients (linear us).symm) (coefficients (linear us))).bits := by
  rw [native_tape us level unique ranked,LinearExitEmit.emitTape_output,Input.toList_ofList]

open TransferExecutor

/-- Compose the actual table writer with the fixed native byte writer.
The replay driver requests one input bit at a time. -/
theorem native_emits {n cap : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us))
    (level : Fin n → ℕ) (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (enough : 2 ≤ cap) (len : Fin cap)
    (lenExact : len.val = (putNat n ++ bits us true ++ bits us false).length)
    (fits : ((putNat n ++ bits us true ++ bits us false).length+2)^
      (max (VirtualOperand.Local.transducerDegree LinearExitEmit.emitTape)
        LinearExitEmit.emitTape.lengthQuery.outputDegree) < cap) :
    let writer := tick (LinearTable.step n) LinearTable.resume (LinearTable.handler service us.length n)
    let h := ReplayEmit.handler enough LinearExitEmit.emitTape writer (.ready LinearTable.State.start) len
    ∃ last : ReplayEmit.Control,
      Runs (tick ReplayEmit.step ReplayEmit.resume h) (.ready .start)
        (LinearExitEmit.code (coefficients (linear us).symm) (coefficients (linear us))).bits (.ready last) ∧
        tick ReplayEmit.step ReplayEmit.resume h (.ready last) = none := by
  obtain ⟨last,run,stop⟩ := ReplayEmit.emits enough LinearExitEmit.emitTape
    (ByteJoin.Writes.ofRuns (table_emits service us exactRead)) rfl len lenExact fits
  refine ⟨last,?_,stop⟩
  rw [native_bytes us level unique ranked] at run
  exact run

end
end DepthReduction.Uniform.ExitCompile.LinearTable
