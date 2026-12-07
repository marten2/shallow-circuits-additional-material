module

public import DepthReduction.Uniform.TerminalChainRelabelEmit

/-! # Prefix offsets for relabeled terminal ticks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalChainRelabelEmit

open Circuit CircuitCode TerminalCompose TerminalOrigins

theorem shiftAfter_zero (n j : ℕ) : shiftAfter n 0 j = j := by
  simp [shiftAfter]

theorem shiftAfter_comp (n a b j : ℕ) :
    shiftAfter n a (shiftAfter n b j) = shiftAfter n (a+b) j := by
  by_cases h : j < n
  · simp [shiftAfter, h]
  · have h' : ¬ j+b < n := by omega
    simp [shiftAfter, h, h', Nat.add_assoc, Nat.add_comm a b]

theorem mapWires_shiftAfter_zero (n : ℕ) (g : GateCode) :
    g.mapWires (shiftAfter n 0) = g := by
  cases g <;> simp [GateCode.mapWires, show shiftAfter n 0 = id from funext (shiftAfter_zero n)]

theorem mapWires_shiftAfter_comp (n a b : ℕ) (g : GateCode) :
    (g.mapWires (shiftAfter n b)).mapWires (shiftAfter n a) =
      g.mapWires (shiftAfter n (a+b)) := by
  cases g <;> simp [GateCode.mapWires, shiftAfter_comp, List.map_map, Function.comp_def]

/-- The first framed tick uses the current offset. Every subsequent
private block advances by the first bank's complete width. -/
theorem relabelPayload_chain_cons {n : ℕ} (offset : ℕ) (st : TerminalChain.Step (Fin n))
    (rest : List (TerminalChain.Step (Fin n))) :
    relabelPayload n offset (terminalChainCode (st::rest)) =
      relabelPayload n offset (terminalTickCode st) ++
        relabelPayload n (offset+(bankSlots st.bank).length) (terminalChainCode rest) := by
  change
    (((terminalTickCode st).clocks ++ (terminalChainClocks rest).map
      (List.map (GateCode.mapWires (shiftAfter n (bankSlots st.bank).length)))).flatMap
      (fun row => putList putGate (row.map (GateCode.mapWires (shiftAfter n offset))))) = _
  unfold relabelPayload
  simp only [List.flatMap_append, List.flatMap_map, List.map_map, Function.comp_def,
    mapWires_shiftAfter_comp]
  rfl

theorem relabelPayload_zero (n : ℕ) (c : CircuitCode) :
    relabelPayload n 0 c = c.clocks.flatMap (putList putGate) := by
  unfold relabelPayload
  simp only [show GateCode.mapWires (shiftAfter n 0) = id from funext (mapWires_shiftAfter_zero n),
    List.map_id]

/-- Flat sequence of ticks with the cumulative private-wire offset. -/
def shiftedTickClocks {n : ℕ} (offset : ℕ) : List (TerminalChain.Step (Fin n)) → List (List GateCode)
  | [] => []
  | st :: ss => (terminalTickCode st).clocks.map (List.map (GateCode.mapWires (shiftAfter n offset))) ++
      shiftedTickClocks (offset + (bankSlots st.bank).length) ss

theorem shiftedTickClocks_eq {n : ℕ} (offset : ℕ) (ss : List (TerminalChain.Step (Fin n))) :
    shiftedTickClocks offset ss =
      (terminalChainClocks ss).map (List.map (GateCode.mapWires (shiftAfter n offset))) := by
  induction ss generalizing offset with
  | nil => rfl
  | cons st ss ih =>
    simp only [shiftedTickClocks, terminalChainClocks, ih, List.map_append, List.map_map,
      Function.comp_def, mapWires_shiftAfter_comp]

theorem shiftedTickClocks_zero {n : ℕ} (ss : List (TerminalChain.Step (Fin n))) :
    shiftedTickClocks 0 ss = terminalChainClocks ss := by
  rw [shiftedTickClocks_eq]
  simp only [show GateCode.mapWires (shiftAfter n 0) = id from funext (mapWires_shiftAfter_zero n),
    show List.map (id : GateCode → GateCode) = id from funext (fun row => List.map_id row),
    List.map_id]

theorem shiftedTickClocks_payload {n : ℕ} (offset : ℕ) (ss : List (TerminalChain.Step (Fin n))) :
    (shiftedTickClocks offset ss).flatMap (putList putGate) =
      relabelPayload n offset (terminalChainCode ss) := by
  simp only [shiftedTickClocks_eq, List.flatMap_map, relabelPayload, terminalChainCode]

theorem shiftedTickClocks_append {n : ℕ} (offset : ℕ)
    (pre post : List (TerminalChain.Step (Fin n))) :
    shiftedTickClocks offset (pre ++ post) =
      shiftedTickClocks offset pre ++ shiftedTickClocks (offset + privateWidth pre) post := by
  induction pre generalizing offset with
  | nil => simp [shiftedTickClocks, privateWidth]
  | cons st ts ih =>
    simp only [List.cons_append, shiftedTickClocks, ih, privateWidth, List.append_assoc, Nat.add_assoc]

theorem shiftedTickClocks_length {n : ℕ} (offset : ℕ) (ss : List (TerminalChain.Step (Fin n))) :
    (shiftedTickClocks offset ss).length =
      (ss.map (fun st => (terminalTickCode st).clocks.length)).sum := by
  induction ss generalizing offset with
  | nil => rfl
  | cons st ts ih =>
    simp only [shiftedTickClocks, List.length_append, List.length_map, List.map_cons, List.sum_cons, ih]

end DepthReduction.Uniform.TerminalChainRelabelEmit
