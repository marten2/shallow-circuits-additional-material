module

public import DepthReduction.Uniform.SerializedScan
public import DepthReduction.Uniform.OrdinarySource

/-! # Encoded gate queries and the ordinary source rotation test -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

/-- One encoded occurrence can be recognized as T on the requested
wire by two fixed counter queries on its serialized tape. -/
theorem gateQuery_tWire (c : CircuitCode) (clock : Fin c.clocks.length)
    (slot : Fin c.clocks[clock.val].length) (wire : ℕ) :
    let i := gatePosition c clock.val slot.val
    let input := Input.ofList c.bits
    (decide ((gateQuery 1).eval input i = 2) && decide ((gateQuery 2).eval input i = wire)) =
      (c.clocks[clock.val][slot.val].tWire == some wire) := by
  obtain ⟨code, port⟩ := gateQuery_eval c clock slot
  dsimp only
  rw [code, port]
  cases c.clocks[clock.val][slot.val] <;>
    simp [opcode, primary, GateCode.tWire, Bool.beq_eq_decide_eq]
  rfl

/-- The source rotation predicate is the finite OR of the individual
serialized occurrence tests for the selected clock. -/
theorem ordinaryTBit_queries (c : CircuitCode) (clock : Fin c.clocks.length) (wire : ℕ) :
    c.ordinaryTBit clock.val wire =
      (List.finRange c.clocks[clock.val].length).any (fun slot =>
        let i := gatePosition c clock.val slot.val
        let input := Input.ofList c.bits
        decide ((gateQuery 1).eval input i = 2) && decide ((gateQuery 2).eval input i = wire)) := by
  have tests :
      (fun slot : Fin c.clocks[clock.val].length =>
        let i := gatePosition c clock.val slot.val
        let input := Input.ofList c.bits
        decide ((gateQuery 1).eval input i = 2) && decide ((gateQuery 2).eval input i = wire)) =
      (fun slot => c.clocks[clock.val][slot.val].tWire == some wire) :=
    funext fun slot => gateQuery_tWire c clock slot wire
  simp only [CircuitCode.ordinaryTBit, List.getElem?_eq_getElem clock.isLt, Option.getD_some, tests]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨g, hg, ok⟩
    obtain ⟨i, hi, g_eq⟩ := List.getElem_of_mem hg
    exact ⟨⟨i, hi⟩, g_eq.symm ▸ ok⟩
  · rintro ⟨i, ok⟩
    exact ⟨c.clocks[clock.val][i.val], List.getElem_mem _, ok⟩

end DepthReduction.Uniform.SerializedScan
