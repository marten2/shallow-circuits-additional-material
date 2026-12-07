module

public import DepthReduction.Uniform.ShorIntervalFrameEmit

/-! # Exact gate records and the common interval-frame width -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorParityEmit

def emittedGates (p : CircuitCode) : ℕ := (p.clocks.map List.length).sum

theorem placedScatter_gates (src : Source) : emittedGates (placedScatterCode src) = railWires src.paddedWidth := by
  simp [emittedGates,placedScatterCode,parallelCode,encode,parallelRows,literalLayer,Layer.rename,
    TerminalSource.generatedLayer]

theorem placedGather_gates (src : Source) :
    emittedGates (placedGatherCode src) = 2*clauseRows src.paddedWidth +
      2*gatherWires src.paddedWidth + 3*(src.paddedWidth+1) := by
  let w := src.paddedWidth
  have rightNil (a : List (List GateCode)) : parallelRows a [] = a := by cases a <;> rfl
  simp only [emittedGates,placedGatherCode,parallelCode,parallelRows,List.map_nil,rightNil,
    List.map_map,Function.comp_def,List.length_map]
  change emittedGates (intervalFlagsCode w) = 2*clauseRows w+2*gatherWires w+3*(w+1)
  simp [emittedGates,intervalFlagsCode,flagCopyCode,TerminalCompose.scatterRow,schedule]
  unfold gatherWires
  omega

/-- Includes the two emitted load/unload clocks and all five gather clocks. -/
theorem intervalFrameCode_gates (src : Source) (p : CircuitCode) :
    emittedGates (intervalFrameCode src p) = 2*emittedGates p + 2*railWires src.paddedWidth +
      2*clauseRows src.paddedWidth + 2*gatherWires src.paddedWidth + 3*(src.paddedWidth+1) := by
  have cs := placedScatter_gates src
  have cg := placedGather_gates src
  simp only [emittedGates,intervalFrameCode,List.map_append,List.sum_append] at cs cg ⊢
  omega

theorem intervalFrame_width (w : ℕ) : frameWidth w ≤ 11*(w+1)^3 := by
  let q := w+1
  have qPos : 1 ≤ q := by omega
  have wq : w ≤ q := by omega
  have factor : ShorCountingReadout.nodes (ShorCountingReadout.height w) ≤ 4*q := by
    have s := ShorCountingReadout.program_width w
    simp only [Exact.SmallArithmetic.Logical,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at s
    change q+1+ShorCountingReadout.nodes (ShorCountingReadout.height w) ≤ 5*q at s
    omega
  have d : clauseRows w ≤ q*q := Nat.mul_le_mul_left q wq
  have rowBank : rowBankWidth w ≤ 4*(q*q*q) :=
    (Nat.mul_le_mul d factor).trans_eq (by ring)
  have lit : literalWires w ≤ q*q*q := Nat.mul_le_mul_right q d
  have g : gatherWires w ≤ 2*(q*q) := by
    have x := Nat.mul_le_mul_right q (Nat.mul_le_mul_right 2 wq)
    exact x.trans_eq (by ring)
  have step : q*q ≤ q*q*q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q*q) qPos
  have step' : q ≤ q*q := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q qPos
  change w+w+1+literalWires w+(clauseRows w+gatherWires w+q)+rowBankWidth w ≤ 11*q^3
  rw [show q^3 = q*q*q by ring]
  omega

end DepthReduction.Uniform.ShorIntervalSource
