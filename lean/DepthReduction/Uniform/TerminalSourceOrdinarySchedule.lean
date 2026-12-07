module

public import DepthReduction.Uniform.TerminalSourceOrdinaryFrame
public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # Connect the ordinary bank emitter's schedule to the cut and terminal seams -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSourceOrdinaryFrame

open Circuit CircuitCode TerminalSeedBank

open TerminalSeedSerialize in
/-- The list used by the ordinary source emitter's padded-term schedule
has the same ordered banks as the independent tape reconstruction. -/
theorem tapeRelayBanks_schedule {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    tapeRelayBanks p =
      List.ofFn (fun j : Fin (p.length+1) =>
        Seed.bank (ordinaryBlock p j.val) j.val (ordinaryPrevious p j.val)) := by
  let input := Input.ofList (encode p).bits
  have layer (j : ℕ) (hj : j < p.length) :
      layerFromTape n input j = ordinaryBlock p j := by
    rw [layerFromTape_ofPhysical p ⟨j,hj⟩ (ordinary _ (List.getElem_mem hj))]
    simp [ordinaryBlock,hj]
  have prev (j : ℕ) (hj : j ≤ p.length) :
      previousFrameFromTape n input j = ordinaryPrevious p j := by
    by_cases zero : j = 0
    · simp [previousFrameFromTape, ordinaryPrevious, zero]
    · simp [previousFrameFromTape, ordinaryPrevious, zero, layer (j-1) (by omega)]
  unfold tapeRelayBanks
  apply congrArg List.ofFn
  funext j
  have h := j.isLt
  by_cases active : j.val < p.length
  · simp only [active, ite_true, bankFromTape, show Input.ofList (encode p).bits = input from rfl,
      layer j.val active, prev j.val active.le]
  · have last : j.val = p.length := by omega
    simp only [ite_false, dite_false, finalBankFromTape, show Input.ofList (encode p).bits = input from rfl,
      prev p.length le_rfl, last, ordinaryBlock, Nat.lt_irrefl]

end DepthReduction.Uniform.TerminalSourceOrdinaryFrame
