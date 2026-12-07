module

public import DepthReduction.Uniform.TerminalNamedBankEmit
public import DepthReduction.Uniform.TerminalNamedBankEmitRanks

/-! # Source-driven replacement of terminal name IDs

Flatten the occurrence stream, compute its ranked stream, and replay
the original bank grammar with these ranks. Both streams are virtual
read-only tapes, so the output driver never stores intermediate banks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedBankEmit

open TerminalNameFlatten TerminalNameRank TerminalInput

/-- Preserve the original read-only tape for the replay parser. -/
def preserveTape : Transducer where
  lengthQuery := .counter ⟨0, 0, .set 0 .length⟩
  bitQuery := .counter ⟨0, 0, .set 0 (.bit .position)⟩

theorem preserveTape_run (input : Input) : preserveTape.output input = input := by
  have fits : input.length < input.length+2 := by omega
  have hlen : (preserveTape.output input).length = input.length := by
    simp [preserveTape, Transducer.output, Query.eval, CounterMachine.eval, CounterMachine.capacity,
      Code.run, Expr.eval, Nat.mod_eq_of_lt fits]
  apply Input.eq_of_read hlen
  intro p
  by_cases hp : p < input.length
  · have hh : p < (preserveTape.output input).length := by rwa [hlen]
    have pfit : p < input.length+2 := by omega
    have bf : (input.read p).toNat < input.length+2 := by
      cases input.read p <;> simp
    have bit : preserveTape.bitQuery.eval input p = (input.read p).toNat := by
      simp [preserveTape, Query.eval, CounterMachine.eval, CounterMachine.capacity,
        Code.run, Expr.eval, Nat.mod_eq_of_lt pfit, Nat.mod_eq_of_lt bf]
    simp only [Input.read, dite_eq_left hh]
    change (preserveTape.bitQuery.eval input p).testBit 0 = input.read p
    rw [bit]
    cases input.read p <;> rfl
  · have hh : ¬ p < (preserveTape.output input).length := by rwa [hlen]
    simp only [Input.read, dite_eq_right hh, dite_eq_right hp]

def compactRanks (banks : NamedBanks) : ℕ → ℕ := (flatNames banks).dedup.idxOf

def rankedBankSerializer : Transducer :=
  replayBankTape.comp ((rankTapeSerializer.comp flattenNameTape).append preserveTape)

/-- Replace every named occurrence by its compact ID and keep the
original bank and monomial boundaries, including empty banks and terms. -/
theorem rankedBankSerializer_run (banks : NamedBanks) :
    rankedBankSerializer.output (nestedNameTape banks) =
      nestedNameTape (rankedBanks (compactRanks banks) banks) := by
  rw [rankedBankSerializer, Transducer.comp_output, Transducer.append_output, Transducer.comp_output,
    flattenNameTape_run, rankTapeSerializer_run, preserveTape_run]
  exact replayBankTape_run (compactRanks banks) banks

theorem rankedBankSerializer_workspace :
    ∃ C : ℕ, ∀ size, rankedBankSerializer.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, rankedBankSerializer.workspaceBits_le⟩

private theorem idxOf_code {α : Type} [DecidableEq α] (code : α → ℕ)
    (inj : Function.Injective code) (xs : List α) (a : α) :
    (xs.map code).idxOf (code a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : x = a
    · subst x
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (inj.ne same), List.idxOf_cons_ne _ same, ih]

private theorem flatNames_active (c : ActiveChain) (code : c.Name → ℕ) :
    flatNames (c.banks.map (List.map (List.map code))) =
      (c.banks.flatMap List.flatten).map code := by
  generalize c.banks = raw
  induction raw with
  | nil => rfl
  | cons b raw ih =>
    simp only [flatNames, List.map_cons, List.flatMap_cons, List.map_flatten, List.map_append] at ih ⊢
    rw [ih]

/-- On already generated active names, the actual rank-replaced nested
stream agrees with the retained terminal input specification. -/
theorem rankedBankSerializer_active (c : ActiveChain)
    (code : c.Name → ℕ) (inj : Function.Injective code) :
    rankedBankSerializer.output (activeBanksTape c code) =
      nestedNameTape (c.banks.map (indexedBank c)) := by
  rw [activeBanksTape, rankedBankSerializer_run]
  congr 1
  let f := compactRanks (c.banks.map (List.map (List.map code)))
  have entry (a : c.Name) : f (code a) = (activeNames c).idxOf a := by
    change (flatNames (c.banks.map (List.map (List.map code)))).dedup.idxOf (code a) = _
    rw [flatNames_active, List.dedup_map_of_injective inj, idxOf_code code inj]
    rfl
  change (c.banks.map (List.map (List.map code))).map (List.map (List.map f)) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  change (b.map (List.map code)).map (List.map f) =
    b.map (List.map ((activeNames c).idxOf))
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  change (t.map code).map f = t.map ((activeNames c).idxOf)
  rw [List.map_map]
  exact congrArg (fun g => t.map g) (funext entry)

end DepthReduction.Uniform.TerminalNamedBankEmit
