module

public import DepthReduction.Uniform.NativePhysicalTransferRows
public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # The native physical seed and the compiler's relayed bank

The seed order used for serialization is fixed by the source gate fields.
The manuscript's transfer support may enumerate its coordinates in a
different order. The relation below keeps all monomial occurrences. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedRelay

open Circuit Seed Bank Manuscript TerminalSeedSerialize NativePhysicalTransferRows

private theorem bank_perm {n : ℕ} (l r : Seed.Layer n) (clock : ℕ)
    (prev : Seed.Coord n → Bank.Poly (Seed.Wire n))
    (rot : l.rotation = r.rotation) (rows : ∀ i, (l.transfer i).Perm (r.transfer i)) :
    (Seed.bank l clock prev).Perm (Seed.bank r clock prev) := by
  simp only [Seed.bank,Bank.sum,← List.flatMap_def]
  apply List.Perm.flatMap_left
  intro i _
  have phase : Seed.phase l clock i = Seed.phase r clock i := by simp [Seed.phase,rot]
  rw [phase]
  unfold Bank.mul
  apply List.Perm.flatMap_right
  apply List.Perm.append_left
  exact (rows i).flatMap_right prev

private theorem initialBlock {n : ℕ} (p : Program (Fin n)) (j : ℕ) (hj : j < p.length) :
    (ofOrdinary p).blocks[j]? =
      some ⟨(Seed.ofPhysical p[j]).rotation,
        Seed.Native.Spread.transfers (ordinaryStage p[j]).clifford⟩ := by
  simp only [Source.blocks,ofOrdinary]
  rw [List.getElem?_append_left (by simpa using hj)]
  simp only [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some]
  rfl

private theorem previous_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (bound : j ≤ p.length) :
    ordinaryPrevious p j = prevAt (fun _ => []) 0 (ofOrdinary p).blocks j := by
  cases j with
  | zero => rfl
  | succ j =>
    have hj : j < p.length := by omega
    simp only [ordinaryPrevious,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,prevAt,initialBlock p j hj,Nat.zero_add]
    rw [ordinaryBlock,dite_eq_left hj]
    rfl

/-- The gate-ordered native bank, including the final write-only block,
is a permutation of the exact bank used by `Relay.bankPoly`. -/
theorem nativeBank_perm_relay {n : ℕ} (p : Program (Fin n)) (j : ℕ) (bound : j ≤ p.length) :
    (Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).Perm (Relay.bankPoly (ofOrdinary p) j) := by
  rw [Relay.bankPoly,Relay.blockAt,previous_matches p j bound,List.getD_eq_getElem?_getD]
  by_cases earlier : j < p.length
  · rw [initialBlock p j earlier,Option.getD_some,ordinaryBlock,dite_eq_left earlier]
    exact bank_perm _ _ _ _ rfl (nativeStage_transfer_perm _)
  · have atEnd : j = p.length := by omega
    have last : (ofOrdinary p).blocks[p.length]? =
        some ⟨fun _ => .identity,Seed.Native.Spread.transfers []⟩ := by
      unfold Source.blocks ofOrdinary
      rw [List.getElem?_append_right (by simp)]
      simp
    subst j
    rw [last,Option.getD_some,ordinaryBlock,dite_eq_right (Nat.lt_irrefl _)]
    apply bank_perm
    · rfl
    · intro i
      let l : Layer (Fin n) := ⟨[],by simp⟩
      exact nativeStage_transfer_perm l i

end DepthReduction.Uniform.NativeSeedRelay
