module

public import DepthReduction.Efficient.FactoryRowPlacement

/-! # Physical placement shared by the two phase directions -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit CodeSeed

abbrev FactoryWorkFor (k : ℕ) (ps : Polys (Seed k)) := Rows.Work ps (codedWrites k)

noncomputable def address (k : ℕ) (ps : Polys (Seed k)) : Site k ↪ FactoryWorkFor k ps where
  toFun i := .inr (writeAddress ps (codedWrites k) ((columnOrder k).symm i))
  inj' := by
    intro i j he
    apply (columnOrder k).symm.injective
    exact Option.some.inj <| by
      have h := congrArg (writeIndex ps (codedWrites k)) (Sum.inr.inj he)
      simpa only [write_index] using h

abbrev Scratch (k : ℕ) (ps : Polys (Seed k)) := {w : FactoryWorkFor k ps // w ∉ Set.range (address k ps)}

noncomputable def layout (k : ℕ) (ps : Polys (Seed k)) : Site k ⊕ Scratch k ps ≃ FactoryWorkFor k ps :=
  (Equiv.sumCongr (Equiv.ofInjective (address k ps) (address k ps).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (address k ps)))

theorem write_word (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    (Sum.elim (fun _ => false) (writeBits x ps (codedWrites k))) ∘ layout k ps =
      Sum.elim (unbiased k x) (fun _ => false) := by
  funext q
  cases q with
  | inl i =>
    change writeBits x ps (codedWrites k)
      (writeAddress ps (codedWrites k) ((columnOrder k).symm i)) = _
    rw [write_bits_index, write_index]
    change value x ((codedWrites k).get ((columnOrder k).symm i)) = unbiased k x i
    rw [write_get, Equiv.apply_symm_apply, unbiased]
  | inr w =>
    change (Sum.elim (fun _ => false) (writeBits x ps (codedWrites k))) w.val = false
    rcases w with ⟨w|w,hw⟩
    · exact nomatch w
    · change writeBits x ps (codedWrites k) w = false
      rw [write_bits_index]
      cases h : writeIndex ps (codedWrites k) w with
      | none => rfl
      | some j =>
        exfalso
        apply hw
        refine ⟨columnOrder k j, ?_⟩
        change Sum.inr (writeAddress ps (codedWrites k)
          ((columnOrder k).symm (columnOrder k j))) = _
        rw [Equiv.symm_apply_apply, write_address _ _ _ _ h]

end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
