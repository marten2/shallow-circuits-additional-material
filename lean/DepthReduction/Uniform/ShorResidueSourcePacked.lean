module

public import DepthReduction.Uniform.ShorResidueSourceRecords

/-! # Packed threshold weights on the original supplied-square tape -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan ShorUniform
open DepthReduction.Exact.ShorModExp

def factorCount : Query :=
  .counter ⟨1,1,.seq (unary 0 1) (.set 0 (.reg 1))⟩

theorem factorCount_eval (src : Source) (pos : ℕ) :
    factorCount.eval src.tape pos = src.exponentWidth := by
  let cap := (src.tape.length+2)^2
  have large : 1 < cap :=
    (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have fit : src.tape.length < cap := by dsimp [cap]; nlinarith
  let s : Fin 2 → Fin cap := fun _ => ⟨0,by omega⟩
  let tail := putNat src.residueWidth ++ List.ofFn (src.squares ∘
    (finProdFinEquiv : (Fin src.exponentWidth × Fin src.residueWidth) ≃
      Fin (src.exponentWidth*src.residueWidth)).symm) ++ src.modulusBits ++
    List.replicate (2*(src.exponentWidth*src.residueWidth+4)) false
  have eq : src.tape = Input.ofList ([] ++ putNat src.exponentWidth ++ tail) := by
    rw [src.tape_split_modulus]
    simp only [Source.tapeBeforeModulus,tail,List.nil_append,List.append_assoc]
  exact (unary_correct src.tape pos large s 0 1 (by decide) [] tail
    src.exponentWidth eq fit rfl).2.1

private def origin : Query := .counter ⟨0,0,.set 0 (.const 0)⟩

private def one : Query := .counter ⟨0,1,.set 0 (.const 1)⟩

@[no_expose] def sourceRadix : Query :=
  .arithAt .add (.arithAt .mul factorCount (.reindex sourceCRTBound origin)) one

theorem sourceRadix_eval (src : Source) (pos : ℕ) :
    sourceRadix.eval src.tape pos = src.exponentWidth*src.crtBound+1 := by
  change factorCount.eval src.tape pos *
      sourceCRTBound.eval src.tape (origin.eval src.tape pos) + one.eval src.tape pos = _
  have z : origin.eval src.tape pos = 0 := Nat.zero_mod _
  have u : one.eval src.tape pos = 1 :=
    Nat.mod_eq_of_lt ((by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _))
  rw [factorCount_eval,z,sourceCRTBound_eval,u]

/-- This field is the number of copies of the factor's input bit in
the compiled weighted threshold row, using the compiler's radix. -/
@[no_expose] def packedWeightAt : Query :=
  .arithAt .add valuationAt (.arithAt .mul sourceRadix logarithmAt)

theorem packedWeightAt_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    let k := position src.tape i.val row.val
    packedWeightAt.eval src.tape k = valuationAt.eval src.tape k +
      (src.exponentWidth*src.crtBound+1)*logarithmAt.eval src.tape k := by
  let k := position src.tape i.val row.val
  change valuationAt.eval src.tape k +
    sourceRadix.eval src.tape k*logarithmAt.eval src.tape k = _
  rw [sourceRadix_eval]

theorem packedWeightAt_workspace : ∃ C, ∀ n,
    packedWeightAt.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,packedWeightAt.workspaceBits_le⟩

end DepthReduction.Uniform.ShorResidueSource
