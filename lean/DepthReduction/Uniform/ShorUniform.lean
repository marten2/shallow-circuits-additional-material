module

public import DepthReduction.Uniform.ShorPowerTape
public import DepthReduction.Exact.ShorReconstruction

/-! # Supplied-square input contract for uniform Shor arithmetic

The prescribed input contains dimensions, factor rows, and the target
modulus. The trailing padding is fixed by the dimensions. The base is
used in the semantic premise that relates the supplied rows to modular
exponentiation.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorUniform

open Circuit CircuitCode ShorPowerTape
open DepthReduction.Exact.DyadicCatalysis
open DepthReduction.Exact.ShorModExp

structure Source where
  exponentWidth : ℕ
  residueWidth : ℕ
  modulus : BitVec (residueWidth+1)
  squares : Fin exponentWidth × Fin residueWidth → Bool

/-- The target modulus has one extra bit to represent the allowed
endpoint `2^n`. Padding reserves space in query indices for the
polynomially bounded CRT moduli. -/
def Source.tape (src : Source) : Input :=
  let modulusBits := List.ofFn (fun j : Fin (src.residueWidth+1) => src.modulus.getLsbD j.val)
  factorTape src.squares
    (modulusBits ++ List.replicate (2*(src.exponentWidth*src.residueWidth+4)) false)

def Source.ValidFor (src : Source) (a : ℕ) : Prop :=
  0 < src.modulus.toNat ∧ src.modulus.toNat ≤ 2^src.residueWidth ∧
    RepeatedSquares src.squares a src.modulus.toNat

noncomputable def Source.factor (src : Source) (r : Fin src.exponentWidth) : ℕ :=
  (wordValue (fun j => src.squares (r,j))).toNat

theorem Source.factor_lt (src : Source) (r : Fin src.exponentWidth) :
    src.factor r < 2^src.residueWidth :=
  (wordValue (fun j => src.squares (r,j))).isLt

theorem Source.tape_length (src : Source) :
    src.tape.length = 3*(src.exponentWidth*src.residueWidth)+src.exponentWidth+2*src.residueWidth+11 := by
  rw [Source.tape,factorTape_length]
  simp only [List.length_append,List.length_ofFn,List.length_replicate]
  omega

theorem Source.smallModulus_residue (src : Source) (r : Fin src.exponentWidth) (q : ℕ)
    (pos : 0 < q) (small : q ≤ 2*(src.exponentWidth*src.residueWidth+4)) :
    rowResidue.eval src.tape (residuePosition src.tape r.val q) = src.factor r % q := by
  unfold Source.tape Source.factor
  apply rowResidue_eval _ _ _ _ pos
  rw [factorTape_length]
  simp only [List.length_append,List.length_ofFn,List.length_replicate]
  omega

theorem Source.factor_semantics (src : Source) (a : ℕ) (valid : src.ValidFor a) :
    (fun x => modularBits src.residueWidth src.modulus.toNat (selectedProduct src.factor x)) =
      modExpBits src.residueWidth src.modulus.toNat a :=
  suppliedBits_eq_modExp src.squares a src.modulus.toNat valid.2.2

/-- The checked native source exists for exactly the factor values on
the read-only tape, with phase-one clean action. This is the circuit
semantics that a serialized logspace generator must realize. -/
theorem suppliedSource_clean :
    ∃ C E : ℕ, ∀ (src : Source) (a : ℕ), src.ValidFor a →
      ∃ (R : Paper.Composition.Register)
        (p : Program ((Fin src.exponentWidth ⊕ Fin src.residueWidth) ⊕ R.Wire)),
        depth p ≤ productDepth ∧
        Fintype.card R.Wire ≤ C*(src.exponentWidth+src.residueWidth+4)^E ∧
        ∀ ψ, run p (cleanInput ψ) =
          cleanInput (ψ ∘ DepthReduction.Exact.ThresholdLayer.writeMove (modExpBits src.residueWidth src.modulus.toNat a)) := by
  obtain ⟨C,E,h⟩ := selected_product_uniform
  refine ⟨C,E,fun src a valid => ?_⟩
  obtain ⟨R,p,depth,space,sem⟩ := h src.factor src.residueWidth src.modulus.toNat
    valid.1 valid.2.1 (fun j => (src.factor_lt j).le)
  refine ⟨R,p,depth,space,?_⟩
  intro ψ
  simpa only [src.factor_semantics a valid] using sem ψ

/-- The remaining uniform target. The transducer receives only the
specified source tape, and its emitted numbered gate list has the
required depth, width and clean action for every valid source. -/
def EmitsSuppliedSquares (D : ℕ) : Prop :=
  ∃ (machine : Transducer) (C E : ℕ),
    ∀ (src : Source) (a : ℕ), src.ValidFor a →
      ∃ (work : ℕ) (p : Program ((Fin src.exponentWidth ⊕ Fin src.residueWidth) ⊕ Fin work)),
        let numbered := p.map (Layer.rename
          ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin work))).trans finSumFinEquiv).toEmbedding)
        read (machine.compute src.tape.toList) = some ⟨_,numbered⟩ ∧
        depth p ≤ D ∧ work ≤ C*(src.exponentWidth+src.residueWidth+4)^E ∧
        Clean p (· ∘ DepthReduction.Exact.ThresholdLayer.writeMove (modExpBits src.residueWidth src.modulus.toNat a))

end DepthReduction.Uniform.ShorUniform
