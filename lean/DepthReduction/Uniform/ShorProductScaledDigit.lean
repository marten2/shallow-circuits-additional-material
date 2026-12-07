module

public import DepthReduction.Uniform.ShorProductGridParity
public import DepthReduction.Uniform.ShorProductExtraction
public import DepthReduction.Uniform.ShorProductDivisionResidue

/-! # Final digit from odd CRT coefficient streams

Read the tentative quotient parity and correct it with the exact
comparison of the shifted quotient and the original dividend.
Both are evaluated by fixed queries on virtual coefficient tapes.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductScaledDigit

open ShorProductGridParity ShorProductGridCompare ShorProductGrid ShorProductReconstruct
open ShorProductHalve

/-- The local inverse machine turns an observed residue and the short
cofactor residue into the canonical CRT coefficient. Neither the
wide cofactor nor a rank is an operand of the query. -/
theorem coefficientFromShortResidues_eval (p x cofactor : ℕ) (positive : 0 < p)
    (coprime : cofactor.Coprime p) :
    ShorProductDivisionResidue.quotientResidueQuery.eval
      (ShorProductDivisionResidue.residueTape p (x%p) 0 (cofactor%p)) 0 =
      DepthReduction.Exact.CatalyticQFT.maskCRTTable p cofactor (x%p) coprime := by
  obtain ⟨reduced, same⟩ := coefficient_reduced p cofactor (x%p) coprime
  rw [← same, ShorProductDivisionResidue.quotientResidueQuery_eval _ _ _ _ positive
    (Nat.mod_lt _ positive) positive (Nat.mod_lt _ positive) reduced,
    ← ShorTables.coefficient_eq_maskCRTTable p (cofactor%p) x reduced positive]
  unfold ShorTables.coefficient
  rw [Nat.sub_zero,Nat.mul_mod (x%p+p) _ p, Nat.add_mod_right, Nat.mod_mod,
    Nat.mul_mod (x%p) _ p,Nat.mod_mod]
  have : NeZero p := ⟨positive.ne'⟩
  have fits : ShorTables.inverseResidue p (cofactor%p) reduced < p := ZMod.val_lt _
  simp only [Nat.mod_eq_of_lt fits]

@[no_expose] def finishDigit (parity left right : Transducer) : Query :=
  let low : Query := .pullback crtParity parity.lengthQuery parity.bitQuery
  let compare := compareFormatted left right
  let inputs := (⟨oneQuery,low⟩ : Transducer).append ⟨oneQuery,compare⟩
  .pullback xorEnds inputs.lengthQuery inputs.bitQuery

theorem finishDigit_eval {s : ℕ} (q : Fin s → ℕ) (d x : ℕ) (blocks : List ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (odd : ∀ i, q i%2 = 1)
    (prec : s*product q < 2^d)
    (oddBlocks : ∀ a ∈ blocks, Odd a) (largeBlocks : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a)
    (xRange : x < product q) (trialRange : approximateQuotient x blocks < product q)
    (shiftRange : approximateQuotient x blocks*2^blocks.length < product q)
    (parity left right : Transducer) (input : Input)
    (pTape : parity.output input = coefficientTape d (coefficientRows q
      (coefficients q pair (fun i => approximateQuotient x blocks%q i))))
    (lTape : left.output input = coefficientTape d (coefficientRows q
      (coefficients q pair (fun i => x%q i))))
    (rTape : right.output input = coefficientTape d (coefficientRows q
      (coefficients q pair (fun i => (approximateQuotient x blocks*2^blocks.length)%q i)))) :
    ((finishDigit parity left right).eval input 0).testBit 0 = x.testBit blocks.length := by
  let low : Query := .pullback crtParity parity.lengthQuery parity.bitQuery
  let compare := compareFormatted left right
  let p : Transducer := ⟨oneQuery,low⟩
  let c : Transducer := ⟨oneQuery,compare⟩
  let a := p.output input
  let b := c.output input
  have lengthA : a.length = 1 := oneQuery_eval input
  have lengthB : b.length = 1 := oneQuery_eval input
  have total : (a.append b).length = 2 := by
    change a.length+b.length = 2
    omega
  have first : (a.append b).read 0 = (approximateQuotient x blocks).testBit 0 := by
    rw [Input.read_append, ite_eq_left (by omega : 0 < a.length),
      Input.read,dite_eq_left (by omega : 0 < a.length)]
    change (crtParity.eval (parity.output input) 0).testBit 0 = _
    rw [pTape, crtParity_canonical q d _ pair odd prec trialRange]
  have second : (a.append b).read ((a.append b).length-1) =
      decide (x < approximateQuotient x blocks*2^blocks.length) := by
    rw [total,show 2-1=1 by decide,Input.read_append,
      ite_eq_right (by omega : ¬ 1 < a.length), lengthA,show 1-1=0 by decide,Input.read,
      dite_eq_left (by omega : 0 < b.length)]
    exact compareCRT_eval q d x _ pair odd prec xRange shiftRange left right input lTape rTape
  change (xorEnds.eval ((p.append c).output input) 0).testBit 0 = _
  rw [Transducer.append_output,xorEnds_eval,first,second,Nat.testBit_zero]
  exact bitFromTentativeParity x blocks oddBlocks largeBlocks

theorem finishDigit_workspace (parity left right : Transducer) :
    ∃ C, ∀ n, (finishDigit parity left right).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (finishDigit parity left right).workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductScaledDigit
