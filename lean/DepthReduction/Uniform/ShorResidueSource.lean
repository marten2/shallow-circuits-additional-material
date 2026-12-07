module

public import DepthReduction.Uniform.ShorModulusTape
public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Selected-factor residue records on the supplied-square tape

Each request addresses a sorted odd CRT prime and one selected-product
factor. Its prime, maximal exponent, prime power and factor residue are
computed from the source tape, using no auxiliary tables.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorUniform ShorCRTBankRank ShorProductCoefficientStream
open DepthReduction.Exact.ShorModExp

def position (t : Input) (bank row : ℕ) : ℕ := addressOf t 1 bank row

@[no_expose] def primeAt : Query := .reindex sourceCRTPrime (packedRequest 1 1)

@[no_expose] def exponentAt : Query := .reindex sourceCRTExponent primeAt

@[no_expose] def modulusAt : Query := .reindex sourceCRTModulus primeAt

private def stride : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 1))⟩

private theorem stride_eval (t : Input) (i : ℕ) : stride.eval t i = t.length+1 := by
  have fit : t.length+1 < (t.length+2)^2 := by nlinarith
  change (t.length % (t.length+2)^2 + 1 % (t.length+2)^2) % (t.length+2)^2 = _
  rw [Nat.mod_eq_of_lt (by omega : t.length < (t.length+2)^2),
    Nat.mod_eq_of_lt (by omega : 1 < (t.length+2)^2),Nat.mod_eq_of_lt fit]

@[no_expose] def residueAt : Query :=
  .reindex ShorPowerTape.rowResidue
    (.arithAt .add (.arithAt .mul (packedOffset 1 1) stride) modulusAt)

theorem request_bounds (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    i.val < src.tape.length+2 ∧ row.val < src.tape.length+2 := by
  have h := i.isLt.trans_le (oddBankSize_bound src.crtBound)
  have k := row.isLt
  change i.val < 2*(src.exponentWidth*src.residueWidth+4)+1 at h
  rw [src.tape_length]
  omega

theorem position_lt (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    position src.tape i.val row.val < (src.tape.length+2)^2 := by
  obtain ⟨hi,hr⟩ := request_bounds src i row
  simpa only [position,addressOf,Query.requestAddress,pow_one,Nat.mod_eq_of_lt hi] using
    (Query.requestAddress_lt (degree := 1) (request := i.val)
      (n := src.tape.length) (tapeDegree := 1) (offset := row.val) (by simpa using hr))

private theorem eval_reindex (outer index : Query) (t : Input) (i : ℕ) :
    (Query.reindex outer index).eval t i = outer.eval t (index.eval t i) := rfl

private theorem eval_arithAt (op : Arith) (a b : Query) (t : Input) (i : ℕ) :
    (Query.arithAt op a b).eval t i = op.eval (a.eval t i) (b.eval t i) := rfl

set_option maxHeartbeats 900000 in
theorem fields_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    let j := sortedPermutation src.crtBound i
    let k := position src.tape i.val row.val
    primeAt.eval src.tape k = oddBankPrime src.crtBound j ∧
      exponentAt.eval src.tape k = oddBankExponent src.crtBound j ∧
      modulusAt.eval src.tape k = oddBankModulus src.crtBound j ∧
      residueAt.eval src.tape k = src.factor row % oddBankModulus src.crtBound j := by
  let j := sortedPermutation src.crtBound i
  let k := position src.tape i.val row.val
  obtain ⟨hi,hr⟩ := request_bounds src i row
  obtain ⟨bank,rowDecode⟩ := packedSplit_eval 1 1 src.tape i.val row.val
    (by simpa using hi) (by simpa using hr)
  obtain ⟨p,q,e⟩ := sourceCRTFields_eval src i
  have prime : primeAt.eval src.tape k = sourceCRTPrime.eval src.tape i.val := by
    rw [primeAt,eval_reindex]
    exact congrArg (sourceCRTPrime.eval src.tape) bank
  have exponent : exponentAt.eval src.tape k = oddBankExponent src.crtBound j := by
    rw [exponentAt,eval_reindex,prime]
    exact e
  have modulus : modulusAt.eval src.tape k = oddBankModulus src.crtBound j := by
    rw [modulusAt,eval_reindex,prime]
    exact q
  have r : residueAt.eval src.tape k = src.factor row % oddBankModulus src.crtBound j := by
    rw [residueAt,eval_reindex,eval_arithAt,eval_arithAt]
    change ShorPowerTape.rowResidue.eval src.tape
      ((packedOffset 1 1).eval src.tape k * stride.eval src.tape k + modulusAt.eval src.tape k) = _
    have rowEq : (packedOffset 1 1).eval src.tape k = row.val := rowDecode
    rw [rowEq,stride_eval,modulus]
    obtain ⟨hp,_,small⟩ := oddBankPrime_properties
      (show 7 ≤ src.crtBound from by change 7 ≤ 2*(src.exponentWidth*src.residueWidth+4); omega) j
    exact src.smallModulus_residue row _ (Nat.pow_pos hp.pos) small
  exact ⟨prime.trans p,exponent,modulus,r⟩

end DepthReduction.Uniform.ShorResidueSource
