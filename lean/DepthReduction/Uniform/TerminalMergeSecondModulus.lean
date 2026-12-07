module

public import DepthReduction.Uniform.PairingQueries
public import DepthReduction.Uniform.TerminalMergeSecondSourceInner

/-! # Derive the inner circuit modulus from the emitted factor name -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks
  TerminalMergeReceiver TerminalSeedSerialize ShorProductCoefficientStream

def factorArityQuery (field : Query) : Query :=
  let tag := PairingQueries.firstAt field
  .arithAt .add (.arithAt .add (smallQuery 1) (lessQuery (smallQuery 2) tag))
    (lessQuery (smallQuery 3) tag)

theorem factorArityQuery_eval {P : PairData} (wire : P.Y → ℕ) (field : Query)
    (t : Input) (i : ℕ) (f : Lit P) (val : field.eval t i = factorName wire f) :
    (factorArityQuery field).eval t i = f.t := by
  have code := PairingQueries.firstAt_eval field t i
  rw [val] at code
  simp only [factorArityQuery,Query.eval,Arith.eval,smallQuery_eval,lessQuery_eval,code]
  cases f <;> simp [factorName,Lit.t]

def innerModulusQuery (field : Query) : Query :=
  modulusQuery 5 (.arithAt .add (factorArityQuery field) (smallQuery 2))

theorem innerModulusQuery_eval {P : PairData} (wire : P.Y → ℕ) (field : Query)
    (t : Input) (i : ℕ) (f : Lit P) (val : field.eval t i = factorName wire f) :
    (innerModulusQuery field).eval t i = 2^(f.t+2) := by
  have arity : (Query.arithAt .add (factorArityQuery field) (smallQuery 2)).eval t i = f.t+2 := by
    change (factorArityQuery field).eval t i+(smallQuery 2).eval t i = _
    rw [factorArityQuery_eval wire field t i f val,smallQuery_eval]
  have fit : f.t+2 ≤ 5 := by cases f <;> simp [Lit.t]
  rw [innerModulusQuery,modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]

/-- On an actual emitted factor, the power-of-two modulus is obtained
from its tag, even though the source enumeration permutes hPrime. -/
theorem sourceInnerModulus_eval (degree bound indexDegree : ℕ) (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (k : Fin ((pairData c J).hPrime m S).length)
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (rank : (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val]) :
    (innerModulusQuery (rightFactorRead degree bound indexDegree pair mono subset)).eval t
      (addressOf t indexDegree r i.val) = 2^((pairData c J).tOf ⟨m,S,τ,k⟩+2) := by
  have factor := rightFactorRead_eval degree bound indexDegree pair mono subset c name inj cuts table hd hro
    J m S t r i raw room ordinal arity jVal mVal sVal
  dsimp only at factor
  rw [← rank] at factor
  exact innerModulusQuery_eval _ _ _ _ _ factor

end DepthReduction.Uniform.TerminalMergeSchedule
