module

public import DepthReduction.Uniform.TerminalMergeKernelEmit
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeLabel

/-! # Assemble the source-driven label switches of the first catalyst -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

abbrev KappaOneKey (P : PairData) :=
  Σ m : P.T1, CatalystSplitting.Subsets (P.k1 m) × Fin (P.k1 m)

def kappaOneSelected {P : PairData} (x : KappaOneKey P) : Prop := x.2.2 ∈ x.2.1.val

instance {P : PairData} (x : KappaOneKey P) : Decidable (kappaOneSelected x) :=
  inferInstanceAs (Decidable (x.2.2 ∈ x.2.1.val))

def kappaOneRow (c : ActiveChain) (J : Fin (nPairs c)) (x : KappaOneKey (pairData c J)) : Poly (Sym c) :=
  Bank.mul (labelSym c J x.1 x.2.2) (rename (ownSym c J) ((pairData c J).G x.1 x.2.1))

def kappaOnePair (k bound : ℕ) (pair mono mask literal : Query) : Transducer :=
  let modulus := modulusQuery bound (arityQuery k pair mono)
  let selected := maskBitQuery bound mask literal
  indexedVariableChoice k selected
    (indexedBankProduct k (labelSymTape bound k pair mono literal) (kernelEmitter k bound pair mono mask modulus))
    (indexedUnaryValue k (smallQuery 0))

theorem kappaOnePair_output (k bound : ℕ) (pair mono mask literal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T2), (pairData c K).k2 a ≤ bound)
    (J : Fin (nPairs c)) (x : KappaOneKey (pairData c J))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (sVal : mask.eval t r = subsetName x.2.1) (pVal : literal.eval t r = x.2.2.val) :
    ∃ rows : Poly (Sym c), rows.Perm (if kappaOneSelected x then kappaOneRow c J x else []) ∧
      indexedOutput k (kappaOnePair k bound pair mono mask literal) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have chosen := maskBitQuery_subset_eval bound mask literal t r x.2.1 x.2.2 sVal pVal
    (x.2.2.isLt.trans_le (left J x.1)).le
  change (maskBitQuery bound mask literal).eval t r = (decide (kappaOneSelected x)).toNat at chosen
  rw [kappaOnePair,indexedVariableChoice_output _ _ _ _ _ _ room _ chosen]
  by_cases h : kappaOneSelected x
  · simp only [h,decide_true,ite_true]
    have width := arityQuery_of_monomial k pair mono c name cuts hd hro J x.1.val t r raw room jVal mVal
    have modVal : (modulusQuery bound (arityQuery k pair mono)).eval t r = 2^((pairData c J).k1 x.1) := by
      rw [modulusQuery_eval _ _ _ _ (width.symm ▸ left J x.1),width]
      rfl
    obtain ⟨A,hA,eA⟩ := labelSymTape_output bound k pair mono literal c name inj cuts table hd hro left right
      J x.1 x.2.2 t r raw room jVal mVal pVal
    obtain ⟨B,hB,eB⟩ := kernelEmitter_output k bound pair mono mask _ c name inj cuts table hd hro
      J x.1 x.2.1 t r raw room (left J) (right J) jVal mVal sVal modVal
    refine ⟨Bank.mul A B,kernelProduct_perm hA hB,?_⟩
    exact (indexedBankProduct_output k _ _ t r room _ _ eA eB).trans
      (congrArg (fun bs => Input.ofList (putBank bs)) (rename_kernel_mul names A B).symm)
  · refine ⟨[],by simp [h],?_⟩
    rw [decide_eq_false h]
    simp only [Bool.false_eq_true,ite_false,List.map_nil]
    rw [indexedUnaryValue_output _ _ _ _ room,smallQuery_eval]
    rfl

end

end DepthReduction.Uniform.TerminalMergeSchedule
