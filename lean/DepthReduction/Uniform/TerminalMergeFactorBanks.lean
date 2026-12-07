module

public import DepthReduction.Uniform.TerminalMergeFactorProduct
public import DepthReduction.Uniform.TerminalMergeFactorRecursion

/-! # Emit all physical banks from the exact symbolic source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode Manuscript Merge TerminalMergeBanks TerminalMergeSchedule TerminalSeedSerialize
  TerminalNameFlatten TerminalNamedCut TerminalNamedBankEmit TerminalSerializedChain TerminalOrdinaryElimination
  TerminalMergeRecords
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

private theorem rename_physProduct {A B : Type} (f : A → B) (ps : List (Poly A)) :
    rename f (prodPoly ps) = prodPoly (ps.map (rename f)) := by
  have product (p q : Poly A) : rename f (mul p q) = mul (rename f p) (rename f q) := by
    simp only [rename,mul,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.map_append]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [prodPoly,List.map_cons,product,ih]

private def physicalRows {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (old : c.Register → ℕ) (term : List (Sym c)) :
    List (List ℕ) :=
  prodPoly (term.map fun s => (factorSlotPositions h s).map fun p => [factorPositionCode old p])

private theorem physicalRows_flatten {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (old : c.Register → ℕ) (terms : Poly (Sym c)) :
    (terms.map (physicalRows h old)).flatten =
      rename (factorPositionCode old) (subst (fun s => (factorSlotPositions h s).map List.singleton) terms) := by
  simp only [subst,sum,rename,List.map_flatten,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro term _
  unfold physicalRows
  have exact := rename_physProduct (factorPositionCode old) (term.map fun s =>
    (factorSlotPositions h s).map List.singleton)
  simpa only [rename,List.map_map,Function.comp_def,List.singleton,List.map_cons,List.map_nil] using exact.symm

def factorPhysicalBank (k : ℕ) (bank : Query) : Transducer :=
  let count := indexedTermCount k (numberedBank k bank)
  let d := count.outputDegree
  indexedComp k flattenCountedBanks (indexedVariableBank k count
    (factorPhysicalTerm (k+d) (.reindex bank (packedRequest k d)) (packedOffset k d)))

private theorem factorPhysicalBank_output (k : ℕ) (bank : Query) {c : ActiveChain}
    (old : c.Register → ℕ) (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (r b : ℕ) (valid : b < banks.length) :
    let rows := banks.map (List.map (List.map (factorSymbolicName old)))
    let t := nestedNameTape rows
    r < (t.length+2)^k → bank.eval t r = b →
      indexedOutput k (factorPhysicalBank k bank) t r =
        Input.ofList (putBank (((factorExpandedBanks h)[b]'(by simp [factorExpandedBanks,valid])).map
          (List.map (factorPositionCode old)))) := by
  dsimp only
  let names := factorSymbolicName old
  let rows := banks.map (List.map (List.map names))
  let t := nestedNameTape rows
  let count := indexedTermCount k (numberedBank k bank)
  let d := count.outputDegree
  let physical := factorPhysicalTerm (k+d) (.reindex bank (packedRequest k d)) (packedOffset k d)
  let terms := banks[b]
  intro fit which
  have present : b < rows.length := by simpa only [rows,List.length_map] using valid
  have size : count.eval t r = terms.length := by
    change logicalWidthQuery.eval (indexedOutput k (numberedBank k bank) t r) 0 = _
    rw [numberedBank_output k bank rows r b fit which present]
    have nEq : rows[b].length = terms.length := by
      simp only [rows,terms,List.getElem_map,List.length_map]
    exact (unaryHeader_eval rows[b].length (rows[b].flatMap putTerm)).trans nEq
  have emit (j : Fin terms.length) :
      indexedOutput (k+d) physical t (addressOf t d r j.val) =
        Input.ofList (putBank (physicalRows h old terms[j.val])) := by
    have room : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
    have packed : addressOf t d r j.val < (t.length+2)^(k+d) := by
      have fitR : r < (t.length+2)^k := fit
      simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt fitR] using
        Query.requestAddress_lt (degree := k) (request := r) room
    obtain ⟨parent,slot⟩ := packedSplit_eval k d t r j.val fit room
    have bVal : (Query.reindex bank (packedRequest k d)).eval t (addressOf t d r j.val) = b := by
      change bank.eval t _ = _
      rw [parent,which]
    exact factorPhysicalTerm_output _ _ _ old inj h _ b j.val valid j.isLt packed bVal slot
  have tape : indexedOutput k (indexedVariableBank k count physical) t r =
      nestedNameTape (terms.map (physicalRows h old)) := by
    rw [indexedVariableBank_output _ _ _ _ _ fit,size]
    conv_rhs => unfold nestedNameTape
    simp only [putList,List.length_map,List.flatMap_map]
    apply congrArg (fun bits => Input.ofList (putNat terms.length ++ bits))
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i hi hj
    have inside : i < terms.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map,List.getElem_range]
    change (indexedOutput (k+d) physical t (addressOf t d r i)).toList = _
    rw [emit ⟨i,inside⟩,Input.toList_ofList]
  rw [factorPhysicalBank,indexedComp_output _ _ _ _ _ fit,tape,flattenCountedBanks_output,
    physicalRows_flatten]
  simp only [factorExpandedBanks,List.getElem_map,rename,terms]

/-- The factor-coded merge stream is expanded to all native-position
monomial records without a tape of receiver ordinals. -/
def factorPhysicalBanks : Transducer :=
  indexedRecordList logicalWidthQuery (factorPhysicalBank logicalWidthQuery.outputDegree
    (positionQuery logicalWidthQuery.outputDegree))

theorem factorPhysicalBanks_output {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    {banks : List (Poly (Sym c))} (h : List.Forall₂ List.Perm banks (symBanks c)) :
    let t := nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old))))
    factorPhysicalBanks.output t =
      nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
  let t := nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old))))
  let k := logicalWidthQuery.outputDegree
  let rows := encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
  have size : logicalWidthQuery.eval t 0 = banks.length := by
    rw [show t = Input.ofList (putNat banks.length ++
      ((banks.map (List.map (List.map (factorSymbolicName old)))).flatMap putBank)) by
        simp [t,nestedNameTape,putList]]
    exact unaryHeader_eval banks.length _
  have count : rows.length = banks.length := by simp [rows,encodedBanks,factorChildChain,factorExpandedBanks]
  have atBank (b : ℕ) (bounds : b < banks.length) :
      (indexedOutput k (factorPhysicalBank k (positionQuery k)) t b).toList =
        putBank (rows[b]'(by simpa only [count] using bounds)) := by
    have fit : b < (t.length+2)^k := bounds.trans (size ▸ logicalWidthQuery.eval_lt t 0)
    rw [factorPhysicalBank_output k (positionQuery k) old inj h b b bounds fit (positionQuery_eval _ _ _ fit),
      Input.toList_ofList]
    simp only [rows,encodedBanks,factorChildChain,List.getElem_map]
  change factorPhysicalBanks.output t = nestedNameTape rows
  rw [factorPhysicalBanks,indexedRecordList_output,size]
  simp only [nestedNameTape,putList,count]
  apply congrArg (fun bytes => Input.ofList (putNat banks.length ++ bytes))
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [count])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range]
  exact atBank i (by simpa only [List.length_map,count] using hj)

/-- Directly re-read the exactly emitted physical bank order as a raw
factor-coded merge operand and recover its source cut contract. -/
theorem factorPhysicalChild_output {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    {banks : List (Poly (Sym c))} (h : List.Forall₂ List.Perm banks (symBanks c)) :
    let t := nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old))))
    let d := factorChildChain (factorExpandedBanks h)
    let name : d.Name → ℕ := factorPositionCode old
    let cuts := encodedCuts d name
    (numericMergeBody true factorPhysicalBanks).output t = mergeTape cuts (encodedBanks d name) ∧
      CutTable d name cuts ∧ IsHD d ∧ DegreeLE d 10 ∧
      List.Forall₂ List.Perm d.banks ((mergeBanks c).map (rename (receiverRelabel h))) :=
  factorRecursiveMergeBody_output h (factorExpandedBanks h) (factorExpandedBanks_perm h) old inj _
    factorPhysicalBanks (factorPhysicalBanks_output old inj h)

end

end DepthReduction.Uniform.TerminalMergeReceiver
