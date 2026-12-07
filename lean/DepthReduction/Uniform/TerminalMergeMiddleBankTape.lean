module

public import DepthReduction.Uniform.TerminalMergeMiddleAddress
public import DepthReduction.Uniform.TerminalMergeExteriorRaw

/-! # Emit physical wire numbers in both the terminal child banks and their cuts -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition CircuitCode TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalSerializedChain TerminalMergeSchedule TerminalSeedSerialize TerminalMergeBanks TerminalNamedCut
  TerminalNameRank TerminalNamedBankEmit ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def fieldCount (body : Transducer) : Query := queryThrough logicalWidthQuery (flattenNameTape.comp body)

private def literalAt (k : ℕ) (body : Transducer) : Query :=
  .reindex (queryThrough ordinalField (flattenNameTape.comp body))
    (.arithAt .add (positionQuery k) (smallQuery 1))

private theorem literalAt_eval (k : ℕ) (body : Transducer) (t : Input) (values : NamedBanks)
    (bytes : body.output t = nestedNameTape values) (j : Fin (flatNames values).length)
    (room : j.val < (t.length+2)^k) :
    (literalAt k body).eval t j.val = (flatNames values)[j.val] := by
  change ordinalField.eval ((flattenNameTape.comp body).output t) ((positionQuery k).eval t j.val + (smallQuery 1).eval t j.val) = _
  rw [positionQuery_eval _ _ _ room,smallQuery_eval,Transducer.comp_output,bytes,flattenNameTape_run]
  let xs := flatNames values
  let i : Fin (xs.length :: xs).length := ⟨j.val+1,by simpa only [List.length_cons] using Nat.add_lt_add_right j.isLt 1⟩
  change ordinalField.eval (Input.ofList ((xs.length :: xs).flatMap putNat)) i.val = _
  rw [ordinalField_eval]
  rfl

/-- Replay the source bank structure with independently computed physical addresses for
every occurrence in the outgoing cut rows and phase banks. -/
@[no_expose] def middleNumberedBody (banks : Transducer) (oldWidth : Query) : Transducer :=
  let body := numericMergeBody false banks
  let count := fieldCount body
  let k := count.outputDegree
  let addresses := indexedRecordList count (indexedUnaryValue k
    (middleDescriptorQuery k banks oldWidth (literalAt k body)))
  replayBankTape.comp (addresses.append body)

/-- Semantic lookup for occurrences admitted by the child. Only the specification uses
choice. The scanner obtains each coordinate directly from the parent tape. -/
def middlePhysicalName (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (key : ℕ) : ℕ := by
  classical
  exact if p : ∃ a : (factorChildChain rows).Register, factorPositionCode old a.val = key then
    (factorMiddleLayout s h rows order old inj (.inl p.choose)).val else 0

theorem middlePhysicalName_active (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (a : (factorChildChain rows).Register) :
    middlePhysicalName s h rows order old inj (factorPositionCode old a.val) =
      (factorMiddleLayout s h rows order old inj (.inl a)).val := by
  let p : ∃ x : (factorChildChain rows).Register, factorPositionCode old x.val = factorPositionCode old a.val := ⟨a,rfl⟩
  rw [middlePhysicalName,dite_eq_left p]
  have eq : p.choose = a := Subtype.ext (factorPositionCode_injective old inj p.choose_spec)
  rw [eq]

theorem middleNumberedBody_output (banks : Transducer) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (widthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let old := fun a : s.chain.Register => name a.val
    let values := encodedBanks (factorChildChain rows) (factorPositionCode old)
    (middleNumberedBody banks oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (rankedBanks (middlePhysicalName s h rows order old (inj.comp Subtype.val_injective))
        (numericMergeCuts values :: values)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let d := factorChildChain rows
  let old := fun a : s.chain.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let desc := factorPositionCode old
  let values := encodedBanks d desc
  let source := numericMergeCuts values :: values
  let names := flatNames source
  let body := numericMergeBody false banks
  let count := fieldCount body
  let k := count.outputDegree
  let physical := middlePhysicalName s h rows order old oldInj
  let lookup := middleDescriptorQuery k banks oldWidth (literalAt k body)
  let m := indexedUnaryValue k lookup
  have bytes : body.output t = nestedNameTape source := numericMergeBody_output false banks t values bankExact
  have size : count.eval t 0 = names.length := by
    change logicalWidthQuery.eval ((flattenNameTape.comp body).output t) 0 = _
    rw [Transducer.comp_output,bytes,flattenNameTape_run]
    exact readFirstUnary _ _
  have one (j : Fin names.length) :
      (indexedOutput k m t j.val).toList = putNat (physical names[j.val]) := by
    have room : j.val < (t.length+2)^k := j.isLt.trans (size ▸ count.eval_lt t 0)
    have mem : names[j.val] ∈ flatNames values := by
      have present := List.getElem_mem j.isLt
      change names[j.val] ∈ (numericMergeCuts values).flatten ++ flatNames values at present
      exact (List.mem_append.mp present).elim (fun inside => numericMergeCuts_known values inside) id
    rw [show values = encodedBanks d desc from rfl,flatNames_encodedBanks] at mem
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    let x : d.Register := ⟨p,List.mem_toFinset.mpr hp⟩
    have read : (literalAt k body).eval t j.val = desc x.val :=
      (literalAt_eval k body t source bytes j room).trans eq.symm
    rw [show m = indexedUnaryValue k lookup from rfl,indexedUnaryValue_output _ _ _ _ room,Input.toList_ofList]
    apply congrArg putNat
    rw [← eq,show physical (desc p) = _ from middlePhysicalName_active s h rows order old oldInj x]
    exact middleDescriptorQuery_eval k banks oldWidth _ s name inj cuts h rows order bankExact widthExact _ room x read
  have addresses : (indexedRecordList count m).output t = nameTape (names.map physical) := by
    rw [indexedRecordList_output,size]
    apply congrArg Input.ofList
    change _ = putNat (names.map physical).length ++ (names.map physical).flatMap putNat
    rw [List.length_map]
    congr 1
    rw [List.flatMap_map]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_map,List.getElem_range]
    exact one ⟨j,by simpa only [List.length_map] using hj'⟩
  change (replayBankTape.comp ((indexedRecordList count m).append body)).output t = _
  rw [Transducer.comp_output,Transducer.append_output,addresses,bytes]
  exact replayBankTape_run physical source

end

end DepthReduction.Uniform.TerminalMergeReceiver
