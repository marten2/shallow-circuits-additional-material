module

public import DepthReduction.Uniform.TerminalMergePrepWritePrefix

/-! # Emit the two Hadamard bookends of the nonempty coherent-write rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode TerminalInput TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalSerializedChain TerminalMergeSchedule TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream ShorProductCandidateTape SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def writeTargetAt (k : ℕ) (bank : Transducer) : Query :=
  let term := indexedVirtualTerm k (reindexTape k bank (smallQuery 0)) (positionQuery k)
  .pullbackAt k (.reindex ordinalField (smallQuery 3)) term.lengthQuery term.bitQuery

private def writeTargetList (bank : Transducer) : Transducer :=
  let count := queryThrough logicalWidthQuery bank
  indexedRecordList count (indexedUnaryValue count.outputDegree (writeTargetAt count.outputDegree bank))

/-- The third literal of every cubic term is a Fourier target. The
boundary emitter reads the resulting target list as a set. -/
@[no_expose] def prepWriteTargetH (bank : Transducer) (width : Query) : Transducer :=
  namedCutRowSerializer.comp ((unaryStream width).append (writeTargetList bank))

private theorem writeTargetList_output (bank : Transducer) (t : Input) (rows : List (List ℕ))
    (bytes : bank.output t = Input.ofList (putBank rows))
    (cubic : ∀ r ∈ rows, (r : List ℕ).length = 3) :
    (writeTargetList bank).output t = Input.ofList (putTerm (rows.map fun r => r[2]?.getD 0)) := by
  let count := queryThrough logicalWidthQuery bank
  let k := count.outputDegree
  have countExact : count.eval t 0 = rows.length := by
    change logicalWidthQuery.eval (bank.output t) 0 = _
    rw [bytes]
    exact readFirstUnary _ _
  have literal (i : ℕ) (hi : i < rows.length) : (writeTargetAt k bank).eval t i = rows[i][2]?.getD 0 := by
    have room := hi.trans (countExact ▸ count.eval_lt t 0)
    let stream := reindexTape k bank (smallQuery 0)
    let term := indexedVirtualTerm k stream (positionQuery k)
    have src : indexedOutput k stream t i = Input.ofList (putBank rows) := by
      rw [show stream = reindexTape k bank (smallQuery 0) from rfl,
        reindexTape_output k 0 _ _ _ _ _ room (by simp) (smallQuery_eval _ _ _),
        indexedOutput_zero,bytes]
    have termBytes := indexedVirtualTerm_output k stream (positionQuery k) t i i rows room src
      (positionQuery_eval _ _ _ room) hi
    have inside : 2 < rows[i].length := by rw [cubic _ (List.getElem_mem hi)]; decide
    change ordinalField.eval (indexedOutput k term t i)
      ((smallQuery 3).eval (indexedOutput k term t i) 0) = _
    rw [termBytes,smallQuery_eval]
    let field : Fin (rows[i].length :: rows[i]).length :=
      ⟨3,by simp only [List.length_cons]; omega⟩
    change ordinalField.eval (Input.ofList ((rows[i].length :: rows[i]).flatMap putNat)) field.val = _
    rw [ordinalField_eval,List.getElem?_eq_getElem inside]
    rfl
  change (indexedRecordList count (indexedUnaryValue k (writeTargetAt k bank))).output t = _
  rw [indexedRecordList_output,countExact]
  change Input.ofList (putNat rows.length ++ ((List.range rows.length).flatMap fun i =>
    (indexedOutput k (indexedUnaryValue k (writeTargetAt k bank)) t i).toList)) = _
  rw [putTerm,putList,List.length_map,List.flatMap_map]
  apply congrArg (fun body => Input.ofList (putNat rows.length ++ body))
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi _
  have fit : i < rows.length := by simpa using hi
  simp only [List.getElem_map,List.getElem_range]
  rw [indexedUnaryValue_output _ _ _ _ (fit.trans (countExact ▸ count.eval_lt t 0)),
    Input.toList_ofList,literal i fit]

/-- At the computed width, decoding the raw Hadamard row visits exactly
the target addresses occurring in the bank, without repeating a gate
for repeated target occurrences. -/
theorem prepWriteTargetH_output (bank : Transducer) (width : Query) (t : Input) (rows : List (List ℕ))
    (bytes : bank.output t = Input.ofList (putBank rows))
    (cubic : ∀ r ∈ rows, (r : List ℕ).length = 3)
    (n : ℕ) (wide : width.eval t 0 = n) :
    let targets := rows.map fun r => r[2]?.getD 0
    (prepWriteTargetH bank width).output t = Input.ofList (putList putGate
      ((sortedBoundary fun j : Fin n => decide (j.val ∈ targets)).gates.map GateCode.encode)) := by
  rw [prepWriteTargetH,Transducer.comp_output,Transducer.append_output,unaryStream_output,wide,
    writeTargetList_output bank t rows bytes cubic,Input.append_ofList]
  rw [show Input.ofList (putNat n ++ putTerm (rows.map fun r => r[2]?.getD 0)) =
    cutMaskInput n (rows.map fun r => r[2]?.getD 0) from rfl,
    namedCutRowSerializer_output,hadamardRow_sorted]
  dsimp only
  rw [sortedBoundaryRow_encode]

/-- Hadamards on empty write targets cancel. After restricting both
bookends to the nonempty targets, the clean sign-bank sandwich still
implements the original XOR on arbitrary target kets. -/
theorem prepWrite_skipEmpty_exact {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (ps : B → Poly A) (ψ : Ket (A ⊕ B)) :
    let targets := (CoherentWrite.controls (B := B)).filter fun b => !(ps b).isEmpty
    let nd := (Finset.nodup_toList (Finset.univ : Finset B)).filter (fun b => !(ps b).isEmpty)
    let bank := CoherentWrite.polynomial ps targets
    run (parallel [CoherentWrite.boundary targets nd] ([] : Program (NativeBank.Work bank)) ++
        NativeBank.compile bank ++ parallel [CoherentWrite.boundary targets.reverse (List.nodup_reverse.mpr nd)] [])
      (cleanInput ψ) = cleanInput (fun x => ψ (CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls x)) := by
  let ts := (CoherentWrite.controls (B := B)).filter fun b => !(ps b).isEmpty
  let nd : ts.Nodup := (Finset.nodup_toList (Finset.univ : Finset B)).filter _
  change run (parallel [CoherentWrite.boundary ts nd] ([] : Program (NativeBank.Work _)) ++
    NativeBank.compile _ ++ parallel [CoherentWrite.boundary ts.reverse (List.nodup_reverse.mpr nd)] []) (cleanInput ψ) = _
  simp only [run_append,logical_action,NativeBank.compile_exact,run_singleton,CoherentWrite.boundary]
  apply congrArg cleanInput
  funext x
  have diag (v : Ket (A ⊕ B)) : NativeBank.action (CoherentWrite.polynomial ps ts) v =
      fun y => CoherentWrite.signs (CoherentWrite.values ps) ts y * v y := by
    funext y
    exact congrArg (· * v y) (CoherentWrite.eval_signs ps ts y)
  rw [diag,CoherentWrite.conjugate _ ts nd]
  apply congrArg ψ
  funext w
  cases w with
  | inl a => rfl
  | inr b =>
    by_cases empty : ps b = []
    · simp [CoherentWrite.move,CoherentWrite.values,empty,eval]
    · simp [CoherentWrite.move,ts,CoherentWrite.controls,empty]

end

end DepthReduction.Uniform.TerminalMergeReceiver
