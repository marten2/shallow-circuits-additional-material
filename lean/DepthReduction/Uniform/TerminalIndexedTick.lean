module

public import DepthReduction.Uniform.TerminalIndexedFrame
public import DepthReduction.Uniform.TerminalSerializedChain
public import DepthReduction.Uniform.TerminalSeedSerializeSource
public import DepthReduction.Uniform.ShorWideStream

/-! # Compile one terminal tick at a bounded runtime request

The field selector, native bank compiler, boundary row, and selective
wire relabeler all operate on virtual tapes. The offset can be any
fixed bounded query evaluated at the same tick. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalCompose TerminalOrigins TerminalSerializedBank
  TerminalSeedSerialize ShorWideStream ShorProductExtensionPacking ShorProductCandidateTape
  ShorProductCoefficientStream SerializedScan TerminalChainRelabelEmit

/-- Serialize one numerical query at the runtime record index. -/
@[no_expose] def indexedUnaryValue (k : ℕ) (q : Query) : Transducer :=
  let len := Query.arithAt .add q (smallQuery 1)
  ⟨len, .arithAt .less (packedOffset k len.outputDegree)
    (.reindex q (packedRequest k len.outputDegree))⟩

theorem indexedUnaryValue_output (k : ℕ) (q : Query) (t : Input) (r : ℕ)
    (fit : r < (t.length+2)^k) :
    indexedOutput k (indexedUnaryValue k q) t r = Input.ofList (putNat (q.eval t r)) := by
  let a := indexedOutput k (indexedUnaryValue k q) t r
  let b := Input.ofList (putNat (q.eval t r))
  let l := Query.arithAt .add q (smallQuery 1)
  let d := l.outputDegree
  have len : a.length = q.eval t r+1 := by
    change q.eval t (r%(t.length+2)^k) + (smallQuery 1).eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt fit, smallQuery_eval]
  have bl : b.length = q.eval t r+1 := by simp [b,Input.ofList,putNat]
  apply Input.eq_of_read (len.trans bl.symm)
  intro i
  by_cases hi : i < b.length
  · have ai : i < a.length := by rwa [len, ← bl]
    have iFit : i < (t.length+2)^d := ai.trans (l.eval_lt t _)
    obtain ⟨req,off⟩ := packedSplit_eval k d t r i fit iFit
    rw [Input.read,dite_eq_left ai]
    change ((if (packedOffset k d).eval t (Query.requestAddress k d t.length r i) <
      q.eval t ((packedRequest k d).eval t (Query.requestAddress k d t.length r i))
      then 1 else 0 : ℕ)).testBit 0 = b.read i
    rw [show Query.requestAddress k d t.length r i = addressOf t d r i by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit],req,off]
    have h : i ≤ q.eval t r := by omega
    have read : b.read i = decide (i < q.eval t r) := by
      simpa [b] using read_unary_field [] [] (q.eval t r) i h
    rw [read]
    split <;> simp_all
  · rw [Input.read,dite_eq_right (by rwa [len,← bl]),Input.read,dite_eq_right hi]

private def tickPosition (k : ℕ) : Query := .counter ⟨0,k,.set 0 .position⟩

private theorem tickPosition_eval (k : ℕ) (t : Input) (r : ℕ) (h : r < (t.length+2)^k) :
    (tickPosition k).eval t r = r := by
  change r%(t.length+2)^(k+1) = r
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

private def fieldNumber (k : ℕ) (boundary : Bool) : Query :=
  .arithAt .add (.arithAt .mul (smallQuery 2) (tickPosition k)) (smallQuery boundary.toNat)

private theorem fieldNumber_eval (k : ℕ) (boundary : Bool) (t : Input) (r : ℕ)
    (h : r < (t.length+2)^k) :
    (fieldNumber k boundary).eval t r = 2*r+boundary.toNat := by
  change (smallQuery 2).eval t r * (tickPosition k).eval t r +
    (smallQuery boundary.toNat).eval t r = _
  rw [smallQuery_eval, smallQuery_eval, tickPosition_eval _ _ _ h]

private theorem fieldNumber_fit (k : ℕ) (boundary : Bool) (t : Input) (r : ℕ)
    (h : r < (t.length+2)^k) : 2*r+boundary.toNat < (t.length+2)^(k+1) := by
  rw [Nat.pow_succ]
  have mul : 2*((t.length+2)^k) ≤ (t.length+2)^k*(t.length+2) := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  cases boundary <;> simp at * <;> omega

@[no_expose] def indexedTickField (k : ℕ) (boundary : Bool) : Transducer :=
  reindexTape k (indexedFrame (k+1)) (fieldNumber k boundary)

theorem indexedTickField_output (k n : ℕ) (ss : List (Step (Fin n))) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^k) (boundary : Bool) :
    indexedOutput k (indexedTickField k boundary) (chainTape ss) r =
      Input.ofList (((ss[r]?).map (if boundary then boundaryBytes else bankBytes)).getD []) := by
  have fit := fieldNumber_fit k boundary (chainTape ss) r h
  rw [indexedTickField, reindexTape_output _ _ _ _ _ _ _ h fit (fieldNumber_eval _ _ _ _ h)]
  rw [show chainTape ss = frameTape n (chainFields ss) from rfl, indexedFrame_output _ _ _ _ fit]
  cases boundary
  · simpa only [Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,ite_false] using
      congrArg (fun x => Input.ofList (x.getD [])) (chainFields_bank ss r)
  · simpa only [Bool.toNat_true,ite_true] using
      congrArg (fun x => Input.ofList (x.getD [])) (chainFields_boundary ss r)

def indexedTickBank (k : ℕ) : Transducer :=
  indexedComp k terminalBankSerializer (indexedTickField k false)

theorem indexedTickBank_output (k n : ℕ) (ss : List (Step (Fin n))) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^k) (st : Step (Fin n)) (chosen : ss[r]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    indexedOutput k (indexedTickBank k) (chainTape ss) r =
      Input.ofList (terminalBankCode st.bank).bits := by
  rw [indexedTickBank, indexedComp_output _ _ _ _ _ h,
    indexedTickField_output k n ss r h false, chosen]
  exact terminalBankSerializer_output st.bank valid

def indexedTickWidth (k : ℕ) : Query :=
  .pullbackAt k sourceWidthQuery (indexedTickBank k).lengthQuery (indexedTickBank k).bitQuery

def indexedTickDepth (k : ℕ) : Query :=
  .arithAt .add (.pullbackAt k sourceDepthQuery
    (indexedTickBank k).lengthQuery (indexedTickBank k).bitQuery) (smallQuery 1)

theorem indexedTickHeader_eval (k n : ℕ) (ss : List (Step (Fin n))) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^k) (st : Step (Fin n)) (chosen : ss[r]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (indexedTickWidth k).eval (chainTape ss) r = n+(bankSlots st.bank).length ∧
    (indexedTickDepth k).eval (chainTape ss) r = (terminalTickCode st).clocks.length := by
  have bank := indexedTickBank_output k n ss r h st chosen valid
  change sourceWidthQuery.eval (indexedOutput k (indexedTickBank k) (chainTape ss) r) 0 = _ ∧
    sourceDepthQuery.eval (indexedOutput k (indexedTickBank k) (chainTape ss) r) 0+
      (smallQuery 1).eval (chainTape ss) r = _
  rw [bank, smallQuery_eval]
  obtain ⟨width, depth⟩ := sourceHeader_eval (terminalBankCode st.bank) 0
  rw [width, depth]
  exact ⟨rfl, by simp [terminalTickCode]⟩

def indexedLocalTick (k : ℕ) : Transducer :=
  indexedJoin k
    (indexedJoin k (indexedUnaryValue k (indexedTickWidth k))
      (indexedUnaryValue k (indexedTickDepth k)))
    (indexedJoin k (indexedComp k (suffixSerializer skipCircuitHeader) (indexedTickBank k))
      (indexedTickField k true))

theorem indexedLocalTick_output (k n : ℕ) (ss : List (Step (Fin n))) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^k) (st : Step (Fin n)) (chosen : ss[r]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    indexedOutput k (indexedLocalTick k) (chainTape ss) r =
      Input.ofList (terminalTickCode st).bits := by
  obtain ⟨width,depth⟩ := indexedTickHeader_eval k n ss r h st chosen valid
  simp only [indexedLocalTick, indexedJoin_output _ _ _ _ _ h, indexedComp_output _ _ _ _ _ h,
    indexedUnaryValue_output _ _ _ _ h, width,depth,indexedTickBank_output k n ss r h st chosen valid,
    stripCircuitHeader_output,indexedTickField_output k n ss r h true,chosen,ite_true,Option.map_some,
    Option.getD_some,Input.append_ofList]
  simp only [terminalTickCode,bits,putList,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,boundaryBytes]
  rfl

/-- The shifted tick contains only its row payload, ready for a larger
circuit header. Its prefix query is evaluated at the requested tick. -/
def indexedShiftedTick (k : ℕ) (offset : Query) : Transducer :=
  indexedComp k relabelPayloadSerializer
    (indexedJoin k
      (indexedJoin k (indexedUnaryValue k (.reindex logicalWidthQuery (smallQuery 0)))
        (indexedUnaryValue k offset))
      (indexedLocalTick k))

theorem indexedShiftedTick_output (k n : ℕ) (ss : List (Step (Fin n))) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^k) (st : Step (Fin n)) (chosen : ss[r]? = some st)
    (valid : ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) (offset : Query) :
    indexedOutput k (indexedShiftedTick k offset) (chainTape ss) r =
      Input.ofList (relabelPayload n (offset.eval (chainTape ss) r) (terminalTickCode st)) := by
  simp only [indexedShiftedTick, indexedComp_output _ _ _ _ _ h, indexedJoin_output _ _ _ _ _ h,
    indexedUnaryValue_output _ _ _ _ h, Query.eval, smallQuery_eval,
    show logicalWidthQuery.eval (chainTape ss) 0 = n from logicalWidthQuery_eval n _,
    indexedLocalTick_output k n ss r h st chosen valid, Input.append_ofList]
  rw [← relabelPayloadSerializer_run]
  simp [relabelInput, List.append_assoc]

end DepthReduction.Uniform.TerminalSerializedChain
