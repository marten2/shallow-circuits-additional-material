module

public import DepthReduction.Uniform.TerminalIndexedTick
public import DepthReduction.Uniform.TerminalSeedSerializeChain

/-! # Count and sum terminal metadata without retaining tick records

Each tick contributes one bounded unary field to a virtual table.
The read-only prefix scan needs only the current cursor and the header
boundary. Subtracting the consumed terminators gives the exact sum. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalCompose TerminalOrigins TerminalSeedSerialize
  SerializedScan ShorProductExtensionPacking

private def tickCountCode : Code 3 :=
  .seq (unary 0 2) (.seq (unary 0 1) (.set 0 (.arith .div (.reg 1) (.const 2))))

@[no_expose] def indexedTickCount : Query := .counter ⟨2,1,tickCountCode⟩

theorem chainFields_length {n : ℕ} (ss : List (Step (Fin n))) :
    (chainFields ss).length = 2*ss.length := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp [chainFields] at *; omega

theorem indexedTickCount_eval {n : ℕ} (ss : List (Step (Fin n))) :
    indexedTickCount.eval (chainTape ss) 0 = ss.length := by
  let fields := chainFields ss
  let input := chainTape ss
  let cap := (input.length+2)^2
  have fits : input.length < cap := by dsimp [cap]; nlinarith
  have large : 2 < cap := by dsimp [cap]; nlinarith
  let positive : 0 < cap := by omega
  let init : Fin 3 → Fin cap := fun _ => ⟨0,positive⟩
  let a := (unary 0 2).run positive input 0 init
  let b := (unary 0 1).run positive input 0 a
  have at₀ : input = Input.ofList ([]++putNat n++putList putFrame fields) := rfl
  obtain ⟨cur,_,_⟩ := unary_correct input 0 (by omega : 1 < cap) init 0 2 (by decide) []
    (putList putFrame fields) n at₀ fits rfl
  have at₁ : input = Input.ofList (putNat n++putNat fields.length++fields.flatMap putFrame) := by
    simp [input,chainTape,frameTape,fields,putList,List.append_assoc]
  obtain ⟨_,size,_⟩ := unary_correct input 0 (by omega : 1 < cap) a 0 1 (by decide)
    (putNat n) (fields.flatMap putFrame) fields.length at₁ fits (by simpa using cur)
  have fieldFit : fields.length < cap := size ▸ (b 1).isLt
  change ((b 1).val / (2%cap))%cap = _
  rw [size, Nat.mod_eq_of_lt large,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt fieldFit),
    show fields.length = 2*ss.length from chainFields_length ss]
  omega

private def prefixCountCode : Code 3 :=
  .seq (unary 0 1) (.seq (.set 2 (.reg 0))
    (.seq (.repeat .position (unary 0 1))
      (.set 0 (.arith .sub (.arith .sub (.reg 0) (.reg 2)) .position))))

@[no_expose] def unaryPrefixSum : Query := .counter ⟨2,1,prefixCountCode⟩

private theorem unaryFields_length (xs : List ℕ) :
    (xs.flatMap putNat).length = xs.sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [putNat,ih]; omega

/-- Replay just the requested prefix of a unary table. The position is
the record number, rather than a byte offset in the table. -/
theorem unaryPrefixSum_eval (xs : List ℕ) (r : ℕ) (hr : r ≤ xs.length) :
    unaryPrefixSum.eval (Input.ofList (putList putNat xs)) r = (xs.take r).sum := by
  let input := Input.ofList (putList putNat xs)
  let cap := (input.length+2)^2
  have fits : input.length < cap := by dsimp [cap]; nlinarith
  have large : 1 < cap := by dsimp [cap]; nlinarith
  let positive : 0 < cap := by omega
  let init : Fin 3 → Fin cap := fun _ => ⟨0,positive⟩
  let a := (unary 0 1).run positive input r init
  let b := Function.update a 2 (a 0)
  let pre := xs.take r
  let post := xs.drop r
  let header := putNat xs.length
  have hcap : r < cap := by
    have length : xs.length ≤ input.length := by simp [input,Input.ofList,putList,putNat]
    omega
  have head : input = Input.ofList ([]++header++xs.flatMap putNat) := rfl
  obtain ⟨cur,_,_⟩ := unary_correct input r large init 0 1 (by decide) [] (xs.flatMap putNat)
    xs.length head fits rfl
  have cursor : (a 0).val = header.length := by simpa [header] using cur
  have tape : input = Input.ofList (header++pre.flatMap putNat++post.flatMap putNat) := by
    rw [List.append_assoc, show pre.flatMap putNat ++ post.flatMap putNat = xs.flatMap putNat by
      rw [← List.flatMap_append, List.take_append_drop]]
    change input = Input.ofList (header ++ xs.flatMap putNat)
    rfl
  have bc : (b 0).val = header.length := by
    dsimp only [b]
    rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), cursor]
  have saved : (b 2).val = header.length := by simp only [b,Function.update_self,cursor]
  obtain ⟨atEnd,keep⟩ := repeat_correct input r positive (unary 0 1) 0 (· = 2) putNat
    (fun x front tail s framed start => by
      obtain ⟨i,_,fixed⟩ := unary_correct input r large s 0 1 (by decide) front tail x framed fits start
      exact ⟨i,fun j hj => by subst j; exact fixed 2 (by decide) (by decide)⟩)
    pre header (post.flatMap putNat) b tape bc
  have count : pre.length = r := by simp [pre, Nat.min_eq_left hr]
  rw [count] at atEnd keep
  let c := ((unary 0 1 : Code 3).run positive input r)^[r] b
  have endCursor : (c 0).val = header.length+(pre.flatMap putNat).length := atEnd
  have stillSaved : (c 2).val = header.length := by rw [show c 2 = b 2 from keep 2 rfl, saved]
  let cursorAt (j : ℕ) := (((unary 0 1 : Code 3).run positive input r)^[j]) b
  change (((((cursorAt (r%cap)) 0).val - ((cursorAt (r%cap)) 2).val)%cap) - (r%cap))%cap = _
  rw [Nat.mod_eq_of_lt hcap]
  change (((c 0).val-(c 2).val)%cap-r)%cap = _
  rw [Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (c 0).isLt),
    Nat.mod_eq_of_lt (((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans_lt (c 0).isLt),
    endCursor, stillSaved, unaryFields_length, count]
  change _ = pre.sum
  omega

private def tickMeasureAt (clocks : Bool) (k : ℕ) : Query :=
  if clocks then indexedTickDepth k else .arithAt .sub
    (indexedTickWidth k) (.reindex logicalWidthQuery (smallQuery 0))

private theorem tickMeasureAt_eval {n : ℕ} (ss : List (Step (Fin n))) (clocks : Bool) (r : ℕ)
    (h : r < ((chainTape ss).length+2)^indexedTickCount.outputDegree) (hr : r < ss.length)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (tickMeasureAt clocks indexedTickCount.outputDegree).eval (chainTape ss) r =
      stepMeasure clocks ss[r] := by
  obtain ⟨width,depth⟩ := indexedTickHeader_eval indexedTickCount.outputDegree n ss r h ss[r]
    (List.getElem?_eq_getElem hr) (valid _ (List.getElem_mem hr))
  cases clocks
  · have logical : logicalWidthQuery.eval (chainTape ss) 0 = n := logicalWidthQuery_eval n _
    change (indexedTickWidth indexedTickCount.outputDegree).eval (chainTape ss) r -
      logicalWidthQuery.eval (chainTape ss) ((smallQuery 0).eval (chainTape ss) r) = _
    rw [width,smallQuery_eval, logical]
    simp [stepMeasure]
  · exact depth

@[no_expose] def tickMetadataStream (clocks : Bool) : Transducer :=
  indexedRecordList indexedTickCount
    (indexedUnaryValue indexedTickCount.outputDegree (tickMeasureAt clocks indexedTickCount.outputDegree))

theorem tickMetadataStream_output {n : ℕ} (ss : List (Step (Fin n))) (clocks : Bool)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (tickMetadataStream clocks).output (chainTape ss) =
      Input.ofList (putList putNat (ss.map (stepMeasure clocks))) := by
  let t := chainTape ss
  let k := indexedTickCount.outputDegree
  let q := tickMeasureAt clocks k
  let m := indexedUnaryValue k q
  have count : indexedTickCount.eval t 0 = ss.length := indexedTickCount_eval ss
  have size (r : ℕ) (hr : r < ss.length) : r < (t.length+2)^k := by
    rw [← count] at hr
    exact hr.trans (indexedTickCount.eval_lt _ _)
  have mapEq :
      (List.range ss.length).map (fun r => (indexedOutput k m t r).toList) =
        (ss.map (stepMeasure clocks)).map putNat := by
    apply List.ext_getElem (by simp)
    intro r hr _
    have small : r < ss.length := by simpa using hr
    simp only [List.getElem_map,List.getElem_range]
    rw [show indexedOutput k m t r = Input.ofList (putNat (q.eval t r)) from
      indexedUnaryValue_output k q t r (size r small), Input.toList_ofList]
    exact congrArg putNat (tickMeasureAt_eval ss clocks r (size r small) small valid)
  rw [tickMetadataStream, indexedRecordList_output, indexedTickCount_eval]
  change Input.ofList (putNat ss.length ++ (List.range ss.length).flatMap
    (fun r => (indexedOutput k m t r).toList)) = _
  simp only [putList,List.length_map]
  exact congrArg (fun rest => Input.ofList (putNat ss.length ++ rest)) (congrArg List.flatten mapEq)

/-- Compute cumulative private wires or row count at the requested
tick from the source tape. The argument can also be the tick count to
obtain the complete total. -/
def terminalPrefixQuery (clocks : Bool) : Query :=
  let m := tickMetadataStream clocks
  .pullbackIndexed 0 indexedTickCount.outputDegree unaryPrefixSum m.lengthQuery m.bitQuery

theorem terminalPrefixQuery_eval {n : ℕ} (ss : List (Step (Fin n))) (clocks : Bool) (r : ℕ)
    (hr : r ≤ ss.length)
    (valid : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12) :
    (terminalPrefixQuery clocks).eval (chainTape ss) r =
      ((ss.take r).map (stepMeasure clocks)).sum := by
  let t := chainTape ss
  let k := indexedTickCount.outputDegree
  let m := tickMetadataStream clocks
  have index : r < (t.length+2)^k := hr.trans_lt (indexedTickCount_eval ss ▸
    indexedTickCount.eval_lt t 0)
  have mod : r % (t.length+2)^k = r := Nat.mod_eq_of_lt index
  have div : r / (t.length+2)^k = 0 := Nat.div_eq_of_lt index
  change unaryPrefixSum.eval
    ⟨m.lengthQuery.eval t ((r%(t.length+2)^(0+k))/(t.length+2)^k),
      fun j => (m.bitQuery.eval t
        (Query.requestAddress 0 m.lengthQuery.outputDegree t.length
          ((r%(t.length+2)^(0+k))/(t.length+2)^k) j.val)).testBit 0⟩
    (r%(t.length+2)^k) = _
  have split : (r%(t.length+2)^(0+k))/(t.length+2)^k = 0 := by
    rw [Nat.zero_add, mod, div]
  rw [split,mod]
  simp only [Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  change unaryPrefixSum.eval (m.output t) r = _
  rw [tickMetadataStream_output ss clocks valid,
    unaryPrefixSum_eval _ _ (by simpa using hr), ← List.map_take]

end DepthReduction.Uniform.TerminalSerializedChain
