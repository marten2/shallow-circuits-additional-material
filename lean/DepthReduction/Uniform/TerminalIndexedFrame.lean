module

public import DepthReduction.Uniform.TerminalSerializedChainFrame
public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Variable framed selection on terminal-chain source tapes

The requested field is read from the bounded query position. A single
fixed scanner handles any number of framed fields. Packed addresses
retain the field request independently from the virtual byte offset. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain SerializedScan CounterEmission
  ShorProductCoefficientStream ShorProductExtensionPacking

private def selectPosition : Code 4 :=
  .seq (unary 0 2) (.seq (unary 0 1)
    (.branch (.arith .less .position (.reg 1))
      (.seq (.repeat .position skipFrame) (unary 0 3))
      (.set 3 (.const 0))))

/-- The dynamic scanner follows the same machine path as the scanner
with the requested index built into the code. -/
private theorem selectPosition_run {cap : ℕ} (t : Input) (index : ℕ)
    (positive : 0 < cap) (s : Fin 4 → Fin cap) :
    selectPosition.run positive t index s = (selectFrame index).run positive t index s := by
  rfl

@[no_expose] def indexedFrameLength (k : ℕ) : Query :=
  .counter ⟨3,k+2,.seq selectPosition (.set 0 (.reg 3))⟩

@[no_expose] def indexedFrameStart (k : ℕ) : Query := .counter ⟨3,k+2,selectPosition⟩

theorem indexedFrameMetadata_eval (k n i : ℕ) (fields : List (List Bool))
    (room : i < ((frameTape n fields).length+2)^k) :
    (indexedFrameLength k).eval (frameTape n fields) i = (fields[i]?.getD []).length ∧
    (∀ hi : i < fields.length,
      (indexedFrameStart k).eval (frameTape n fields) i =
        (putNat n ++ putNat fields.length ++ (fields.take i).flatMap putFrame ++
          putNat fields[i].length).length) := by
  let t := frameTape n fields
  let a := (t.length+2)^(k+2+1)
  have hi : i < a := room.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have wide : t.length+2 ≤ a := by
    simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by omega : 1 ≤ k+2+1)
  let positive : 0 < a := by omega
  let s : Fin 4 → Fin a := fun _ => ⟨0,positive⟩
  obtain ⟨len,start⟩ := selectFrame_correct n i fields i (by omega : 1 < a)
    (by omega : t.length < a) hi
  constructor
  · change (Function.update (selectPosition.run positive t i s) 0
      (selectPosition.run positive t i s 3) 0).val = _
    rw [Function.update_self, selectPosition_run]
    exact len
  · intro hj
    change (selectPosition.run positive t i s 0).val = _
    rw [selectPosition_run]
    exact start hj

private def indexedFrameRawBit : Query := .counter ⟨0,1,.set 0 (.bit .position)⟩

/-- Copy a requested field, using the original tape as its read-only
backing store even when the returned value is used as a virtual tape. -/
@[no_expose] def indexedFrame (k : ℕ) : Transducer :=
  let d := (indexedFrameLength k).outputDegree
  let field := packedRequest k d
  let byte := packedOffset k d
  ⟨indexedFrameLength k, .reindex indexedFrameRawBit
    (.arithAt .add (.reindex (indexedFrameStart k) field) byte)⟩

theorem indexedFrame_output (k n i : ℕ) (fields : List (List Bool))
    (room : i < ((frameTape n fields).length+2)^k) :
    indexedOutput k (indexedFrame k) (frameTape n fields) i =
      Input.ofList (fields[i]?.getD []) := by
  let t := frameTape n fields
  let out := Input.ofList (fields[i]?.getD [])
  let d := (indexedFrameLength k).outputDegree
  let actual := indexedOutput k (indexedFrame k) t i
  obtain ⟨metaLen,metaStart⟩ := indexedFrameMetadata_eval k n i fields room
  have len : actual.length = out.length := by
    change (indexedFrameLength k).eval t (i%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt room]
    exact metaLen
  apply Input.eq_of_read len
  intro pos
  by_cases within : pos < out.length
  · have inside : pos < actual.length := len ▸ within
    have inFields : i < fields.length := by
      by_contra miss
      simp [out,Input.ofList,List.getElem?_eq_none (Nat.le_of_not_gt miss)] at within
    let front := putNat n ++ putNat fields.length ++ (fields.take i).flatMap putFrame ++
      putNat fields[i].length
    have tape : t = Input.ofList (front ++ fields[i] ++ ((fields.drop (i+1)).flatMap putFrame)) := by
      have decomp := List.take_append_drop i fields
      rw [List.drop_eq_getElem_cons inFields] at decomp
      have payload : fields.flatMap putFrame = (fields.take i).flatMap putFrame ++
          putFrame fields[i] ++ (fields.drop (i+1)).flatMap putFrame := by
        conv_lhs => rw [← decomp]
        simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
      simp only [t,frameTape,putList,payload,putFrame,front,List.append_assoc]
    have o : out = Input.ofList fields[i] := by simp [out,List.getElem?_eq_getElem inFields]
    have range : front.length+pos < t.length := by
      rw [tape]
      rw [o] at within
      simp only [Input.ofList,List.length_append] at within ⊢
      omega
    have posFit : pos < (t.length+2)^d := by
      apply within.trans
      change (fields[i]?.getD []).length < (t.length+2)^d
      rw [← metaLen]
      exact (indexedFrameLength k).eval_lt t i
    obtain ⟨request,offset⟩ := packedSplit_eval k d t i pos room posFit
    have hit : t.read (front.length+pos) = out.read pos := by
      rw [tape,o]
      have h : (Input.ofList ((front++fields[i]) ++ (fields.drop (i+1)).flatMap putFrame)).read (front.length+pos) =
          (Input.ofList (front++fields[i])).read (front.length+pos) :=
        read_append_left _ _ _ (by rw [o] at within; simp only [Input.ofList,List.length_append] at within ⊢; omega)
      rw [h,read_append_span _ _ _ (by omega) (by rw [o] at within; simpa [Input.ofList] using within),
        Nat.add_sub_cancel_left]
    rw [Input.read, dite_eq_left inside]
    change (indexedFrameRawBit.eval t
      ((indexedFrameStart k).eval t ((packedRequest k d).eval t
        (Query.requestAddress k d t.length i pos)) +
        (packedOffset k d).eval t (Query.requestAddress k d t.length i pos))).testBit 0 = _
    have room' : i < (t.length+2)^k := room
    rw [show Query.requestAddress k d t.length i pos = addressOf t d i pos by
      simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt room'], request, offset, metaStart inFields]
    have large : 1 < (t.length+2)^2 := by nlinarith
    have fit : front.length+pos < (t.length+2)^2 := by nlinarith
    change (((t.read ((front.length+pos)%(t.length+2)^2)).toNat) %
      (t.length+2)^2).testBit 0 = _
    rw [Nat.mod_eq_of_lt fit, hit]
    cases out.read pos <;> simp [Nat.mod_eq_of_lt large]
  · have outside : ¬ pos < actual.length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right within]

end DepthReduction.Uniform.TerminalSerializedChain
