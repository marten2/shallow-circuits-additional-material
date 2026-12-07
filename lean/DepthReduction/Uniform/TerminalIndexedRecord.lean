module

public import DepthReduction.Uniform.TerminalIndexedChain
public import DepthReduction.Uniform.TerminalNamedCutSelect

/-! # Indexed selection of self-delimiting records

Select ranked banks and cut terms using the existing scanners. A
single runtime cursor walk computes start and end, and the selected
tape's bit queries read the corresponding original bytes. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open CircuitCode SerializedScan CounterEmission TerminalNameFlatten TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

private def selectWindow (body : Code 12) : Code 12 :=
  .seq (unary 0 1)
    (.branch (.arith .less .position (.reg 1))
      (.seq (.repeat .position body) (.seq (.set 8 (.reg 0)) body))
      (.set 8 (.reg 0)))

private def windowStart (k : ℕ) (body : Code 12) : Query :=
  .counter ⟨11,k+2,.seq (selectWindow body) (.set 0 (.reg 8))⟩

private def windowLength (k : ℕ) (body : Code 12) : Query :=
  .counter ⟨11,k+2,.seq (selectWindow body) (.set 0 (.arith .sub (.reg 0) (.reg 8)))⟩

private theorem window_eval {α : Type} (put : α → List Bool) (body : Code 12)
    (spec : Scans put body) (k i : ℕ) (xs : List α)
    (room : i < ((Input.ofList (putList put xs)).length+2)^k) :
    (windowLength k body).eval (Input.ofList (putList put xs)) i =
      ((xs[i]?.map put).getD []).length ∧
    (∀ hi : i < xs.length, (windowStart k body).eval (Input.ofList (putList put xs)) i =
      (putNat xs.length ++ (xs.take i).flatMap put).length) := by
  let t := Input.ofList (putList put xs)
  let a := (t.length+2)^(k+2+1)
  have wide : t.length+2 ≤ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (show 0 < t.length+2 by omega) (by omega : 1 ≤ k+2+1)
  have index : i < a := room.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have large : 1 < a := by omega
  have fit : t.length < a := by omega
  let hp : 0 < a := by omega
  let s : Fin 12 → Fin a := fun _ => ⟨0,hp⟩
  let b := (unary 0 1).run hp t i s
  let header := putNat xs.length
  let pre := xs.take i
  let rest := xs.drop (i+1)
  have htape : t = Input.ofList ([]++header++xs.flatMap put) := rfl
  obtain ⟨readHead,size,_⟩ := unary_correct t i large s 0 1 (by decide) []
    (xs.flatMap put) xs.length htape fit rfl
  have bStart : (b 0).val = header.length := by simpa [header] using readHead
  have bSize : (b 1).val = xs.length := size
  let c := ((body.run hp t i)^[i]) b
  let marked := Function.update c 8 (c 0)
  let v := (selectWindow body).run hp t i s
  have atTest : ((Expr.arith .less .position (.reg 1)).eval hp t i b).val =
      if i < xs.length then 1 else 0 := by
    simp [Expr.eval, Arith.eval, Nat.mod_eq_of_lt index,bSize]
    split <;> simp [Nat.mod_eq_of_lt large]
  have run : v = if i < xs.length then body.run hp t i marked else Function.update b 8 (b 0) := by
    change (if ((Expr.arith .less .position (.reg 1)).eval hp t i b).val = 0 then
      Function.update b 8 (b 0) else body.run hp t i (Function.update
        (((body.run hp t i)^[i%a]) b) 8 (((body.run hp t i)^[i%a]) b 0))) = _
    rw [atTest, Nat.mod_eq_of_lt index]
    split <;> simp [marked,c]
  change ((v 0).val-(v 8).val)%a = _ ∧ _
  have atStart (hi : i < xs.length) (h : (v 8).val = (header++pre.flatMap put).length) :
      (windowStart k body).eval t i = (header++pre.flatMap put).length := by
    change (Function.update v 0 (v 8) 0).val = _
    simpa only [Function.update_self] using h
  rw [Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (v 0).isLt)]
  by_cases hi : i < xs.length
  · let row := xs[i]
    let before := header++pre.flatMap put
    have split : xs = pre ++ row :: rest := by
      have h := List.take_append_drop i xs
      rw [List.drop_eq_getElem_cons hi] at h
      exact h.symm
    have payload : xs.flatMap put = pre.flatMap put ++ (put row ++ rest.flatMap put) := by
      conv_lhs => rw [split]
      simp only [List.flatMap_append,List.flatMap_cons]
    have tape : t = Input.ofList (header++pre.flatMap put++(put row++rest.flatMap put)) := by
      rw [List.append_assoc,← payload]
      rfl
    have cursor : (c 0).val = before.length := by
      have count : pre.length = i := by simp [pre,Nat.min_eq_left hi.le]
      have a := (repeat_correct t i hp body 0 (fun _ => False) put
        (fun row pre post a h start => ⟨(spec t i large a pre post row h fit start).1,
          fun _ no => no.elim⟩) pre header (put row++rest.flatMap put) b tape bStart).1
      rw [count] at a
      simpa [before] using a
    have mc : (marked 0).val = before.length := by
      change (Function.update c 8 (c 0) 0).val = _
      rwa [Function.update_of_ne (by decide : (0:Fin 12) ≠ 8)]
    have ⟨endCursor, keep⟩ := spec t i large marked before (rest.flatMap put) row
      (by simpa only [before,List.append_assoc] using tape) fit mc
    have start : (v 8).val = before.length := by
      rw [run,ite_eq_left hi,keep 8 (by decide)]
      simpa only [marked,Function.update_self] using cursor
    refine ⟨?_,fun h => atStart h start⟩
    rw [start,run,ite_eq_left hi,endCursor,List.getElem?_eq_getElem hi]
    simp [row]
  · have missing : xs[i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨?_,fun inRange => (hi inRange).elim⟩
    rw [run,ite_eq_right hi,Function.update_of_ne (by decide : (0:Fin 12) ≠ 8),
      Function.update_self,missing]
    simp

private def recordRawBit : Query := .counter ⟨0,1,.set 0 (.bit .position)⟩

@[no_expose] def indexedRecord (k : ℕ) (body : Code 12) : Transducer :=
  let length := windowLength k body
  let req := packedRequest k length.outputDegree
  let byte := packedOffset k length.outputDegree
  ⟨length, .reindex recordRawBit (.arithAt .add (.reindex (windowStart k body) req) byte)⟩

theorem indexedRecord_output {α : Type} (put : α → List Bool) (body : Code 12)
    (spec : Scans put body) (k : ℕ) (xs : List α) (i : ℕ)
    (room : i < ((Input.ofList (putList put xs)).length+2)^k) :
    indexedOutput k (indexedRecord k body) (Input.ofList (putList put xs)) i =
      Input.ofList ((xs[i]?.map put).getD []) := by
  let t := Input.ofList (putList put xs)
  let out := Input.ofList ((xs[i]?.map put).getD [])
  let d := (windowLength k body).outputDegree
  let actual := indexedOutput k (indexedRecord k body) t i
  have ok : i < (t.length+2)^k := room
  obtain ⟨metaLen,metaStart⟩ := window_eval put body spec k i xs room
  have len : actual.length = out.length := by
    change (windowLength k body).eval t (i%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt ok]
    exact metaLen
  apply Input.eq_of_read len
  intro pos
  by_cases within : pos < out.length
  · have inside : pos < actual.length := len ▸ within
    have inFields : i < xs.length := by
      by_contra miss
      simp [out,Input.ofList,List.getElem?_eq_none (Nat.le_of_not_gt miss)] at within
    let front := putNat xs.length++(xs.take i).flatMap put
    let bytes := put xs[i]
    let rest := (xs.drop (i+1)).flatMap put
    have tape : t = Input.ofList (front++bytes++rest) := by
      have decomp := List.take_append_drop i xs
      rw [List.drop_eq_getElem_cons inFields] at decomp
      have payload : xs.flatMap put = (xs.take i).flatMap put ++ bytes ++ rest := by
        conv_lhs => rw [← decomp]
        simp only [List.flatMap_append,List.flatMap_cons,bytes,rest,List.append_assoc]
      simp only [t,putList,payload,front,List.append_assoc]
    have o : out = Input.ofList bytes := by simp [out,bytes,List.getElem?_eq_getElem inFields]
    have span : pos < bytes.length := by simpa only [o,Input.ofList] using within
    have range : front.length+pos < t.length := by rw [tape]; simp [Input.ofList]; omega
    have posFit : pos < (t.length+2)^d := by
      have bound := (windowLength k body).eval_lt t i
      rw [metaLen] at bound
      exact within.trans bound
    obtain ⟨request,offset⟩ := packedSplit_eval k d t i pos ok posFit
    have hit : t.read (front.length+pos) = out.read pos := by
      rw [tape,o,read_append_left _ _ _ (by simp; omega),
        read_append_span _ _ _ (by omega) (by omega),Nat.add_sub_cancel_left]
    rw [Input.read,dite_eq_left inside]
    change (recordRawBit.eval t ((windowStart k body).eval t
      ((packedRequest k d).eval t (Query.requestAddress k d t.length i pos)) +
      (packedOffset k d).eval t (Query.requestAddress k d t.length i pos))).testBit 0 = _
    rw [show Query.requestAddress k d t.length i pos = addressOf t d i pos by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt ok], request,offset,metaStart inFields]
    have large : 1 < (t.length+2)^2 := by nlinarith
    have fit : front.length+pos < (t.length+2)^2 := by nlinarith
    change (((t.read ((front.length+pos)%(t.length+2)^2)).toNat) %
      (t.length+2)^2).testBit 0 = _
    rw [Nat.mod_eq_of_lt fit,hit]
    cases out.read pos <;> simp [Nat.mod_eq_of_lt large]
  · have outside : ¬ pos < actual.length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right within]

end DepthReduction.Uniform.TerminalNamedCut
