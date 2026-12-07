module

public import DepthReduction.Uniform.TerminalMergeBanksSource
public import DepthReduction.Uniform.TerminalNamedCutSelect

/-! # Read a nested bank record at a bounded runtime index

The scan records the byte interval of one unary-encoded list element.
Repeated scans use the original tape, so selecting a term or a literal
requires bounded counters and no buffer for the selected bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open CircuitCode SerializedScan CounterEmission TerminalSerializedChain TerminalNamedCut
  TerminalNameFlatten ShorProductCoefficientStream ShorProductExtensionPacking

def seekRecord (walk : Code 12) : Code 12 :=
  .seq (unary 0 1)
    (.branch (.arith .less .position (.reg 1))
      (.seq (.repeat .position walk) (.seq (.set 8 (.reg 0)) walk))
      (.set 0 (.const 0)))

theorem seekRecord_correct {α : Type} {cap : ℕ} (put : α → List Bool)
    (walk : Code 12) (scans : Scans put walk) (xs : List α) (i : ℕ)
    (large : 1 < cap) (t : Input) (bits : t = Input.ofList (putList put xs))
    (room : t.length < cap) (indexFits : i < cap) :
    let hp : 0 < cap := by omega
    let s := (seekRecord walk).run hp t i (fun _ => ⟨0,hp⟩)
    (s 0).val = (s 8).val + ((xs[i]?.map put).getD []).length ∧
      (∀ _hi : i < xs.length, (s 8).val = (putNat xs.length ++ (xs.take i).flatMap put).length) := by
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp t i s
  let test : Expr 12 := .arith .less .position (.reg 1)
  let chosen := (.seq (.repeat .position walk) (.seq (.set 8 (.reg 0)) walk) : Code 12)
  have b : t = Input.ofList ([] ++ putNat xs.length ++ xs.flatMap put) := by
    simpa only [putList,List.nil_append] using bits
  obtain ⟨cursor,count,frame⟩ := unary_correct t i large s 0 1 (by decide) [] (xs.flatMap put)
    xs.length b room rfl
  have check : (test.eval hp t i u).val = if i < xs.length then 1 else 0 := by
    change (Arith.eval .less (i%cap) (u 1).val)%cap = _
    have countU : (u 1).val = xs.length := count
    simp only [Nat.mod_eq_of_lt indexFits,countU,Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt large]
  have checkEq : (seekRecord walk).run hp t i s =
      if i < xs.length then chosen.run hp t i u else Function.update u 0 ⟨0,hp⟩ := by
    change (if (test.eval hp t i u).val = 0 then
      Function.update u 0 ⟨0%cap,Nat.mod_lt _ hp⟩ else chosen.run hp t i u) = _
    rw [check]
    split <;> simp
  change ((seekRecord walk).run hp t i s 0).val =
    ((seekRecord walk).run hp t i s 8).val + ((xs[i]?.map put).getD []).length ∧ _
  rw [checkEq]
  by_cases inRange : i < xs.length
  · let pre := xs.take i
    let after := xs.drop (i+1)
    let front := putNat xs.length ++ pre.flatMap put
    let v := (walk.run hp t i)^[i] u
    let w := Function.update v 8 (v 0)
    have rows : xs = pre ++ xs[i] :: after := by
      have h := (List.take_append_drop i xs).symm
      rwa [List.drop_eq_getElem_cons inRange] at h
    have layer : t = Input.ofList (putNat xs.length++pre.flatMap put++(put xs[i]++after.flatMap put)) := by
      have h : xs.flatMap put = pre.flatMap put++(put xs[i]++after.flatMap put) := by
        conv_lhs => rw [rows]
        rw [List.flatMap_append,List.flatMap_cons]
      simp only [bits,putList,h,List.append_assoc]
    have loop := repeat_correct t i hp walk 0 ScanFrame put
      (fun a b e st tp cur => scans t i large st b e a tp room cur)
      pre (putNat xs.length) (put xs[i]++after.flatMap put) u layer (by simpa using cursor)
    have lenPre : pre.length = i := by simp [pre,Nat.min_eq_left inRange.le]
    have start : (v 0).val = front.length := by
      simpa only [v,lenPre,front,List.length_append] using loop.1
    have first := scans t i large w front (after.flatMap put) xs[i]
      (by simpa only [front,List.append_assoc] using layer) room (by simpa [w] using start)
    have out : chosen.run hp t i u = walk.run hp t i w := by
      simp only [chosen,Code.run,Expr.eval,Nat.mod_eq_of_lt indexFits,v,w]
    rw [ite_eq_left inRange,out]
    have saved : (walk.run hp t i w 8).val = front.length := by
      rw [first.2 8 (by decide)]
      simpa only [w,Function.update_self] using start
    simp only [saved,first.1,List.getElem?_eq_getElem inRange,Option.map_some,Option.getD_some]
    exact ⟨True.intro,fun _ => rfl⟩
  · rw [ite_eq_right inRange,List.getElem?_eq_none (Nat.le_of_not_gt inRange)]
    simp only [Option.map_none,Option.getD_none,List.length_nil,Nat.add_zero,Function.update_self]
    have h : (u 8).val = 0 := congrArg Fin.val (frame 8 (by decide) (by decide))
    constructor
    · simpa using h.symm
    · exact fun h => (inRange h).elim

@[no_expose] def recordStart (k : ℕ) (walk : Code 12) : Query :=
  .counter ⟨11,k+2,.seq (seekRecord walk) (.set 0 (.reg 8))⟩

@[no_expose] def recordSize (k : ℕ) (walk : Code 12) : Query :=
  .counter ⟨11,k+2,.seq (seekRecord walk) (.set 0 (.arith .sub (.reg 0) (.reg 8)))⟩

theorem recordMetadata_eval {α : Type} (put : α → List Bool) (walk : Code 12)
    (scans : Scans put walk) (xs : List α) (k i : ℕ) (t : Input)
    (bits : t = Input.ofList (putList put xs)) (fits : i < (t.length+2)^k) :
    (recordSize k walk).eval t i = ((xs[i]?.map put).getD []).length ∧
      (∀ _hi : i < xs.length, (recordStart k walk).eval t i =
        (putNat xs.length ++ (xs.take i).flatMap put).length) := by
  let cap := (t.length+2)^(k+2+1)
  have hcap : t.length+2 ≤ cap := by
    simpa using (Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (show 1 ≤ k+2+1 by omega))
  have hi : i < cap := fits.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  let hp : 0 < cap := by omega
  let s := (seekRecord walk).run hp t i (fun _ => ⟨0,hp⟩)
  obtain ⟨pos,atStart⟩ := seekRecord_correct put walk scans xs i (show 1 < cap by omega) t bits
    (by omega : t.length < cap) hi
  have diff : (s 0).val-(s 8).val < cap := (Nat.sub_le ..).trans_lt (s 0).isLt
  constructor
  · change ((s 0).val-(s 8).val)%cap = _
    rw [Nat.mod_eq_of_lt diff]
    change (s 0).val = (s 8).val + ((xs[i]?.map put).getD []).length at pos
    omega
  · exact atStart


private def rawBit : Query := .counter ⟨0,1,.set 0 (.bit .position)⟩

@[no_expose] def indexedRecord (k : ℕ) (walk : Code 12) : Transducer :=
  let len := recordSize k walk
  let i := packedRequest k len.outputDegree
  let j := packedOffset k len.outputDegree
  ⟨len,.reindex rawBit (.arithAt .add (.reindex (recordStart k walk) i) j)⟩

theorem indexedRecord_output {α : Type} (put : α → List Bool) (walk : Code 12)
    (scans : Scans put walk) (xs : List α) (k i : ℕ) (t : Input)
    (bits : t = Input.ofList (putList put xs)) (fits : i < (t.length+2)^k) :
    indexedOutput k (indexedRecord k walk) t i = Input.ofList ((xs[i]?.map put).getD []) := by
  let len := recordSize k walk
  let out := Input.ofList ((xs[i]?.map put).getD [])
  let actual := indexedOutput k (indexedRecord k walk) t i
  obtain ⟨size,begin⟩ := recordMetadata_eval put walk scans xs k i t bits fits
  have sizeEq : actual.length = out.length := by
    change len.eval t (i%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt fits]
    exact size
  apply Input.eq_of_read sizeEq
  intro j
  by_cases within : j < out.length
  · have inside : j < actual.length := sizeEq ▸ within
    have isPresent : i < xs.length := by
      by_contra h
      simp [out,Input.ofList,List.getElem?_eq_none (Nat.le_of_not_gt h)] at within
    let pre := putNat xs.length ++ (xs.take i).flatMap put
    let a := xs[i]
    have outEq : out = Input.ofList (put a) := by simp [a,out,List.getElem?_eq_getElem isPresent]
    have tEq : t = Input.ofList (pre ++ put a ++ ((xs.drop (i+1)).flatMap put)) := by
      have xsEq : xs = xs.take i ++ a :: xs.drop (i+1) := by
        have h := (List.take_append_drop i xs).symm
        rwa [List.drop_eq_getElem_cons isPresent] at h
      have body : xs.flatMap put = (xs.take i).flatMap put ++ (put a ++ (xs.drop (i+1)).flatMap put) := by
        conv_lhs => rw [xsEq]
        rw [List.flatMap_append,List.flatMap_cons]
      simp only [bits,putList,body,pre,List.append_assoc]
    have iWithin : j < (put a).length := by simpa only [outEq,Input.ofList] using within
    have cut : pre.length+j < t.length := by
      rw [tEq]
      simp only [Input.ofList,List.length_append]
      omega
    have jFit : j < (t.length+2)^len.outputDegree := by
      apply within.trans
      change ((xs[i]?.map put).getD []).length < _
      rw [← size]
      exact len.eval_lt t i
    obtain ⟨req,off⟩ := packedSplit_eval k len.outputDegree t i j fits jFit
    have read : t.read (pre.length+j) = out.read j := by
      rw [tEq,outEq,read_append_left _ _ _ (by simp only [List.length_append]; omega),
        read_append_span _ _ _ (by omega) (by omega : pre.length+j < pre.length+(put a).length),Nat.add_sub_cancel_left]
    rw [Input.read,dite_eq_left inside]
    change (rawBit.eval t ((recordStart k walk).eval t ((packedRequest k len.outputDegree).eval t
      (Query.requestAddress k len.outputDegree t.length i j)) +
      (packedOffset k len.outputDegree).eval t (Query.requestAddress k len.outputDegree t.length i j))).testBit 0 = _
    rw [show Query.requestAddress k len.outputDegree t.length i j = addressOf t len.outputDegree i j by
      simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fits],req,off,begin isPresent]
    have wide : t.length+2 ≤ (t.length+2)^2 := by
      simpa using (Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (2:ℕ)))
    have cap : 1 < (t.length+2)^2 := by omega
    change ((t.read ((pre.length+j)%(t.length+2)^2)).toNat%(t.length+2)^2).testBit 0 = _
    rw [Nat.mod_eq_of_lt (by omega : pre.length+j < (t.length+2)^2),read]
    cases out.read j <;> simp [Nat.mod_eq_of_lt cap]
  · rw [Input.read,dite_eq_right (by rwa [sizeEq]),Input.read,dite_eq_right within]

def indexedBank (k : ℕ) : Transducer := indexedRecord k walkBank

theorem indexedBank_output (k i : ℕ) (banks : NamedBanks)
    (fits : i < ((nestedNameTape banks).length+2)^k) :
    indexedOutput k (indexedBank k) (nestedNameTape banks) i =
      Input.ofList ((banks[i]?.map putBank).getD []) :=
  indexedRecord_output putBank walkBank walkBank_scans banks k i _ rfl fits

def indexedTerm (k : ℕ) : Transducer := indexedRecord k TerminalNamedCut.walkTerm

theorem indexedTerm_output (k i : ℕ) (bank : List (List ℕ))
    (fits : i < ((Input.ofList (putBank bank)).length+2)^k) :
    indexedOutput k (indexedTerm k) (Input.ofList (putBank bank)) i =
      Input.ofList ((bank[i]?.map putTerm).getD []) :=
  indexedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans bank k i _ rfl fits

def indexedLiteral (k : ℕ) : Transducer := indexedRecord k walkLiteral

theorem indexedLiteral_output (k i : ℕ) (term : List ℕ)
    (fits : i < ((Input.ofList (putTerm term)).length+2)^k) :
    indexedOutput k (indexedLiteral k) (Input.ofList (putTerm term)) i =
      Input.ofList ((term[i]?.map putNat).getD []) :=
  indexedRecord_output putNat walkLiteral walkLiteral_scans term k i _ rfl fits

end DepthReduction.Uniform.TerminalMergeBanks
