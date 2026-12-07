module

public import DepthReduction.Uniform.TerminalSerializedBank

/-! # Locate the raw fields of a serialized terminal chain

The input starts with its logical width. Each following framed field
contains a raw bank tape or a native boundary row. A fixed field query
uses only a cursor and unary counters, and treats a missing trailing
field as empty.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedChain

open Circuit CircuitCode TerminalChain TerminalOriginTape SerializedScan CounterEmission

def putFrame (bs : List Bool) : List Bool := putNat bs.length ++ bs

def frameTape (n : ℕ) (fields : List (List Bool)) : Input :=
  Input.ofList (putNat n ++ putList putFrame fields)

def bankBytes {n : ℕ} (st : Step (Fin n)) : List Bool :=
  putNat n ++ putList putTerm (st.bank.map (List.map Fin.val))

def boundaryBytes {n : ℕ} (st : Step (Fin n)) : List Bool :=
  putList putGate (st.boundary.gates.map GateCode.encode)

/-- One bank tape and the following logical boundary row for each tick. -/
def chainFields {n : ℕ} (ss : List (Step (Fin n))) : List (List Bool) :=
  ss.flatMap (fun st => [bankBytes st,boundaryBytes st])

def chainTape {n : ℕ} (ss : List (Step (Fin n))) : Input :=
  frameTape n (chainFields ss)

def skipFrame : Code 4 := .seq (unary 0 3) (.set 0 (.arith .add (.reg 0) (.reg 3)))

theorem skipFrame_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (large : 1 < cap) (s : Fin 4 → Fin cap) (pre field post : List Bool)
    (tape : input = Input.ofList (pre++putFrame field++post)) (fits : input.length < cap)
    (start : (s 0).val = pre.length) :
    ((skipFrame.run (by omega : 0 < cap) input pos s) 0).val = pre.length+(putFrame field).length := by
  let positive : 0 < cap := by omega
  let a := (unary 0 3).run positive input pos s
  have head : input = Input.ofList (pre++putNat field.length++(field++post)) := by
    simpa only [putFrame,List.append_assoc] using tape
  obtain ⟨cur,len,_⟩ := unary_correct input pos large s 0 3 (by decide) pre
    (field++post) field.length head fits start
  have cA : (a 0).val = pre.length+(putNat field.length).length := cur
  have lA : (a 3).val = field.length := len
  have dest : pre.length+(putFrame field).length < cap := by
    rw [tape] at fits
    simp only [Input.ofList,List.length_append] at fits
    omega
  change ((a 0).val+(a 3).val)%cap = _
  rw [cA,lA,show pre.length+(putNat field.length).length+field.length =
    pre.length+(putFrame field).length by simp [putFrame,Nat.add_assoc],Nat.mod_eq_of_lt dest]

def selectFrame (index : ℕ) : Code 4 :=
  .seq (unary 0 2) (.seq (unary 0 1)
    (.branch (.arith .less (.const index) (.reg 1))
      (.seq (.repeat (.const index) skipFrame) (unary 0 3))
      (.set 3 (.const 0))))

/-- Exact start and byte count of a field in a unary-framed sequence.
The reported start for a missing field is arbitrary. -/
theorem selectFrame_correct {cap : ℕ} (n index : ℕ) (fields : List (List Bool)) (pos : ℕ)
    (hcap : 1 < cap) (fits : (frameTape n fields).length < cap) (indexFit : index < cap) :
    let init : Fin 4 → Fin cap := fun _ => ⟨0,by omega⟩
    let s := (selectFrame index).run (by omega : 0 < cap) (frameTape n fields) pos init
    (s 3).val = (fields[index]?.getD []).length ∧
    (∀ hi : index < fields.length,
      (s 0).val = (putNat n ++ putNat fields.length ++
        (fields.take index).flatMap putFrame ++ putNat fields[index].length).length) := by
  let input := frameTape n fields
  let positive : 0 < cap := by omega
  let init : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  let a := (unary 0 2).run positive input pos init
  let b := (unary 0 1).run positive input pos a
  let front := putNat n ++ putNat fields.length
  have tape₁ : input = Input.ofList ([]++putNat n++putList putFrame fields) := by simp [input,frameTape]
  obtain ⟨ac,_,_⟩ := unary_correct input pos hcap init 0 2 (by decide) [] (putList putFrame fields)
    n tape₁ fits rfl
  have tape₂ : input = Input.ofList (putNat n ++ putNat fields.length ++ fields.flatMap putFrame) :=
    by simp [input,frameTape,putList,List.append_assoc]
  obtain ⟨bc,bl,_⟩ := unary_correct input pos hcap a 0 1 (by decide) (putNat n)
    (fields.flatMap putFrame) fields.length tape₂ fits (by simpa using ac)
  have bc' : (b 0).val = front.length := by simpa only [front,List.length_append] using bc
  have bl' : (b 1).val = fields.length := bl
  have test : ((Expr.arith .less (.const index) (.reg 1)).eval positive input pos b).val =
      if index < fields.length then 1 else 0 := by
    change (Arith.eval .less (index%cap) (b 1).val)%cap = _
    rw [Nat.mod_eq_of_lt indexFit,bl']
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt hcap]
  have branch : (selectFrame index).run positive input pos init =
      if index < fields.length then
        (unary 0 3).run positive input pos ((skipFrame.run positive input pos)^[index] b)
      else Function.update b 3 ⟨0,positive⟩ := by
    change (if ((Expr.arith .less (.const index) (.reg 1)).eval positive input pos b).val = 0 then
      Function.update b 3 ⟨0,positive⟩ else
        (unary 0 3).run positive input pos ((skipFrame.run positive input pos)^[(index%cap)] b)) = _
    rw [test,Nat.mod_eq_of_lt indexFit]
    split <;> simp
  change ((selectFrame index).run positive input pos init 3).val = _ ∧ _
  rw [branch]
  by_cases hi : index < fields.length
  · let prev := fields.take index
    let after := fields.drop (index+1)
    let field := fields[index]
    have split : fields = prev ++ field :: after := by
      have h := List.take_append_drop index fields
      rw [List.drop_eq_getElem_cons hi] at h
      exact h.symm
    have tape : input = Input.ofList (front++prev.flatMap putFrame++(putFrame field++after.flatMap putFrame)) := by
      have payload : fields.flatMap putFrame = prev.flatMap putFrame ++
          (putFrame field++after.flatMap putFrame) := by
        conv_lhs => rw [split]
        simp only [List.flatMap_append,List.flatMap_cons]
      rw [tape₂,payload]
      simp only [front,List.append_assoc]
    let u := (skipFrame.run positive input pos)^[index] b
    have uc : (u 0).val = (front++prev.flatMap putFrame).length := by
      have h := repeat_correct input pos positive skipFrame 0 (fun _ => False) putFrame
        (fun row pre post state encoded begins =>
          ⟨skipFrame_correct input pos hcap state pre row post encoded fits begins,fun _ impossible => impossible.elim⟩)
        prev front (putFrame field++after.flatMap putFrame) b tape bc'
      have count : prev.length = index := by simp [prev,Nat.min_eq_left hi.le]
      rw [count] at h
      simpa only [List.length_append] using h.1
    have tail : input = Input.ofList ((front++prev.flatMap putFrame)++putNat field.length ++
        (field++after.flatMap putFrame)) := by
      simpa only [putFrame,List.append_assoc] using tape
    obtain ⟨tc,tl,_⟩ := unary_correct input pos hcap u 0 3 (by decide) (front++prev.flatMap putFrame)
      (field++after.flatMap putFrame) field.length tail fits uc
    simp only [hi,ite_true,List.getElem?_eq_getElem hi,Option.getD_some]
    exact ⟨tl,fun _ => by simpa only [List.length_append,front,prev] using tc⟩
  · simp only [hi,ite_false,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,
      List.length_nil,Function.update_self,true_and]
    exact fun no => False.elim no

def frameLengthQuery (index : ℕ) : Query :=
  .counter ⟨3,2,.seq (selectFrame index) (.set 0 (.reg 3))⟩

def frameBitQuery (index : ℕ) : Query :=
  .counter ⟨3,2,.seq (selectFrame index)
    (.branch (.arith .less .position (.reg 3)) (.set 0 (.bit (.arith .add (.reg 0) .position)))
      (.set 0 (.const 0)))⟩

def frameSerializer (index : ℕ) : Transducer := ⟨frameLengthQuery index,frameBitQuery index⟩

theorem frameSerializer_output (n index : ℕ) (fields : List (List Bool))
    (indexFits : index < ((frameTape n fields).length+2)^3) :
    (frameSerializer index).output (frameTape n fields) = Input.ofList (fields[index]?.getD []) := by
  let input := frameTape n fields
  let out := Input.ofList (fields[index]?.getD [])
  let cap := (input.length+2)^3
  have large : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : input.length < cap := by
    have h : input.length+2 ≤ cap :=
      (by simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ)))
    omega
  let positive : 0 < cap := by omega
  let init : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  let step (pos : ℕ) := (selectFrame index).run positive input pos init
  have len : ((frameSerializer index).output input).length = out.length := by
    have h := (selectFrame_correct n index fields 0 large fits indexFits).1
    change (Function.update (step 0) 0 ((step 0) 3) 0).val = _
    rw [Function.update_self]
    exact h
  apply Input.eq_of_read len
  intro pos
  by_cases within : pos < out.length
  · have inside : pos < ((frameSerializer index).output input).length := by rwa [len]
    have hi : index < fields.length := by
      by_contra missing
      simp [out,Input.ofList,List.getElem?_eq_none (Nat.le_of_not_gt missing)] at within
    let front := putNat n ++ putNat fields.length ++ (fields.take index).flatMap putFrame ++
      putNat fields[index].length
    have tape : input = Input.ofList (front ++ fields[index] ++ ((fields.drop (index+1)).flatMap putFrame)) := by
      have decomp := List.take_append_drop index fields
      rw [List.drop_eq_getElem_cons hi] at decomp
      have fieldsEq : fields.flatMap putFrame = (fields.take index).flatMap putFrame ++
          putFrame fields[index] ++ (fields.drop (index+1)).flatMap putFrame := by
        conv_lhs => rw [← decomp]
        simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
      simp only [input,frameTape,putList,fieldsEq,putFrame,front,List.append_assoc]
    have o : out = Input.ofList fields[index] := by simp [out,List.getElem?_eq_getElem hi]
    have range : front.length+pos < input.length := by
      rw [tape]
      rw [o] at within
      simp only [Input.ofList,List.length_append] at within ⊢
      omega
    have posFit : pos < cap := by omega
    obtain ⟨fieldLen,start⟩ := selectFrame_correct n index fields pos large fits indexFits
    have f : ((step pos) 3).val = out.length := fieldLen
    have c : ((step pos) 0).val = front.length := start hi
    have test : ((Expr.arith .less .position (.reg 3)).eval positive input pos (step pos)).val = 1 := by
      simp [Expr.eval,Arith.eval,Nat.mod_eq_of_lt posFit,f,within,Nat.mod_eq_of_lt large]
    have hit : input.read (front.length+pos) = out.read pos := by
      rw [tape,o]
      have h : (Input.ofList ((front++fields[index]) ++ (fields.drop (index+1)).flatMap putFrame)).read (front.length+pos) =
          (Input.ofList (front++fields[index])).read (front.length+pos) :=
        read_append_left _ _ _ (by rw [o] at within; simp only [Input.ofList,List.length_append] at within ⊢; omega)
      rw [h,read_append_span _ _ _ (by omega) (by rw [o] at within; simpa [Input.ofList] using within),
        Nat.add_sub_cancel_left]
    simp only [Input.read,dite_eq_left inside]
    change ((frameBitQuery index).eval input pos).testBit 0 = out.read pos
    simp only [frameBitQuery,Query.eval,CounterMachine.eval,Code.run]
    change ((if ((Expr.arith .less .position (.reg 3)).eval positive input pos (step pos)).val = 0 then
        Function.update (step pos) 0 ⟨0,positive⟩
      else Function.update (step pos) 0 ((Expr.bit (.arith .add (.reg 0) .position)).eval positive input pos (step pos))) 0).val.testBit 0 = _
    simp only [test,Nat.one_ne_zero,ite_false,Function.update_self]
    simp only [Expr.eval,Arith.eval,c,Nat.mod_eq_of_lt posFit,Nat.mod_eq_of_lt (range.trans fits),hit]
    cases out.read pos <;> simp [Nat.mod_eq_of_lt large]
  · have outside : ¬ pos < ((frameSerializer index).output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right within]

theorem chainFields_bank {n : ℕ} (ss : List (Step (Fin n))) (j : ℕ) :
    (chainFields ss)[2*j]? = (ss[j]?).map bankBytes := by
  induction ss generalizing j with
  | nil => cases j <;> rfl
  | cons st ss ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (bankBytes st :: boundaryBytes st :: chainFields ss)[2*(j+1)]? =
        (ss[j]?).map bankBytes
      rw [Nat.mul_succ]
      exact ih j

theorem chainFields_boundary {n : ℕ} (ss : List (Step (Fin n))) (j : ℕ) :
    (chainFields ss)[2*j+1]? = (ss[j]?).map boundaryBytes := by
  induction ss generalizing j with
  | nil => cases j <;> rfl
  | cons st ss ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (bankBytes st :: boundaryBytes st :: chainFields ss)[2*(j+1)+1]? =
        (ss[j]?).map boundaryBytes
      rw [Nat.mul_succ,Nat.add_assoc]
      exact ih j

theorem chainTape_minSize {n : ℕ} (ss : List (Step (Fin n))) : 2 ≤ (chainTape ss).length := by
  simp [chainTape,frameTape,Input.ofList,putList,putNat]
  omega

theorem chainTape_indexFits {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4) :
    2*j.val+1 < ((chainTape ss).length+2)^3 := by
  have h := chainTape_minSize ss
  have w := j.isLt
  have cap : 4^3 ≤ ((chainTape ss).length+2)^3 := Nat.pow_le_pow_left (by omega) _
  omega

theorem selectBank_output {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4) :
    (frameSerializer (2*j.val)).output (chainTape ss) =
      Input.ofList (((ss[j.val]?).map bankBytes).getD []) := by
  rw [chainTape,frameSerializer_output _ _ _ ((Nat.lt_succ_self _).trans (chainTape_indexFits ss j)),
    chainFields_bank]

theorem selectBoundary_output {n : ℕ} (ss : List (Step (Fin n))) (j : Fin 4) :
    (frameSerializer (2*j.val+1)).output (chainTape ss) =
      Input.ofList (((ss[j.val]?).map boundaryBytes).getD []) := by
  rw [chainTape,frameSerializer_output _ _ _ (chainTape_indexFits ss j),chainFields_boundary]

end DepthReduction.Uniform.TerminalSerializedChain
