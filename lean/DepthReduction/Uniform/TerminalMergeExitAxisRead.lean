module

public import DepthReduction.Uniform.TerminalMergeExtractionSelectedRows

/-! # Index controlled-axis records in the exact selected extraction stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode SerializedScan TerminalNamedCut TerminalSeedSerialize Manuscript Merge Paper.Composition
  ExtractionClifford TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeBanks TerminalMergeSchedule

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- The selected frame's native grammar encodes one controlled axis as a
single CNOT for X or target-H, CNOT, target-H for Z. -/
structure ExitAxisCode where
  x : Bool
  control : ℕ
  target : ℕ

def ExitAxisCode.bits (a : ExitAxisCode) : List Bool :=
  (extractionAxisClocks a.x a.control a.target).flatMap (putList putGate)

inductive ExitAxisField where
  | opcode
  | control
  | target

def ExitAxisCode.opcodeValue (a : ExitAxisCode) : ℕ := if a.x then 3 else 0

def ExitAxisField.value (f : ExitAxisField) (a : ExitAxisCode) : ℕ :=
  match f with
  | .opcode => a.opcodeValue
  | .control => a.control
  | .target => a.target

def ExitAxisField.register : ExitAxisField → Fin 5
  | .opcode => 1
  | .control => 2
  | .target => 3

def readAxisFields (fields : List (Fin 5)) : Code 5 :=
  fields.foldr (fun reg tail => .seq (unary 0 reg) tail) .skip

/-- Retain the initial opcode and the two ports from the CNOT. In the Z
branch consume both surrounding Hadamards within the same record. -/
def readExitAxis : Code 5 := .seq (readAxisFields [4,1])
  (.branch (.reg 1) (readAxisFields [2,3]) (readAxisFields [4,4,4,2,3,4,4,4]))

private theorem readAxisFields_correct {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (fields : List (Fin 5 × ℕ)) (valid : ∀ a ∈ fields, a.1 ≠ 0)
    (front rest : List Bool) (s : Fin 5 → Fin cap)
    (tape : input = Input.ofList (front ++ (fields.flatMap (fun x => putNat x.2)) ++ rest))
    (atFront : (s 0).val = front.length) :
    let t := (readAxisFields (fields.map Prod.fst)).run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (fields.flatMap (fun x => putNat x.2)).length ∧
      ∀ reg, reg ≠ 0 → (t reg).val =
        fields.foldl (fun w a => Function.update w a.1 a.2) (fun reg => (s reg).val) reg := by
  induction fields generalizing front s with
  | nil => simp [readAxisFields,Code.run,atFront]
  | cons a fields ih =>
    have no := valid a (List.mem_cons_self ..)
    let u := (unary 0 a.1).run (by omega : 0 < cap) input pos s
    have bytes : input = Input.ofList (front ++ putNat a.2 ++ ((fields.flatMap fun x => putNat x.2) ++ rest)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨cursor,val,keep⟩ := unary_correct input pos large s 0 a.1 no.symm front
      ((fields.flatMap fun x => putNat x.2) ++ rest) a.2 bytes fits atFront
    have next : input = Input.ofList ((front ++ putNat a.2) ++ (fields.flatMap fun x => putNat x.2) ++ rest) := by
      simpa only [List.append_assoc] using bytes
    have start : (u 0).val = (front ++ putNat a.2).length := by simpa only [List.length_append] using cursor
    obtain ⟨reach,result⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq))
      (front ++ putNat a.2) u next start
    have state : ∀ r, r ≠ 0 → (u r).val = Function.update (fun r => (s r).val) a.1 a.2 r := by
      intro r hr
      by_cases this : r = a.1
      · subst r
        simpa only [Function.update_self] using val
      · rw [Function.update_of_ne this,show (u r).val = (s r).val from congrArg Fin.val (keep r hr this)]
    change (((readAxisFields (fields.map Prod.fst)).run _ input pos u) 0).val = _ ∧ _
    refine ⟨by simpa only [List.length_append,List.length_flatMap,List.flatMap_cons,Nat.add_assoc] using reach,?_⟩
    intro reg hr
    change (((readAxisFields (fields.map Prod.fst)).run _ input pos u) reg).val = _
    rw [result reg hr,List.foldl_cons]
    have preserve (l : List (Fin 5 × ℕ)) (f g : Fin 5 → ℕ) (agree : ∀ r, r ≠ 0 → f r = g r) :
        ∀ r, r ≠ 0 → l.foldl (fun w a => Function.update w a.1 a.2) f r =
          l.foldl (fun w a => Function.update w a.1 a.2) g r := by
      induction l generalizing f g with
      | nil => exact agree
      | cons a tail ih =>
        simp only [List.foldl_cons]
        apply ih
        intro r hr
        by_cases hit : r = a.1
        · simp [hit]
        · simp only [Function.update_of_ne hit,agree r hr]
    exact preserve fields _ _ state reg hr

private theorem ExitAxisCode.bits_fields (a : ExitAxisCode) :
    a.bits = (if a.x then [1,3,a.control,a.target]
      else [1,0,a.target,1,3,a.control,a.target,1,0,a.target]).flatMap putNat := by
  cases flag : a.x <;> simp [ExitAxisCode.bits,extractionAxisClocks,putList,putGate,List.append_assoc,flag]

theorem readExitAxis_correct {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fits : input.length < cap) (a : ExitAxisCode) (front rest : List Bool) (s : Fin 5 → Fin cap)
    (tape : input = Input.ofList (front ++ a.bits ++ rest)) (atFront : (s 0).val = front.length) :
    let t := readExitAxis.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + a.bits.length ∧
      ∀ f : ExitAxisField, (t f.register).val = f.value a := by
  have positive : 0 < cap := by omega
  let opcode := a.opcodeValue
  let post : List (Fin 5 × ℕ) := if a.x then [(2,a.control),(3,a.target)]
    else [(4,a.target),(4,1),(4,3),(2,a.control),(3,a.target),(4,1),(4,0),(4,a.target)]
  let first : List (Fin 5 × ℕ) := [(4,1),(1,opcode)]
  let body := (first ++ post).flatMap (fun x => putNat x.2)
  have content : a.bits = body := by
    rw [a.bits_fields]
    cases flag : a.x <;> simp [body,first,post,opcode,ExitAxisCode.opcodeValue,List.append_assoc,flag]
  let u := (readAxisFields (first.map Prod.fst)).run positive input pos s
  have firstTape : input = Input.ofList (front ++ (first.flatMap (fun x => putNat x.2)) ++
      ((post.flatMap (fun x => putNat x.2)) ++ rest)) := by
    simpa only [content,body,List.flatMap_append,List.append_assoc] using tape
  have firstRead := readAxisFields_correct input pos large fits first (by simp [first]) front
    ((post.flatMap (fun x => putNat x.2)) ++ rest) s firstTape atFront
  have uTag : (u 1).val = opcode := by
    simpa only [first,List.foldl_cons,List.foldl_nil,Function.update_self] using firstRead.2 1 (by decide)
  have uCursor : (u 0).val = (front ++ first.flatMap (fun x => putNat x.2)).length := by
    simpa only [List.length_append] using firstRead.1
  have postTape : input = Input.ofList ((front ++ first.flatMap (fun x => putNat x.2)) ++
      post.flatMap (fun x => putNat x.2) ++ rest) := by simpa only [List.append_assoc] using firstTape
  have postValid : ∀ a ∈ post, a.1 ≠ 0 := by
    cases flag : a.x <;> simp [post,flag]
  have after := readAxisFields_correct input pos large fits post postValid
    (front ++ first.flatMap (fun x => putNat x.2)) rest u postTape uCursor
  have select : readExitAxis.run positive input pos s =
      (readAxisFields (post.map Prod.fst)).run positive input pos u := by
    change (if (u 1).val = 0 then (readAxisFields [4,4,4,2,3,4,4,4]).run positive input pos u
      else (readAxisFields [2,3]).run positive input pos u) = _
    rw [uTag]
    cases flag : a.x <;> simp [post,opcode,ExitAxisCode.opcodeValue,flag]
  rw [select]
  refine ⟨?_,?_⟩
  · simpa only [content,body,List.flatMap_append,List.length_append,Nat.add_assoc] using after.1
  · intro f
    rw [after.2 f.register (by cases f <;> decide)]
    cases f <;> cases flag : a.x <;>
      simp [ExitAxisField.register,ExitAxisField.value,post,opcode,ExitAxisCode.opcodeValue,uTag,flag]

/-- The selected axis ordinal, rather than a native row index, is the query
position. Only five counters are used by the scanner. -/
@[no_expose] def exitAxisFieldQuery (f : ExitAxisField) : Query := .counter ⟨4,1,
  .seq (unary 0 4) (.seq (.repeat .position readExitAxis)
    (.seq readExitAxis (.set 0 (.reg f.register))))⟩

theorem exitAxisFieldQuery_eval (f : ExitAxisField) (header : ℕ) (axes : List ExitAxisCode) (i : Fin axes.length) :
    (exitAxisFieldQuery f).eval (Input.ofList (putNat header ++ axes.flatMap ExitAxisCode.bits)) i.val =
      f.value axes[i.val] := by
  let t := Input.ofList (putNat header ++ axes.flatMap ExitAxisCode.bits)
  let cap := (t.length+2)^2
  have large : 1 < cap := (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have fits : t.length < cap := by dsimp [cap]; nlinarith
  let positive : 0 < cap := by omega
  let init : Fin 5 → Fin cap := fun _ => ⟨0,positive⟩
  let u := (unary 0 4).run positive t i.val init
  have initTape : t = Input.ofList ([] ++ putNat header ++ axes.flatMap ExitAxisCode.bits) := by rfl
  have afterHead := (unary_correct t i.val large init 0 4 (by decide) [] _ header initTape fits rfl).1
  let pre := axes.take i.val
  let a := axes[i.val]
  let post := axes.drop (i.val+1)
  have split : pre ++ a :: post = axes := by
    change axes.take i.val ++ axes[i.val] :: axes.drop (i.val+1) = axes
    rw [← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have body : t = Input.ofList (putNat header ++ pre.flatMap ExitAxisCode.bits ++
      (a.bits ++ post.flatMap ExitAxisCode.bits)) := by
    have form := congrArg (List.flatMap ExitAxisCode.bits) split
    simp only [List.flatMap_append,List.flatMap_cons] at form
    change Input.ofList (putNat header ++ axes.flatMap ExitAxisCode.bits) = _
    rw [← form,List.append_assoc]
  have after : (u 0).val = (putNat header).length := by simpa only [List.length_nil,Nat.zero_add] using afterHead
  let v := (readExitAxis.run positive t i.val)^[pre.length] u
  have atAxis : (v 0).val = (putNat header ++ pre.flatMap ExitAxisCode.bits).length := by
    have reach := (repeat_correct t i.val positive readExitAxis 0 (fun _ => False) ExitAxisCode.bits
      (fun a front rest s bytes start =>
        ⟨(readExitAxis_correct t i.val large fits a front rest s bytes start).1,fun _ no => no.elim⟩)
      pre (putNat header) (a.bits ++ post.flatMap ExitAxisCode.bits) u body after).1
    simpa only [List.length_append] using reach
  have fields := (readExitAxis_correct t i.val large fits a (putNat header ++ pre.flatMap ExitAxisCode.bits)
    (post.flatMap ExitAxisCode.bits) v (by simpa only [List.append_assoc] using body) atAxis).2 f
  have lengths (xs : List ExitAxisCode) : xs.length ≤ (xs.flatMap ExitAxisCode.bits).length := by
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      have nonempty : 0 < hd.bits.length := by
        rw [hd.bits_fields]
        cases hd.x <;> simp [putNat]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have pos : i.val < cap := i.isLt.trans_le ((lengths axes).trans (Nat.le_trans (by simp [t,Input.ofList]) fits.le))
  have presize : pre.length = i.val := List.length_take_of_le i.isLt.le
  rw [exitAxisFieldQuery,Query.eval,CounterMachine.eval]
  change (((readExitAxis.run positive t i.val)^[i.val % cap] u |> readExitAxis.run positive t i.val)
    f.register).val = _
  simp only [Nat.mod_eq_of_lt pos]
  simpa only [v,presize] using fields

/-- Read one field of a controlled axis from the actual source-derived
selected extraction bytes. No additional frame tape is supplied. -/
def rawSelectedExitAxisField (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (f : ExitAxisField) : Query :=
  queryThrough (exitAxisFieldQuery f)
    (rawExtractionClockList banks oldWidth retiredWidth (selectedExtractionHeadQuery bound banks oldWidth retiredWidth))

theorem rawSelectedExitAxisField_eval (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let es := selectedExtractionAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
    let axes := (List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)
    ∀ (i : Fin axes.length) (f : ExitAxisField),
      (rawSelectedExitAxisField bound banks oldWidth retiredWidth f).eval
        (mergeTape cuts (encodedBanks s.chain name)) i.val =
          f.value ⟨axes[i.val].x,(es (.inr axes[i.val].port)).val,(es (.inl axes[i.val].data)).val⟩ := by
  intro es axes i f
  let codes := axes.map (fun x => (⟨x.x,(es (.inr x.port)).val,(es (.inl x.data)).val⟩ : ExitAxisCode))
  let header := (numberedExtractionClocks es axes).length
  have bytes := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidth
    s name inj cuts table hd hro degree h rows order bankExact oldExact retExact
  change (exitAxisFieldQuery f).eval
    ((rawExtractionClockList banks oldWidth retiredWidth (selectedExtractionHeadQuery bound banks oldWidth retiredWidth)).output
      (mergeTape cuts (encodedBanks s.chain name))) i.val = _
  rw [bytes]
  have shape : (numberedExtractionClocks es axes).flatMap (putList putGate) = codes.flatMap ExitAxisCode.bits := by
    simp only [numberedExtractionClocks,codes,List.flatMap_map,List.flatMap_assoc,ExitAxisCode.bits]
  change (exitAxisFieldQuery f).eval
    (Input.ofList (putNat header ++ (numberedExtractionClocks es axes).flatMap (putList putGate))) i.val = _
  rw [shape]
  let j : Fin codes.length := Fin.cast (List.length_map _).symm i
  have eval := exitAxisFieldQuery_eval f header codes j
  simpa only [j,Fin.val_cast,codes,List.getElem_map] using eval

end DepthReduction.Uniform.TerminalMergeReceiver
