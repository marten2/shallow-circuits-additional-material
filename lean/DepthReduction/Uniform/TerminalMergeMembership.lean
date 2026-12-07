module

public import DepthReduction.Uniform.TerminalNamedCutSelect
public import DepthReduction.Uniform.CounterLayout

/-! # Occurrence and cut membership from the raw merge tape

A leading list of cuts is encoded as a bank, followed by the old
monomial banks. Fixed counter queries select an arbitrary row, then
test a numeric name against its terms. Out-of-range rows are empty.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode SerializedScan TerminalNameFlatten TerminalNamedCut

def mergeTape (cuts : List (List ℕ)) (banks : NamedBanks) : Input :=
  nestedNameTape (cuts::banks)

def mergePosition (input : Input) (index name : ℕ) : ℕ :=
  index*(input.length+1)+name

def probePorts : Fin 8 ↪ Fin 12 :=
  ⟨fun i => ⟨i.val,by have h := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun j : Fin 12 => j.val) h)⟩

def mergeIndex : Expr 12 := clockIndex.place probePorts
def mergeName : Expr 12 := slotIndex.place probePorts

theorem mergeIndices {cap : ℕ} (input : Input) (index name : ℕ) (hp : 0 < cap)
    (s : Fin 12 → Fin cap) (fit : input.length+1 < cap) (nameBound : name < input.length+1)
    (posBound : mergePosition input index name < cap) :
    (mergeIndex.eval hp input (mergePosition input index name) s).val = index ∧
    (mergeName.eval hp input (mergePosition input index name) s).val = name := by
  simpa only [mergePosition,mergeIndex,mergeName,Expr.eval_place] using
    packedIndices input index name hp (s ∘ probePorts) fit nameBound posBound

abbrev Marks (input : Input) (pos cap : ℕ) (put : α → List Bool)
    (pred : α → Bool) (code : Code 12) : Prop :=
  ∀ (large : 1 < cap) (s : Fin 12 → Fin cap) (pre after : List Bool) (a : α) (seen : Bool)
    (tape : input = Input.ofList (pre++put a++after)) (fit : input.length < cap)
    (start : (s 0).val = pre.length) (flag : (s 7).val = seen.toNat),
    let t := code.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length+(put a).length ∧ (t 7).val = (seen || pred a).toNat

def markLiteral : Code 12 :=
  .seq (unary 0 4)
    (.branch (.arith .less (.reg 4) mergeName) .skip
      (.branch (.arith .less mergeName (.reg 4)) .skip (.set 7 (.const 1))))

theorem markLiteral_correct {cap : ℕ} (input : Input) (pos name : ℕ)
    (key : ∀ (hp : 0 < cap) (s : Fin 12 → Fin cap), (mergeName.eval hp input pos s).val = name) :
    Marks input pos cap putNat (fun a => decide (a = name)) markLiteral := by
  intro large s pre after a seen tape fit start flag
  let hp : 0 < cap := by omega
  let u := (unary 0 4).run hp input pos s
  obtain ⟨cursor,value,frame⟩ := unary_correct input pos large s 0 4 (by decide) pre after a tape fit start
  have current : (u 4).val = a := value
  have cur : (u 0).val = pre.length+(putNat a).length := cursor
  have old : (u 7).val = seen.toNat := (congrArg Fin.val (frame 7 (by decide) (by decide))).trans flag
  have less₁ : ((Expr.arith .less (.reg 4) mergeName).eval hp input pos u).val =
      if a < name then 1 else 0 := by
    change (Arith.eval .less (u 4).val _)%cap = _
    rw [current,key hp u]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt large]
  have less₂ : ((Expr.arith .less mergeName (.reg 4)).eval hp input pos u).val =
      if name < a then 1 else 0 := by
    change (Arith.eval .less _ (u 4).val)%cap = _
    rw [current,key hp u]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt large]
  have run : markLiteral.run hp input pos s =
      if a = name then Function.update u 7 ⟨1,large⟩ else u := by
    change (if ((Expr.arith .less (.reg 4) mergeName).eval hp input pos u).val = 0 then
      (if ((Expr.arith .less mergeName (.reg 4)).eval hp input pos u).val = 0 then
        Function.update u 7 ⟨1%cap,Nat.mod_lt _ hp⟩ else u) else u) = _
    have one : (⟨1%cap,Nat.mod_lt _ hp⟩ : Fin cap) = ⟨1,large⟩ :=
      Fin.ext (Nat.mod_eq_of_lt large)
    rw [less₁,less₂,one]
    rcases lt_trichotomy a name with less | same | greater
    · simp [less,ne_of_lt less]
    · simp [same]
    · simp [greater,ne_of_gt greater,not_lt_of_gt greater]
  change (markLiteral.run hp input pos s 0).val = _ ∧ (markLiteral.run hp input pos s 7).val = _
  rw [run]
  by_cases h : a = name <;> simp [h,cur,old]

theorem markEntries_correct {cap : ℕ} (input : Input) (pos : ℕ) (put : α → List Bool)
    (pred : α → Bool) (code : Code 12) (spec : Marks input pos cap put pred code)
    (large : 1 < cap) (s : Fin 12 → Fin cap) (pre after : List Bool) (xs : List α) (seen : Bool)
    (tape : input = Input.ofList (pre++xs.flatMap put++after)) (fit : input.length < cap)
    (start : (s 0).val = pre.length) (flag : (s 7).val = seen.toNat) :
    let t := (code.run (by omega : 0 < cap) input pos)^[xs.length] s
    (t 0).val = pre.length+(xs.flatMap put).length ∧ (t 7).val = (seen || xs.any pred).toNat := by
  induction xs generalizing s pre seen with
  | nil => simpa using And.intro start flag
  | cons a xs ih =>
    let u := code.run (by omega : 0 < cap) input pos s
    have first : input = Input.ofList (pre++put a++(xs.flatMap put++after)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨uc,uf⟩ := spec large s pre (xs.flatMap put++after) a seen first fit start flag
    have next : input = Input.ofList ((pre++put a)++xs.flatMap put++after) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨out,h⟩ := ih u (pre++put a) (seen || pred a) next
      (by simpa only [List.length_append] using uc) uf
    simp only [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.length_append,List.any_cons]
    exact ⟨by simpa only [List.length_append,Nat.add_assoc] using out,by simpa only [Bool.or_assoc] using h⟩

def markList (reg : Fin 12) (code : Code 12) : Code 12 :=
  .seq (unary 0 reg) (.repeat (.reg reg) code)

theorem markList_correct {cap : ℕ} (input : Input) (pos : ℕ) (put : α → List Bool)
    (pred : α → Bool) (code : Code 12) (spec : Marks input pos cap put pred code)
    (reg : Fin 12) (hc : reg ≠ 0) (hf : reg ≠ 7) :
    Marks input pos cap (putList put) (fun xs => xs.any pred) (markList reg code) := by
  intro large s pre after xs seen tape fit start flag
  let hp : 0 < cap := by omega
  let u := (unary 0 reg).run hp input pos s
  have first : input = Input.ofList (pre++putNat xs.length++(xs.flatMap put++after)) := by
    simpa only [putList,List.append_assoc] using tape
  obtain ⟨cur,len,frame⟩ := unary_correct input pos large s 0 reg hc.symm pre
    (xs.flatMap put++after) xs.length first fit start
  have next : input = Input.ofList ((pre++putNat xs.length)++xs.flatMap put++after) := by
    simpa only [putList,List.append_assoc] using tape
  obtain ⟨out,found⟩ := markEntries_correct input pos put pred code spec large u
    (pre++putNat xs.length) after xs seen next fit (by simpa only [List.length_append] using cur)
    ((congrArg Fin.val (frame 7 (by decide) hf.symm)).trans flag)
  have bound : (u reg).val = xs.length := len
  change (((code.run hp input pos)^[(u reg).val] u) 0).val = _ ∧
    (((code.run hp input pos)^[(u reg).val] u) 7).val = _
  rw [bound]
  exact ⟨by simpa only [putList,List.length_append,Nat.add_assoc] using out,found⟩

def markTerm : Code 12 := markList 3 markLiteral
def markBank : Code 12 := markList 2 markTerm

def usesTerm (name : ℕ) (term : List ℕ) : Bool := term.any fun x => decide (x = name)
def usesBank (name : ℕ) (bank : List (List ℕ)) : Bool := bank.any (usesTerm name)

theorem markTerm_correct {cap : ℕ} (input : Input) (pos name : ℕ)
    (key : ∀ (hp : 0 < cap) (s : Fin 12 → Fin cap), (mergeName.eval hp input pos s).val = name) :
    Marks input pos cap putTerm (usesTerm name) markTerm :=
  markList_correct input pos putNat _ markLiteral (markLiteral_correct input pos name key) 3
    (by decide) (by decide)

theorem markBank_correct {cap : ℕ} (input : Input) (pos name : ℕ)
    (key : ∀ (hp : 0 < cap) (s : Fin 12 → Fin cap), (mergeName.eval hp input pos s).val = name) :
    Marks input pos cap putBank (usesBank name) markBank :=
  markList_correct input pos putTerm _ markTerm (markTerm_correct input pos name key) 2
    (by decide) (by decide)

def pickMember (bound : Expr 12) (walk mark : Code 12) : Code 12 :=
  .branch (.arith .less mergeIndex bound) (.seq (.repeat mergeIndex walk) mark) .skip

theorem pickMember_correct {α : Type} {cap : ℕ} (input : Input) (pos index : ℕ) (large : 1 < cap)
    (s : Fin 12 → Fin cap) (put : α → List Bool) (walk mark : Code 12) (bound : Expr 12)
    (walks : Scans put walk) (pred : α → Bool) (marks : Marks input pos cap put pred mark)
    (rows : List α) (pre after : List Bool) (seen : Bool)
    (tape : input = Input.ofList (pre++rows.flatMap put++after)) (fit : input.length < cap)
    (start : (s 0).val = pre.length) (flag : (s 7).val = seen.toNat)
    (picked : ∀ (hp : 0 < cap) (u : Fin 12 → Fin cap), (mergeIndex.eval hp input pos u).val = index)
    (endIndex : (bound.eval (by omega : 0 < cap) input pos s).val = rows.length) :
    ((pickMember bound walk mark).run (by omega : 0 < cap) input pos s 7).val =
      (seen || (rows[index]?.map pred).getD false).toNat := by
  let hp : 0 < cap := by omega
  have tested : ((Expr.arith .less mergeIndex bound).eval hp input pos s).val =
      if index < rows.length then 1 else 0 := by
    change (Arith.eval .less (mergeIndex.eval hp input pos s).val
      (bound.eval hp input pos s).val)%cap = _
    rw [picked hp s,endIndex]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt large]
  have run : (pickMember bound walk mark).run hp input pos s =
      if index < rows.length then mark.run hp input pos ((walk.run hp input pos)^[index] s) else s := by
    change (if ((Expr.arith .less mergeIndex bound).eval hp input pos s).val = 0 then s
      else mark.run hp input pos ((walk.run hp input pos)^[(mergeIndex.eval hp input pos s).val] s)) = _
    rw [tested,picked hp s]
    split <;> simp
  rw [run]
  by_cases h : index < rows.length
  · let prev := rows.take index
    let a := rows[index]
    let rest := rows.drop (index+1)
    have unfoldRows : rows = prev++a::rest := by
      have eq := List.take_append_drop index rows
      rw [List.drop_eq_getElem_cons h] at eq
      exact eq.symm
    have fields : rows.flatMap put = prev.flatMap put ++ (put a++rest.flatMap put) := by
      conv_lhs => rw [unfoldRows]
      simp only [List.flatMap_append,List.flatMap_cons]
    have first : input = Input.ofList (pre++prev.flatMap put++(put a++rest.flatMap put++after)) := by
      simpa only [fields,List.append_assoc] using tape
    have repeated := repeat_correct input pos hp walk 0 ScanFrame put
      (fun a pre post t eq st => walks input pos large t pre post a eq fit st)
      prev pre (put a++rest.flatMap put++after) s first start
    have count : prev.length = index := by simp [prev,Nat.min_eq_left h.le]
    rw [count] at repeated
    let u := (walk.run hp input pos)^[index] s
    have second : input = Input.ofList ((pre++prev.flatMap put)++put a++(rest.flatMap put++after)) := by
      simpa only [fields,List.append_assoc] using tape
    have out := (marks large u (pre++prev.flatMap put) (rest.flatMap put++after) a seen second fit
      (by simpa only [List.length_append] using repeated.1)
      ((congrArg Fin.val (repeated.2 7 (by decide))).trans flag)).2
    simpa only [h,ite_true,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some] using out
  · simpa only [h,ite_false,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.map_none,Option.getD_none,
      Bool.or_false] using flag

def probeBankCode : Code 12 :=
  .seq (unary 0 1) (.seq walkBank
    (.seq (pickMember (.arith .sub (.reg 1) (.const 1)) walkBank markBank)
      (.set 0 (.reg 7))))

def probeCutCode : Code 12 :=
  .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (pickMember (.reg 2) TerminalNamedCut.walkTerm markTerm) (.set 0 (.reg 7))))

def probeBank : Query := .counter ⟨11,3,probeBankCode⟩
def probeCut : Query := .counter ⟨11,3,probeCutCode⟩

def rawUse (banks : NamedBanks) (index name : ℕ) : Bool :=
  usesBank name (banks[index]?.getD [])

def rawCut (cuts : List (List ℕ)) (index name : ℕ) : Bool :=
  usesTerm name (cuts[index]?.getD [])

theorem probeBank_eval (cuts : List (List ℕ)) (banks : NamedBanks) (index name : ℕ)
    (nameBound : name < (mergeTape cuts banks).length+1)
    (posBound : mergePosition (mergeTape cuts banks) index name < ((mergeTape cuts banks).length+2)^4) :
    probeBank.eval (mergeTape cuts banks) (mergePosition (mergeTape cuts banks) index name) =
      (rawUse banks index name).toNat := by
  let input := mergeTape cuts banks
  let cap := (input.length+2)^4
  let pos := mergePosition input index name
  have inputRoom : input.length+1 < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
    omega
  let hp : 0 < cap := by omega
  have large : 1 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input pos s
  let a := walkBank.run hp input pos u
  let front := putNat (banks.length+1)
  let pre := front++putBank cuts
  have header : input = Input.ofList ([]++putNat (banks.length+1)++(cuts::banks).flatMap putBank) := by
    simp only [input,mergeTape,nestedNameTape,putList,List.nil_append,List.length_cons]
  obtain ⟨cur,count,frame⟩ := unary_correct input pos large s 0 1 (by decide) []
    ((cuts::banks).flatMap putBank) (banks.length+1) header (by omega) rfl
  have first : input = Input.ofList (front++putBank cuts++banks.flatMap putBank) := by
    simpa only [front,List.nil_append,List.flatMap_cons,List.append_assoc] using header
  obtain ⟨cursor,keeps⟩ := walkBank_scans input pos large u front (banks.flatMap putBank) cuts first
    (by omega) (by simpa only [front,List.length_nil,Nat.zero_add] using cur)
  have aCur : (a 0).val = pre.length := by simpa only [pre,List.length_append] using cursor
  have aN : (a 1).val = banks.length+1 := (congrArg Fin.val (keeps 1 (by decide))).trans count
  have aFlag : (a 7).val = false.toNat := congrArg Fin.val
    ((keeps 7 (by decide)).trans (frame 7 (by decide) (by decide)))
  have key (h : 0 < cap) (v : Fin 12 → Fin cap) :
      (mergeName.eval h input pos v).val = name :=
    (mergeIndices input index name h v inputRoom nameBound posBound).2
  have pick (h : 0 < cap) (v : Fin 12 → Fin cap) :
      (mergeIndex.eval h input pos v).val = index :=
    (mergeIndices input index name h v inputRoom nameBound posBound).1
  have edge : ((Expr.arith .sub (.reg 1) (.const 1)).eval hp input pos a).val = banks.length := by
    have n : banks.length+1 < cap := by rw [← aN]; exact (a 1).isLt
    have b : banks.length < cap := by omega
    simp [Expr.eval,Arith.eval,aN,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt b]
  have tape : input = Input.ofList (pre++banks.flatMap putBank++[]) := by
    simpa only [List.append_nil,pre] using first
  let v := (pickMember (.arith .sub (.reg 1) (.const 1)) walkBank markBank).run hp input pos a
  have answer := pickMember_correct input pos index large a putBank walkBank markBank
    (.arith .sub (.reg 1) (.const 1)) walkBank_scans (usesBank name) (markBank_correct input pos name key)
    banks pre [] false tape (by omega) aCur aFlag pick edge
  change (Function.update v 0 (v 7) 0).val = _
  rw [Function.update_self]
  cases h : banks[index]? <;> simpa [h,rawUse,usesBank] using answer

theorem probeCut_eval (cuts : List (List ℕ)) (banks : NamedBanks) (index name : ℕ)
    (nameBound : name < (mergeTape cuts banks).length+1)
    (posBound : mergePosition (mergeTape cuts banks) index name < ((mergeTape cuts banks).length+2)^4) :
    probeCut.eval (mergeTape cuts banks) (mergePosition (mergeTape cuts banks) index name) =
      (rawCut cuts index name).toNat := by
  let input := mergeTape cuts banks
  let cap := (input.length+2)^4
  let pos := mergePosition input index name
  have inputRoom : input.length+1 < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
    omega
  let hp : 0 < cap := by omega
  have large : 1 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input pos s
  let a := (unary 0 2).run hp input pos u
  let front := putNat (banks.length+1)
  let pre := front++putNat cuts.length
  have header : input = Input.ofList ([]++putNat (banks.length+1)++(cuts::banks).flatMap putBank) := by
    simp only [input,mergeTape,nestedNameTape,putList,List.nil_append,List.length_cons]
  obtain ⟨cur,_,frame⟩ := unary_correct input pos large s 0 1 (by decide) []
    ((cuts::banks).flatMap putBank) (banks.length+1) header (by omega) rfl
  have first : input = Input.ofList (front++putNat cuts.length++(cuts.flatMap putTerm++banks.flatMap putBank)) := by
    simpa only [front,List.nil_append,List.flatMap_cons,List.append_assoc,putBank,putList] using header
  obtain ⟨cursor,count,keep⟩ := unary_correct input pos large u 0 2 (by decide)
    front (cuts.flatMap putTerm++banks.flatMap putBank) cuts.length first (by omega)
    (by simpa only [front,List.length_nil,Nat.zero_add] using cur)
  have aCur : (a 0).val = pre.length := by simpa only [pre,List.length_append] using cursor
  have aFlag : (a 7).val = false.toNat := congrArg Fin.val
    ((keep 7 (by decide) (by decide)).trans (frame 7 (by decide) (by decide)))
  have key (h : 0 < cap) (v : Fin 12 → Fin cap) :
      (mergeName.eval h input pos v).val = name :=
    (mergeIndices input index name h v inputRoom nameBound posBound).2
  have pick (h : 0 < cap) (v : Fin 12 → Fin cap) :
      (mergeIndex.eval h input pos v).val = index :=
    (mergeIndices input index name h v inputRoom nameBound posBound).1
  have tape : input = Input.ofList (pre++cuts.flatMap putTerm++banks.flatMap putBank) := by
    simpa only [pre,List.append_assoc] using first
  let v := (pickMember (.reg 2) TerminalNamedCut.walkTerm markTerm).run hp input pos a
  have answer := pickMember_correct input pos index large a putTerm TerminalNamedCut.walkTerm markTerm
    (.reg 2) walkTerm_scans (usesTerm name) (markTerm_correct input pos name key)
    cuts pre (banks.flatMap putBank) false tape (by omega) aCur aFlag pick count
  change (Function.update v 0 (v 7) 0).val = _
  rw [Function.update_self]
  cases h : cuts[index]? <;> simpa [h,rawCut,usesTerm] using answer

end DepthReduction.Uniform.TerminalMergeRecords
