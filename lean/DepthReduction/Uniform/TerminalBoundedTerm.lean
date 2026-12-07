module

public import DepthReduction.Uniform.TerminalSeedSerializeRecord

/-! # Serialize a bounded-arity term at a runtime request

The maximum arity fixes the syntax of the counter queries. The actual
arity and all emitted names are recomputed from the read-only input.
A candidate with zero arity has no output bytes. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open CircuitCode ShorProductCoefficientStream ShorProductExtensionPacking TerminalNameFlatten

structure BoundedTermQuery (maximum : ℕ) where
  arity : Query
  literal : Fin maximum → Query

def BoundedTermQuery.Matches {α : Type} {maximum : ℕ} (q : BoundedTermQuery maximum)
    (t : Input) (pos : ℕ) (name : α → ℕ) (term : Option (List α)) : Prop :=
  match term with
  | none => q.arity.eval t pos = 0
  | some xs =>
    0 < xs.length ∧ xs.length ≤ maximum ∧ q.arity.eval t pos = xs.length ∧
    ∀ i : Fin maximum, ∀ x, xs[i.val]? = some x → (q.literal i).eval t pos = name x

/-- The existing seed queries retain the same bounded term interface. -/
def TermQuery.bounded (q : TermQuery) : BoundedTermQuery 4 := ⟨q.arity,q.literal⟩

theorem TermQuery.bounded_matches {α : Type} (q : TermQuery) (t : Input) (pos : ℕ)
    (name : α → ℕ) (term : Option (List α)) :
    q.bounded.Matches t pos name term ↔ q.Matches t pos name term := Iff.rfl

/-- Select one of a fixed number of field queries by its runtime index. -/
def finiteField : (n : ℕ) → (Fin n → Query) → Query → Query
  | 0, _, _ => smallQuery 0
  | n+1, qs, atField => chooseQuery (eqQuery atField (smallQuery 0)) (qs 0)
      (finiteField n (fun j => qs j.succ) (.arithAt .sub atField (smallQuery 1)))

theorem finiteField_eval {n : ℕ} (qs : Fin n → Query) (atField : Query)
    (t : Input) (pos : ℕ) (j : Fin n) (value : atField.eval t pos = j.val) :
    (finiteField n qs atField).eval t pos = (qs j).eval t pos := by
  induction n generalizing atField with
  | zero => exact j.elim0
  | succ n ih =>
    have flag : (eqQuery atField (smallQuery 0)).eval t pos ≤ 1 := by
      rw [eqQuery_eval]
      exact Bool.toNat_le _
    rw [finiteField, chooseQuery_eval _ _ _ _ _ flag, eqQuery_eval, smallQuery_eval, value]
    revert value
    refine Fin.cases ?_ (fun k value => ?_) j
    · intro _
      rfl
    · have notZero : k.succ.val ≠ 0 := Nat.succ_ne_zero _
      rw [decide_eq_false notZero, Bool.toNat_false, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      exact ih (fun j => qs j.succ) (.arithAt .sub atField (smallQuery 1)) k (by
        simp [Query.eval,Arith.eval,smallQuery_eval,value])

private def fieldCount (maximum : ℕ) : Query := smallQuery (maximum+1)

private def fieldRequest (deg maximum : ℕ) : Query :=
  packedRequest deg (fieldCount maximum).outputDegree

private def fieldOffset (deg maximum : ℕ) : Query :=
  packedOffset deg (fieldCount maximum).outputDegree

private def placedArity {maximum : ℕ} (deg : ℕ) (term : BoundedTermQuery maximum) : Query :=
  .reindex term.arity (fieldRequest deg maximum)

private def fieldPresent {maximum : ℕ} (deg : ℕ) (term : BoundedTermQuery maximum) : Query :=
  let arity := placedArity deg term
  .arithAt .mul (lessQuery (smallQuery 0) arity)
    (lessQuery (fieldOffset deg maximum) (.arithAt .add arity (smallQuery 1)))

private def fieldValue {maximum : ℕ} (deg : ℕ) (term : BoundedTermQuery maximum) : Query :=
  let offset := fieldOffset deg maximum
  let request := fieldRequest deg maximum
  chooseQuery (eqQuery offset (smallQuery 0)) (placedArity deg term)
    (finiteField maximum (fun j => .reindex (term.literal j) request) (.arithAt .sub offset (smallQuery 1)))

/-- Fixed query syntax and fixed counter capacities, regardless of how
many of the slots the candidate occupies. -/
@[no_expose] def BoundedTermQuery.serializeWithStride {maximum : ℕ} (degree : ℕ)
    (stride : Query) (term : BoundedTermQuery maximum) : Transducer :=
  maskedUnaryBank degree (fieldCount maximum) stride (fieldPresent degree term) (fieldValue degree term)

private theorem splitField {maximum deg : ℕ} (t : Input) (r i : ℕ)
    (hr : r < (t.length+2)^deg) (hi : i < maximum+1) :
    (fieldRequest deg maximum).eval t (addressOf t (fieldCount maximum).outputDegree r i) = r ∧
    (fieldOffset deg maximum).eval t (addressOf t (fieldCount maximum).outputDegree r i) = i := by
  have bound := (fieldCount maximum).eval_lt t r
  rw [show (fieldCount maximum).eval t r = maximum+1 from smallQuery_eval _ _ _] at bound
  exact packedSplit_eval deg (fieldCount maximum).outputDegree t r i hr (hi.trans bound)

private theorem fieldPresent_eval {maximum : ℕ} (degree : ℕ) (term : BoundedTermQuery maximum)
    (t : Input) (r i : ℕ) (hr : r < (t.length+2)^degree) (hi : i < maximum+1) :
    (fieldPresent degree term).eval t (addressOf t (fieldCount maximum).outputDegree r i) =
      (decide (0 < term.arity.eval t r) && decide (i < term.arity.eval t r+1)).toNat := by
  obtain ⟨request,offset⟩ := splitField t r i hr hi
  change (lessQuery (smallQuery 0) (placedArity degree term)).eval t _ *
    (lessQuery (fieldOffset degree maximum) (.arithAt .add (placedArity degree term) (smallQuery 1))).eval t _ = _
  simp only [lessQuery_eval,placedArity,Query.eval,Arith.eval,smallQuery_eval,request,offset]
  cases (decide (0 < term.arity.eval t r)) <;> cases (decide (i < term.arity.eval t r+1)) <;> decide

private theorem fieldValue_eval {maximum : ℕ} (degree : ℕ) (term : BoundedTermQuery maximum)
    (t : Input) (r i : ℕ) (hr : r < (t.length+2)^degree) (hi : i < maximum+1) :
    (fieldValue degree term).eval t (addressOf t (fieldCount maximum).outputDegree r i) =
      if h : i = 0 then term.arity.eval t r else (term.literal ⟨i-1,by omega⟩).eval t r := by
  let a := addressOf t (fieldCount maximum).outputDegree r i
  let off := fieldOffset degree maximum
  let req := fieldRequest degree maximum
  have ⟨request,offset⟩ := splitField t r i hr hi
  have flag : (eqQuery off (smallQuery 0)).eval t a ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  change (chooseQuery (eqQuery off (smallQuery 0)) (placedArity degree term)
    (finiteField maximum (fun j => .reindex (term.literal j) req) (.arithAt .sub off (smallQuery 1)))).eval t a = _
  rw [chooseQuery_eval _ _ _ _ _ flag,eqQuery_eval,smallQuery_eval,
    show off.eval t a = i from offset]
  by_cases head : i = 0
  · rw [decide_eq_true head, Bool.toNat_true, ite_eq_left rfl, dite_eq_left head]
    exact congrArg (term.arity.eval t) request
  · rw [decide_eq_false head,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1),dite_eq_right head]
    have index : (Query.arithAt .sub off (smallQuery 1)).eval t a = i-1 := by
      simp only [Query.eval,Arith.eval,smallQuery_eval,show off.eval t a = i from offset]
    let slot : Fin maximum := ⟨i-1,by omega⟩
    rw [finiteField_eval _ _ _ _ slot index]
    exact congrArg ((term.literal slot).eval t) request

theorem BoundedTermQuery.serializeWithStride_output {α : Type} {maximum : ℕ}
    (degree : ℕ) (stride : Query) (term : BoundedTermQuery maximum)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^degree) (wireName : α → ℕ)
    (data : Option (List α)) (checked : term.Matches t r wireName data)
    (fits : maximum < stride.eval t r) (names : ∀ w ∈ data.getD [], wireName w < stride.eval t r) :
    indexedOutput degree (term.serializeWithStride degree stride) t r =
      Input.ofList ((data.map fun xs => putTerm (xs.map wireName)).getD []) := by
  have width (i : ℕ) (hi : i < (fieldCount maximum).eval t r)
      (present : 0 < (fieldPresent degree term).eval t (addressOf t (fieldCount maximum).outputDegree r i)) :
      (fieldValue degree term).eval t (addressOf t (fieldCount maximum).outputDegree r i) < stride.eval t r := by
    have h := show i < maximum+1 by simpa [fieldCount] using hi
    rw [fieldPresent_eval _ _ _ _ _ hr h] at present
    rw [fieldValue_eval _ _ _ _ _ hr h]
    cases data with
    | none =>
      change term.arity.eval t r = 0 at checked
      simp [checked] at present
    | some xs =>
      obtain ⟨_,size,arity,literals⟩ := checked
      rw [arity] at present
      by_cases head : i = 0
      · rw [dite_eq_left head,arity]
        omega
      · have bound : i-1 < xs.length := by
          by_contra! bad
          have notSlot : ¬ i < xs.length+1 := by omega
          simp [notSlot] at present
        rw [dite_eq_right head, literals ⟨i-1,by omega⟩ (xs[i-1]'bound) (List.getElem?_eq_getElem bound)]
        exact names _ (List.getElem_mem bound)
  rw [BoundedTermQuery.serializeWithStride, maskedUnaryBank_output _ _ _ _ _ _ _ hr (by omega) width]
  rw [show (fieldCount maximum).eval t r = maximum+1 from smallQuery_eval _ _ _]
  apply congrArg Input.ofList
  cases data with
  | none =>
    change term.arity.eval t r = 0 at checked
    simp only [Option.map_none,Option.getD_none]
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    rw [fieldPresent_eval _ _ _ _ _ hr (List.mem_range.mp hi)]
    simp [checked]
  | some xs =>
    obtain ⟨positive,size,arity,literals⟩ := checked
    simp only [Option.map_some,Option.getD_some,putTerm,putList,List.length_map]
    rw [List.range_succ_eq_map]
    simp only [List.flatMap_cons,List.flatMap_map]
    have head : (if 0 < (fieldPresent degree term).eval t
            (addressOf t (fieldCount maximum).outputDegree r 0) then
          putNat ((fieldValue degree term).eval t (addressOf t (fieldCount maximum).outputDegree r 0))
          else []) = putNat xs.length := by
      rw [fieldPresent_eval _ _ _ _ _ hr (by omega), fieldValue_eval _ _ _ _ _ hr (by omega)]
      simp [arity,positive]
    rw [head]
    congr 1
    have write (i : ℕ) (hi : i ∈ List.range maximum) :
        (if 0 < (fieldPresent degree term).eval t
            (addressOf t (fieldCount maximum).outputDegree r (i+1))
          then putNat ((fieldValue degree term).eval t
            (addressOf t (fieldCount maximum).outputDegree r (i+1)))
          else []) = (xs[i]?.map (putNat ∘ wireName)).getD [] := by
      have h := List.mem_range.mp hi
      rw [fieldPresent_eval _ _ _ _ _ hr (by omega), fieldValue_eval _ _ _ _ _ hr (by omega), arity]
      by_cases hit : i < xs.length
      · have nxt : i+1 < xs.length+1 := by omega
        have m := literals ⟨i,h⟩ (xs[i]'hit) (List.getElem?_eq_getElem hit)
        simp [positive,nxt,m,List.getElem?_eq_getElem hit]
      · have nxt : ¬ i+1 < xs.length+1 := by omega
        simp [positive,nxt,List.getElem?_eq_none (Nat.le_of_not_gt hit)]
    have rows : (List.range maximum).flatMap (fun i => (xs[i]?.map (putNat ∘ wireName)).getD []) =
        xs.flatMap (putNat ∘ wireName) := by
      have route (ks : List ℕ) :
          ks.flatMap (fun i => (xs[i]?.map (putNat ∘ wireName)).getD []) =
            (ks.filterMap (fun i => xs[i]?)).flatMap (putNat ∘ wireName) := by
        induction ks with
        | nil => rfl
        | cons i ks ih => cases h : xs[i]? <;> simp [h,ih]
      rw [route,filterMap_range_getElem xs maximum size]
    rw [List.flatMap_congr write,rows]
    rfl

private def fieldSum : (n : ℕ) → (Fin n → Query) → Query
  | 0, _ => smallQuery 0
  | n+1, q => .arithAt .add (q 0) (fieldSum n (fun j => q j.succ))

private theorem fieldSum_eval {n : ℕ} (q : Fin n → Query) (t : Input) (r : ℕ) :
    (fieldSum n q).eval t r = ∑ i : Fin n, (q i).eval t r := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih => simp only [fieldSum,Query.eval,Arith.eval,Fin.sum_univ_succ,ih]

@[no_expose] def BoundedTermQuery.stride {maximum : ℕ} (term : BoundedTermQuery maximum) : Query :=
  .arithAt .add (fieldCount maximum) (fieldSum maximum term.literal)

theorem BoundedTermQuery.stride_eval {maximum : ℕ} (term : BoundedTermQuery maximum) (t : Input) (r : ℕ) :
    term.stride.eval t r = maximum+1 + ∑ i : Fin maximum, (term.literal i).eval t r := by
  change (fieldCount maximum).eval t r + (fieldSum maximum term.literal).eval t r = _
  rw [show (fieldCount maximum).eval t r = maximum+1 from smallQuery_eval _ _ _,fieldSum_eval]

def BoundedTermQuery.serialize {maximum : ℕ} (degree : ℕ) (term : BoundedTermQuery maximum) : Transducer :=
  term.serializeWithStride degree term.stride

theorem BoundedTermQuery.serialize_output {α : Type} {maximum : ℕ}
    (degree : ℕ) (term : BoundedTermQuery maximum)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^degree) (wireName : α → ℕ)
    (data : Option (List α)) (checked : term.Matches t r wireName data) :
    indexedOutput degree (term.serialize degree) t r =
      Input.ofList ((data.map fun xs => putTerm (xs.map wireName)).getD []) := by
  apply serializeWithStride_output _ _ _ _ _ hr _ _ checked
  · rw [stride_eval]
    omega
  · intro w mem
    cases data with
    | none => simp at mem
    | some xs =>
      change w ∈ xs at mem
      obtain ⟨_,max,_,hits⟩ := checked
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      let j : Fin maximum := ⟨i,(List.getElem?_eq_some_iff.mp hi).1.trans_le max⟩
      rw [← hits j w hi,stride_eval]
      have bound : (term.literal j).eval t r ≤ ∑ i : Fin maximum, (term.literal i).eval t r :=
        Finset.single_le_sum (f := fun k => (term.literal k).eval t r)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega

theorem BoundedTermQuery.serialize_workspace {maximum : ℕ} (degree : ℕ) (term : BoundedTermQuery maximum) :
    ∃ C : ℕ, ∀ size, (term.serialize degree).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,(term.serialize degree).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSeedSerialize
