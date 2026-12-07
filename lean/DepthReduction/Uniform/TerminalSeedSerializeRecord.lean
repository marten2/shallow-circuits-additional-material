module

public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # Unary serialization of one source-backed seed candidate

Candidate holes emit no bytes. A present candidate emits a unary
monomial arity followed by exactly that many unary wire names. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open CircuitCode ShorProductCoefficientStream ShorProductExtensionPacking TerminalNameFlatten

@[no_expose] def termFieldCount : Query := smallQuery 5

@[no_expose] def termFieldRequest (degree : ℕ) : Query :=
  packedRequest degree termFieldCount.outputDegree

@[no_expose] def termFieldOffset (degree : ℕ) : Query :=
  packedOffset degree termFieldCount.outputDegree

@[no_expose] def termFieldArity (degree : ℕ) (term : TermQuery) : Query :=
  .reindex term.arity (termFieldRequest degree)

@[no_expose] def termFieldPresent (degree : ℕ) (term : TermQuery) : Query :=
  let arity := termFieldArity degree term
  .arithAt .mul (lessQuery (smallQuery 0) arity)
    (lessQuery (termFieldOffset degree) (.arithAt .add arity (smallQuery 1)))

@[no_expose] def termFieldValue (degree : ℕ) (term : TermQuery) : Query :=
  let off := termFieldOffset degree
  let req := termFieldRequest degree
  let get : ℕ → Query := fun a => .reindex (term.literal ⟨a%4, by omega⟩) req
  let atSlot : ℕ → Query := fun slot => eqQuery off (smallQuery slot)
  chooseQuery (atSlot 0) (termFieldArity degree term)
    (chooseQuery (atSlot 1) (get 0) (chooseQuery (atSlot 2) (get 1)
      (chooseQuery (atSlot 3) (get 2) (get 3))))

@[no_expose] def termSerializer (degree : ℕ) (stride : Query) (term : TermQuery) : Transducer :=
  maskedUnaryBank degree termFieldCount stride (termFieldPresent degree term) (termFieldValue degree term)

theorem termFieldPresent_eval (degree : ℕ) (term : TermQuery) (t : Input) (r i : ℕ)
    (hr : r < (t.length+2)^degree) (hi : i < 5) :
    (termFieldPresent degree term).eval t (addressOf t termFieldCount.outputDegree r i) =
      (decide (0 < term.arity.eval t r) && decide (i < term.arity.eval t r+1)).toNat := by
  let d := termFieldCount.outputDegree
  have ih : i < (t.length+2)^d := by
    have h : 2^6 ≤ (t.length+2)^d := by
      change 2^6 ≤ (t.length+2)^6
      exact Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨request, offset⟩ := packedSplit_eval degree d t r i hr ih
  change (lessQuery (smallQuery 0) (termFieldArity degree term)).eval t _ *
    (lessQuery (termFieldOffset degree) (.arithAt .add (termFieldArity degree term) (smallQuery 1))).eval t _ = _
  have rq : (termFieldRequest degree).eval t (addressOf t termFieldCount.outputDegree r i) = r :=
    request
  have off : (termFieldOffset degree).eval t (addressOf t termFieldCount.outputDegree r i) = i :=
    offset
  simp only [lessQuery_eval, termFieldArity, Query.eval, Arith.eval, smallQuery_eval, rq, off]
  cases (decide (0 < term.arity.eval t r)) <;> cases (decide (i < term.arity.eval t r+1)) <;> decide

theorem termFieldValue_eval (degree : ℕ) (term : TermQuery) (t : Input) (r i : ℕ)
    (hr : r < (t.length+2)^degree) (hi : i < 5) :
    (termFieldValue degree term).eval t (addressOf t termFieldCount.outputDegree r i) =
      if i = 0 then term.arity.eval t r else
        (term.literal ⟨i-1, by omega⟩).eval t r := by
  let d := termFieldCount.outputDegree
  have ih : i < (t.length+2)^d := by
    have h : 2^6 ≤ (t.length+2)^d := by
      change 2^6 ≤ (t.length+2)^6
      exact Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨request, offset⟩ := packedSplit_eval degree d t r i hr ih
  have bound (j : ℕ) :
      (eqQuery (termFieldOffset degree) (smallQuery j)).eval t (addressOf t d r i) ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  unfold termFieldValue
  have rq : (termFieldRequest degree).eval t (addressOf t termFieldCount.outputDegree r i) = r :=
    request
  have off : (termFieldOffset degree).eval t (addressOf t termFieldCount.outputDegree r i) = i :=
    offset
  have bg (j : ℕ) :
      (eqQuery (termFieldOffset degree) (smallQuery j)).eval t
        (addressOf t termFieldCount.outputDegree r i) ≤ 1 := bound j
  rw [chooseQuery_eval _ _ _ _ _ (bg 0), chooseQuery_eval _ _ _ _ _ (bg 1),
    chooseQuery_eval _ _ _ _ _ (bg 2), chooseQuery_eval _ _ _ _ _ (bg 3)]
  simp only [eqQuery_eval, smallQuery_eval, off, termFieldArity, Query.eval, rq]
  interval_cases i <;> rfl

theorem termSerializer_output {α : Type} (degree : ℕ) (stride : Query) (term : TermQuery)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^degree) (wireName : α → ℕ)
    (data : Option (List α)) (checked : term.Matches t r wireName data)
    (fits : 4 < stride.eval t r) (names : ∀ w ∈ data.getD [], wireName w < stride.eval t r) :
    indexedOutput degree (termSerializer degree stride term) t r =
      Input.ofList ((data.map fun xs => putTerm (xs.map wireName)).getD []) := by
  have width (i : ℕ) (hi : i < termFieldCount.eval t r)
      (present : 0 < (termFieldPresent degree term).eval t (addressOf t termFieldCount.outputDegree r i)) :
      (termFieldValue degree term).eval t (addressOf t termFieldCount.outputDegree r i) < stride.eval t r := by
    have h5 : i < 5 := by simpa [termFieldCount] using hi
    rw [termFieldPresent_eval _ _ _ _ _ hr h5] at present
    rw [termFieldValue_eval _ _ _ _ _ hr h5]
    cases data with
    | none =>
      change term.arity.eval t r = 0 at checked
      simp [checked] at present
    | some xs =>
      obtain ⟨_, size, arity, literals⟩ := checked
      rw [arity] at present
      by_cases z : i = 0
      · simp [z, arity]
        omega
      · have atMost : i-1 < xs.length := by
          by_contra! hn
          have no : ¬ i < xs.length + 1 := by omega
          simp [no] at present
        rw [ite_eq_right z, literals ⟨i-1, by omega⟩ xs[i-1] (List.getElem?_eq_getElem atMost)]
        exact names _ (List.getElem_mem atMost)
  rw [termSerializer, maskedUnaryBank_output _ _ _ _ _ _ _ hr (by omega) width]
  have count : termFieldCount.eval t r = 5 := smallQuery_eval 5 _ _
  rw [count]
  apply congrArg Input.ofList
  cases data with
  | none =>
    change term.arity.eval t r = 0 at checked
    simp only [Option.map_none, Option.getD_none]
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    have h5 := List.mem_range.mp hi
    change i < 5 at h5
    rw [termFieldPresent_eval _ _ _ _ _ hr h5]
    simp [checked]
  | some xs =>
    obtain ⟨positive, size, arity, literals⟩ := checked
    simp only [Option.map_some, Option.getD_some, putTerm, putList, List.length_map]
    have split : List.range 5 = 0 :: (List.range 4).map (·+1) := by decide
    rw [split]
    simp only [List.flatMap_cons, List.flatMap_map]
    have head : (if 0 < (termFieldPresent degree term).eval t
            (addressOf t termFieldCount.outputDegree r 0) then
          putNat ((termFieldValue degree term).eval t (addressOf t termFieldCount.outputDegree r 0))
          else []) = putNat xs.length := by
      rw [termFieldPresent_eval _ _ _ _ _ hr (by decide), termFieldValue_eval _ _ _ _ _ hr (by decide)]
      simp [arity, positive]
    rw [head]
    congr 1
    have write (i : ℕ) (hi : i ∈ List.range 4) :
        (if 0 < (termFieldPresent degree term).eval t
            (addressOf t termFieldCount.outputDegree r (i+1))
          then putNat ((termFieldValue degree term).eval t (addressOf t termFieldCount.outputDegree r (i+1)))
          else []) = (xs[i]?.map (putNat ∘ wireName)).getD [] := by
      have h4 := List.mem_range.mp hi
      rw [termFieldPresent_eval _ _ _ _ _ hr (by omega), termFieldValue_eval _ _ _ _ _ hr (by omega), arity]
      by_cases hit : i < xs.length
      · have nxt : i+1 < xs.length+1 := by omega
        have m := literals ⟨i,h4⟩ xs[i] (List.getElem?_eq_getElem hit)
        simp [positive, nxt, m, List.getElem?_eq_getElem hit]
      · have nxt : ¬ i+1 < xs.length+1 := by omega
        simp [positive, nxt, List.getElem?_eq_none (Nat.le_of_not_gt hit)]
    have rows : (List.range 4).flatMap (fun i => (xs[i]?.map (putNat ∘ wireName)).getD []) =
        xs.flatMap (putNat ∘ wireName) := by
      have route (ks : List ℕ) :
          ks.flatMap (fun i => (xs[i]?.map (putNat ∘ wireName)).getD []) =
            (ks.filterMap (fun i => xs[i]?)).flatMap (putNat ∘ wireName) := by
        induction ks with
        | nil => rfl
        | cons i ks ih => cases h : xs[i]? <;> simp [h, ih]
      rw [route, filterMap_range_getElem xs 4 size]
    rw [List.flatMap_congr write, rows]
    rfl


open Seed Bank

@[no_expose] def nameStrideQuery (clock : Query) : Query :=
  .arithAt .add (smallQuery 5)
    (.arithAt .mul (.arithAt .mul (smallQuery 2) (.arithAt .add clock (smallQuery 1)))
      (.arithAt .add (.arithAt .mul (smallQuery 12) sourceWidthQuery) (smallQuery 1)))

theorem nameStrideQuery_eval (t : Input) (pos : ℕ) (clock : Query) :
    (nameStrideQuery clock).eval t pos =
      5+2*(clock.eval t pos+1)*SerializedSeedNames.stride (sourceWidthQuery.eval t pos) := by
  simp [nameStrideQuery, Query.eval, Arith.eval, SerializedSeedNames.stride]

open SerializedSeedNames in
private theorem cutNameBound {n : ℕ} (a j : ℕ) (hj : a ≤ j) (w : Seed.Wire n)
    (h : Seed.cut (a+1) w = true) :
    wireName w < 5+2*(j+1)*stride n := by
  cases w with
  | source t i => simp [Seed.cut] at h
  | output i => simp [Seed.cut] at h
  | write t i =>
    simp [Seed.cut] at h
    have h' : a = t := by omega
    subst t
    have bound := coordCode_lt i
    have mul : (a+1)*stride n ≤ (j+1)*stride n :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at mul
    rw [Nat.mul_assoc 2 (j+1), Nat.add_mul, Nat.one_mul]
    simp only [wireName]
    unfold stride at mul ⊢
    omega
  | bell t i r s rail =>
    simp [Seed.cut] at h
    have h' : a = t := by omega
    subst t
    have bound := bellCode_lt i r s rail
    have mul : (a+1)*stride n ≤ (j+1)*stride n :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at mul
    rw [Nat.mul_assoc 2 (j+1), Nat.add_mul, Nat.one_mul]
    simp only [wireName]
    unfold stride at mul ⊢
    omega

open SerializedSeedNames in
theorem termNameBound {n : ℕ} (p : Circuit.Program (Fin n)) (j : ℕ)
    (i : Seed.Coord n) (s : ℕ) (w : Wire n)
    (hw : w ∈ (termSlot (ordinaryBlock p j) j i (ordinaryPrevious p j) s).getD []) :
    wireName w < 5+2*(j+1)*stride n := by
  unfold termSlot at hw
  cases hl : leftSlot (ordinaryBlock p j) j i (ordinaryPrevious p j) (s/9) with
  | none => simp [hl] at hw
  | some l =>
    cases hr : (Seed.phase (ordinaryBlock p j) j i)[s%9]? with
    | none => simp [hl, hr] at hw
    | some r =>
      simp only [hl, hr, Option.bind_some, Option.map_some, Option.getD_some, List.mem_append] at hw
      obtain inh | inh := hw
      · unfold leftSlot at hl
        split at hl
        · have lEq : [.source j i] = l := Option.some.inj hl
          have wireEq : w = .source j i := by simpa [← lEq] using inh
          rw [wireEq, wireName]
          have b := coordCode_lt i
          rw [Nat.mul_assoc 2 (j+1), Nat.add_mul, Nat.one_mul]
          unfold stride
          omega
        · cases hc : ((ordinaryBlock p j).transfer i)[(s/9-1)/6]? with
          | none => simp [hc] at hl
          | some c =>
            have value : (ordinaryPrevious p j c)[(s/9-1)%6]? = some l := by simpa [hc] using hl
            have hm := List.mem_of_getElem? value
            by_cases first : j = 0
            · simp [ordinaryPrevious, first] at hm
            · simp only [ordinaryPrevious, first, ite_false] at hm
              exact cutNameBound (j-1) j (Nat.sub_le ..) w (Manuscript.seedFrame_cut _ _ _ l hm w inh)
      · exact cutNameBound j j le_rfl w (Manuscript.seedPhase_cut _ _ _ r (List.mem_of_getElem? hr) w inh)

open SerializedSeedNames in
@[no_expose] def sourceTermSerializer (degree : ℕ) (clock wire : Query) (axis : Axis)
    (left : Fin 13) (right : Fin 9) : Transducer :=
  termSerializer degree (nameStrideQuery clock) (sourceTermQuery clock wire axis left right)

open Circuit SerializedSeedNames in
/-- One actual candidate emits precisely its encoded source term, or
the empty tape when absent. The name bound is derived from the source
width and stage, so the caller supplies no padding bound. -/
theorem sourceTermSerializer_output {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (degree : ℕ) (request : ℕ) (clock wire : Query) (axis : Axis) (left : Fin 13) (right : Fin 9)
    (bounded : request < ((encode p).bits.length+2)^degree)
    (cx : clock.eval (Input.ofList (encode p).bits) request = j)
    (wx : wire.eval (Input.ofList (encode p).bits) request = q.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    indexedOutput degree (sourceTermSerializer degree clock wire axis left right)
        (Input.ofList (encode p).bits) request =
      Input.ofList (((termSlot (ordinaryBlock p j) j (q,axis) (ordinaryPrevious p j)
        (left.val*9+right.val)).map (fun xs => putTerm (xs.map wireName))).getD []) := by
  let t := Input.ofList (encode p).bits
  have w : sourceWidthQuery.eval t request = n := by
    simpa [t, encode] using (sourceHeader_eval (encode p) request).1
  have b : (nameStrideQuery clock).eval t request = 5+2*(j+1)*SerializedSeedNames.stride n := by
    rw [nameStrideQuery_eval, w, show clock.eval t request = j from cx]
  apply termSerializer_output degree _ _ t request bounded
  · exact sourceTermQuery_matches p j q axis clock wire request cx wx ordinary left right
  · rw [b]
    omega
  · intro v hv
    rw [b]
    exact termNameBound p j (q,axis) (left.val*9+right.val) v hv

end DepthReduction.Uniform.TerminalSeedSerialize
