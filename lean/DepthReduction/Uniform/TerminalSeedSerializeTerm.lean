module

public import DepthReduction.Uniform.TerminalSeedSerializeSchedule
public import DepthReduction.Uniform.TerminalSeedSerializeGrid

/-! # Bounded queries for one seed record

The arity is zero for an absent candidate. Each present candidate has
one to four literals. Concatenation uses two small queried arities, so
the compiler can emit one candidate without storing either monomial. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open Seed Bank SerializedSeedNames SerializedFlagRotation

@[no_expose] def chooseQuery (test yes no : Query) : Query :=
  .arithAt .add (.arithAt .mul test yes)
    (.arithAt .mul (.arithAt .sub (smallQuery 1) test) no)

theorem chooseQuery_eval (t : Input) (pos : ℕ) (q a b : Query) (h : q.eval t pos ≤ 1) :
    (chooseQuery q a b).eval t pos = if q.eval t pos = 1 then a.eval t pos else b.eval t pos := by
  have shape : q.eval t pos = 0 ∨ q.eval t pos = 1 := by omega
  rcases shape with h' | h' <;> simp [chooseQuery, Query.eval, Arith.eval, h']

@[no_expose] def lessQuery (a b : Query) : Query := .arithAt .less a b

@[simp] theorem lessQuery_eval (a b : Query) (t : Input) (pos : ℕ) :
    (lessQuery a b).eval t pos = (decide (a.eval t pos < b.eval t pos)).toNat := by
  simp only [lessQuery, Query.eval, Arith.eval]
  by_cases h : a.eval t pos < b.eval t pos <;> simp [h]

@[no_expose] def eqQuery (a b : Query) : Query :=
  .arithAt .sub (smallQuery 1) (.arithAt .add (lessQuery a b) (lessQuery b a))

@[simp] theorem eqQuery_eval (a b : Query) (t : Input) (pos : ℕ) :
    (eqQuery a b).eval t pos = (decide (a.eval t pos = b.eval t pos)).toNat := by
  simp only [eqQuery, Query.eval, Arith.eval, smallQuery_eval, lessQuery_eval]
  rcases lt_trichotomy (a.eval t pos) (b.eval t pos) with h | h | h
  · simp [h, h.ne, Nat.not_lt_of_ge h.le]
  · simp [h]
  · simp [h, h.ne.symm, Nat.not_lt_of_ge h.le]

structure TermQuery where
  arity : Query
  literal : Fin 4 → Query

/-- The arity and all present literals agree with the typed record.
Absence uses arity zero. -/
def TermQuery.Matches {α : Type} (q : TermQuery) (t : Input) (pos : ℕ)
    (name : α → ℕ) (term : Option (List α)) : Prop :=
  match term with
  | none => q.arity.eval t pos = 0
  | some xs =>
    0 < xs.length ∧ xs.length ≤ 4 ∧ q.arity.eval t pos = xs.length ∧
    ∀ i : Fin 4, ∀ x, xs[i.val]? = some x → (q.literal i).eval t pos = name x

@[no_expose] def TermQuery.empty : TermQuery :=
  ⟨smallQuery 0, fun _ => smallQuery 0⟩

@[no_expose] def TermQuery.single (x : Query) : TermQuery :=
  ⟨smallQuery 1, fun _ => x⟩

def TermQuery.guard (enable : Query) (q : TermQuery) : TermQuery :=
  ⟨.arithAt .mul enable q.arity, q.literal⟩

theorem TermQuery.empty_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ) :
    TermQuery.empty.Matches t pos name none := by simp [TermQuery.empty, TermQuery.Matches]

theorem TermQuery.single_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (x : Query) (v : α) (val : x.eval t pos = name v) :
    (TermQuery.single x).Matches t pos name (some [v]) := by
  refine ⟨by simp, by simp, by simp [TermQuery.single], ?_⟩
  intro i w h
  have hit := (List.getElem?_eq_some_iff.mp h).1
  have zero : i.val = 0 := by simpa using hit
  have same : v = w := by simpa [zero] using h
  simpa [TermQuery.single, same] using val

theorem TermQuery.guard_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (enable : Query) (q : TermQuery) (enableValue : Bool) (record : Option (List α))
    (flag : enable.eval t pos = enableValue.toNat) (checked : q.Matches t pos name record) :
    (q.guard enable).Matches t pos name (if enableValue then record else none) := by
  cases enableValue <;> cases record <;>
    simp_all [TermQuery.guard, TermQuery.Matches, Query.eval, Arith.eval]

@[no_expose] def TermQuery.product (a b : TermQuery) : TermQuery :=
  let active := .arithAt .mul (lessQuery (smallQuery 0) a.arity) (lessQuery (smallQuery 0) b.arity)
  ⟨.arithAt .mul active (.arithAt .add a.arity b.arity), fun k =>
    chooseQuery (lessQuery (smallQuery k.val) a.arity) (a.literal k)
      (chooseQuery (eqQuery a.arity (smallQuery 1))
        (b.literal ⟨k.val-1, (Nat.sub_le ..).trans_lt k.isLt⟩)
        (b.literal ⟨k.val-2, (Nat.sub_le ..).trans_lt k.isLt⟩))⟩

theorem TermQuery.product_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (a b : TermQuery) (x y : Option (List α))
    (hx : a.Matches t pos name x) (hy : b.Matches t pos name y)
    (lx : (x.getD []).length ≤ 2) (ly : (y.getD []).length ≤ 2) :
    (a.product b).Matches t pos name (x.bind (fun p => y.map (p ++ ·))) := by
  cases x with
  | none =>
    change a.arity.eval t pos = 0 at hx
    simp [TermQuery.Matches, TermQuery.product, Query.eval, Arith.eval, hx]
  | some x =>
    cases y with
    | none =>
      change b.arity.eval t pos = 0 at hy
      simp [TermQuery.Matches, TermQuery.product, Query.eval, Arith.eval, hy]
    | some y =>
      obtain ⟨xp, _, arityX, fieldsX⟩ := hx
      obtain ⟨yp, _, arityY, fieldsY⟩ := hy
      change x.length ≤ 2 at lx
      change y.length ≤ 2 at ly
      refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
      · change Arith.eval .mul (Arith.eval .mul ((lessQuery (smallQuery 0) a.arity).eval t pos)
            ((lessQuery (smallQuery 0) b.arity).eval t pos))
            (Arith.eval .add (a.arity.eval t pos) (b.arity.eval t pos)) = _
        simp [lessQuery_eval, arityX, arityY, xp, yp, Arith.eval]
      · intro k v h
        have leftBound : (lessQuery (smallQuery k.val) a.arity).eval t pos ≤ 1 := by
          rw [lessQuery_eval]
          exact Bool.toNat_le _
        have lenBound : (eqQuery a.arity (smallQuery 1)).eval t pos ≤ 1 := by
          rw [eqQuery_eval]
          exact Bool.toNat_le _
        change (chooseQuery (lessQuery (smallQuery k.val) a.arity) (a.literal k)
          (chooseQuery (eqQuery a.arity (smallQuery 1))
            (b.literal ⟨k.val-1, _⟩) (b.literal ⟨k.val-2, _⟩))).eval t pos = _
        rw [chooseQuery_eval _ _ _ _ _ leftBound, chooseQuery_eval _ _ _ _ _ lenBound]
        by_cases eq : k.val < x.length
        · rw [List.getElem?_append_left eq] at h
          simpa [lessQuery_eval, arityX, eq] using fieldsX k v h
        · rw [List.getElem?_append_right (Nat.le_of_not_gt eq)] at h
          have len : x.length = 1 ∨ x.length = 2 := by omega
          rcases len with h1 | h2
          · have right := fieldsY ⟨k.val-1, (Nat.sub_le ..).trans_lt k.isLt⟩ v
                (by simpa only [h1] using h)
            have nk : ¬k.val < 1 := by omega
            simpa [lessQuery_eval, smallQuery_eval, arityX, h1, nk, eqQuery_eval] using right
          · have right := fieldsY ⟨k.val-2, (Nat.sub_le ..).trans_lt k.isLt⟩ v
                (by simpa only [h2] using h)
            have nk : ¬k.val < 2 := by omega
            simpa [lessQuery_eval, smallQuery_eval, arityX, h2, nk, eqQuery_eval] using right

open SerializedSeedPhase in
@[no_expose] def phaseTermQuery (width clock wire rotation : Query) (axis : Axis) (term : Fin 9) :
    TermQuery :=
  let live := lessQuery (smallQuery term.val) (phaseCountQuery rotation axis)
  ⟨.arithAt .mul live (smallQuery (if term.val = 0 then 1 else 2)),
    fun k => phaseWireQuery width clock wire axis term ⟨k.val%2, by omega⟩⟩

open SerializedSeedPhase in
theorem phaseTermQuery_matches {n : ℕ} (l : Seed.Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 9) (width clock wire rotation : Query) (t : Input) (pos : ℕ)
    (w : width.eval t pos = n) (c : clock.eval t pos = j) (port : wire.eval t pos = q.val)
    (r : rotation.eval t pos = rotationCode (l.rotation q)) :
    (phaseTermQuery width clock wire rotation axis term).Matches t pos wireName
      ((Seed.phase l j (q,axis))[term.val]?) := by
  have length := phaseCountQuery_correct l j q axis rotation t pos r
  have arity : (phaseTermQuery width clock wire rotation axis term).arity.eval t pos =
      if term.val < (Seed.phase l j (q,axis)).length then (if term.val = 0 then 1 else 2) else 0 := by
    unfold phaseTermQuery
    change Arith.eval .mul ((lessQuery (smallQuery term.val) (phaseCountQuery rotation axis)).eval t pos)
      ((smallQuery (if term.val = 0 then 1 else 2)).eval t pos) = _
    rw [lessQuery_eval, smallQuery_eval, smallQuery_eval, length]
    by_cases hit : term.val < (Seed.phase l j (q,axis)).length <;> simp [hit, Arith.eval]
  cases eq : (Seed.phase l j (q,axis))[term.val]? with
  | none =>
    simp [TermQuery.Matches, arity, List.getElem?_eq_none_iff.mp eq]
  | some xs =>
    have bound := (List.getElem?_eq_some_iff.mp eq).1
    have template : xs.length = if term.val = 0 then 1 else 2 := by
      rw [Seed.phase, switchPhase_chart] at eq
      by_cases tz : term.val = 0
      · simp [tz, lit] at eq
        simp [tz, ← eq]
      · have deep : 1 ≤ term.val := by omega
        have cut : ([[Wire.write j (q, axis)]] : Poly (Wire n)).length ≤ term.val := by simpa using deep
        change (([[Wire.write j (q, axis)]] : Poly (Wire n)) ++ _)[term.val]? = _ at eq
        rw [List.getElem?_append_right cut] at eq
        split at eq
        · have v := (List.getElem?_eq_some_iff.mp eq).2
          rw [List.getElem_ofFn] at v
          simp [tz, ← v, switchTerm]
        · simp at eq
    refine ⟨by split at template <;> omega, by split at template <;> omega,
      by simp [arity, bound, template], ?_⟩
    intro k v h
    have lim : k.val < 2 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      split at template <;> omega
    have valid : ((Seed.phase l j (q,axis))[term.val]?.getD [])[k.val%2]? = some v := by
      simp [eq, Nat.mod_eq_of_lt lim, h]
    exact phaseWireQuery_correct l j q axis term ⟨k.val%2, by omega⟩ v valid width clock wire t pos w c port

open SerializedSeedFrame in
@[no_expose] def frameTermQuery (width clock wire rotation : Query) (axis : Axis) (term : Fin 6) :
    TermQuery :=
  let live := lessQuery (smallQuery term.val) (frameCountQuery rotation axis)
  let rowArity := ((activeFrame axis)[term.val]?.getD []).length
  let active := lessQuery (smallQuery 0) rotation
  let arity := chooseQuery active (smallQuery rowArity) (smallQuery 1)
  ⟨.arithAt .mul live arity, fun k => frameWireQuery width clock wire axis term ⟨k.val%2, by omega⟩⟩

open SerializedSeedFrame in
theorem frameTermQuery_matches {n : ℕ} (l : Seed.Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 6) (width clock wire rotation : Query) (t : Input) (pos : ℕ)
    (w : width.eval t pos = n) (c : clock.eval t pos = j) (port : wire.eval t pos = q.val)
    (r : rotation.eval t pos = rotationCode (l.rotation q)) :
    (frameTermQuery width clock wire rotation axis term).Matches t pos wireName
      ((Seed.frame l j (q,axis))[term.val]?) := by
  let arity := if l.rotation q = .identity then 1 else ((activeFrame axis)[term.val]?.getD []).length
  have count := frameCountQuery_correct l j q axis rotation t pos r
  have queryArity : (frameTermQuery width clock wire rotation axis term).arity.eval t pos =
      if term.val < (Seed.frame l j (q,axis)).length then arity else 0 := by
    unfold frameTermQuery
    change Arith.eval .mul ((lessQuery (smallQuery term.val) (frameCountQuery rotation axis)).eval t pos)
      ((chooseQuery (lessQuery (smallQuery 0) rotation) _ _).eval t pos) = _
    rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _)]
    simp only [lessQuery_eval, smallQuery_eval, count, r, arity]
    cases h : l.rotation q <;> by_cases b : term.val < (Seed.frame l j (q,axis)).length <;>
      simp [b, rotationCode, Arith.eval]
  cases eq : (Seed.frame l j (q,axis))[term.val]? with
  | none =>
    simp [TermQuery.Matches, queryArity, List.getElem?_eq_none_iff.mp eq]
  | some xs =>
    have bound := (List.getElem?_eq_some_iff.mp eq).1
    have size : xs.length = arity := by
      rw [frame_chart, List.getElem?_map] at eq
      by_cases rot : l.rotation q = .identity
      · rw [ite_eq_left rot] at eq
        cases h : ([[Role.write axis]] : List (List Role))[term.val]? with
        | none => simp [h] at eq
        | some ls =>
          have inside := (List.getElem?_eq_some_iff.mp h).1
          have zero : term.val = 0 := by simpa using inside
          have same : [Role.write axis] = ls := by simpa [zero] using h
          have ex : List.map (Role.wire j q) ls = xs := by simpa [h] using eq
          simp [← ex, ← same, arity, rot]
      · rw [ite_eq_right rot] at eq
        cases h : (activeFrame axis)[term.val]? with
        | none => simp [h] at eq
        | some ls =>
          simp [h] at eq
          simp [← eq, arity, rot, h]
    have shape : 0 < xs.length ∧ xs.length ≤ 2 := by
      by_cases rot : l.rotation q = .identity
      · simp [size, arity, rot]
      · have active : term.val < (activeFrame axis).length := by
          simpa [frame_chart, rot] using bound
        have small : 0 < ((activeFrame axis)[term.val]'active).length ∧
            ((activeFrame axis)[term.val]'active).length ≤ 2 := by
          cases axis <;> fin_cases term <;> simp [activeFrame] at active ⊢
        simpa [size, arity, rot, List.getElem?_eq_getElem active] using small
    refine ⟨shape.1, shape.2.trans (by decide), by simp [queryArity, bound, size], ?_⟩
    intro k v h
    have lim := ((List.getElem?_eq_some_iff.mp h).1).trans_le shape.2
    have valid : ((Seed.frame l j (q,axis))[term.val]?.getD [])[k.val%2]? = some v := by
      simp [eq, Nat.mod_eq_of_lt lim, h]
    exact frameWireQuery_correct l j q axis term ⟨k.val%2, by omega⟩ v valid width clock wire t pos w c port

end DepthReduction.Uniform.TerminalSeedSerialize
