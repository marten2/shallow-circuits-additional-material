module

public import DepthReduction.Uniform.TerminalBoundedTerm

/-! # Compose bounded term queries before emitting their bytes -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

def BoundedTermQuery.guard {maximum : ℕ} (enable : Query) (q : BoundedTermQuery maximum) :
    BoundedTermQuery maximum :=
  ⟨.arithAt .mul enable q.arity,q.literal⟩

theorem BoundedTermQuery.guard_matches {α : Type} {maximum : ℕ}
    (t : Input) (pos : ℕ) (name : α → ℕ) (enable : Query) (q : BoundedTermQuery maximum)
    (enableValue : Bool) (record : Option (List α))
    (flag : enable.eval t pos = enableValue.toNat) (checked : q.Matches t pos name record) :
    (q.guard enable).Matches t pos name (if enableValue then record else none) := by
  cases enableValue <;> cases record <;>
    simp_all [BoundedTermQuery.guard,BoundedTermQuery.Matches,Query.eval,Arith.eval]

@[no_expose] def BoundedTermQuery.single (q : Query) : BoundedTermQuery 1 :=
  ⟨smallQuery 1,fun _ => q⟩

theorem BoundedTermQuery.single_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (q : Query) (x : α) (value : q.eval t pos = name x) :
    (BoundedTermQuery.single q).Matches t pos name (some [x]) := by
  refine ⟨by simp,by simp,by simp [single],?_⟩
  intro i a hit
  have zero : i.val = 0 := i.isLt |> Nat.lt_one_iff.mp
  have h : x = a := by simpa [zero] using hit
  subst a
  exact value

/-- Concatenate two live term queries. Any absent operand makes the
result absent. The right operand's slot is indexed by the actual
left arity, with both operands sharing the same original request. -/
@[no_expose] def BoundedTermQuery.product {left right : ℕ}
    (a : BoundedTermQuery left) (b : BoundedTermQuery right) : BoundedTermQuery (left+right) :=
  let active := Query.arithAt .mul (lessQuery (smallQuery 0) a.arity) (lessQuery (smallQuery 0) b.arity)
  ⟨.arithAt .mul active (.arithAt .add a.arity b.arity), fun i =>
    let k := smallQuery i.val
    chooseQuery (lessQuery k a.arity) (finiteField left a.literal k)
      (finiteField right b.literal (.arithAt .sub k a.arity))⟩

theorem BoundedTermQuery.product_matches {α : Type} {left right : ℕ}
    (t : Input) (pos : ℕ) (name : α → ℕ)
    (a : BoundedTermQuery left) (b : BoundedTermQuery right)
    (x y : Option (List α)) (hx : a.Matches t pos name x) (hy : b.Matches t pos name y) :
    (a.product b).Matches t pos name (x.bind (fun p => y.map (p ++ ·))) := by
  cases x with
  | none =>
    change a.arity.eval t pos = 0 at hx
    simp [BoundedTermQuery.Matches,BoundedTermQuery.product,Query.eval,Arith.eval,hx]
  | some xs =>
    cases y with
    | none =>
      change b.arity.eval t pos = 0 at hy
      simp [BoundedTermQuery.Matches,BoundedTermQuery.product,Query.eval,Arith.eval,hy]
    | some ys =>
      obtain ⟨xp,xcap,xarity,xf⟩ := hx
      obtain ⟨yp,ycap,yarity,yf⟩ := hy
      refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
      · change Arith.eval .mul (Arith.eval .mul ((lessQuery (smallQuery 0) a.arity).eval t pos)
            ((lessQuery (smallQuery 0) b.arity).eval t pos))
            (Arith.eval .add (a.arity.eval t pos) (b.arity.eval t pos)) = _
        simp [lessQuery_eval,xarity,yarity,xp,yp,Arith.eval]
      · intro k v h
        let i := smallQuery k.val
        have flag : (lessQuery i a.arity).eval t pos ≤ 1 := by
          rw [lessQuery_eval]
          exact Bool.toNat_le _
        change (chooseQuery (lessQuery i a.arity) (finiteField left a.literal i)
          (finiteField right b.literal (.arithAt .sub i a.arity))).eval t pos = _
        rw [chooseQuery_eval _ _ _ _ _ flag,lessQuery_eval,
          show i.eval t pos = k.val from smallQuery_eval _ _ _,xarity]
        change (xs ++ ys)[k.val]? = some v at h
        by_cases inside : k.val < xs.length
        · rw [decide_eq_true inside,Bool.toNat_true,ite_eq_left rfl]
          rw [List.getElem?_append_left inside] at h
          let slot : Fin left := ⟨k.val,inside.trans_le xcap⟩
          rw [finiteField_eval _ _ _ _ slot (smallQuery_eval _ _ _)]
          exact xf slot v h
        · rw [decide_eq_false inside,Bool.toNat_false,ite_eq_right (by decide : (0:ℕ) ≠ 1)]
          rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at h
          have ok : k.val-xs.length < ys.length := (List.getElem?_eq_some_iff.mp h).1
          let slot : Fin right := ⟨k.val-xs.length,ok.trans_le ycap⟩
          have index : (Query.arithAt .sub i a.arity).eval t pos = slot.val := by
            change i.eval t pos - a.arity.eval t pos = k.val-xs.length
            rw [show i.eval t pos = k.val from smallQuery_eval _ _ _,xarity]
          rw [finiteField_eval _ _ _ _ slot index]
          exact yf slot v h

end DepthReduction.Uniform.TerminalSeedSerialize
