module

public import DepthReduction.Uniform.ShorProductCoefficientStream
public import DepthReduction.Uniform.TerminalSeedSerializeTerm

/-! # Decode arithmetic wire names using a fixed bounded counter -/

@[expose] public section

namespace DepthReduction.Uniform.PairingQueries

open TerminalSeedSerialize

private def succReg : Expr 1 := .arith .add (.reg 0) (.const 1)

private def sqrtTick : Code 1 :=
  .branch (.arith .less .position (.arith .mul succReg succReg)) .skip (.set 0 succReg)

private def sqrtCounter (degree : ℕ) : CounterMachine :=
  ⟨0,2*(degree+1),.repeat .position sqrtTick⟩

private theorem sqrtCounter_eval (degree : ℕ) (t : Input) (n : ℕ) (fit : n < (t.length+2)^degree) :
    (sqrtCounter degree).eval t n = n.sqrt := by
  let cap := (sqrtCounter degree).capacity t.length
  let q := (t.length+2)^degree
  have qPos : 0 < q := by dsimp [q]; positivity
  have space : q*q < cap := by
    change (t.length+2)^degree * (t.length+2)^degree < (t.length+2)^(2*(degree+1)+1)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have large : q < cap := (Nat.le_mul_of_pos_left _ qPos).trans_lt space
  have pos : n < cap := fit.trans large
  have one : 1 < cap := (Nat.succ_le_of_lt qPos).trans_lt large
  let hp := (sqrtCounter degree).capacity_pos t.length
  let start : Fin 1 → Fin cap := fun _ => ⟨0,hp⟩
  let step := sqrtTick.run hp t n
  have tick (r : Fin 1 → Fin cap) (h : (r 0).val ≤ n.sqrt) :
      (step r 0).val = if n < ((r 0).val+1)^2 then (r 0).val else (r 0).val+1 := by
    have succFits : (r 0).val+1 ≤ q := by
      have hroot := Nat.sqrt_le_self n
      change n < q at fit
      omega
    have prodFits : ((r 0).val+1)*((r 0).val+1) < cap :=
      (Nat.mul_le_mul succFits succFits).trans_lt space
    have next : (succReg.eval hp t n r).val = (r 0).val+1 := by
      change ((r 0).val + 1%cap)%cap = _
      rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt (succFits.trans_lt large)]
    have test : ((Expr.arith .less .position (.arith .mul succReg succReg)).eval hp t n r).val =
        if n < ((r 0).val+1)^2 then 1 else 0 := by
      change ((if n%cap < (((succReg.eval hp t n r).val * (succReg.eval hp t n r).val)%cap)
        then 1 else 0) : ℕ)%cap = _
      rw [next,Nat.mod_eq_of_lt pos,Nat.mod_eq_of_lt prodFits,pow_two]
      split <;> simp [Nat.mod_eq_of_lt one]
    change ((Code.branch _ .skip (.set 0 succReg)).run hp t n r 0).val = _
    rw [Code.run,test]
    by_cases ahead : n < ((r 0).val+1)^2
    · simp [ahead,Code.run]
    · simp [ahead,Code.run,next]
  have loop (i : ℕ) : ((step^[i] start) 0).val = min i n.sqrt := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',tick _ (ih.symm ▸ min_le_right _ _),ih]
      by_cases advancing : i < n.sqrt
      · have le : i+1 ≤ n.sqrt := by omega
        have sq : (i+1)^2 ≤ n := (Nat.pow_le_pow_left le _).trans (by simpa only [pow_two] using Nat.sqrt_le n)
        rw [min_eq_left advancing.le,min_eq_left le,ite_eq_right (Nat.not_lt.mpr sq)]
      · rw [min_eq_right (by omega),min_eq_right (by omega)]
        have sq : n < (n.sqrt+1)^2 := by simpa only [pow_two] using Nat.lt_succ_sqrt n
        rw [ite_eq_left sq]
  change ((step^[n%cap] start) 0).val = _
  rw [Nat.mod_eq_of_lt pos,loop,min_eq_right (Nat.sqrt_le_self n)]

/-- Take the floor square root of any bounded query value, recomputed
on demand. -/
@[no_expose] def sqrtAt (value : Query) : Query := .reindex (.counter (sqrtCounter value.outputDegree)) value

theorem sqrtAt_eval (value : Query) (t : Input) (i : ℕ) :
    (sqrtAt value).eval t i = (value.eval t i).sqrt :=
  sqrtCounter_eval _ _ _ (value.eval_lt t i)

private def remainder (value : Query) : Query :=
  .arithAt .sub value (.arithAt .mul (sqrtAt value) (sqrtAt value))

@[no_expose] def firstAt (value : Query) : Query :=
  chooseQuery (lessQuery (remainder value) (sqrtAt value)) (remainder value) (sqrtAt value)

@[no_expose] def secondAt (value : Query) : Query :=
  chooseQuery (lessQuery (remainder value) (sqrtAt value)) (sqrtAt value)
    (.arithAt .sub (remainder value) (sqrtAt value))

private theorem decoded (value : Query) (t : Input) (i : ℕ) :
    (firstAt value).eval t i = (Nat.unpair (value.eval t i)).1 ∧
    (secondAt value).eval t i = (Nat.unpair (value.eval t i)).2 := by
  let s := (value.eval t i).sqrt
  let r := value.eval t i - s*s
  let tag := lessQuery (remainder value) (sqrtAt value)
  have rs : (remainder value).eval t i = r := by
    change value.eval t i - ((sqrtAt value).eval t i)*((sqrtAt value).eval t i) = _
    rw [sqrtAt_eval]
  have sf : (sqrtAt value).eval t i = s := sqrtAt_eval _ _ _
  have tv : tag.eval t i = (decide (r < s)).toNat := by rw [lessQuery_eval,rs,sf]
  have tb : tag.eval t i ≤ 1 := tv ▸ Bool.toNat_le _
  rw [firstAt,secondAt,chooseQuery_eval _ _ _ _ _ tb,chooseQuery_eval _ _ _ _ _ tb,tv,rs,sf]
  change _ = (if r < s then (r,s) else (s,r-s)).1 ∧
    _ = (if r < s then (r,s) else (s,r-s)).2
  have sub : (Query.arithAt .sub (remainder value) (sqrtAt value)).eval t i = r-s := by
    change (remainder value).eval t i - (sqrtAt value).eval t i = _
    rw [rs,sf]
  rw [sub]
  by_cases h : r < s <;> simp [h]

theorem firstAt_eval (value : Query) (t : Input) (i : ℕ) :
    (firstAt value).eval t i = (Nat.unpair (value.eval t i)).1 :=
  (decoded value t i).1

theorem secondAt_eval (value : Query) (t : Input) (i : ℕ) :
    (secondAt value).eval t i = (Nat.unpair (value.eval t i)).2 :=
  (decoded value t i).2

theorem unpair_workspace (value : Query) :
    ∃ C, ∀ n, (firstAt value).workspaceBits n + (secondAt value).workspaceBits n ≤ C*Nat.clog 2 (n+2) := by
  let a := firstAt value
  let b := secondAt value
  refine ⟨a.workWords*a.workDegree+b.workWords*b.workDegree,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (a.workspaceBits_le n) (b.workspaceBits_le n)

end DepthReduction.Uniform.PairingQueries
