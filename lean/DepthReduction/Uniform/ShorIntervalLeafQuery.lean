module

public import DepthReduction.Uniform.ShorCountingReadout
public import DepthReduction.Uniform.Logspace

/-! # Fixed-counter lookup of an interval-tree literal occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open ShorCountingReadout

private structure Cursor where
  width : ℕ
  node : ℕ
  base : ℕ

private def Cursor.step (s : Cursor) : Cursor :=
  if 1 < s.width then
    if s.node < s.width-1 then {s with width := s.width/2}
    else if s.node < 2*(s.width-1) then
      ⟨s.width/2,s.node-(s.width-1),s.base+s.width/2⟩
    else {s with width := 0}
  else s

private def Cursor.answer (s : Cursor) : ℕ := if s.width = 0 then 0 else s.base+1

private theorem Cursor.step_bounds (s : Cursor) (B : ℕ) (h₁ : s.base+s.width ≤ B)
    (h₂ : s.node < 2*B) : s.step.base+s.step.width ≤ B ∧ s.step.node < 2*B := by
  unfold Cursor.step
  split <;> rename_i pos
  · split <;> rename_i left
    · exact ⟨by dsimp; omega,h₂⟩
    · split <;> dsimp <;> omega
  · exact ⟨h₁,h₂⟩

private theorem Cursor.step_stable (s : Cursor) (h : s.width ≤ 1) : s.step = s := by
  exact ite_eq_right (by omega)

private theorem Cursor.iterate_stable (s : Cursor) (h : s.width ≤ 1) (e : ℕ) :
    (Cursor.step^[e]) s = s := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply',ih,s.step_stable h]

private theorem Cursor.iterate_answer (h a q : ℕ) :
    let s := (Cursor.step^[h]) ⟨2^h,q,a⟩
    s.width ≤ 1 ∧ s.answer = (leafOfWire h a q).elim 0 (·+1) := by
  induction h generalizing a q with
  | zero => simp [Cursor.answer,leafOfWire]
  | succ h ih =>
    have p : 0 < 2^h := by positivity
    have cn : nodes h = 2^h*2-1 := by have hn := nodes_formula h; rw [pow_succ] at hn; omega
    rw [Function.iterate_succ_apply]
    have double : 2^(h+1)/2 = 2^h := by rw [pow_succ]; simp
    have pos : 1 < 2^(h+1) := by rw [pow_succ]; omega
    have l (b : ℕ) : b < 2^(h+1)-1 ↔ b < nodes h := by rw [pow_succ,cn]
    have r (b : ℕ) : b < 2*(2^(h+1)-1) ↔ b < nodes h+nodes h := by rw [pow_succ,cn]; omega
    change let s := Cursor.step^[h] (Cursor.step ⟨2^(h+1),q,a⟩)
      s.width ≤ 1 ∧ s.answer = (leafOfWire (h+1) a q).elim 0 (·+1)
    by_cases left : q < nodes h
    · simpa only [Cursor.step,pos,l,r,ite_true,left,double,leafOfWire] using ih a q
    · by_cases right : q < nodes h+nodes h
      · have flat : Cursor.step ⟨2^(h+1),q,a⟩ = ⟨2^h,q-nodes h,a+2^h⟩ := by
          have nodeWidth : 2^(h+1)-1 = nodes h := by rw [pow_succ,cn]
          simp [Cursor.step,pos,nodeWidth,left,show q < 2*nodes h from by omega,double]
        rw [flat]
        simpa only [leafOfWire,ite_eq_right left,ite_eq_left right] using ih (a+2^h) (q-nodes h)
      · have flat : Cursor.step ⟨2^(h+1),q,a⟩ = ⟨0,q,a⟩ := by
          simp only [Cursor.step,pos,l,r,ite_true,ite_false,left,right]
        rw [flat,Cursor.iterate_stable _ (show 0 ≤ 1 by decide)]
        simp [Cursor.answer,leafOfWire,left,right]

/-- Registers 1, 2, and 3 store subtree width, local postorder index,
and the first leaf of the subtree. A zero width marks an internal wire. -/
private def leafTick : Code 4 :=
  .branch (.arith .less (.const 1) (.reg 1))
    (.branch (.arith .less (.reg 2) (.arith .sub (.reg 1) (.const 1)))
      (.set 1 (.arith .div (.reg 1) (.const 2)))
      (.branch (.arith .less (.reg 2) (.arith .mul (.const 2) (.arith .sub (.reg 1) (.const 1))))
        (.seq (.set 2 (.arith .sub (.reg 2) (.arith .sub (.reg 1) (.const 1))))
          (.seq (.set 1 (.arith .div (.reg 1) (.const 2)))
            (.set 3 (.arith .add (.reg 3) (.reg 1)))))
        (.set 1 (.const 0)))) .skip

private def leafMachine : CounterMachine := ⟨3,1,
  .seq (.set 1 .length) (.seq (.set 2 .position)
    (.seq (.repeat .length leafTick)
      (.branch (.reg 1) (.set 0 (.arith .add (.reg 3) (.const 1))) .skip)))⟩

/-- On tape length `2^h`, query a postorder slot. The answer is zero for an
internal wire or one plus a leaf's left-to-right index. The tape bits are ignored. -/
@[no_expose] def postorderLeaf : Query := .counter leafMachine

private def Cursor.Rel {cap : ℕ} (s : Cursor) (r : Fin 4 → Fin cap) : Prop :=
  (r 0).val = 0 ∧ (r 1).val = s.width ∧ (r 2).val = s.node ∧ (r 3).val = s.base

private theorem leafTick_run {cap : ℕ} (t : Input) (i : ℕ) (c : 2 < cap)
    (s : Cursor) (r : Fin 4 → Fin cap) (rel : s.Rel r)
    (hb : s.base+s.width < cap) (hn : s.node < cap) (hd : 2*s.width < cap) :
    s.step.Rel (leafTick.run (by omega : 0 < cap) t i r) := by
  have one : 1 < cap := by omega
  have oneTest : ((.arith .less (.const 1) (.reg 1) : Expr 4).eval (by omega : 0 < cap) t i r).val =
      if 1 < s.width then 1 else 0 := by
    simp only [Expr.eval,Arith.eval,rel.2.1,Nat.mod_eq_of_lt one]
    split <;> simp [Nat.mod_eq_of_lt one]
  have minus : s.width-1 < cap := by omega
  have half : s.width/2 < cap := by omega
  have halfSum : s.base+s.width/2 < cap := by omega
  have reduced : s.node-(s.width-1) < cap := by omega
  have double : 2*(s.width-1) < cap := by omega
  have left (h : s.node < s.width-1) :
      ((.arith .less (.reg 2) (.arith .sub (.reg 1) (.const 1)) : Expr 4).eval
        (by omega : 0 < cap) t i r).val = 1 := by
    simp [Expr.eval,Arith.eval,rel.2.1,rel.2.2.1,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt minus,h]
  have nleft (h : ¬s.node < s.width-1) :
      ((.arith .less (.reg 2) (.arith .sub (.reg 1) (.const 1)) : Expr 4).eval
        (by omega : 0 < cap) t i r).val = 0 := by
    simp [Expr.eval,Arith.eval,rel.2.1,rel.2.2.1,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt minus,h]
  have right : ((.arith .less (.reg 2) (.arith .mul (.const 2) (.arith .sub (.reg 1) (.const 1))) : Expr 4).eval
      (by omega : 0 < cap) t i r).val = (if s.node < 2*(s.width-1) then 1 else 0) := by
    simp only [Expr.eval,Arith.eval,rel.2.1,rel.2.2.1,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt c,
      Nat.mod_eq_of_lt minus,Nat.mod_eq_of_lt double]
    split <;> simp [Nat.mod_eq_of_lt one]
  by_cases wide : 1 < s.width
  · by_cases inLeft : s.node < s.width-1
    · simp only [Cursor.step,wide,inLeft,ite_true,leafTick,Code.run,oneTest,left inLeft,Nat.one_ne_zero,ite_false]
      simp [Cursor.Rel,Expr.eval,Arith.eval,Function.update,rel.1,rel.2.1,rel.2.2.1,rel.2.2.2,
        Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt half]
    · by_cases inRight : s.node < 2*(s.width-1)
      · simp only [Cursor.step,wide,inLeft,inRight,ite_true,ite_false,leafTick,Code.run,oneTest,
          nleft inLeft,right,Nat.one_ne_zero]
        simp [Cursor.Rel,Expr.eval,Arith.eval,Function.update,rel.1,rel.2.1,rel.2.2.1,rel.2.2.2,
          Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt minus,Nat.mod_eq_of_lt half,
          Nat.mod_eq_of_lt halfSum,Nat.mod_eq_of_lt reduced]
      · simp only [Cursor.step,wide,inLeft,inRight,ite_true,ite_false,leafTick,Code.run,oneTest,
          nleft inLeft,right,Nat.one_ne_zero]
        simp [Cursor.Rel,Expr.eval,Function.update,rel.1,rel.2.2.1,rel.2.2.2]
  · simpa only [leafTick,Code.run,oneTest,Cursor.step,wide,ite_false,ite_true] using rel

/-- Correctness uses only the tape length and reads no input bits. -/
theorem postorderLeaf_eval (t : Input) (h i : ℕ) (len : t.length = 2^h) (fit : i < nodes h) :
    postorderLeaf.eval t i = (leafOfWire h 0 i).elim 0 (·+1) := by
  let B := 2^h
  let cap := (t.length+2)^2
  have pn : 0 < B := by positivity
  have large : 2*B+2 < cap := by dsimp [cap]; rw [len]; change _ < (B+2)^2; nlinarith
  have c : 2 < cap := by omega
  let ok : 0 < cap := by omega
  let init : Fin 4 → Fin cap := fun _ => ⟨0,ok⟩
  have nodeBound : i < 2*B := by have q := nodes_formula h; rw [pow_succ] at q; dsimp [B]; omega
  let start := (Code.set 2 .position : Code 4).run ok t i ((Code.set 1 .length : Code 4).run ok t i init)
  let s : Cursor := ⟨B,i,0⟩
  have startRel : s.Rel start := by
    simp [s,start,init,Cursor.Rel,Code.run,Expr.eval,Function.update,len,← show B = 2^h from rfl,
      Nat.mod_eq_of_lt (show B < cap by omega),Nat.mod_eq_of_lt (show i < cap by omega)]
  let step := leafTick.run ok t i
  have each (j : ℕ) :
      let m := (Cursor.step^[j]) s
      m.Rel ((step^[j]) start) ∧ m.base+m.width ≤ B ∧ m.node < 2*B := by
    induction j with
    | zero => exact ⟨startRel,by simp [s],nodeBound⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨rel,base,node⟩ := ih
      have checked := leafTick_run t i c _ _ rel (by omega) (by omega) (by omega)
      exact ⟨checked,Cursor.step_bounds _ _ base node⟩
  have hB : h ≤ B := (Nat.lt_two_pow_self).le
  have fin : ((Cursor.step^[h]) s).width ≤ 1 ∧
      ((Cursor.step^[h]) s).answer = (leafOfWire h 0 i).elim 0 (·+1) := Cursor.iterate_answer h 0 i
  have same : (Cursor.step^[B]) s = (Cursor.step^[h]) s := by
    rw [show B = B-h+h by omega,Function.iterate_add_apply,Cursor.iterate_stable _ fin.1]
  obtain ⟨rel,fitBase,_⟩ := each B
  let r := (step^[B]) start
  let d := (Cursor.step^[B]) s
  have times : t.length%cap = B := by rw [len]; exact Nat.mod_eq_of_lt (by omega)
  change ((Code.branch (.reg 1) (.set 0 (.arith .add (.reg 3) (.const 1))) .skip : Code 4).run
    ok t i ((step^[t.length%cap]) start) 0).val = _
  rw [times,← fin.2,← same]
  change ((Code.branch (.reg 1) (.set 0 (.arith .add (.reg 3) (.const 1))) .skip : Code 4).run ok t i r 0).val = d.answer
  have baseRoom : d.base+1 < cap := by change d.base+d.width ≤ B at fitBase; omega
  change (r 0).val = 0 ∧ (r 1).val = d.width ∧ (r 2).val = d.node ∧ (r 3).val = d.base at rel
  simp only [Code.run,Expr.eval,Arith.eval,rel.2.1,Cursor.answer]
  by_cases dz : d.width = 0 <;>
    simp [rel.1,rel.2.1,rel.2.2.2,dz,Nat.mod_eq_of_lt (show 1 < cap by omega),Nat.mod_eq_of_lt baseRoom]

theorem postorderLeaf_workspace : ∃ C, ∀ n,
    postorderLeaf.workspaceBits n ≤ C*Nat.clog 2 (n+2) := ⟨_,postorderLeaf.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
