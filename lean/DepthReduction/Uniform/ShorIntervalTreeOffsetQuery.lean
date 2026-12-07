module

public import DepthReduction.Uniform.ShorIntervalTreeClock
public import DepthReduction.Uniform.Logspace

/-! # Fixed-counter access to the postorder subtree base -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalTreeClock

open ShorCountingReadout

private structure Cursor where
  width : ℕ
  sites : ℕ
  rank : ℕ
  offset : ℕ

private def Cursor.next (x : Cursor) : Cursor :=
  if 1 < x.sites then
    let w := x.width/2
    let s := x.sites/2
    if x.rank < s then ⟨w,s,x.rank,x.offset⟩
    else ⟨w,s,x.rank-s,x.offset+(2*w-1)⟩
  else x

private def Cursor.bounded (B : ℕ) (x : Cursor) : Prop :=
  x.offset+2*x.width ≤ 2*B ∧ x.sites ≤ B ∧ x.rank ≤ B

private theorem Cursor.bounded_next (B : ℕ) (x : Cursor) (h : x.bounded B) :
    x.next.bounded B := by
  unfold Cursor.next
  split
  · dsimp only
    split <;> rcases h with ⟨a,b,c⟩ <;> dsimp [Cursor.bounded] <;> omega
  · exact h

private theorem Cursor.frozen (x : Cursor) (h : x.sites = 1) (n : ℕ) :
    (Cursor.next^[n]) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [Cursor.next,h]

private theorem Cursor.finish (d p j a : ℕ) :
    let x := (Cursor.next^[p]) ⟨2^(d+1+p),2^p,j,a⟩
    x.offset = a+subtreeOffset d p j ∧ x.sites = 1 := by
  induction p generalizing j a with
  | zero => simp [subtreeOffset]
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    have spos : 1 < 2^(p+1) := Nat.one_lt_two_pow (by omega)
    have w : 2^(d+1+(p+1))/2 = 2^(d+1+p) := by
      rw [show d+1+(p+1) = (d+1+p)+1 by omega,pow_succ]
      simp
    have s : 2^(p+1)/2=2^p := by rw [pow_succ]; simp
    have n : 2 * 2^(d+1+p)-1 = nodes (d+1+p) := by
      have eq := nodes_formula (d+1+p)
      rw [pow_succ,Nat.mul_comm] at eq
      omega
    by_cases isLeft : j < 2^p
    · simpa only [Cursor.next,spos,ite_true,w,s,isLeft,subtreeOffset] using ih j a
    · have eq : Cursor.next ⟨2^(d+1+(p+1)),2^(p+1),j,a⟩ =
          ⟨2^(d+1+p),2^p,j-2^p,a+nodes (d+1+p)⟩ := by
        simp only [Cursor.next,spos,ite_true,w,s,isLeft,ite_false,n]
      rw [eq]
      simpa only [subtreeOffset,ite_eq_right isLeft,Nat.add_assoc]
        using ih (j-2^p) (a+nodes (d+1+p))

/-- Halve the current leaf width and level size, and skip the left tree
when descending to the right. The offset counter accumulates all skipped
postorder nodes. -/
private def offsetStep : Code 4 :=
  .branch (.arith .less (.const 1) (.reg 2))
    (.seq (.set 1 (.arith .div (.reg 1) (.const 2)))
      (.seq (.set 2 (.arith .div (.reg 2) (.const 2)))
        (.branch (.arith .less (.reg 3) (.reg 2)) .skip
          (.seq (.set 3 (.arith .sub (.reg 3) (.reg 2)))
            (.set 0 (.arith .add (.reg 0) (.arith .sub (.arith .mul (.const 2) (.reg 1)) (.const 1))))))))
    .skip

private def pack (k : Bool) : Expr 4 :=
  .arith (if k then .mod else .div) .position (.arith .add .length (.const 2))

private def offsetMachine : CounterMachine :=
  ⟨3,2,.seq (.set 1 .length) (.seq (.set 2 (pack false)) (.seq (.set 3 (pack true))
    (.repeat .length offsetStep)))⟩

/-- Use a virtual tape of length equal to the leaf count. The request
packs the number of sites on the chosen level and the site rank. -/
@[no_expose] def subtreeOffsetAt : Query := .counter offsetMachine

def offsetPosition (t : Input) (sites j : ℕ) : ℕ := (t.length+2)*sites+j

private def Cursor.rel {cap : ℕ} (x : Cursor) (r : Fin 4 → Fin cap) : Prop :=
  (r 0).val = x.offset ∧ (r 1).val = x.width ∧ (r 2).val = x.sites ∧ (r 3).val = x.rank

private theorem offsetStep_run {cap B : ℕ} (t : Input) (i : ℕ) (x : Cursor) (r : Fin 4 → Fin cap)
    (rel : x.rel r) (H : x.bounded B) (capLarge : 2*B+2 < cap) :
    x.next.rel (offsetStep.run (by omega : 0 < cap) t i r) := by
  obtain ⟨h₀,h₁,h₂⟩ := H
  obtain ⟨r₀,r₁,r₂,r₃⟩ := rel
  have small1 : 1 < cap := by omega
  have small2 : 2 < cap := by omega
  have smallW : x.width/2 < cap := by omega
  have smallS : x.sites/2 < cap := by omega
  have skipWidth : 2*(x.width/2) < cap := by omega
  have skipSub : 2*(x.width/2)-1 < cap := by omega
  have rankSmall : x.rank-x.sites/2 < cap := by omega
  have offsetSmall : x.offset+(2*(x.width/2)-1) < cap := by omega
  by_cases many : 1 < x.sites
  · by_cases left : x.rank < x.sites/2
    · simp [offsetStep,Code.run,Expr.eval,Arith.eval,Cursor.next,Cursor.rel,
        Function.update, r₀,r₁,r₂,r₃,many,left,Nat.mod_eq_of_lt small1,Nat.mod_eq_of_lt small2,
        Nat.mod_eq_of_lt smallW,Nat.mod_eq_of_lt smallS]
    · simp [offsetStep,Code.run,Expr.eval,Arith.eval,Cursor.next,Cursor.rel,
        Function.update,r₀,r₁,r₂,r₃,many,left,Nat.mod_eq_of_lt small1,Nat.mod_eq_of_lt small2,
        Nat.mod_eq_of_lt smallW,Nat.mod_eq_of_lt smallS,Nat.mod_eq_of_lt skipWidth,
        Nat.mod_eq_of_lt skipSub,Nat.mod_eq_of_lt rankSmall,Nat.mod_eq_of_lt offsetSmall]
  · simp [offsetStep,Code.run,Expr.eval,Arith.eval,Cursor.next,Cursor.rel,
      r₀,r₁,r₂,r₃,many,Nat.mod_eq_of_lt small1]

theorem subtreeOffsetAt_eval (t : Input) (d p j : ℕ)
    (length : t.length = 2^(d+1+p)) (range : j < 2^p) :
    subtreeOffsetAt.eval t (offsetPosition t (2^p) j) = subtreeOffset d p j := by
  let B := t.length
  let cap := (B+2)^3
  let i := offsetPosition t (2^p) j
  have bp : 0 < B := by change 0 < t.length; rw [length]; positivity
  have mono : (B+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have big : 2*B+2 < cap := (show 2*B+2 < (B+2)^2 by nlinarith).trans_le mono
  let ok : 0 < cap := by omega
  have sb : 2^p ≤ B := by
    change 2^p ≤ t.length
    rw [length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have jB : j < B := range.trans_le sb
  have qi : i < cap := by
    change (B+2)*2^p+j < cap
    have mul := Nat.mul_le_mul_left (B+2) sb
    exact (show (B+2)*2^p+j < (B+2)^2 by nlinarith).trans_le mono
  have right : i%(B+2) = j := by
    change ((B+2)*2^p+j)%(B+2) = _
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have left : i/(B+2) = 2^p := by
    change ((B+2)*2^p+j)/(B+2) = _
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  let init : Fin 4 → Fin cap := fun _ => ⟨0,ok⟩
  let r := (Code.set 3 (pack true) : Code 4).run ok t i
    ((Code.set 2 (pack false)).run ok t i ((Code.set 1 .length).run ok t i init))
  let x : Cursor := ⟨B,2^p,j,0⟩
  have start : x.rel r := by
    simp [x,r,init,pack,Cursor.rel,Code.run,Expr.eval,Arith.eval,Function.update,
      Nat.mod_eq_of_lt (show 2<cap by omega),Nat.mod_eq_of_lt (show B<cap by omega),
      Nat.mod_eq_of_lt (show B+2<cap by omega),Nat.mod_eq_of_lt qi,left,right,
      Nat.mod_eq_of_lt (show 2^p<cap by omega),Nat.mod_eq_of_lt (show j<cap by omega),B]
  let step := offsetStep.run ok t i
  have each (k : ℕ) : ∃ y, y = (Cursor.next^[k]) x ∧
      y.rel ((step^[k]) r) ∧ y.bounded B := by
    induction k with
    | zero => exact ⟨x,rfl,start,by dsimp [Cursor.bounded,x]; omega⟩
    | succ k ih =>
      obtain ⟨y,rfl,rel,bound⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨_,rfl,offsetStep_run t i _ _ rel bound big,Cursor.bounded_next B _ bound⟩
  obtain ⟨_,rfl,valid,_⟩ := each B
  have stable : ((Cursor.next^[p]) x).sites = 1 := by
    simpa [x,B,length] using (Cursor.finish d p j 0).2
  have correct : ((Cursor.next^[p]) x).offset = subtreeOffset d p j := by
    simpa [x,B,length] using (Cursor.finish d p j 0).1
  have pB : p ≤ B := Nat.lt_two_pow_self.le.trans sb
  have same : (Cursor.next^[B]) x = (Cursor.next^[p]) x := by
    rw [show B = B-p+p by omega,Function.iterate_add_apply,Cursor.frozen _ stable]
  change ((step^[B%cap]) r 0).val = _
  rw [Nat.mod_eq_of_lt (show B<cap by omega)]
  exact valid.1.trans ((congrArg Cursor.offset same).trans correct)

theorem subtreeOffsetAt_workspace : ∃ C, ∀ n,
    subtreeOffsetAt.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,subtreeOffsetAt.workspaceBits_le⟩

private def queryConst (k : ℕ) : Query := .counter ⟨0,2,.set 0 (.const k)⟩

private theorem queryConst_eval (t : Input) (i k : ℕ) (small : k < 8) :
    (queryConst k).eval t i = k := by
  change k%(t.length+2)^3 = k
  exact Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) 3))

private def tapeLength : Query := .counter ⟨0,0,.set 0 .length⟩

@[simp] private theorem tapeLength_eval (t : Input) (i : ℕ) :
    tapeLength.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one]
  exact Nat.mod_eq_of_lt (by omega)

private def request : Query := .counter ⟨0,3,.set 0 .position⟩

private def nodeRequest : Query := .arithAt .div request (queryConst 3)
private def portSelector : Query := .arithAt .mod request (queryConst 3)
private def sitesQuery : Query :=
  .arithAt .div nodeRequest (.arithAt .add tapeLength (queryConst 2))
private def childSize : Query :=
  .arithAt .sub (.arithAt .div tapeLength sitesQuery) (queryConst 1)

/-- The three gate ports of the selected site, before the physical
row-major frame offset is added. -/
@[no_expose] def subtreePortAt : Query :=
  let L := .arithAt .less portSelector (queryConst 1)
  let P := .arithAt .less portSelector (queryConst 2)
  .arithAt .add (.reindex subtreeOffsetAt nodeRequest)
    (.arithAt .sub (.arithAt .mul
      (.arithAt .sub (queryConst 2) L) childSize) P)

def portPosition (t : Input) (sites j : ℕ) (k : Fin 3) : ℕ :=
  3*offsetPosition t sites j+k.val

theorem subtreePortAt_eval (t : Input) (d p j : ℕ) (k : Fin 3)
    (length : t.length = 2^(d+1+p)) (range : j < 2^p) :
    subtreePortAt.eval t (portPosition t (2^p) j k) = subtreeOffset d p j + localPort d k := by
  let q := offsetPosition t (2^p) j
  let i := portPosition t (2^p) j k
  let B := t.length
  have sites_fit : 2^p ≤ B := by
    change 2^p ≤ t.length
    rw [length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have jp : j < B := range.trans_le sites_fit
  have qFit : q < (B+2)^2 := by
    have hm := Nat.mul_le_mul_left (B+2) sites_fit
    change (B+2)*2^p+j < (B+2)^2
    nlinarith
  have size : i < (B+2)^4 := by
    have width_bound : 3*(B+2)^2 ≤ (B+2)^4 := by
      rw [show (B+2)^4=(B+2)^2*(B+2)^2 by ring]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have clk := k.isLt
    change 3*q+k.val < _
    omega
  have ri : request.eval t i = i := Nat.mod_eq_of_lt size
  have Q : nodeRequest.eval t i = q := by
    simp only [nodeRequest, Query.eval, Arith.eval, ri, queryConst_eval _ _ 3 (by decide)]
    change (3*q+k.val)/3 = q
    have div := Nat.div_eq_of_lt k.isLt
    rw [Nat.mul_add_div (by decide),div,Nat.add_zero]
  have port : portSelector.eval t i = k.val := by
    simp only [portSelector, Query.eval, Arith.eval, ri, queryConst_eval _ _ 3 (by decide)]
    change (3*q+k.val)%3 = k.val
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]
  have ss : sitesQuery.eval t i = 2^p := by
    simp only [sitesQuery,Query.eval,Arith.eval,Q,tapeLength_eval,queryConst_eval _ _ 2 (by decide)]
    change ((B+2)*2^p+j)/(B+2) = 2^p
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have ch : childSize.eval t i = nodes d := by
    simp only [childSize,Query.eval,Arith.eval,tapeLength_eval,ss,queryConst_eval _ _ 1 (by decide)]
    rw [length,pow_add,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have eq := nodes_formula d
    omega
  have off : subtreeOffsetAt.eval t q = subtreeOffset d p j := subtreeOffsetAt_eval _ _ _ _ length range
  change subtreePortAt.eval t i = _
  simp only [subtreePortAt,Query.eval,Arith.eval,Q,off,port,ch,
    queryConst_eval _ _ 1 (by decide),queryConst_eval _ _ 2 (by decide)]
  fin_cases k <;> simp [localPort] <;> omega

theorem subtreePortAt_workspace : ∃ C, ∀ n,
    subtreePortAt.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,subtreePortAt.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalTreeClock
