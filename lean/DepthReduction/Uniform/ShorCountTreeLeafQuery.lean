module

public import DepthReduction.Uniform.ShorCountTreeAddress

/-! # Leaf addresses in the balanced count tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

private structure Walker where
  height : ℕ
  rank : ℕ
  base : ℕ

private noncomputable def Walker.next (x : Walker) : Walker :=
  match x.height with
  | 0 => x
  | h+1 =>
    let base := x.base + (2^(h+1)+1)
    if x.rank < 2^h then ⟨h,x.rank,base⟩
    else ⟨h,x.rank-2^h,base+physicalWidth h⟩

private def Walker.fits (h : ℕ) (x : Walker) : Prop :=
  x.height ≤ h ∧ x.rank < 2^x.height ∧ x.base+physicalWidth x.height ≤ physicalWidth h

private theorem Walker.next_fits (h : ℕ) (x : Walker) (fit : x.fits h) :
    x.next.fits h := by
  rcases x with ⟨_ | d,j,a⟩
  · exact fit
  · have wd := physicalWidth_succ d
    rw [size_pow] at wd
    have grow : 2^(d+1)+1 ≤ 3*(2^d)^2+8*2^d+4 := by rw [pow_succ]; omega
    obtain ⟨dh,jr,aw⟩ := fit
    change d+1 ≤ h at dh
    change j < 2^(d+1) at jr
    change a+physicalWidth (d+1) ≤ physicalWidth h at aw
    simp only [Walker.next]
    by_cases left : j < 2^d
    · simp only [left,ite_true,Walker.fits]
      rw [wd] at aw
      exact ⟨by omega,trivial,by omega⟩
    · simp only [left,ite_false,Walker.fits]
      rw [pow_succ] at jr
      rw [wd] at aw
      exact ⟨by omega,by omega,by omega⟩

private theorem Walker.frozen (x : Walker) (hz : x.height = 0) (n : ℕ) :
    (Walker.next^[n]) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [Walker.next,hz]

private theorem Walker.finish (d j a : ℕ) :
    let x := (Walker.next^[d]) ⟨d,j,a⟩
    x.height = 0 ∧ x.base+2 = a+inputIndex d j := by
  induction d generalizing j a with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases left : j < 2^d
    · simp only [Walker.next,left,ite_true,inputIndex,size_pow]
      simpa only [left,ite_true,Nat.add_assoc] using ih j (a+(2^(d+1)+1))
    · simp only [Walker.next,left,ite_false,inputIndex,size_pow]
      simpa only [left,ite_false,Nat.add_assoc] using
        ih (j-2^d) (a+(2^(d+1)+1)+physicalWidth d)

private def strideExpr : Expr 4 :=
  let n := Expr.reg 1
  let h := Expr.reg 2
  .arith .div (.arith .sub
    (.arith .add (.arith .mul (.const 3) (.arith .mul n n))
      (.arith .mul (.arith .add (.arith .mul (.const 8) h) (.const 25)) n))
    (.const 8)) (.const 2)

private def walkStep : Code 4 :=
  .branch (.arith .less (.const 1) (.reg 1))
    (.seq (.set 0 (.arith .add (.reg 0) (.arith .add (.reg 1) (.const 1))))
      (.seq (.set 1 (.arith .div (.reg 1) (.const 2)))
        (.seq (.set 2 (.arith .sub (.reg 2) (.const 1)))
          (.branch (.arith .less (.reg 3) (.reg 1)) .skip
            (.seq (.set 3 (.arith .sub (.reg 3) (.reg 1)))
              (.set 0 (.arith .add (.reg 0) strideExpr)))))))
    .skip

private def readCoordinate (op : Arith) : Expr 4 :=
  .arith op .position (.arith .add .length (.const 2))

private def leafMachine : CounterMachine :=
  ⟨3,11,.seq (.set 1 .length)
    (.seq (.set 2 (readCoordinate .div))
      (.seq (.set 3 (readCoordinate .mod))
        (.seq (.repeat .length walkStep) (.set 0 (.arith .add (.reg 0) (.const 2))))))⟩

/-- Virtual tape length is the number of padded leaves. The request
packs tree height and leaf rank in base length plus two. -/
@[no_expose] def leafAddressAt : Query := .counter leafMachine

def leafRequest (t : Input) (height rank : ℕ) : ℕ := (t.length+2)*height+rank

private def Walker.rel {cap : ℕ} (x : Walker) (r : Fin 4 → Fin cap) : Prop :=
  (r 0).val = x.base ∧ (r 1).val = 2^x.height ∧ (r 2).val = x.height ∧ (r 3).val = x.rank

private theorem walkStep_run {cap D : ℕ} (t : Input) (i : ℕ) (x : Walker) (r : Fin 4 → Fin cap)
    (rel : x.rel r) (fit : x.fits D) (big : 1000*(2^D+1)^4 < cap) :
    x.next.rel (walkStep.run (by omega : 0 < cap) t i r) := by
  rcases x with ⟨_ | d,j,a⟩
  · have one : 1 < cap := by
      have p := Nat.one_le_pow 4 (2^D+1) (by positivity)
      omega
    have rz : (r 1).val = 1 := rel.2.1
    simpa [walkStep,Walker.next,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt one,rz] using rel
  · obtain ⟨dh,jr,aw⟩ := fit
    obtain ⟨r0,r1,r2,r3⟩ := rel
    change d+1 ≤ D at dh
    change j < 2^(d+1) at jr
    change a+physicalWidth (d+1) ≤ physicalWidth D at aw
    change (r 0).val = a at r0
    change (r 1).val = 2^(d+1) at r1
    change (r 2).val = d+1 at r2
    change (r 3).val = j at r3
    let B := 2^D
    have bp : 0 < B := by dsimp [B]; positivity
    have capPos : 1000*(B+1)^4 < cap := big
    have lin : B+1 ≤ (B+1)^4 := Nat.le_self_pow (by decide) _
    have sq : (B+1)^2 ≤ (B+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have wide : 100*B^4 ≤ 100*(B+1)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hB : d+1 ≤ B := dh.trans Nat.lt_two_pow_self.le
    have wB : 2^(d+1) ≤ B := Nat.pow_le_pow_right (by decide) dh
    have wd : 2^d ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ d)).trans wB
    have body : physicalWidth D ≤ 100*B^4 := by simpa only [size_pow,B] using physicalWidth_le D
    have one : 1 < cap := by omega
    have two : 2 < cap := by omega
    have three : 3 < cap := by omega
    have eight : 8 < cap := by omega
    have twentyFive : 25 < cap := by omega
    have rank : j-2^d < cap := by omega
    have hg : d < cap := by omega
    have wNext : 2^d < cap := by omega
    have parent : 2^(d+1)+1 < cap := by omega
    have offset : a+(2^(d+1)+1) < cap := by omega
    have powBound : (2^d)*(2^d) ≤ (B+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have powLt : (2^d)*(2^d) < cap := by omega
    have c3 : 3*((2^d)*(2^d)) < cap := by omega
    have c8 : 8*d < cap := by omega
    have c25 : 8*d+25 < cap := by omega
    have mono : (8*d+25)*2^d ≤ 25*(B+1)^2 := by
      rw [pow_two,← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    have product : (8*d+25)*2^d < cap := by omega
    have sum : 3*((2^d)*(2^d)) + (8*d+25)*2^d < cap := by omega
    have sub : 3*((2^d)*(2^d)) + (8*d+25)*2^d - 8 < cap := by omega
    have formula : (3*((2^d)*(2^d)) + (8*d+25)*2^d - 8)/2 = physicalWidth d := by
      have f := physicalWidth_formula d
      rw [pow_two] at f
      rw [← f,Nat.add_sub_cancel]
      omega
    have x : 1 < 2^(d+1) := Nat.one_lt_two_pow (by omega)
    have half : 2^(d+1)/2 = 2^d := by rw [pow_succ]; simp
    by_cases left : j < 2^d
    · simp [Walker.next,Walker.rel,walkStep,Code.run,Expr.eval,Arith.eval,
        Function.update,r0,r1,r2,r3,x,half,left,
        Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt wNext,
        Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt parent,Nat.mod_eq_of_lt offset]
    · have off : a+(2^(d+1)+1)+physicalWidth d < cap := by
        have grow : 2^(d+1)+1 ≤ 3*(2^d)^2+8*2^d+4 := by rw [pow_succ]; omega
        rw [physicalWidth_succ,size_pow] at aw
        omega
      simp [Walker.next,Walker.rel,walkStep,strideExpr,Code.run,Expr.eval,Arith.eval,
        Function.update,r0,r1,r2,r3,x,half,left,
        Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt three,Nat.mod_eq_of_lt eight,
        Nat.mod_eq_of_lt twentyFive,Nat.mod_eq_of_lt wNext,Nat.mod_eq_of_lt hg,
        Nat.mod_eq_of_lt parent,Nat.mod_eq_of_lt offset,Nat.mod_eq_of_lt rank,
        Nat.mod_eq_of_lt powLt,
        Nat.mod_eq_of_lt c3,Nat.mod_eq_of_lt c8,Nat.mod_eq_of_lt c25,
        Nat.mod_eq_of_lt product,Nat.mod_eq_of_lt sum,
        Nat.mod_eq_of_lt sub,formula,Nat.mod_eq_of_lt (by omega : physicalWidth d<cap),
        Nat.mod_eq_of_lt off]

theorem leafAddressAt_eval (t : Input) (d j : ℕ) (len : t.length = 2^d) (range : j < 2^d) :
    leafAddressAt.eval t (leafRequest t d j) = inputIndex d j := by
  let B := t.length
  let cap := (B+2)^12
  let i := leafRequest t d j
  have Bpos : 0 < B := by dsimp [B]; rw [len]; positivity
  have big : 1000*(2^d+1)^4 < cap := by
    change 1000*(2^d+1)^4 < (t.length+2)^12
    rw [← len,show (12:ℕ) = 8+4 by decide,pow_add]
    have eq : 1000 < (3:ℕ)^8 := by decide
    calc
      _ ≤ 1000*(t.length+2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < _ := Nat.mul_lt_mul_of_pos_right (eq.trans_le (Nat.pow_le_pow_left (by dsimp [B] at Bpos; omega) _)) (by positivity)
  let ok : 0 < cap := by omega
  have dB : d ≤ B := by dsimp only [B]; rw [len]; exact Nat.lt_two_pow_self.le
  have jB : j < B := by dsimp only [B]; rw [len]; exact range
  have C : (B+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have qc : i < cap := by
    change (B+2)*d+j < cap
    have k := Nat.mul_le_mul_left (B+2) dB
    exact (show (B+2)*d+j < (B+2)^2 by nlinarith).trans_le C
  have left : i/(B+2) = d := by
    change ((B+2)*d+j)/(B+2) = _
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have right : i%(B+2) = j := by
    change ((B+2)*d+j)%(B+2) = _
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have plain : B+2 < cap := (show B+2 < (B+2)^2 by nlinarith).trans_le C
  let init : Fin 4 → Fin cap := fun _ => ⟨0,ok⟩
  let r := (Code.set 3 (readCoordinate .mod) : Code 4).run ok t i
    ((Code.set 2 (readCoordinate .div)).run ok t i ((Code.set 1 .length).run ok t i init))
  let x : Walker := ⟨d,j,0⟩
  have lenSmall : 2^d < cap := by rw [← len]; exact lt_trans (by omega : B<B+2) plain
  have plusSmall : 2^d+2 < cap := by rw [← len]; exact plain
  have l : i/(2^d+2) = d := by rw [← len]; exact left
  have r' : i%(2^d+2) = j := by rw [← len]; exact right
  have start : x.rel r := by
    simp [x,r,init,readCoordinate,Walker.rel,Code.run,Expr.eval,Arith.eval,Function.update,
      Nat.mod_eq_of_lt (show 2<cap by omega),Nat.mod_eq_of_lt lenSmall,
      Nat.mod_eq_of_lt plusSmall,Nat.mod_eq_of_lt qc,l,r',
      Nat.mod_eq_of_lt (show d<cap by omega),Nat.mod_eq_of_lt (show j<cap by omega),len]
  let step := walkStep.run ok t i
  have each (k : ℕ) : ∃ y, y = (Walker.next^[k]) x ∧ y.rel ((step^[k]) r) ∧ y.fits d := by
    induction k with
    | zero => exact ⟨x,rfl,start,⟨le_rfl,range,by simp [x]⟩⟩
    | succ k ih =>
      obtain ⟨y,rfl,rel,fit⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨_,rfl,walkStep_run t i _ _ rel fit big,Walker.next_fits d _ fit⟩
  obtain ⟨_,rfl,valid,fit⟩ := each B
  have stable : ((Walker.next^[d]) x).height = 0 := (Walker.finish d j 0).1
  have same : (Walker.next^[B]) x = (Walker.next^[d]) x := by
    rw [show B = B-d+d by omega,Function.iterate_add_apply,Walker.frozen _ stable]
  have correct : ((Walker.next^[B]) x).base+2 = inputIndex d j := by
    rw [same]
    simpa only [x,Nat.zero_add] using (Walker.finish d j 0).2
  have small : ((Walker.next^[B]) x).base+2 < cap := by
    have bd := fit.2.2
    have w := physicalWidth_le d
    rw [size_pow] at w
    have one : 1 ≤ (2^d+1)^4 := Nat.one_le_pow _ _ (by positivity)
    have le : (2^d)^4 ≤ (2^d+1)^4 := Nat.pow_le_pow_left (by omega) _
    omega
  have plainB : B < cap := by omega
  change ((((step^[B%cap]) r 0).val+(2%cap))%cap) = _
  rw [Nat.mod_eq_of_lt plainB,Nat.mod_eq_of_lt (by omega : 2<cap),valid.1,Nat.mod_eq_of_lt small,correct]

theorem leafAddressAt_workspace : ∃ C, ∀ n,
    leafAddressAt.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,leafAddressAt.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountTree
