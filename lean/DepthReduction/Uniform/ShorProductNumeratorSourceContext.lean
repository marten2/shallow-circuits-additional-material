module

public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # A short context for the numerator residue query

The context contains a modulus, a dividend residue and a counted
list of short block residues. Fixed field readers supply the
existing numerator-product query with these coordinates.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductNumeratorSourceContext

open CircuitCode SerializedScan ShorProductCoefficientStream ShorProductHalve

def contextTape (p x : ℕ) (blocks : List ℕ) : Input :=
  Input.ofList (putNat p ++ putNat x ++ putList putNat blocks)

def contextHead : Code 4 := .seq (unary 0 1) (.seq (unary 0 2) (unary 0 3))

def contextModulus : Query := .counter ⟨3,1,.seq contextHead (.set 0 (.reg 1))⟩
def contextDividend : Query := .counter ⟨3,1,.seq contextHead (.set 0 (.reg 2))⟩
def contextCount : Query := .counter ⟨3,1,.seq contextHead (.set 0 (.reg 3))⟩

def contextBlock : Query :=
  .counter ⟨3,1,.seq contextHead (.seq (.repeat (.arith .add .position (.const 1)) (unary 0 2))
    (.set 0 (.reg 2)))⟩

@[no_expose] def contextNumerator : Query :=
  numeratorResidue contextModulus contextDividend contextCount contextBlock

private theorem contextHead_correct (p x : ℕ) (blocks : List ℕ) (pos : ℕ) :
    let t := contextTape p x blocks
    let cap := (t.length+2)^2
    let h : 0 < cap := by positivity
    let s := contextHead.run h t pos (fun _ => ⟨0,h⟩)
    (s 0).val = (putNat p ++ putNat x ++ putNat blocks.length).length ∧
      (s 1).val = p ∧ (s 2).val = x ∧ (s 3).val = blocks.length := by
  let t := contextTape p x blocks
  let cap := (t.length+2)^2
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t pos z
  let b := (unary 0 2).run h t pos a
  let c := (unary 0 3).run h t pos b
  obtain ⟨a0,a1,_⟩ := unary_correct t pos (by omega) z 0 1 (by decide) []
    (putNat x ++ putList putNat blocks) p (by simp [t,contextTape,List.append_assoc]) (by omega) rfl
  obtain ⟨b0,b2,bf⟩ := unary_correct t pos (by omega) a 0 2 (by decide) (putNat p)
    (putList putNat blocks) x (by simp [t,contextTape,List.append_assoc]) (by omega)
    (by simpa only [List.length_nil,Nat.zero_add] using a0)
  obtain ⟨c0,c3,cf⟩ := unary_correct t pos (by omega) b 0 3 (by decide) (putNat p ++ putNat x)
    (blocks.flatMap putNat) blocks.length (by simp [t,contextTape,putList,List.append_assoc]) (by omega)
    (by simpa only [List.length_append] using b0)
  change (c 0).val = _ ∧ (c 1).val = p ∧ (c 2).val = x ∧ (c 3).val = blocks.length
  exact ⟨by simpa only [List.length_append] using c0,
    (congrArg Fin.val ((cf 1 (by decide) (by decide)).trans (bf 1 (by decide) (by decide)))).trans a1,
    (congrArg Fin.val (cf 2 (by decide) (by decide))).trans b2,c3⟩

private theorem readBlockAt {cap : ℕ} (t : Input) (pos : ℕ)
    (h : 0 < cap) (large : 1 < cap) (fits : t.length < cap)
    (blocks : List ℕ) (front : List Bool) (s : Fin 4 → Fin cap)
    (shape : t = Input.ofList (front ++ blocks.flatMap putNat))
    (start : (s 0).val = front.length) (i : Fin blocks.length) :
    (((((unary 0 2).run h t pos)^[i.val+1]) s) 2).val = blocks[i.val] := by
  induction blocks generalizing front s with
  | nil => exact Fin.elim0 i
  | cons a bs ih =>
    let u := (unary 0 2).run h t pos s
    have first : t = Input.ofList (front ++ putNat a ++ bs.flatMap putNat) := by
      simpa only [List.flatMap_cons,List.append_assoc] using shape
    obtain ⟨cur,value,_⟩ := unary_correct t pos large s 0 2 (by decide) front
      (bs.flatMap putNat) a first fits start
    obtain ⟨j,rfl⟩ | free := Fin.eq_zero_or_eq_succ i
    · simpa only [Fin.val_zero,Nat.zero_add,Function.iterate_one,List.getElem_cons_zero] using value
    · obtain ⟨j,hj⟩ := free
      subst i
      have tail : t = Input.ofList ((front ++ putNat a) ++ bs.flatMap putNat) := first
      have left : (u 0).val = (front ++ putNat a).length := by simpa only [List.length_append] using cur
      change (((unary 0 2).run h t pos)^[j.val+1+1] s 2).val = _
      rw [Function.iterate_succ_apply]
      simpa only [Fin.val_succ,List.getElem_cons_succ] using ih (front ++ putNat a) u tail left j

theorem contextBlock_eval (p x : ℕ) (blocks : List ℕ) (i : Fin blocks.length) :
    contextBlock.eval (contextTape p x blocks) i.val = blocks[i.val] := by
  let t := contextTape p x blocks
  let cap := (t.length+2)^2
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let s := contextHead.run h t i.val (fun _ => ⟨0,h⟩)
  have bound : blocks.length ≤ t.length := by
    simp only [t,contextTape,putList,Input.ofList,List.length_append,putNat,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have count : ((i.val%cap)+(1%cap))%cap = i.val+1 := by
    have lt := i.isLt
    rw [Nat.mod_eq_of_lt (show i.val < cap by omega),Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt (show i.val+1 < cap by omega)]
  obtain ⟨start,_,_,_⟩ := contextHead_correct p x blocks i.val
  change (((unary 0 2).run h t i.val)^[((i.val%cap)+(1%cap))%cap] s 2).val = _
  rw [count]
  apply readBlockAt t i.val h (by omega) (by omega) blocks
    (putNat p ++ putNat x ++ putNat blocks.length) s _ start
  simp [t,contextTape,putList,List.append_assoc]

/-- The product query consumes only the short residues emitted in the
context. The proof identifies it with the wide mathematical numerator. -/
theorem contextNumerator_eval (p X : ℕ) (blocks : List ℕ) (positive : 0 < p)
    (oddPrime : Odd p) (odd : ∀ a ∈ blocks, Odd a) :
    contextNumerator.eval (contextTape p (X%p) (blocks.map (·%p))) 0 = (X*halvedProduct blocks)%p := by
  let vals := blocks.map (·%p)
  let t := contextTape p (X%p) vals
  obtain ⟨_,v1,v2,v3⟩ := contextHead_correct p (X%p) vals 0
  have hp : contextModulus.eval t 0 = p := v1
  have hx : contextDividend.eval t 0 = X%p := v2
  have len : vals.length = blocks.length := List.length_map _
  have hc : contextCount.eval t 0 = blocks.length := v3.trans len
  apply numeratorResidue_eval _ _ _ _ t p X blocks positive oddPrime odd hp hx hc
  intro i
  let j : Fin vals.length := ⟨i.val,by rw [len]; exact i.isLt⟩
  have e := contextBlock_eval p (X%p) vals j
  simpa only [vals,j,List.getElem_map] using e

end DepthReduction.Uniform.ShorProductNumeratorSourceContext
