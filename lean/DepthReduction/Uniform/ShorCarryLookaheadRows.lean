module

public import DepthReduction.Exact.CarryLookahead
public import DepthReduction.Uniform.ShorCleanAdder

/-! # Rectangular carry-lookahead rows for a clean binary XOR adder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Exact.CarryLookahead

/-- Two prepared flag banks, generate followed by propagate. -/
abbrev Flags (n : ℕ) := Fin n ⊕ Fin n

/-- Candidate generation position first, output column second. -/
abbrev Terms (n : ℕ) := Fin n × Fin n

/-- A padded conjunction reads either a flag or one of two fixed bits. -/
abbrev Factor (n : ℕ) := Flags n ⊕ Bool

def term (n : ℕ) (g p : Fin n → Bool) (z : Terms n) : Bool :=
  if z.1.val < z.2.val then
    g z.1 && ((List.range z.2.val).drop (z.1.val+1)).all
      (fun j => if hj : j < n then p ⟨j,hj⟩ else false)
  else false

/-- Unused factors of a live conjunction are one. A disabled conjunction
has a zero in its first slot. The remaining factors are read-only padding. -/
def factor (n : ℕ) (z : Terms n) (k : Fin (n+1)) : Factor n :=
  if z.1.val < z.2.val then
    if k.val = 0 then .inl (.inl z.1)
    else if h' : z.1.val+k.val < z.2.val then
      .inl (.inr ⟨z.1.val+k.val,h'.trans z.2.isLt⟩)
    else .inr true
  else .inr (k.val ≠ 0)

def factorVal (n : ℕ) (g p : Fin n → Bool) : Factor n → Bool :=
  Sum.elim (Sum.elim g p) id

private theorem all_padding (f : ℕ → Bool) (m r : ℕ) (fit : r≤m) :
    (List.range m).all (fun k => if k < r then f k else true) = (List.range r).all f := by
  conv_lhs => rw [show m=r+(m-r) by omega,List.range_add,List.all_append,List.all_map]
  have first : (List.range r).all (fun k => if k < r then f k else true) = (List.range r).all f := by
    have e : (List.range r).map (fun k => if k < r then f k else true) = (List.range r).map f := by
      apply List.map_congr_left
      intro k hk
      simp [List.mem_range.mp hk]
    simpa [List.all_map] using congrArg (fun xs : List Bool => xs.all id) e
  have second : (List.range (m-r)).all (fun k => if r+k < r then f (r+k) else true) = true := by
    simp
  simp only [Function.comp_def]
  rw [first,second,Bool.and_true]

private theorem range_drop_add (m r : ℕ) (fit : r≤m) :
    (List.range m).drop r = (List.range (m-r)).map (r+·) := by
  conv_lhs => rw [show m=r+(m-r) by omega,List.range_add]
  simp

/-- The arithmetic literal addresses realize precisely the padded
carry-lookahead conjunction, including all disabled positions. -/
theorem factor_all (n : ℕ) (g p : Fin n → Bool) (z : Terms n) :
    (List.finRange (n+1)).all (fun k => factorVal n g p (factor n z k)) = term n g p z := by
  by_cases live : z.1.val < z.2.val
  · rw [term,ite_eq_left live,List.finRange_succ,List.all_cons,List.all_map]
    simp only [factor,ite_eq_left live,Fin.val_zero,ite_true,factorVal,Sum.elim_inl]
    let r := z.2.val-(z.1.val+1)
    let f := fun j => if hj : j < n then p ⟨j,hj⟩ else false
    have le : r ≤ n := by dsimp [r]; omega
    rw [range_drop_add _ _ (by omega),List.all_map]
    congr 1
    have padded : (List.finRange n).all
        (fun k => factorVal n g p (factor n z k.succ)) =
        (List.range n).all (fun k => if k < r then f (z.1.val+1+k) else true) := by
      rw [← List.map_coe_finRange_eq_range]
      rw [List.all_map]
      have eMap : (List.finRange n).map (fun k => factorVal n g p (factor n z k.succ)) =
          (List.finRange n).map (fun k => if k.val < r then f (z.1.val+1+k.val) else true) := by
        apply List.map_congr_left
        intro k _
        have s : z.1.val+k.val.succ = z.1.val+1+k.val := by omega
        have e : z.1.val+k.val.succ < z.2.val ↔ k.val < r := by dsimp [r]; omega
        by_cases h : k.val < r
        · have less := e.mpr h
          have hn : z.1.val+1+k.val < n := s ▸ less.trans z.2.isLt
          have less' : z.1.val+1+k.val < z.2.val := s ▸ less
          simp [factor,factorVal,live,h,f,hn,s,less']
        · have never : ¬ z.1.val+(k.val+1) < z.2.val := fun q => h (e.mp q)
          simp [factor,factorVal,live,never,h]
      simpa [List.all_map,Function.comp_def] using congrArg (fun xs : List Bool => xs.all id) eMap
    simpa only [factor,factorVal,ite_eq_left live,Function.comp_def] using
      padded.trans (all_padding _ _ _ le)
  · rw [term,ite_eq_right live,List.finRange_succ,List.all_cons]
    simp [factor,factorVal,live]

private theorem xor_padding (f : ℕ → Bool) (m r : ℕ) (fit : r≤m) :
    ((List.range m).map (fun k => if k < r then f k else false)).foldr xor false =
      ((List.range r).map f).foldr xor false := by
  conv_lhs => rw [show m=r+(m-r) by omega,List.range_add,List.map_append,List.map_map,List.foldr_append]
  have first : (List.range r).map (fun k => if k < r then f k else false) = (List.range r).map f := by
    apply List.map_congr_left
    intro k hk
    simp [List.mem_range.mp hk]
  have second : ∀ xs : List ℕ,
      (xs.map (fun k => if r+k < r then f (r+k) else false)).foldr xor false = false := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.foldr_cons,ite_eq_right (by omega : ¬ r+x < r),ih,Bool.false_xor]
  rw [first]
  change ((List.range r).map f).foldr xor
    (((List.range (m-r)).map (fun k => if r+k < r then f (r+k) else false)).foldr xor false) = _
  rw [second]

theorem termParity (n : ℕ) (g p : Fin n → Bool) (i : Fin n) :
    ((List.finRange n).map (fun j => term n g p (j,i))).foldr xor false =
      lookahead (fun j => if h : j < n then g ⟨j,h⟩ else false)
        (fun j => if h : j < n then p ⟨j,h⟩ else false) false i.val := by
  let G := fun j => if h : j < n then g ⟨j,h⟩ else false
  let P := fun j => if h : j < n then p ⟨j,h⟩ else false
  let f := fun j => G j && ((List.range i.val).drop (j+1)).all P
  have eq : (List.finRange n).map (fun j => term n g p (j,i)) =
      (List.range n).map (fun j : ℕ => if j < i.val then f j else false) := by
    rw [← List.map_coe_finRange_eq_range,List.map_map]
    apply List.map_congr_left
    intro j _
    by_cases h : j.val < i.val <;> simp [term,h,f,G,j.isLt,P]
  rw [eq,xor_padding _ _ _ i.isLt.le]
  simp [lookahead,f,G,P]

/-- The propagate flag and the computed carry are exactly the sum bit. -/
theorem sum_bit (a b : BitVec n) (i : Fin n) :
    let g : Fin n → Bool := fun j => a.getLsbD j.val && b.getLsbD j.val
    let p : Fin n → Bool := fun j => xor (a.getLsbD j.val) (b.getLsbD j.val)
    xor (p i) (((List.finRange n).map (fun j => term n g p (j,i))).foldr xor false) =
      (a+b).getLsbD i.val := by
  dsimp only
  rw [termParity]
  have same (r : ℕ) (hr : r≤n) :
      lookahead (fun j => if _ : j < n then a.getLsbD j && b.getLsbD j else false)
        (fun j => if _ : j < n then xor (a.getLsbD j) (b.getLsbD j) else false) false r =
      lookahead (fun j => a.getLsbD j && b.getLsbD j)
        (fun j => xor (a.getLsbD j) (b.getLsbD j)) false r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have lt : r < n := hr
      rw [lookahead_succ,lookahead_succ,ih lt.le,dite_eq_left lt,dite_eq_left lt]
  rw [same _ i.isLt.le,← carry_eq]
  have h := BitVec.getLsbD_add_add_bool i.isLt a b false
  have z : BitVec.setWidth n (0 : BitVec 1) = (0 : BitVec n) :=
    BitVec.setWidth_zero n 1
  rw [BitVec.ofBool_false,z] at h
  change (a+b+0#n).getLsbD i.val = _ at h
  rw [BitVec.add_zero] at h
  simpa only [Bool.cond_false,Bool.xor_assoc] using h.symm

end DepthReduction.Uniform.ShorCarryLookahead
