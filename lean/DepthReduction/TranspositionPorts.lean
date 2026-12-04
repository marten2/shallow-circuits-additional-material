module

public import DepthReduction.BellProbeCopy

/-! # Coordinate partition of a receiving one-hot register

The generated transpositions partition exactly the moving points of the
integer reflection into two-element orbits. The two contributions at an
endpoint are read from its unique emitted swap.
-/

@[expose] public section
namespace DepthReduction.RightReadout
open SiteCompiler Bank ProbeProgram
abbrev Edges (n : ℕ) (odd : Bool) := ↥((transpositions n odd).toFinset)

private theorem nat_reflect {j n : ℕ} (h : j < n) (odd : Bool) :
    ((SiteCompiler.A n odd j : ℕ) : ZMod n) = Catalyst.A odd (j : ZMod n) := by
  cases odd <;> simp [SiteCompiler.A,Catalyst.A,ZMod.natCast_mod,Nat.cast_sub (show j ≤ n+2 by omega),
    Nat.cast_sub (show j ≤ n by omega)]

theorem reflect_twice {j n : ℕ} (h : j < n) (odd : Bool) :
    SiteCompiler.A n odd (SiteCompiler.A n odd j) = j := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h)⟩
  have hi : SiteCompiler.A n odd j < n := Nat.mod_lt _ (by omega)
  have hii : SiteCompiler.A n odd (SiteCompiler.A n odd j) < n := Nat.mod_lt _ (by omega)
  have eq : ((SiteCompiler.A n odd (SiteCompiler.A n odd j) : ℕ) : ZMod n) = (j : ZMod n) := by
    rw [nat_reflect hi,nat_reflect h,Catalyst.A_involution]
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hii,Nat.mod_eq_of_lt h] using congrArg ZMod.val eq

variable {odd : Bool}

theorem edge_spec (e : Edges n odd) : e.val.1 < e.val.2 ∧ e.val.2 < n ∧
    e.val.2 = SiteCompiler.A n odd e.val.1 ∧ e.val.1 = SiteCompiler.A n odd e.val.2 := by
  obtain ⟨⟨a,b⟩,he⟩ := e
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  obtain ⟨hr,lt⟩ := List.mem_filter.mp hj
  cases eq
  have bound := List.mem_range.mp hr
  exact ⟨of_decide_eq_true lt,Nat.mod_lt _ (by omega),rfl,(reflect_twice bound odd).symm⟩

def endpoint (e : Edges n odd) (b : Bool) : Fin n := if b then ⟨e.val.2,(edge_spec e).2.1⟩
  else ⟨e.val.1,(edge_spec e).1.trans (edge_spec e).2.1⟩

theorem endpoint_ne (e : Edges n odd) : endpoint e false ≠ endpoint e true := by
  intro h; exact (edge_spec e).1.ne (congrArg Fin.val h)

def ports (n : ℕ) (odd : Bool) : Edges n odd × Bool ↪ Fin n where
  toFun z := endpoint z.1 z.2
  inj' := by
    rintro ⟨e,b⟩ ⟨f,c⟩ eq
    have ep := congrArg Fin.val eq
    obtain ⟨lt,_,a,b'⟩ := edge_spec e
    obtain ⟨lt',_,c',d⟩ := edge_spec f
    cases b <;> cases c <;> simp only [endpoint,Bool.false_eq_true,ite_false,ite_true] at ep
    · have e' : e = f := Subtype.ext (Prod.ext ep (a.trans ((congrArg _ ep).trans c'.symm)))
      simp [e']
    · have rev : e.val.2 = f.val.1 := a.trans ((congrArg _ ep).trans d.symm)
      exact False.elim (by omega)
    · have rev : e.val.1 = f.val.2 := b'.trans ((congrArg _ ep).trans c'.symm)
      exact False.elim (by omega)
    · have e' : e = f := Subtype.ext (Prod.ext (b'.trans ((congrArg _ ep).trans d.symm)) ep)
      simp [e']

theorem fixed_of_outside (q : Fin n) (h : q ∉ Set.range (ports n odd)) : SiteCompiler.A n odd q = q.val := by
  by_contra ne
  let p := SiteCompiler.A n odd q
  have hp : p < n := Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)
  have pair (u : ℕ) (hu : u < n) (lt : u < SiteCompiler.A n odd u) :
      (u,SiteCompiler.A n odd u) ∈ transpositions n odd :=
    List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr hu,decide_eq_true lt⟩,rfl⟩
  by_cases lt : q.val < p
  · exact h ⟨(⟨(q.val,p),List.mem_toFinset.mpr (pair _ q.isLt lt)⟩,false),rfl⟩
  · have rev : SiteCompiler.A n odd p = q.val := reflect_twice q.isLt odd
    have lt' : p < SiteCompiler.A n odd p := by rw [rev]; change SiteCompiler.A n odd q < q.val; omega
    exact h ⟨(⟨(p,SiteCompiler.A n odd p),List.mem_toFinset.mpr (pair _ hp lt')⟩,true),Fin.ext rev⟩

private theorem bit_inj : Function.Injective bit := by
  intro x y; cases x <;> cases y <;> decide +revert

theorem endpoint_error (r : Right α k) (s : List (Fin k)) (v : α → Bool)
    (e : Edges (2^k) (s.length%2 == 1)) (side rail : Bool) :
    eval (r.errorAt s rail (endpoint e side).val) v = eval (r.swapError s e.val.1 rail) v := by
  apply bit_inj
  rw [Right.errorAt_value]
  let p := (endpoint e side).val
  let touched := (transpositions (2^k) (s.length%2 == 1)).filter (fun (a,b) => p == a || p == b)
  have mem : e.val ∈ touched := List.mem_filter.mpr ⟨List.mem_toFinset.mp e.property,
    by cases side <;> simp [p,endpoint]⟩
  have small : touched.length ≤ 1 := Efficient.endpoint_swaps ..
  have only : touched = [e.val] := by
    cases h : touched with
    | nil => simp [h] at mem
    | cons a as =>
      have sz : as.length + 1 ≤ 1 := by simpa only [h,List.length_cons] using small
      obtain rfl : as = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [h] at mem
      simp [mem]
  change (touched.map _).sum = _
  rw [only]; simp

theorem outside_error (r : Right α k) (s : List (Fin k)) (v : α → Bool) (rail : Bool)
    (p : Fin (2^k)) (out : p ∉ Set.range (ports _ (s.length%2 == 1))) : eval (r.errorAt s rail p) v = false := by
  apply bit_inj
  rw [Right.errorAt_value]
  have empty : ((transpositions (2^k) (s.length%2 == 1)).filter (fun (a,b) => p.val == a || p.val == b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hit
    let sw : Edges _ _ := ⟨e,List.mem_toFinset.mpr he⟩
    simp only [Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with h|h
    · exact out ⟨(sw,false),Fin.ext h.symm⟩
    · exact out ⟨(sw,true),Fin.ext h.symm⟩
  rw [empty]; rfl

def hot (q : ZMod n) (i : Fin n) := decide ((i.val : ZMod n) = q)

def reflect (odd fire : Bool) (q : ZMod n) := if fire then Catalyst.A odd q else q

theorem hot_move (e : Edges n odd) (b fire : Bool) (q : ZMod n) :
    hot (reflect odd fire q) (endpoint e b) = hot q (endpoint e (xor b fire)) := by
  have pair (side : Bool) : (((endpoint e (!side)).val : ℕ) : ZMod n) =
      Catalyst.A odd ((endpoint e side).val : ZMod n) := by
    have bound := (endpoint e side).isLt
    rw [← nat_reflect bound]
    cases side
    · exact congrArg _ (edge_spec e).2.2.1
    · exact congrArg _ (edge_spec e).2.2.2
  cases fire
  · simp [reflect]
  · simp only [reflect,ite_true,Bool.xor_true,hot,decide_eq_decide]
    rw [pair]
    exact ⟨fun h => by rw [h,Catalyst.A_involution], fun h => by rw [←h,Catalyst.A_involution]⟩

theorem hot_fixed (p : Fin n) (out : p ∉ Set.range (ports n odd)) (q : ZMod n) (b : Bool) :
    hot (reflect odd b q) p = hot q p := by
  cases b
  · rfl
  · have h : Catalyst.A odd (p.val : ZMod n) = (p.val : ZMod n) :=
      (nat_reflect p.isLt odd).symm.trans (congrArg _ (fixed_of_outside p out))
    simp only [hot,reflect,ite_true,decide_eq_decide]
    constructor
    · intro eq; rw [←h,eq,Catalyst.A_involution]
    · intro eq; rw [←eq,h]

end DepthReduction.RightReadout
