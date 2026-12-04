module

public import DepthReduction.MarkedFrame

/-! # Marking one wire of an expanded right frame

In a product of two shifted Bell coordinates the mark fixes one factor.
Only the other factor can still range over all adjacent old sites.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler

theorem marked_append (w : Wire) (p q : Poly Wire) :
    marked w (p++q) = marked w p ++ marked w q := List.filter_append p q

theorem marked_sum (w : Wire) (xs : List β) (f : β → Poly Wire) :
    marked w (sum (xs.map f)) = sum (xs.map fun x => marked w (f x)) := by
  simp [marked,sum,List.filter_flatten,List.map_map,Function.comp_def]

/-- Marking a distributed product counts a term at most once for each side
on which the marked wire is present. Repeated literals need no special case. -/
theorem marked_product (w : Wire) (p q : Poly Wire) :
    (marked w (mul p q)).length ≤ (marked w p).length*q.length + p.length*(marked w q).length := by
  induction p with
  | nil => simp [mul,marked]
  | cons t ts ih =>
    change (marked w (q.map (t++·) ++ mul ts q)).length ≤ _
    rw [marked_append,List.length_append]
    by_cases hw : w ∈ t
    · have head : (marked w (q.map (t++·))).length ≤ q.length := by
        simpa only [marked,List.length_map] using List.length_filter_le (fun u : List Wire => u.contains w) (q.map (t++·))
      have h : (marked w (t::ts)).length = (marked w ts).length+1 := by simp [marked,hw]
      rw [h,List.length_cons,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
      omega
    · have head : (marked w (q.map (t++·))).length = (marked w q).length := by
        simp [marked,List.filter_map,Function.comp_def,hw]
      have h : marked w (t::ts) = marked w ts := by simp [marked,hw]
      rw [head,h,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def shiftedConstant (d : ℕ) := 1+2*(2^d*(d*(1+d*leftBudget d))*189)
def markedShiftConstant (d : ℕ) := 1+2*(2^d*((d*(1+d*leftBudget d)+1)*189))
def markedFrameConstant (d : ℕ) := 2+2^d*(2^d*(2*markedShiftConstant d*shiftedConstant d))

variable [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

theorem Interface.terms_size (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs)
    (sub : List (Fin r.axes.length)) (hs : sub ∈ subsets r.axes.length) :
    ((right cut ls r).terms sub).length ≤ (d*(1+d*leftBudget d))*(a+1) := by
  apply (paired_terms_size cut ls r (a*d) (leftBudget d) (I.pred_length r hr) ?_ sub hs).trans
  · calc
      _ ≤ d*(1+(a*d)*leftBudget d) := Nat.mul_le_mul_right _ (I.rightArity r hr)
      _ ≤ _ := by ring_nf; omega
  · intro s h
    have := I.leftArity s h
    unfold leftBudget; gcongr

/-- Counting all occurrences of the marked wire's monomials in one right
frame costs only one power of the actual interface incidence. -/
theorem Interface.marked_frame (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs)
    (i : Fin r.axes.length) (w : Wire) :
    (marked w (((right cut ls r).frame i).expand)).length ≤ markedFrameConstant d*(a+1) := by
  let R := right cut ls r
  let N := 2^d
  let S := shiftedConstant d*(a+1)
  let M := markedShiftConstant d
  have nle : 2^r.axes.length ≤ N := Nat.pow_le_pow_right (by decide) (I.rightArity r hr)
  have full sub (hs : sub ∈ subsets r.axes.length) b x y : (R.shifted sub b x y).length ≤ S := by
    apply (shifted_size R _ (I.terms_size r hr) sub hs b x y).trans
    calc
      _ ≤ 1+2*(N*((d*(1+d*leftBudget d))*(a+1))*189) := by gcongr
      _ ≤ _ := by dsimp [S,N,shiftedConstant]; ring_nf; omega
  have hit sub (hs : sub ∈ subsets r.axes.length) b x y :
      (marked w (R.shifted sub b x y)).length ≤ M := by
    have hx := I.marked_error r hr sub hs b x w
    have hy := I.marked_error r hr sub hs b y w
    simp only [Right.shifted,marked_append,List.length_append]
    have hl : (marked w (lit (R.bell sub (if b then x else y)))).length ≤ 1 := List.length_filter_le ..
    change _ ≤ 1+2*(2^d*((d*(1+d*leftBudget d)+1)*189))
    dsimp only [R] at *
    omega
  have sing sub (hs : sub ∈ subsets r.axes.length) :
      (marked w (R.singlet sub)).length ≤ N*(M*S+S*M) := by
    simp only [Right.singlet,quadratic,List.map_map,marked_sum]
    apply (sum_map_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((matching_size ..).trans nle))
    rintro ⟨x,y⟩ _
    exact (marked_product w _ _).trans (Nat.add_le_add
      (Nat.mul_le_mul (hit sub hs true x y) (full sub hs false x y))
      (Nat.mul_le_mul (full sub hs true x y) (hit sub hs false x y)))
  let subs := (subsets r.axes.length).filter (·.contains i)
  have hs : subs.length ≤ N := (List.length_filter_le ..).trans ((subsets_size _).trans nle)
  change (marked w (lit (R.z i) ++ lit (R.exit i) ++ sum (subs.map R.singlet))).length ≤ _
  simp only [marked_append,marked_sum,List.length_append]
  have flat := (sum_map_bound subs (fun s => marked w (R.singlet s)) _ (fun s h =>
    sing s (List.mem_filter.mp h).1)).trans (Nat.mul_le_mul_right _ hs)
  apply (Nat.add_le_add (Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)) flat).trans
  change 2+N*(N*(M*S+S*M)) ≤ _
  dsimp [M,S,N,markedFrameConstant]; ring_nf; omega

end DepthReduction.Pairing
