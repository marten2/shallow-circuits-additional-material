module

public import DepthReduction.FrameReceiver
public import DepthReduction.JunctionSize

/-! # Counting marked monomials in a right frame -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler

/-- A station record or exit can occur only in its own numbered predicate.
For all other records only the selector case of the count is needed. -/
private def probeNumber : Wire → ℕ
  | .station _ _ _ i .. | .probeExit _ _ _ i .. => i
  | _ => 0

def marked (w : Wire) (p : Poly Wire) := p.filter (·.contains w)

theorem filter_union (xs : List α) (f g : α → Bool) :
    (xs.filter (fun x => f x || g x)).length ≤ (xs.filter f).length+(xs.filter g).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hf : f x <;> cases hg : g x <;> simp [hf,hg] <;> omega

theorem index_hits (n k : ℕ) :
    ((List.finRange n).filter (fun i => i.val == k)).length ≤ 1 := by
  by_cases hk : k < n
  · let v := (⟨k,hk⟩ : Fin n)
    have eq (i : Fin n) : (i.val == k) = (i == v) := by rfl
    simpa only [eq,← List.countP_eq_length_filter,← List.count_eq_countP] using
      List.nodup_iff_count_le_one.mp (List.nodup_finRange n) v
  · have off (i : Fin n) : (i.val == k) = false := by simp; omega
    simp [off]

variable [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

/-- A marked error polynomial gets contributions only from predicates
containing the selector's owner or from the named probe itself. -/
theorem Interface.marked_error (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs)
    (sub : List (Fin r.axes.length)) (hs : sub ∈ subsets r.axes.length) (rail : Bool) (v : ℕ) (w : Wire) :
    (marked w ((right cut ls r).errorAt sub rail v)).length ≤
      2^d*((d*(1+d*leftBudget d)+1)*189) := by
  let R := right cut ls r
  let ts := R.terms sub
  let es := (transpositions (2^r.axes.length) (sub.length%2 == 1)).filter
    (fun (x,y) => v == x || v == y)
  let ids := List.finRange ts.length
  let pred (i : Fin ts.length) := owns (owner w) (ts.get i)
  let tag (i : Fin ts.length) := i.val == probeNumber w
  have hpred : (ids.filter pred).length ≤ d*(1+d*leftBudget d) := by
    have h := term_filter cut ls r sub (owner w) d ((subset_size hs).trans (I.rightArity r hr))
      I.leftArity I.leftUnique
    have e := congrArg (fun l => (l.filter (owns (owner w))).length) (List.map_get_finRange ts)
    change ((List.finRange ts.length).filter (owns (owner w) ∘ ts.get)).length ≤ _
    simpa only [List.filter_map,List.length_map] using e.le.trans h
  have num := (filter_union ids pred tag).trans (Nat.add_le_add hpred (index_hits ts.length (probeNumber w)))
  let f (e : ℕ × ℕ) (i : Fin ts.length) := marked w ((R.route sub e.1 i).compile rail)
  have one (e : ℕ × ℕ) (_ : e ∈ es) : (ids.flatMap (f e)).length ≤ (d*(1+d*leftBudget d)+1)*189 := by
    apply (sparse_flatMap ids (f e) (fun i => pred i || tag i) 189 ?_ ?_).trans (Nat.mul_le_mul_right _ num)
    · intro i _
      exact (List.length_filter_le ..).trans (ProbeProgram.route_size ..)
    · intro i _ off
      apply List.filter_eq_nil_iff.mpr
      intro t ht hw
      have h := route_from cut ls r sub e.1 i rail
        (fun u => u ∈ ts.get i ∨ probeNumber u = i.val) (fun _ h => Or.inl h)
        (fun _ _ _ _ => Or.inr rfl) (fun _ _ => Or.inr rfl)
      rcases (h t ht).2 w (by simpa using hw) with member | eq
      · have hit : pred i := List.any_eq_true.mpr ⟨w,member,by simp⟩
        simp_all
      · simp [tag,eq] at off
  have expand : marked w (R.errorAt sub rail v) = es.flatMap (fun e => ids.flatMap (f e)) := by
    simp [marked,Right.errorAt,sum,List.flatMap_def,es,ids,f,R,ts,
      List.filter_flatten,List.map_map,Function.comp_def,List.flatten_flatten]
  rw [show (right cut ls r).errorAt sub rail v = R.errorAt sub rail v from rfl,expand]
  apply (flatten_bound _ _ _ one).trans (Nat.mul_le_mul_right _ ?_)
  exact (List.length_filter_le ..).trans ((swaps_size ..).trans
    (Nat.pow_le_pow_right (by decide) (I.rightArity r hr)))

end DepthReduction.Pairing
