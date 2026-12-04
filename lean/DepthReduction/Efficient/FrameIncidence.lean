module

public import DepthReduction.Efficient.FrameSize

/-! # Incidence of marked six-qubit readouts

Only the predicate owning an addressed record can supply that record. For a
selector, the inherited-frame source bounds the number of contributing terms.
-/

@[expose] public section
namespace DepthReduction.Efficient
open Bank Pairing SiteCompiler

private theorem from_gate (P : α → Prop) (c : Option α) (hc : ∀ u ∈ c, P u)
    (q : Poly α) (hq : From P q) : From P (Probe.gate c q) := by
  cases c with
  | none => exact hq
  | some u => exact from_mul (from_lit (hc u rfl)) hq

/-- A generated correction reads only its three path outcomes and its own predicate. -/
theorem path_from (id : SiteId) (sub : List ℕ) (j i : ℕ) (t : List Wire) (b : Bool)
    (P : Wire → Prop) (ctrl : ∀ u ∈ t, P u) (out : ∀ rail k, P (.probeExit id sub j i rail k)) :
    From P ((path id sub j i).correction t b) := by
  have gate (k : ℕ) (u : Wire) (hu : u ∈ t[k]?) : P u := ctrl u (List.mem_of_getElem? hu)
  exact from_add (from_lit (out b 0)) (from_gate _ _ (gate _) _
    (from_add (from_lit (out b 2)) (from_gate _ _ (gate _) _ (from_lit (out (!b) 1)))))

/-- Each changing variable in the optimized right frame names the receiver
either in its slot destination or in its six-qubit probe address. -/
theorem frame_receiver [DecidableEq α] (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) {t : List Wire} (ht : t ∈ (frame r (right cut ls r) i).expand)
    {w : Wire} (hw : w ∈ t) (b : ℕ) (cross : nextCut b w) : frameReceiver w = some r.id := by
  let R := right cut ls r
  let P (x : Wire) := nextCut b x → frameReceiver x = some r.id
  have err sub rail j : From P (errorAt r R sub rail j) := by
    intro u hu
    obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp hu
    obtain ⟨⟨k,_⟩,_,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp hq
    apply path_from _ _ _ _ _ _ P _ _ _ hm
    · intro x hx
      have mem := List.get_mem (R.terms sub) idx
      obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp mem
      rcases inherited_origin cut ls r v _ hv with hn|⟨_,_,orig⟩
      · rw [hn] at hx; obtain rfl := List.mem_singleton.mp hx; simp [P,frameReceiver]
      · have := orig x hx
        cases x <;> simp_all [P,AtReceiver,nextCut,frameReceiver]
    · intros; simp [P,frameReceiver]
  have shift sub rail x y : From P (shifted r R sub rail x y) :=
    from_add (from_add (from_lit (by simp [P,R,right,frameReceiver])) (err sub rail x)) (err sub rail y)
  have ok : From P (corrected r R i) := by
    apply from_add (from_add (from_lit (by simp [P,R,right,nextCut])) (from_lit (by simp [P,R,right,frameReceiver])))
    apply from_rows; intro sub _
    simp only [singlet,quadratic,List.map_map]
    apply from_rows; rintro ⟨x,y⟩ _
    exact from_mul (shift sub true x y) (shift sub false x y)
  exact (ok t ht).2 w hw cross

private def recordIndex : Wire → ℕ
  | .probeExit _ _ _ i .. => i
  | _ => 0

variable [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

theorem marked_error (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs)
    (sub : List (Fin r.axes.length)) (hs : sub ∈ subsets r.axes.length) (rail : Bool) (v : ℕ) (w : Wire) :
    (marked w (errorAt r (right cut ls r) sub rail v)).length ≤ (d*(1+d*leftBudget d)+1)*3 := by
  let R := right cut ls r
  let ts := R.terms sub
  let es := (transpositions (2^r.axes.length) (sub.length%2 == 1)).filter
    (fun (x,y) => v == x || v == y)
  let ids := List.finRange ts.length
  let pred (i : Fin ts.length) := owns (owner w) (ts.get i)
  let tag (i : Fin ts.length) := i.val == recordIndex w
  have hpred : (ids.filter pred).length ≤ d*(1+d*leftBudget d) := by
    have h := term_filter cut ls r sub (owner w) d ((subset_size hs).trans (I.rightArity r hr))
      I.leftArity I.leftUnique
    have e := congrArg (fun l => (l.filter (owns (owner w))).length) (List.map_get_finRange ts)
    change ((List.finRange ts.length).filter (owns (owner w) ∘ ts.get)).length ≤ _
    simpa only [List.filter_map,List.length_map] using e.le.trans h
  have num := (filter_union ids pred tag).trans (Nat.add_le_add hpred (index_hits ts.length (recordIndex w)))
  let f (e : ℕ × ℕ) (i : Fin ts.length) := marked w
    ((path r.id (sub.map Fin.val) e.1 i).correction (ts.get i) rail)
  have one (e : ℕ × ℕ) (_ : e ∈ es) : (ids.flatMap (f e)).length ≤ (d*(1+d*leftBudget d)+1)*3 := by
    apply (sparse_flatMap ids (f e) (fun i => pred i || tag i) 3 ?_ ?_).trans (Nat.mul_le_mul_right _ num)
    · intro i _
      exact (List.length_filter_le ..).trans (Probe.correction_length ..).le
    · intro i _ off
      apply List.filter_eq_nil_iff.mpr
      intro t ht hw
      have h := path_from r.id (sub.map Fin.val) e.1 i (ts.get i) rail
        (fun u => u ∈ ts.get i ∨ recordIndex u = i.val) (fun _ h => Or.inl h) (fun _ _ => Or.inr rfl)
      rcases (h t ht).2 w (by simpa using hw) with member | eq
      · have hit : pred i := List.any_eq_true.mpr ⟨w,member,by simp⟩
        simp_all
      · simp [tag,eq] at off
  have expand : marked w (errorAt r R sub rail v) = es.flatMap (fun e => ids.flatMap (f e)) := by
    simp [marked,errorAt,sum,List.flatMap_def,es,ids,f,R,ts,
      List.filter_flatten,List.map_map,Function.comp_def,List.flatten_flatten]
  rw [show right cut ls r = R from rfl,expand]
  exact (flatten_bound _ _ _ one).trans ((Nat.mul_le_mul_right _ (endpoint_swaps ..)).trans_eq (Nat.one_mul _))

def shiftBudget (d : ℕ) := 1+6*(d*(1+d*leftBudget d))
def markedShiftBudget (d : ℕ) := 1+6*(d*(1+d*leftBudget d)+1)
def markedFrameBudget (d : ℕ) := 2+2^d*((2^d/2)*(2*markedShiftBudget d*shiftBudget d))

theorem marked_frame (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs)
    (i : Fin r.axes.length) (w : Wire) :
    (marked w ((frame r (right cut ls r) i).expand)).length ≤ markedFrameBudget d*(a+1) := by
  let R := right cut ls r
  let N := 2^d
  let S := shiftBudget d*(a+1)
  let M := markedShiftBudget d
  have nle : 2^r.axes.length ≤ N := Nat.pow_le_pow_right (by decide) (I.rightArity r hr)
  have full sub (hs : sub ∈ subsets r.axes.length) b x y : (shifted r R sub b x y).length ≤ S := by
    apply (shifted_length ..).trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (I.terms_size r hr sub hs)) 1).trans
    dsimp [S,shiftBudget]; ring_nf; omega
  have hit sub (hs : sub ∈ subsets r.axes.length) b x y :
      (marked w (shifted r R sub b x y)).length ≤ M := by
    have hx := marked_error I r hr sub hs b x w
    have hy := marked_error I r hr sub hs b y w
    simp only [shifted,marked_append,List.length_append]
    have hl : (marked w (lit (R.bell sub (if b then x else y)))).length ≤ 1 := List.length_filter_le ..
    change _ ≤ 1+6*(d*(1+d*leftBudget d)+1)
    dsimp only [R] at *
    omega
  have sing sub (hs : sub ∈ subsets r.axes.length) :
      (marked w (singlet r R sub)).length ≤ (N/2)*(M*S+S*M) := by
    simp only [singlet,quadratic,List.map_map,marked_sum]
    apply (sum_map_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rintro ⟨x,y⟩ _
      exact (marked_product w _ _).trans (Nat.add_le_add
        (Nat.mul_le_mul (hit sub hs true x y) (full sub hs false x y))
        (Nat.mul_le_mul (full sub hs true x y) (hit sub hs false x y)))
    · simpa [matching] using Nat.div_le_div_right (c := 2) nle
  let subs := (subsets r.axes.length).filter (·.contains i)
  have hs : subs.length ≤ N := (List.length_filter_le ..).trans ((subsets_size _).trans nle)
  change (marked w (lit (R.z i) ++ lit (R.exit i) ++ sum (subs.map (singlet r R)))).length ≤ _
  simp only [marked_append,marked_sum,List.length_append]
  have flat := (sum_map_bound subs (fun s => marked w (singlet r R s)) _ (fun s h =>
    sing s (List.mem_filter.mp h).1)).trans (Nat.mul_le_mul_right _ hs)
  apply (Nat.add_le_add (Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)) flat).trans
  change 2+N*((N/2)*(M*S+S*M)) ≤ _
  dsimp only [M,S,N,markedFrameBudget]; ring_nf; omega

end DepthReduction.Efficient
