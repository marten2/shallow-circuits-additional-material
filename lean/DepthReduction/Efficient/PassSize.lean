module

public import DepthReduction.Efficient.FrameSize
public import DepthReduction.RewriteSize

/-! # Size of the optimized pairing pass -/

@[expose] public section
namespace DepthReduction.Efficient
open Bank Pairing Junction SiteCompiler

/-- A path switches at most one physical edge for each of its three predicate
literals. The paper route switches a matching on both rails for that literal. -/
private theorem path_taps (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length))
    (j : ℕ) (i : Fin (R.terms sub).length) (test : Wire → Bool) :
    (selected (switchedEdges ((path r.id (sub.map Fin.val) j i).edges ((R.terms sub).get i))) test).length ≤
      (selected (routeSwitches (R.route sub j i)) test).length := by
  have short : ((R.terms sub).get i).length ≤ 3 := by
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp (List.get_mem (R.terms sub) i)
    exact R.cubic k _ hk
  simp only [Right.route, routeSwitches, Probe.edges, selected, switchedEdges, List.get_eq_getElem] at *
  generalize he : (R.terms sub)[i] = t at *
  cases t with
  | nil => simp
  | cons u t =>
    cases t with
    | nil => cases h : test u <;> simp_all
    | cons v t =>
      cases t with
      | nil => cases h : test u <;> cases k : test v <;> simp_all
      | cons w t =>
        cases t with
        | nil => cases h : test u <;> cases k : test v <;> cases l : test w <;> simp_all
        | cons _ _ => simp at short; omega

private theorem flat_length_mono (xs : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ x ∈ xs, (f x).length ≤ (g x).length) :
    (xs.flatMap f).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (h x (by simp)) (ih (by grind))

theorem switched_flatMap (xs : List α) (f : α → List (Option Wire × Wire × Wire)) :
    switchedEdges (xs.flatMap f) = xs.flatMap (fun x => switchedEdges (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,switchedEdges,List.filterMap_append] using congrArg (switchedEdges (f x) ++ ·) ih

/-- Pointwise comparison for every selector test. It also applies when a
single wire appears several times in the predicate list. -/
theorem selected_size [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (test : Wire → Bool) :
    (selected (rs.flatMap fun r => switchedEdges (probeEdges r (right cut ls r))) test).length ≤
      (selected (blockSwitches cut ls rs) test).length := by
  simp only [blockSwitches,select_flatMap]
  apply flat_length_mono
  intro r _
  simp only [probeEdges,switches,switched_flatMap,select_flatMap]
  apply flat_length_mono
  intro sub _
  apply flat_length_mono
  rintro ⟨j,k⟩ _
  exact flat_length_mono _ _ _ (fun i _ => path_taps r (right cut ls r) sub j i test)

theorem frame_fit [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs) (i : Fin r.axes.length) :
    ((frame r (right cut ls r) i).expand).length ≤ frameConstant d*(a+1)^2 := by
  apply (frame_size I r hr i).trans
  let n := 2^d
  let p := d*(1+d*leftBudget d)
  let z := 1+2*(n*p*189)
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hz : 1+6*(p*(a+1)) ≤ z*(a+1) := by
    have le := Nat.mul_le_mul_right p hn
    simp only [Nat.one_mul] at le
    dsimp [z]
    nlinarith only [le,Nat.mul_le_mul_right a le,Nat.zero_le (n*p), Nat.zero_le (a*(n*p))]
  change 2 + n*(n/2*((1+6*(p*(a+1)))*(1+6*(p*(a+1))))) ≤ (2+n*(n*(z*z)))*(a+1)^2
  calc
    _ ≤ 2+n*(n*((z*(a+1))*(z*(a+1)))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.mul_le_mul (Nat.div_le_self ..) (Nat.mul_le_mul hz hz))) 2
    _ ≤ _ := by ring_nf; omega

private def siteEmitter {α : Type} [DecidableEq α] : SiteEmitter α where
  block := block
  run := emit
  done := by intros; rfl
  single := by intros; rfl
  pair := by intros; rfl
  names := by intros; simp [block,assembleBlock,List.map_map,Function.comp_def]
  fit := by
    intro outer inner ls rs prev d a I z hz i
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact frame_fit I r hr i
  sites := by
    intro outer inner ls rs prev d a I P fit
    exact assembled_sites I P fit _ (selected_size inner ls rs) _ (frame_fit I)

/-- Site bound for every bank produced by one optimized pass, including its
terminal writes. Incidence is computed on the actual input occurrence graph. -/
theorem rewrite_sites {α : Type} [DecidableEq α] (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) :
    ((rewrite cut ps).map List.length).sum ≤
      (ps.map List.length).sum * (blockConstant d*((OccurrenceGraph.graph ps cut).degree+1)^5) :=
  siteEmitter.run_sites ps cut d arity

end DepthReduction.Efficient
