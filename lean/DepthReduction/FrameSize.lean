module

public import DepthReduction.OccurrenceGraph
public import DepthReduction.PredicateOrigin

/-! # Counting actual frame monomials in a paired block

A routed predicate of degree at most three contributes at most 189 monomials
to one rail. A right Bell pair multiplies two shifted readouts, producing a
quadratic dependence on the number of predecessor occurrences.
-/

@[expose] public section

namespace DepthReduction
open Bank

namespace ProbeProgram

private theorem walk_size (hs : List (Hop α)) (bs : List Bool) (r : Bool) (p : ℕ) :
    (walk r hs bs p).2.1.length ≤ hs.length ∧ (walk r hs bs p).2.2.length ≤ hs.length := by
  induction hs generalizing bs p with
  | nil => simp [walk]
  | cons h hs ih =>
    cases bs with
    | nil => simp [walk]
    | cons b bs => simpa [walk] using ih bs (p+b.toNat)

theorem record_size (r : Route α) (rail : Bool) (bs : List Bool) :
    (r.records rail bs).length ≤ 7 := by
  have z := (walk_size (r.program.map Prod.snd) bs rail 0).1
  have x := (walk_size (r.program.map Prod.snd) bs (!rail) 0).2
  simp only [List.length_map] at z x
  simp only [Route.records,List.length_cons,List.length_append]
  apply Nat.succ_le_succ
  refine Nat.add_le_add (z.trans r.small) (show _ ≤ 3 from ?_)
  split
  · exact x.trans r.small
  · exact Nat.zero_le _

private theorem interpolate_size (xs : List α) (f : List Bool → List α)
    (hf : ∀ bs, (f bs).length ≤ m) : (interpolate xs f).length ≤ 3^xs.length*m := by
  induction xs generalizing f with
  | nil =>
    simpa [interpolate] using (sum_map_bound (f []) lit 1 (by simp [lit])).trans
      (by simpa using hf [])
  | cons a xs ih =>
    have left := ih (fun bs => f (false::bs)) (fun bs => hf _)
    have right := ih (fun bs => f (true::bs)) (fun bs => hf _)
    simp only [interpolate,select,List.length_append,length_mul,lit,List.length_cons,List.length_nil,
      zero_add,one_mul,pow_succ]
    rw [show 3 ^ xs.length * 3 * m = 3*(3^xs.length*m) by ring]
    omega

theorem route_size (r : Route α) (rail : Bool) : (r.compile rail).length ≤ 189 := by
  have h := interpolate_size r.controls (r.records rail) (record_size r rail)
  have n : r.controls.length ≤ 3 := by simpa [Route.controls] using r.small
  exact h.trans (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) n))

end ProbeProgram

namespace SiteCompiler

theorem subsets_size (k : ℕ) : (subsets k).length ≤ 2^k :=
  (List.length_filter_le ..).trans (by simp [List.length_sublists])

theorem subset_size {s : List (Fin k)} (h : s ∈ subsets k) : s.length ≤ k := by
  simpa using (List.mem_sublists.mp (List.mem_filter.mp h).1).length_le

theorem swaps_size (n : ℕ) (odd : Bool) : (transpositions n odd).length ≤ n := by
  simp only [transpositions,List.length_map]
  exact (List.length_filter_le ..).trans (by simp)

theorem matching_size (n : ℕ) (odd h : Bool) : (matching n odd h).length ≤ n := by
  simp [matching]; omega

private theorem graph_size (es : List (ℕ × ℕ)) (f : ℕ → α) : (graphPhase es f).length ≤ es.length := by
  simp only [graphPhase,quadratic,List.map_map]
  simpa [Function.comp_def] using sum_map_bound es (fun ij => mul (lit (f ij.1)) (lit (f ij.2))) 1 (by simp [length_mul,lit])

def leftBudget (k : ℕ) := 2+2^k*(2^k+k*(2^k+2^k))

theorem left_frame_size (l : Left α k) (i : Fin k) : (l.corrected i).length ≤ leftBudget k := by
  let ss := (subsets k).filter (·.contains i)
  have total : ss.length ≤ 2^k := (List.length_filter_le ..).trans (subsets_size k)
  have one (s : List (Fin k)) (hs : s ∈ ss) : (l.singlet s).length ≤ 2^k+k*(2^k+2^k) := by
    have h := subset_size (List.mem_filter.mp hs).1
    have flips : (sum (s.map fun j => lit (l.flip j))).length ≤ k :=
      (sum_map_bound s _ 1 (by simp [lit])).trans (by simpa using h)
    let a := (s.length % 2 == 1)
    have g (b : Bool) := (graph_size (matching (2^k) a b) (l.bell s)).trans (matching_size ..)
    unfold Left.singlet select
    simp only [List.length_append,length_mul]
    exact Nat.add_le_add (g false) (Nat.mul_le_mul flips (Nat.add_le_add (g false) (g true)))
  unfold Left.corrected
  rw [List.length_append]
  exact Nat.add_le_add_left ((sum_map_bound ss _ _ one).trans (Nat.mul_le_mul_right _ total)) 2

/-- p bounds the complete list of predicate occurrences tested on any one
subset of this site. z bounds the expanded length of one shifted label. -/
def rightBudget (k p : ℕ) :=
  let z := 1 + 2*(2^k*p*189)
  2 + 2^k * (2^k*(z*z))

theorem shifted_size (r : Right α k) (p : ℕ) (ht : ∀ s ∈ subsets k, (r.terms s).length ≤ p)
    (s : List (Fin k)) (hs : s ∈ subsets k) (b : Bool) (x y : ℕ) :
    (r.shifted s b x y).length ≤ 1+2*(2^k*p*189) := by
  let N := 2^k
  have err (s : List (Fin k)) (hs : s ∈ subsets k) (rail : Bool) (v : ℕ) :
      (r.errorAt s rail v).length ≤ N*p*189 := by
    let es := (transpositions N (s.length % 2 == 1)).filter (fun (a,b) => v == a || v == b)
    let ids := List.finRange (r.terms s).length
    have he : es.length ≤ N := (List.length_filter_le ..).trans (swaps_size ..)
    have hi : ids.length ≤ p := by simpa [ids] using ht s hs
    let groups := es.flatMap (fun e => ids.map (fun i => (r.route s e.1 i).compile rail))
    have count : groups.length ≤ N*p :=
      (flatten_bound es _ p (fun e _ => by simpa using hi)).trans (Nat.mul_le_mul_right _ he)
    change (sum groups).length ≤ _
    have each (q : Poly α) (hq : q ∈ groups) : q.length ≤ 189 := by
      obtain ⟨e,_,hi⟩ := List.mem_flatMap.mp hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
      exact ProbeProgram.route_size ..
    exact (by simpa only [sum,List.flatMap_id] using flatten_bound groups id 189 each :
      (sum groups).length ≤ groups.length*189) |>.trans (Nat.mul_le_mul_right _ count)
  have hx := err s hs b x
  have hy := err s hs b y
  simp only [Right.shifted,lit,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 1+2*(N*p*189)
  omega

theorem right_frame_size (r : Right α k) (i : Fin k) (p : ℕ)
    (ht : ∀ s ∈ subsets k, (r.terms s).length ≤ p) : (r.corrected i).length ≤ rightBudget k p := by
  let N := 2^k
  let z := 1+2*(N*p*189)
  let ss := (subsets k).filter (·.contains i)
  have total : ss.length ≤ N := (List.length_filter_le ..).trans (subsets_size k)
  have one (s : List (Fin k)) (hs : s ∈ ss) : (r.singlet s).length ≤ N*(z*z) := by
    have hh := (List.mem_filter.mp hs).1
    simp only [Right.singlet,quadratic,List.map_map]
    apply (sum_map_bound _ _ (z*z) ?_).trans
    · exact Nat.mul_le_mul_right _ (matching_size ..)
    · rintro ⟨a,b⟩ _
      exact (length_mul ..).le.trans (Nat.mul_le_mul (shifted_size r p ht s hh true a b) (shifted_size r p ht s hh false a b))
  unfold Right.corrected
  rw [List.length_append]
  exact Nat.add_le_add_left ((sum_map_bound ss _ _ one).trans (Nat.mul_le_mul_right _ total)) 2

end SiteCompiler

namespace Pairing
open SiteCompiler

/-- For the actual list generated at a right site, bound the number of left
axis occurrences matching any one of its axes. -/
theorem paired_terms_size (cut : α → Bool) [DecidableEq α] (ls : List (OldSite α)) (r : OldSite α)
    (a b : ℕ) (pred : ∀ j : Fin r.axes.length,
      (predecessors cut ls r.axes[j]).length ≤ a)
    (budget : ∀ s ∈ ls, leftBudget s.axes.length ≤ b) :
    ∀ s ∈ subsets r.axes.length, ((right cut ls r).terms s).length ≤ r.axes.length*(1+a*b) := by
  intro s hs
  apply (flatten_bound s _ (1+a*b) ?_).trans
  · exact Nat.mul_le_mul_right _ (subset_size hs)
  · intro j _
    change (inherited cut ls r j).length ≤ _
    rw [inherited,List.length_append]
    apply Nat.add_le_add_left _ 1
    apply (sum_map_bound _ _ b ?_).trans (Nat.mul_le_mul_right b (pred j))
    rintro ⟨src,k⟩ h
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hm
    cases eq
    exact (left_frame_size ..).trans (budget _ hv)

theorem paired_right_size (cut : α → Bool) [DecidableEq α] (ls : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) (a b : ℕ) (pred : ∀ j : Fin r.axes.length,
      (predecessors cut ls r.axes[j]).length ≤ a)
    (budget : ∀ s ∈ ls, leftBudget s.axes.length ≤ b) :
    (((right cut ls r).frame i).expand).length ≤ rightBudget r.axes.length (r.axes.length*(1+a*b)) := by
  exact right_frame_size _ i _ (paired_terms_size cut ls r a b pred budget)

theorem number_axes (j : ℕ) (p : Poly α) : (number j p).map OldSite.axes = p := by
  simpa only [number,List.map_map,Function.comp_def] using List.zipIdx_map_fst 0 p

theorem predecessors_size [DecidableEq α] (cut : α → Bool) (j : ℕ) (p : Poly α) (w : α)
    (d : ℕ) (arity : degreeLE p d) :
    (predecessors cut (number j p) w).length ≤ (p.filter (fun t => w ∈ t)).length*d := by
  have aux (ss : List (OldSite α)) (h : ∀ s ∈ ss, s.axes.length ≤ d) :
      (predecessors cut ss w).length ≤ (ss.filter (fun s => w ∈ s.axes)).length*d := by
    induction ss with
    | nil => simp [predecessors]
    | cons s ss ih =>
      have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      let ids := (List.finRange s.axes.length).filter (fun i => cut w && decide (s.axes[i] = w))
      have size : ids.length ≤ d := (List.length_filter_le ..).trans (by simpa using h s (by simp))
      by_cases hw : w ∈ s.axes
      · simpa [predecessors,List.flatMap_cons,hw,Nat.add_mul,Nat.add_comm,ids] using Nat.add_le_add size tail
      · have empty : ids = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i _
          have ne : s.axes[i] ≠ w := fun eq => hw (eq ▸ List.getElem_mem _)
          simp only [Bool.and_eq_true,decide_eq_true_eq,not_and]; exact fun _ => ne
        change (ids.map _ ++ predecessors cut ss w).length ≤ _
        simp [empty,hw,tail]
  have raw := number_axes j p
  have hh := aux (number j p) (by
    intro s hs
    exact arity _ (raw ▸ List.mem_map.mpr ⟨s,hs,rfl⟩))
  have e := congrArg (fun q => (q.filter (fun t => w ∈ t)).length) raw
  simp only [← List.countP_eq_length_filter,List.countP_map,Function.comp_def] at e hh ⊢
  exact hh.trans_eq (congrArg (· * d) e)

/-- Count occurrences on the preceding side of an actual cut by injecting
their positions into the receiver's explicit neighbor set. -/
private theorem left_hits [DecidableEq α] (ps : List (Poly α)) (cut : ℕ → α → Bool)
    (i : Fin ps.length) (v : OccurrenceGraph.Site ps) (adj : i.val+1 = v.1.val)
    (a : α) (ha : a ∈ OccurrenceGraph.term ps v) (hc : cut v.1.val a) :
    ((ps.get i).filter (fun t => a ∈ t)).length ≤ (OccurrenceGraph.graph ps cut).degree := by
  let p := ps.get i
  let ids := (List.finRange p.length).filter (fun k => a ∈ p.get k)
  have count : ids.length = (p.filter (fun t => a ∈ t)).length := by
    have e := congrArg (fun q => (q.filter (fun t => a ∈ t)).length) (List.map_get_finRange p)
    simpa only [← List.countP_eq_length_filter,List.countP_map,Function.comp_def,ids] using e
  let G := OccurrenceGraph.graph ps cut
  let enc (k : ↥ids.toFinset) : ↥(G.neighbors v) :=
    ⟨⟨i,k.val⟩,(OccurrenceGraph.adjacent ps cut _ _).mpr (Or.inr
      ⟨adj,a,by simpa [ids,p,OccurrenceGraph.term] using k.property,hc,ha⟩)⟩
  have inj : Function.Injective enc := by
    intro k l eq
    exact Subtype.ext (Fin.ext (congrArg (fun v : ↥(G.neighbors _) => v.val.2.val) eq))
  calc
    _ = ids.length := count.symm
    _ = ids.toFinset.card := (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
    _ ≤ (G.neighbors v).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc inj
    _ ≤ _ := G.degree_bound v

/-- The full expanded right frame, with both predicate multiplicity and old
site arity discharged using the actual old incidence graph. -/
theorem right_size_on_graph {α : Type} [DecidableEq α] (ps : List (Poly α)) (cut : ℕ → α → Bool)
    (i : Fin ps.length) (v : OccurrenceGraph.Site ps) (adj : i.val+1 = v.1.val)
    (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    let r : OldSite α := ⟨⟨v.1.val,v.2.val⟩,OccurrenceGraph.term ps v⟩
    let a := (OccurrenceGraph.graph ps cut).degree
    ∀ k : Fin r.axes.length,
      (((right (cut v.1.val) (number i.val (ps.get i)) r).frame k).expand).length ≤
        rightBudget r.axes.length (r.axes.length*(1+(a*d)*leftBudget d)) := by
  dsimp only
  intro k
  apply paired_right_size
  · intro j
    let w := (OccurrenceGraph.term ps v).get j
    change (predecessors (cut v.1.val) (number i.val (ps.get i)) w).length ≤ _
    by_cases hc : cut v.1.val w
    · exact (predecessors_size _ _ _ w d (arity _ (List.get_mem ..))).trans
        (Nat.mul_le_mul_right d (left_hits ps cut i v adj w (List.get_mem ..) hc))
    · simp [predecessors,hc]
  · intro s hs
    have m : s.axes ∈ (number i.val (ps.get i)).map OldSite.axes := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [number_axes] at m
    have h := arity (ps.get i) (List.get_mem ..) s.axes m
    unfold leftBudget; gcongr

/-- An arity-only constant. Evaluating it at twelve makes it absolute. -/
def frameConstant (d : ℕ) := rightBudget d (d*(1+d*leftBudget d))

theorem budget_quadratic (k d a : ℕ) (hk : k ≤ d) :
    rightBudget k (k*(1+(a*d)*leftBudget d)) ≤ frameConstant d * (a+1)^2 := by
  let N := 2^d
  let P := d*(1+d*leftBudget d)
  let Z := 1+2*(N*P*189)
  have hn : 2^k ≤ N := Nat.pow_le_pow_right (by decide) hk
  have hp : k*(1+(a*d)*leftBudget d) ≤ P*(a+1) := by
    calc
      _ ≤ d*(1+(a*d)*leftBudget d) := Nat.mul_le_mul_right _ hk
      _ ≤ _ := by dsimp [P]; ring_nf; omega
  have hz : 1+2*(2^k*(k*(1+(a*d)*leftBudget d))*189) ≤ Z*(a+1) := by
    calc
      _ ≤ 1+2*(N*(P*(a+1))*189) := by gcongr
      _ ≤ _ := by dsimp [Z]; ring_nf; omega
  calc
    _ ≤ 2+N*(N*((Z*(a+1))*(Z*(a+1)))) := by dsimp only [rightBudget]; exact Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul hz hz))) 2
    _ ≤ _ := by change _ ≤ (2+N*(N*(Z*Z)))*(a+1)^2; ring_nf; omega

theorem right_frame_quadratic {α : Type} [DecidableEq α] (ps : List (Poly α)) (cut : ℕ → α → Bool)
    (i : Fin ps.length) (v : OccurrenceGraph.Site ps) (adj : i.val+1 = v.1.val)
    (d : ℕ) (arity : ∀ p ∈ ps, degreeLE p d) :
    let r : OldSite α := ⟨⟨v.1.val,v.2.val⟩,OccurrenceGraph.term ps v⟩
    ∀ k : Fin r.axes.length,
      (((right (cut v.1.val) (number i.val (ps.get i)) r).frame k).expand).length ≤
        frameConstant d *((OccurrenceGraph.graph ps cut).degree+1)^2 := by
  intro r k
  have hd : r.axes.length ≤ d := arity _ (List.get_mem ..) _ (List.get_mem ..)
  exact (right_size_on_graph ps cut i v adj d arity k).trans (budget_quadratic _ _ _ hd)

end Pairing
end DepthReduction
