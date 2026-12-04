module

public import DepthReduction.Manuscript.DepthCompiler
public import DepthReduction.Manuscript.Consequences
public import DepthReduction.Manuscript.BoundedAritySpread
public import Mathlib.Algebra.Order.Floor.Div

/-! # Weighted path scheduling and the retimed spread envelope -/

@[expose] public section

namespace DepthReduction.Manuscript.WeightedRetime

open Circuit
open scoped Nat

/-- A path in a dependency DAG, listed from its latest vertex to its
earliest one. The vertex numbers are a topological ordering. -/
inductive Path (edge : ℕ → ℕ → Bool) : ℕ → List ℕ → Prop
  | start (i : ℕ) : Path edge i [i]
  | step {i j : ℕ} {xs : List ℕ} : Path edge i xs → i < j → edge i j = true →
      Path edge j (j :: xs)

/-- Earliest finishing time when adjacent dependencies must finish
before the next gate can start. Only preceding vertices are consulted. -/
def finish (edge : ℕ → ℕ → Bool) (weight : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range i).attach.sup fun j =>
    if edge j.1 i then finish edge weight j.1 else 0) + weight i
termination_by i
decreasing_by exact Finset.mem_range.mp j.2

theorem finish_dep (edge : ℕ → ℕ → Bool) (weight : ℕ → ℕ) {i j : ℕ}
    (lt : i < j) (adj : edge i j = true) :
    finish edge weight i + weight j ≤ finish edge weight j := by
  conv_rhs => rw [finish]
  apply Nat.add_le_add_right
  have h := Finset.le_sup (f := fun k : {k // k ∈ Finset.range j} =>
    if edge k.1 j then finish edge weight k.1 else 0)
    (Finset.mem_attach _ ⟨i,Finset.mem_range.mpr lt⟩)
  simpa only [adj,ite_true] using h

/-- A finishing time is the weight of an actual dependency path. -/
theorem finish_path (edge : ℕ → ℕ → Bool) (weight : ℕ → ℕ) (i : ℕ) :
    ∃ xs, Path edge i xs ∧ finish edge weight i = (xs.map weight).sum := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let f : {j // j ∈ Finset.range i} → ℕ :=
      fun j => if edge j.1 i then finish edge weight j.1 else 0
    let m := (Finset.range i).attach.sup f
    have eq : finish edge weight i = m + weight i := by rw [finish]
    by_cases zero : m = 0
    · exact ⟨[i],.start i,by simp [eq,zero]⟩
    · have hne : (Finset.range i).attach.Nonempty := by
        by_contra hn
        apply zero
        dsimp only [m]
        rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        rfl
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup _ hne f
      have hj' : f j = m := hj.symm
      have adj : edge j.1 i = true := by
        cases h : edge j.1 i
        · exact False.elim (zero (hj'.symm.trans (by simp [f,h])))
        · rfl
      have lt := Finset.mem_range.mp j.2
      obtain ⟨xs,path,hx⟩ := ih j.1 lt
      refine ⟨i::xs,.step path lt adj,?_⟩
      rw [eq,← hj',show f j = finish edge weight j.1 by simp [f,adj],hx]
      simp only [List.map_cons,List.sum_cons,Nat.add_comm]

/-- Clifford gates count one clock and T gates count the full bucket length. -/
def clockWeight (h : ℕ) (isT : ℕ → Bool) (i : ℕ) : ℕ := if isT i then h else 1

private theorem path_weight (h : ℕ) (hp : 0 < h) (isT : ℕ → Bool) (xs : List ℕ) :
    (xs.map (clockWeight h isT)).sum = xs.length + (h-1)*xs.countP isT := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases t : isT i
    · simp [clockWeight,t,ih,Nat.add_assoc,Nat.add_left_comm]
    · simp only [List.map_cons,List.sum_cons,clockWeight,t,ite_true,ih,List.length_cons,
        List.countP_cons,Nat.mul_succ]
      omega

/-- The weighted schedule is controlled by the original path length
and its maximum T count, independently of the size of the gate list. -/
theorem finish_bound (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h D t i : ℕ) (hp : 0 < h)
    (paths : ∀ xs, Path edge i xs → xs.length ≤ D ∧ xs.countP isT ≤ t) :
    finish edge (clockWeight h isT) i ≤ D+(h-1)*t := by
  obtain ⟨xs,path,eq⟩ := finish_path edge (clockWeight h isT) i
  rw [eq,path_weight h hp]
  exact Nat.add_le_add (paths xs path).1 (Nat.mul_le_mul_left _ (paths xs path).2)

/-- Use zero-based buckets of positive finishing times. -/
def bucket (h score : ℕ) : ℕ := (score-1)/h

theorem bucket_dep (edge : ℕ → ℕ → Bool) (weight : ℕ → ℕ) (h : ℕ)
    {i j : ℕ} (lt : i < j) (adj : edge i j = true) :
    bucket h (finish edge weight i) ≤ bucket h (finish edge weight j) := by
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right ((Nat.le_add_right _ _).trans (finish_dep edge weight lt adj)) _

/-- A direct dependency into a T gate separates the finishing-time
buckets of the two vertices. -/
theorem bucket_dep_into_t (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h : ℕ) (hp : 0 < h)
    {i j : ℕ} (lt : i < j) (adj : edge i j = true) (t : isT j = true)
    (ip : 0 < finish edge (clockWeight h isT) i) :
    bucket h (finish edge (clockWeight h isT) i) < bucket h (finish edge (clockWeight h isT) j) := by
  have le := finish_dep edge (clockWeight h isT) lt adj
  simp only [clockWeight,t,ite_true] at le
  have shifted : finish edge (clockWeight h isT) i-1+h ≤ finish edge (clockWeight h isT) j-1 := by
    omega
  have add := Nat.div_le_div_right (c := h) shifted
  rw [Nat.add_div_right _ hp] at add
  exact add

def bucketSize (D t : ℕ) : ℕ := max 1 (D ⌈/⌉ (t+1))

theorem bucketSize_mul (D t : ℕ) : bucketSize D t*(t+1) ≤ D+t+1 := by
  rw [bucketSize,max_mul,Nat.one_mul]
  apply max_le (by omega)
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self ..).trans (by omega)

/-- The weighted scores occupy at most twice the maximum path T count
plus one buckets. This conclusion concerns the dependency graph,
before building and verifying the physical retimed clocks. -/
theorem bucket_bound (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (D t i : ℕ)
    (paths : ∀ xs, Path edge i xs → xs.length ≤ D ∧ xs.countP isT ≤ t) :
    bucket (bucketSize D t) (finish edge (clockWeight (bucketSize D t) isT) i) < 2*t+1 := by
  let h := bucketSize D t
  have hp : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have f := finish_bound edge isT h D t i hp paths
  have hd : D ≤ h*(t+1) :=
    (le_smul_ceilDiv (b := D) (Nat.succ_pos t)).trans
      (by change (t+1)*(D ⌈/⌉ (t+1)) ≤ h*(t+1)
          rw [Nat.mul_comm (t+1)]
          exact Nat.mul_le_mul_right _ (le_max_right ..))
  change (finish edge (clockWeight h isT) i-1)/h < 2*t+1
  apply (Nat.div_lt_iff_lt_mul hp).2
  have cap : finish edge (clockWeight h isT) i ≤ (2*t+1)*h := by
    calc
      _ ≤ D+h*t := f.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t (Nat.sub_le ..)) _)
      _ ≤ h*(t+1)+h*t := Nat.add_le_add_right hd _
      _ = _ := by ring
  have pos : 0 < (2*t+1)*h := Nat.mul_pos (Nat.succ_pos _) hp
  omega

/-- Grouping (q) retimed buckets with per-Clifford spread (2^{h+1})
gives an exponent linear in the bucket length and quadratic in the
group size. This form can be used without the original depth bound. -/
theorem bucket_group_envelope (C : DepthCompiler) (n q h : ℕ) :
    C.spreadWidth n q (2*2^h) ≤ C.widthFactor*((n+1)*(q+1))^8 *
      2^((h+2)*(C.spreadExponent*(q+1)^2)) := by
  unfold DepthCompiler.spreadWidth
  have base : 2*2^h+2 ≤ 2^(h+2) := by
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    rw [pow_add]
    omega
  calc
    _ ≤ (C.widthFactor*((n+1)*(q+1))^8)*(2^(h+2))^(C.spreadExponent*(q+1)^2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ = _ := by rw [← pow_mul]

/-- The resource calculation for a retimed source. The hypotheses here
are its certified spread, its T-depth, and the original path budget.
The construction of the retimed native source is a separate step. -/
theorem retimed_compilation (C : DepthCompiler) {n : ℕ} (s : Source n) (D t : ℕ)
    (tD : t ≤ D) (td : s.tDepth ≤ 2*t+1)
    (spread : s.Sparse (2*2^bucketSize D t)) :
    Paper.implementsWithin s.program C.hStar
      (C.widthFactor*((n+1)*(2*D+2))^8 * 2^((16*C.spreadExponent)*(D+1)*(t+1))) := by
  let h := bucketSize D t
  obtain ⟨R,q,hq,dq,wq⟩ := C.spread n (2*2^h) s spread
  refine ⟨R,q,hq,dq,wq.trans ?_⟩
  have len : s.tDepth+1 ≤ 2*D+2 := by omega
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ len) 8))
  have base : 2*2^h+2 ≤ 2^(h+2) := by
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    rw [pow_add]
    omega
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have size : (h+2)*(t+1) ≤ 4*(D+1) := by
    have w := bucketSize_mul D t
    change h*(t+1) ≤ D+t+1 at w
    rw [Nat.add_mul]
    omega
  have sq : (s.tDepth+1)^2 ≤ (2*(t+1))^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (h+2)*(C.spreadExponent*(2*(t+1))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
    _ = (4*C.spreadExponent)*((h+2)*(t+1))*(t+1) := by ring
    _ ≤ (4*C.spreadExponent)*(4*(D+1))*(t+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
    _ = _ := by ring


/-- Reserve slot zero in each bucket for T gates; the positive slots
keep the finishing-time order of the Clifford gates in that bucket. -/
def clockSlot (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h i : ℕ) : ℕ :=
  let f := finish edge (clockWeight h isT) i
  bucket h f*(h+1) + if isT i then 0 else (f-1)%h+1

private theorem score_pos (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h i : ℕ) (hp : 0 < h) :
    0 < finish edge (clockWeight h isT) i := by
  rw [finish]
  have hw : 0 < clockWeight h isT i := by cases b : isT i <;> simp [clockWeight,b,hp]
  exact Nat.add_pos_right _ hw

/-- All overlapping predecessors can remain before their successors
even when every T in a bucket moves to the start of that bucket. -/
theorem clockSlot_dep (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h : ℕ) (hp : 0 < h)
    {i j : ℕ} (lt : i < j) (adj : edge i j = true) :
    clockSlot edge isT h i < clockSlot edge isT h j := by
  let f := finish edge (clockWeight h isT) i
  let g := finish edge (clockWeight h isT) j
  let bi := bucket h f
  let bj := bucket h g
  let ri := if isT i then 0 else (f-1)%h+1
  let rj := if isT j then 0 else (g-1)%h+1
  have bi_le : bi ≤ bj := bucket_dep edge (clockWeight h isT) h lt adj
  have ri_le : ri ≤ h := by
    unfold ri
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt (Nat.mod_lt _ hp)
  change bi*(h+1)+ri < bj*(h+1)+rj
  rcases Nat.lt_or_eq_of_le bi_le with less | eq
  · have step := Nat.mul_le_mul_right (h+1) (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at step
    omega
  · have jC : isT j = false := by
      cases hT : isT j
      · rfl
      · exact False.elim ((ne_of_lt (bucket_dep_into_t edge isT h hp lt adj hT
          (score_pos edge isT h i hp))) eq)
    have time : f+1 ≤ g := by
      have hh := finish_dep edge (clockWeight h isT) lt adj
      simpa only [clockWeight,jC,Bool.false_eq_true,ite_false] using hh
    have mod_lt : (f-1)%h < (g-1)%h := by
      have hf := Nat.mod_add_div (f-1) h
      have hg := Nat.mod_add_div (g-1) h
      have quot : h*((f-1)/h) = h*((g-1)/h) := congrArg (h*·) eq
      rw [quot] at hf
      have pos := score_pos edge isT h i hp
      omega
    have order : ri < rj := by
      unfold ri rj
      simp only [jC,Bool.false_eq_true,ite_false]
      split <;> omega
    rw [eq]
    omega

/-- Insert occurrences stably, so only a strict clock inversion makes
two gates exchange positions. -/
def insertClock {I : Type} (key : I → ℕ) (i : I) : List I → List I
  | [] => [i]
  | j::js => if key i ≤ key j then i::j::js else j::insertClock key i js

def orderClocks {I : Type} (key : I → ℕ) : List I → List I
  | [] => []
  | i::is => insertClock key i (orderClocks key is)

private theorem mem_insertClock {I : Type} (key : I → ℕ) (i x : I) (xs : List I) :
    x ∈ insertClock key i xs ↔ x = i ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertClock]
  | cons j js ih =>
    by_cases h : key i ≤ key j <;> simp [insertClock,h,ih,or_left_comm]

theorem mem_orderClocks {I : Type} (key : I → ℕ) (i : I) (xs : List I) :
    i ∈ orderClocks key xs ↔ i ∈ xs := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp [orderClocks,mem_insertClock,ih]

private theorem insertClock_sweep {I W : Type} [DecidableEq W] (key : I → ℕ)
    (g : I → Gate W) (i : I) (xs : List I)
    (commute : ∀ j ∈ xs, key j < key i → Disjoint (g i).support (g j).support)
    (ψ : Ket W) :
    sweep ((insertClock key i xs).map g) ψ = sweep (xs.map g) ((g i).act ψ) := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : key i ≤ key j
    · simp [insertClock,hj,sweep_cons]
    · simp only [insertClock,hj,ite_false,List.map_cons,sweep_cons]
      rw [ih (fun t ht => commute t (List.mem_cons_of_mem _ ht))]
      rw [ExtractionOrdering.gate_commute _ _ (commute j List.mem_cons_self (by omega))]

/-- Retiming a gate list by its assigned clock preserves its whole-ket
action whenever only disjoint gates move across one another. -/
theorem orderClocks_sweep {I W : Type} [DecidableEq W] (key : I → ℕ)
    (g : I → Gate W) (xs : List I)
    (causal : xs.Pairwise (fun i j => key j < key i → Disjoint (g i).support (g j).support))
    (ψ : Ket W) : sweep ((orderClocks key xs).map g) ψ = sweep (xs.map g) ψ := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons i is ih =>
    rw [orderClocks,insertClock_sweep key g i _ _ ψ,ih causal.of_cons]
    · rfl
    · intro j hj
      exact (List.pairwise_cons.mp causal).1 j ((mem_orderClocks key j is).mp hj)

private theorem insertClock_sorted {I : Type} (key : I → ℕ) (i : I) (xs : List I)
    (sorted : xs.Pairwise (fun a b => key a ≤ key b)) :
    (insertClock key i xs).Pairwise (fun a b => key a ≤ key b) := by
  induction xs with
  | nil => simp [insertClock]
  | cons j js ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : key i ≤ key j
    · simpa only [insertClock,h,ite_true,List.pairwise_cons] using
        And.intro (fun x hx => (List.mem_cons.mp hx).elim
          (fun e => e.symm ▸ h) (fun hx' => h.trans (le x hx'))) sorted
    · simp only [insertClock,h,ite_false,List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih tail⟩
      rcases (mem_insertClock key i x js).mp hx with rfl | hx
      · omega
      · exact le x hx

theorem orderClocks_sorted {I : Type} (key : I → ℕ) (xs : List I) :
    (orderClocks key xs).Pairwise (fun a b => key a ≤ key b) := by
  induction xs with
  | nil => simp [orderClocks]
  | cons i is ih => exact insertClock_sorted key i _ ih

private theorem split_clock {I : Type} (key : I → ℕ) (a : ℕ) (xs : List I)
    (sorted : xs.Pairwise (fun i j => key i ≤ key j))
    (start : ∀ i ∈ xs, a ≤ key i) :
    xs.filter (fun i => decide (key i = a)) ++ xs.filter (fun i => decide (a < key i)) = xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    have ai := start i List.mem_cons_self
    by_cases eq : key i = a
    · simpa [eq] using congrArg (i :: ·)
        (ih sorted.of_cons (fun j hj => start j (List.mem_cons_of_mem _ hj)))
    · have lt : a < key i := by omega
      have tail : is.filter (fun j => decide (key j = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have := (List.pairwise_cons.mp sorted).1 j hj
        simpa using (show key j ≠ a by omega)
      have tail' : is.filter (fun j => decide (a < key j)) = is := by
        apply List.filter_eq_self.mpr
        intro j hj
        have := (List.pairwise_cons.mp sorted).1 j hj
        simp only [decide_eq_true_eq]
        omega
      simp [eq,lt,tail,tail']

private theorem filters_flatten {I : Type} (key : I → ℕ) (a len : ℕ) (xs : List I)
    (sorted : xs.Pairwise (fun i j => key i ≤ key j))
    (bounds : ∀ i ∈ xs, a ≤ key i ∧ key i < a+len) :
    ((List.range' a len).flatMap fun c => xs.filter (fun i => decide (key i = c))) = xs := by
  induction len generalizing a xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons i is => have := bounds i List.mem_cons_self; omega
  | succ len ih =>
    let ys := xs.filter (fun i => decide (a < key i))
    have cap : ∀ i ∈ ys, a+1 ≤ key i ∧ key i < a+1+len := by
      intro i hi
      obtain ⟨hx,hp⟩ := List.mem_filter.mp hi
      have ht := bounds i hx
      simp only [decide_eq_true_eq] at hp
      omega
    rw [List.range'_succ,List.flatMap_cons]
    have tail : ((List.range' (a+1) len).flatMap fun c =>
        xs.filter (fun i => decide (key i = c))) = ys := by
      rw [← ih (a+1) ys (sorted.filter _) cap]
      have congrList {A B : Type} (l : List A) (f g : A → List B)
          (eq : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.flatMap_cons]
          rw [eq a List.mem_cons_self,ih (fun b hb => eq b (List.mem_cons_of_mem _ hb))]
      apply congrList
      intro c hc
      obtain ⟨index,_,rfl⟩ := List.mem_range'.mp hc
      unfold ys
      rw [List.filter_filter]
      apply List.filter_congr
      intro i hi
      simp
      omega
    rw [tail]
    exact split_clock key a xs sorted (fun i hi => (bounds i hi).1)

/-- Retiming into actual disjoint-support circuit layers, with an exact
flat gate order and a prescribed number of clocks. -/
theorem packClocks {I W : Type} [DecidableEq W] (key : I → ℕ) (g : I → Gate W)
    (xs : List I) (clocks : ℕ)
    (causal : xs.Pairwise (fun i j => key j < key i → Disjoint (g i).support (g j).support))
    (nodup : xs.Nodup)
    (same : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → key i = key j → Disjoint (g i).support (g j).support)
    (cap : ∀ i ∈ xs, key i < clocks) :
    ∃ p : Program W, ∃ len : p.length = clocks, (∀ ψ, run p ψ = sweep (xs.map g) ψ) ∧
      ∀ c (hc : c < clocks), (p[c]'(len ▸ hc)).gates = ((orderClocks key xs).filter
        (fun i => decide (key i = c))).map g := by
  let ys := orderClocks key xs
  have nd : ys.Nodup := by
    have insert_perm (i : I) (zs : List I) : (insertClock key i zs).Perm (i::zs) := by
      induction zs with
      | nil => exact .refl _
      | cons j js ih =>
        by_cases le : key i ≤ key j
        · simp [insertClock,le]
        · simpa only [insertClock,le,ite_false] using (ih.cons j).trans (.swap i j js)
    have perm : ys.Perm xs := by
      change (orderClocks key xs).Perm xs
      clear causal same cap nodup
      induction xs with
      | nil => exact .nil
      | cons i is ih => exact (insert_perm i _).trans (ih.cons i)
    exact perm.nodup_iff.mpr nodup
  let make (c : ℕ) : Layer W :=
    ⟨(ys.filter (fun i => decide (key i = c))).map g, by
      refine List.Pairwise.map g (fun _ _ h => h) ?_
      apply List.Pairwise.imp_of_mem _ (nd.filter _)
      intro i j hi hj ne
      obtain ⟨hi',ei⟩ := List.mem_filter.mp hi
      obtain ⟨hj',ej⟩ := List.mem_filter.mp hj
      simp only [decide_eq_true_eq] at ei ej
      exact same i ((mem_orderClocks key i xs).mp hi') j ((mem_orderClocks key j xs).mp hj') ne
        (ei.trans ej.symm)⟩
  let p := (List.range' 0 clocks).map make
  refine ⟨p,by simp [p],fun ψ => ?_,fun c hc => ?_⟩
  · rw [run_flatten,← orderClocks_sweep key g xs causal ψ]
    have eq := filters_flatten key 0 clocks ys (orderClocks_sorted key xs)
      (fun i hi => ⟨Nat.zero_le _,by simpa using cap i ((mem_orderClocks key i xs).mp hi)⟩)
    have mapped := congrArg (List.map g) eq
    simpa only [p,List.flatMap_map,Function.comp_def,make,List.map_flatMap,ys] using
      congrArg (fun gs => sweep gs ψ) mapped
  · simp [p,make,ys]

/-- The gate list is indexed by occurrences, with an edge between
chronologically ordered gates whenever their supports intersect. -/
def overlapEdge {W : Type} [DecidableEq W] (gs : List (Gate W)) (i j : ℕ) : Bool :=
  if hi : i < gs.length then
    if hj : j < gs.length then decide (¬Disjoint gs[i].support gs[j].support) else false
  else false

def tGate {W : Type} [DecidableEq W] : Gate W → Bool
  | .T _ => true
  | _ => false

def tAt {W : Type} [DecidableEq W] (gs : List (Gate W)) (i : ℕ) : Bool :=
  if hi : i < gs.length then tGate gs[i] else false

private theorem slot_mod (edge : ℕ → ℕ → Bool) (isT : ℕ → Bool) (h i : ℕ)
    (hp : 0 < h) :
    clockSlot edge isT h i % (h+1) = 0 ↔ isT i = true := by
  unfold clockSlot
  rw [Nat.mul_add_mod_self_right]
  cases b : isT i with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,ite_false,iff_false]
    rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (finish edge (clockWeight h isT) i - 1) hp; omega)]
    omega

/-- An exact physical schedule with one T clock and a bounded number
of Clifford clocks in each weighted bucket. The path hypothesis uses the
actual support overlaps of the native gate list. -/
theorem retimeClocks {W : Type} [DecidableEq W] (gs : List (Gate W)) (D t : ℕ)
    (paths : ∀ i < gs.length, ∀ xs, Path (overlapEdge gs) i xs →
      xs.length ≤ D ∧ xs.countP (tAt gs) ≤ t) :
    let h := bucketSize D t
    ∃ p : Program W, ∃ _len : p.length = (2*t+1)*(h+1),
      (∀ ψ, run p ψ = sweep gs ψ) ∧
      ∀ c (hc : c < p.length), ∀ g ∈ (p[c]).gates, g ∈ gs ∧
        (tGate g = true ↔ c % (h+1) = 0) := by
  let h := bucketSize D t
  let key (i : Fin gs.length) := clockSlot (overlapEdge gs) (tAt gs) h i
  let g (i : Fin gs.length) := gs[i.1]
  have hp : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have deps (i j : Fin gs.length) (lt : i < j)
      (hd : ¬Disjoint (g i).support (g j).support) : key i < key j := by
    apply clockSlot_dep _ _ _ hp lt
    simp [overlapEdge,i.isLt,j.isLt,g,hd]
  have causal : (List.finRange gs.length).Pairwise
      (fun i j => key j < key i → Disjoint (g i).support (g j).support) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt inv
    by_contra hd
    have order : (List.finRange gs.length)[i] < (List.finRange gs.length)[j] := by
      simpa only [List.getElem_finRange, Fin.lt_def,Fin.val_cast] using lt
    exact (not_lt_of_ge (Nat.le_of_lt inv)) (deps _ _ order hd)
  have cap (i : Fin gs.length) : key i < (2*t+1)*(h+1) := by
    let f := finish (overlapEdge gs) (clockWeight h (tAt gs)) i
    have b : bucket h f < 2*t+1 := bucket_bound _ _ D t i (paths i i.isLt)
    have step := Nat.mul_le_mul_right (h+1) (Nat.succ_le_of_lt b)
    rw [Nat.succ_mul] at step
    unfold key clockSlot
    change bucket h f*(h+1)+(if tAt gs i then 0 else (f-1)%h+1) < _
    have rem := Nat.mod_lt (f-1) hp
    split <;> omega
  obtain ⟨p,len,runEq,atClock⟩ := packClocks key g (List.finRange gs.length)
    ((2*t+1)*(h+1)) causal (List.nodup_finRange _) (by
      intro i _ j _ ne eq
      by_contra hd
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact (ne_of_lt (deps i j lt hd)) eq
      · exact (ne_of_gt (deps j i gt fun h => hd h.symm)) eq)
    (fun i _ => cap i)
  refine ⟨p,len,fun ψ => ?_,fun c hc gate hg => ?_⟩
  · simpa only [g,List.map_getElem_finRange] using runEq ψ
  · have hc' : c < (2*t+1)*(h+1) := len ▸ hc
    rw [atClock c hc'] at hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have eq := (List.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at eq
    refine ⟨List.getElem_mem _, ?_⟩
    rw [← eq,slot_mod _ _ _ _ hp]
    simp [tAt,i.isLt,g]

private theorem build_source {n : ℕ} (h k q : ℕ) (hk : 1 ≤ k)
    (lead p : Program (Fin n)) (cl : GeneralClifford.IsClifford lead)
    (sp : Seed.Native.Spread.Sparse lead (2*k^h))
    (len : p.length = q*(h+1))
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k)
    (clocks : ∀ i (hi : i < p.length), ∀ g ∈ (p[i]).gates,
      tGate g = true ↔ i%(h+1) = 0) :
    ∃ src : Seed.Native.Spread.Source n (2*k^h), src.tDepth = q ∧ src.flatten = lead ++ p := by
  induction q generalizing lead p with
  | zero =>
    have e : p = [] := by simpa using len
    subst p
    exact ⟨.finish lead cl sp,rfl,by simp [Seed.Native.Spread.Source.flatten]⟩
  | succ q ih =>
    cases p with
    | nil => simp at len
    | cons l p =>
      have tl : Seed.Native.Spread.OnlyT l := by
        intro g hg
        have ht := (clocks 0 (by simp) g hg).2 (by simp)
        cases g <;> simp_all [tGate]
      have hd : h ≤ p.length := by
        simp only [List.length_cons,Nat.succ_mul] at len
        omega
      have range : ∀ i (hi : i < p.length), ∀ g ∈ (p[i]).gates,
          tGate g = true ↔ (i+1)%(h+1) = 0 :=
        fun i hi => clocks (i+1) (by simp [hi])
      let front := p.take h
      let tail := p.drop h
      have front_cl : GeneralClifford.IsClifford front := by
        intro layer hl g hg wire eq
        obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hl
        have ilt : i < h := by simpa [front,List.length_take,hd] using hi
        have ip : i < p.length := ilt.trans_le hd
        have eqLay : p[i] = layer := (List.getElem_take (h := hi)).symm.trans e
        have hf := (range i ip g (eqLay ▸ hg)).1 (by simp [eq,tGate])
        rw [Nat.mod_eq_of_lt (by omega)] at hf
        omega
      have front_sp : Seed.Native.Spread.Sparse front (2*k^h) := by
        apply Sparse.of_arity_depth _ _ _ hk (by simp [front])
        intro layer hl
        exact arity layer (List.mem_cons_of_mem _ (List.mem_of_mem_take hl))
      have tail_len : tail.length = q*(h+1) := by
        simp only [List.length_cons,Nat.succ_mul] at len
        simp only [tail,List.length_drop]
        omega
      have tail_clock (i : ℕ) (hi : i < tail.length) (g : Gate (Fin n))
          (hg : g ∈ (tail[i]).gates) : tGate g = true ↔ i%(h+1) = 0 := by
        have ip : h+i < p.length := by
          simp only [tail,List.length_drop] at hi
          omega
        have hh := range (h+i) ip g (by simpa only [tail,List.getElem_drop] using hg)
        convert hh using 2
        rw [show h+i+1 = i+(h+1)*1 by omega,Nat.add_mul_mod_self_left]
      obtain ⟨src,dt,hs⟩ := ih front tail front_cl front_sp tail_len
        (fun l' hl' => arity l' (List.mem_cons_of_mem _ (List.mem_of_mem_drop hl'))) tail_clock
      refine ⟨.step lead cl sp l tl src,by simp [Seed.Native.Spread.Source.tDepth,dt],?_⟩
      simp only [Seed.Native.Spread.Source.flatten,hs,front,tail,List.take_append_drop]

/-- Retiming a native gate list on a finite register yields a source
with at most two buckets per path T gate plus one, and exact action on
every ket. The spread cap counts qubits before Pauli coordinates. -/
theorem retimed_source {n : ℕ} (gs : List (Gate (Fin n))) (D t k : ℕ) (hk : 1 ≤ k)
    (arity : ∀ g ∈ gs, g.support.card ≤ k)
    (paths : ∀ i < gs.length, ∀ xs, Path (overlapEdge gs) i xs →
      xs.length ≤ D ∧ xs.countP (tAt gs) ≤ t) :
    ∃ src : Source n, src.tDepth = 2*t+1 ∧ src.Sparse (2*k^bucketSize D t) ∧
      ∀ ψ, run src.program ψ = sweep gs ψ := by
  let h := bucketSize D t
  obtain ⟨p,len,action,clocks⟩ := retimeClocks gs D t paths
  have cap : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k := by
    intro l hl g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
    exact arity g (clocks i hi g hg).1
  obtain ⟨s,dt,flat⟩ := build_source h k (2*t+1) hk [] p (by simp [GeneralClifford.IsClifford])
    (Sparse.mono (by have := Nat.pow_pos (a := k) (n := h) (show 0 < k by omega); omega) Sparse.nil)
    len cap (fun i hi g hg => (clocks i hi g hg).2)
  refine ⟨ofSpread s,(ofSpread_tDepth s).trans dt,ofSpread_sparse s,fun ψ => ?_⟩
  rw [Source.program_run,ofSpread_run,flat,List.nil_append,action]

private def originalClock {W : Type} [DecidableEq W] : Program W → ℕ → ℕ
  | [], _ => 0
  | l::p, i => if i < l.gates.length then 0 else originalClock p (i-l.gates.length)+1

private theorem originalClock_lt {W : Type} [DecidableEq W] (p : Program W) (i : ℕ)
    (hi : i < (p.flatMap Layer.gates).length) : originalClock p i < p.length := by
  induction p generalizing i with
  | nil => simp at hi
  | cons l p ih =>
    simp only [originalClock,List.length_cons]
    split
    · omega
    · have h' : i-l.gates.length < (p.flatMap Layer.gates).length := by
        simp only [List.flatMap_cons,List.length_append] at hi
        omega
      exact Nat.succ_lt_succ (ih _ h')

private theorem originalClock_dep {W : Type} [DecidableEq W] (p : Program W) (i j : ℕ)
    (lt : i < j) (edge : overlapEdge (p.flatMap Layer.gates) i j = true) :
    originalClock p i < originalClock p j := by
  have hj : j < (p.flatMap Layer.gates).length := by
    unfold overlapEdge at edge
    split at edge
    · split at edge
      · assumption
      · contradiction
    · contradiction
  have hi := lt.trans hj
  have overlap : ¬Disjoint (p.flatMap Layer.gates)[i].support (p.flatMap Layer.gates)[j].support := by
    simpa only [overlapEdge,hi,hj,dite_true,decide_eq_true_eq] using edge
  clear edge
  induction p generalizing i j with
  | nil => simp at hj
  | cons l p ih =>
    simp only [List.flatMap_cons] at hi hj overlap
    simp only [originalClock]
    by_cases hjl : j < l.gates.length
    · have hil := lt.trans hjl
      rw [List.getElem_append_left hil,List.getElem_append_left hjl] at overlap
      have disj := (List.pairwise_iff_getElem.mp l.disjoint) i j hil hjl lt
      exact False.elim (overlap disj)
    · by_cases hil : i < l.gates.length
      · simp [hil,hjl]
      · have hib : l.gates.length ≤ i := by omega
        have hjb : l.gates.length ≤ j := by omega
        have hj' : j-l.gates.length < (p.flatMap Layer.gates).length := by
          simp only [List.length_append] at hj
          omega
        have lt' : i-l.gates.length < j-l.gates.length := by omega
        rw [List.getElem_append_right hib,List.getElem_append_right hjb] at overlap
        simpa [hil,hjl] using Nat.succ_lt_succ (ih _ _ lt' hj' (lt'.trans hj') overlap)

/-- Support-overlap paths contain at most one gate per original clock.
This derives the length budget from the input circuit's physical packing. -/
theorem path_length_le_depth {W : Type} [DecidableEq W] (p : Program W)
    {i : ℕ} (hi : i < (p.flatMap Layer.gates).length) {xs : List ℕ}
    (path : Path (overlapEdge (p.flatMap Layer.gates)) i xs) : xs.length ≤ p.length := by
  have bound : xs.length ≤ originalClock p i+1 := by
    induction path with
    | start i => simp
    | @step i j xs _ lt adj ih =>
      have step := originalClock_dep p i j lt adj
      have prev := ih (lt.trans hi)
      simp only [List.length_cons]
      omega
  exact bound.trans (originalClock_lt p i hi)

/-- A native two-local circuit with a certified path budget has an
exact clean implementation with the weighted width exponent. -/
theorem native_retimed_compilation (C : DepthCompiler) {n : ℕ} (p : Program (Fin n)) (t : ℕ)
    (tD : t ≤ p.length)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs, Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    Paper.implementsWithin p C.hStar
      (C.widthFactor*((n+1)*(2*p.length+2))^8 *
        2^((16*C.spreadExponent)*(p.length+1)*(t+1))) := by
  obtain ⟨s,dt,sp,act⟩ := retimed_source (p.flatMap Layer.gates) p.length t 2 (by decide)
    (fun g hg => by
      obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hg
      exact arity l hl g hm)
    (fun _ hi _ path => ⟨path_length_le_depth p hi path,paths _ hi _ path⟩)
  have eq : run s.program = run p := funext fun ψ => (act ψ).trans (run_flatten p ψ).symm
  obtain ⟨R,r,sem,d,w⟩ := retimed_compilation C s p.length t tD dt.le sp
  exact ⟨R,r,eq ▸ sem,d,w⟩

/-- Consecutive source stages can be compiled into a reused zero work
bank. A separate constant-depth compilation implements the final Clifford. -/
theorem serial_source (C : DepthCompiler) {n : ℕ} (s : Source n) (b q r W : ℕ)
    (sp : s.Sparse b) (bp : 1 ≤ b) (fits : s.tDepth ≤ r*q)
    (width : C.spreadWidth n q b ≤ W) :
    Paper.implementsWithin s.program ((r+1)*C.hStar) W := by
  let R : Paper.Composition.Register := ⟨Fin (W-n),inferInstance,inferInstance⟩
  let assemble (stages : List (Stage n)) (last : Program (Fin n))
      (cl : GeneralClifford.IsClifford last) : Source n := ⟨stages,last,cl⟩
  have emptyCl : GeneralClifford.IsClifford ([] : Program (Fin n)) := by
    simp [GeneralClifford.IsClifford]
  have compile (stages : List (Stage n)) (last : Program (Fin n))
      (cl : GeneralClifford.IsClifford last) (hsp : (assemble stages last cl).Sparse b)
      (cap : stages.length ≤ q) :
      ∃ (out : Program (Fin n ⊕ Fin (W-n))), Clean out
        (run (stages.flatMap Source.stageProgram ++ last)) ∧ depth out ≤ C.hStar := by
    let a := assemble stages last cl
    obtain ⟨R,p,sem,d,w⟩ := C.spread n b a hsp
    exact fixed_workspace R p sem d
      (w.trans ((C.spreadWidth_mono le_rfl cap le_rfl).trans width))
  have nilSparse : Seed.Native.Spread.Sparse ([] : Program (Fin n)) b :=
    Sparse.mono bp Sparse.nil
  have build (count : ℕ) (stages : List (Stage n))
      (fit : stages.length ≤ count*q)
      (stsp : ∀ st ∈ stages, Seed.Native.Spread.Sparse st.clifford b) :
      ∃ out : Program (Fin n ⊕ Fin (W-n)), Clean out (run (stages.flatMap Source.stageProgram)) ∧
        depth out ≤ count*C.hStar := by
    induction count generalizing stages with
    | zero =>
      have e : stages = [] := by simpa using fit
      subst stages
      exact ⟨[],⟨1,by simp,fun ψ => by simp [run_nil]⟩,by simp [depth]⟩
    | succ count ih =>
      have drop : (stages.drop q).length ≤ count*q := by
        rw [List.length_drop]
        rw [Nat.succ_mul] at fit
        omega
      obtain ⟨f,hf,df⟩ := compile (stages.take q) [] emptyCl
        ⟨fun st hs => stsp st (List.mem_of_mem_take hs),nilSparse⟩ (by simp)
      obtain ⟨b,hb,db⟩ := ih (stages.drop q) drop (fun st hs => stsp st (List.mem_of_mem_drop hs))
      simp only [List.append_nil] at hf
      refine ⟨f++b,?_,?_⟩
      · simpa only [← List.flatMap_append,List.take_append_drop] using clean_append hf hb
      · unfold depth at *
        rw [List.length_append,Nat.succ_mul]
        omega
  obtain ⟨p,hp,dp⟩ := build r s.stages fits sp.1
  obtain ⟨last,hl,dl⟩ := compile [] s.last s.lastClifford ⟨by simp [assemble],sp.2⟩ (by simp)
  have hn : n ≤ W := by
    let finish := assemble [] s.last s.lastClifford
    obtain ⟨R,_,_,_,cap⟩ := C.spread n b finish ⟨by simp [finish,assemble],sp.2⟩
    have le := cap.trans ((C.spreadWidth_mono le_rfl (Nat.zero_le q) le_rfl).trans width)
    rw [Fintype.card_sum,Fintype.card_fin] at le
    omega
  refine ⟨R,p++last,?_,?_,?_⟩
  · simpa only [List.flatMap_nil,List.nil_append,Source.program] using clean_append hp hl
  · unfold depth at *
    rw [List.length_append,Nat.add_mul,Nat.one_mul]
    omega
  · change Fintype.card (Fin n ⊕ Fin (W-n)) ≤ W
    simp [Nat.add_sub_of_le hn]

set_option maxHeartbeats 800000 in
/-- A polynomial-width serial implementation, with a square-root size
for a group of buckets and a single-bucket fallback for large spread. -/
theorem serial_source_polynomial (C : DepthCompiler) {n : ℕ} (s : Source n) (h : ℕ)
    (sp : s.Sparse (2*2^h)) :
    let q := max 1 (((n+2).log2 / (h+2)).sqrt)
    Paper.implementsWithin s.program ((s.tDepth ⌈/⌉ q + 1)*C.hStar)
      (C.widthFactor * 2^8 * (n+2)^(16+8*C.spreadExponent)) := by
  let L := (n+2).log2
  let q := max 1 ((L/(h+2)).sqrt)
  let W := C.widthFactor * 2^8 * (n+2)^(16+8*C.spreadExponent)
  have qp : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have fits : s.tDepth ≤ (s.tDepth ⌈/⌉ q)*q := by
    simpa only [smul_eq_mul,Nat.mul_comm] using le_smul_ceilDiv (b := s.tDepth) qp
  have two : 2 ≤ n+2 := by omega
  have basic (d : ℕ) (cap : d ≤ n+2) :
      C.widthFactor*((n+1)*(d+1))^8 ≤ C.widthFactor*2^8*(n+2)^16 := by
    calc
      _ ≤ C.widthFactor*(2*(n+2)^2)^8 := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have hprod := Nat.mul_le_mul (show n+1 ≤ n+2 by omega) (show d+1 ≤ 2*(n+2) by omega)
        simpa [pow_two,Nat.mul_left_comm,Nat.mul_assoc] using hprod
      _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_assoc]
  have logPower (a : ℕ) : 2^(a*L) ≤ (n+2)^a := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  by_cases small : q = 1
  · have hb : max 1 (2*n)+2 ≤ (n+2)^2 := by
      by_cases hn : n = 0
      · subst n
        decide
      · rw [max_eq_right (by omega : 1 ≤ 2*n)]
        nlinarith
    have hexp : (max 1 (2*n)+2)^(C.spreadExponent*(1+1)^2) ≤ (n+2)^(8*C.spreadExponent) := by
      refine (Nat.pow_le_pow_left hb _).trans ?_
      rw [← pow_mul,show 2*(C.spreadExponent*(1+1)^2) = 8*C.spreadExponent by ring]
    have width : C.spreadWidth n q (max 1 (2*n)) ≤ W := by
      rw [small]
      unfold W DepthCompiler.spreadWidth
      rw [pow_add,← Nat.mul_assoc]
      exact Nat.mul_le_mul (basic 1 (by omega)) hexp
    exact serial_source C s _ q (s.tDepth ⌈/⌉ q) W
      ⟨fun st ht => Sparse.mono (le_max_right ..) (s.sparse_full.1 st ht),
        Sparse.mono (le_max_right ..) s.sparse_full.2⟩ (le_max_left ..) fits width
  · have qe : q = (L/(h+2)).sqrt := max_eq_right (by
      have hh : 1 ≤ q := le_max_left ..
      have hv : q ≤ (L/(h+2)).sqrt := by unfold q at *; omega
      exact hh.trans hv)
    have qcap : q ≤ n+2 := by
      rw [qe]
      exact (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _).trans (Nat.log2_le_self _))
    have cap : (h+2)*q^2 ≤ L := by
      rw [qe,Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self ..)
    have exp : (h+2)*(C.spreadExponent*(q+1)^2) ≤ (4*C.spreadExponent)*L := by
      have hs : (q+1)^2 ≤ (2*q)^2 := Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ (h+2)*(C.spreadExponent*(2*q)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
        _ = (4*C.spreadExponent)*((h+2)*q^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ cap
    have e : 2^((h+2)*(C.spreadExponent*(q+1)^2)) ≤ (n+2)^(8*C.spreadExponent) := by
      refine (Nat.pow_le_pow_right (by decide) exp).trans ((logPower _).trans ?_)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have width : C.spreadWidth n q (2*2^h) ≤ W := by
      calc
        _ ≤ _ := bucket_group_envelope C n q h
        _ ≤ (C.widthFactor*2^8*(n+2)^16)*(n+2)^(8*C.spreadExponent) :=
          Nat.mul_le_mul (basic q qcap) e
        _ = W := by dsimp only [W]; rw [pow_add _ 16, ← Nat.mul_assoc]
    have bp : 1 ≤ 2*2^h := by have := Nat.pow_pos (a := 2) (n := h) (by decide); omega
    exact serial_source C s _ q (s.tDepth ⌈/⌉ q) W sp bp fits width

/-- Serial path-sensitive compilation of the physical native program
with the discrete group-size threshold used in the polynomial envelope. -/
theorem native_retimed_serial (C : DepthCompiler) {n : ℕ} (p : Program (Fin n)) (t : ℕ)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs, Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    let q := max 1 (((n+2).log2 / (bucketSize p.length t+2)).sqrt)
    Paper.implementsWithin p (((2*t+1) ⌈/⌉ q+1)*C.hStar)
      (C.widthFactor * 2^8 * (n+2)^(16+8*C.spreadExponent)) := by
  obtain ⟨s,dt,sp,act⟩ := retimed_source (p.flatMap Layer.gates) p.length t 2 (by decide)
    (fun g hg => by
      obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hg
      exact arity l hl g hm)
    (fun _ hi _ path => ⟨path_length_le_depth p hi path,paths _ hi _ path⟩)
  have eq : run s.program = run p := funext fun ψ => (act ψ).trans (run_flatten p ψ).symm
  obtain ⟨R,r,sem,d,w⟩ := serial_source_polynomial C s (bucketSize p.length t) sp
  exact ⟨R,r,eq ▸ sem,dt ▸ d,w⟩

/-- The discrete bucket threshold gives both depth regimes. The squared
inequality is the finite form of the square-root term in Corollary 4.2. -/
theorem serial_bucket_count (n D t : ℕ) (tD : t ≤ D) :
    let L := (n+2).log2
    let h := bucketSize D t
    let q := max 1 ((L/(h+2)).sqrt)
    let blocks := (2*t+1) ⌈/⌉ q
    blocks ≤ 2*t+1 ∧
      (blocks-1)^2 * L ≤ 64*(D+1)*(t+1) := by
  let L := (n+2).log2
  let h := bucketSize D t
  let q := max 1 ((L/(h+2)).sqrt)
  let r := (2*t+1) ⌈/⌉ q
  have qp : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have div : r*q ≤ 2*t+1+(q-1) := by
    change ((2*t+1) ⌈/⌉ q)*q ≤ _
    rw [Nat.ceilDiv_eq_add_pred_div]
    have h := Nat.div_mul_le_self (2*t+1+q-1) q
    omega
  have rcap : (r-1)*q ≤ 2*t+1 := by
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have le : r ≤ 2*t+1 := by
    change (2*t+1) ⌈/⌉ q ≤ _
    apply (ceilDiv_le_iff_le_smul qp).2
    simpa only [smul_eq_mul,Nat.one_mul] using Nat.mul_le_mul_right (2*t+1) qp
  have sq : ((L/(h+2)).sqrt) < q+1 :=
    (le_max_right ..).trans_lt (Nat.lt_succ_self _)
  have lcap : L ≤ 4*(h+2)*q^2 := by
    have hl := (Nat.div_lt_iff_lt_mul (by omega : 0 < h+2)).mp (Nat.sqrt_lt.mp sq)
    have hq : (q+1)^2 ≤ (2*q)^2 := Nat.pow_le_pow_left (by omega) _
    calc
      L ≤ (q+1)^2*(h+2) := by simpa [pow_two] using hl.le
      _ ≤ (2*q)^2*(h+2) := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  have hh : (h+2)*(t+1) ≤ 4*(D+1) := by
    have sb := bucketSize_mul D t
    change h*(t+1) ≤ _ at sb
    rw [Nat.add_mul]
    omega
  refine ⟨le,?_⟩
  calc
    _ ≤ (r-1)^2 * (4*(h+2)*q^2) := Nat.mul_le_mul_left _ lcap
    _ = 4*(h+2)*((r-1)*q)^2 := by ring
    _ ≤ 4*(h+2)*(2*(t+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rcap.trans (by omega)) _)
    _ = 16*((h+2)*(t+1))*(t+1) := by ring
    _ ≤ 16*(4*(D+1))*(t+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

/-- A same-wire chain of ten Cliffords followed by two T gates cannot
fit in three buckets of one T clock and four Clifford clocks. This is
a constraint on gate retiming that preserves the support dependencies. -/
theorem three_buckets_impossible (slot : ℕ → ℕ)
    (deps : ∀ i < 11, slot i < slot (i+1))
    (clifford : slot 0 % 5 ≠ 0)
    (tenth : slot 10 % 5 = 0)
    (cap : slot 10 < 15) : False := by
  have shift : ∀ i ≤ 10, slot 0 + i ≤ slot i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have lt := deps i (by omega)
      have le := ih (by omega)
      omega
  have first : 0 < slot 0 := by
    by_contra! h
    have e : slot 0 = 0 := by omega
    exact clifford (by simp [e])
  have lower := shift 10 (by decide)
  have div := Nat.mod_add_div (slot 10) 5
  omega

end DepthReduction.Manuscript.WeightedRetime
