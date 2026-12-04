module

public import DepthReduction.OccurrenceGraph

/-! # Neighbors of the actual seed monomials

A seed row on wire i only reads local records at i and records at the
sources in its Clifford transfer row. We count all occurrences on these
wires, before Boolean simplification or cancellation.
-/

@[expose] public section

namespace DepthReduction.Seed
open Bank OccurrenceGraph

def host : Wire n → Fin n
  | .source _ i | .write _ i | .output i => i.1
  | .bell _ q .. => q

def Supported (q : Fin n) (p : Poly (Wire n)) := ∀ t ∈ p, ∀ w ∈ t, host w = q

theorem frame_support (l : Layer n) (j : ℕ) (i : Coord n) : Supported i.1 (frame l j i) := by
  rcases i with ⟨q,a⟩
  cases e : l.rotation q <;> cases a <;>
    simp [Supported,frame,e,seedFrame,lit,mul,select,host]

theorem phase_support (l : Layer n) (j : ℕ) (i : Coord n) : Supported i.1 (phase l j i) := by
  unfold phase
  split <;> simp [Supported,switchPhase,lit,quadratic,sum,mul,host]

private theorem local_filter {X Y : Type*} (xs : List X) (parts : X → List Y)
    (keep : Y → Bool) (use : X → Bool) (b : ℕ)
    (size : ∀ i ∈ xs, (parts i).length ≤ b)
    (off : ∀ i ∈ xs, use i = false → ∀ t ∈ parts i, keep t = false) :
    ((xs.flatMap parts).filter keep).length ≤ (xs.filter use).length*b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have ht := ih (fun x hx => size x (List.mem_cons_of_mem _ hx))
      (fun x hx => off x (List.mem_cons_of_mem _ hx))
    have hi := (List.length_filter_le keep (parts i)).trans (size i (by simp))
    cases e : use i with
    | false =>
      have gone := List.filter_eq_nil_iff.mpr (by
        intro t h; simpa using off i (by simp) e t h)
      simp [List.filter_append,e,gone,List.flatMap_cons,ht]
    | true => simp only [List.flatMap_cons,List.filter_append,List.length_append,List.filter_cons,e,
        ite_true,List.length_cons,Nat.succ_mul]; omega

private theorem coord_filter (s : Finset (Fin n)) :
    ((coords n).filter (fun i => i.1 ∈ s)).length = 2*s.card := by
  have aux (xs : List (Fin n)) :
      ((xs.flatMap (fun q => [(q,Axis.X),(q,Axis.Z)])).filter (fun i => i.1 ∈ s)).length =
      2*(xs.filter (fun q => q ∈ s)).length := by
    induction xs with
    | nil => simp
    | cons q xs ih =>
      by_cases h : q ∈ s <;> simp [h,List.flatMap_cons,ih,Nat.mul_add]
  rw [coords, aux]
  let xs := (List.finRange n).filter (fun q => q ∈ s)
  have seteq : xs.toFinset = s := by ext q; simp [xs]
  have nodup : xs.Nodup := (List.nodup_finRange n).filter _
  change 2*xs.length = _
  rw [← List.toFinset_card_of_nodup nodup,seteq]

/-- For a physical input wire q, only the listed output wires may read q.
Include q itself for the native portion of the junction. -/
def Reach (l : Layer n) (c : ℕ) := ∀ q : Fin n, ∃ s : Finset (Fin n),
  s.card ≤ c ∧ q ∈ s ∧ ∀ i j, j ∈ l.transfer i → j.1 = q → i.1 ∈ s

private theorem row_hits (l : Layer n) (j b c : ℕ) (rows : ∀ i, (l.transfer i).length ≤ b)
    (reach : Reach l c) (prev : Coord n → Poly (Wire n)) (lengths : ∀ i, (prev i).length ≤ 6)
    (localPrev : ∀ i : Coord n, Supported i.1 (prev i)) (a : Wire n) :
    ((bank l j prev).filter (fun t => a ∈ t)).length ≤ 2*c*((1+6*b)*9) := by
  obtain ⟨s,hs,ha,hsupp⟩ := reach (host a)
  let parts (i : Coord n) := mul (lit (.source j i) ++ sum ((l.transfer i).map prev)) (phase l j i)
  have size (i : Coord n) : (parts i).length ≤ (1+6*b)*9 := by
    unfold parts; rw [length_mul,List.length_append]
    apply Nat.mul_le_mul _ (phase_sites ..)
    have h := sum_map_bound (l.transfer i) prev 6 (fun q _ => lengths q)
    change 1+_ ≤ 1+6*b
    rw [Nat.mul_comm]
    exact Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right 6 (rows i))) _
  change ((List.map parts (coords n)).flatten.filter _).length ≤ _
  rw [← List.flatMap_def]
  apply (local_filter _ parts _ (fun i => decide (i.1 ∈ s)) _ (fun i _ => size i) ?_).trans
  · rw [coord_filter]; gcongr
  · intro i _ off t ht
    simp only [decide_eq_false_iff_not] at off ⊢
    intro mem
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_append.mp hu with hu | hu
      · simp [lit] at hu; subst u
        simp at h; subst a; exact off ha
      · obtain ⟨p,hp,hu⟩ := List.mem_flatten.mp hu
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
        exact off (hsupp i z hz (localPrev z _ hu _ h).symm)
    · have eq := phase_support l j i v hv a h
      exact off (eq ▸ ha)

private theorem last_hits (prev : Coord n → Poly (Wire n)) (lengths : ∀ i, (prev i).length ≤ 6)
    (localPrev : ∀ i : Coord n, Supported i.1 (prev i)) (a : Wire n) :
    ((sum ((coords n).map fun i => mul (prev i) (lit (.output i)))).filter (fun t => a ∈ t)).length ≤ 12 := by
  let parts (i : Coord n) := mul (prev i) (lit (.output i))
  change ((List.map parts (coords n)).flatten.filter _).length ≤ _
  rw [← List.flatMap_def]
  let s : Finset (Fin n) := {host a}
  apply (local_filter _ parts _ (fun i => decide (i.1 ∈ s)) 6 ?_ ?_).trans
  · rw [coord_filter]; simp [s]
  · intro i _; simpa [parts,length_mul,lit] using lengths i
  · intro i _ off t ht
    simp only [decide_eq_false_iff_not] at off ⊢
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    simp [lit] at ht; subst t
    intro h
    rcases List.mem_append.mp h with m | m
    · exact off (by simpa [s] using (localPrev i _ hu _ m).symm)
    · simp at m; subst a; exact off (Finset.mem_singleton_self _)

theorem emit_hits (ls : List (Layer n)) (b c : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b) (reach : ∀ l ∈ ls, Reach l c)
    (a : Wire n) :
    ∀ p ∈ emit 0 (fun _ => []) ls,
      (p.filter (fun t => a ∈ t)).length ≤ max 12 (2*c*((1+6*b)*9)) := by
  suffices aux : ∀ j prev, (∀ i, (prev i).length ≤ 6) → (∀ i, Supported i.1 (prev i)) →
      ∀ p ∈ emit j prev ls, (p.filter (fun t => a ∈ t)).length ≤ _ from
    aux 0 _ (by simp) (by simp [Supported])
  induction ls with
  | nil =>
    intro j prev len loc p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (last_hits prev len loc a).trans (le_max_left ..)
  | cons l ls ih =>
    intro j prev len loc p hp
    rcases List.mem_cons.mp hp with rfl | ht
    · exact (row_hits l j b c (rows l (by simp)) (reach l (by simp)) prev len loc a).trans (le_max_right ..)
    · exact ih (fun k hk => rows k (List.mem_cons_of_mem _ hk))
        (fun k hk => reach k (List.mem_cons_of_mem _ hk)) (j+1) (frame l j)
        (frame_sites l j) (frame_support l j) p ht

theorem initial_degree (ls : List (Layer n)) (b c : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b) (reach : ∀ l ∈ ls, Reach l c) :
    (graph (emit 0 (fun _ => []) ls) cut).degree ≤ 8 * max 12 (2*c*((1+6*b)*9)) := by
  let ps := emit 0 (fun _ => []) ls
  let k := max 12 (2*c*((1+6*b)*9))
  have bound (a : Wire n) (j : ℕ) := hits_bound ps a k (emit_hits ls b c rows reach a) j
  exact (degree_bound ps cut 4 k (emit_degree _ _ _ (by simp [degreeLE]))
    (fun j a _ => bound a j) (fun j a _ => bound a (j+1))).trans (by simp [k]; omega)

/-- Row and column budgets for the supplied sparse Clifford transfer table.
The column budget counts rows in which a coordinate occurs. -/
def column (l : Layer n) (j : Coord n) := (coords n).filter fun i => j ∈ l.transfer i

theorem reach_of_columns (l : Layer n) (b : ℕ) (bound : ∀ j, (column l j).length ≤ b) :
    Reach l (1+2*b) := by
  intro q
  let both := column l (q,.X) ++ column l (q,.Z)
  let s := (both.map Prod.fst).toFinset
  refine ⟨insert q s,?_,Finset.mem_insert_self ..,?_⟩
  · have hc : s.card ≤ both.length := by simpa [s] using List.toFinset_card_le (both.map Prod.fst)
    have hi := Finset.card_insert_le q s
    have h₁ := bound (q,.X)
    have h₂ := bound (q,.Z)
    simp only [both,List.length_append] at hc
    omega
  · rintro ⟨w,a⟩ ⟨q',ax⟩ h eq
    change q' = q at eq; subst q'
    apply Finset.mem_insert_of_mem
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr ⟨(w,a),?_,rfl⟩
    have mem : (w,a) ∈ coords n := by cases a <;> simp [coords]
    cases ax with
    | X => exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)
    | Z => exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)

theorem spread_degree (ls : List (Layer n)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ ls, ∀ i, (column l i).length ≤ b) :
    (graph (emit 0 (fun _ => []) ls) cut).degree ≤ 8*max 12 (2*(1+2*b)*((1+6*b)*9)) :=
  initial_degree ls b (1+2*b) rows (fun l h => reach_of_columns l b (cols l h))

private theorem source_neighbors (l : Circuit.Layer (Fin n)) (ord : ∀ g ∈ l.gates, ordinary g)
    (q : Fin n) : ∃ s : Finset (Fin n), s.card ≤ 2 ∧ q ∈ s ∧
      ∀ g ∈ l.gates, g.support ⊆ s ∨ Disjoint g.support s := by
  by_cases active : ∃ g ∈ l.gates, q ∈ g.support
  · obtain ⟨g,hg,hq⟩ := active
    have small : g.support.card ≤ 2 := by
      have og := ord g hg
      cases g <;> simp_all [Circuit.Gate.support,ordinary,Finset.card_insert_of_notMem]
    refine ⟨g.support,small,hq,fun k hk => ?_⟩
    by_cases same : k = g
    · exact Or.inl (same ▸ Finset.Subset.rfl)
    · let : Std.Symm (fun x y : Circuit.Gate (Fin n) => Disjoint x.support y.support) :=
        ⟨fun _ _ h => h.symm⟩
      exact Or.inr (l.disjoint.forall hk hg same)
  · refine ⟨{q},by simp,by simp,fun g hg => Or.inr ?_⟩
    exact Finset.disjoint_singleton_right.mpr (fun h => active ⟨g,hg,h⟩)

private theorem transfer_component (s : Finset (Fin n)) (g : Circuit.Gate (Fin n))
    (og : ordinary g) (comp : g.support ⊆ s ∨ Disjoint g.support s)
    (r : Coord n → List (Coord n)) (hr : ∀ i j, j ∈ r i → j.1 ∈ s → i.1 ∈ s) :
    ∀ i j, j ∈ transferGate g r i → j.1 ∈ s → i.1 ∈ s := by
  have same {u v : Fin n} (hu : u ∈ g.support) (hv : v ∈ g.support) (hs : u ∈ s) : v ∈ s :=
    comp.elim (fun h => h hv) (fun h => False.elim (Finset.disjoint_left.mp h hu hs))
  intro i j mem inside
  obtain ⟨w,a⟩ := i
  cases g with
  | T q => exact hr _ _ mem inside
  | H q =>
    simp only [transferGate] at mem
    split at mem
    · rename_i e; subst w; exact hr (q,if a = Axis.X then Axis.Z else Axis.X) _ mem inside
    · exact hr _ _ mem inside
  | S q =>
    simp only [transferGate] at mem
    split at mem
    · rename_i e; cases e
      exact (List.mem_append.mp mem).elim (fun h => hr (w,.Z) _ h inside) (fun h => hr (w,.X) _ h inside)
    · exact hr _ _ mem inside
  | cnot c q h =>
    simp only [transferGate] at mem
    split at mem
    · rename_i e; cases e
      rcases List.mem_append.mp mem with m | m
      · exact hr _ _ m inside
      · exact same (u := c) (v := w) (by simp [Circuit.Gate.support]) (by simp [Circuit.Gate.support])
          (hr _ _ m inside)
    · split at mem
      · rename_i e; cases e
        rcases List.mem_append.mp mem with m | m
        · exact hr _ _ m inside
        · exact same (u := q) (v := w) (by simp [Circuit.Gate.support]) (by simp [Circuit.Gate.support])
            (hr _ _ m inside)
      · exact hr _ _ mem inside
  | fanout => exact False.elim og

theorem ordinary_reach (l : Circuit.Layer (Fin n)) (ord : ∀ g ∈ l.gates, ordinary g) :
    Reach (ofPhysical l) 2 := by
  intro q
  obtain ⟨s,hs,hq,comp⟩ := source_neighbors l ord q
  refine ⟨s,hs,hq,?_⟩
  let IsLocal (r : Coord n → List (Coord n)) := ∀ i j, j ∈ r i → j.1 ∈ s → i.1 ∈ s
  have aux (gs : List (Circuit.Gate (Fin n))) (hg : ∀ g ∈ gs, g ∈ l.gates)
      (r : Coord n → List (Coord n)) (hr : IsLocal r) :
      IsLocal (gs.foldl (fun r g => transferGate g r) r) := by
    induction gs generalizing r with
    | nil => exact hr
    | cons g gs ih =>
      have h := hg g (by simp)
      exact ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)) _ (transfer_component s g (ord g h) (comp g h) r hr)
  have hr := aux l.gates (fun _ h => h) (fun i => [i]) (by intro i j h; obtain rfl := List.mem_singleton.mp h; exact id)
  intro i j mem eq
  exact hr i j mem (eq ▸ hq)

/-- An absolute initial degree for the actual seed generated from disjoint
ordinary source gates, independent of the wire count and source depth. -/
theorem ordinary_degree (source : Circuit.Program (Fin n))
    (ord : ∀ l ∈ source, ∀ g ∈ l.gates, ordinary g) :
    (graph (emit 0 (fun _ => []) (source.map ofPhysical)) cut).degree ≤ 3744 := by
  apply initial_degree (source.map ofPhysical) 2 2
  · intro l h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ordinary_rows a (ord a ha)
  · intro l h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ordinary_reach a (ord a ha)

end DepthReduction.Seed
