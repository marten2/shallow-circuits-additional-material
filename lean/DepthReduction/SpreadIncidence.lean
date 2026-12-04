module

public import DepthReduction.SpreadGateSize
public import DepthReduction.SeedIncidence

/-! # Row and column spread of a native clock with bounded fanouts -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit Bank
noncomputable section

private theorem off (g : Gate (Fin n)) (r : Coord n → List (Coord n)) (i : Coord n)
    (outside : i.1 ∉ g.support) : transferGate g r i = r i := by
  rcases i with ⟨q,t⟩
  cases g <;> simp_all [Gate.support,transferGate]

private theorem local_rows (k : ℕ) (g : Gate (Fin n)) (h : g.support.card ≤ k+1) (positive : 1 ≤ k) (r : Coord n → List (Coord n))
    (size : ∀ i, (r i).length ≤ k+1) (fresh : ∀ i : Coord n, i.1 ∈ g.support → r i = [i]) (i : Coord n) :
    (transferGate g r i).length ≤ k+1 := by
  rcases i with ⟨w,t⟩
  cases g with
  | T => exact size _
  | H q => simp only [transferGate]; split <;> exact size _
  | S q =>
    simp only [transferGate]; split
    · rename_i e; cases e
      rw [fresh _ (Finset.mem_singleton_self _),fresh _ (Finset.mem_singleton_self _)]
      simp at h ⊢
      omega
    · exact size _
  | cnot c q ne =>
    have two : 2 ≤ k+1 := by simpa [Gate.support,ne] using h
    simp only [transferGate]; split
    · rename_i e; cases e
      rw [fresh (w,.X) (by simp [Gate.support]),fresh (c,.X) (by simp [Gate.support])]; exact two
    · split
      · rename_i e; cases e
        rw [fresh (w,.Z) (by simp [Gate.support]),fresh (q,.Z) (by simp [Gate.support])]; exact two
      · exact size _
  | fanout c qs ne =>
    have hk : qs.card + 1 ≤ k+1 := by simpa [Gate.support,Finset.card_insert_of_notMem ne] using h
    simp only [transferGate]; split
    · rename_i ht
      have fr := fresh (w,t) (Finset.mem_insert_of_mem ht.1)
      have fc := fresh (c,.X) (Finset.mem_insert_self ..)
      have nz := Finset.card_pos.mpr ⟨w,ht.1⟩
      rw [fr,fc]; simp; omega
    · split
      · rename_i eq; cases eq
        rw [fresh (w,.Z) (Finset.mem_insert_self ..),List.length_append,List.length_flatMap]
        have sizes (q : Fin n) : (if q ∈ qs then r (q,.Z) else []).length = if q ∈ qs then 1 else 0 := by
          by_cases mem : q ∈ qs
          · simp [mem,fresh (q,.Z) (Finset.mem_insert_of_mem mem)]
          · simp [mem]
        simp only [sizes,←List.ofFn_eq_map,List.sum_ofFn,List.length_singleton,Finset.sum_boole]
        simpa [Nat.add_comm] using hk
      · exact size _

/-- A sparse online layer of gate support B has at most max(2,B) terms
per emitted transfer row. S is a single-qubit gate with two coordinates. -/
theorem seed_rows (l : Circuit.Layer (Fin n)) (b : ℕ) (small : LayerBound (b+2) l) (i : Coord n) :
    ((ofPhysical l).transfer i).length ≤ b+2 := by
  rcases l with ⟨gs,dis⟩
  suffices walk : ∀ r : Coord n → List (Coord n), (∀ i, (r i).length ≤ b+2) →
      (∀ g ∈ gs, ∀ j : Coord n, j.1 ∈ g.support → r j = [j]) →
      ((gs.foldl (fun r g => transferGate g r) r) i).length ≤ b+2 from walk _ (by simp) (by simp)
  induction gs with
  | nil => exact fun r sz _ => sz i
  | cons g gs ih =>
    intro r sz fresh
    have apart := List.pairwise_cons.mp dis
    apply ih apart.2 (fun a ha => small a (List.mem_cons_of_mem _ ha)) (transferGate g r)
      (local_rows (b+1) g (small g (by simp)) (by omega) r sz (fresh _ (by simp)))
    intro a ha j hj
    rw [off g _ j (fun h => Finset.disjoint_left.mp (apart.1 a ha) h hj)]
    exact fresh a (List.mem_cons_of_mem _ ha) j hj

private theorem from_gate (g : Gate (Fin n)) (s : Finset (Fin n)) (comp : g.support ⊆ s ∨ Disjoint g.support s)
    (r : Coord n → List (Coord n)) (old : ∀ i j, j ∈ r i → j.1 ∈ s → i.1 ∈ s) :
    ∀ i j, j ∈ transferGate g r i → j.1 ∈ s → i.1 ∈ s := by
  have join {u v : Fin n} (hu : u ∈ g.support) (hv : v ∈ g.support) (uIn : u ∈ s) : v ∈ s :=
    comp.elim (fun h => h hv) (fun h => False.elim (Finset.disjoint_left.mp h hu uIn))
  intro i j mem hj
  by_contra hi
  have no (a : Coord n) (aOut : a.1 ∉ s) : j ∉ r a := fun m => aOut (old a j m hj)
  by_cases active : i.1 ∈ g.support
  · have blocked (q : Fin n) (h : q ∈ g.support) : q ∉ s := fun hq => hi (join h active hq)
    rcases i with ⟨w,t⟩
    cases g with
    | T => exact no (w,t) hi mem
    | H q =>
      simp only [transferGate] at mem
      split at mem
      · rename_i eq; subst w; exact no (q,if t = .X then .Z else .X) hi mem
      · exact no _ hi mem
    | S q =>
      simp only [transferGate] at mem
      split at mem
      · rename_i eq; cases eq
        exact (List.mem_append.mp mem).elim (no _ hi) (no _ hi)
      · exact no _ hi mem
    | cnot c q ne =>
      have fc := blocked c (by simp [Gate.support])
      have fq := blocked q (by simp [Gate.support])
      simp only [transferGate] at mem
      split at mem
      · rename_i eq; cases eq; exact (List.mem_append.mp mem).elim (no _ fq) (no _ fc)
      · split at mem
        · rename_i eq; cases eq; exact (List.mem_append.mp mem).elim (no _ fc) (no _ fq)
        · exact no _ hi mem
    | fanout c qs ne =>
      have fc := blocked c (by simp [Gate.support])
      simp only [transferGate] at mem
      split at mem
      · exact (List.mem_append.mp mem).elim (no _ hi) (no _ fc)
      · split at mem
        · rename_i eq; cases eq
          rcases List.mem_append.mp mem with m|m
          · exact no _ hi m
          · obtain ⟨q,_,m⟩ := List.mem_flatMap.mp m
            split at m
            · rename_i hit; exact no _ (blocked q (Finset.mem_insert_of_mem hit)) m
            · cases m
        · exact no _ hi mem
  · exact no i hi (off g r i active ▸ mem)

theorem seed_reach (l : Circuit.Layer (Fin n)) (b : ℕ) (small : LayerBound (b+2) l) : Reach (ofPhysical l) (b+2) := by
  intro q
  have part : ∃ s : Finset (Fin n), s.card ≤ b+2 ∧ q ∈ s ∧ ∀ g ∈ l.gates, g.support ⊆ s ∨ Disjoint g.support s := by
    by_cases touched : ∃ g ∈ l.gates, q ∈ g.support
    · obtain ⟨g,hg,hq⟩ := touched
      refine ⟨g.support,small _ hg,hq,fun a ha => ?_⟩
      by_cases e : a = g
      · exact .inl (e ▸ Finset.Subset.rfl)
      · let : Std.Symm (fun x y : Gate (Fin n) => Disjoint x.support y.support) := ⟨fun _ _ h => h.symm⟩
        exact .inr (l.disjoint.forall ha hg e)
    · exact ⟨{q},by simp,by simp,fun g hg => .inr (Finset.disjoint_singleton_right.mpr (fun h => touched ⟨g,hg,h⟩))⟩
  obtain ⟨s,len,hq,part⟩ := part
  refine ⟨s,len,hq,?_⟩
  let Local (r : Coord n → List (Coord n)) := ∀ i j, j ∈ r i → j.1 ∈ s → i.1 ∈ s
  have step (gs : List (Gate (Fin n))) (use : ∀ g ∈ gs, g ∈ l.gates) (r) (h : Local r) :
      Local (gs.foldl (fun r g => transferGate g r) r) := by
    induction gs generalizing r with
    | nil => exact h
    | cons g gs ih => exact ih (fun a ha => use a (List.mem_cons_of_mem _ ha)) _ (from_gate g s (part _ (use _ (by simp))) r h)
  have h := step l.gates (fun _ hg => hg) (fun i => [i])
    (by intro i j mem; obtain rfl := List.mem_singleton.mp mem; exact id)
  intro i j mem eq
  exact h i j mem (eq ▸ hq)

/-- At most two Pauli axes per site can read a given input coordinate. -/
theorem seed_columns (l : Circuit.Layer (Fin n)) (b : ℕ) (small : LayerBound (b+2) l) (j : Coord n) :
    (column (ofPhysical l) j).length ≤ 2*(b+2) := by
  obtain ⟨s,cap,_,loc⟩ := seed_reach l b small j.1
  have nd : (coords n).Nodup := (List.nodup_finRange n).product (show [Axis.X,Axis.Z].Nodup by decide)
  let a : Finset Axis := {.X,.Z}
  have cols : (column (ofPhysical l) j).Nodup := nd.filter _
  have subset : (column (ofPhysical l) j).toFinset ⊆ s ×ˢ a := by
    intro i hi
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    exact Finset.mem_product.mpr ⟨loc i j (of_decide_eq_true h) rfl,by cases i.2 <;> simp [a]⟩
  have card := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup cols,Finset.card_product] at card
  have two : a.card = 2 := by decide
  rw [two] at card
  omega

theorem initial_bounds (source : Program (Fin n)) (b : ℕ) (bound : Bound (b+2) source) :
    ((emit 0 (fun _ => []) (source.map ofPhysical)).map List.length).sum ≤
      source.length * (2*n*((1+6*(b+2))*9)) + 12*n ∧
    (OccurrenceGraph.graph (emit 0 (fun _ => []) (source.map ofPhysical)) cut).degree ≤
      8*max 12 (2*(b+2)*((1+6*(b+2))*9)) := by
  have rows (l) (hl : l ∈ source.map ofPhysical) (i : Coord n) : (l.transfer i).length ≤ b+2 := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    exact seed_rows s b (bound s hs) i
  have reach (l) (hl : l ∈ source.map ofPhysical) : Reach l (b+2) := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    exact seed_reach s b (bound s hs)
  exact ⟨by simpa using initial_sites (source.map ofPhysical) (b+2) rows,
    initial_degree (source.map ofPhysical) (b+2) (b+2) rows reach⟩

end
end DepthReduction.Seed.Native.Spread
