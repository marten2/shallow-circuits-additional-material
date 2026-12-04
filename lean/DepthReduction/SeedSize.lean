module

public import DepthReduction.Seed

/-! # Site counts of the emitted seed chain

Counts refer to monomial occurrences before parity cancellation. The row
budget is the number of entries actually traversed by the generator.
-/

@[expose] public section

namespace DepthReduction

namespace Bank

theorem length_mul (p q : Poly α) : (mul p q).length = p.length * q.length := by
  induction p with
  | nil => simp [mul]
  | cons t p ih => simp [mul, Nat.add_mul, Nat.add_comm]

theorem flatten_bound (xs : List β) (parts : β → List α) (k : ℕ)
    (h : ∀ x ∈ xs, (parts x).length ≤ k) : (xs.flatMap parts).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem sum_map_bound (xs : List β) (parts : β → Poly α) (k : ℕ)
    (h : ∀ x ∈ xs, (parts x).length ≤ k) : (sum (xs.map parts)).length ≤ xs.length * k :=
  by simpa only [sum, List.flatMap_def] using flatten_bound xs parts k h

end Bank

namespace Seed

open Bank

theorem frame_sites (l : Layer n) (j : ℕ) (i : Coord n) : (frame l j i).length ≤ 6 := by
  obtain ⟨q,a⟩ := i
  cases h : l.rotation q <;> cases a <;> simp [frame, h, seedFrame, select, lit, mul]

theorem phase_sites (l : Layer n) (j : ℕ) (i : Coord n) : (phase l j i).length ≤ 9 := by
  unfold phase
  split <;> simp [switchPhase, quadratic, sum, mul, lit]

theorem coords_length (n : ℕ) : (coords n).length = 2*n := by
  simp [coords, List.length_flatMap, Nat.mul_comm]

theorem bank_sites (l : Layer n) (j b : ℕ) (rows : ∀ i, (l.transfer i).length ≤ b)
    (prev : Coord n → Poly (Wire n)) (hp : ∀ i, (prev i).length ≤ 6) :
    (bank l j prev).length ≤ 2*n * ((1 + 6*b)*9) := by
  rw [← coords_length]
  apply sum_map_bound
  intro i _
  have h := sum_map_bound (l.transfer i) prev 6 (fun c _ => hp c)
  rw [length_mul, List.length_append]
  apply Nat.mul_le_mul _ (phase_sites ..)
  change 1 + _ ≤ 1 + 6*b
  exact Nat.add_le_add_left (h.trans (by rw [Nat.mul_comm]; gcongr; exact rows i)) _

/-- A linear prefactor in the number of stages and data wires for a transfer
table of maximum row length b. This includes the final write-only bank. -/
theorem initial_sites (layers : List (Layer n)) (b : ℕ)
    (rows : ∀ l ∈ layers, ∀ i, (l.transfer i).length ≤ b) :
    ((emit 0 (fun _ => []) layers).map List.length).sum ≤
      layers.length * (2*n*((1+6*b)*9)) + 12*n := by
  suffices main : ∀ (j : ℕ) (prev : Coord n → Poly (Wire n)), (∀ i, (prev i).length ≤ 6) →
      ((emit j prev layers).map List.length).sum ≤ _ from main 0 _ (by simp)
  induction layers with
  | nil =>
    intro j prev hp
    simp only [emit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.length_nil, Nat.zero_mul, Nat.zero_add]
    have h := sum_map_bound (coords n) (fun i => mul (prev i) (lit (Wire.output i))) 6 (by
      intro i _
      simpa [length_mul, lit] using hp i)
    exact h.trans (by rw [coords_length]; omega)
  | cons l ls ih =>
    intro j prev hp
    have head := bank_sites l j b (rows l (by simp)) prev hp
    have tail := ih (fun a ha => rows a (List.mem_cons_of_mem _ ha)) (j+1) (frame l j)
      (frame_sites l j)
    simp only [emit, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    calc
      _ ≤ _ := Nat.add_le_add head tail
      _ = _ := by ring

/-- Ordinary layers use the one- and two-wire native gates of the source alphabet. -/
def ordinary : Circuit.Gate (Fin n) → Prop
  | .fanout .. => False
  | _ => True

private theorem transfer_off (g : Circuit.Gate (Fin n)) (r : Coord n → List (Coord n))
    (i : Coord n) (hg : ordinary g) (h : i.1 ∉ g.support) : transferGate g r i = r i := by
  rcases i with ⟨w,a⟩
  cases g <;> simp_all [ordinary,Circuit.Gate.support,transferGate]

private theorem transfer_limit (g : Circuit.Gate (Fin n)) (r : Coord n → List (Coord n))
    (hg : ordinary g) (hr : ∀ i, (r i).length ≤ 2)
    (fresh : ∀ i : Coord n, i.1 ∈ g.support → (r i).length ≤ 1) (i : Coord n) :
    (transferGate g r i).length ≤ 2 := by
  rcases i with ⟨w,a⟩
  cases g with
  | T => exact hr _
  | H q => simp only [transferGate]; split <;> exact hr _
  | S q =>
    simp only [transferGate]
    split
    · rename_i eq; cases eq
      simp only [List.length_append]
      exact Nat.add_le_add (fresh (w,.Z) (by simp [Circuit.Gate.support]))
        (fresh (w,.X) (by simp [Circuit.Gate.support]))
    · exact hr _
  | cnot c q h =>
    simp only [transferGate]
    split
    · rename_i eq; cases eq
      simpa only [List.length_append] using Nat.add_le_add (fresh (w,.X) (by simp [Circuit.Gate.support]))
        (fresh (c,.X) (by simp [Circuit.Gate.support]))
    · split
      · rename_i eq; cases eq
        simpa only [List.length_append] using Nat.add_le_add (fresh (w,.Z) (by simp [Circuit.Gate.support]))
          (fresh (q,.Z) (by simp [Circuit.Gate.support]))
      · exact hr _
  | fanout => exact False.elim hg

/-- The disjoint support certificate prevents a second gate in a clock layer
from reading a row that has already grown. -/
theorem ordinary_rows (l : Circuit.Layer (Fin n)) (h : ∀ g ∈ l.gates, ordinary g) (i : Coord n) :
    ((ofPhysical l).transfer i).length ≤ 2 := by
  obtain ⟨gs,dis⟩ := l
  suffices aux : ∀ r : Coord n → List (Coord n), (∀ i, (r i).length ≤ 2) →
      (∀ g ∈ gs, ∀ j : Coord n, j.1 ∈ g.support → (r j).length ≤ 1) →
      ((gs.foldl (fun r g => transferGate g r) r) i).length ≤ 2 from
    aux (fun j => [j]) (by simp) (by simp)
  induction gs with
  | nil => exact fun r hr _ => hr _
  | cons g gs ih =>
    intro r hr fresh
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp dis
    have og := h g (by simp)
    apply ih ht (fun a ha => h a (List.mem_cons_of_mem _ ha)) (transferGate g r)
      (transfer_limit g r og hr (fresh g (by simp)))
    intro a ha j hj
    have off : j.1 ∉ g.support := fun m => (Finset.disjoint_left.mp (hd a ha)) m hj
    rw [transfer_off g r j og off]
    exact fresh a (List.mem_cons_of_mem _ ha) j hj

theorem ordinary_sites (source : Circuit.Program (Fin n))
    (ord : ∀ l ∈ source, ∀ g ∈ l.gates, ordinary g) :
    ((emit 0 (fun _ => []) (source.map ofPhysical)).map List.length).sum ≤
      source.length * (234*n) + 12*n := by
  have h := initial_sites (source.map ofPhysical) 2 (by
    intro l hl i
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ordinary_rows a (ord a ha) i)
  simpa only [List.length_map, show ∀ m : ℕ, 2*m*((1+6*2)*9) = 234*m by intro m; ring] using h

end Seed
end DepthReduction
