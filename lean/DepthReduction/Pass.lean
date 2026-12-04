module

public import DepthReduction.Counting
public import DepthReduction.Bounds

/-! # Incidence accounting for successive paired banks

A placement and its bounded local role identify a generated summand. Across a
fixed boundary, a marked role also fixes an edge and its two old endpoints.
These are the discrete data needed for the two counts in the writeup.
-/

@[expose] public section

namespace DepthReduction

structure Stage where
  Site : Type
  finiteSites : Fintype Site
  eqSites : DecidableEq Site
  neighbors : Site → Finset Site
  symmetric : ∀ u v, v ∈ neighbors u → u ∈ neighbors v

attribute [instance] Stage.finiteSites Stage.eqSites

def Stage.degree (s : Stage) := Finset.univ.sup fun v => (s.neighbors v).card

theorem Stage.degree_bound (s : Stage) (v : s.Site) : (s.neighbors v).card ≤ s.degree :=
  Finset.le_sup (f := fun v => (s.neighbors v).card) (Finset.mem_univ v)

/-- Tag choices include the monomial position, marked variable and bounded
local program role. A pinned tag fixes its old edge even for a local dummy slot. -/
structure Pass (old new : Stage) (K : ℕ) where
  sites : new.Site ↪ Fin K × {p // Counting.Valid old.neighbors p}
  edge : new.Site → Fin K → Counting.Edge
  src : new.Site → Fin K → old.Site
  dst : new.Site → Fin K → old.Site
  marked : ∀ v, ↥(new.neighbors v) ↪
    (t : Fin K) × {p // Counting.Valid old.neighbors p ∧
      p (Counting.edges (edge v t)).1 = src v t ∧ p (Counting.edges (edge v t)).2 = dst v t}

namespace Pass

theorem sites_le {old new : Stage} {K : ℕ} (p : Pass old new K) :
    Fintype.card new.Site ≤ K * Fintype.card old.Site * old.degree ^ 5 := by
  have h := Counting.unmarked_count old.neighbors old.symmetric old.degree_bound
  calc
    _ ≤ _ := Fintype.card_le_of_embedding p.sites
    _ ≤ _ := by simpa [mul_assoc] using Nat.mul_le_mul_left K h

theorem degree_le {old new : Stage} {K : ℕ} (p : Pass old new K) :
    new.degree ≤ K * old.degree ^ 4 := by
  apply Finset.sup_le
  intro v _
  have h := Fintype.card_le_of_embedding (p.marked v)
  rw [Fintype.card_coe, Fintype.card_sigma] at h
  calc
    _ ≤ _ := h
    _ ≤ ∑ _ : Fin K, old.degree ^ 4 := Finset.sum_le_sum fun t _ =>
      Counting.pinned_count old.neighbors old.symmetric old.degree_bound
        (p.edge v t) (p.src v t) (p.dst v t)
    _ = _ := by simp

end Pass

/-- Collect the counting and stopping theorems. The only per-stage inputs here
are the placements of the actual summands and of their incident neighbors. -/
theorem reduction_size (stage : ℕ → Stage) {K : ℕ} (hK : 1 ≤ K)
    (pairing : ∀ j, Pass (stage j) (stage (j+1)) K) (m : ℕ) :
    pairCount^[passes m] m ≤ 4 ∧
    Fintype.card (stage (passes m)).Site ≤ Fintype.card (stage 0).Site *
      (K * ((stage 0).degree + 1)) ^ (2 * (m+1)^2) := by
  let counts : Counts K :=
    { incidence := fun j => (stage j).degree
      sites := fun j => Fintype.card (stage j).Site
      pair_incidence := fun j => (pairing j).degree_le
      pair_sites := fun j => (pairing j).sites_le }
  exact ⟨final_banks m, counts.final_sites hK m⟩

end DepthReduction
