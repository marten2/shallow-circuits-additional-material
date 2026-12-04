module

public import Mathlib.Tactic

/-! # Counting two adjacent stars with a marked edge

Vertex 0 is the frame root, 1 the phase root. Slots 2,3 belong to 0 and slots
4,5 to 1. Repeated old sites are allowed. A graph may include formal leaves.
-/

@[expose] public section

namespace DepthReduction.Counting

abbrev Role := Fin 6
abbrev Edge := Fin 5

def edges : Edge → Role × Role := ![(0,1), (0,2), (0,3), (1,4), (1,5)]

/-- Four directed edges touring the template away from either endpoint of a
fixed edge. In particular pinning a leaf edge can reverse the central edge. -/
def tour : Edge → Fin 4 → Role × Role :=
  ![![(0,2), (0,3), (1,4), (1,5)],
    ![(0,1), (0,3), (1,4), (1,5)],
    ![(0,1), (0,2), (1,4), (1,5)],
    ![(1,0), (0,2), (0,3), (1,5)],
    ![(1,0), (0,2), (0,3), (1,4)]]

private theorem tour_edge (e : Edge) (i : Fin 4) :
    ∃ j, tour e i = edges j ∨ tour e i = (edges j).swap := by decide +revert

/-- Agreement at both ends of the pin propagates to all six roles. -/
private theorem tour_spans (e : Edge) (known : Role → Bool)
    (u : known (edges e).1) (v : known (edges e).2)
    (next : ∀ i, known (tour e i).1 → known (tour e i).2) : ∀ j, known j := by
  decide +revert

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A placement carries the five old incidences selected by a junction term. -/
def Valid (adj : V → Finset V) (p : Role → V) : Prop :=
  ∀ i, p (edges i).2 ∈ adj (p (edges i).1)

instance (adj : V → Finset V) (p : Role → V) : Decidable (Valid adj p) :=
  inferInstanceAs (Decidable (∀ i, p (edges i).2 ∈ adj (p (edges i).1)))

variable (adj : V → Finset V) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
  {a : ℕ} (deg : ∀ v, (adj v).card ≤ a)

private noncomputable def port (v : V) : ↥(adj v) ↪ Fin a :=
  (Function.Embedding.nonempty_of_card_le (by simpa using deg v)).some

omit [Fintype V] [DecidableEq V] in
include symm in
private theorem tour_valid {p : Role → V} (hp : Valid adj p) (e : Edge) (i : Fin 4) :
    p (tour e i).2 ∈ adj (p (tour e i).1) := by
  obtain ⟨j, hj | hj⟩ := tour_edge e i
  · rw [hj]; exact hp j
  · rw [hj]; exact symm _ _ (hp j)

private noncomputable def code (e : Edge) (p : {p // Valid adj p}) (i : Fin 4) : Fin a :=
  port adj deg (p.val (tour e i).1) ⟨_, tour_valid adj symm p.property e i⟩

omit [Fintype V] [DecidableEq V] in
private theorem same_target {u v x y : V} {hx : x ∈ adj u} {hy : y ∈ adj v}
    (src : u = v) (h : port adj deg u ⟨x,hx⟩ = port adj deg v ⟨y,hy⟩) : x = y := by
  subst v
  exact congrArg Subtype.val ((port adj deg u).injective h)

omit [Fintype V] [DecidableEq V] in
private theorem recover (e : Edge) (p q : {p // Valid adj p})
    (hu : p.val (edges e).1 = q.val (edges e).1)
    (hv : p.val (edges e).2 = q.val (edges e).2)
    (hc : code adj symm deg e p = code adj symm deg e q) : p = q := by
  classical
  apply Subtype.ext
  funext j
  let known (r : Role) := decide (p.val r = q.val r)
  have all := tour_spans e known (by simpa [known] using hu) (by simpa [known] using hv)
  apply of_decide_eq_true
  apply all _ j
  intro i hi
  have src : p.val (tour e i).1 = q.val (tour e i).1 := of_decide_eq_true hi
  have h := congrFun hc i
  exact decide_eq_true (same_target adj deg src h)

include symm deg

/-- With a shared physical wire fixing both sites, only four ports remain. -/
theorem pinned_count (e : Edge) (u v : V) :
    Fintype.card {p : Role → V // Valid adj p ∧ p (edges e).1 = u ∧ p (edges e).2 = v} ≤
      a ^ 4 := by
  let enc (p : {p : Role → V // Valid adj p ∧ p (edges e).1 = u ∧ p (edges e).2 = v}) :=
    code adj symm deg e ⟨p.val,p.property.1⟩
  have inject : Function.Injective enc := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun t : {p // Valid adj p} => t.val) (recover adj symm deg e ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩
      (p.property.2.1.trans q.property.2.1.symm) (p.property.2.2.trans q.property.2.2.symm) h)
  simpa using Fintype.card_le_of_injective enc inject

/-- Unmarked, choose the first root, its central port and the four other ports. -/
theorem unmarked_count : Fintype.card {p : Role → V // Valid adj p} ≤ Fintype.card V * a ^ 5 := by
  let enc (p : {p : Role → V // Valid adj p}) :=
    (p.val (edges 0).1,
     port adj deg _ ⟨p.val (edges 0).2, p.property 0⟩, code adj symm deg 0 p)
  have inject : Function.Injective enc := by
    intro p q h
    have hu := congrArg Prod.fst h
    have hc := congrArg (fun t => t.2.2) h
    have hv := congrArg (fun t => t.2.1) h
    simp only [enc] at hu hv hc
    apply recover adj symm deg 0 p q hu _ hc
    exact same_target adj deg hu hv
  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using Fintype.card_le_of_injective enc inject

end DepthReduction.Counting
