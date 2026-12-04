module

public import DepthReduction.Pass

/-! # Building the incidence table from destination-specific wire names

Each generated site consists of a six-vertex placement and a local role.
Each of its (at most twelve) boundary variables names a wire on one edge of
that placement. Different wires on that edge have distinct addresses.
Equality of actual wire names defines the next adjacency relation.
-/

@[expose] public section

namespace DepthReduction.WireLayout

structure Port where
  edge : Counting.Edge
  address : ℕ
  afterH : Bool
  shared : Bool

abbrev Placement (s : Stage) := {p // Counting.Valid s.neighbors p}

structure Plan (s : Stage) (roles : ℕ) where
  keep : Fin roles → Placement s → Bool
  port : Fin roles → Placement s → Fin 12 → Port

abbrev Site {s : Stage} {roles : ℕ} (l : Plan s roles) :=
  {p : Fin roles × Placement s // l.keep p.1 p.2 = true}

def getPort {s : Stage} {roles : ℕ} {l : Plan s roles} (p : Site l) (i : Fin 12) :=
  l.port p.val.1 p.val.2 i

/-- Orient both predecessor slots toward the frame root. The other three
edges already point from the earlier old site to its receiver. -/
def endpoints {s : Stage} (p : Counting.Role → s.Site) (e : Counting.Edge) : s.Site × s.Site :=
  let (i,j) := Counting.edges e
  if e = 1 ∨ e = 2 then (p j, p i) else (p i, p j)

def wire {s : Stage} {roles : ℕ} {l : Plan s roles} (p : Site l) (i : Fin 12) :=
  (endpoints (s := s) p.val.2.val (getPort p i).edge, (getPort p i).address)

def Shares {s : Stage} {roles : ℕ} {l : Plan s roles} (p q : Site l) :=
  ∃ i j, (getPort p i).shared = true ∧ (getPort q j).shared = true ∧
    (getPort p i).afterH ≠ (getPort q j).afterH ∧ wire p i = wire q j

instance {s : Stage} {roles : ℕ} {l : Plan s roles} (p q : Site l) : Decidable (Shares p q) :=
  inferInstanceAs (Decidable (∃ i j, _ ∧ _ ∧ _ ∧ wire p i = wire q j))

def stage {s : Stage} {roles : ℕ} (l : Plan s roles) : Stage where
  Site := Site l
  finiteSites := inferInstance
  eqSites := inferInstance
  neighbors p := Finset.univ.filter (Shares p)
  symmetric p q h := by
    obtain ⟨i,j,hi,hj,side,name⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, i, hj, hi, side.symm, name.symm⟩

private theorem shares_of_neighbor {s : Stage} {roles : ℕ} (l : Plan s roles)
    (p q : Site l) (h : q ∈ (stage l).neighbors p) : Shares p q :=
  (Finset.mem_filter.mp h).2

private abbrev Tag (roles : ℕ) := Fin 12 × Fin roles × Counting.Edge

/-- A neighbor is determined by a marked variable of the fixed site, the
neighbor's local role and pinned template position, and four free old ports.
Several markers on a neighbor can use the same wire. Choosing any witness
suffices since its role and complete placement identify the neighbor. -/
theorem degree {s : Stage} {roles : ℕ} (l : Plan s roles) :
    (stage l).degree ≤ (12 * roles * 5) * s.degree ^ 4 := by
  classical
  apply Finset.sup_le
  intro p _
  let N := ↥((stage l).neighbors p)
  let pins (t : Tag roles) := (wire (l := l) p t.1).1
  let candidates (t : Tag roles) :=
    {q : Counting.Role → s.Site // Counting.Valid s.neighbors q ∧
      endpoints (s := s) q t.2.2 = pins t}
  have witness (q : N) : Shares (l := l) p q.val := shares_of_neighbor l p q.val q.property
  let tag (q : N) : Tag roles :=
    let i := (witness q).choose
    let j := (witness q).choose_spec.choose
    (i,q.val.val.1,(getPort q.val j).edge)
  have pin (q : N) : endpoints (s := s) q.val.val.2.val (tag q).2.2 = pins (tag q) :=
    congrArg Prod.fst (witness q).choose_spec.choose_spec.2.2.2.symm
  let enc (q : N) : (t : Tag roles) × candidates t :=
    ⟨tag q, q.val.val.2.val, q.val.val.2.property, pin q⟩
  have inj : Function.Injective enc := by
    intro u v h
    have hr := congrArg (fun x : (t : Tag roles) × candidates t => x.1.2.1) h
    have hp := congrArg (fun x : (t : Tag roles) × candidates t => x.2.val) h
    exact Subtype.ext (Subtype.ext (Prod.ext hr (Subtype.ext hp)))
  have count (t : Tag roles) : Fintype.card (candidates t) ≤ s.degree ^ 4 := by
    let e := t.2.2
    let fixed := pins t
    let ordered := if e = 1 ∨ e = 2 then fixed.swap else fixed
    let forget (q : candidates t) : {p // Counting.Valid s.neighbors p ∧
        p (Counting.edges e).1 = ordered.1 ∧ p (Counting.edges e).2 = ordered.2} := by
      refine ⟨q.val, q.property.1, ?_⟩
      have he := q.property.2
      change endpoints (s := s) _ e = fixed at he
      by_cases h : e = 1 ∨ e = 2
      · simp [endpoints, h] at he
        simpa [ordered, h] using And.intro (congrArg Prod.snd he) (congrArg Prod.fst he)
      · simp [endpoints, h] at he
        simpa [ordered, h] using And.intro (congrArg Prod.fst he) (congrArg Prod.snd he)
    have injForget : Function.Injective forget := by
      intro x y h
      have hv := Subtype.ext_iff.mp h
      exact Subtype.ext hv
    exact (Fintype.card_le_of_injective forget injForget).trans
      (Counting.pinned_count s.neighbors s.symmetric s.degree_bound e ordered.1 ordered.2)
  calc
    _ = Fintype.card N := (Fintype.card_coe _).symm
    _ ≤ _ := Fintype.card_le_of_injective enc inj
    _ ≤ ∑ _ : Tag roles, s.degree ^ 4 := by rw [Fintype.card_sigma]; exact Finset.sum_le_sum fun t _ => count t
    _ = _ := by simp [Nat.mul_assoc]

theorem sites {s : Stage} {roles : ℕ} (l : Plan s roles) :
    Fintype.card (stage l).Site ≤ roles * Fintype.card s.Site * s.degree ^ 5 := by
  have h := Fintype.card_le_of_injective (fun q : Site l => q.val) Subtype.val_injective
  calc
    _ ≤ _ := h
    _ ≤ _ := by
      simpa [mul_assoc] using Nat.mul_le_mul_left roles
        (Counting.unmarked_count s.neighbors s.symmetric s.degree_bound)

/-- Iterate the destination-specific allocator itself. The selector of local
roles can vary with the pass number and the old table. -/
def iterate {roles : ℕ} (initial : Stage) (plan : ℕ → (s : Stage) → Plan s roles) : ℕ → Stage
  | 0 => initial
  | j + 1 => stage (plan j (iterate initial plan j))

/-- Explicit site bound for the constructed tables, including every intermediate
round. No separate per-pass cardinality or injectivity hypothesis is required. -/
theorem size_bound {roles : ℕ} (initial : Stage) (plan : ℕ → (s : Stage) → Plan s roles)
    (m j : ℕ) (hj : j ≤ passes m) :
    Fintype.card (iterate initial plan j).Site ≤
      Fintype.card initial.Site *
        ((12 * roles * 5 + 1) * (initial.degree + 1)) ^ (2 * (m + 1)^2) := by
  let K := 12 * roles * 5 + 1
  let counts : Counts K :=
    { sites := fun n => Fintype.card (iterate initial plan n).Site
      incidence := fun n => (iterate initial plan n).degree
      pair_sites := fun n => (sites (plan n _)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [K]; omega)))
      pair_incidence := fun n => (degree (plan n _)).trans (Nat.mul_le_mul_right _ (by omega)) }
  have hK : 1 ≤ K := by dsimp [K]; omega
  apply (counts.envelopes hK j).2.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
  have hj' := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hj
  have := passes_square m
  omega

end DepthReduction.WireLayout
