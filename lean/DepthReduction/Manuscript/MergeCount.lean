module

public import DepthReduction.Manuscript.MergePassAuxW
public import DepthReduction.Manuscript.MergeCountAux5
public import DepthReduction.WireLayout
public import DepthReduction.Counting

/-! # Growth of the parameters in one merge pass (`lem:count`)

The parameter count of one merge pass of the manuscript
(arXiv v1, `counting.tex`, `sec:count-wires`, `lem:count`,
`fig:count-corrections`).

## The counting argument

The paper fixes a new monomial `N` of `D_combined^{(j)}` by a starting
monomial `M_1^{(j)}` and five choices of a neighbor
(`M_2^{(j-1)}`, `M_1^{(j-1)}`, `M_1^{(j-1)'}`, `M_2^{(j)}`, `M_2^{(j)'}`),
plus a bounded number `K` of local choices; a shared wire of `N` fixes one old
edge on both sides, leaving four free neighbors. In Lean this is
`DepthReduction.Counting`: a *placement* is a map from the six template roles
(`Counting.Role`; `1 = M_1^{(J)}`, `0 = M_2^{(J-1)}`, `2, 3 = M_1^{(J-1)},
M_1^{(J-1)'}`, `4, 5 = M_2^{(J)}, M_2^{(J)'}`) to old sites along the five
template edges (`Counting.Valid`), there are at most `L · a^5` placements
(`Counting.unmarked_count`) and at most `a^4` with one pinned edge
(`Counting.pinned_count`). A missing neighbor repeats the host, which is a
valid placement in the old stage with self-loops (`oldStage`, built with
`OccurrenceGraph.localEdges`).

* `Tagging old new R`: every new site gets an injective tag
  `(local role : Fin R, placement)` and, for each of its (at most twelve)
  wires, a marked template edge; two neighbors share an *oriented* pinned
  old edge (`pin`, the orientation of `WireLayout.endpoints`: earlier bank
  first). `Tagging.toPass` turns it into a `DepthReduction.Pass` with
  constant `12 · R · 5`, the argument of `WireLayout.degree` lifted to actual
  banks.
* `OwnerTags`: the form in which `lem:count`'s proof gives the marks: every
  wire `w` that is read on both sides of a Hadamard layer of the new chain
  (`Live`) has one *owner* old edge (the paper's six cases: the edge
  `(M_1, M_2)` of a non-native inner catalyst, the host self-loop of a
  native one, the receiver edge of a destination-specific copy,...), and
  every new monomial containing `w` pins it. `OwnerTags.toTagging` chooses
  the marks.

## Main results

* `merge_tags`: the injective tags alone (the monomial count, the paper's
  "for a fixed `M_1^{(j)}` the five sums give at most `K a^5` monomials").
  Proved by counting in `Manuscript.MergeCountAux1`–`MergeCountAux5`
  (namespace `Merge.Count`): every new monomial is charged to a host old
  site `u` with weight `≤ B^48`, `B = 2^{max k 10}`
  (`Count.merge_sites_le_Gw`), and the placements with role `1` at `u`
  number `A(u)^2 Σ_{v ∈ N[u]} A(v)^2`, `A(u) = |N[u]|`
  (`Count.sum_Gw_le_card`); an injection into `Fin (roles k) × placements`
  then exists by cardinality;
* `merge_sites_le_Kc` (`lem:count`, first half, `L' ≤ K L a^5`):
  `(mergeChain c).sites ≤ Kc k · c.sites · (incidence c)^5`, unconditional;
* `merge_incidence_le_of_tagging`, **`merge_count_of_tagging`**,
  `merge_count_of_ownerTags` (`lem:count`, `L' ≤ K L a^5` and `a' ≤ K a^4`):
  given a `Tagging` (or `OwnerTags`) of the pass,
  `incidence (mergeChain c) ≤ Kc k · (incidence c)^4 + 1`, with
  `Kc k = 12 · roles k · 5` and `roles k = 2^{64 · max k 10}` (absolute for
  `k ≤ 10`, `2^{O(k)}` on a first pass from degree `k > 10`); the
  unconditional form is `Merge.Inc.merge_incidence_le` (next section);
* `mergeRes_card_le`: the per-pass fresh width `|R| ≤ Kw k · L · a`
  (`Width.card_res_le`, `Manuscript.MergePassAuxW`).

`incidence c` is the two-sided occurrence-graph degree plus one (design open
question 7), so `(oldStage c).degree ≤ incidence c` (`localDegree_le_incidence`).

## Status of the incidence half

The incidence half of `lem:count` is proved **unconditionally**, without a
tagging, in `Manuscript.MainAuxIncidence` (`Merge.Inc.merge_incidence_le`,
same constant `Kc k`), by bounding for each cut wire of the merged chain the
monomials of the two adjacent merged blocks containing it. It relies on the
paper's reading of the terminal writes as receivers per (terminal target,
sending monomial): `Manuscript.MergeChain` reads each summand `m_T(M_1)` of a
retired frame `m_1^{(W)}(a)` through `Receiver.retM r J a M_1` (`m1AtRM`).
An earlier version used one receiver `Receiver.ret r J a` per target, for
which the bound is false (banks `{z_c}`, `{z_c}`,
`{z_{a'} z_{b_i} : i < n}`, `{z_{b_i} : i < n}`: one copy of `t_{a'}` read
by all `n` summands); that counterexample (formerly
`Manuscript.MergeCountAux6`) no longer applies. The tagged forms
below (`merge_count_of_tagging`, `merge_count_of_ownerTags`) are kept.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Bank

noncomputable section

/-! ## Oriented pins -/

section Pins

variable {s : Stage}

/-- The old edge pinned by the template edge `e` of a placement, oriented as
in `WireLayout.endpoints` (the earlier bank first: the predecessor slots
`2, 3` are read towards the root `0`). -/
def pin (p : WireLayout.Placement s) (e : Counting.Edge) : s.Site × s.Site :=
  WireLayout.endpoints p.1 e

/-- Undo the orientation of `pin`. -/
def unorient {α : Type*} (e : Counting.Edge) (x : α × α) : α × α :=
  if e = 1 ∨ e = 2 then x.swap else x

theorem unorient_pin (p : WireLayout.Placement s) (e : Counting.Edge) :
    unorient e (pin p e) = (p.1 (Counting.edges e).1, p.1 (Counting.edges e).2) := by
  unfold unorient pin WireLayout.endpoints
  by_cases h : e = 1 ∨ e = 2 <;> simp [h]

end Pins

/-! ## Tagged stages give a `DepthReduction.Pass` -/

/-- **Owner-pinned tags** (design §12; the argument of `WireLayout.degree`
lifted to actual banks): an injective tag `(local role, placement)` of every
new site, and for each of the (at most twelve) wire slots of a new site a
marked template edge, such that two neighbors share an oriented pinned old
edge. -/
structure Tagging (old new : Stage) (R : ℕ) where
  /-- The local role and the placement of a new site. -/
  tag : new.Site ↪ Fin R × WireLayout.Placement old
  /-- The template edge pinned by the `i`-th wire slot of a new site. -/
  mark : new.Site → Fin 12 → Counting.Edge
  /-- Neighbors share a pinned old edge. -/
  shares : ∀ v u, u ∈ new.neighbors v →
    ∃ i j, pin (tag v).2 (mark v i) = pin (tag u).2 (mark u j)

namespace Tagging

variable {old new : Stage} {R : ℕ}

/-- The index of a mark: wire slot, local role of the neighbor, pinned
template edge of the neighbor. -/
def code (i : Fin 12) (r : Fin R) (e : Counting.Edge) : Fin (12 * R * 5) :=
  finProdFinEquiv (finProdFinEquiv (i, r), e)

/-- Inverse of `code`. -/
def decode (t : Fin (12 * R * 5)) : Fin 12 × Fin R × Counting.Edge :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2, (finProdFinEquiv.symm t).2)

@[simp] theorem decode_code (i : Fin 12) (r : Fin R) (e : Counting.Edge) :
    decode (code i r e) = (i, r, e) := by
  simp [decode, code]

/-- The witnesses of `shares`. -/
def witness (T : Tagging old new R) (v : new.Site) (u : ↥(new.neighbors v)) : Fin 12 × Fin 12 :=
  ((T.shares v u.1 u.2).choose, (T.shares v u.1 u.2).choose_spec.choose)

theorem witness_spec (T : Tagging old new R) (v : new.Site) (u : ↥(new.neighbors v)) :
    pin (T.tag v).2 (T.mark v (T.witness v u).1) = pin (T.tag u.1).2 (T.mark u.1 (T.witness v u).2) :=
  (T.shares v u.1 u.2).choose_spec.choose_spec

/-- The pinned old edge of the mark `t` of `v`, in the orientation of the
neighbor's template edge. -/
def ends (T : Tagging old new R) (v : new.Site) (t : Fin (12 * R * 5)) : old.Site × old.Site :=
  unorient (decode t).2.2 (pin (T.tag v).2 (T.mark v (decode t).1))

/-- **A tagging is a pass** (`lem:count`): new sites are encoded by their
local role and placement, and the neighbors of a new site by the wire slot
they share, their local role, their pinned template edge, and their
placement. -/
def toPass (T : Tagging old new R) : DepthReduction.Pass old new (12 * R * 5) where
  sites :=
    ⟨fun v => (code 0 (T.tag v).1 0, (T.tag v).2), by
      intro v w h
      have h1 := congrArg (fun x => (decode x.1).2.1) h
      have h2 := congrArg Prod.snd h
      simp only [decode_code] at h1 h2
      exact T.tag.injective (Prod.ext h1 h2)⟩
  edge v t := (decode t).2.2
  src v t := (T.ends v t).1
  dst v t := (T.ends v t).2
  marked v :=
    ⟨fun u => ⟨code (T.witness v u).1 (T.tag u.1).1 (T.mark u.1 (T.witness v u).2),
      (T.tag u.1).2.1, (T.tag u.1).2.2, by
        have e := unorient_pin (T.tag u.1).2 (T.mark u.1 (T.witness v u).2)
        simp only [ends, decode_code, T.witness_spec v u]
        rw [e]; exact ⟨rfl, rfl⟩⟩, by
      intro u w h
      have h1 := congrArg (fun x : (t : Fin (12 * R * 5)) × {p // _} => (decode x.1).2.1) h
      have h2 := congrArg (fun x : (t : Fin (12 * R * 5)) × {p // _} => x.2.1) h
      simp only [decode_code] at h1 h2
      exact Subtype.ext (T.tag.injective (Prod.ext h1 (Subtype.ext h2)))⟩

/-- The monomial count of a tagging. -/
theorem sites_le (T : Tagging old new R) :
    Fintype.card new.Site ≤ 12 * R * 5 * Fintype.card old.Site * old.degree ^ 5 :=
  T.toPass.sites_le

/-- The incidence count of a tagging. -/
theorem degree_le (T : Tagging old new R) : new.degree ≤ 12 * R * 5 * old.degree ^ 4 :=
  T.toPass.degree_le

end Tagging

/-- The monomial count from injective tags alone (`WireLayout.sites` for
actual banks): `|new| ≤ R · |old| · deg^5`. -/
theorem card_le_of_tags {old new : Stage} {R : ℕ}
    (tag : new.Site ↪ Fin R × WireLayout.Placement old) :
    Fintype.card new.Site ≤ R * Fintype.card old.Site * old.degree ^ 5 := by
  have h := Fintype.card_le_of_embedding tag
  rw [Fintype.card_prod, Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ ≤ _ := by
      simpa [mul_assoc] using Nat.mul_le_mul_left R
        (Counting.unmarked_count old.neighbors old.symmetric old.degree_bound)

/-! ## The stages of one pass -/

section Stages

/-- The old stage of `lem:count`: the occurrence graph of the old chain with
a self-loop at every site (a missing neighbor repeats the host). -/
def oldStage (c : ActiveChain) : Stage :=
  OccurrenceGraph.localEdges (OccurrenceGraph.graph c.banks c.cut)

/-- The new stage: the occurrence graph of the merged chain (adjacency =
sharing a wire across a Hadamard layer). -/
def newStage (c : ActiveChain) : Stage := OccurrenceGraph.graph c.banks c.cut

variable (c : ActiveChain)

theorem card_oldStage : Fintype.card (oldStage c).Site = c.sites :=
  OccurrenceGraph.sites c.banks

theorem card_newStage : Fintype.card (newStage c).Site = c.sites :=
  OccurrenceGraph.sites c.banks

theorem oldStage_degree_le : (oldStage c).degree ≤ incidence c :=
  localDegree_le_incidence c

theorem incidence_eq_newStage : incidence c = (newStage c).degree + 1 := rfl

/-- The term of a new site. -/
abbrev siteTerm (v : (newStage c).Site) : List c.Name := OccurrenceGraph.term c.banks v

theorem mem_newStage_neighbors (u v : (newStage c).Site) :
    v ∈ (newStage c).neighbors u ↔
      OccurrenceGraph.forward c.banks c.cut u v ∨ OccurrenceGraph.forward c.banks c.cut v u :=
  OccurrenceGraph.adjacent c.banks c.cut u v

end Stages

/-! ## Owner-pinned wires -/

section Owners

/-- A wire of a chain read on both sides of one of its Hadamard layers: it
lies in a monomial of bank `b-1` and in one of bank `b`, and is cut at `b`.
Only such wires create adjacency in `newStage`. -/
def Live (d : ActiveChain) (a : d.Name) : Prop :=
  ∃ u v : (newStage d).Site, u.1.val + 1 = v.1.val ∧ a ∈ siteTerm d u ∧
    d.cut v.1.val a = true ∧ a ∈ siteTerm d v

/-- **Owner-pinned tags** (proof of `lem:count`, the six wire cases): tags
of the new sites, an owner old edge of every live wire, and every new
monomial containing a live wire pins its owner. -/
structure OwnerTags (c d : ActiveChain) (R : ℕ) where
  /-- The local role and the placement of a new monomial. -/
  tag : (newStage d).Site ↪ Fin R × WireLayout.Placement (oldStage c)
  /-- The old edge owning a wire (`none` for wires that are not live). -/
  owner : d.Name → Option ((oldStage c).Site × (oldStage c).Site)
  /-- New monomials have at most twelve wires. -/
  arity : ∀ v, (siteTerm d v).length ≤ 12
  /-- A new monomial pins the owner of each of its live wires. -/
  pinned : ∀ v a, a ∈ siteTerm d v → Live d a → ∃ e, owner a = some (pin (tag v).2 e)

namespace OwnerTags

variable {c d : ActiveChain} {R : ℕ}

open scoped Classical in
/-- The marks: the template edge pinning the owner of the wire in slot `i`
(`0` for empty slots and wires that are not live). -/
def mark (O : OwnerTags c d R) (v : (newStage d).Site) (i : Fin 12) : Counting.Edge :=
  if h : ∃ (hi : i.val < (siteTerm d v).length) (e : Counting.Edge),
      O.owner ((siteTerm d v)[i.val]) = some (pin (O.tag v).2 e) then h.choose_spec.choose
  else 0

theorem mark_spec (O : OwnerTags c d R) {v : (newStage d).Site} {a : d.Name}
    (ha : a ∈ siteTerm d v) (hl : Live d a) :
    ∃ i, O.owner a = some (pin (O.tag v).2 (O.mark v i)) := by
  classical
  have hlt := List.idxOf_lt_length_of_mem ha
  refine ⟨⟨_, lt_of_lt_of_le hlt (O.arity v)⟩, ?_⟩
  have hget : (siteTerm d v)[(siteTerm d v).idxOf a] = a := List.getElem_idxOf hlt
  have hex : ∃ (hi : ((siteTerm d v).idxOf a) < (siteTerm d v).length) (e : Counting.Edge),
      O.owner ((siteTerm d v)[(siteTerm d v).idxOf a]) = some (pin (O.tag v).2 e) :=
    ⟨hlt, by rw [hget]; exact O.pinned v a ha hl⟩
  unfold mark
  split_ifs with hh
  · exact (congrArg O.owner hget).symm.trans hh.choose_spec.choose_spec
  · exact absurd hex hh

/-- **Owner-pinned tags are a tagging.** -/
def toTagging (O : OwnerTags c d R) : Tagging (oldStage c) (newStage d) R where
  tag := O.tag
  mark := O.mark
  shares v u h := by
    rcases (mem_newStage_neighbors d v u).mp h with ⟨hb, a, ha, hc, hu⟩ | ⟨hb, a, ha, hc, hv⟩
    · have hl : Live d a := ⟨v, u, hb, ha, hc, hu⟩
      obtain ⟨i, hi⟩ := O.mark_spec ha hl
      obtain ⟨j, hj⟩ := O.mark_spec hu hl
      exact ⟨i, j, Option.some.inj (hi.symm.trans hj)⟩
    · have hl : Live d a := ⟨u, v, hb, ha, hc, hv⟩
      obtain ⟨i, hi⟩ := O.mark_spec hv hl
      obtain ⟨j, hj⟩ := O.mark_spec ha hl
      exact ⟨i, j, Option.some.inj (hi.symm.trans hj)⟩

end OwnerTags

end Owners

/-! ## The constants -/

/-- The number of local roles of `lem:count`: an
explicit `2^{O(max k 10)}` bound on the local choices fixing a new monomial
once its placement is fixed (term family; the pieces `S`, `T`, `S_in`; the
coordinate, the swap pair `τ` and the factor of `h'`; the inner index; the
copy). Absolute for `k ≤ 10`. -/
def roles (k : ℕ) : ℕ := 2 ^ (64 * max k 10)

/-- The constant `K` of `lem:count` for degree `≤ k`. -/
def Kc (k : ℕ) : ℕ := 12 * roles k * 5

theorem roles_pos (k : ℕ) : 0 < roles k := by unfold roles; positivity

theorem Kc_pos (k : ℕ) : 0 < Kc k := by unfold Kc; have := roles_pos k; positivity

theorem roles_mono {k l : ℕ} (h : k ≤ l) : roles k ≤ roles l :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (max_le_max h le_rfl))

theorem Kc_mono {k l : ℕ} (h : k ≤ l) : Kc k ≤ Kc l := by
  unfold Kc; have := roles_mono h; omega

theorem roles_le_Kc (k : ℕ) : roles k ≤ Kc k := by unfold Kc; omega

/-! ## `lem:count` -/

section Count

variable {c : ActiveChain}

theorem B_pow_le_roles (k : ℕ) : Count.B k ^ 48 ≤ roles k := by
  unfold Count.B roles
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The new monomials of one merge pass are tagged injectively by a local
role and a placement (proof of `lem:count`, "Monomial count": a starting
monomial `M_1^{(j)}`, five choices of a neighbor and `K` local choices).
Proved by counting (`Count.merge_sites_le_Gw`): every new monomial is
charged to a host `u` (its `M_1^{(j)}`, or its `M_2` for the families
without one) with weight `≤ B^48`, and the placements with role `1` at `u`
number `A(u)^2 Σ_{v ∈ N[u]} A(v)^2` (`Count.sum_Gw_le_card`). -/
theorem merge_tags (h : IsHD c) (_hro : NoReadOnly c) {k : ℕ} (hk : DegreeLE c k) :
    Nonempty ((newStage (mergeChain c)).Site ↪ Fin (roles k) × WireLayout.Placement (oldStage c)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fin, card_newStage]
  exact (Count.merge_sites_le_Gw h hk).trans
    (Nat.mul_le_mul (B_pow_le_roles k) Count.sum_Gw_le_card)

/-- `L' ≤ K L a^5` (`lem:count`). -/
theorem merge_sites_le (h : IsHD c) (hro : NoReadOnly c) {k : ℕ} (hk : DegreeLE c k) :
    (mergeChain c).sites ≤ roles k * c.sites * incidence c ^ 5 := by
  obtain ⟨tag⟩ := merge_tags h hro hk
  have e := card_le_of_tags tag
  rw [card_newStage, card_oldStage] at e
  exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oldStage_degree_le c) 5))

/-- **The monomial half of `lem:count`** with the constant `K = Kc k`:
`L' ≤ K L a^5`. -/
theorem merge_sites_le_Kc (h : IsHD c) (hro : NoReadOnly c) {k : ℕ} (hk : DegreeLE c k) :
    (mergeChain c).sites ≤ Kc k * c.sites * incidence c ^ 5 :=
  (merge_sites_le h hro hk).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (roles_le_Kc k)))

/-- `a' ≤ K a^4` (`lem:count`), for the two-sided incidence, from a tagging
of the pass. The unconditional form is `Merge.Inc.merge_incidence_le`
(module docstring, "Status of the incidence half"). -/
theorem merge_incidence_le_of_tagging {k : ℕ}
    (T : Tagging (oldStage c) (newStage (mergeChain c)) (roles k)) :
    incidence (mergeChain c) ≤ Kc k * incidence c ^ 4 + 1 := by
  have e := T.degree_le
  rw [incidence_eq_newStage]
  exact Nat.add_le_add_right
    (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oldStage_degree_le c) 4))) 1

/-- **`lem:count`** (growth in one merge pass), given the owner-pinned
tagging of the pass (the paper's six wire cases): for an HD chain with
`Y_ro = ∅` and degree `≤ k`, the merged chain has `L' ≤ K L a^5` monomials
and incidence `a' ≤ K a^4` (`+1`: `incidence` is the degree plus one), with
`K = Kc k` absolute for `k ≤ 10`. The first half holds unconditionally
(`merge_sites_le_Kc`); the tagging is needed only for the second, which is
also proved without it (`Merge.Inc.merge_incidence_le`). The other parts of `lem:count`
(`m' = ⌈m/2⌉ + 1`, `k'_max ≤ 10`, `def:hd-chain`(iv)) are `merge_length`,
`merge_degree`, `merge_IsHD` of `Manuscript.MergeChain`. -/
theorem merge_count_of_tagging (h : IsHD c) (hro : NoReadOnly c) {k : ℕ} (hk : DegreeLE c k)
    (T : Tagging (oldStage c) (newStage (mergeChain c)) (roles k)) :
    (mergeChain c).sites ≤ Kc k * c.sites * incidence c ^ 5 ∧
      incidence (mergeChain c) ≤ Kc k * incidence c ^ 4 + 1 :=
  ⟨merge_sites_le_Kc h hro hk, merge_incidence_le_of_tagging T⟩

/-- `lem:count` from owner-pinned tags (the form in which the paper's proof
gives the marks). -/
theorem merge_count_of_ownerTags (h : IsHD c) (hro : NoReadOnly c) {k : ℕ} (hk : DegreeLE c k)
    (O : OwnerTags c (mergeChain c) (roles k)) :
    (mergeChain c).sites ≤ Kc k * c.sites * incidence c ^ 5 ∧
      incidence (mergeChain c) ≤ Kc k * incidence c ^ 4 + 1 :=
  merge_count_of_tagging h hro hk O.toTagging

/-- **The fresh width of one merge pass** (design §10 `mergeRes_card`, open
question 13): the fresh register `R` (pair wires, destination-specific
copies, terminal targets, compiled scratch) has at most `Kw k · L · a`
wires. -/
theorem mergeRes_card_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) :
    Fintype.card (Res c) ≤ Kw k * c.sites * incidence c :=
  Width.card_res_le h hk

end Count

end

end DepthReduction.Manuscript.Merge
