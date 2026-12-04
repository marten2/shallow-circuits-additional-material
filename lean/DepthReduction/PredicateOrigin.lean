module

public import DepthReduction.Pairing

/-! # Recovering an old incidence from the generated right-hand station address

The predicate index in a routing station indexes an occurrence in the right
site's expanded predicate list. Every literal in that occurrence comes from
the same old site. Together with the receiving site in the station name, the
index therefore fixes the dependency edge, including for repeated monomials.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler

def owner : Wire → SiteId
  | .source s .. | .pauliZ s .. | .dataExit s .. | .write s .. | .early s .. |
    .lateBell s .. | .station s .. | .probeExit s .. | .terminal s .. => s

/-- All changing early controls carry the consuming right site's address.
The native Pauli Z control is read in its original basis. -/
def AtReceiver (s r : SiteId) : Wire → Prop
  | .write p _ dst | .dataExit p _ dst | .early p _ _ dst => p = s ∧ dst = some r
  | .pauliZ p _ => p = s
  | _ => False

theorem AtReceiver.owner_eq {s r : SiteId} {a : Wire} (ha : AtReceiver s r a) : owner a = s := by
  cases a <;> simp_all [AtReceiver,owner]

def From (P : α → Prop) (p : Poly α) :=
  ∀ t ∈ p, t ≠ [] ∧ ∀ a ∈ t, P a

theorem from_lit (h : P a) : From P (lit a) := by simp [From,lit,h]

theorem from_add (h : From P p) (h' : From P q) : From P (p++q) := by
  intro t ht; exact (List.mem_append.mp ht).elim (h t) (h' t)

theorem from_rows (xs : List β) (f : β → Poly α) (h : ∀ a ∈ xs, From P (f a)) :
    From P (sum (xs.map f)) := by
  intro t ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  exact h a ha _ ht

theorem from_mul (h : From P p) (h' : From P q) : From P (mul p q) := by
  intro t ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact ⟨by simp [(h u hu).1], fun a ha => (List.mem_append.mp ha).elim ((h u hu).2 a) ((h' v hv).2 a)⟩

private theorem from_graph (es : List (ℕ × ℕ)) (bit : ℕ → Wire) (hb : ∀ i, P (bit i)) :
    From P (graphPhase es bit) := by
  simp only [graphPhase,quadratic,List.map_map]
  apply from_rows
  intro i _; exact from_mul (from_lit (hb _)) (from_lit (hb _))

theorem from_left (l : Left Wire k) (j : Fin k) (P : Wire → Prop)
    (z : P (l.z j)) (exit : P (l.exit j)) (flip : ∀ i, P (l.flip i))
    (bell : ∀ s i, P (l.bell s i)) : From P (l.corrected j) := by
  apply from_add (from_add (from_lit z) (from_lit exit))
  apply from_rows; intro sub _
  apply from_add (from_graph _ _ (bell sub))
  apply from_mul
  · apply from_rows; intro i _; exact from_lit (flip i)
  · exact from_add (from_graph _ _ (bell sub)) (from_graph _ _ (bell sub))

private theorem left_from (s : OldSite α) (r : SiteId) (j : Fin s.axes.length) :
    From (AtReceiver s.id r) ((left s (some r)).corrected j) :=
  from_left _ _ _ rfl ⟨rfl,rfl⟩ (fun _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩)

theorem left_local_origin (s : OldSite α) (j : Fin s.axes.length) :
    From (fun w => owner w = s.id) ((left s none).corrected j) :=
  from_left _ _ _ rfl rfl (fun _ => rfl) (fun _ _ => rfl)

theorem left_owner (s : OldSite α) (r : SiteId) (i : Fin s.axes.length)
    {t : List Wire} (ht : t ∈ (left s (some r)).corrected i) {w : Wire} (hw : w ∈ t) :
    owner w = s.id := ((left_from s r i t ht).2 w hw).owner_eq

variable [DecidableEq α]

def OldEdge (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α) (src : SiteId) :=
  ∃ s ∈ ls, s.id = src ∧ ∃ a ∈ r.axes, cut a = true ∧ a ∈ s.axes

private theorem prior_edge {cut : α → Bool} {ls : List (OldSite α)} {r : OldSite α}
    (i : Fin r.axes.length) {s : OldSite α} {j : Fin s.axes.length}
    (h : (⟨s,j⟩ : (z : OldSite α) × Fin z.axes.length) ∈ predecessors cut ls r.axes[i]) :
    OldEdge cut ls r s.id := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp hm
  cases eq
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hk).2
  exact ⟨_,hu,rfl,_,List.getElem_mem _,hc,of_decide_eq_true he ▸ List.getElem_mem _⟩

/-- The edge decoder uses the owner of the first literal. The second endpoint
is the receiving site already recorded in every station address. -/
def decoded (r : SiteId) (t : List Wire) : SiteId × SiteId :=
  ((t.head?.map owner).getD r,r)

theorem inherited_origin (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (i : Fin r.axes.length) (t : List Wire) (h : t ∈ inherited cut ls r i) :
    t = [.write r.id i none] ∨
      (OldEdge cut ls r (decoded r.id t).1 ∧ t ≠ [] ∧ ∀ a ∈ t, AtReceiver (decoded r.id t).1 r.id a) := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (List.mem_singleton.mp h)
  · obtain ⟨p,hp,ht⟩ := List.mem_flatten.mp h
    obtain ⟨⟨s,j⟩,pred,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ne,origin⟩ := left_from s r.id j t ht
    cases t with
    | nil => contradiction
    | cons a as =>
      have ho := (origin a (by simp)).owner_eq
      simpa [decoded,ho] using Or.inr (And.intro (prior_edge i pred) (And.intro ne origin))

theorem predicate_origin (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (sub : List (Fin r.axes.length)) (i : Fin ((right cut ls r).terms sub).length) :
    let t := ((right cut ls r).terms sub).get i
    t ≠ [] ∧ (∀ a ∈ t, owner a = (decoded r.id t).1) ∧
      ((decoded r.id t).1 = r.id ∨ OldEdge cut ls r (decoded r.id t).1) := by
  let t := ((right cut ls r).terms sub).get i
  have h : t ∈ (right cut ls r).terms sub := List.get_mem ..
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  rcases inherited_origin cut ls r j t hj with hn | ⟨edge,ne,orig⟩
  · change t ≠ [] ∧ (∀ a ∈ t, owner a = (decoded r.id t).1) ∧
      ((decoded r.id t).1 = r.id ∨ OldEdge cut ls r (decoded r.id t).1)
    simp [hn,decoded,owner]
  · exact ⟨ne,fun a ha => (orig a ha).owner_eq,Or.inr edge⟩

/-- Equality of two actual switched endpoint names fixes both old endpoints,
even if the two uses are at different positions in junction derivations. -/
theorem station_pin (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)
    (s t : List (Fin r.axes.length)) (i : Fin ((right cut ls r).terms s).length)
    (j : Fin ((right cut ls r).terms t).length) (p q h k path lane : ℕ) (inc out a b : Bool)
    (eq : Wire.station r.id (s.map Fin.val) p i h inc a path =
      Wire.station r.id (t.map Fin.val) q j k out b lane) :
    decoded r.id (((right cut ls r).terms s).get i) =
      decoded r.id (((right cut ls r).terms t).get j) := by
  obtain ⟨_,hs,_,hi,_⟩ := Wire.station.inj eq
  have st := List.map_injective_iff.mpr Fin.val_injective hs
  subst t
  have ij : i = j := Fin.ext hi
  subst j; rfl

end DepthReduction.Pairing
