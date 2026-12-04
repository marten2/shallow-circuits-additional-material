module

public import DepthReduction.Manuscript.Round
public import DepthReduction.Manuscript.HDChain
public import DepthReduction.Scatter
public import DepthReduction.Manuscript.Popout

/-! # Eliminating the read-only register into monomial-private copies

The `Y_ro` elimination at the start of `sec:shared-port` (notes/
arXiv v1, counting.tex, paragraph "Eliminating the read-only
register `Y_ro`"; used by `lem:pass-compose` and `thm:hd-compression`)

**Construction.** Let `c` be a chain (`def:hd-chain`) and `Y_ro` its
read-only wires, i.e. the wires that are never cut (`ReadOnly`). For every
monomial `M` (an occurrence-graph site `v`, one per listed monomial, duplicates
kept) and every read-only wire `q` appearing in `M`, allocate one fresh
monomial-private copy `q^{(M)}` (`roCopies c`, at most `k_max · L` of them:
`roCopies_card`). The new chain `elimChain c` lives on
`c.Register ⊕ roCopies c`: it replaces every literal `q ∈ Y_ro` of `M` by
`q^{(M)}` (`lit`, `newTerm`) and adjoins `q^{(M)}` to `Y_j` for the block `D_j`
holding `M` (`elimCut`: with 0-indexed banks, a copy of a monomial of bank `i`
is cut at `i + 1`). All other literals and cuts are unchanged.

**Pass.** As a `Paper.Composition.Pass` (`elimPass`, through the gadget layer
of `Manuscript.Round`):
* the preparation `P` is empty (the copies start in `|0⟩`);
* `C_in` is one fanout layer (`fanoutLayer`, depth 1) copying each `q ∈ Y_ro`
  onto all its copies `q^{(M)}`;
* `C_out` is the depth-2 exterior Clifford `H` on every copy (`hCopies`)
  followed by the same fanout layer, which returns every copy to `|0⟩`;
* there are no frame corrections (no axes), and the transcript is `|0⟩`:
  `elim_branches` with `c_r = [r = 0]`, from `measured_eq`
  (`C_out 𝓑_new C_in |x⟩|0⟩ = V|x⟩ ⊗ |0⟩`; proof outline in the section
  "The branch identity").

The next round's register places the new chain's active wires by
`Subtype.val` (`elimEmitter`); the read-only wires of `c`, which the new chain
no longer reads, become spectators of the next round.

**Properties** (`elim_spec`, the paper's "this leaves `(m, k_max, L, a)`
unchanged and empties `Y_ro`"): the new chain is an HD chain (`elim_isHD`)
with no read-only wire (`elim_noReadOnly`), the same number of banks
(`elim_length`), the same monomial count (`elim_sites`), the same degree bound
(`elim_degree`), and the same occurrence graph up to the site bijection
(`elim_incidence`: copies are monomial-private and read-only wires carry no
edges).

The paper folds this preprocessing into `C_in`/`C_out` of the next merge pass;
here it is a separate pass run before each merge pass, which is equivalent after composition.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Elim

open Bank Circuit TerminalChain Paper.Composition

noncomputable section

/-! ## The eliminated chain -/

section Chain

variable (c : ActiveChain)

/-- `a ∈ Y_ro`: the wire is never cut. -/
def ReadOnly (a : c.Name) : Prop := ∀ i, c.cut i a = false

variable {c} in
/-- A literal of a monomial is a register wire. -/
theorem wire_of_term {v : OccurrenceGraph.Site c.banks} {a : c.Name}
    (ha : a ∈ OccurrenceGraph.term c.banks v) : a ∈ c.wires :=
  c.mem_wires (List.get_mem _ _) (List.get_mem _ _) ha

/-- The monomial-private copies `q^{(M)}`: one per monomial `M` (site) and
read-only wire `q` of `M`. -/
def roCopies := {x : c.Register × OccurrenceGraph.Site c.banks //
  ReadOnly c x.1.1 ∧ x.1.1 ∈ OccurrenceGraph.term c.banks x.2}

instance : DecidableEq (roCopies c) := by unfold roCopies; infer_instance

instance : Fintype (roCopies c) := by unfold roCopies; classical infer_instance

/-- The names of the eliminated chain: old register wires and copies. -/
abbrev EName := c.Register ⊕ roCopies c

open Classical in
/-- The new literal for the literal `a` of the monomial at site `v`: its
private copy if `a ∈ Y_ro`, else `a` itself. -/
def lit (v : OccurrenceGraph.Site c.banks) (a : {a // a ∈ OccurrenceGraph.term c.banks v}) :
    EName c :=
  if h : ReadOnly c a.1 then .inr ⟨(⟨a.1, wire_of_term a.2⟩, v), h, a.2⟩
  else .inl ⟨a.1, wire_of_term a.2⟩

/-- The monomial at site `v` with every read-only literal replaced by its copy. -/
def newTerm (v : OccurrenceGraph.Site c.banks) : List (EName c) :=
  (OccurrenceGraph.term c.banks v).attach.map (lit c v)

/-- The banks of the eliminated chain, monomial by monomial. -/
def elimBanks : List (Poly (EName c)) :=
  List.ofFn fun i : Fin c.banks.length =>
    List.ofFn fun t : Fin (c.banks.get i).length => newTerm c ⟨i, t⟩

/-- The cuts of the eliminated chain: unchanged on old wires; a copy of a
monomial of bank `i` (the paper's `D_{i+1}`) joins `Y_{i+1}`. -/
def elimCut (b : ℕ) : EName c → Bool :=
  Sum.elim (fun a => c.cut b a.1) (fun x => b == x.1.2.1.val + 1)

/-- The chain after eliminating `Y_ro` (`sec:shared-port`). -/
def elimChain : ActiveChain where
  Name := EName c
  banks := elimBanks c
  cut := elimCut c

end Chain

/-! ## Basic facts about the eliminated chain -/

section Facts

variable {c : ActiveChain}

theorem lit_inl {v : OccurrenceGraph.Site c.banks} {a : {a // a ∈ OccurrenceGraph.term c.banks v}}
    {r : c.Register} (h : lit c v a = .inl r) : r.1 = a.1 ∧ ¬ ReadOnly c a.1 := by
  unfold lit at h
  split_ifs at h with hro
  cases h
  exact ⟨rfl, hro⟩

theorem lit_inr {v : OccurrenceGraph.Site c.banks} {a : {a // a ∈ OccurrenceGraph.term c.banks v}}
    {x : roCopies c} (h : lit c v a = .inr x) : x.1.2 = v ∧ x.1.1.1 = a.1 := by
  unfold lit at h
  split_ifs at h with hro
  cases h
  exact ⟨rfl, rfl⟩

theorem length_newTerm (v : OccurrenceGraph.Site c.banks) :
    (newTerm c v).length = (OccurrenceGraph.term c.banks v).length := by
  simp [newTerm]

theorem mem_newTerm {v : OccurrenceGraph.Site c.banks} {w : EName c} :
    w ∈ newTerm c v ↔ ∃ a : {a // a ∈ OccurrenceGraph.term c.banks v}, lit c v a = w := by
  simp [newTerm]

@[simp] theorem elim_length : (elimChain c).banks.length = c.banks.length := by
  simp [elimChain, elimBanks]

/-- Every bank of the eliminated chain is a bank of new monomials. -/
theorem elimBanks_getElem? {j : ℕ} {p : Poly (EName c)} (hp : (elimBanks c)[j]? = some p) :
    ∃ hj : j < c.banks.length,
      p = List.ofFn fun t : Fin (c.banks.get ⟨j, hj⟩).length => newTerm c ⟨⟨j, hj⟩, t⟩ := by
  unfold elimBanks at hp
  rw [List.getElem?_ofFn] at hp
  by_cases hj : j < c.banks.length
  · refine ⟨hj, ?_⟩
    simp only [hj, dite_true, Option.some.injEq] at hp
    exact hp.symm
  · simp [hj] at hp

/-- Every monomial of bank `j` of the eliminated chain is `newTerm c v` for a
site `v` of bank `j` of `c`. -/
theorem term_of_getElem? {j : ℕ} {p : Poly (EName c)} (hp : (elimBanks c)[j]? = some p)
    {t : List (EName c)} (ht : t ∈ p) :
    ∃ v : OccurrenceGraph.Site c.banks, v.1.val = j ∧ t = newTerm c v := by
  obtain ⟨hj, rfl⟩ := elimBanks_getElem? hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨⟨⟨j, hj⟩, k⟩, rfl, rfl⟩

theorem term_of_mem {p : Poly (EName c)} (hp : p ∈ (elimChain c).banks)
    {t : List (EName c)} (ht : t ∈ p) : ∃ v : OccurrenceGraph.Site c.banks, t = newTerm c v := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨v, _, e⟩ := term_of_getElem? (List.getElem?_eq_getElem hj) ht
  exact ⟨v, e⟩

/-- A wire of the eliminated register is a literal of some new monomial. -/
theorem exists_lit_of_wire {w : EName c} (hw : w ∈ (elimChain c).wires) :
    ∃ (v : OccurrenceGraph.Site c.banks) (a : {a // a ∈ OccurrenceGraph.term c.banks v}),
      lit c v a = w := by
  obtain ⟨p, hp, hpw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨t, ht, htw⟩ := List.mem_flatten.mp hpw
  obtain ⟨v, rfl⟩ := term_of_mem hp ht
  exact ⟨v, mem_newTerm.mp htw⟩

end Facts

/-! ## `elim_spec`: the parameters `(m, k_max, L, a)` are unchanged and `Y_ro = ∅` -/

section Spec

variable {c : ActiveChain}

/-- `L` is unchanged. -/
theorem elim_sites : (elimChain c).sites = c.sites := by
  unfold ActiveChain.sites
  change ((elimBanks c).map List.length).sum = _
  unfold elimBanks
  rw [List.map_ofFn]
  have e : (List.length ∘ fun i : Fin c.banks.length =>
      List.ofFn fun t : Fin (c.banks.get i).length => newTerm c ⟨i, t⟩) =
      fun i => (c.banks.get i).length := by
    funext i; simp
  rw [e]
  conv_rhs => rw [← List.ofFn_get c.banks, List.map_ofFn]
  rfl

/-- `k_max` is unchanged. -/
theorem elim_degree {k : ℕ} (hk : DegreeLE c k) : DegreeLE (elimChain c) k := by
  intro p hp t ht
  obtain ⟨v, rfl⟩ := term_of_mem hp ht
  exact (length_newTerm v).le.trans (hk _ (List.get_mem _ _) _ (List.get_mem _ _))

/-- Constant monomials stay constant monomials, and only those. -/
theorem elim_nonConst (hn : NonConst c) : NonConst (elimChain c) := by
  intro p hp t ht
  obtain ⟨v, rfl⟩ := term_of_mem hp ht
  intro e
  have : (OccurrenceGraph.term c.banks v).length = 0 := by
    rw [← length_newTerm v]; exact congrArg List.length e
  exact hn _ (List.get_mem _ _) _ (List.get_mem _ _) (List.eq_nil_of_length_eq_zero this)

/-- `Y_ro = ∅` after elimination. -/
theorem elim_noReadOnly : NoReadOnly (elimChain c) := by
  intro w
  obtain ⟨v, a, e⟩ := exists_lit_of_wire w.2
  rcases hw : w.1 with r | x
  · rw [hw] at e
    obtain ⟨hr, hro⟩ := lit_inl e
    simp only [ReadOnly, not_forall, Bool.not_eq_false] at hro
    obtain ⟨i, hi⟩ := hro
    exact ⟨i, by simpa [elimChain, elimCut, hr] using hi⟩
  · exact ⟨x.1.2.1.val + 1, by simp [elimChain, elimCut]⟩

/-- The eliminated chain is an HD chain (`def:hd-chain`(iv)). -/
theorem elim_isHD (h : IsHD c) : IsHD (elimChain c) where
  unique := by
    rintro (a | x) i j hi hj
    · exact h.unique a.1 i j hi hj
    · simp only [elimChain, elimCut, Sum.elim_inr, beq_iff_eq] at hi hj
      omega
  inRange := by
    rintro (a | x) i hi
    · rw [elim_length]; exact h.inRange a.1 i hi
    · simp only [elimChain, elimCut, Sum.elim_inr, beq_iff_eq] at hi
      rw [elim_length]
      have := x.1.2.1.isLt
      omega
  local' := by
    intro j p hp t ht w hw b hb
    obtain ⟨v, hv, rfl⟩ := term_of_getElem? hp ht
    obtain ⟨a, rfl⟩ := mem_newTerm.mp hw
    rcases e : lit c v a with r | x
    · obtain ⟨hr, _⟩ := lit_inl e
      rw [e] at hb
      have hb' : c.cut b a.1 = true := by simpa [elimChain, elimCut, hr] using hb
      rw [← hv]
      exact h.local'.occurrence v hb' a.2
    · obtain ⟨hx, _⟩ := lit_inr e
      rw [e] at hb
      simp only [elimChain, elimCut, Sum.elim_inr, beq_iff_eq] at hb
      right; rw [hb, hx, hv]

/-- At most `k_max · L` copies (`sec:shared-port`). -/
theorem roCopies_card {k : ℕ} (hk : DegreeLE c k) : Fintype.card (roCopies c) ≤ k * c.sites := by
  classical
  have lt (x : roCopies c) :
      (Classical.choose (List.mem_iff_get.mp x.2.2)).val < k :=
    lt_of_lt_of_le (Classical.choose (List.mem_iff_get.mp x.2.2)).isLt
      (hk _ (List.get_mem _ _) _ (List.get_mem _ _))
  let f : roCopies c → OccurrenceGraph.Site c.banks × Fin k := fun x =>
    (x.1.2, ⟨(Classical.choose (List.mem_iff_get.mp x.2.2)).val, lt x⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨a, v⟩, hx⟩ ⟨⟨b, u⟩, hy⟩ e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have sa := Classical.choose_spec (List.mem_iff_get.mp hx.2)
    have sb := Classical.choose_spec (List.mem_iff_get.mp hy.2)
    have : a = b := by
      apply Subtype.ext
      rw [← sa, ← sb]
      exact congrArg _ (Fin.ext e2)
    subst this
    rfl
  calc Fintype.card (roCopies c) ≤ Fintype.card (OccurrenceGraph.Site c.banks × Fin k) :=
        Fintype.card_le_of_injective f inj
    _ = k * c.sites := by
        rw [Fintype.card_prod, Fintype.card_fin, card_site, Nat.mul_comm]

theorem lit_of_not_readOnly {v : OccurrenceGraph.Site c.banks} {a : c.Name}
    (ha : a ∈ OccurrenceGraph.term c.banks v) (hro : ¬ ReadOnly c a) :
    lit c v ⟨a, ha⟩ = .inl ⟨a, wire_of_term ha⟩ := by
  simp [lit, hro]

theorem elimBanks_get_length (i : Fin c.banks.length) :
    ((elimBanks c).get (Fin.cast elim_length.symm i)).length = (c.banks.get i).length := by
  simp only [elimBanks, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
  rfl

/-- The site of the eliminated chain holding the new monomial of site `v`. -/
def toNew (v : OccurrenceGraph.Site c.banks) : OccurrenceGraph.Site (elimChain c).banks :=
  ⟨Fin.cast elim_length.symm v.1, Fin.cast (elimBanks_get_length v.1).symm v.2⟩

@[simp] theorem toNew_fst (v : OccurrenceGraph.Site c.banks) : (toNew v).1.val = v.1.val := rfl

theorem term_toNew (v : OccurrenceGraph.Site c.banks) :
    OccurrenceGraph.term (elimChain c).banks (toNew v) = newTerm c v := by
  simp only [OccurrenceGraph.term, toNew, elimChain, elimBanks, List.get_eq_getElem,
    List.getElem_ofFn]
  rfl

theorem toNew_injective : Function.Injective (toNew (c := c)) := by
  intro u v e
  apply siteMono_injective
  have := congrArg (siteMono (elimChain c)) e
  simp only [siteMono, toNew, Prod.mk.injEq] at this ⊢
  exact this

theorem toNew_bijective : Function.Bijective (toNew (c := c)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨toNew_injective, ?_⟩
  rw [card_site, card_site, elim_sites]

/-- The site bijection between `c` and the eliminated chain. -/
def siteEquiv : OccurrenceGraph.Site c.banks ≃ OccurrenceGraph.Site (elimChain c).banks :=
  Equiv.ofBijective _ toNew_bijective

/-- The occurrence graph is unchanged: copies are private to their monomial and
read-only wires are never cut. -/
theorem forward_toNew (u v : OccurrenceGraph.Site c.banks) :
    OccurrenceGraph.forward (elimChain c).banks (elimChain c).cut (toNew u) (toNew v) ↔
      OccurrenceGraph.forward c.banks c.cut u v := by
  unfold OccurrenceGraph.forward
  rw [toNew_fst, toNew_fst, term_toNew, term_toNew]
  refine and_congr_right fun adj => ?_
  constructor
  · rintro ⟨w, hu, hc, hv⟩
    obtain ⟨a, rfl⟩ := mem_newTerm.mp hu
    obtain ⟨b, hb⟩ := mem_newTerm.mp hv
    rcases e : lit c u a with r | x
    · obtain ⟨hr, _⟩ := lit_inl e
      rw [e] at hb hc
      obtain ⟨hr', _⟩ := lit_inl hb
      refine ⟨a.1, a.2, ?_, ?_⟩
      · simpa [elimChain, elimCut, hr] using hc
      · rw [← hr, hr']; exact b.2
    · obtain ⟨hx, _⟩ := lit_inr e
      rw [e] at hb
      obtain ⟨hx', _⟩ := lit_inr hb
      have : u.1.val = v.1.val := congrArg (fun v : OccurrenceGraph.Site c.banks => v.1.val) (hx.symm.trans hx')
      omega
  · rintro ⟨a, hu, hc, hv⟩
    have hro : ¬ ReadOnly c a := fun h => by rw [h] at hc; exact Bool.false_ne_true hc
    refine ⟨.inl ⟨a, wire_of_term hu⟩, mem_newTerm.mpr ⟨⟨a, hu⟩, lit_of_not_readOnly hu hro⟩,
      by simpa [elimChain, elimCut] using hc, mem_newTerm.mpr ⟨⟨a, hv⟩, lit_of_not_readOnly hv hro⟩⟩

theorem neighbors_toNew (u : OccurrenceGraph.Site c.banks) :
    (OccurrenceGraph.graph (elimChain c).banks (elimChain c).cut).neighbors (toNew u) =
      ((OccurrenceGraph.graph c.banks c.cut).neighbors u).map (siteEquiv (c := c)).toEmbedding := by
  ext w
  obtain ⟨v, rfl⟩ := (siteEquiv (c := c)).surjective w
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, OccurrenceGraph.adjacent,
    OccurrenceGraph.adjacent]
  change OccurrenceGraph.forward _ _ (toNew u) (toNew v) ∨
    OccurrenceGraph.forward _ _ (toNew v) (toNew u) ↔ _
  rw [forward_toNew, forward_toNew]

/-- `a` is unchanged: the occurrence graph of the eliminated chain is that of
`c` (copies are monomial-private, and read-only wires carry no edges). -/
theorem elim_incidence : incidence (elimChain c) = incidence c := by
  unfold incidence Stage.degree
  congr 1
  rw [← Finset.map_univ_equiv (siteEquiv (c := c)), Finset.sup_map]
  apply congrArg
  funext u
  change ((OccurrenceGraph.graph (elimChain c).banks (elimChain c).cut).neighbors (toNew u)).card = _
  rw [neighbors_toNew, Finset.card_map]

/-- `elim_spec`: the eliminated chain is an HD chain with `Y_ro = ∅` and the
same `(m, k_max, L, a)`, using at most `k_max · L` copies. -/
theorem elim_spec (h : IsHD c) :
    IsHD (elimChain c) ∧ NoReadOnly (elimChain c) ∧
      (elimChain c).banks.length = c.banks.length ∧ (elimChain c).sites = c.sites ∧
      (∀ k, DegreeLE c k → DegreeLE (elimChain c) k ∧ Fintype.card (roCopies c) ≤ k * c.sites) ∧
      incidence (elimChain c) = incidence c :=
  ⟨elim_isHD h, elim_noReadOnly, elim_length, elim_sites,
    fun _ hk => ⟨elim_degree hk, roCopies_card hk⟩, elim_incidence⟩

end Spec

/-! ## Generic tools and facts for the branch identity -/

section Generic

variable {W : Type}

/-- `f_{k-1} ∘ ⋯ ∘ f_0`. -/
def stepSeq (f : ℕ → Ket W → Ket W) : ℕ → Ket W → Ket W
  | 0, φ => φ
  | k + 1, φ => f k (stepSeq f k φ)

theorem stepSeq_congr {f g : ℕ → Ket W → Ket W} {k : ℕ} (h : ∀ j < k, ∀ ψ, f j ψ = g j ψ)
    (φ : Ket W) : stepSeq f k φ = stepSeq g k φ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stepSeq]; rw [h k (by omega), ih fun j hj => h j (by omega)]

theorem foldl_zipIdx_eq_stepSeq {α : Type*} (L : List α) (d : α) (F : α → ℕ → Ket W → Ket W)
    (φ : Ket W) :
    L.zipIdx.foldl (fun ψ pi => F pi.1 pi.2 ψ) φ = stepSeq (fun j => F (L.getD j d) j) L.length φ := by
  induction L using List.reverseRecOn generalizing φ with
  | nil => rfl
  | append_singleton L a ih =>
    rw [List.zipIdx_append, List.foldl_append, ih]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, zero_add]
    change _ = F _ L.length (stepSeq _ L.length φ)
    have e1 : (L ++ [a]).getD L.length d = a := by simp
    rw [e1]
    congr 1
    apply stepSeq_congr
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem exec_map_congr {A : Type} [DecidableEq W] (L : List A) (f : A → Step W)
    (g : A → Ket W → Ket W) (h : ∀ a ∈ L, ∀ ψ, action (f a) ψ = g a ψ) (φ : Ket W) :
    execute (L.map f) φ = L.foldl (fun ψ a => g a ψ) φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons a L ih =>
    change execute (L.map f) (action (f a) φ) = _
    rw [h a (by simp) φ, ih (fun a' ha' => h a' (by simp [ha']))]
    rfl

theorem exec_map2_congr {A B : Type} [DecidableEq W] [DecidableEq B]
    (L : List A) (f1 : A → Step B) (f2 : Step B → Step W)
    (g : A → Ket W → Ket W) (h : ∀ a ∈ L, ∀ ψ, action (f2 (f1 a)) ψ = g a ψ) (φ : Ket W) :
    execute ((L.map f1).map f2) φ = L.foldl (fun ψ a => g a ψ) φ := by
  rw [List.map_map]
  exact exec_map_congr L _ g h φ

theorem exec_map3_congr {A B C : Type} [DecidableEq W] [DecidableEq B] [DecidableEq C]
    (L : List A) (f1 : A → Step B) (f2 : Step B → Step C) (f3 : Step C → Step W)
    (g : A → Ket W → Ket W) (h : ∀ a ∈ L, ∀ ψ, action (f3 (f2 (f1 a))) ψ = g a ψ) (φ : Ket W) :
    execute (((L.map f1).map f2).map f3) φ = L.foldl (fun ψ a => g a ψ) φ := by
  rw [List.map_map, List.map_map]
  exact exec_map_congr L _ g h φ

variable [Fintype W] [DecidableEq W]

private theorem hFactor_or_aux (s t a b : Bool) (hst : ¬ (s = true ∧ t = true)) :
    ∑ m : Bool, hFactor t a m * hFactor s m b = hFactor (s || t) a b := by
  cases s <;> cases t <;> cases a <;> cases b <;> simp_all [hFactor]

/-- Two Hadamard layers on disjoint wires are one layer. -/
theorem hadamard_or (s t : W → Bool) (hst : ∀ w, ¬ (s w = true ∧ t w = true)) (ψ : Ket W) :
    run [boundary t] (run [boundary s] ψ) = run [boundary (fun w => s w || t w)] ψ := by
  rw [boundary_sweep, boundary_sweep, boundary_sweep]
  funext x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [hKernel, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w m => hFactor (t w) (x w) m * hFactor (s w) m (y w))]
  exact Finset.prod_congr rfl fun w _ => hFactor_or_aux _ _ _ _ (hst w)

/-- Hadamard layers on disjoint wires commute. -/
theorem hadamard_comm (s t : W → Bool) (hst : ∀ w, ¬ (s w = true ∧ t w = true)) (ψ : Ket W) :
    run [boundary t] (run [boundary s] ψ) = run [boundary s] (run [boundary t] ψ) := by
  rw [hadamard_or s t hst, hadamard_or t s (fun w h => hst w ⟨h.2, h.1⟩)]
  congr 3
  funext w
  exact Bool.or_comm _ _

/-- The empty Hadamard layer. -/
theorem hadamard_none (ψ : Ket W) : run [boundary (fun _ : W => false)] ψ = ψ := by
  simp [boundary, run_singleton]

/-- A layer of Hadamards on the duplicate-free list `l` is `boundary` of its set. -/
theorem run_hadamard_list (L : Layer W) (l : List W) (hl : L.gates = l.map Gate.H) (nd : l.Nodup)
    (s : W → Bool) (hs : ∀ w, w ∈ l ↔ s w = true) (ψ : Ket W) :
    run [L] ψ = run [boundary s] ψ := by
  rw [run_singleton, hl, sweep_hadamards _ nd, boundary_sweep]
  have : (fun w => decide (w ∈ l)) = s := by funext w; simp [hs]
  rw [this]

end Generic

section ChainFacts

variable {c : ActiveChain}

/-- Every literal of the eliminated chain is one of its register wires. -/
theorem lit_mem_wires (v : OccurrenceGraph.Site c.banks)
    (a : {a // a ∈ OccurrenceGraph.term c.banks v}) : lit c v a ∈ (elimChain c).wires :=
  (elimChain c).mem_wires (List.get_mem _ (toNew v).1) (List.get_mem _ (toNew v).2)
    (by
      change lit c v a ∈ OccurrenceGraph.term (elimChain c).banks (toNew v)
      rw [term_toNew]
      exact mem_newTerm.mpr ⟨a, rfl⟩)

/-- Every register wire of `c` is a literal of some monomial. -/
theorem exists_site_of_wire (r : c.Register) :
    ∃ v : OccurrenceGraph.Site c.banks, r.1 ∈ OccurrenceGraph.term c.banks v := by
  obtain ⟨p, hp, hpw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp r.2)
  obtain ⟨t, ht, hr⟩ := List.mem_flatten.mp hpw
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  obtain ⟨k, rfl⟩ := List.get_of_mem ht
  exact ⟨⟨i, k⟩, hr⟩

theorem inl_mem_wires (r : c.Register) (hro : ¬ ReadOnly c r.1) :
    (.inl r : EName c) ∈ (elimChain c).wires := by
  obtain ⟨v, hv⟩ := exists_site_of_wire r
  have := lit_mem_wires v ⟨r.1, hv⟩
  rwa [lit_of_not_readOnly hv hro] at this

theorem inr_mem_wires (x : roCopies c) : (.inr x : EName c) ∈ (elimChain c).wires := by
  obtain ⟨⟨q, v⟩, hro, hq⟩ := x
  have := lit_mem_wires v ⟨q.1, hq⟩
  simpa [lit, hro] using this

/-- Extension of a register assignment by `false` to all names. -/
def extW (u : c.Register → Bool) (a : c.Name) : Bool :=
  if h : a ∈ c.wires then u ⟨a, h⟩ else false

theorem extW_comp (u : c.Register → Bool) : extW u ∘ Subtype.val = u := by
  funext a; simp [extW, a.2]

/-- `eval` depends only on the values of the monomials. -/
theorem eval_of_map_all {α β : Type*} (p : Poly α) (q : Poly β) (x : α → Bool) (y : β → Bool)
    (h : p.map (fun t => t.all x) = q.map (fun t => t.all y)) : eval p x = eval q y := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons t p ih =>
    cases q with
    | nil => simp at h
    | cons u q =>
      simp only [List.map_cons, List.cons.injEq] at h
      change xor (t.all x) (eval p x) = xor (u.all y) (eval q y)
      rw [h.1, ih q h.2]

/-- On assignments where every copy equals its source, every new literal reads
the value of the old literal. -/
theorem lit_value (f : EName c → Bool) (hf : ∀ x : roCopies c, f (.inr x) = f (.inl x.1.1))
    (v : OccurrenceGraph.Site c.banks) (a : {a // a ∈ OccurrenceGraph.term c.banks v}) :
    f (lit c v a) = extW (f ∘ Sum.inl) a.1 := by
  have hw := wire_of_term a.2
  unfold lit
  split_ifs with h
  · exact (hf ⟨(⟨a.1, hw⟩, v), h, a.2⟩).trans (by simp [extW, hw])
  · simp [extW, hw]

/-- On assignments where every copy equals its source, the new banks evaluate
as the old ones. -/
theorem eval_elimBanks (f : EName c → Bool) (hf : ∀ x : roCopies c, f (.inr x) = f (.inl x.1.1))
    (j : ℕ) : eval ((elimBanks c).getD j []) f = eval (c.banks.getD j []) (extW (f ∘ Sum.inl)) := by
  by_cases hj : j < c.banks.length
  · have e1 : (elimBanks c).getD j [] =
        List.ofFn fun t : Fin (c.banks.get ⟨j, hj⟩).length => newTerm c ⟨⟨j, hj⟩, t⟩ := by
      simp [elimBanks, List.getD_eq_getElem?_getD, hj]
    have e2 : c.banks.getD j [] = c.banks.get ⟨j, hj⟩ := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [e1, e2]
    apply eval_of_map_all
    conv_rhs => rw [← List.ofFn_get (c.banks.get ⟨j, hj⟩)]
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext t
    simp only [Function.comp_apply, newTerm, List.all_map]
    have : (fun a => f (lit c ⟨⟨j, hj⟩, t⟩ a)) = fun a => extW (f ∘ Sum.inl) a.1 :=
      funext (lit_value f hf _)
    change List.all _ (f ∘ lit c ⟨⟨j, hj⟩, t⟩) = _
    rw [show f ∘ lit c ⟨⟨j, hj⟩, t⟩ = _ from this]
    change _ = (OccurrenceGraph.term c.banks ⟨⟨j, hj⟩, t⟩).all _
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h a ha => h ⟨a, ha⟩ (List.mem_attach _ _), fun h a _ => h a.1 a.2⟩
  · have hl : (elimBanks c).length = c.banks.length := elim_length
    have e1 : (elimBanks c).getD j [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (elimBanks c).length ≤ j)]
    have e2 : c.banks.getD j [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : c.banks.length ≤ j)]
    rw [e1, e2]; rfl

/-- A literal of new bank `j` that is a copy is a copy of a monomial of bank `j`. -/
theorem copy_bank {j : ℕ} {t : List (EName c)} (ht : t ∈ (elimBanks c).getD j [])
    {x : roCopies c} (hx : (.inr x : EName c) ∈ t) : x.1.2.1.val = j := by
  rw [List.getD_eq_getElem?_getD] at ht
  cases hp : (elimBanks c)[j]? with
  | none => rw [hp] at ht; simp at ht
  | some p =>
    rw [hp] at ht
    obtain ⟨v, hv, rfl⟩ := term_of_getElem? hp ht
    obtain ⟨a, ha⟩ := mem_newTerm.mp hx
    rw [← hv, (lit_inr ha).1]

end ChainFacts

/-! ## The elimination pass -/

/-- The elimination emitter: next chain `elimChain`, fresh register the
copies, placement `Subtype.val`. -/
def elimEmitter : Emitter where
  next := elimChain
  Fresh := roCopies
  finFresh c := inferInstanceAs (Fintype (roCopies c))
  decFresh c := inferInstanceAs (DecidableEq (roCopies c))
  place _ := ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem elimEmitter_next (c : ActiveChain) : elimEmitter.next c = elimChain c := rfl

@[simp] theorem advance_chain (s : RoundState) :
    (elimEmitter.advance s).chain = elimChain s.chain := rfl

section Gadget

variable (s : RoundState)

/-- The source of every copy: `q^{(M)}` copies the old wire `q`. -/
def src (x : roCopies s.chain) : Option s.old.Wire := some (.inl x.1.1)

/-- The depth-1 fanout layer copying each `q ∈ Y_ro` onto all its copies
`q^{(M)}`, used in `C_in` and, to uncompute, at the end of `C_out`. -/
def fanoutLayer : Layer (s.old.sum (elimEmitter.fresh s)).Wire :=
  Scatter.layer (A := s.old.Wire) (B := roCopies s.chain) (src s)

/-- `H` on every copy `w_out(q^{(M)})` (first layer of `C_out`). -/
def hCopies : Layer (s.old.sum (elimEmitter.fresh s)).Wire := boundary Sum.isRight

theorem fanoutLayer_clifford : CliffordProgram [fanoutLayer s] := by
  intro l hl g hg
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem hCopies_clifford : CliffordProgram [hCopies s] := by
  intro l hl g hg
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  rfl

/-- The circuit data of the elimination pass: no preparation, `C_in` the
fanout layer, `C_out` the Hadamards on the copies and the reversed fanout, no
frame corrections. -/
def elimGadget : Gadget elimEmitter s where
  prepare := []
  enter := [fanoutLayer s]
  pre := [hCopies s, fanoutLayer s]
  axes := []
  enterClifford := fanoutLayer_clifford s
  preClifford := by
    have h := (hCopies_clifford s).append (fanoutLayer_clifford s)
    simpa using h

end Gadget

/-! ## The branch identity

On the named register `NW s = old ⊕ R` (`R` the copies), the measured state of
the pass on `|x⟩|0⟩` is
`F · H_R · 𝓑_new · F |x⟩|0⟩` with `F` the fanout (`fanK`). The proof
(`measured_eq`) has three steps:
* `named_execute`: the new chain's steps on `NW s` are `newStepOf`: the new
  bank's phase, then `H` on the old cut and on the copies of that bank;
* `seq_hoist`: the copy Hadamards of bank `j` commute with every later step
  (no later bank reads those copies), so they move to the end, where `H_R`
  cancels them (`boundary_twice`);
* `seq_fan`: what remains (`oStep`: new phase, then old cut) maps
  `F (ψ ⊗ |0⟩)` to `F (oldStep ψ ⊗ |0⟩)`: the old cut avoids the copies and
  `Y_ro`, so it commutes with `F` (`boundary_fan`), and where every copy equals
  its source the new bank evaluates as the old one (`phase_fan`,
  `eval_elimBanks`). The final `F` undoes the first (`fanK_fanK`).
-/

section Named

variable (s : RoundState)

/-- The named register `old ⊕ R` of the elimination pass. -/
abbrev NW := s.old.Wire ⊕ roCopies s.chain

/-- Where a wire of the eliminated chain sits on the named register. -/
def iota : EName s.chain → NW s := Sum.elim (fun a => .inl (.inl a)) .inr

@[simp] theorem iota_inl (a : s.chain.Register) : iota s (.inl a) = .inl (.inl a) := rfl

@[simp] theorem iota_inr (x : roCopies s.chain) : iota s (.inr x) = .inr x := rfl

theorem iota_injective : Function.Injective (iota s) := by
  rintro (a | x) (b | y) h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · simp at h
  · simp at h
  · exact congrArg Sum.inr (Sum.inr.inj h)

theorem elimLayout_inl (w : (elimChain s.chain).Register) :
    elimEmitter.layout s (.inl w) = iota s w.1 := by
  change (elimEmitter.placeOver s) w = _
  rcases w with ⟨a | r, hw⟩ <;> rfl

/-- The old cut `Y_b` on the old register. -/
def oldCut (b : ℕ) : s.old.Wire → Bool := Sum.elim (fun a => s.chain.cut b a.1) (fun _ => false)

@[simp] theorem oldCut_inl (b : ℕ) (a : s.chain.Register) :
    oldCut s b (.inl a) = s.chain.cut b a.1 := rfl

@[simp] theorem oldCut_inr (b : ℕ) (v : s.spectators.Wire) : oldCut s b (.inr v) = false := rfl

/-- One old step on the old register: bank `p`, then `H_{Y_{j+1}}`. -/
def oldStepOf (p : Poly s.chain.Name) (j : ℕ) (φ : Ket s.old.Wire) : Ket s.old.Wire :=
  run [boundary (oldCut s (j + 1))] (phaseOp (fun y => eval p (extW (y ∘ Sum.inl))) φ)

theorem old_action (p : {p // p ∈ s.chain.banks}) (i : ℕ) (φ : Ket s.old.Wire) :
    action (retain s.spectators ⟨s.chain.restrictBank p,
      boundary (fun a => s.chain.cut (i + 1) a.val)⟩) φ = oldStepOf s p.1 i φ := by
  unfold action oldStepOf
  have hb : NativeBank.action (retain s.spectators ⟨s.chain.restrictBank p,
      boundary (fun a => s.chain.cut (i + 1) a.val)⟩).bank φ =
      phaseOp (fun y => eval p.1 (extW (y ∘ Sum.inl))) φ := by
    funext z
    simp only [NativeBank.action, retain, phaseOp]
    congr 2
    have e := eval_rename (Sum.inl (β := s.spectators.Wire)) (s.chain.restrictBank p) z
    rw [rename] at e
    rw [e, ← s.chain.restrict_eval p (extW (z ∘ Sum.inl)), extW_comp]
  rw [hb]
  apply run_hadamard_list _ ((Finset.univ.filter fun a : s.chain.Register =>
    s.chain.cut (i + 1) a.val).toList.map Sum.inl)
  · simp only [retain, parallelLayer, idle, Layer.rename, boundary, List.map_nil,
      List.append_nil, List.map_map]
    apply List.map_congr_left
    intro a _
    rfl
  · exact (Finset.nodup_toList _).map Sum.inl_injective
  · intro w
    rcases w with a | v <;> simp [oldCut]

theorem old_execute (φ : Ket s.old.Wire) :
    execute s.steps φ =
      stepSeq (fun j => oldStepOf s (s.chain.banks.getD j []) j) s.chain.banks.length φ := by
  have e0 : execute s.steps φ = s.chain.banks.attach.zipIdx.foldl
      (fun ψ pi => oldStepOf s pi.1.1 pi.2 ψ) φ :=
    exec_map2_congr s.chain.banks.attach.zipIdx
      (fun x => ⟨s.chain.restrictBank x.1, boundary fun a => s.chain.cut (x.2 + 1) a.val⟩)
      (retain s.spectators) (fun pi ψ => oldStepOf s pi.1.1 pi.2 ψ)
      (fun pi _ ψ => old_action s pi.1 pi.2 ψ) φ
  rw [e0]
  have e1 : s.chain.banks.attach.zipIdx.foldl (fun ψ pi => oldStepOf s pi.1.1 pi.2 ψ) φ =
      s.chain.banks.zipIdx.foldl (fun ψ pi => oldStepOf s pi.1 pi.2 ψ) φ := by
    have := List.zipIdx_map (l := s.chain.banks.attach) (k := 0) (f := Subtype.val)
    rw [List.attach_map_subtype_val] at this
    rw [this]
    exact (List.foldl_map (g := fun ψ (pi : Poly s.chain.Name × ℕ) =>
      oldStepOf s pi.1 pi.2 ψ) (f := Prod.map Subtype.val id)).symm
  rw [e1, foldl_zipIdx_eq_stepSeq _ []]

/-- The cut of the eliminated chain on the named register. -/
def cutN (b : ℕ) : NW s → Bool :=
  Sum.elim (oldCut s b) (fun x => b == x.1.2.1.val + 1)

@[simp] theorem cutN_inl (b : ℕ) (w : s.old.Wire) : cutN s b (.inl w) = oldCut s b w := rfl

@[simp] theorem cutN_inr (b : ℕ) (x : roCopies s.chain) :
    cutN s b (.inr x) = (b == x.1.2.1.val + 1) := rfl

/-- The phase of a new bank on the named register. -/
def gN (p : Poly (EName s.chain)) (z : NW s → Bool) : Bool := eval p (z ∘ iota s)

/-- One step of the eliminated chain on the named register. -/
def newStepOf (p : Poly (EName s.chain)) (j : ℕ) (φ : Ket (NW s)) : Ket (NW s) :=
  run [boundary (cutN s (j + 1))] (phaseOp (gN s p) φ)

theorem new_action (p : {p // p ∈ (elimChain s.chain).banks}) (i : ℕ) (φ : Ket (NW s)) :
    action (renameStep (elimEmitter.layout s) (retain (elimEmitter.advance s).spectators
      ⟨(elimChain s.chain).restrictBank p,
        boundary (fun a => (elimChain s.chain).cut (i + 1) a.val)⟩)) φ =
      newStepOf s p.1 i φ := by
  unfold action newStepOf
  have hb : NativeBank.action (renameStep (elimEmitter.layout s)
      (retain (elimEmitter.advance s).spectators ⟨(elimChain s.chain).restrictBank p,
        boundary (fun a => (elimChain s.chain).cut (i + 1) a.val)⟩)).bank φ =
      phaseOp (gN s p.1) φ := by
    funext z
    simp only [NativeBank.action, renameStep, retain, phaseOp, gN]
    congr 2
    have e1 := (elimChain s.chain).restrict_eval p (z ∘ iota s)
    have e3 := eval_rename (elimEmitter.layout s)
      (rename Sum.inl ((elimChain s.chain).restrictBank p)) z
    have e4 := eval_rename (Sum.inl (β := (elimEmitter.advance s).spectators.Wire))
      ((elimChain s.chain).restrictBank p) (z ∘ elimEmitter.layout s)
    have e5 : (z ∘ elimEmitter.layout s) ∘ Sum.inl = (z ∘ iota s) ∘ Subtype.val := by
      funext w; exact congrArg z (elimLayout_inl s w)
    exact e3.trans (e4.trans ((congrArg _ e5).trans e1))
  rw [hb]
  apply run_hadamard_list _ (((Finset.univ.filter fun a : (elimChain s.chain).Register =>
        (elimChain s.chain).cut (i + 1) a.val)).toList.map fun a => iota s a.1)
  · simp only [renameStep, retain, parallelLayer, idle, Layer.rename, boundary, List.map_nil,
      List.append_nil, List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, Gate.rename, Function.Embedding.inl_apply,
      Equiv.coe_toEmbedding]
    exact congrArg Gate.H (elimLayout_inl s a)
  · exact (Finset.nodup_toList _).map fun a b h => Subtype.ext (iota_injective s h)
  · intro w
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a | x, ha⟩, hc, rfl⟩
      · rw [iota_inl, cutN_inl, oldCut_inl]
        simpa [elimChain, elimCut] using hc
      · rw [iota_inr, cutN_inr]
        simpa [elimChain, elimCut] using hc
    · intro hw
      rcases w with (r | v) | x
      · rw [cutN_inl, oldCut_inl] at hw
        have hro : ¬ ReadOnly s.chain r.1 := fun h => by rw [h] at hw; cases hw
        exact ⟨⟨.inl r, inl_mem_wires r hro⟩, by simpa [elimChain, elimCut] using hw, rfl⟩
      · rw [cutN_inl, oldCut_inr] at hw; cases hw
      · have hw' : (i + 1 == (x : roCopies s.chain).1.2.1.val + 1) = true := hw
        exact ⟨⟨.inr x, inr_mem_wires x⟩, hw', rfl⟩

theorem named_execute (φ : Ket (NW s)) :
    execute (elimEmitter.namedSteps s) φ =
      stepSeq (fun j => newStepOf s ((elimBanks s.chain).getD j []) j)
        s.chain.banks.length φ := by
  have e0 : execute (elimEmitter.namedSteps s) φ =
      (elimChain s.chain).banks.attach.zipIdx.foldl
        (fun ψ pi => newStepOf s pi.1.1 pi.2 ψ) φ :=
    exec_map3_congr (elimChain s.chain).banks.attach.zipIdx
      (fun x => ⟨(elimChain s.chain).restrictBank x.1,
          boundary fun a => (elimChain s.chain).cut (x.2 + 1) a.val⟩)
      (retain (elimEmitter.advance s).spectators) (renameStep (elimEmitter.layout s))
      (fun pi ψ => newStepOf s pi.1.1 pi.2 ψ) (fun pi _ ψ => new_action s pi.1 pi.2 ψ) φ
  rw [e0]
  have e1 : (elimChain s.chain).banks.attach.zipIdx.foldl
      (fun ψ pi => newStepOf s pi.1.1 pi.2 ψ) φ =
      (elimChain s.chain).banks.zipIdx.foldl (fun ψ pi => newStepOf s pi.1 pi.2 ψ) φ := by
    have := List.zipIdx_map (l := (elimChain s.chain).banks.attach) (k := 0) (f := Subtype.val)
    rw [List.attach_map_subtype_val] at this
    rw [this]
    exact (List.foldl_map (g := fun ψ (pi : Poly (EName s.chain) × ℕ) =>
      newStepOf s pi.1 pi.2 ψ) (f := Prod.map Subtype.val id)).symm
  rw [e1]
  have := foldl_zipIdx_eq_stepSeq (elimBanks s.chain) [] (fun p j ψ => newStepOf s p j ψ) φ
  have hl : (elimBanks s.chain).length = s.chain.banks.length := elim_length
  rw [hl] at this
  exact this

end Named

theorem lt_succ_bool (a n : ℕ) : (decide (a < n) || (n + 1 == a + 1)) = decide (a < n + 1) := by
  rcases Nat.lt_trichotomy a n with h | h | h
  · simp [h, Nat.lt_succ_of_lt h]
  · subst h; simp
  · have h1 : ¬ a < n + 1 := by omega
    have h2 : ¬ a < n := by omega
    have h3 : ¬ n = a := by omega
    simp [h1, h2, h3]

section Hoist

variable (s : RoundState)

/-- The copies of the monomials of banks `< n`. -/
def copyBelow (n : ℕ) : NW s → Bool :=
  Sum.elim (fun _ => false) (fun x => decide (x.1.2.1.val < n))

/-- The copies of the monomials of bank `j`. -/
def copyAt (j : ℕ) : NW s → Bool :=
  Sum.elim (fun _ => false) (fun x => j + 1 == x.1.2.1.val + 1)

/-- The old cut on the named register. -/
def oldCutN (b : ℕ) : NW s → Bool := Sum.elim (oldCut s b) (fun _ => false)

/-- A step of the eliminated chain without the Hadamards on the copies. -/
def oStep (j : ℕ) (φ : Ket (NW s)) : Ket (NW s) :=
  run [boundary (oldCutN s (j + 1))] (phaseOp (gN s ((elimBanks s.chain).getD j [])) φ)

theorem newStep_split (j : ℕ) (φ : Ket (NW s)) :
    newStepOf s ((elimBanks s.chain).getD j []) j φ =
      run [boundary (copyAt s j)] (oStep s j φ) := by
  unfold newStepOf oStep
  rw [hadamard_or]
  · congr 3
    funext w
    rcases w with w | x
    · simp [cutN, oldCutN, copyAt]
    · simp [cutN, oldCutN, copyAt]
  · rintro (w | x) ⟨h1, h2⟩
    · cases h2
    · cases h1

/-- The phase of new bank `n` reads no copy of a bank `< n`. -/
theorem gN_comm (n : ℕ) (ψ : Ket (NW s)) :
    phaseOp (gN s ((elimBanks s.chain).getD n [])) (run [boundary (copyBelow s n)] ψ) =
      run [boundary (copyBelow s n)] (phaseOp (gN s ((elimBanks s.chain).getD n [])) ψ) := by
  refine (run_phaseOp_comm _ _ ?_ ψ).symm
  intro l hl g hg x y hxy
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨w, hw, rfl⟩ := mem_boundary_gates hg
  apply eval_congr
  intro t ht a ha
  apply hxy
  simp only [Gate.support, Finset.mem_singleton]
  intro e
  rw [← e] at hw
  rcases a with r | x
  · cases hw
  · have := copy_bank ht ha
    simp [copyBelow, this] at hw

theorem oStep_comm (n : ℕ) (ψ : Ket (NW s)) :
    oStep s n (run [boundary (copyBelow s n)] ψ) = run [boundary (copyBelow s n)] (oStep s n ψ) := by
  unfold oStep
  rw [gN_comm, hadamard_comm]
  rintro (w | x) ⟨h1, h2⟩
  · cases h1
  · cases h2

theorem copyBelow_zero : copyBelow s 0 = fun _ => false := by
  funext w; rcases w with w | x <;> simp [copyBelow]

/-- All Hadamards on the copies commute to the end of the chain. -/
theorem seq_hoist (n : ℕ) (φ : Ket (NW s)) :
    stepSeq (fun j => newStepOf s ((elimBanks s.chain).getD j []) j) n φ =
      run [boundary (copyBelow s n)] (stepSeq (oStep s) n φ) := by
  induction n with
  | zero => rw [copyBelow_zero, hadamard_none]; rfl
  | succ n ih =>
    simp only [stepSeq]
    rw [ih, newStep_split, oStep_comm, hadamard_or]
    · congr 3
      funext w
      rcases w with w | x
      · rfl
      · exact lt_succ_bool _ _
    · rintro (w | x) ⟨h1, h2⟩
      · cases h1
      · simp only [copyBelow, copyAt, Sum.elim_inr, decide_eq_true_eq, beq_iff_eq] at h1 h2
        omega

end Hoist

section Fanout

variable (s : RoundState)

/-- The action of the fanout layer `fanoutLayer` on the named register. -/
def fanK (ψ : Ket (NW s)) : Ket (NW s) := fun v => ψ (Scatter.copyWord (src s) v)

theorem run_fanout (ψ : Ket (s.old.sum (elimEmitter.fresh s)).Wire) :
    run [fanoutLayer s] ψ = fanK s ψ := by
  funext v
  exact Scatter.layer_act (src s) ψ v

theorem fanK_fanK (ψ : Ket (NW s)) : fanK s (fanK s ψ) = ψ := by
  funext v
  simp only [fanK, Scatter.copy_twice]

@[simp] theorem copyWord_inl (v : NW s → Bool) (w : s.old.Wire) :
    Scatter.copyWord (src s) v (.inl w) = v (.inl w) := rfl

@[simp] theorem copyWord_inr (v : NW s → Bool) (x : roCopies s.chain) :
    Scatter.copyWord (src s) v (.inr x) = xor (v (.inr x)) (v (.inl (.inl x.1.1))) := rfl

/-- The Hadamard kernel of a set missing the copies and their sources is
invariant under the fanout. -/
theorem hKernel_copyWord (S : NW s → Bool) (hS : ∀ x : roCopies s.chain, S (.inr x) = false)
    (hq : ∀ x : roCopies s.chain, S (.inl (.inl x.1.1)) = false) (z y : NW s → Bool) :
    hKernel S (Scatter.copyWord (src s) z) (Scatter.copyWord (src s) y) = hKernel S z y := by
  rw [hKernel_eq, hKernel_eq]
  have card : (Finset.univ.filter fun w => S w && Scatter.copyWord (src s) z w &&
      Scatter.copyWord (src s) y w) = Finset.univ.filter fun w => S w && z w && y w := by
    ext w
    rcases w with w | x
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS x, Bool.false_and]
  have cond : (∀ w, S w = false → Scatter.copyWord (src s) y w = Scatter.copyWord (src s) z w) ↔
      ∀ w, S w = false → y w = z w := by
    constructor
    · intro h w hw
      rcases w with w | x
      · exact h (.inl w) hw
      · have h1 := h (.inr x) (hS x)
        have h2 : y (.inl (.inl x.1.1)) = z (.inl (.inl x.1.1)) := h (.inl (.inl x.1.1)) (hq x)
        rw [copyWord_inr, copyWord_inr, h2] at h1
        cases hy : y (.inr x) <;> cases hz : z (.inr x) <;> cases z (.inl (.inl x.1.1)) <;>
          simp_all
    · intro h w hw
      rcases w with w | x
      · exact h (.inl w) hw
      · rw [copyWord_inr, copyWord_inr, h (.inr x) (hS x), h (.inl (.inl x.1.1)) (hq x)]
  rw [card]
  simp only [cond]

/-- Hadamards on wires other than the copies and their sources commute with
the fanout. -/
theorem boundary_fan (S : NW s → Bool) (hS : ∀ x : roCopies s.chain, S (.inr x) = false)
    (hq : ∀ x : roCopies s.chain, S (.inl (.inl x.1.1)) = false) (ψ : Ket (NW s)) :
    run [boundary S] (fanK s ψ) = fanK s (run [boundary S] ψ) := by
  funext z
  rw [boundary_sweep, boundary_sweep]
  simp only [fanK]
  have inv : Function.Involutive (Scatter.copyWord (src s)) := Scatter.copy_twice (src s)
  refine Fintype.sum_equiv inv.toPerm _ _ fun y => ?_
  rw [Function.Involutive.coe_toPerm, hKernel_copyWord s S hS hq]

/-- On a state with all copies in `|0⟩`, the fanout turns the old bank's
phase into the new bank's phase. -/
theorem phase_fan (j : ℕ) (φ : Ket s.old.Wire) :
    phaseOp (gN s ((elimBanks s.chain).getD j []))
        (fanK s (tensor φ (NativeBank.basis fun _ => false))) =
      fanK s (tensor (phaseOp (fun y => eval (s.chain.banks.getD j [])
        (extW (y ∘ Sum.inl))) φ) (NativeBank.basis fun _ => false)) := by
  funext z
  simp only [phaseOp, fanK, tensor]
  by_cases h : Scatter.copyWord (src s) z ∘ Sum.inr = fun _ => false
  · have good : ∀ x : roCopies s.chain, z (.inr x) = z (.inl (.inl x.1.1)) := by
      intro x
      have h1 : Scatter.copyWord (src s) z (.inr x) = false := congrFun h x
      rw [copyWord_inr] at h1
      cases h2 : z (.inr x) <;> cases h3 : z (.inl (.inl x.1.1)) <;> simp_all
    have e : eval ((elimBanks s.chain).getD j []) (z ∘ iota s) =
        eval (s.chain.banks.getD j []) (extW ((Scatter.copyWord (src s) z ∘ Sum.inl) ∘ Sum.inl)) :=
      eval_elimBanks (z ∘ iota s) good j
    unfold gN
    rw [e]
    ring
  · have hb : NativeBank.basis (fun _ => false) (Scatter.copyWord (src s) z ∘ Sum.inr) = 0 := by
      simp [NativeBank.basis, h]
    rw [hb]; ring

theorem oStep_fan (j : ℕ) (φ : Ket s.old.Wire) :
    oStep s j (fanK s (tensor φ (NativeBank.basis fun _ => false))) =
      fanK s (tensor (oldStepOf s (s.chain.banks.getD j []) j φ)
        (NativeBank.basis fun _ => false)) := by
  unfold oStep oldStepOf
  rw [phase_fan, boundary_fan s _ (fun _ => rfl) (fun x => x.2.1 (j + 1))]
  unfold oldCutN
  rw [Popout.boundary_tensor]

theorem seq_fan (n : ℕ) (φ : Ket s.old.Wire) :
    stepSeq (oStep s) n (fanK s (tensor φ (NativeBank.basis fun _ => false))) =
      fanK s (tensor (stepSeq (fun j => oldStepOf s (s.chain.banks.getD j []) j) n φ)
        (NativeBank.basis fun _ => false)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stepSeq]; rw [ih, oStep_fan]

end Fanout

section Final

variable (s : RoundState)

theorem copyBelow_all : copyBelow s s.chain.banks.length = Sum.isRight := by
  funext w
  rcases w with w | x
  · rfl
  · simp [copyBelow]

/-- The fanout layer, the copy Hadamards and the new steps, typed on `NW s`. -/
def fanL : Layer (NW s) := Scatter.layer (src s)

def hCopiesN : Layer (NW s) := boundary Sum.isRight

def namedN : List (Step (NW s)) := elimEmitter.namedSteps s

theorem measured_eqN (x : s.old.Wire → Bool) :
    run [fanL s] (run [hCopiesN s] (execute (namedN s) (run [fanL s]
      (tensor (NativeBank.basis x) (NativeBank.basis fun _ => false))))) =
      tensor (execute s.steps (NativeBank.basis x)) (NativeBank.basis fun _ => false) := by
  have hf (ψ : Ket (NW s)) : run [fanL s] ψ = fanK s ψ := by
    funext v
    exact Scatter.layer_act (src s) ψ v
  have hn (φ : Ket (NW s)) : execute (namedN s) φ =
      stepSeq (fun j => newStepOf s ((elimBanks s.chain).getD j []) j) s.chain.banks.length φ :=
    named_execute s φ
  rw [hf, hf, hn, seq_hoist, seq_fan, hCopiesN, ← copyBelow_all, boundary_twice, fanK_fanK,
    old_execute]

/-- The measured state of the elimination pass on a basis input:
`V|x⟩ ⊗ |0⟩`. -/
theorem measured_eq (x : s.old.Wire → Bool) :
    (elimGadget s).measured x =
      tensor (execute s.steps (NativeBank.basis x)) (NativeBank.basis fun _ => false) :=
  measured_eqN s x

end Final

section Gadget

variable (s : RoundState)

/-- The branch identity (`lem:pass-compose`(d)) of the elimination pass: the
transcript is `|0⟩` (`c_r = [r = 0]`). On basis inputs every copy equals its
source, so the new banks evaluate as the old ones; the Hadamard on a copy
inside the chain and the one in `C_out` cancel since no later bank reads the
copy; the reversed fanout returns it to `0`. -/
theorem elim_branches (_h : IsHD s.chain) : (elimGadget s).Branches := by
  intro r
  refine ⟨NativeBank.basis (fun _ => false) r, fun x => ?_⟩
  rw [measured_eq]
  funext a
  simp only [ExtractionClifford.slice, ExtractionClifford.word, tensor, elimGadget, List.foldl_nil,
    Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

/-- The elimination pass (`sec:shared-port`, preprocessing of
`lem:pass-compose`). -/
def elimPass (h : IsHD s.chain) : Paper.Composition.Pass s.model (elimEmitter.advance s).model :=
  (elimGadget s).pass (elim_branches s h)

theorem elimPass_cliffords (h : IsHD s.chain) : (elimPass s h).cliffords :=
  (elimGadget s).pass_cliffords _

@[simp] theorem elimPass_prep (h : IsHD s.chain) : (elimPass s h).prep = [] := rfl

theorem elimPass_prepDepth (h : IsHD s.chain) : depth (elimPass s h).prep = 0 := rfl

theorem elimPass_unprepDepth (h : IsHD s.chain) : depth (elimPass s h).unprep = 0 := rfl

@[simp] theorem elimPass_resource (h : IsHD s.chain) :
    (elimPass s h).resource = elimEmitter.fresh s := rfl

/-- The fresh register of the pass has at most `k_max · L` wires. -/
theorem elimPass_width (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    Fintype.card (elimPass s h).resource.Wire ≤ k * s.chain.sites :=
  roCopies_card hk

end Gadget

end

end DepthReduction.Manuscript.Elim
