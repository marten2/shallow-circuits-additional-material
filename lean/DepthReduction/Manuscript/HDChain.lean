module

public import DepthReduction.GeneratedMiddle
public import DepthReduction.BankLocality
public import DepthReduction.OccurrenceGraph
public import DepthReduction.Bounds
public import DepthReduction.PaperCompiled

/-! # Adjacent-block Hadamard–diagonal chains (`def:hd-chain`)

Chains of the manuscript (arXiv v1, `counting.tex`,
`sec:attributes`, `def:hd-chain`, `fig:hd-chain`, and the four-case routing
rule of `sec:full-merge`). This file is shared by the merge pass
and the relayed seed pass.

**Semantics.** A chain is an existing `ActiveChain` `c` (banks `c.banks`, cut
`c.cut`). Its operator `execute c.steps` is literally
`V = H_{Y_m} D_m ⋯ H_{Y_1} D_1`, with `D_j = (-1)^{eval (bank (j-1))}` (one
`C_kZ` per listed monomial, duplicates kept) and `Y_j = {a | c.cut j a}`.
Banks are **0-indexed**: bank `i` is the paper's `D_{i+1}`, and it is followed
by the Hadamard layer on `c.cut (i+1)`, i.e. `Y_{i+1}`. The read-only register
`Y_ro` is the set of wires that are never cut.

**Properties of `def:hd-chain`.**
* (i) length `m = c.banks.length` (no field; `m ≥ 1` is not required);
* (ii) gate degree `k_max`: `DegreeLE c k` (`HDChain.arity`);
* (iii) monomial count `L = c.sites`;
* (iv) adjacent registers, disjoint `Y_j`: `IsHD` (`unique`, `inRange`,
  `local'` = `CutLocal`);
* (v) incidence: the paper's per-direction bound `a` is `IncidenceLE c a`. The
  quantity tracked through the passes is `incidence c := degree + 1` of the
  occurrence graph (`= Paper.incidence`), which counts both directions:
  `incidence_le_of_incidenceLE : IncidenceLE c a → incidence c ≤ 2a + 1`, and
  conversely `incidenceLE_degree`. The `localEdges` degree used as the old
  stage of `lem:count` is at most `incidence c` (`localDegree_le_incidence`).

**Two views.** The merge side works with the `Prop` predicate `IsHD` on a bare
`ActiveChain` (plus `NoReadOnly`, `DegreeLE`); the seed side and the final
assembly bundle a chain with its degree in the structure `HDChain`.
`HDChain.isHD` and `HDChain.ofIsHD` convert between them.

**Monomials and routing** (`sec:full-merge`, `lem:count`). A monomial is
addressed by `Mono = (bank index, position)` (`termAt`, `monos`); `uses c i a`
says that bank `i` reads wire `a`. Pair `J` consists of banks `2J, 2J+1`
(the paper's `D_{2J+1}, D_{2J+2}`) with registers `Y0 = cut 2J`,
`Y1 = cut (2J+1)`, `Y2 = cut (2J+2)`. A wire `a ∈ Y_{2J+2}` between pair `J`
and pair `J+1` is routed by the four-case rule (`route`): read by both
neighbouring banks, by the left one only, or by the right one only; the paper's
fourth case (idle) is exactly `a ∉ c.wires` (`route_cases`). Ownership rule
(`ownedBy`, `owner_unique`): the data wire of `a ∈ Y_{2J}` belongs to pair
`J−1` if bank `2J−1` reads it, else to pair `J`.

The relayed seed (`activeOf`) is the `Active` model `certified_retained_banks`
consumes: the chain's steps on its register, retained next to spectators `v`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Bank Circuit TerminalChain

/-! ## Monomials -/

/-- A monomial address `(bank index, position)`, banks 0-indexed. -/
abbrev Mono := ℕ × ℕ

section Monomials

variable (c : ActiveChain)

/-- Bank `i` (the paper's `D_{i+1}`), empty out of range. -/
def bankAt (i : ℕ) : Poly c.Name := c.banks.getD i []

/-- The monomial at address `m`, empty out of range. -/
def termAt (m : Mono) : List c.Name := (bankAt c m.1).getD m.2 []

/-- The addresses of the non-constant monomials of bank `i`, in order. -/
def monos (i : ℕ) : List Mono :=
  ((List.range (bankAt c i).length).map (i, ·)).filter (fun m => termAt c m ≠ [])

/-- Bank `i` reads wire `a`. -/
def uses (i : ℕ) (a : c.Name) : Bool := (bankAt c i).any (·.contains a)

/-- The number of pairs `⌈m/2⌉` of one merge pass. -/
def nPairs : ℕ := (c.banks.length + 1) / 2

/-- The address of an occurrence-graph site. -/
def siteMono (v : OccurrenceGraph.Site c.banks) : Mono := (v.1.val, v.2.val)

variable {c}

theorem bankAt_eq_getElem (i : ℕ) (hi : i < c.banks.length) : bankAt c i = c.banks[i] := by
  simp [bankAt, List.getD_eq_getElem?_getD, hi]

theorem bankAt_of_le (i : ℕ) (hi : c.banks.length ≤ i) : bankAt c i = [] := by
  simp [bankAt, List.getD_eq_getElem?_getD, hi]

theorem bankAt_of_getElem? {i : ℕ} {p : Poly c.Name} (h : c.banks[i]? = some p) :
    bankAt c i = p := by
  simp [bankAt, List.getD_eq_getElem?_getD, h]

theorem getElem?_of_mem_bankAt {i : ℕ} {t : List c.Name} (ht : t ∈ bankAt c i) :
    c.banks[i]? = some (bankAt c i) := by
  by_cases hi : i < c.banks.length
  · rw [bankAt_eq_getElem i hi]; simp [hi]
  · rw [bankAt_of_le i (by omega)] at ht; simp at ht

theorem bankAt_mem {i : ℕ} {t : List c.Name} (ht : t ∈ bankAt c i) : bankAt c i ∈ c.banks :=
  List.mem_of_getElem? (getElem?_of_mem_bankAt ht)

theorem lt_of_mem_bankAt {i : ℕ} {t : List c.Name} (ht : t ∈ bankAt c i) : i < c.banks.length := by
  by_contra hi
  rw [bankAt_of_le i (by omega)] at ht
  simp at ht

theorem uses_iff (i : ℕ) (a : c.Name) : uses c i a = true ↔ ∃ t ∈ bankAt c i, a ∈ t := by
  simp [uses, List.any_eq_true]

theorem mem_wires_of_uses {i : ℕ} {a : c.Name} (h : uses c i a = true) : a ∈ c.wires := by
  obtain ⟨t, ht, ha⟩ := (uses_iff i a).mp h
  exact c.mem_wires (bankAt_mem ht) ht ha

theorem lt_of_uses {i : ℕ} {a : c.Name} (h : uses c i a = true) : i < c.banks.length := by
  obtain ⟨t, ht, _⟩ := (uses_iff i a).mp h
  exact lt_of_mem_bankAt ht

/-- Every wire of the register is read by some bank. -/
theorem exists_uses {a : c.Name} (ha : a ∈ c.wires) : ∃ i, uses c i a = true := by
  obtain ⟨p, hp, hpa⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
  obtain ⟨t, ht, hat⟩ := List.mem_flatten.mp hpa
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ⟨i, (uses_iff i a).mpr ⟨t, by rwa [bankAt_eq_getElem i hi], hat⟩⟩

theorem mem_monos (i : ℕ) (m : Mono) :
    m ∈ monos c i ↔ m.1 = i ∧ m.2 < (bankAt c i).length ∧ termAt c m ≠ [] := by
  obtain ⟨m1, m2⟩ := m
  simp only [monos, List.mem_filter, List.mem_map, List.mem_range, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl, rfl⟩, h⟩; exact ⟨rfl, hk, h⟩
  · rintro ⟨rfl, hk, h⟩; exact ⟨⟨m2, hk, rfl, rfl⟩, h⟩

theorem length_monos_le (i : ℕ) : (monos c i).length ≤ (bankAt c i).length := by
  unfold monos
  exact (List.length_filter_le _ _).trans (by simp)

theorem termAt_siteMono (v : OccurrenceGraph.Site c.banks) :
    termAt c (siteMono c v) = OccurrenceGraph.term c.banks v := by
  simp [termAt, siteMono, OccurrenceGraph.term, bankAt_eq_getElem _ v.1.isLt]

theorem siteMono_injective : Function.Injective (siteMono c) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  simp only [siteMono, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hij : i = j := Fin.ext h1
  subst hij
  have hkl : k = l := Fin.ext h2
  subst hkl
  rfl

/-- The monomial count `L` (`def:hd-chain` (iii)) is the number of sites. -/
theorem card_site : Fintype.card (OccurrenceGraph.Site c.banks) = c.sites :=
  OccurrenceGraph.sites c.banks

theorem termAt_mem {m : Mono} (hm : m.2 < (bankAt c m.1).length) : termAt c m ∈ bankAt c m.1 := by
  simp [termAt, List.getD_eq_getElem?_getD, hm]

/-- Without constant monomials, `monos c i` lists every position of bank `i`. -/
theorem length_monos (hn : ∀ p ∈ c.banks, ∀ t ∈ p, t ≠ []) (i : ℕ) :
    (monos c i).length = (bankAt c i).length := by
  unfold monos
  rw [List.filter_eq_self.mpr]
  · simp
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have hk' : k < (bankAt c i).length := List.mem_range.mp hk
    have ht := termAt_mem (c := c) (m := (i, k)) hk'
    exact decide_eq_true (hn _ (bankAt_mem ht) _ ht)

theorem nPairs_add_one : nPairs c + 1 = pairCount c.banks.length := rfl

end Monomials

/-! ## `def:hd-chain` as a predicate -/

/-- `def:hd-chain` (iv) together with the disjointness of `Y_1, …, Y_m`:
each wire is cut at most once (`unique`), only at `1 ≤ i ≤ m` (`inRange`), and
bank `j` only reads wires of `Y_ro`, `Y_j` and `Y_{j+1}` (`local'`, 0-indexed
banks). -/
structure IsHD (c : ActiveChain) : Prop where
  unique : ∀ a i j, c.cut i a → c.cut j a → i = j
  inRange : ∀ a i, c.cut i a → 1 ≤ i ∧ i ≤ c.banks.length
  local' : CutLocal c.banks c.cut

/-- `def:hd-chain` (ii): every gate has degree at most `d`. -/
def DegreeLE (c : ActiveChain) (d : ℕ) : Prop := ∀ p ∈ c.banks, degreeLE p d

/-- No constant monomials (each `C_kZ` has `k ≥ 1`). -/
def NonConst (c : ActiveChain) : Prop := ∀ p ∈ c.banks, ∀ t ∈ p, t ≠ []

/-- `Y_ro = ∅`: every wire of the register is cut somewhere. -/
def NoReadOnly (c : ActiveChain) : Prop := ∀ a : c.Register, ∃ i, c.cut i a.1 = true

/-- The paper's incidence `def:hd-chain` (v), per direction: every monomial of
bank `j` shares a wire of the Hadamard layer before it with at most `a`
monomials of bank `j−1`, and a wire of the layer after it with at most `a`
monomials of bank `j+1`. -/
def IncidenceLE (c : ActiveChain) (a : ℕ) : Prop :=
  ∀ u : OccurrenceGraph.Site c.banks,
    (Finset.univ.filter fun v => OccurrenceGraph.forward c.banks c.cut v u).card ≤ a ∧
    (Finset.univ.filter fun v => OccurrenceGraph.forward c.banks c.cut u v).card ≤ a

/-- The incidence tracked through the passes: the occurrence-graph degree plus
one (`= Paper.incidence`, both directions; padded so that it is `≥ 1`). -/
noncomputable def incidence (c : ActiveChain) : ℕ :=
  (OccurrenceGraph.graph c.banks c.cut).degree + 1

/-- The model the merge passes act on: the chain's steps on its register,
retained next to spectators `w`. -/
noncomputable abbrev activeOf (d : ActiveChain) (w : Paper.Composition.Register) :
    Paper.Composition.Active :=
  Paper.Composition.banks ((Paper.Composition.terminalRegister d).sum w)
    (d.steps.map (Paper.Composition.retain w))

section Incidence

variable {c : ActiveChain}

theorem one_le_incidence (c : ActiveChain) : 1 ≤ incidence c := Nat.le_add_left 1 _

/-- The paper's per-direction incidence bounds the two-sided degree. -/
theorem degree_le_of_incidenceLE {a : ℕ} (h : IncidenceLE c a) :
    (OccurrenceGraph.graph c.banks c.cut).degree ≤ 2 * a := by
  apply Finset.sup_le
  intro u _
  have sub : (OccurrenceGraph.graph c.banks c.cut).neighbors u ⊆
      (Finset.univ.filter fun v => OccurrenceGraph.forward c.banks c.cut u v) ∪
        (Finset.univ.filter fun v => OccurrenceGraph.forward c.banks c.cut v u) := by
    intro v hv
    rcases (OccurrenceGraph.adjacent c.banks c.cut u v).mp hv with h | h
    · exact Finset.mem_union_left _ (by simpa using h)
    · exact Finset.mem_union_right _ (by simpa using h)
  calc ((OccurrenceGraph.graph c.banks c.cut).neighbors u).card
      ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ a + a := Nat.add_le_add (h u).2 (h u).1
    _ = 2 * a := by ring

theorem incidence_le_of_incidenceLE {a : ℕ} (h : IncidenceLE c a) : incidence c ≤ 2 * a + 1 :=
  Nat.add_le_add_right (degree_le_of_incidenceLE h) 1

/-- The two-sided degree is a per-direction incidence bound. -/
theorem incidenceLE_degree (c : ActiveChain) :
    IncidenceLE c (OccurrenceGraph.graph c.banks c.cut).degree := by
  intro u
  constructor
  · refine le_trans (Finset.card_le_card ?_) ((OccurrenceGraph.graph c.banks c.cut).degree_bound u)
    intro v hv
    exact (OccurrenceGraph.adjacent c.banks c.cut u v).mpr (Or.inr (by simpa using hv))
  · refine le_trans (Finset.card_le_card ?_) ((OccurrenceGraph.graph c.banks c.cut).degree_bound u)
    intro v hv
    exact (OccurrenceGraph.adjacent c.banks c.cut u v).mpr (Or.inl (by simpa using hv))

theorem incidenceLE_incidence (c : ActiveChain) : IncidenceLE c (incidence c) := by
  intro u
  have := incidenceLE_degree c u
  exact ⟨this.1.trans (Nat.le_succ _), this.2.trans (Nat.le_succ _)⟩

theorem IncidenceLE.mono {a b : ℕ} (h : IncidenceLE c a) (hab : a ≤ b) : IncidenceLE c b :=
  fun u => ⟨(h u).1.trans hab, (h u).2.trans hab⟩

/-- The old stage of `lem:count` (with self-loops) has degree at most `incidence`. -/
theorem localDegree_le_incidence (c : ActiveChain) :
    (OccurrenceGraph.localEdges (OccurrenceGraph.graph c.banks c.cut)).degree ≤ incidence c :=
  OccurrenceGraph.local_degree _

end Incidence

/-! ## Consequences of `IsHD` -/

section IsHD

variable {c : ActiveChain}

theorem DegreeLE.mono {d e : ℕ} (h : DegreeLE c d) (hde : d ≤ e) : DegreeLE c e :=
  fun p hp => degree_mono (h p hp) hde

/-- A literal of bank `i` that is cut is cut right before or right after it. -/
theorem IsHD.cut_of_mem (h : IsHD c) {i : ℕ} {t : List c.Name} (ht : t ∈ bankAt c i)
    {a : c.Name} (ha : a ∈ t) {b : ℕ} (hb : c.cut b a = true) : b = i ∨ b = i + 1 :=
  h.local' i _ (getElem?_of_mem_bankAt ht) t ht a ha b hb

theorem IsHD.cut_of_uses (h : IsHD c) {i : ℕ} {a : c.Name} (hu : uses c i a = true)
    {b : ℕ} (hb : c.cut b a = true) : b = i ∨ b = i + 1 := by
  obtain ⟨t, ht, ha⟩ := (uses_iff i a).mp hu
  exact h.cut_of_mem ht ha hb

/-- `term_side`: under `Y_ro = ∅`, every literal of bank `i` lies in `Y_i` or
`Y_{i+1}` (0-indexed banks). -/
theorem IsHD.literal_cut (h : IsHD c) (hro : NoReadOnly c) {i : ℕ} {t : List c.Name}
    (ht : t ∈ bankAt c i) {a : c.Name} (ha : a ∈ t) : c.cut i a = true ∨ c.cut (i + 1) a = true := by
  obtain ⟨b, hb⟩ := hro ⟨a, c.mem_wires (bankAt_mem ht) ht ha⟩
  rcases h.cut_of_mem ht ha hb with rfl | rfl
  · exact Or.inl hb
  · exact Or.inr hb

/-- `term_side` for the two banks of pair `J`. -/
theorem IsHD.term_side (h : IsHD c) (hro : NoReadOnly c) (J : ℕ) :
    (∀ t ∈ bankAt c (2 * J), ∀ a ∈ t, c.cut (2 * J) a = true ∨ c.cut (2 * J + 1) a = true) ∧
    (∀ t ∈ bankAt c (2 * J + 1), ∀ a ∈ t,
      c.cut (2 * J + 1) a = true ∨ c.cut (2 * J + 2) a = true) :=
  ⟨fun _ ht _ ha => h.literal_cut hro ht ha, fun _ ht _ ha => h.literal_cut hro ht ha⟩

/-- A wire cut at `b` is read by bank `b-1` or bank `b`. -/
theorem IsHD.uses_of_cut (h : IsHD c) {a : c.Name} (ha : a ∈ c.wires) {b : ℕ}
    (hb : c.cut b a = true) : (b ≠ 0 ∧ uses c (b - 1) a = true) ∨ uses c b a = true := by
  obtain ⟨i, hi⟩ := exists_uses ha
  rcases h.cut_of_uses hi hb with rfl | rfl
  · exact Or.inr hi
  · exact Or.inl ⟨by omega, by simpa using hi⟩

/-- The wire cut at the last boundary `m` is read by the last bank. -/
theorem IsHD.uses_last (h : IsHD c) {a : c.Name} (ha : a ∈ c.wires)
    (hb : c.cut c.banks.length a = true) : uses c (c.banks.length - 1) a = true := by
  rcases h.uses_of_cut ha hb with ⟨_, hu⟩ | hu
  · exact hu
  · exact absurd (lt_of_uses hu) (lt_irrefl _)

end IsHD

/-! ## Pairs, sides and routing (`sec:full-merge`) -/

/-- The three registers of a pair: `Y0 = Y_{2J}`, `Y1 = Y_{2J+1}`, `Y2 = Y_{2J+2}`. -/
inductive Side | y0 | y1 | y2
  deriving DecidableEq, Repr

instance : Fintype Side := ⟨{.y0, .y1, .y2}, fun i => by cases i <;> simp⟩

/-- The four-case rule for `a ∈ Y_{2J+2}` between pair `J` and pair `J+1`;
the fourth (idle) case is exactly `a ∉ c.wires`. -/
inductive Route | both | leftOnly | rightOnly
  deriving DecidableEq, Repr

instance : Fintype Route := ⟨{.both, .leftOnly, .rightOnly}, fun i => by cases i <;> simp⟩

section Routing

variable (c : ActiveChain)

/-- Route of `a ∈ Y_{2J+2}` between pair `J` (bank `2J+1`) and pair `J+1`
(bank `2J+2`). -/
def route (J : ℕ) (a : c.Name) : Route :=
  match uses c (2 * J + 1) a, uses c (2 * J + 2) a with
  | true, true => .both
  | true, false => .leftOnly
  | _, _ => .rightOnly

/-- The register wires of pair `J`: `Y0 ∪ Y1 ∪ Y2`. -/
abbrev pairY (J : ℕ) :=
  {a : c.Register // c.cut (2 * J) a.1 = true ∨ c.cut (2 * J + 1) a.1 = true ∨
    c.cut (2 * J + 2) a.1 = true}

/-- The side of a wire of pair `J`. -/
def sideOf (J : ℕ) (a : pairY c J) : Side :=
  if c.cut (2 * J) a.1.1 then .y0 else if c.cut (2 * J + 1) a.1.1 then .y1 else .y2

/-- A `Y0` wire of pair `J ≥ 1` read on both sides of `H_{Y_{2J}}` (route
`both` from pair `J−1`); `rightOnly` wires arrive with zero frame. -/
def isTwoSided (J : ℕ) (a : c.Name) : Bool :=
  decide (J ≠ 0) && c.cut (2 * J) a && uses c (2 * J - 1) a && uses c (2 * J) a

/-- The ownership rule: the data wire of `a ∈ Y_{2J+1}` belongs to pair `J`;
that of `a ∈ Y_{2J}` belongs to pair `J−1` if bank `2J−1` reads it, else to
pair `J`. -/
def ownedBy (J : ℕ) (a : c.Name) : Bool :=
  c.cut (2 * J + 1) a || (c.cut (2 * J + 2) a && uses c (2 * J + 1) a) ||
    (c.cut (2 * J) a && !(decide (J ≠ 0) && uses c (2 * J - 1) a))

variable {c}

theorem route_both_iff (J : ℕ) (a : c.Name) :
    route c J a = .both ↔ uses c (2 * J + 1) a = true ∧ uses c (2 * J + 2) a = true := by
  unfold route
  cases uses c (2 * J + 1) a <;> cases uses c (2 * J + 2) a <;> simp

theorem route_leftOnly_iff (J : ℕ) (a : c.Name) :
    route c J a = .leftOnly ↔ uses c (2 * J + 1) a = true ∧ uses c (2 * J + 2) a = false := by
  unfold route
  cases uses c (2 * J + 1) a <;> cases uses c (2 * J + 2) a <;> simp

theorem route_rightOnly_iff (J : ℕ) (a : c.Name) :
    route c J a = .rightOnly ↔ uses c (2 * J + 1) a = false := by
  unfold route
  cases uses c (2 * J + 1) a <;> cases uses c (2 * J + 2) a <;> simp

/-- `route_cases`: a register wire of `Y_{2J+2}` is read by bank `2J+1` or bank
`2J+2`; in particular a `rightOnly` wire is read by bank `2J+2`. -/
theorem route_cases (h : IsHD c) {J : ℕ} {a : c.Name} (ha : a ∈ c.wires)
    (hb : c.cut (2 * J + 2) a = true) : uses c (2 * J + 1) a = true ∨ uses c (2 * J + 2) a = true := by
  rcases h.uses_of_cut ha hb with ⟨_, hu⟩ | hu
  · exact Or.inl (by simpa using hu)
  · exact Or.inr hu

theorem route_rightOnly_uses (h : IsHD c) {J : ℕ} {a : c.Name} (ha : a ∈ c.wires)
    (hb : c.cut (2 * J + 2) a = true) (hr : route c J a = .rightOnly) :
    uses c (2 * J + 2) a = true := by
  rcases route_cases h ha hb with hu | hu
  · rw [(route_rightOnly_iff J a).mp hr] at hu; exact absurd hu (by simp)
  · exact hu

/-- A `Y0` wire of pair `J+1` is a `Y2` wire of pair `J`. -/
theorem cut_y0_succ (J : ℕ) (a : c.Name) : c.cut (2 * (J + 1)) a = c.cut (2 * J + 2) a := by
  congr 1

theorem isTwoSided_iff (J : ℕ) (a : c.Name) :
    isTwoSided c (J + 1) a = true ↔ c.cut (2 * J + 2) a = true ∧ route c J a = .both := by
  rw [route_both_iff]
  simp only [isTwoSided, Bool.and_eq_true, decide_eq_true_eq]
  have e1 : 2 * (J + 1) - 1 = 2 * J + 1 := by omega
  have e2 : 2 * (J + 1) = 2 * J + 2 := by omega
  rw [e1, e2]
  tauto

/-- `pair_cover`: under `IsHD` and `Y_ro = ∅`, every register wire lies in
`Y1 ∪ Y2` of exactly one pair `J < nPairs c`. (Its `Y0` membership in pair
`J+1` is the same cut, `cut_y0_succ`.) -/
theorem pair_cover (h : IsHD c) (hro : NoReadOnly c) (a : c.Register) :
    ∃! J, J < nPairs c ∧ (c.cut (2 * J + 1) a.1 = true ∨ c.cut (2 * J + 2) a.1 = true) := by
  obtain ⟨b, hb⟩ := hro a
  obtain ⟨h1, h2⟩ := h.inRange a.1 b hb
  refine ⟨(b - 1) / 2, ⟨?_, ?_⟩, ?_⟩
  · unfold nPairs; omega
  · rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      have : 2 * ((b - 1) / 2) + 2 = b := by omega
      rw [this]; exact hb
    · left
      have : 2 * ((b - 1) / 2) + 1 = b := by omega
      rw [this]; exact hb
  · rintro J ⟨_, hJ | hJ⟩
    · have := h.unique a.1 _ _ hJ hb; omega
    · have := h.unique a.1 _ _ hJ hb; omega

/-- The ownership rule assigns every register wire to exactly one pair
`J < nPairs c`. -/
theorem owner_unique (h : IsHD c) (hro : NoReadOnly c) (a : c.Register) :
    ∃! J, J < nPairs c ∧ ownedBy c J a.1 = true := by
  obtain ⟨b, hb⟩ := hro a
  obtain ⟨h1, h2⟩ := h.inRange a.1 b hb
  have key : ∀ J, ownedBy c J a.1 = true → J =
      if b % 2 = 1 then (b - 1) / 2 else if uses c (b - 1) a.1 then b / 2 - 1 else b / 2 := by
    intro J hJ
    simp only [ownedBy, Bool.or_eq_true, Bool.and_eq_true] at hJ
    rcases hJ with (hc | ⟨hc, hu⟩) | ⟨hc, hn⟩
    · have := h.unique _ _ _ hb hc; subst this
      rw [ite_eq_left (by omega)]; omega
    · have := h.unique _ _ _ hb hc; subst this
      have e : 2 * J + 2 - 1 = 2 * J + 1 := by omega
      rw [ite_eq_right (by omega), e, ite_eq_left hu]; omega
    · have := h.unique _ _ _ hb hc; subst this
      have hJ0 : J ≠ 0 := by omega
      have hu : uses c (2 * J - 1) a.1 = false := by simpa [hJ0] using hn
      rw [ite_eq_right (by omega), hu]; simp
  refine ⟨if b % 2 = 1 then (b - 1) / 2 else if uses c (b - 1) a.1 then b / 2 - 1 else b / 2,
    ⟨?_, ?_⟩, fun J hJ => key J hJ.2⟩
  · unfold nPairs
    split_ifs with ho hu
    · omega
    · omega
    · have hne : b ≠ c.banks.length := by
        rintro rfl
        exact absurd (h.uses_last a.2 hb) (by simp [hu])
      omega
  · split_ifs with ho hu
    · have e : 2 * ((b - 1) / 2) + 1 = b := by omega
      simp [ownedBy, e, hb]
    · have e : 2 * (b / 2 - 1) + 2 = b := by omega
      have e' : 2 * (b / 2 - 1) + 1 = b - 1 := by omega
      simp [ownedBy, e, e', hb, hu]
    · have e : 2 * (b / 2) = b := by omega
      simp [ownedBy, e, hb, hu]

end Routing

/-! ## Bundled chains -/

/-- An adjacent-block Hadamard–diagonal chain (`def:hd-chain`) with its gate
degree bound `k_max = degree` and no constant monomials. -/
structure HDChain where
  chain : ActiveChain
  unique : ∀ a i j, chain.cut i a → chain.cut j a → i = j
  inRange : ∀ a i, chain.cut i a → 1 ≤ i ∧ i ≤ chain.banks.length
  adjacent : CutLocal chain.banks chain.cut
  degree : ℕ
  arity : ∀ p ∈ chain.banks, degreeLE p degree
  nonconst : ∀ p ∈ chain.banks, ∀ t ∈ p, t ≠ []

namespace HDChain

variable (c : HDChain)

theorem isHD : IsHD c.chain := ⟨c.unique, c.inRange, c.adjacent⟩

theorem degreeLE : DegreeLE c.chain c.degree := c.arity

theorem nonConst : NonConst c.chain := c.nonconst

/-- Bundle a chain satisfying `IsHD` with a degree bound. -/
def ofIsHD (d : ActiveChain) (h : IsHD d) (k : ℕ) (hk : DegreeLE d k) (hn : NonConst d) :
    HDChain := ⟨d, h.unique, h.inRange, h.local', k, hk, hn⟩

@[simp] theorem ofIsHD_chain (d : ActiveChain) (h : IsHD d) (k : ℕ) (hk : DegreeLE d k)
    (hn : NonConst d) : (ofIsHD d h k hk hn).chain = d := rfl

@[simp] theorem ofIsHD_degree (d : ActiveChain) (h : IsHD d) (k : ℕ) (hk : DegreeLE d k)
    (hn : NonConst d) : (ofIsHD d h k hk hn).degree = k := rfl

/-- `a` is a read-only wire (`Y_ro`). -/
def ReadOnly (a : c.chain.Name) : Prop := ∀ i, c.chain.cut i a = false

/-- `Y_ro = ∅`. -/
def NoReadOnly : Prop := ∀ a ∈ c.chain.wires, ¬ c.ReadOnly a

theorem noReadOnly_iff : c.NoReadOnly ↔ Manuscript.NoReadOnly c.chain := by
  unfold NoReadOnly Manuscript.NoReadOnly ReadOnly
  constructor
  · intro h a
    have := h a.1 a.2
    push Not at this
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simpa using hi⟩
  · intro h a ha hro
    obtain ⟨i, hi⟩ := h ⟨a, ha⟩
    rw [hro i] at hi
    exact Bool.false_ne_true hi

/-- The number of pairs `⌈m/2⌉`. -/
def pairs : ℕ := nPairs c.chain

/-- Bank `i` reads `a`. -/
def usedBy (i : ℕ) (a : c.chain.Name) : Bool := uses c.chain i a

theorem usedBy_eq (i : ℕ) (a : c.chain.Name) :
    c.usedBy i a = match c.chain.banks[i]? with
      | some p => p.any (fun t => t.contains a)
      | none => false := by
  unfold usedBy uses bankAt
  cases h : c.chain.banks[i]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- The terminal-chain bound of `certified_retained_banks`. -/
theorem bounded (hm : c.chain.banks.length ≤ 4) (hk : c.degree ≤ 12) : c.chain.Bounded :=
  ⟨hm, fun p hp => degree_mono (c.arity p hp) hk⟩

theorem register_card : Fintype.card c.chain.Register ≤ c.degree * c.chain.sites :=
  c.chain.register_by_arity c.degree c.arity

end HDChain

end DepthReduction.Manuscript
