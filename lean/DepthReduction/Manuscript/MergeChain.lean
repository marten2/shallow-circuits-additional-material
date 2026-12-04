module

public import DepthReduction.Manuscript.PairPrograms

/-! # The merged chain of one merge pass

The chain `𝓑_new` produced by one merge pass of the manuscript
(arXiv v1, counting.tex, `sec:full-merge` (four-case
boundary routing, retired-wire ledger), `lem:general-merge`(b),
`lem:count` (register partition and destination-specific copies),
`lem:pass-compose`(b))
The pass itself (`Paper.Composition.Pass`) is built in `Manuscript.MergePass`
and counted in `Manuscript.MergeCount`.

Throughout, `c : ActiveChain` is the old chain, with banks `0, …, m-1`
(bank `i` is the paper's `D_{i+1}`) and `n = nPairs c = ⌈m/2⌉` pairs. Pair `J`
consists of banks `2J, 2J+1` with registers `Y_0 = cut (2J)`,
`Y_1 = cut (2J+1)`, `Y_2 = cut (2J+2)` (0-indexed pairs: pair `J` is the
paper's pair `J+1`).

## 9.1 Pair extraction (`pairData`)

* The wires of pair `J` (`ActiveY c J`, `inPair`) are the register wires of
  `Y_0 ∪ Y_1 ∪ Y_2` that the pair actually reads (idle wires omitted, as
  `lem:general-merge` assumes): `Y_0` wires read by bank `2J`, all of `Y_1`,
  and `Y_2` wires read by bank `2J+1`.
* `D_1` and `D_2` are the old banks `2J`, `2J+1` read on these wires
  (`pairData_D1`, `pairData_D2`: under `IsHD` and `Y_ro = ∅` no literal is
  dropped). A padded last pair has `D_2 = []`.
* The incoming frame of pair `J+1` (four-case rule, case (1)): on a
  two-sided wire `a ∈ Y_{2J+2}` (read by banks `2J+1` and `2J+2`),
  `a_in = β_2^{(J)} ⊕ m_2^{(W_2, J)}` and `c_in = α_2^{(J)}`, polynomials in
  the wires `Prev = PairWire (pairData c J)` of pair `J`; zero on every other
  wire. `pairData` is defined by structural recursion through `prevPack`,
  so that `(pairData c (J+1)).Prev` is `PairWire (pairData c J)` by `rfl`,
  and `Y`, `side`, `D1`, `D2` of `pairData c J` unfold for every `J`.

## Four-case boundary routing (`sec:full-merge`)

A wire `a ∈ Y_{2J+2}` between pair `J` and pair `J+1`:
(1) `both`: it is the `Y_2` wire of pair `J` and the two-sided `Y_0` wire of
pair `J+1`, whose measured data wire is pair `J`'s output `W_2^{(J)}(a)`
(`dataPos`, `isTwoSided`); (2) `leftOnly`: it is a retiring `Y_2` wire of
pair `J` (`retActive ….w2X`); (3) `rightOnly`: it is not a wire of pair
`J`, and pair `J+1` measures the original wire after `H_a` in `C_in`, with
zero incoming frame; (4) idle: not a register wire at all. See
`route_both_pair`, `route_leftOnly_pair`, `route_rightOnly_pair`.

## 9.2 Pass resources and names

* `PairRes c`: the fresh wires of every pair (all `PairWire`s but the
  measured inputs).
* `Receiver c`: who reads a record wire of pair `J` in merged block `J+1`
  (`lem:count`, "each receiver being an adjacent old edge, host, or terminal
  write"): an old edge `(M_1^{(J)}, M_2^{(J)})` or `(M_2^{(J)}, M_1^{(J+1)})`,
  a host `M_2^{(J)}` (native inner catalysts), the label write of a two-sided
  wire of pair `J+1`, one retired-frame target (`m_2` frames), or one
  (retired-frame target, sending `M_1`) pair (`m_1` frames, `Receiver.retM`).
* `Copy c`: the destination-specific copies (`lem:count`, invariant (a)): a
  record wire with `p` receivers is carried by `max 1 p` wires, the head (the
  wire itself) for the first receiver and one `Copy` per further receiver.
  The receivers of a wire are **exactly** those reading it in the merged
  banks (`receivers`, computed from the symbolic banks).
* `RetT c`: the terminal targets `t^{ret}` of the retired-frame writers.
* `PassScratch c`: the private scratch of the compiled preparations
  (`PairPrograms`).
* `Res c = PairRes c ⊕ Copy c ⊕ RetT c ⊕ PassScratch c` is the fresh register
  `R` of the pass, and the new chain lives on `Pos c = c.Register ⊕ Res c`.

## 9.3 Banks and cuts

The merged banks are first built over symbolic names `Sym c` (an old wire, a
pair wire read as itself, a record wire before its readout read as the
parity of all its copies, a record wire after its readout read through the
copy of one receiver, a terminal target), then mapped to `Pos c` by `toPos`.
Merged block `J` (`symBank`) is `D_combined^{(J)}` (`dCombSym`: the `κ_1`
label switches `v · G`, the inner label switches, the label write
`v_0 · t_lab`) followed, for `J ≥ 1`, by the retired-frame writer
`(-1)^{f^{ret}_{J-1} · t^{ret}_{J-1}}` of pair `J-1` (`retWriter`); one final
write-only block holds the retired-frame writer of the last pair
(`lem:count`). The cut `Y'_{J+1}` after merged block `J` is `H_read^{(J)}`:
`κ_1, κ_2, κ_in, W_1^{pre}, W_lab` of pair `J` with all their copies, and the
terminal targets `t^{ret}_{J-1}`; the raw Bell bits (`data`, `port`) and old
wires are never cut (`Y'_ro`).

Reading conventions:
* inside `D_combined^{(J)}` (before `H_read^{(J)}`), a copied wire of pair `J`
  (`κ_1` in `G`, `W_lab` in the label write) is read as the parity of all
  its copies (`Sym.all`), as the encoder `E_p` dictates;
* in block `J+1`, a record wire of pair `J` read by `m_2^{(J)}` is read
  through the copy of: the edge `(M_2^{(J)}, M_1^{(J+1)})` (label switches of
  `M_1^{(J+1)}`), the label write of the wire, or the retired-frame target;
  a `κ_1` coordinate or a `W_lab` wire read by an inner singlet parity of
  `κ_in(M_2^{(J)})` through the copy of the edge `(M_1^{(J)}, M_2^{(J)})` of
  that inner factor, a `W_1^{pre}` wire through the copy of its host
  `M_2^{(J)}`; a record wire read by the summand `m_T(M_1)` of `m_1^{(J)}`
  (retired `W_0` and `W_1^{post}` frames) through the copy of the receiver
  (retired-frame target, sending `M_1`) (`Receiver.retM`, `m1AtRM`;
  `lem:count`: one receiver per terminal target and sending monomial);
* `κ_in`, the raw Bell bits and the terminal targets have no copies;
* `C_out` reads the head wire (no extra copy).

## Main results

* `merge_length`: `m' = ⌈m/2⌉ + 1` (`pairCount`);
* `merge_degree`: `k'_max ≤ 10`;
* `merge_IsHD`: the merged chain satisfies `def:hd-chain`(iv) (disjoint cuts
  in range, adjacent-block locality); none of these needs a hypothesis on the
  old chain;
* `pairData_WF`, `pairData_D1`, `pairData_D2`: under `IsHD` and `Y_ro = ∅`
  each pair satisfies the hypotheses of `lem:general-merge` and keeps every
  literal of its two banks;
* `eval_dCombSym`, `eval_retWriter`, `eval_mergeBank`: the bridge to
  `lem:general-merge` — when the copies of pair `J-1` agree with their heads
  (`CopiesAgree`, `Kernels.encode_agree`), merged block `J` evaluates to
  `D_combined(σ)` of `pairData c J` with `σ` the transcript of pair `J-1`,
  and the retired-frame writer to `Σ f^{ret} · t^{ret}`;
* `mem_receivers`, `copyPos_injective`, `merge_sites`: the copy structure
  and the unsimplified monomial count used by `lem:count`.

`pairData` and `mkPair` are reducible, so that `(pairData c J).Y` is
`ActiveY c J` up to reducible unfolding; `(pairData c J).Prev` unfolds only
for `J = 0` and `J = J' + 1` (`pairData_Prev_succ`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData

noncomputable section

/-! ## 9.1 Pair extraction -/

section Extraction

variable (c : ActiveChain)

/-- Pair `J` reads the wire `a`: `a ∈ Y_0` read by bank `2J`, `a ∈ Y_1`, or
`a ∈ Y_2` read by bank `2J+1` (idle wires omitted). -/
def inPair (J : ℕ) (a : c.Name) : Bool :=
  (c.cut (2 * J) a && uses c (2 * J) a) || c.cut (2 * J + 1) a ||
    (c.cut (2 * J + 2) a && uses c (2 * J + 1) a)

/-- The wires `Y = Y_0 ∪ Y_1 ∪ Y_2` of pair `J` (idle wires omitted). -/
abbrev ActiveY (J : ℕ) := {a : c.Register // inPair c J a.1 = true}

/-- The register (`Y_0`, `Y_1`, `Y_2`) of a wire of pair `J`. -/
def ySide (J : ℕ) (a : ActiveY c J) : Side :=
  if c.cut (2 * J) a.1.1 then .y0 else if c.cut (2 * J + 1) a.1.1 then .y1 else .y2

/-- A literal of the old chain as a wire of pair `J`. -/
def toY (J : ℕ) (a : c.Name) : Option (ActiveY c J) :=
  if h : a ∈ c.wires then
    if h' : inPair c J a = true then some ⟨⟨a, h⟩, h'⟩ else none
  else none

/-- Old bank `i` read on the wires of pair `J`. -/
def pairBank (J i : ℕ) : Poly (ActiveY c J) := (bankAt c i).map (List.filterMap (toY c J))

/-- The incoming-frame data of pair `J`: the transcript wires of the preceding
pair and the polynomials `a_in`, `c_in`. -/
structure PrevPack (J : ℕ) where
  Prev : Type
  [fin : Fintype Prev]
  [dec : DecidableEq Prev]
  aIn : ActiveY c J → Poly Prev
  cIn : ActiveY c J → Poly Prev

attribute [instance] PrevPack.fin PrevPack.dec

/-- Pair `J` with given incoming-frame data. -/
@[reducible] def mkPair (J : ℕ) (pk : PrevPack c J) : PairData where
  Y := ActiveY c J
  side := ySide c J
  D1 := pairBank c J (2 * J)
  D2 := pairBank c J (2 * J + 1)
  Prev := pk.Prev
  aIn := pk.aIn
  cIn := pk.cIn

variable {c}

/-- A two-sided `Y_0` wire of pair `J+1` is a (`Y_2`) wire of pair `J`. -/
theorem inPair_of_twoSided {J : ℕ} {a : c.Name} (h : isTwoSided c (J + 1) a = true) :
    inPair c J a = true := by
  obtain ⟨h1, h2⟩ := (isTwoSided_iff J a).mp h
  have := (route_both_iff J a).mp h2
  simp [inPair, h1, this.1]

/-- The wire of pair `J` underlying a two-sided `Y_0` wire of pair `J+1`. -/
def prevY {J : ℕ} (a : ActiveY c (J + 1)) (h : isTwoSided c (J + 1) a.1.1 = true) :
    ActiveY c J :=
  ⟨a.1, inPair_of_twoSided h⟩

variable (c)

/-- The incoming-frame data, by recursion on the pair: none for pair `0`;
for pair `J+1`, `Prev = PairWire (pair J)` and, on a two-sided wire `a`,
`a_in = β_2^{(J)}(a) ⊕ m_2^{(W_2,J)}(a)`, `c_in = α_2^{(J)}(a)`
(`sec:full-merge`, four-case rule (1); the `X`/`Z` exchange is `H_{Y_{2J+2}}`). -/
def prevPack : (J : ℕ) → PrevPack c J
  | 0 => ⟨Empty, fun _ => [], fun _ => []⟩
  | J + 1 =>
    { Prev := PairWire (mkPair c J (prevPack J))
      aIn := fun a => if h : isTwoSided c (J + 1) a.1.1 = true then
        lit (PairWire.data (P := mkPair c J (prevPack J)) (prevY a h)) ++
          (mkPair c J (prevPack J)).m2At (prevY a h) else []
      cIn := fun a => if h : isTwoSided c (J + 1) a.1.1 = true then
        lit (PairWire.port (P := mkPair c J (prevPack J)) (prevY a h)) else [] }

/-- **Pair `J`** of the pass (`lem:general-merge` applied to banks `2J`,
`2J+1`). -/
@[reducible] def pairData (J : ℕ) : PairData := mkPair c J (prevPack c J)

theorem pairData_Y (J : ℕ) : (pairData c J).Y = ActiveY c J := rfl

theorem pairData_side (J : ℕ) : (pairData c J).side = ySide c J := rfl

theorem pairData_D1_def (J : ℕ) : (pairData c J).D1 = pairBank c J (2 * J) := rfl

theorem pairData_D2_def (J : ℕ) : (pairData c J).D2 = pairBank c J (2 * J + 1) := rfl

theorem pairData_Prev_zero : (pairData c 0).Prev = Empty := rfl

theorem pairData_Prev_succ (J : ℕ) : (pairData c (J + 1)).Prev = PairWire (pairData c J) := rfl

theorem pairData_aIn_succ (J : ℕ) (a : (pairData c (J + 1)).Y) :
    (pairData c (J + 1)).aIn a = if h : isTwoSided c (J + 1) a.1.1 = true then
      lit (PairWire.data (P := pairData c J) (prevY a h)) ++ (pairData c J).m2At (prevY a h)
      else [] := rfl

theorem pairData_cIn_succ (J : ℕ) (a : (pairData c (J + 1)).Y) :
    (pairData c (J + 1)).cIn a = if h : isTwoSided c (J + 1) a.1.1 = true then
      lit (PairWire.port (P := pairData c J) (prevY a h)) else [] := rfl

variable {c}

theorem toY_of_inPair {J : ℕ} {a : c.Name} (ha : a ∈ c.wires) (h : inPair c J a = true) :
    toY c J a = some ⟨⟨a, ha⟩, h⟩ := by
  simp [toY, ha, h]

theorem inPair_of_bank0 (h : IsHD c) (hro : NoReadOnly c) {J : ℕ} {t : List c.Name}
    (ht : t ∈ bankAt c (2 * J)) {a : c.Name} (ha : a ∈ t) : inPair c J a = true := by
  rcases h.literal_cut hro ht ha with hc | hc
  · have hu : uses c (2 * J) a = true := (uses_iff _ _).mpr ⟨t, ht, ha⟩
    simp [inPair, hc, hu]
  · simp [inPair, hc]

theorem inPair_of_bank1 (h : IsHD c) (hro : NoReadOnly c) {J : ℕ} {t : List c.Name}
    (ht : t ∈ bankAt c (2 * J + 1)) {a : c.Name} (ha : a ∈ t) : inPair c J a = true := by
  rcases h.literal_cut hro ht ha with hc | hc
  · simp [inPair, hc]
  · have hu : uses c (2 * J + 1) a = true := (uses_iff _ _).mpr ⟨t, ht, ha⟩
    simp [inPair, hc, hu]

theorem filterMap_toY {J : ℕ} {t : List c.Name}
    (hall : ∀ a ∈ t, a ∈ c.wires ∧ inPair c J a = true) :
    (t.filterMap (toY c J)).map (fun a => a.1.1) = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha, hp⟩ := hall a (by simp)
    rw [List.filterMap_cons, toY_of_inPair ha hp]
    simp only [List.map_cons]
    rw [ih (fun b hb => hall b (by simp [hb]))]

theorem eq_of_toY {J : ℕ} {a : c.Name} {b : ActiveY c J} (h : toY c J a = some b) :
    b.1.1 = a := by
  unfold toY at h
  split_ifs at h with h1 h2
  cases h; rfl

theorem mem_pairBank {J i : ℕ} {t : List (ActiveY c J)} (ht : t ∈ pairBank c J i)
    {a : ActiveY c J} (ha : a ∈ t) : ∃ t₀ ∈ bankAt c i, a.1.1 ∈ t₀ := by
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a₀, ha₀, hy⟩ := List.mem_filterMap.mp ha
  exact ⟨t₀, ht₀, by rw [eq_of_toY hy]; exact ha₀⟩

theorem pairBank_map (J i : ℕ) (hall : ∀ t ∈ bankAt c i, ∀ a ∈ t, inPair c J a = true) :
    (pairBank c J i).map (List.map fun a => a.1.1) = bankAt c i := by
  unfold pairBank
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (bankAt c i)]
  apply List.map_congr_left
  intro t ht
  exact filterMap_toY fun a ha => ⟨c.mem_wires (bankAt_mem ht) ht ha, hall t ht a ha⟩

/-- No literal of bank `2J` is dropped (`IsHD`, `Y_ro = ∅`). -/
theorem pairData_D1 (h : IsHD c) (hro : NoReadOnly c) (J : ℕ) :
    (pairData c J).D1.map (List.map fun a => a.1.1) = bankAt c (2 * J) :=
  pairBank_map J _ fun _ ht _ ha => inPair_of_bank0 h hro ht ha

/-- No literal of bank `2J+1` is dropped (`IsHD`, `Y_ro = ∅`). -/
theorem pairData_D2 (h : IsHD c) (hro : NoReadOnly c) (J : ℕ) :
    (pairData c J).D2.map (List.map fun a => a.1.1) = bankAt c (2 * J + 1) :=
  pairBank_map J _ fun _ ht _ ha => inPair_of_bank1 h hro ht ha

theorem ySide_y0 {J : ℕ} {a : ActiveY c J} : ySide c J a = .y0 ↔ c.cut (2 * J) a.1.1 = true := by
  unfold ySide; split_ifs <;> simp_all

theorem ySide_y1 {J : ℕ} {a : ActiveY c J} :
    ySide c J a = .y1 ↔ c.cut (2 * J) a.1.1 = false ∧ c.cut (2 * J + 1) a.1.1 = true := by
  unfold ySide; split_ifs <;> simp_all

theorem ySide_y2 {J : ℕ} {a : ActiveY c J} :
    ySide c J a = .y2 ↔ c.cut (2 * J) a.1.1 = false ∧ c.cut (2 * J + 1) a.1.1 = false := by
  unfold ySide; split_ifs <;> simp_all

/-- The hypotheses of `lem:general-merge` hold for every pair. -/
theorem pairData_WF (h : IsHD c) (hro : NoReadOnly c) (J : ℕ) : (pairData c J).WF where
  d1 t ht a ha := by
    obtain ⟨t₀, ht₀, ha₀⟩ := mem_pairBank ht ha
    intro hs
    obtain ⟨h0, h1⟩ := (ySide_y2 (c := c) (J := J) (a := a)).mp hs
    rcases h.literal_cut hro ht₀ ha₀ with hc | hc
    · rw [h0] at hc; exact absurd hc (by simp)
    · rw [h1] at hc; exact absurd hc (by simp)
  d2 t ht a ha := by
    obtain ⟨t₀, ht₀, ha₀⟩ := mem_pairBank ht ha
    intro hs
    have h0 := (ySide_y0 (c := c) (J := J) (a := a)).mp hs
    rcases h.literal_cut hro ht₀ ha₀ with hc | hc
    · have := h.unique _ _ _ h0 hc; omega
    · have := h.unique _ _ _ h0 hc; omega
  aIn_deg a := by
    cases J with
    | zero => exact degree_nil _
    | succ J =>
      rw [pairData_aIn_succ]
      split
      · exact degree_add (degree_mono (degree_lit _) (by norm_num)) ((pairData c J).m2At_deg _)
      · exact degree_nil _
  cIn_deg a := by
    cases J with
    | zero => exact degree_nil _
    | succ J =>
      rw [pairData_cIn_succ]
      split
      · exact degree_lit _
      · exact degree_nil _
  aIn_off a ha := by
    cases J with
    | zero => exact ⟨rfl, rfl⟩
    | succ J =>
      rw [pairData_aIn_succ, pairData_cIn_succ]
      have hn : isTwoSided c (J + 1) a.1.1 = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        obtain ⟨h1, _⟩ := (isTwoSided_iff J a.1.1).mp hc
        exact ha ((ySide_y0 (c := c) (J := J + 1) (a := a)).mpr (by rw [cut_y0_succ]; exact h1))
      simp only [hn, Bool.false_eq_true, ↓reduceDIte]
      exact ⟨rfl, rfl⟩

end Extraction

/-! ## Four-case boundary routing (`sec:full-merge`) -/

section Routing

variable {c : ActiveChain}

theorem two_mul_succ (J : ℕ) : 2 * (J + 1) = 2 * J + 2 := by ring

/-- Case (1), `both`: the wire is a `Y_2` wire of pair `J` and a two-sided `Y_0`
wire of pair `J+1`. -/
theorem route_both_pair {J : ℕ} {a : c.Name} (hb : c.cut (2 * J + 2) a = true)
    (hr : route c J a = .both) :
    inPair c J a = true ∧ inPair c (J + 1) a = true ∧ isTwoSided c (J + 1) a = true := by
  have hu := (route_both_iff J a).mp hr
  refine ⟨by simp [inPair, hb, hu.1], ?_, (isTwoSided_iff J a).mpr ⟨hb, hr⟩⟩
  simp [inPair, two_mul_succ, hb, hu.2]

/-- Case (2), `leftOnly`: the wire is a retiring `Y_2` wire of pair `J` and no
wire of pair `J+1`. -/
theorem route_leftOnly_pair (h : IsHD c) {J : ℕ} {a : c.Name} (hb : c.cut (2 * J + 2) a = true)
    (hr : route c J a = .leftOnly) :
    inPair c J a = true ∧ inPair c (J + 1) a = false ∧ uses c (2 * J + 2) a = false := by
  have hu := (route_leftOnly_iff J a).mp hr
  refine ⟨by simp [inPair, hb, hu.1], ?_, hu.2⟩
  have h3 : c.cut (2 * J + 2 + 1) a = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  have h4 : c.cut (2 * J + 2 + 2) a = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  simp [inPair, two_mul_succ, hu.2, h3, h4]

/-- Case (3), `rightOnly`: the (register) wire is no wire of pair `J`; it is a
one-sided `Y_0` wire of pair `J+1`, measured on the original wire after `H_a`
with zero incoming frame. -/
theorem route_rightOnly_pair (h : IsHD c) {J : ℕ} {a : c.Name} (ha : a ∈ c.wires)
    (hb : c.cut (2 * J + 2) a = true) (hr : route c J a = .rightOnly) :
    inPair c J a = false ∧ inPair c (J + 1) a = true ∧ isTwoSided c (J + 1) a = false := by
  have hu := (route_rightOnly_iff J a).mp hr
  have hu2 := route_rightOnly_uses h ha hb hr
  have h0 : c.cut (2 * J) a = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  have h1 : c.cut (2 * J + 1) a = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  refine ⟨by simp [inPair, h0, h1, hu], by simp [inPair, two_mul_succ, hb, hu2], ?_⟩
  by_contra hc; rw [Bool.not_eq_false] at hc
  have := ((isTwoSided_iff J a).mp hc).2
  rw [hr] at this; exact absurd this (by decide)

end Routing

/-! ## 9.2 Pass resources and names -/

/-- The four retired frame components written onto terminal targets
(`sec:full-merge`, retired-wire ledger): `m_1^{(W_0)}` (`Z` of `W_0`),
`m_1^{(W_1)}` (`X` of `W_1^{post}`), `m_2^{(W_1)}` (`Z` of `W_1^{post}`),
`m_2^{(W_2)}` (`X` of a retiring `W_2`, after its `H`). -/
inductive Ret | w0Z | w1X | w1Z | w2X
  deriving DecidableEq, Repr

instance : Fintype Ret := ⟨{.w0Z, .w1X, .w1Z, .w2X}, fun r => by cases r <;> simp⟩

section Names

variable (c : ActiveChain)

/-- The address of a monomial `M_1^{(J)}` of `D_1` of pair `J`. -/
def mono1 (J : ℕ) (i : (pairData c J).T1) : Mono := (2 * J, i.1.val)

/-- The address of a monomial `M_2^{(J)}` of `D_2` of pair `J`. -/
def mono2 (J : ℕ) (i : (pairData c J).T2) : Mono := (2 * J + 1, i.1.val)

/-- The fresh wires of all pairs of the pass (`PairWire`s but the measured
inputs). -/
abbrev PairRes := Σ J : Fin (nPairs c), (pairData c J).Res

/-- A receiver of a record wire of pair `J` in merged block `J+1`
(`lem:count`, register partition and copies): an adjacent old edge
(`(M_1^{(J)}, M_2^{(J)})` or `(M_2^{(J)}, M_1^{(J+1)})`), a host `M_2^{(J)}`
(native inner catalysts), the label write of a two-sided wire of pair `J+1`,
or one retired-frame target of pair `J`. -/
inductive Receiver
  | edge (m m' : Mono)
  | host (m : Mono)
  | label (J : ℕ) (a : c.Register)
  | ret (r : Ret) (J : ℕ) (a : c.Register)
  /-- The terminal write of the retired `m_1` frame `r` of the wire `a`, as
  sent by the monomial `m = M_1^{(J)}` (one receiver per (terminal target,
  sending monomial), `lem:count`, "Destination copy of `W_lab`"). -/
  | retM (r : Ret) (J : ℕ) (a : c.Register) (m : Mono)
  deriving DecidableEq

/-- The retired frame components of pair `J`: `W_0` (`Y_0` wires),
`W_1^{post}` (`Y_1` wires, both components), and retiring `W_2` (`Y_2` wires
not read by bank `2J+2`: the `leftOnly` case and the last pair). -/
def retActive (J : ℕ) (r : Ret) (a : ActiveY c J) : Bool :=
  match r with
  | .w0Z => decide (ySide c J a = .y0)
  | .w1X => decide (ySide c J a = .y1)
  | .w1Z => decide (ySide c J a = .y1)
  | .w2X => decide (ySide c J a = .y2) && !uses c (2 * J + 2) a.1.1

/-- The terminal targets `t^{ret}_J` of the retired-frame writers
(`lem:general-merge`(b), `lem:count`). -/
abbrev RetT := Σ J : Fin (nPairs c), {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}

/-- Symbolic names of the merged banks (before copies are allocated). -/
inductive Sym
  /-- An old wire (a raw Bell bit `β`, never cut). -/
  | old (a : c.Register)
  /-- A fresh wire of a pair, read as itself. -/
  | wire (w : PairRes c)
  /-- A record wire of pair `J` inside merged block `J` (before its readout):
  the parity of all its copies. -/
  | all (w : PairRes c)
  /-- A record wire of pair `J` inside merged block `J+1` (after its readout),
  read through the copy of one receiver. -/
  | recv (w : PairRes c) (d : Receiver c)
  /-- A terminal target. -/
  | ret (x : RetT c)
  deriving DecidableEq

/-- The wires of pair `J` that receive destination-specific copies
(`lem:count`): `W_1^{pre}`, `W_lab`, `κ_1`, `κ_2`. -/
def isCopied {P : PairData} : PairWire P → Bool
  | .pre _ => true
  | .lab _ => true
  | .outer1 .. => true
  | .outer2 .. => true
  | _ => false

/-- The position of a measured input wire of pair `J`: pair `J-1`'s output
`W_2^{(J-1)}(a)` on a two-sided wire (four-case rule (1)), the original wire
otherwise (cases (2), (3), and `Y_1`, `Y_2`). -/
def dataPosN : (J : ℕ) → J < nPairs c → ActiveY c J → Sym c
  | 0, _, a => .old a.1
  | J + 1, hJ, a =>
    if h : isTwoSided c (J + 1) a.1.1 = true then
      .wire ⟨⟨J, by omega⟩, ⟨PairWire.work (P := pairData c J) (prevY a h), rfl⟩⟩
    else .old a.1

/-- The position of a wire of pair `J` (measured inputs by `dataPosN`). -/
def pairPos (J : Fin (nPairs c)) (w : PairWire (pairData c J)) : Sym c :=
  Sum.elim (dataPosN c J J.2) (fun r => .wire ⟨J, r⟩) ((pairData c J).dataSplit w)

/-- A wire of pair `J` read in merged block `J+1` by receiver `d`: through
its copy if it is copied, at its position otherwise. -/
def recvOr (J : Fin (nPairs c)) (d : Receiver c) (w : PairWire (pairData c J)) : Sym c :=
  if h : w.isData = false ∧ isCopied w = true then .recv ⟨J, ⟨w, h.1⟩⟩ d else pairPos c J w

/-- A wire of pair `J` read in merged block `J` (before its readout): the
parity of all its copies if it is copied, at its position otherwise. -/
def ownSym (J : Fin (nPairs c)) (w : PairWire (pairData c J)) : Sym c :=
  if h : w.isData = false ∧ isCopied w = true then .all ⟨J, ⟨w, h.1⟩⟩ else pairPos c J w

/-- The receiver of the literals of an inner catalyst `κ_in(M_2, S, τ, b_r)`:
the edge `(M_1, M_2)` of a non-native factor (`t = 2, 3`, from `m_T` of
`κ_1(M_1)`), the host `M_2` of a native one (`t = 1`). -/
def inRecv (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) : Receiver c :=
  match (pairData c J).litOf x with
  | .pair i1 _ _ => .edge (mono1 c J i1) (mono2 c J x.1)
  | .edge i1 _ _ _ _ => .edge (mono1 c J i1) (mono2 c J x.1)
  | _ => .host (mono2 c J x.1)

end Names

/-! ## The frame polynomials of pair `J`, read in merged block `J+1` -/

section Frames

variable (c : ActiveChain) (J : Fin (nPairs c))

/-- `m_{S_in}` of an inner catalyst, its literals read through the copies of
its receiver `inRecv`. -/
def mInR (x : (pairData c J).InnerIdx) (Sin : CatalystSplitting.Subsets ((pairData c J).tOf x + 2)) :
    Poly (Sym c) :=
  rename (recvOr c J (inRecv c J x)) ((pairData c J).mIn x Sin)

/-- `posShiftPoly` with receivers. -/
def posShiftR (x : (pairData c J).InnerIdx) (n : Fin ((pairData c J).tOf x + 2)) : Poly (Sym c) :=
  sum (((Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x + 2))).filter
    fun Sin => n ∈ Sin.1).toList.map (mInR c J x))

/-- `δ_{a,τ}` with receivers. -/
def δaR (x : (pairData c J).TauIdx) : Poly (Sym c) :=
  sum ((Finset.univ : Finset (Fin ((pairData c J).hPrime x.1 x.2.1).length)).toList.map
    fun r => posShiftR c J ⟨x.1, x.2.1, x.2.2, r⟩ 0)

/-- `δ_{b,τ}` with receivers. -/
def δbR (x : (pairData c J).TauIdx) : Poly (Sym c) :=
  sum ((Finset.univ : Finset (Fin ((pairData c J).hPrime x.1 x.2.1).length)).toList.map
    fun r => posShiftR c J ⟨x.1, x.2.1, x.2.2, r⟩ 1)

/-- `xsh` with receivers. -/
def xshR (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i))
    (j : ZMod (2 ^ (pairData c J).k2 i)) : Poly (Sym c) :=
  sum (((Finset.univ : Finset ((pairData c J).Tau i S)).filter
    fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).toList.map fun τ => δaR c J ⟨i, S, τ⟩)

/-- `zsh` with receivers. -/
def zshR (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i))
    (j : ZMod (2 ^ (pairData c J).k2 i)) : Poly (Sym c) :=
  sum (((Finset.univ : Finset ((pairData c J).Tau i S)).filter
    fun τ => τ.1 = j ∨ CatalystSplitting.A_S S.1 τ.1 = j).toList.map fun τ => δbR c J ⟨i, S, τ⟩)

/-- The singlet parity `m_S` of `κ_{2,S}(M_2)` read in block `J+1` by the
receiver `d`: the `κ_2` coordinates through the copies of `d`, the inner
shifts through the copies of their own receivers. -/
def m2R (d : Receiver c) (i : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 i)) : Poly (Sym c) :=
  sum ((PairData.evens ((pairData c J).k2_pos i)).map fun u =>
    mul (lit (recvOr c J d ((pairData c J).k2coord i S u)) ++ zshR c J i S u ++
        zshR c J i S (((pairData c J).catK2 i S).B u))
      (lit (recvOr c J d ((pairData c J).k2coord i S (((pairData c J).catK2 i S).B u))) ++
        xshR c J i S (((pairData c J).catK2 i S).B u) ++ xshR c J i S u))

/-- `m_2^{(W)}(a)` read in block `J+1`, the receiver of the `κ_2(M_2)` coordinates
given by `dOf M_2`. -/
def m2AtR (dOf : (pairData c J).T2 → Receiver c) (a : (pairData c J).Y) : Poly (Sym c) :=
  sum (((Finset.univ : Finset (Σ i : (pairData c J).T2,
      CatalystSplitting.Subsets ((pairData c J).k2 i) × Fin ((pairData c J).k2 i))).filter
      fun x => x.2.2 ∈ x.2.1.1 ∧ (pairData c J).wire2 x.1 x.2.2 = a).toList.map
    fun x => m2R c J (dOf x.1) x.1 x.2.1)

/-- `m_1^{(W)}(a)` read in block `J+1` by the receiver `d`. -/
def m1AtR (d : Receiver c) (a : (pairData c J).Y) : Poly (Sym c) :=
  rename (recvOr c J d) ((pairData c J).m1At a)

/-- `m_1^{(W)}(a)` written onto the terminal target `(r, a)`: each summand
`m_T(M_1)` (`M_1 ∋ a`) is read through the copies directed to the receiver
`(t^{ret}_{r,a}, M_1)` (`lem:count`: a terminal write is a receiver per
terminal target and sending monomial). -/
def m1AtRM (r : Ret) (a : (pairData c J).Y) : Poly (Sym c) :=
  sum (((Finset.univ : Finset (Σ i : (pairData c J).T1,
      CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i))).filter
      fun x => x.2.2 ∈ x.2.1.1 ∧ (pairData c J).wire1 x.1 x.2.2 = a).toList.map
    fun x => rename (recvOr c J (.retM r J a.1 (mono1 c J x.1))) ((pairData c J).m1 x.1 x.2.1))

/-- The nonlinear frame component written onto a terminal target
(`sec:full-merge`, retired-wire ledger): `m_1^{(W_0)}`, `m_1^{(W_1)}`
(each summand through the copies of (target, sending `M_1`)),
`m_2^{(W_1)}`, `m_2^{(W_2)}` (through the copies of that target). -/
def retFrame (x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}) : Poly (Sym c) :=
  match x.1.1 with
  | .w0Z => m1AtRM c J .w0Z x.1.2
  | .w1X => m1AtRM c J .w1X x.1.2
  | .w1Z => m2AtR c J (fun _ => .ret .w1Z J x.1.2.1) x.1.2
  | .w2X => m2AtR c J (fun _ => .ret .w2X J x.1.2.1) x.1.2

/-- **The retired-frame writer** `(-1)^{f^{ret}_J · t^{ret}_J}` of pair `J`
(`lem:general-merge`(b), `lem:count`), placed in merged block `J+1`. -/
def retWriter : Poly (Sym c) :=
  sum ((Finset.univ : Finset {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true}).toList.map
    fun x => mul (retFrame c J x) (lit (.ret ⟨J, x⟩)))

end Frames

/-! ## `D_combined` of pair `J` in the pass -/

section DComb

variable (c : ActiveChain)

/-- The context of a label `v_0` of pair `J+1`: the label switch of a
monomial `M_1^{(J+1)}`, or the label write. -/
inductive LabelCtx
  | mono (m : Mono)
  | write

/-- The receiver of the `κ_2(M_2^{(J)})` coordinates read by a label `v_0(a)`
of pair `J+1` in context `ctx`. -/
def ctxRecv (J : ℕ) (a : c.Register) (ctx : LabelCtx) (i2 : (pairData c J).T2) : Receiver c :=
  match ctx with
  | .mono m => .edge (mono2 c J i2) m
  | .write => .label (J + 1) a

/-- `a_in(a)` of pair `J` in the pass (`β_2^{(J-1)} ⊕ m_2^{(W_2,J-1)}` on a
two-sided wire). -/
def aInSym : (J : ℕ) → J < nPairs c → ActiveY c J → LabelCtx → Poly (Sym c)
  | 0, _, _, _ => []
  | J + 1, hJ, a, ctx =>
    if h : isTwoSided c (J + 1) a.1.1 = true then
      lit (pairPos c ⟨J, by omega⟩ (PairWire.data (P := pairData c J) (prevY a h))) ++
        m2AtR c ⟨J, by omega⟩ (ctxRecv c J a.1 ctx) (prevY a h)
    else []

/-- The label `v_0(a) = α_0(a) ⊕ a_in(a)` of a `Y_0` wire of pair `J`. -/
def v0Sym (J : Fin (nPairs c)) (a : (pairData c J).Y) (ctx : LabelCtx) : Poly (Sym c) :=
  lit (pairPos c J (.port a)) ++ aInSym c J J.2 a ctx

/-- The label of position `p` of `M_1^{(J)} = i`: `v_0` on `Y_0`, `α_1` on `Y_1`. -/
def labelSym (J : Fin (nPairs c)) (i : (pairData c J).T1) (p : Fin ((pairData c J).k1 i)) :
    Poly (Sym c) :=
  match (pairData c J).side ((pairData c J).wire1 i p) with
  | .y0 => v0Sym c J ((pairData c J).wire1 i p) (.mono (mono1 c J i))
  | _ => lit (pairPos c J (.port ((pairData c J).wire1 i p)))

/-- The switch of the literal slot `q` of an inner factor: `ℓ_3` (the label of
`M_1`), `β_1`, `α_2`; `[]` for a record slot. -/
def switchSymL (J : Fin (nPairs c)) : (l : Lit (pairData c J)) → Fin l.t → Poly (Sym c)
  | .beta1 a, _ => lit (pairPos c J (.data a))
  | .erase _, _ => []
  | .alpha2 a, _ => lit (pairPos c J (.port a))
  | .pair .., _ => []
  | .edge i1 _ _ _ p, q => if q.val = 2 then labelSym c J i1 p else []

/-- The switch of the literal slot `q` of an inner catalyst. -/
def switchSym (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (q : Fin ((pairData c J).tOf x)) :
    Poly (Sym c) :=
  switchSymL c J ((pairData c J).litOf x) q

/-- The `κ_1` label switches `Σ v_p · G_{i,T}` of pair `J`; `G` reads the
`κ_1` coordinates as the parity of their copies. -/
def κ1SwSym (J : Fin (nPairs c)) : Poly (Sym c) :=
  sum (((Finset.univ : Finset (Σ i : (pairData c J).T1,
      CatalystSplitting.Subsets ((pairData c J).k1 i) × Fin ((pairData c J).k1 i))).filter
      fun x => x.2.2 ∈ x.2.1.1).toList.map
    fun x => mul (labelSym c J x.1 x.2.2) (rename (ownSym c J) ((pairData c J).G x.1 x.2.1)))

/-- The inner label switches of pair `J`. -/
def innerSwSym (J : Fin (nPairs c)) : Poly (Sym c) :=
  sum (((Finset.univ : Finset (pairData c J).SlotIdx).filter
      fun z => z.2.2.succ.succ ∈ z.2.1.1).toList.map
    fun z => mul (switchSym c J z.1 z.2.2)
      (rename (pairPos c J) (dqR ((pairData c J).catIn z.1 z.2.1) ((pairData c J).kinCoord z.1 z.2.1))))

/-- The label write `Σ_{a ∈ Y_0} v_0(a) · t_a` of pair `J`; `t_a` is read as
the parity of its copies. -/
def labWriteSym (J : Fin (nPairs c)) : Poly (Sym c) :=
  sum ((Finset.univ : Finset {a : (pairData c J).Y // (pairData c J).side a = .y0}).toList.map
    fun a => mul (v0Sym c J a.1 .write) (lit (ownSym c J (.lab a))))

/-- **`D_combined^{(J)}`** of pair `J` in the pass (`lem:general-merge`(b)). -/
def dCombSym (J : Fin (nPairs c)) : Poly (Sym c) :=
  sum [κ1SwSym c J, innerSwSym c J, labWriteSym c J]

/-- **Merged block `J`**: `D_combined^{(J)}` and, for `J ≥ 1`, the
retired-frame writer of pair `J-1` (`lem:count`). -/
def symBank (J : Fin (nPairs c)) : Poly (Sym c) :=
  dCombSym c J ++ (if h : J.1 = 0 then [] else retWriter c ⟨J.1 - 1, by omega⟩)

/-- The final write-only block: the retired-frame writer of the last pair. -/
def symLast : Poly (Sym c) :=
  if h : 0 < nPairs c then retWriter c ⟨nPairs c - 1, by omega⟩ else []

/-- The merged banks over symbolic names. -/
def symBanks : List (Poly (Sym c)) := (List.finRange (nPairs c)).map (symBank c) ++ [symLast c]

end DComb

/-! ## Copies, the fresh register, and the merged chain -/

section Chain

variable (c : ActiveChain)

/-- The receiver of a symbolic name reading the record wire `w`. -/
def recvOf (w : PairRes c) : Sym c → Option (Receiver c)
  | .recv w' d => if w' = w then some d else none
  | _ => none

/-- **The receivers of a record wire** (`lem:count`): exactly the receivers
reading it in the merged banks, without repetition. -/
def receivers (w : PairRes c) : List (Receiver c) :=
  ((symBanks c).flatten.flatten.filterMap (recvOf c w)).dedup

/-- The destination-specific copies: a record wire with `p` receivers has
`p - 1` copies besides itself (`p = 1` wire is retained when `p = 0`). -/
abbrev Copy := Σ w : PairRes c, Fin ((receivers c w).length - 1)

/-- The private scratch of the compiled preparations of all pairs. -/
abbrev PassScratch := Σ J : Fin (nPairs c), (pairData c J).Scratch

/-- **The fresh register `R`** of the pass. -/
abbrev Res := PairRes c ⊕ Copy c ⊕ RetT c ⊕ PassScratch c

/-- The positions of the merged chain: the old register and the fresh one. -/
abbrev Pos := c.Register ⊕ Res c

instance decPairRes : DecidableEq (PairRes c) := inferInstance
instance decCopy : DecidableEq (Copy c) := inferInstance
instance decRetT : DecidableEq (RetT c) := inferInstance
instance decPassScratch : DecidableEq (PassScratch c) :=
  @instDecidableEqSigma _ _ _ fun J => PairData.scratchDec (pairData c J)
instance decRes : DecidableEq (Res c) := inferInstance
instance decPos : DecidableEq (Pos c) := inferInstance
instance finPairRes : Fintype (PairRes c) := inferInstance
instance finCopy : Fintype (Copy c) := inferInstance
instance finRetT : Fintype (RetT c) := inferInstance
instance finPassScratch : Fintype (PassScratch c) := inferInstance
instance finRes : Fintype (Res c) := inferInstance

variable {c}

/-- The position of a pair wire (the head of its copies). -/
def headPos (w : PairRes c) : Pos c := .inr (.inl w)

/-- The position of a copy. -/
def copyAt (w : PairRes c) (k : Fin ((receivers c w).length - 1)) : Pos c :=
  .inr (.inr (.inl ⟨w, k⟩))

/-- The position of a terminal target. -/
def retPos (x : RetT c) : Pos c := .inr (.inr (.inr (.inl x)))

/-- The wire read by receiver `d`: the head for the first receiver (or an
unknown one), copy `k` for receiver `k+1`. -/
def copyPos (w : PairRes c) (d : Receiver c) : Pos c :=
  if h : 0 < (receivers c w).idxOf d ∧ (receivers c w).idxOf d - 1 < (receivers c w).length - 1 then
    copyAt w ⟨(receivers c w).idxOf d - 1, h.2⟩
  else headPos w

/-- All wires carrying `w`: the head and its copies. -/
def copyWires (w : PairRes c) : List (Pos c) :=
  headPos w :: (List.finRange ((receivers c w).length - 1)).map (copyAt w)

variable (c)

/-- A symbolic name as a polynomial on the positions (`Sym.all` is the parity
of all copies). -/
def toPos : Sym c → Poly (Pos c)
  | .old a => lit (.inl a)
  | .wire w => lit (headPos w)
  | .all w => parityPoly (copyWires w)
  | .recv w d => lit (copyPos w d)
  | .ret x => lit (retPos x)

/-- **The merged banks** `D_combined^{(0)}, …, D_combined^{(n-1)}` (with the
retired-frame writers) and the final write-only block. -/
def mergeBanks : List (Poly (Pos c)) := (symBanks c).map (subst (toPos c))

/-- **The cuts of the merged chain**: `Y'_{J+1} = H_read^{(J)}` holds
`κ_1, κ_2, κ_in, W_1^{pre}, W_lab` of pair `J`, their copies, and the
terminal targets `t^{ret}_{J-1}`; old wires (raw `β` bits), Bell ports (raw
`α` bits), work wires and scratch are never cut (`Y'_ro` and idle). -/
def mergeCut (b : ℕ) : Pos c → Bool
  | .inl _ => false
  | .inr (.inl w) => decide (b = w.1.1 + 1) && w.2.1.readSet
  | .inr (.inr (.inl w)) => decide (b = w.1.1.1 + 1)
  | .inr (.inr (.inr (.inl x))) => decide (b = x.1.1 + 2)
  | .inr (.inr (.inr (.inr _))) => false

/-- **The merged chain `𝓑_new`** of one pass (`lem:count`, `lem:pass-compose`(b)). -/
def mergeChain : ActiveChain := ⟨Pos c, mergeBanks c, mergeCut c⟩

theorem mergeChain_banks : (mergeChain c).banks = mergeBanks c := rfl

theorem mergeChain_cut : (mergeChain c).cut = mergeCut c := rfl

variable {c}

/-- The output work wire `W_out(a)` of a wire of pair `J` (`W_0`,
`W_1^{post}` or `W_2`). -/
def workPos (J : Fin (nPairs c)) (a : (pairData c J).Y) : Pos c :=
  headPos ⟨J, ⟨PairWire.work a, rfl⟩⟩

variable (c)

/-- The wires receiving a routing Hadamard in `C_in` (four-case rule): the
original wire of a one-sided (`rightOnly`) `Y_0` wire of a pair `J ≥ 1`
(case (3)), and the output `W_2^{(J)}(a)` of a two-sided wire, which pair
`J+1` then measures (case (1)). -/
def cInHadamard : Pos c → Bool
  | .inl a => decide (∃ J : Fin (nPairs c), ∃ h : inPair c J a.1 = true,
      ySide c J ⟨a, h⟩ = .y0 ∧ isTwoSided c J a.1 = false)
  | .inr (.inl w) => match w with
    | ⟨J, ⟨.work a, _⟩⟩ => decide (ySide c J a = .y2) && uses c (2 * J.1 + 2) a.1.1
    | _ => false
  | _ => false

/-- The retiring outputs `W_2^{(J)}(a)` (case (2), and the last pair), which
receive their `H_{Y_{2J+2}}` in `C_out`. -/
def retiringW2 : Pos c → Bool
  | .inr (.inl w) => match w with
    | ⟨J, ⟨.work a, _⟩⟩ => retActive c J .w2X a
    | _ => false
  | _ => false

variable {c}

/-- Four-case rule (1) in the pass: pair `J+1` measures a two-sided wire on
pair `J`'s output `W_2^{(J)}(a)`, which receives `H_a` in `C_in`. -/
theorem dataPosN_twoSided (h : IsHD c) {J : ℕ} (hJ : J + 1 < nPairs c) (a : ActiveY c (J + 1))
    (ht : isTwoSided c (J + 1) a.1.1 = true) :
    dataPosN c (J + 1) hJ a = .wire ⟨⟨J, by omega⟩, ⟨PairWire.work (P := pairData c J) (prevY a ht), rfl⟩⟩ ∧
      cInHadamard c (workPos ⟨J, by omega⟩ (prevY a ht)) = true := by
  refine ⟨by simp [dataPosN, ht], ?_⟩
  obtain ⟨hb, hr⟩ := (isTwoSided_iff J a.1.1).mp ht
  have hu := (route_both_iff J a.1.1).mp hr
  have h0 : c.cut (2 * J) a.1.1 = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  have h1 : c.cut (2 * J + 1) a.1.1 = false := by
    by_contra hc; rw [Bool.not_eq_false] at hc
    have := h.unique _ _ _ hb hc; omega
  have hs : ySide c J (prevY a ht) = .y2 := ySide_y2.mpr ⟨h0, h1⟩
  simp only [cInHadamard, workPos, headPos, hs, decide_true, Bool.true_and]
  exact hu.2

/-- Four-case rule (3) in the pass: pair `J` measures a one-sided `Y_0` wire
on the original wire, which receives `H_a` in `C_in`. -/
theorem dataPosN_oneSided {J : ℕ} (hJ : J < nPairs c) (a : ActiveY c J)
    (ht : isTwoSided c J a.1.1 = false) (hs : ySide c J a = .y0) :
    dataPosN c J hJ a = .old a.1 ∧ cInHadamard c (.inl a.1) = true := by
  refine ⟨?_, ?_⟩
  · cases J with
    | zero => rfl
    | succ J => simp [dataPosN, ht]
  · simp only [cInHadamard, decide_eq_true_eq]
    exact ⟨⟨J, hJ⟩, a.2, hs, ht⟩

variable (c)

end Chain

/-! ## Support of polynomials -/

section Reads

variable {α β : Type*}

/-- Every literal of `p` satisfies `P`. -/
def Reads (p : Poly α) (P : α → Prop) : Prop := ∀ t ∈ p, ∀ a ∈ t, P a

theorem reads_nil (P : α → Prop) : Reads ([] : Poly α) P := by intro t ht; simp at ht

theorem reads_lit {P : α → Prop} {a : α} (h : P a) : Reads (lit a) P := by
  intro t ht b hb; simp [lit] at ht; subst ht; simp at hb; subst hb; exact h

theorem reads_add {P : α → Prop} {p q : Poly α} (hp : Reads p P) (hq : Reads q P) :
    Reads (p ++ q) P := by
  intro t ht a ha
  rcases List.mem_append.mp ht with h | h
  · exact hp t h a ha
  · exact hq t h a ha

theorem reads_mul {P : α → Prop} {p q : Poly α} (hp : Reads p P) (hq : Reads q P) :
    Reads (mul p q) P := by
  intro t ht a ha
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp ha with h | h
  · exact hp u hu a h
  · exact hq v hv a h

theorem reads_sum {P : α → Prop} {ps : List (Poly α)} (h : ∀ p ∈ ps, Reads p P) :
    Reads (sum ps) P := by
  intro t ht a ha
  obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
  exact h p hp t ht a ha

theorem reads_sum_map {ι : Type*} {P : α → Prop} {l : List ι} {f : ι → Poly α}
    (h : ∀ i ∈ l, Reads (f i) P) : Reads (sum (l.map f)) P :=
  reads_sum fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact h i hi

theorem reads_rename {P : β → Prop} {f : α → β} (p : Poly α) (h : ∀ a, P (f a)) :
    Reads (rename f p) P := by
  intro t ht b hb
  obtain ⟨t', _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact h a

theorem reads_parityPoly {P : α → Prop} {ws : List α} (h : ∀ w ∈ ws, P w) :
    Reads (parityPoly ws) P := by
  intro t ht a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  rw [List.mem_singleton] at ha
  rw [ha]; exact h w hw

theorem reads_prodPoly {P : α → Prop} {ps : List (Poly α)} (h : ∀ p ∈ ps, Reads p P) :
    Reads (prodPoly ps) P := by
  induction ps with
  | nil => intro t ht a ha; simp [prodPoly] at ht; subst ht; simp at ha
  | cons p ps ih =>
    exact reads_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem reads_subst {P : β → Prop} {Q : α → Prop} {σ : α → Poly β} {p : Poly α}
    (hp : Reads p Q) (hσ : ∀ a, Q a → Reads (σ a) P) : Reads (subst σ p) P := by
  apply reads_sum_map
  intro t ht
  apply reads_prodPoly
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact hσ a (hp t ht a ha)

theorem reads_mono {P Q : α → Prop} {p : Poly α} (hp : Reads p P) (h : ∀ a, P a → Q a) :
    Reads p Q := fun t ht a ha => h a (hp t ht a ha)

end Reads

/-! ## Shape of the merged chain -/

section Shape

variable (c : ActiveChain)

theorem symBanks_length : (symBanks c).length = nPairs c + 1 := by
  simp [symBanks]

/-- `m' = ⌈m/2⌉ + 1` (`lem:count`, block count). -/
theorem merge_length : (mergeChain c).banks.length = pairCount c.banks.length := by
  change (mergeBanks c).length = _
  simp [mergeBanks, symBanks_length, ← nPairs_add_one]

theorem symBanks_getElem_lt {j : ℕ} (hj : j < nPairs c) :
    (symBanks c)[j]? = some (symBank c ⟨j, hj⟩) := by
  unfold symBanks
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

theorem symBanks_getElem_last : (symBanks c)[nPairs c]? = some (symLast c) := by
  simp [symBanks]

theorem mergeBanks_getElem (j : ℕ) :
    (mergeBanks c)[j]? = ((symBanks c)[j]?).map (subst (toPos c)) := by
  simp [mergeBanks]

end Shape

/-! ## The cuts -/

section Cuts

variable {c : ActiveChain}

@[simp] theorem mergeCut_old (b : ℕ) (a : c.Register) : mergeCut c b (.inl a) = false := rfl

@[simp] theorem mergeCut_head (b : ℕ) (w : PairRes c) :
    mergeCut c b (headPos w) = (decide (b = w.1.1 + 1) && w.2.1.readSet) := rfl

@[simp] theorem mergeCut_copy (b : ℕ) (w : PairRes c) (k) :
    mergeCut c b (copyAt w k) = decide (b = w.1.1 + 1) := rfl

@[simp] theorem mergeCut_ret (b : ℕ) (x : RetT c) :
    mergeCut c b (retPos x) = decide (b = x.1.1 + 2) := rfl

theorem mergeCut_unique (p : Pos c) (i j : ℕ) (hi : mergeCut c i p = true)
    (hj : mergeCut c j p = true) : i = j := by
  rcases p with a | w | w | x | z
  · simp at hi
  · simp only [mergeCut, Bool.and_eq_true, decide_eq_true_eq] at hi hj; omega
  · simp only [mergeCut, decide_eq_true_eq] at hi hj; omega
  · simp only [mergeCut, decide_eq_true_eq] at hi hj; omega
  · simp [mergeCut] at hi

theorem mergeCut_inRange (p : Pos c) (i : ℕ) (hi : mergeCut c i p = true) :
    1 ≤ i ∧ i ≤ (mergeChain c).banks.length := by
  rw [merge_length, ← nPairs_add_one]
  rcases p with a | w | w | x | z
  · simp at hi
  · simp only [mergeCut, Bool.and_eq_true, decide_eq_true_eq] at hi; have := w.1.2; omega
  · simp only [mergeCut, decide_eq_true_eq] at hi; have := w.1.1.2; omega
  · simp only [mergeCut, decide_eq_true_eq] at hi; have := x.1.2; omega
  · simp [mergeCut] at hi

/-- A symbolic name read by merged block `J` touches only the cuts `J` and
`J+1`. -/
def SymOK (J : ℕ) (s : Sym c) : Prop :=
  Reads (toPos c s) fun p => ∀ b, mergeCut c b p = true → b = J ∨ b = J + 1

theorem symOK_old (J : ℕ) (a : c.Register) : SymOK J (Sym.old a) :=
  reads_lit fun b hb => by simp at hb

theorem headPos_ok {J : ℕ} {w : PairRes c} (hw : w.2.1.readSet = false ∨ w.1.1 = J ∨ w.1.1 + 1 = J)
    (b : ℕ) (hb : mergeCut c b (headPos w) = true) : b = J ∨ b = J + 1 := by
  simp only [mergeCut_head, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hw with hw | hw | hw
  · rw [hw] at hb; exact absurd hb.2 (by simp)
  · omega
  · omega

theorem copyAt_ok {J : ℕ} {w : PairRes c} (hw : w.1.1 = J ∨ w.1.1 + 1 = J) (k)
    (b : ℕ) (hb : mergeCut c b (copyAt w k) = true) : b = J ∨ b = J + 1 := by
  simp only [mergeCut_copy, decide_eq_true_eq] at hb
  omega

theorem symOK_wire {J : ℕ} {w : PairRes c} (hw : w.2.1.readSet = false ∨ w.1.1 = J ∨ w.1.1 + 1 = J) :
    SymOK J (Sym.wire w) :=
  reads_lit (headPos_ok hw)

theorem symOK_all {J : ℕ} {w : PairRes c} (hw : w.1.1 = J ∨ w.1.1 + 1 = J) :
    SymOK J (Sym.all w) := by
  apply reads_parityPoly
  intro p hp
  simp only [copyWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with rfl | ⟨k, rfl⟩
  · exact headPos_ok (Or.inr hw)
  · exact copyAt_ok hw k

theorem symOK_recv {J : ℕ} {w : PairRes c} (hw : w.1.1 = J ∨ w.1.1 + 1 = J) (d : Receiver c) :
    SymOK J (Sym.recv w d) := by
  apply reads_lit
  unfold copyPos
  split
  · exact copyAt_ok hw _
  · exact headPos_ok (Or.inr hw)

theorem symOK_ret {J : ℕ} {x : RetT c} (hx : x.1.1 + 1 = J) : SymOK J (Sym.ret x) :=
  reads_lit fun b hb => by
    simp only [mergeCut_ret, decide_eq_true_eq] at hb
    omega

theorem symOK_dataPosN (K : ℕ) (hK : K < nPairs c) (a : ActiveY c K) (J : ℕ) :
    SymOK J (dataPosN c K hK a) := by
  cases K with
  | zero => exact symOK_old _ _
  | succ K =>
    simp only [dataPosN]
    split
    · exact symOK_wire (Or.inl rfl)
    · exact symOK_old _ _

theorem symOK_pairPos {J : ℕ} {K : Fin (nPairs c)} (hK : K.1 = J ∨ K.1 + 1 = J)
    (w : PairWire (pairData c K)) : SymOK J (pairPos c K w) := by
  unfold pairPos
  rcases (pairData c K).dataSplit w with a | r
  · exact symOK_dataPosN _ _ _ _
  · exact symOK_wire (Or.inr hK)

theorem symOK_recvOr {J : ℕ} {K : Fin (nPairs c)} (hK : K.1 = J ∨ K.1 + 1 = J) (d : Receiver c)
    (w : PairWire (pairData c K)) : SymOK J (recvOr c K d w) := by
  unfold recvOr
  split
  · exact symOK_recv hK d
  · exact symOK_pairPos hK w

theorem symOK_ownSym {J : ℕ} {K : Fin (nPairs c)} (hK : K.1 = J ∨ K.1 + 1 = J)
    (w : PairWire (pairData c K)) : SymOK J (ownSym c K w) := by
  unfold ownSym
  split
  · exact symOK_all hK
  · exact symOK_pairPos hK w

end Cuts

section Locality

variable (c : ActiveChain)

theorem reads_m2AtR {J : ℕ} (K : Fin (nPairs c)) (hK : K.1 + 1 = J) (dOf) (a) :
    Reads (m2AtR c K dOf a) (SymOK J) := by
  have hK' : K.1 = J ∨ K.1 + 1 = J := Or.inr hK
  have hx : ∀ i S j, Reads (xshR c K i S j) (SymOK J) := fun i S j =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ =>
      reads_rename _ (symOK_recvOr hK' _)
  have hz : ∀ i S j, Reads (zshR c K i S j) (SymOK J) := fun i S j =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ =>
      reads_rename _ (symOK_recvOr hK' _)
  exact reads_sum_map fun x _ => reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit (symOK_recvOr hK' _ _)) (hz _ _ _)) (hz _ _ _))
      (reads_add (reads_add (reads_lit (symOK_recvOr hK' _ _)) (hx _ _ _)) (hx _ _ _))

theorem reads_retWriter {J : ℕ} (K : Fin (nPairs c)) (hK : K.1 + 1 = J) :
    Reads (retWriter c K) (SymOK J) := by
  apply reads_sum_map
  intro x _
  refine reads_mul ?_ (reads_lit (symOK_ret hK))
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ => reads_rename _ (symOK_recvOr (Or.inr hK) _)
  · exact reads_sum_map fun _ _ => reads_rename _ (symOK_recvOr (Or.inr hK) _)
  · exact reads_m2AtR c K hK _ _
  · exact reads_m2AtR c K hK _ _

theorem reads_aInSym (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) (ctx : LabelCtx) :
    Reads (aInSym c J hJ a ctx) (SymOK J) := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · exact reads_add (reads_lit (symOK_pairPos (Or.inr rfl) _))
        (reads_m2AtR c ⟨J, by omega⟩ rfl _ _)
    · exact reads_nil _

theorem reads_v0Sym (J : Fin (nPairs c)) (a) (ctx) : Reads (v0Sym c J a ctx) (SymOK J.1) :=
  reads_add (reads_lit (symOK_pairPos (Or.inl rfl) _)) (reads_aInSym c J J.2 a ctx)

theorem reads_labelSym (J : Fin (nPairs c)) (i p) : Reads (labelSym c J i p) (SymOK J.1) := by
  unfold labelSym
  split
  · exact reads_v0Sym c J _ _
  · exact reads_lit (symOK_pairPos (Or.inl rfl) _)

theorem reads_switchSymL (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    Reads (switchSymL c J l q) (SymOK J.1) := by
  cases l with
  | beta1 a => exact reads_lit (symOK_pairPos (Or.inl rfl) _)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (symOK_pairPos (Or.inl rfl) _)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact reads_labelSym c J _ _
    · exact reads_nil _

theorem reads_switchSym (J : Fin (nPairs c)) (x q) : Reads (switchSym c J x q) (SymOK J.1) :=
  reads_switchSymL c J _ _

theorem reads_dCombSym (J : Fin (nPairs c)) : Reads (dCombSym c J) (SymOK J.1) := by
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ =>
      reads_mul (reads_labelSym c J _ _) (reads_rename _ (symOK_ownSym (Or.inl rfl)))
  · exact reads_sum_map fun z _ =>
      reads_mul (reads_switchSym c J _ _) (reads_rename _ (symOK_pairPos (Or.inl rfl)))
  · exact reads_sum_map fun a _ =>
      reads_mul (reads_v0Sym c J _ _) (reads_lit (symOK_ownSym (Or.inl rfl) _))

theorem reads_symBanks {j : ℕ} {p : Poly (Sym c)} (hp : (symBanks c)[j]? = some p) :
    Reads p (SymOK j) := by
  rcases Nat.lt_or_ge j (nPairs c) with hj | hj
  · rw [symBanks_getElem_lt c hj] at hp
    cases hp
    apply reads_add (reads_dCombSym c ⟨j, hj⟩)
    split_ifs with h0
    · exact reads_nil _
    · exact reads_retWriter c _ (by show j - 1 + 1 = j; simp at h0; omega)
  · have hjl : j < (symBanks c).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    rw [symBanks_length] at hjl
    have : j = nPairs c := by omega
    subst this
    rw [symBanks_getElem_last] at hp
    cases hp
    unfold symLast
    split_ifs with h0
    · exact reads_retWriter c _ (by show nPairs c - 1 + 1 = nPairs c; omega)
    · exact reads_nil _

/-- **`def:hd-chain`(iv) for the merged chain**: disjoint cuts in range, and
merged block `J` reads only `Y'_J`, `Y'_{J+1}` and never-cut wires
(`lem:count`, "The chain definition"). No hypothesis on the old chain is
needed. -/
theorem merge_IsHD : IsHD (mergeChain c) where
  unique a i j hi hj := mergeCut_unique a i j hi hj
  inRange a i hi := mergeCut_inRange a i hi
  local' := by
    intro j p hp t ht w hw b hb
    change (mergeBanks c)[j]? = some p at hp
    rw [mergeBanks_getElem] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    have := reads_subst (P := fun p => ∀ b, mergeCut c b p = true → b = j ∨ b = j + 1)
      (reads_symBanks c hq) (fun s hs => hs)
    exact this t ht w hw b hb

end Locality

/-! ## Degree -/

section Degree

variable (c : ActiveChain)

theorem degree_m2AtR (K : Fin (nPairs c)) (dOf) (a) : degreeLE (m2AtR c K dOf a) 6 := by
  have hm : ∀ x Sin, degreeLE (mInR c K x Sin) 3 := fun x Sin =>
    degree_rename ((pairData c K).mIn_deg x Sin)
  have hx : ∀ i S j, degreeLE (xshR c K i S j) 3 := fun i S j =>
    degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => hm _ _
  have hz : ∀ i S j, degreeLE (zshR c K i S j) 3 := fun i S j =>
    degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => degree_sum_map _ _ fun _ _ => hm _ _
  exact degree_sum_map _ _ fun x _ => degree_sum_map _ _ fun u _ =>
    degree_mul (a := 3) (b := 3)
      (degree_add (degree_add (degree_mono (degree_lit _) (by norm_num)) (hz _ _ _)) (hz _ _ _))
      (degree_add (degree_add (degree_mono (degree_lit _) (by norm_num)) (hx _ _ _)) (hx _ _ _))

theorem degree_retFrame (K : Fin (nPairs c)) (x) : degreeLE (retFrame c K x) 6 := by
  unfold retFrame
  split
  · exact degree_mono (degree_sum_map _ _ fun _ _ => degree_rename ((pairData c K).m1_deg _ _))
      (by norm_num)
  · exact degree_mono (degree_sum_map _ _ fun _ _ => degree_rename ((pairData c K).m1_deg _ _))
      (by norm_num)
  · exact degree_m2AtR c K _ _
  · exact degree_m2AtR c K _ _

/-- The retired-frame writers have phase degree `≤ 7` (`lem:general-merge`(b)). -/
theorem degree_retWriter (K : Fin (nPairs c)) : degreeLE (retWriter c K) 7 :=
  degree_sum_map _ _ fun x _ => degree_mul (degree_retFrame c K x) (degree_lit _)

theorem degree_aInSym (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) (ctx : LabelCtx) :
    degreeLE (aInSym c J hJ a ctx) 6 := by
  cases J with
  | zero => exact degree_nil _
  | succ J =>
    simp only [aInSym]
    split
    · exact degree_add (degree_mono (degree_lit _) (by norm_num)) (degree_m2AtR c _ _ _)
    · exact degree_nil _

/-- `deg v_0 ≤ 6`. -/
theorem degree_v0Sym (J : Fin (nPairs c)) (a) (ctx) : degreeLE (v0Sym c J a ctx) 6 :=
  degree_add (degree_mono (degree_lit _) (by norm_num)) (degree_aInSym c J J.2 a ctx)

theorem degree_labelSym (J : Fin (nPairs c)) (i p) : degreeLE (labelSym c J i p) 6 := by
  unfold labelSym
  split
  · exact degree_v0Sym c J _ _
  · exact degree_mono (degree_lit _) (by norm_num)

theorem degree_switchSymL (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    degreeLE (switchSymL c J l q) 6 := by
  cases l with
  | beta1 a => exact degree_mono (degree_lit _) (by norm_num)
  | erase a => exact degree_nil _
  | alpha2 a => exact degree_mono (degree_lit _) (by norm_num)
  | pair i1 T u => exact degree_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact degree_labelSym c J _ _
    · exact degree_nil _

theorem degree_switchSym (J : Fin (nPairs c)) (x q) : degreeLE (switchSym c J x q) 6 :=
  degree_switchSymL c J _ _

/-- **`k'_max ≤ 10`** for `D_combined^{(J)}` (`lem:general-merge`(b)). -/
theorem degree_dCombSym (J : Fin (nPairs c)) : degreeLE (dCombSym c J) 10 := by
  apply degree_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact degree_sum_map _ _ fun x _ =>
      degree_mul (degree_labelSym c J _ _) (degree_rename ((pairData c J).G_deg _ _))
  · exact degree_sum_map _ _ fun z _ =>
      degree_mono (degree_mul (degree_switchSym c J _ _) (degree_rename (degree_edgePoly _ _)))
        (by norm_num)
  · exact degree_sum_map _ _ fun a _ =>
      degree_mono (degree_mul (degree_v0Sym c J _ _) (degree_lit _)) (by norm_num)

theorem degree_symBanks : ∀ p ∈ symBanks c, degreeLE p 10 := by
  intro p hp
  simp only [symBanks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hp
  rcases hp with ⟨J, rfl⟩ | rfl
  · apply degree_add (degree_dCombSym c J)
    split
    · exact degree_nil _
    · exact degree_mono (degree_retWriter c _) (by norm_num)
  · unfold symLast
    split
    · exact degree_mono (degree_retWriter c _) (by norm_num)
    · exact degree_nil _

theorem degree_toPos (s : Sym c) : degreeLE (toPos c s) 1 := by
  cases s with
  | all w => exact degree_parityPoly _
  | _ => exact degree_lit _

/-- **`k'_max ≤ 10`** (`lem:count`, `lem:pass-compose`(b)). No hypothesis on
the old chain is needed. -/
theorem merge_degree : DegreeLE (mergeChain c) 10 := by
  intro p hp
  change p ∈ mergeBanks c at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := degree_subst (degree_symBanks c q hq) (degree_toPos c)
  rw [Nat.mul_one] at this
  exact this

end Degree

/-! ## Receivers and copies -/

section Copies

variable {c : ActiveChain}

theorem mem_receivers {w : PairRes c} {d : Receiver c} :
    d ∈ receivers c w ↔ ∃ p ∈ symBanks c, ∃ t ∈ p, Sym.recv w d ∈ t := by
  unfold receivers
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hd⟩
    obtain ⟨t, ht, hst⟩ := List.mem_flatten.mp hs
    obtain ⟨p, hp, htp⟩ := List.mem_flatten.mp ht
    cases s with
    | recv w' d' =>
      simp only [recvOf] at hd
      split_ifs at hd with hw
      cases hd; subst hw
      exact ⟨p, hp, t, htp, hst⟩
    | _ => simp [recvOf] at hd
  · rintro ⟨p, hp, t, ht, hd⟩
    exact ⟨.recv w d, List.mem_flatten.mpr ⟨t, List.mem_flatten.mpr ⟨p, hp, ht⟩, hd⟩,
      by simp [recvOf]⟩

theorem receivers_nodup (w : PairRes c) : (receivers c w).Nodup := List.nodup_dedup _

/-- Every receiver reads a wire carrying `w`. -/
theorem copyPos_mem (w : PairRes c) (d : Receiver c) : copyPos w d ∈ copyWires w := by
  unfold copyPos copyWires
  split
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
  · exact List.mem_cons_self

/-- Distinct receivers of `w` read distinct wires (`lem:count`, invariant (a):
destination-specific copies). -/
theorem copyPos_injective {w : PairRes c} {d d' : Receiver c} (hd : d ∈ receivers c w)
    (hd' : d' ∈ receivers c w) (h : copyPos w d = copyPos w d') : d = d' := by
  have hlt := List.idxOf_lt_length_of_mem hd
  have hlt' := List.idxOf_lt_length_of_mem hd'
  have key : (receivers c w).idxOf d = (receivers c w).idxOf d' := by
    unfold copyPos at h
    split_ifs at h with h1 h2 h2
    · simp only [copyAt, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
        Fin.mk.injEq] at h
      omega
    · simp [headPos, copyAt] at h
    · simp [headPos, copyAt] at h
    · omega
  have e1 := List.getElem_idxOf hlt
  have e2 := List.getElem_idxOf hlt'
  simp only [key] at e1
  rw [← e1, e2]

end Copies

/-! ## Evaluation: the bridge to `lem:general-merge` -/

section Eval

variable {c : ActiveChain}

/-- The value of a symbolic name on an assignment of the positions. -/
def symEval (y : Pos c → Bool) (s : Sym c) : Bool := eval (toPos c s) y

/-- The merged banks evaluate through the symbolic ones. -/
theorem eval_mergeBank (y : Pos c → Bool) (p : Poly (Sym c)) :
    eval (subst (toPos c) p) y = eval p (symEval y) :=
  eval_subst _ _ _

/-- On a nonzero branch every copy of a record wire carries its value
(`Kernels.encode_agree`): the copies of the record wires of pair `K` agree
with their heads. -/
def CopiesAgree (y : Pos c → Bool) (K : ℕ) : Prop :=
  ∀ w : PairRes c, w.1.1 = K → ∀ k, y (copyAt w k) = y (headPos w)

/-- Symbolic form of `CopiesAgree`: the receivers of the record wires of
pair `K` read their heads. -/
def RecvAgree (s : Sym c → Bool) (K : ℕ) : Prop :=
  ∀ w : PairRes c, w.1.1 = K → ∀ d, s (.recv w d) = s (.wire w)

theorem recvAgree_of_copiesAgree {y : Pos c → Bool} {K : ℕ} (hy : CopiesAgree y K) :
    RecvAgree (symEval y) K := by
  intro w hw d
  simp only [symEval, toPos, eval_lit]
  unfold copyPos
  split
  · exact hy w hw _
  · rfl

theorem symEval_all (y : Pos c → Bool) (w : PairRes c) :
    symEval y (.all w) = Junction.parity ((copyWires w).map y) :=
  eval_parityPoly _ _

theorem pairPos_of_isData_false (K : Fin (nPairs c)) {w : PairWire (pairData c K)}
    (h : w.isData = false) : pairPos c K w = .wire ⟨K, ⟨w, h⟩⟩ := by
  cases w <;> first | rfl | simp [PairWire.isData, PairWire.dataY] at h

theorem ownSym_of_isCopied_false (K : Fin (nPairs c)) {w : PairWire (pairData c K)}
    (h : isCopied w = false) : ownSym c K w = pairPos c K w := by
  unfold ownSym; simp [h]

/-- The wires of pair `J` read at their positions (the transcript of pair `J`
as read in merged block `J+1`). -/
def pairView (K : Fin (nPairs c)) (s : Sym c → Bool) : PairWire (pairData c K) → Bool :=
  fun w => s (pairPos c K w)

/-- The wires of pair `J` as read by `D_combined^{(J)}` (copied wires as the
parity of all their copies). -/
def ownView (K : Fin (nPairs c)) (s : Sym c → Bool) : PairWire (pairData c K) → Bool :=
  fun w => s (ownSym c K w)

/-- The transcript `σ` of the preceding pair, as read by pair `J`. -/
def prevView : (J : ℕ) → (hJ : J < nPairs c) → (Sym c → Bool) → (pairData c J).Prev → Bool
  | 0, _, _ => fun e => Empty.elim e
  | J + 1, hJ, s => pairView ⟨J, by omega⟩ s

theorem recvOr_eval {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) (d : Receiver c)
    (w : PairWire (pairData c K)) : s (recvOr c K d w) = pairView K s w := by
  unfold recvOr pairView
  split
  · next h => rw [hs _ rfl d, pairPos_of_isData_false K h.1]
  · rfl

theorem eval_recvOr {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) (d : Receiver c)
    (p : Poly (PairWire (pairData c K))) : eval (rename (recvOr c K d) p) s = eval p (pairView K s) := by
  rw [eval_rename]
  congr 1
  funext w
  exact recvOr_eval hs d w

theorem eval_sum_map_congr {ι α β : Type*} (l : List ι) (f : ι → Poly α) (g : ι → Poly β)
    (x : α → Bool) (y : β → Bool) (h : ∀ i ∈ l, eval (f i) x = eval (g i) y) :
    eval (sum (l.map f)) x = eval (sum (l.map g)) y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eval (f i ++ sum (l.map f)) x = eval (g i ++ sum (l.map g)) y
    rw [eval_add, eval_add, h i (by simp), ih fun j hj => h j (by simp [hj])]

/-- `m_2^{(W)}` read through receivers equals `m_2^{(W)}` on the transcript
of pair `K` when the copies agree. -/
theorem eval_m2AtR {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1)
    (dOf : (pairData c K).T2 → Receiver c) (a : (pairData c K).Y) :
    eval (m2AtR c K dOf a) s = eval ((pairData c K).m2At a) (pairView K s) := by
  have hm : ∀ x Sin, eval (mInR c K x Sin) s = eval ((pairData c K).mIn x Sin) (pairView K s) :=
    fun x Sin => eval_recvOr hs _ _
  have hδa : ∀ τ, eval (δaR c K τ) s = eval ((pairData c K).δa τ) (pairView K s) := fun τ =>
    eval_sum_map_congr _ _ _ _ _ fun r _ => eval_sum_map_congr _ _ _ _ _ fun Sin _ => hm _ _
  have hδb : ∀ τ, eval (δbR c K τ) s = eval ((pairData c K).δb τ) (pairView K s) := fun τ =>
    eval_sum_map_congr _ _ _ _ _ fun r _ => eval_sum_map_congr _ _ _ _ _ fun Sin _ => hm _ _
  have hx : ∀ i S j, eval (xshR c K i S j) s = eval ((pairData c K).xsh i S j) (pairView K s) :=
    fun i S j => eval_sum_map_congr _ _ _ _ _ fun τ _ => hδa _
  have hz : ∀ i S j, eval (zshR c K i S j) s = eval ((pairData c K).zsh i S j) (pairView K s) :=
    fun i S j => eval_sum_map_congr _ _ _ _ _ fun τ _ => hδb _
  apply eval_sum_map_congr
  intro x _
  apply eval_sum_map_congr
  intro u _
  simp only [eval_mul, eval_add, eval_lit, hx, hz, recvOr_eval hs]

theorem eval_m1AtR {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) (d : Receiver c)
    (a : (pairData c K).Y) :
    eval (m1AtR c K d a) s = eval ((pairData c K).m1At a) (pairView K s) :=
  eval_recvOr hs _ _

theorem eval_m1AtRM {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) (r : Ret)
    (a : (pairData c K).Y) :
    eval (m1AtRM c K r a) s = eval ((pairData c K).m1At a) (pairView K s) :=
  eval_sum_map_congr _ _ _ _ _ fun _ _ => eval_recvOr hs _ _

/-- The frame component of a terminal target as a polynomial of pair `K`. -/
def retFramePoly (K : Fin (nPairs c)) (x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}) :
    Poly (PairWire (pairData c K)) :=
  match x.1.1 with
  | .w0Z => (pairData c K).m1At x.1.2
  | .w1X => (pairData c K).m1At x.1.2
  | .w1Z => (pairData c K).m2At x.1.2
  | .w2X => (pairData c K).m2At x.1.2

theorem eval_retFrame {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) (x) :
    eval (retFrame c K x) s = eval (retFramePoly K x) (pairView K s) := by
  unfold retFrame retFramePoly
  split
  · exact eval_m1AtRM hs _ _
  · exact eval_m1AtRM hs _ _
  · exact eval_m2AtR hs _ _
  · exact eval_m2AtR hs _ _

/-- **The retired-frame writer** writes `f^{ret}_K` onto the terminal targets:
its phase is `Σ_x f^{ret}_x(τ_K) · t_x` (`lem:general-merge`(b), last
sentence). -/
theorem eval_retWriter {K : Fin (nPairs c)} {s : Sym c → Bool} (hs : RecvAgree s K.1) :
    eval (retWriter c K) s =
      eval (sum ((Finset.univ : Finset {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}).toList.map
        fun x => mul (rename Sum.inl (retFramePoly K x)) (lit (Sum.inr x))))
        (Sum.elim (pairView K s) fun x => s (.ret ⟨K, x⟩)) := by
  apply eval_sum_map_congr
  intro x _
  rw [eval_mul, eval_mul, eval_lit, eval_lit, eval_rename, eval_retFrame hs]
  rfl

theorem eval_evalPrev (P : PairData) (σ : P.Prev → Bool) (p : Poly (PairWire P ⊕ P.Prev))
    (y : PairWire P → Bool) : eval (P.evalPrev σ p) y = eval p (Sum.elim y σ) := by
  unfold PairData.evalPrev
  rw [eval_subst]
  congr 1
  funext q
  rcases q with w | q
  · exact eval_lit _ _
  · simp only [Sum.elim_inr]
    split <;> simp_all [eval]

theorem eval_aInSym (J : Fin (nPairs c)) {s : Sym c → Bool} (hs : J.1 ≠ 0 → RecvAgree s (J.1 - 1))
    (a : (pairData c J).Y) (ctx : LabelCtx) :
    eval (aInSym c J J.2 a ctx) s = eval ((pairData c J).aIn a) (prevView J.1 J.2 s) := by
  obtain ⟨j, hj⟩ := J
  cases j with
  | zero => rfl
  | succ j =>
    have hs' : RecvAgree s j := by simpa using hs (by simp)
    change eval (aInSym c (j + 1) hj a ctx) s = eval ((pairData c (j + 1)).aIn a) (prevView (j + 1) hj s)
    by_cases h : isTwoSided c (j + 1) a.1.1 = true
    · have eL : aInSym c (j + 1) hj a ctx =
          lit (pairPos c ⟨j, by omega⟩ (PairWire.data (P := pairData c j) (prevY a h))) ++
            m2AtR c ⟨j, by omega⟩ (ctxRecv c j a.1 ctx) (prevY a h) := by
        simp only [aInSym, h, dite_true]
      have eR : (pairData c (j + 1)).aIn a =
          lit (PairWire.data (P := pairData c j) (prevY a h)) ++ (pairData c j).m2At (prevY a h) := by
        rw [pairData_aIn_succ]; split_ifs with h'
        · rfl
        · exact absurd h h'
      rw [eL, eR]
      show _ = eval (α := PairWire (pairData c j))
        (lit (PairWire.data (prevY a h)) ++ (pairData c j).m2At (prevY a h)) (pairView ⟨j, by omega⟩ s)
      rw [eval_add, eval_add, eval_lit, eval_lit, eval_m2AtR (K := ⟨j, by omega⟩) hs']
      rfl
    · have eL : aInSym c (j + 1) hj a ctx = [] := by
        simp only [aInSym, h, Bool.false_eq_true, dite_false]
      have eR : (pairData c (j + 1)).aIn a = [] := by
        rw [pairData_aIn_succ]; split_ifs with h'
        · exact absurd h' h
        · rfl
      rw [eL, eR]; rfl

theorem ownView_of_isCopied_false (K : Fin (nPairs c)) (s : Sym c → Bool)
    {w : PairWire (pairData c K)} (h : isCopied w = false) : ownView K s w = pairView K s w := by
  unfold ownView pairView; rw [ownSym_of_isCopied_false K h]

theorem eval_v0Sym (J : Fin (nPairs c)) {s : Sym c → Bool} (hs : J.1 ≠ 0 → RecvAgree s (J.1 - 1))
    (a : (pairData c J).Y) (ctx : LabelCtx) :
    eval (v0Sym c J a ctx) s =
      eval ((pairData c J).v0 a) (Sum.elim (ownView J s) (prevView J.1 J.2 s)) := by
  unfold v0Sym PairData.v0
  rw [eval_add, eval_add, eval_lit, eval_lit, eval_rename, eval_aInSym J hs]
  simp only [Sum.elim_inl, Sum.elim_comp_inr]
  rw [ownView_of_isCopied_false J s rfl]
  rfl

theorem eval_labelSym (J : Fin (nPairs c)) {s : Sym c → Bool} (hs : J.1 ≠ 0 → RecvAgree s (J.1 - 1))
    (i : (pairData c J).T1) (p : Fin ((pairData c J).k1 i)) :
    eval (labelSym c J i p) s =
      eval ((pairData c J).labelVal1 i p) (Sum.elim (ownView J s) (prevView J.1 J.2 s)) := by
  unfold labelSym PairData.labelVal1
  rcases h : (pairData c J).side ((pairData c J).wire1 i p) with _ | _ | _
  · exact eval_v0Sym J hs _ _
  · rw [eval_lit, eval_lit]; simp only [Sum.elim_inl]
    rw [ownView_of_isCopied_false J s rfl]; rfl
  · rw [eval_lit, eval_lit]; simp only [Sum.elim_inl]
    rw [ownView_of_isCopied_false J s rfl]; rfl

theorem eval_switchSymL (J : Fin (nPairs c)) {s : Sym c → Bool} (hs : J.1 ≠ 0 → RecvAgree s (J.1 - 1))
    (l : Lit (pairData c J)) (q : Fin l.t) :
    eval (switchSymL c J l q) s =
      eval (l.slots q).switch (Sum.elim (ownView J s) (prevView J.1 J.2 s)) := by
  cases l with
  | beta1 a =>
    simp only [switchSymL, Lit.slots, Slot.switch, eval_lit, Sum.elim_inl]
    rw [ownView_of_isCopied_false J s rfl]; rfl
  | erase a => rfl
  | alpha2 a =>
    simp only [switchSymL, Lit.slots, Slot.switch, eval_lit, Sum.elim_inl]
    rw [ownView_of_isCopied_false J s rfl]; rfl
  | pair i1 T u =>
    change Fin 2 at q
    fin_cases q <;> rfl
  | edge i1 T u v p =>
    change Fin 3 at q
    fin_cases q
    · rfl
    · rfl
    · exact eval_labelSym J hs i1 p

theorem eval_sum3 {α : Type*} (a b d : Poly α) (y : α → Bool) :
    eval (sum [a, b, d]) y = xor (eval a y) (xor (eval b y) (eval d y)) := by
  change eval (a ++ (b ++ (d ++ []))) y = _
  rw [eval_add, eval_add, eval_add]
  simp [eval]

/-- **The bridge to `lem:general-merge`** (design `merge_bank_eval`): when the
receivers of pair `J-1` read their heads, `D_combined^{(J)}` of the pass is
`D_combined(σ)` of `pairData c J` on the wires of pair `J` (copied wires read
as the parity of their copies), with `σ` the transcript of pair `J-1`. -/
theorem eval_dCombSym (J : Fin (nPairs c)) {s : Sym c → Bool} (hs : J.1 ≠ 0 → RecvAgree s (J.1 - 1)) :
    eval (dCombSym c J) s =
      eval ((pairData c J).evalPrev (prevView J.1 J.2 s) (pairData c J).dComb) (ownView J s) := by
  rw [eval_evalPrev]
  unfold dCombSym PairData.dComb
  rw [eval_sum3, eval_sum3]
  congr 1
  · apply eval_sum_map_congr
    intro x _
    rw [eval_mul, eval_mul, eval_labelSym J hs, eval_rename, eval_rename]
    rfl
  congr 1
  · apply eval_sum_map_congr
    intro z _
    rw [eval_mul, eval_mul, eval_rename, eval_rename]
    refine congrArg₂ (· && ·) (eval_switchSymL J hs _ _) ?_
    apply eval_congr
    intro t ht w hw
    obtain ⟨r, rfl⟩ := mem_edgePoly ht hw
    exact (ownView_of_isCopied_false J s rfl).symm
  · apply eval_sum_map_congr
    intro a _
    rw [eval_mul, eval_mul, eval_v0Sym J hs, eval_lit, eval_lit]
    rfl

/-- Merged block `J` on the positions: `D_combined^{(J)}` and the retired-frame
writer of pair `J-1`. -/
theorem eval_symBank (J : Fin (nPairs c)) (s : Sym c → Bool) :
    eval (symBank c J) s = xor (eval (dCombSym c J) s)
      (if _h : J.1 = 0 then false else eval (retWriter c ⟨J.1 - 1, by omega⟩) s) := by
  unfold symBank
  rw [eval_add]
  split <;> rfl

end Eval

/-! ## Sites -/

section Sites

variable (c : ActiveChain)

/-- The monomial count `L'` of the merged chain is the length of the
unsimplified expansion of the symbolic banks (copies expanded). -/
theorem merge_sites : (mergeChain c).sites =
    ((symBanks c).map fun p => (p.map fun t => (t.map fun s => (toPos c s).length).prod).sum).sum := by
  change ((mergeBanks c).map List.length).sum = _
  unfold mergeBanks
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact length_subst _ _

end Sites




end

end DepthReduction.Manuscript.Merge
