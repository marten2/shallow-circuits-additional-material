module

public import DepthReduction.Manuscript.MergePass
public import DepthReduction.Manuscript.Elimination
public import DepthReduction.Manuscript.MergeCount

/-! # Constant-depth compression of Hadamard–diagonal chains (`thm:hd-compression`)

The iteration of `lem:pass-compose` in the manuscript
(arXiv v1, `counting.tex`, `sec:passes`, `thm:hd-compression`).

## Construction

* **One round** (`onePass`, `roundPass`): the `Y_ro` elimination of
  `sec:shared-port` (`Elim.elimPass`, a pass of its own) followed by one merge pass (`Merge.mergePass`, `lem:pass-compose`),
  joined by `Paper.Composition.Pass.append`. The paper folds the elimination's
  fanout into the merge pass's `C_in`/`C_out`; after composition this is the
  same circuit.
* **The rounds** (`states`): `states s₀ 0 = s₀`, `states s₀ (i+1) =
  onePass (states s₀ i)`.
* **The number of rounds** (`nRounds m k₀`): `Bounds.passes m` (the paper's
  `J`: `0` if `m ≤ 4`, else the least `J` with `m_J ≤ 4`), except that one
  round is forced when `m ≤ 4` and `k₀ > 12`: the Lean
  terminal compiler `PaperCompiled.certified_retained_banks` needs degree
  `≤ 12`. In the Clifford+`T` application `k₀ ≤ 4`, so `nRounds = passes`.

## Results

* `roundPass_spec` (`lem:pass-compose` for one round): Clifford exteriors,
  preparation depth `≤ mergePrepBound (max k 10)` (unpreparation
  `≤ 4 · mergePrepBound (max k 10)`), fresh width `≤ (k + Kw k) L a`; the
  next chain is an HD chain with `pairCount m` banks, degree `≤ 10` and
  `L' ≤ K L a^5` (`onePass_spec`).
* `onePass_incidence`: `a' ≤ K a^4 (+1)` from a tagging of the merge pass
  (`PassTagging`). The incidence half of `lem:count` itself is proved
  unconditionally, by counting the occurrences of each cut wire, in
  `Manuscript.MainAuxIncidence` (`Merge.Inc.merge_incidence_le`), for the
  per-(terminal target, sending monomial) receivers of `Manuscript.MergeChain`
  (`Receiver.retM`); `Assembly.roundsIncidence_all` discharges
  `RoundsIncidence` below for every run (that module imports this one).
* `hd_compression_core` (`thm:hd-compression`, **unconditional** part): after
  `n = nRounds m k₀` rounds the chain is `Bounded` (at most four blocks,
  degree `≤ 12`), the composed passes are Clifford with preparation depth
  `≤ max (seed) (mergePrepBound (max k₀ 10))` and unpreparation depth
  `≤ max (seed) (4 · mergePrepBound (max k₀ 10))` (`h_*(k₀)`, independent of
  `m, L₀, a₀`), and the fresh width is `≤ Σ_{i<n} (k* + Kw k*) L_i a_i`,
  `k* = max k₀ 10`.
* `hd_compression` (`thm:hd-compression`, chain form, **unconditional**, weaker
  sizes): from the monomial half of `lem:count` and `a ≤ L + 1`
  (`incidence_le_sites_succ`, `weak_envelope`), with `Y = K (L₀ + 1)`,
  `E = (m+2)^3` (`6^n ≤ (m+2)^3`, `nRounds_cube`): `K (L_n + 1) ≤ Y^E`, `a_n ≤ L_n + 1`, fresh width
  `≤ n (k* + Kw k*) Y^{2E}`. `hd_compression_clean` (compiled form,
  **unconditional**): the clean constant-depth program from
  `PaperCompiled.certified_retained_banks`, of depth
  `≤ max (seed) (mergePrepBound k*) + max (seed) (4 · mergePrepBound k*)
  + compiledDepthBound 4` and width
  `≤ 488 ((n (k* + Kw k*) + 13)(w₀ + 1))^2 Y^{4E} = poly(w₀) 2^{O((m+1)^3 log L₀)}`.
  This is weaker than the paper's `poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}`.
* `hd_compression_of_incidence`, `hd_compression_clean_of_incidence`
  (`thm:hd-compression` with the **paper's bounds**, conditional on the
  incidence half of `lem:count` along the rounds, `RoundsIncidence`, implied by
  `RoundsTagged`): with `B = K (a₀ + 1)`, `K = max (Kc k₀) (Kc 10) + 1`,
  `L_n ≤ L₀ B^{2(m+1)^2+4}`, `K a_n ≤ B^{(m+1)^2+3}`, fresh width
  `≤ n (k* + Kw k*) L₀ B^{(m+1)^2+3}`, compiled width
  `≤ 488 ((n (k* + Kw k*) + 13)(w₀ + L₀))^2 B^{2(2(m+1)^2+4)}
  = poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}`.
  **Status of the hypothesis:** `RoundsIncidence` holds for every run
  (`Assembly.roundsIncidence_all`, from `Merge.Inc.merge_incidence_le`), so
  `Assembly.hd_compression_paper` / `Assembly.hd_compression_clean_paper` are
  `thm:hd-compression` with the paper's bounds and no further hypothesis.
  Inside this module it is proved only in degenerate cases (`n = 0`,
  `roundsIncidence_zero`; `L₀ = 0`, `roundsIncidence_of_sites_zero`).
* `hd_compression_of_tagging`: the paper-strength form from a tagging of the
  merge passes of the run (`RoundsTagged`); superseded by the unconditional
  forms above.

**History.** An earlier `Manuscript.MergeChain` read each retired `m_1` frame
through one receiver per terminal target; for it the incidence could grow to
`Θ(L)` in one pass (machine-checked counterexample), which
is why `hd_compression`/`hd_compression_clean` (weaker sizes, from
`a ≤ L + 1`: `L_{j+1} + 1 ≤ K (L_j + 1)^6` over `n ≈ log₂ m` rounds,
exponent `6^n ≤ (m+2)^3`) exist.

The Lean depth bound does not count the exterior Cliffords per pass (they are
recompiled once by `certified_retained_banks`), and the incidence `a` is the two-sided degree plus one in Lean"), which is
why the base is `K (a₀ + 1)` and no hypothesis `a₀ ≥ 2` is needed.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Compression

open Circuit Bank TerminalChain Paper.Composition Merge Elim

noncomputable section

/-! ## One round: elimination, then one merge pass -/

section Round

variable (s : RoundState)

/-- The round state after one round (`Y_ro` elimination, then one merge pass). -/
def onePass (s : RoundState) : RoundState := mergeEmitter.advance (elimEmitter.advance s)

theorem onePass_chain : (onePass s).chain = mergeChain (elimChain s.chain) := rfl

/-- **One round** of `thm:hd-compression`: the elimination pass followed by the
merge pass (`lem:pass-compose`), as one `Paper.Composition.Pass`. -/
def roundPass (h : IsHD s.chain) : Paper.Composition.Pass s.model (onePass s).model :=
  (elimPass s h).append (mergePass (elimEmitter.advance s) (elim_isHD h) elim_noReadOnly)

/-- The merge pass of a round is tagged (`lem:count`, the paper's per-monomial
receivers): the hypothesis under which Lean proves the incidence half
`a' ≤ K a^4` (`Merge.merge_incidence_le_of_tagging`). -/
def PassTagging (k : ℕ) : Prop :=
  Nonempty (Tagging (oldStage (elimChain s.chain)) (newStage (mergeChain (elimChain s.chain)))
    (roles k))

variable {s}

theorem roundPass_cliffords (h : IsHD s.chain) : (roundPass s h).cliffords :=
  Pass.append_cliffords _ _ (elimPass_cliffords s h) (mergePass_cliffords _ _)

theorem roundPass_prep (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    depth (roundPass s h).prep ≤ mergePrepBound (max k 10) := by
  change depth (parallel (elimPass s h).prep (mergePass _ _ _).prep) ≤ _
  rw [parallel_depth, elimPass_prepDepth]
  exact max_le (Nat.zero_le _) (mergePass_prepDepth (s := elimEmitter.advance s) _ _ (elim_degree hk))

theorem roundPass_unprep (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    depth (roundPass s h).unprep ≤ 4 * mergePrepBound (max k 10) := by
  change depth (parallel (elimPass s h).unprep (mergePass _ _ _).unprep) ≤ _
  rw [parallel_depth, elimPass_unprepDepth]
  exact max_le (Nat.zero_le _)
    (mergePass_unprepDepth (s := elimEmitter.advance s) _ _ (elim_degree hk))

/-- The fresh width of one round: `k L` copies of the elimination and
`Kw k · L · a` wires of the merge pass. -/
theorem roundPass_width (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    Fintype.card (roundPass s h).resource.Wire ≤ (k + Kw k) * s.chain.sites * incidence s.chain := by
  change Fintype.card ((elimPass s h).resource.Wire ⊕ (mergePass _ _ _).resource.Wire) ≤ _
  rw [Fintype.card_sum]
  have e := elimPass_width s h hk
  have m := mergePass_width (s := elimEmitter.advance s) (elim_isHD h) elim_noReadOnly
    (elim_degree hk)
  rw [advance_chain, elim_sites, elim_incidence] at m
  have ha := one_le_incidence s.chain
  have : k * s.chain.sites ≤ k * s.chain.sites * incidence s.chain := Nat.le_mul_of_pos_right _ ha
  calc _ ≤ k * s.chain.sites * incidence s.chain + Kw k * s.chain.sites * incidence s.chain := by
        omega
    _ = _ := by ring

/-- **The next chain of one round** (`lem:pass-compose`(b), `lem:count`
monomial half): an HD chain with `pairCount m` banks, degree `≤ 10` and
`L' ≤ Kc k · L · a^5`. -/
theorem onePass_spec (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    IsHD (onePass s).chain ∧ DegreeLE (onePass s).chain 10 ∧
      (onePass s).chain.banks.length = pairCount s.chain.banks.length ∧
      (onePass s).chain.sites ≤ Kc k * s.chain.sites * incidence s.chain ^ 5 := by
  refine ⟨merge_IsHD _, merge_degree _, ?_, ?_⟩
  · rw [onePass_chain, merge_length, elim_length]
  · have := merge_sites_le_Kc (elim_isHD h) elim_noReadOnly (elim_degree hk)
    rwa [elim_sites, elim_incidence] at this

/-- **The incidence half of `lem:count`** for one round, from a tagging of its
merge pass: `a' ≤ Kc k · a^4 + 1`. -/
theorem onePass_incidence {k : ℕ} (hT : PassTagging s k) :
    incidence (onePass s).chain ≤ Kc k * incidence s.chain ^ 4 + 1 := by
  obtain ⟨T⟩ := hT
  have := merge_incidence_le_of_tagging T
  rwa [elim_incidence] at this

/-- `lem:pass-compose` for one round, all parts. -/
theorem roundPass_spec (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    (roundPass s h).cliffords ∧
      depth (roundPass s h).prep ≤ mergePrepBound (max k 10) ∧
      depth (roundPass s h).unprep ≤ 4 * mergePrepBound (max k 10) ∧
      Fintype.card (roundPass s h).resource.Wire ≤ (k + Kw k) * s.chain.sites * incidence s.chain ∧
      IsHD (onePass s).chain ∧ DegreeLE (onePass s).chain 10 ∧
      (onePass s).chain.banks.length = pairCount s.chain.banks.length ∧
      (onePass s).chain.sites ≤ Kc k * s.chain.sites * incidence s.chain ^ 5 :=
  ⟨roundPass_cliffords h, roundPass_prep h hk, roundPass_unprep h hk, roundPass_width h hk,
    onePass_spec h hk⟩

end Round

/-! ## The constants -/

section Constants

theorem Kc_max (k : ℕ) : Kc (max k 10) = Kc k := by
  unfold Kc roles; rw [max_assoc, max_self]

theorem Kc_ten_le (k : ℕ) : Kc 10 ≤ Kc k := by
  rw [← Kc_max k]; exact Kc_mono (le_max_right _ _)

/-- The per-pass constant of `thm:hd-compression`, `K = max (Kc k₀) (Kc 10) + 1`
(design §13), which equals `Kc k₀ + 1`. -/
def bigK (k₀ : ℕ) : ℕ := max (Kc k₀) (Kc 10) + 1

theorem bigK_eq (k₀ : ℕ) : bigK k₀ = Kc k₀ + 1 := by
  unfold bigK; rw [max_eq_left (Kc_ten_le k₀)]

theorem one_le_bigK (k₀ : ℕ) : 1 ≤ bigK k₀ := by unfold bigK; omega

/-- The number of rounds: `Bounds.passes m`, except one forced round when
`m ≤ 4` and `k₀ > 12`. -/
def nRounds (m k₀ : ℕ) : ℕ := if passes m = 0 ∧ 12 < k₀ then 1 else passes m

theorem passes_eq_zero_iff (m : ℕ) : passes m = 0 ↔ m ≤ 4 := by
  constructor
  · intro h
    by_contra hm
    rw [passes, ite_eq_right hm] at h
    omega
  · intro h; rw [passes, ite_eq_left h]

/-- After `nRounds m k₀` rounds at most four blocks remain. -/
theorem nRounds_length (m k₀ : ℕ) : pairCount^[nRounds m k₀] m ≤ 4 := by
  unfold nRounds
  split_ifs with h
  · have := (passes_eq_zero_iff m).1 h.1
    simp only [Function.iterate_one]; unfold pairCount; omega
  · exact final_banks m

/-- `4^n ≤ (m+1)^2 + 3` (`passes_square`; the forced round adds the `+3`). -/
theorem nRounds_square (m k₀ : ℕ) : 4 ^ nRounds m k₀ ≤ (m + 1) ^ 2 + 3 := by
  unfold nRounds
  split_ifs with h
  · have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    norm_num; omega
  · have := passes_square m; omega

/-- With no round, the initial chain is already short and of degree `≤ 12`. -/
theorem nRounds_eq_zero {m k₀ : ℕ} (h : nRounds m k₀ = 0) : m ≤ 4 ∧ k₀ ≤ 12 := by
  unfold nRounds at h
  split_ifs at h with h'
  · rw [passes_eq_zero_iff] at h
    refine ⟨h, ?_⟩
    by_contra hk
    exact h' ⟨(passes_eq_zero_iff m).2 h, by omega⟩

end Constants

/-! ## Iterating the rounds -/

section Iterate

variable (s₀ : RoundState)

/-- The round states: `states s₀ i` is the state after `i` rounds. -/
def states : ℕ → RoundState
  | 0 => s₀
  | i + 1 => onePass (states i)

variable {s₀}

theorem states_succ (i : ℕ) : states s₀ (i + 1) = onePass (states s₀ i) := rfl

theorem states_isHD (h₀ : IsHD s₀.chain) : ∀ i, IsHD (states s₀ i).chain
  | 0 => h₀
  | _ + 1 => merge_IsHD _

theorem states_degree {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀) :
    ∀ i, DegreeLE (states s₀ i).chain (max k₀ 10)
  | 0 => hk₀.mono (le_max_left _ _)
  | _ + 1 => (merge_degree _).mono (le_max_right _ _)

theorem states_length : ∀ i, (states s₀ i).chain.banks.length = pairCount^[i] s₀.chain.banks.length
  | 0 => rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply', ← states_length i, states_succ, onePass_chain, merge_length,
        elim_length]

/-- The rounds of `thm:hd-compression`, as passes between consecutive states. -/
def rounds (h₀ : IsHD s₀.chain) (n : ℕ) (i : Fin n) :
    Paper.Composition.Pass (states s₀ i).model (states s₀ (i + 1)).model :=
  roundPass (states s₀ i) (states_isHD h₀ i)

/-! ### The incidence half of `lem:count` along the rounds (hypotheses) -/

/-- The rounds' merge passes are tagged (`PassTagging`, with the role count
`roles k₀` of the first pass, which bounds that of every later pass of degree
`≤ 10`).

Lean proves `RoundsTagged` only in degenerate cases (`n = 0`; `L₀ = 0`,
`roundsTagged_of_sites_zero`); it is not needed any more, since
`RoundsIncidence` holds for every run (`Assembly.roundsIncidence_all`). -/
def RoundsTagged (s₀ : RoundState) (n k₀ : ℕ) : Prop := ∀ i < n, PassTagging (states s₀ i) k₀

/-- The incidence half of `lem:count` (`a' ≤ K a^4`; Lean: `Kc k₀ · a^4 + 1`)
along the first `n` rounds: the hypothesis of the paper-strength width bounds
of `hd_compression_of_incidence`. It is implied by `RoundsTagged`, and it
holds for every run (`Assembly.roundsIncidence_all`, from
`Merge.Inc.merge_incidence_le` in `Manuscript.MainAuxIncidence`). -/
def RoundsIncidence (s₀ : RoundState) (n k₀ : ℕ) : Prop :=
  ∀ i < n, incidence (states s₀ (i + 1)).chain ≤ Kc k₀ * incidence (states s₀ i).chain ^ 4 + 1

theorem RoundsTagged.roundsIncidence {n k₀ : ℕ} (h : RoundsTagged s₀ n k₀) :
    RoundsIncidence s₀ n k₀ :=
  fun i hi => onePass_incidence (h i hi)

theorem roundsIncidence_zero (k₀ : ℕ) : RoundsIncidence s₀ 0 k₀ := fun _ hi => absurd hi (by omega)

/-! ### Degenerate instances of the hypotheses

With `L₀ = 0` every round has no monomial, so the hypotheses `RoundsIncidence`
and `RoundsTagged` hold for every number of rounds. This only shows that they
are consistent with `n ≥ 1`; for `L₀ ≥ 1` Lean proves neither for the current
`Manuscript.MergeChain`. -/

/-- With no monomial, every round has no monomial (`L' ≤ K L a^5`). -/
theorem states_sites_zero (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀)
    (hL : s₀.chain.sites = 0) : ∀ i, (states s₀ i).chain.sites = 0
  | 0 => hL
  | i + 1 => by
    have := (onePass_spec (states_isHD h₀ i) (states_degree hk₀ i)).2.2.2
    rw [states_sites_zero h₀ hk₀ hL i] at this
    rw [states_succ]; simpa using this

/-- A round whose result has no monomial is tagged (the tag of an empty set). -/
theorem passTagging_of_sites_zero {s : RoundState} {k : ℕ} (h : (onePass s).chain.sites = 0) :
    PassTagging s k := by
  have : IsEmpty (newStage (mergeChain (elimChain s.chain))).Site := by
    rw [← Fintype.card_eq_zero_iff, card_newStage]; exact h
  exact ⟨⟨Function.Embedding.ofIsEmpty, fun v => isEmptyElim v, fun v => isEmptyElim v⟩⟩

theorem roundsTagged_of_sites_zero (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀)
    (hL : s₀.chain.sites = 0) (n : ℕ) : RoundsTagged s₀ n k₀ := fun i _ =>
  passTagging_of_sites_zero (states_sites_zero h₀ hk₀ hL (i + 1))

theorem roundsIncidence_of_sites_zero (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀)
    (hL : s₀.chain.sites = 0) (n : ℕ) : RoundsIncidence s₀ n k₀ :=
  (roundsTagged_of_sites_zero h₀ hk₀ hL n).roundsIncidence

/-- The parameter sequence `(a_j, L_j)` of the rounds, frozen after round `n`,
as a `DepthReduction.Counts` record with constant `bigK k₀`
(`lem:pass-compose`(b) iterated), under the incidence half of `lem:count`. -/
def stateCounts (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀) (n : ℕ)
    (hinc : RoundsIncidence s₀ n k₀) : DepthReduction.Counts (bigK k₀) where
  incidence j := incidence (states s₀ (min j n)).chain
  sites j := (states s₀ (min j n)).chain.sites
  pair_incidence j := by
    have hK := one_le_bigK k₀
    by_cases hj : j < n
    · rw [min_eq_left (show j + 1 ≤ n by omega), min_eq_left hj.le]
      have := hinc j hj
      have ha := one_le_incidence (states s₀ j).chain
      have h4 : 1 ≤ incidence (states s₀ j).chain ^ 4 := Nat.one_le_pow _ _ ha
      rw [bigK_eq]
      nlinarith
    · rw [min_eq_right (show n ≤ j + 1 by omega), min_eq_right (show n ≤ j by omega)]
      have ha := one_le_incidence (states s₀ n).chain
      calc incidence (states s₀ n).chain
          ≤ incidence (states s₀ n).chain ^ 4 := Nat.le_self_pow (by norm_num) _
        _ ≤ _ := Nat.le_mul_of_pos_left _ hK
  pair_sites j := by
    have hK := one_le_bigK k₀
    by_cases hj : j < n
    · rw [min_eq_left (show j + 1 ≤ n by omega), min_eq_left hj.le, states_succ]
      have := (onePass_spec (states_isHD h₀ j) (states_degree hk₀ j)).2.2.2
      rw [Kc_max] at this
      refine this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
      rw [bigK_eq]; omega
    · rw [min_eq_right (show n ≤ j + 1 by omega), min_eq_right (show n ≤ j by omega)]
      have h5 : 1 ≤ incidence (states s₀ n).chain ^ 5 :=
        Nat.one_le_pow _ _ (one_le_incidence _)
      calc (states s₀ n).chain.sites
          ≤ bigK k₀ * (states s₀ n).chain.sites := Nat.le_mul_of_pos_left _ hK
        _ ≤ _ := Nat.le_mul_of_pos_right _ h5

/-- The envelopes along the rounds (`Counts.envelopes` for `stateCounts`):
`K a_j ≤ B^{4^j}` and `L_j ≤ L₀ B^{2(4^j - 1)}`, `B = K (a₀ + 1)`, under the
incidence half of `lem:count`. -/
theorem round_envelope (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀) (n : ℕ)
    (hinc : RoundsIncidence s₀ n k₀) {j : ℕ} (hj : j ≤ n) :
    bigK k₀ * incidence (states s₀ j).chain ≤ (bigK k₀ * (incidence s₀.chain + 1)) ^ (4 ^ j) ∧
      (states s₀ j).chain.sites ≤
        s₀.chain.sites * (bigK k₀ * (incidence s₀.chain + 1)) ^ (2 * (4 ^ j - 1)) := by
  have := (stateCounts h₀ hk₀ n hinc).envelopes (one_le_bigK k₀) j
  simp only [stateCounts, min_eq_left hj, Nat.zero_min] at this
  exact this

/-! ### An unconditional envelope (from `a ≤ L + 1`) -/

/-- The occurrence graph has at most `L` vertices, so `a ≤ L + 1`. -/
theorem incidence_le_sites_succ (c : ActiveChain) : incidence c ≤ c.sites + 1 := by
  have : (OccurrenceGraph.graph c.banks c.cut).degree ≤ c.sites := by
    apply Finset.sup_le
    intro v _
    exact (Finset.card_le_univ _).trans (card_site (c := c)).le
  unfold incidence; omega

theorem two_le_bigK (k₀ : ℕ) : 2 ≤ bigK k₀ := by
  rw [bigK_eq]; have := Kc_pos k₀; omega

/-- **Unconditional envelope.** With `a_j ≤ L_j + 1` in place of the incidence
half of `lem:count`, the monomial half alone gives
`K (L_j + 1) ≤ (K (L₀ + 1))^{6^j}`. -/
theorem weak_envelope (h₀ : IsHD s₀.chain) {k₀ : ℕ} (hk₀ : DegreeLE s₀.chain k₀) :
    ∀ j, bigK k₀ * ((states s₀ j).chain.sites + 1) ≤
      (bigK k₀ * (s₀.chain.sites + 1)) ^ (6 ^ j)
  | 0 => by simp [states]
  | j + 1 => by
    have ih := weak_envelope h₀ hk₀ j
    set K := bigK k₀ with hKdef
    set y := (states s₀ j).chain.sites + 1 with hy
    have hK2 : 2 ≤ K := two_le_bigK k₀
    have hy1 : 1 ≤ y := by omega
    have hstep := (onePass_spec (states_isHD h₀ j) (states_degree hk₀ j)).2.2.2
    rw [Kc_max] at hstep
    have ha := incidence_le_sites_succ (states s₀ j).chain
    have hKc : Kc k₀ ≤ K := by rw [hKdef, bigK_eq]; omega
    have hL : (states s₀ (j + 1)).chain.sites ≤ K * y ^ 6 := by
      rw [states_succ]
      calc _ ≤ Kc k₀ * (states s₀ j).chain.sites * incidence (states s₀ j).chain ^ 5 := hstep
        _ ≤ K * y * y ^ 5 :=
            Nat.mul_le_mul (Nat.mul_le_mul hKc (by omega)) (Nat.pow_le_pow_left ha 5)
        _ = K * y ^ 6 := by ring
    have hP : 1 ≤ y ^ 6 := Nat.one_le_pow _ _ hy1
    have hK4 : 2 ≤ K ^ 4 := le_trans hK2 (Nat.le_self_pow (by norm_num) K)
    have hKK : K ≤ K ^ 2 * y ^ 6 :=
      calc K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
        _ ≤ K ^ 2 * y ^ 6 := Nat.le_mul_of_pos_right _ hP
    calc K * ((states s₀ (j + 1)).chain.sites + 1) ≤ K * (K * y ^ 6 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = K ^ 2 * y ^ 6 + K := by ring
      _ ≤ 2 * (K ^ 2 * y ^ 6) := by omega
      _ ≤ K ^ 4 * (K ^ 2 * y ^ 6) := Nat.mul_le_mul_right _ hK4
      _ = (K * y) ^ 6 := by ring
      _ ≤ ((K * (s₀.chain.sites + 1)) ^ (6 ^ j)) ^ 6 := Nat.pow_le_pow_left ih 6
      _ = _ := by rw [← pow_mul, pow_succ]

/-- `6^n ≤ ((m+1)^2 + 3)^2` for the number of rounds. -/
theorem nRounds_six (m k₀ : ℕ) : 6 ^ nRounds m k₀ ≤ ((m + 1) ^ 2 + 3) ^ 2 := by
  calc 6 ^ nRounds m k₀ ≤ 16 ^ nRounds m k₀ := Nat.pow_le_pow_left (by norm_num) _
    _ = (4 ^ nRounds m k₀) ^ 2 := by
        rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (nRounds_square m k₀) 2

/-- `2^n ≤ m + 2` for the number of rounds (`4^n ≤ (m+1)^2 + 3 ≤ (m+2)^2`). -/
theorem nRounds_two (m k₀ : ℕ) : 2 ^ nRounds m k₀ ≤ m + 2 := by
  have h := nRounds_square m k₀
  have h2 : (2 ^ nRounds m k₀) ^ 2 ≤ (m + 2) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : (m + 1) ^ 2 + 3 ≤ (m + 2) ^ 2 := by ring_nf; omega
    omega
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

/-- `6^n ≤ (m+2)^3` for the number of rounds (`6 ≤ 2^3`): the exponent of the
unconditional envelope is cubic in `m`. -/
theorem nRounds_cube (m k₀ : ℕ) : 6 ^ nRounds m k₀ ≤ (m + 2) ^ 3 := by
  calc 6 ^ nRounds m k₀ ≤ 8 ^ nRounds m k₀ := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ nRounds m k₀) ^ 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (nRounds_two m k₀) 3

end Iterate

/-! ## `thm:hd-compression` -/

section Theorem

/-- **`thm:hd-compression`, unconditional core.** Let `s₀` be a round state
whose chain `V` is an HD chain (`def:hd-chain`) with `m` blocks and degree
`≤ k₀`, reached from `x` by the Clifford passes `seed`. After
`n = nRounds m k₀` rounds (`Y_ro` elimination and one merge pass each) the
chain is `Bounded` (at most four blocks, degree `≤ 12`), and the passes from
`x` compose into one Clifford chain `ch` with preparation depth
`≤ max (seed) (mergePrepBound k*)` and unpreparation depth
`≤ max (seed) (4 · mergePrepBound k*)`, `k* = max k₀ 10` (independent of `m`,
`L₀`, `a₀`), and fresh width `Σ_ch ≤ Σ_seed + Σ_{i<n} (k* + Kw k*) L_i a_i`
(`W = w₀ + Σ_j O(L_j a_j)`). No hypothesis on the incidence is needed. -/
theorem hd_compression_core {x : Active} (s₀ : RoundState) (seed : Chain x s₀.model)
    (hs : seed.cliffords) (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let k' := max k₀ 10
    ∃ ch : Chain x (states s₀ n).model,
      ch.cliffords ∧ (states s₀ n).chain.Bounded ∧
      ch.prepDepths.foldr max 0 ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') ∧
      ch.unprepDepths.foldr max 0 ≤
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') ∧
      ch.resourceWidths.sum ≤ seed.resourceWidths.sum +
        ∑ i : Fin n, (k' + Kw k') * (states s₀ i).chain.sites * incidence (states s₀ i).chain := by
  intro m n k'
  have hkk : mergePrepBound (max (max k₀ 10) 10) = mergePrepBound k' := by
    rw [max_assoc, max_self]
  obtain ⟨ch, hcl, hP, hU, hW⟩ := buildWith (states s₀) seed hs
    (max (seed.prepDepths.foldr max 0) (mergePrepBound k'))
    (max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k'))
    (le_max_left _ _) (le_max_left _ _) n (rounds h₀ n)
    (fun i => roundPass_cliffords _)
    (fun i => ((roundPass_prep _ (states_degree hk₀ i)).trans hkk.le).trans (le_max_right _ _))
    (fun i => ((roundPass_unprep _ (states_degree hk₀ i)).trans
      (Nat.mul_le_mul_left 4 hkk.le)).trans (le_max_right _ _))
  refine ⟨ch, hcl, ?_, hP, hU, ?_⟩
  · -- `Bounded`
    have hlen : (states s₀ n).chain.banks.length ≤ 4 := by
      rw [states_length]; exact nRounds_length m k₀
    refine ⟨hlen, ?_⟩
    change DegreeLE (states s₀ (nRounds m k₀)).chain 12
    rcases Nat.eq_zero_or_pos (nRounds m k₀) with h | h
    · rw [h]; exact hk₀.mono (nRounds_eq_zero h).2
    · obtain ⟨j, hj⟩ : ∃ j, nRounds m k₀ = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
      rw [hj]; exact (merge_degree _).mono (by norm_num)
  · rw [hW]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun (i : Fin n) _ =>
      roundPass_width (s := states s₀ i) (states_isHD h₀ i) (states_degree hk₀ i)) _

/-- **`thm:hd-compression`** (chain form, unconditional). Everything of
`hd_compression_core`, with the sizes bounded from the monomial half of
`lem:count` alone (`a ≤ L + 1` in place of `a' ≤ K a^4`): with
`Y = K (L₀ + 1)`, `K = bigK k₀`, `E = (m+2)^3` (`6^n ≤ E`, `nRounds_cube`),
* `K (L_n + 1) ≤ Y^E` and `a_n ≤ L_n + 1`;
* fresh width `Σ_ch ≤ Σ_seed + n (k* + Kw k*) Y^{2E}`.

This is weaker than the paper's `poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}`: it is
`2^{O((m+1)^3 log L₀)}`. The paper-strength bounds are
`hd_compression_of_incidence`, under the incidence half of `lem:count`, which
Lean cannot prove for the current `Manuscript.MergeChain` (see the module
docstring). -/
theorem hd_compression {x : Active} (s₀ : RoundState) (seed : Chain x s₀.model)
    (hs : seed.cliffords) (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let K := bigK k₀
    let Y := K * (s₀.chain.sites + 1)
    let E := (m + 2) ^ 3
    let k' := max k₀ 10
    ∃ ch : Chain x (states s₀ n).model,
      ch.cliffords ∧ (states s₀ n).chain.Bounded ∧
      ch.prepDepths.foldr max 0 ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') ∧
      ch.unprepDepths.foldr max 0 ≤
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') ∧
      K * ((states s₀ n).chain.sites + 1) ≤ Y ^ E ∧
      incidence (states s₀ n).chain ≤ (states s₀ n).chain.sites + 1 ∧
      ch.resourceWidths.sum ≤ seed.resourceWidths.sum + n * (k' + Kw k') * Y ^ (2 * E) := by
  intro m n K Y E k'
  obtain ⟨ch, hcl, hBd, hP, hU, hW⟩ := hd_compression_core s₀ seed hs h₀ k₀ hk₀
  have hK : 1 ≤ K := one_le_bigK k₀
  have hY : 1 ≤ Y := Nat.mul_pos hK (by omega)
  have h6 : 6 ^ n ≤ E := nRounds_cube m k₀
  -- `L_j + 1 ≤ Y^E` for `j ≤ n`
  have hLj : ∀ j ≤ n, (states s₀ j).chain.sites + 1 ≤ Y ^ E := fun j hj =>
    calc (states s₀ j).chain.sites + 1 ≤ K * ((states s₀ j).chain.sites + 1) :=
          Nat.le_mul_of_pos_left _ hK
      _ ≤ Y ^ (6 ^ j) := weak_envelope h₀ hk₀ j
      _ ≤ Y ^ E := Nat.pow_le_pow_right hY
          ((Nat.pow_le_pow_right (by norm_num) hj).trans h6)
  refine ⟨ch, hcl, hBd, hP, hU, ?_, incidence_le_sites_succ _, ?_⟩
  · exact (weak_envelope h₀ hk₀ n).trans (Nat.pow_le_pow_right hY h6)
  · refine hW.trans (Nat.add_le_add_left ?_ _)
    have hterm : ∀ i : Fin n, (k' + Kw k') * (states s₀ i).chain.sites *
        incidence (states s₀ i).chain ≤ (k' + Kw k') * Y ^ (2 * E) := by
      intro i
      have hL := hLj i i.2.le
      have ha := incidence_le_sites_succ (states s₀ i).chain
      calc (k' + Kw k') * (states s₀ i).chain.sites * incidence (states s₀ i).chain
          ≤ (k' + Kw k') * Y ^ E * Y ^ E :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (ha.trans hL)
        _ = _ := by rw [two_mul, pow_add]; ring
    calc ∑ i : Fin n, (k' + Kw k') * (states s₀ i).chain.sites * incidence (states s₀ i).chain
        ≤ ∑ _i : Fin n, (k' + Kw k') * Y ^ (2 * E) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **`thm:hd-compression`** (chain form) **with the paper's bounds, under the
incidence half of `lem:count`** along the rounds (`RoundsIncidence`, implied by
`RoundsTagged`). Everything of `hd_compression_core`, and with
`B = K (a₀ + 1)`, `K = bigK k₀ = max (Kc k₀) (Kc 10) + 1`, `k* = max k₀ 10`:
* `L_n ≤ L₀ B^{2(m+1)^2+4}` and `K a_n ≤ B^{(m+1)^2+3}`;
* fresh width `Σ_ch ≤ Σ_seed + n (k* + Kw k*) L₀ B^{(m+1)^2+3}`.

The hypothesis holds for every run (`Assembly.roundsIncidence_all`); the
unconditional form is `Assembly.hd_compression_paper`. -/
theorem hd_compression_of_incidence {x : Active} (s₀ : RoundState) (seed : Chain x s₀.model)
    (hs : seed.cliffords) (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀)
    (hinc : RoundsIncidence s₀ (nRounds s₀.chain.banks.length k₀) k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let K := bigK k₀
    let B := K * (incidence s₀.chain + 1)
    let k' := max k₀ 10
    ∃ ch : Chain x (states s₀ n).model,
      ch.cliffords ∧ (states s₀ n).chain.Bounded ∧
      ch.prepDepths.foldr max 0 ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') ∧
      ch.unprepDepths.foldr max 0 ≤
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') ∧
      (states s₀ n).chain.sites ≤ s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4) ∧
      K * incidence (states s₀ n).chain ≤ B ^ ((m + 1) ^ 2 + 3) ∧
      ch.resourceWidths.sum ≤ seed.resourceWidths.sum +
        n * (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) := by
  intro m n K B k'
  have hK : 1 ≤ K := one_le_bigK k₀
  have hB : 1 ≤ B := Nat.mul_pos hK (by omega)
  have hsq : 4 ^ n ≤ (m + 1) ^ 2 + 3 := nRounds_square m k₀
  obtain ⟨ch, hcl, hBd, hP, hU, hW⟩ := hd_compression_core s₀ seed hs h₀ k₀ hk₀
  obtain ⟨haN, hLN⟩ := round_envelope h₀ hk₀ n hinc (j := n) le_rfl
  refine ⟨ch, hcl, hBd, hP, hU, ?_, ?_, ?_⟩
  · exact hLN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega)))
  · exact haN.trans (Nat.pow_le_pow_right hB hsq)
  · refine hW.trans (Nat.add_le_add_left ?_ _)
    have hterm : ∀ i : Fin n, (k' + Kw k') * (states s₀ i).chain.sites *
        incidence (states s₀ i).chain ≤
        (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) := by
      intro i
      obtain ⟨ha, hL⟩ := round_envelope h₀ hk₀ n hinc (j := i) i.2.le
      have hi : 4 * 4 ^ (i : ℕ) ≤ 4 ^ n := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) i.2
      have ha' : incidence (states s₀ i).chain ≤ B ^ (4 ^ (i : ℕ)) :=
        (Nat.le_mul_of_pos_left _ hK).trans ha
      calc (k' + Kw k') * (states s₀ i).chain.sites * incidence (states s₀ i).chain
          ≤ (k' + Kw k') * (s₀.chain.sites * B ^ (2 * (4 ^ (i : ℕ) - 1))) * B ^ (4 ^ (i : ℕ)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) ha'
        _ = (k' + Kw k') * (s₀.chain.sites * B ^ (2 * (4 ^ (i : ℕ) - 1) + 4 ^ (i : ℕ))) := by
            rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hB (by omega)))
    calc ∑ i : Fin n, (k' + Kw k') * (states s₀ i).chain.sites * incidence (states s₀ i).chain
        ≤ ∑ _i : Fin n, (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- `thm:hd-compression` with the paper's bounds from a tagging of the merge
passes of this run of rounds (`RoundsTagged`, the paper's six wire cases of
`lem:count` on the chains that actually occur). Superseded by
`Assembly.hd_compression_paper`, which needs no hypothesis (the incidence half
of `lem:count` is `Merge.Inc.merge_incidence_le`). -/
theorem hd_compression_of_tagging
    {x : Active} (s₀ : RoundState) (seed : Chain x s₀.model)
    (hs : seed.cliffords) (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀)
    (hT : RoundsTagged s₀ (nRounds s₀.chain.banks.length k₀) k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let K := bigK k₀
    let B := K * (incidence s₀.chain + 1)
    let k' := max k₀ 10
    ∃ ch : Chain x (states s₀ n).model,
      ch.cliffords ∧ (states s₀ n).chain.Bounded ∧
      ch.prepDepths.foldr max 0 ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') ∧
      ch.unprepDepths.foldr max 0 ≤
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') ∧
      (states s₀ n).chain.sites ≤ s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4) ∧
      K * incidence (states s₀ n).chain ≤ B ^ ((m + 1) ^ 2 + 3) ∧
      ch.resourceWidths.sum ≤ seed.resourceWidths.sum +
        n * (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) :=
  hd_compression_of_incidence s₀ seed hs h₀ k₀ hk₀ hT.roundsIncidence

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- The terminal compilation step shared by the compiled forms: a Clifford
chain to a `Bounded` final state whose fresh width exceeds the seed's by at
most `S` compiles (`PaperCompiled.certified_retained_banks`) into a clean
program of width `≤ 488 X^2` whenever `12 L_n + w₀ + S ≤ X`,
`w₀ = |s₀.old|`. -/
theorem clean_of_rounds (label : L → Paper.Restoration.Flags F) (p : Program L)
    (s₀ : RoundState) (seed : Chain (flagged label p) s₀.model) {n : ℕ}
    (ch : Chain (flagged label p) (states s₀ n).model) (hcl : ch.cliffords)
    (hBd : (states s₀ n).chain.Bounded) {S X : ℕ}
    (hW : ch.resourceWidths.sum ≤ seed.resourceWidths.sum + S)
    (hX : 12 * (states s₀ n).chain.sites + Fintype.card s₀.old.Wire + S ≤ X) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ ch.prepDepths.foldr max 0 + ch.unprepDepths.foldr max 0 + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 488 * X ^ 2 := by
  obtain ⟨a, q, hq, hd, hwid⟩ := certified_retained_banks label p (states s₀ n).chain hBd 4 hBd.1
    (states s₀ n).spectators ch hcl
  refine ⟨a, q, hq, hd, hwid.trans ?_⟩
  set Ln := (states s₀ n).chain.sites
  have e1 : Fintype.card (states s₀ n).old.Wire =
      Fintype.card L + Fintype.card F + 1 + ch.resourceWidths.sum := final_width label p ch
  have e0 : Fintype.card s₀.old.Wire = Fintype.card L + Fintype.card F + 1 +
      seed.resourceWidths.sum := final_width label p seed
  have e2 : Fintype.card (states s₀ n).spectators.Wire ≤ Fintype.card (states s₀ n).old.Wire := by
    change _ ≤ Fintype.card (_ ⊕ _); rw [Fintype.card_sum]; omega
  have hsize : 12 * Ln + Fintype.card (states s₀ n).spectators.Wire ≤ X := by omega
  have hLX : Ln ≤ X := by omega
  have hXX : X ≤ X ^ 2 := by rw [sq]; exact Nat.le_mul_self X
  have hsq : (12 * Ln + Fintype.card (states s₀ n).spectators.Wire) ^ 2 ≤ X ^ 2 :=
    Nat.pow_le_pow_left hsize 2
  omega

/-- **`thm:hd-compression`** (compiled form, unconditional): from a seed chain
of Clifford passes from the flagged program (`flagged label p`) to `s₀`, the
clean constant-depth program of `PaperCompiled.certified_retained_banks`
applied after `nRounds m k₀` rounds. Its depth is
`h_* = max (seed) (mergePrepBound k*) + max (seed) (4 · mergePrepBound k*) +
compiledDepthBound 4`, independent of `(m, L₀, a₀)`, and its width is
`≤ 488 ((n (k* + Kw k*) + 13)(w₀ + 1))^2 Y^{4E}`, `Y = K (L₀ + 1)`,
`E = (m+2)^3`, `w₀ = |s₀.old|` the width of `V`: this is
`poly(w₀) 2^{O((m+1)^3 log L₀)}`, weaker than the paper's
`poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}` (which is
`hd_compression_clean_of_incidence`, under the incidence half of
`lem:count`). -/
theorem hd_compression_clean (label : L → Paper.Restoration.Flags F) (p : Program L)
    (s₀ : RoundState) (seed : Chain (flagged label p) s₀.model) (hs : seed.cliffords)
    (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let Y := bigK k₀ * (s₀.chain.sites + 1)
    let E := (m + 2) ^ 3
    let k' := max k₀ 10
    let w₀ := Fintype.card s₀.old.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') +
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        488 * ((n * (k' + Kw k') + 13) * (w₀ + 1)) ^ 2 * Y ^ (4 * E) := by
  intro m n Y E k' w₀
  obtain ⟨ch, hcl, hBd, hP, hU, hLn, -, hW⟩ := hd_compression s₀ seed hs h₀ k₀ hk₀
  have hK : 1 ≤ bigK k₀ := one_le_bigK k₀
  have hY : 1 ≤ Y := Nat.mul_pos hK (by omega)
  have hW' : ch.resourceWidths.sum ≤
      seed.resourceWidths.sum + n * (k' + Kw k') * Y ^ (2 * E) := hW
  have hZ : 1 ≤ Y ^ (2 * E) := Nat.one_le_pow _ _ hY
  have hLnZ : (states s₀ n).chain.sites ≤ Y ^ (2 * E) := by
    have h1 : bigK k₀ * ((states s₀ n).chain.sites + 1) ≤ Y ^ E := hLn
    have h2 : Y ^ E ≤ Y ^ (2 * E) := Nat.pow_le_pow_right hY (by omega)
    have h3 : (states s₀ n).chain.sites + 1 ≤ bigK k₀ * ((states s₀ n).chain.sites + 1) :=
      Nat.le_mul_of_pos_left _ hK
    omega
  have hX : (n * (k' + Kw k') + 13) * (w₀ + 1) * Y ^ (2 * E) =
      n * (k' + Kw k') * (w₀ * Y ^ (2 * E)) + n * (k' + Kw k') * Y ^ (2 * E) +
        13 * (w₀ * Y ^ (2 * E)) + 13 * Y ^ (2 * E) := by ring
  have hw : w₀ ≤ w₀ * Y ^ (2 * E) := Nat.le_mul_of_pos_right _ hZ
  have hside : 12 * (states s₀ n).chain.sites + w₀ + n * (k' + Kw k') * Y ^ (2 * E) ≤
      (n * (k' + Kw k') + 13) * (w₀ + 1) * Y ^ (2 * E) := by
    rw [hX]; omega
  obtain ⟨a, q, hq, hd, hwid⟩ := clean_of_rounds label p s₀ seed ch hcl hBd hW' hside
  refine ⟨a, q, hq, hd.trans (Nat.add_le_add_right (Nat.add_le_add hP hU) _),
    hwid.trans (le_of_eq ?_)⟩
  rw [mul_pow, ← pow_mul, show 2 * E * 2 = 4 * E by ring]; ring

/-- **`thm:hd-compression`** (compiled form) **with the paper's width, under
the incidence half of `lem:count`** (`RoundsIncidence`): depth as in
`hd_compression_clean`, width
`≤ 488 ((n (k* + Kw k*) + 13)(w₀ + L₀))^2 B^{2(2(m+1)^2+4)}
= poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}`, `B = K (a₀ + 1)`. -/
theorem hd_compression_clean_of_incidence (label : L → Paper.Restoration.Flags F) (p : Program L)
    (s₀ : RoundState) (seed : Chain (flagged label p) s₀.model) (hs : seed.cliffords)
    (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀)
    (hinc : RoundsIncidence s₀ (nRounds s₀.chain.banks.length k₀) k₀) :
    let m := s₀.chain.banks.length
    let n := nRounds m k₀
    let B := bigK k₀ * (incidence s₀.chain + 1)
    let k' := max k₀ 10
    let w₀ := Fintype.card s₀.old.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ max (seed.prepDepths.foldr max 0) (mergePrepBound k') +
        max (seed.unprepDepths.foldr max 0) (4 * mergePrepBound k') + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        488 * ((n * (k' + Kw k') + 13) * (w₀ + s₀.chain.sites)) ^ 2 *
          B ^ (2 * (2 * (m + 1) ^ 2 + 4)) := by
  intro m n B k' w₀
  obtain ⟨ch, hcl, hBd, hP, hU, hLn, -, hW⟩ := hd_compression_of_incidence s₀ seed hs h₀ k₀ hk₀ hinc
  have hB : 1 ≤ B := Nat.mul_pos (one_le_bigK k₀) (by omega)
  have hE : 1 ≤ B ^ (2 * (m + 1) ^ 2 + 4) := Nat.one_le_pow _ _ hB
  have hE' : B ^ ((m + 1) ^ 2 + 3) ≤ B ^ (2 * (m + 1) ^ 2 + 4) := Nat.pow_le_pow_right hB (by omega)
  have hW' : ch.resourceWidths.sum ≤ seed.resourceWidths.sum +
      n * (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) := hW
  have hLn' : (states s₀ n).chain.sites ≤ s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4) := hLn
  have hQLE : n * (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) ≤
      n * (k' + Kw k') * (s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE')
  have hX : (n * (k' + Kw k') + 13) * (w₀ + s₀.chain.sites) * B ^ (2 * (m + 1) ^ 2 + 4) =
      n * (k' + Kw k') * (w₀ * B ^ (2 * (m + 1) ^ 2 + 4)) +
        n * (k' + Kw k') * (s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4)) +
        13 * (w₀ * B ^ (2 * (m + 1) ^ 2 + 4)) +
        13 * (s₀.chain.sites * B ^ (2 * (m + 1) ^ 2 + 4)) := by ring
  have hw : w₀ ≤ w₀ * B ^ (2 * (m + 1) ^ 2 + 4) := Nat.le_mul_of_pos_right _ hE
  have hside : 12 * (states s₀ n).chain.sites + w₀ +
      n * (k' + Kw k') * (s₀.chain.sites * B ^ ((m + 1) ^ 2 + 3)) ≤
      (n * (k' + Kw k') + 13) * (w₀ + s₀.chain.sites) * B ^ (2 * (m + 1) ^ 2 + 4) := by
    rw [hX]; omega
  obtain ⟨a, q, hq, hd, hwid⟩ := clean_of_rounds label p s₀ seed ch hcl hBd hW' hside
  refine ⟨a, q, hq, hd.trans (Nat.add_le_add_right (Nat.add_le_add hP hU) _),
    hwid.trans (le_of_eq ?_)⟩
  rw [mul_pow, ← pow_mul, mul_comm (2 * (m + 1) ^ 2 + 4) 2]; ring

end Theorem

end

end DepthReduction.Manuscript.Compression
