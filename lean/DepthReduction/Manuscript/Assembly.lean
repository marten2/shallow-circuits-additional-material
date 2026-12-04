module

public import DepthReduction.Manuscript.Compression
public import DepthReduction.Manuscript.Relay.Pass
public import DepthReduction.Manuscript.Envelopes
public import DepthReduction.Manuscript.MainAuxIncidence

/-! # Assembly of `thm:main` (`cor:main-from-hd`)

The pipeline of `cor:main-from-hd` (`introduction.tex`, `thm:main`;
`construction.tex`, `sec:relay`; `counting.tex`, `thm:hd-compression`
`Compression.lean`):

1. the **flag pass** `Flag.pass` from the flagged program `flagged driver p`
   to the flagged source `Ũ = Flag.flagSource S` (`T`-depth `3d`, spread
   `196 (ℓ+1)`, `N' ≤ n + 1 + 6τ` wires);
2. the **relayed seed pass** `relayPass Ũ` (`lem:relayed`) to the relayed
   chain `relayChain Ũ` (an HD chain with `m = 3d + 1` blocks and degree `≤ 4`)
   retained next to its spectators;
3. `thm:hd-compression` (`Compression.lean`): `nRounds m 4 = passes m` rounds
   of `Y_ro` elimination and merging, then the terminal compiler
   `PaperCompiled.certified_retained_banks`.

`seed` is the Clifford chain of steps 1–2 (`Chain (flagged driver p)
(seedState S).model`), with preparation depth `≤ 72`, unpreparation depth
`≤ 288` and fresh width `(2τ + 4 t_max) + |R_relay|`.

## Results

* `depthBound`: the absolute depth `max 72 (mergePrepBound 10) +
  max 288 (4 · mergePrepBound 10) + compiledDepthBound 4`
  (`depthBound_eq : depthBound = 782753985`).
* `roundsIncidence_all`: the incidence half of `lem:count` (`a' ≤ K a^4`)
  along every run of `thm:hd-compression` (`Compression.RoundsIncidence`),
  from `Merge.Inc.merge_incidence_le` (`Manuscript.MainAuxIncidence`), which
  needs the per-(terminal target, sending monomial) receivers of
  `Manuscript.MergeChain` (`Receiver.retM`, `m1AtRM`). Hence
  `hd_compression_paper` / `hd_compression_clean_paper`: `thm:hd-compression`
  with the paper's bounds and no hypothesis beyond `def:hd-chain`(iv).
* `incidenceHyp`: `IncidenceHyp S` for every source.
* **`reduction`** (`cor:main-from-hd`): the clean constant-depth circuit for
  every source `S` of `T`-depth `d` and spread `ℓ`, of width
  `≤ mainPolynomial n d · (ℓ+2)^{mainExponent (d+1)^2}`
  (`poly(n) ℓ^{O(d²)}`); no hypothesis beyond those of the paper.
* `reduction_of_incidence` (the same under `IncidenceHyp S`, kept for
  reference), `reduction_weak` (the same circuit with the weaker width
  `weakWidth n d ℓ = poly(n, d, ℓ)^{O(d³)}` of
  `Compression.hd_compression_clean`, which does not use the incidence half),
  `incidenceHyp_of_tDepth_le_one` (no round runs for `T`-depth `≤ 1`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Assembly

open Circuit Bank TerminalChain Paper.Composition Merge Elim Compression

noncomputable section

variable {n : ℕ}

/-! ## The seed: flag pass, then relayed seed pass -/

/-- The round state after the relayed seed pass: the relayed chain of the
flagged source `Ũ`, retained next to the data and auxiliary wires. -/
def seedState (S : Source n) : RoundState :=
  ⟨relayChain (Flag.flagSource S), Relay.spectators (Flag.flagSource S)⟩

/-- The two seed passes of `cor:main-from-hd`: the flag pass
`flagged driver p → Ũ` and the relayed seed pass `Ũ → V` (`lem:relayed`). -/
def seed (S : Source n) (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
    (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ) :
    Chain (flagged Flag.driver p) (seedState S).model :=
  .snoc (.first (Flag.pass S p hrun hcl)) (relayPass (Flag.flagSource S))

section Seed

variable (S : Source n) (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
  (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ)

theorem seed_cliffords : (seed S p hrun hcl).cliffords :=
  ⟨Flag.pass_cliffords S p hrun hcl, relayPass_cliffords _⟩

theorem seed_prep : (seed S p hrun hcl).prepDepths.foldr max 0 ≤ Relay.prepBound := by
  change max (depth (relayPass (Flag.flagSource S)).prep)
    (max (depth (Flag.pass S p hrun hcl).prep) 0) ≤ _
  rw [Flag.pass_prep]
  simpa using relayPass_prep (Flag.flagSource S)

theorem seed_unprep : (seed S p hrun hcl).unprepDepths.foldr max 0 ≤ 4 * Relay.prepBound := by
  change max (depth (relayPass (Flag.flagSource S)).unprep)
    (max (depth (Flag.pass S p hrun hcl).unprep) 0) ≤ _
  rw [Flag.pass_unprep]
  simpa using relayPass_unprep (Flag.flagSource S)

theorem seed_width : (seed S p hrun hcl).resourceWidths.sum =
    Fintype.card (relayPass (Flag.flagSource S)).resource.Wire +
      (2 * Fintype.card S.TSite + 4 * S.tMax) := by
  change Fintype.card (relayPass (Flag.flagSource S)).resource.Wire +
    (Fintype.card (Flag.pass S p hrun hcl).resource.Wire + 0) = _
  rw [Flag.pass_width, Nat.add_zero]

/-- The width `w₀` of the relayed chain's register and spectators:
`n + 1 + (2τ + 4 t_max) + |R_relay|` (`final_width`). -/
theorem seed_old_width : Fintype.card (seedState S).old.Wire =
    n + 1 + (Fintype.card (relayPass (Flag.flagSource S)).resource.Wire +
      (2 * Fintype.card S.TSite + 4 * S.tMax)) := by
  have h := final_width Flag.driver S.program
    (seed S S.program (fun ψ => (S.program_run ψ).symm) (fun ψ => (S.program_clifford0 ψ).symm))
  rw [seed_width] at h
  simpa using h

end Seed

theorem seed_isHD (S : Source n) : IsHD (seedState S).chain := relayChain_isHD _

theorem seed_degree (S : Source n) : DegreeLE (seedState S).chain 4 := relayChain_degreeLE _

/-- `m = 3d + 1` blocks (`lem:relayed`(a) for `Ũ`, `T`-depth `3d`). -/
theorem seed_length (S : Source n) : (seedState S).chain.banks.length = 3 * S.tDepth + 1 := by
  change (relayChain (Flag.flagSource S)).banks.length = _
  rw [relayed_blocks, Flag.flag_tDepth]

theorem tMax_le_card (S : Source n) : S.tMax ≤ Fintype.card S.TSite := by
  rw [Source.card_TSite]
  apply Finset.sup_le
  intro j _
  exact Finset.single_le_sum (f := fun j : Fin S.tDepth => S.tCount j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- `w₀ + L₀ = O(((n+1)(d+1))^3 (ℓ+2))` for the seed (`Envelopes.initial_le`
with `lem:relayed`(e),(f) at spread `196 (ℓ+1)` and `T`-depth `3d`). -/
theorem seed_size (S : Source n) (ℓ : ℕ) (hℓ : S.Sparse ℓ) :
    Fintype.card (seedState S).old.Wire + (seedState S).chain.sites ≤
      507073 * ((n + 1) * (S.tDepth + 1)) ^ 3 * (ℓ + 2) := by
  have hT : Fintype.card S.TSite ≤ n * S.tDepth := S.card_TSite_le
  have hM := tMax_le_card S
  have hsp := Flag.flag_sparse S ℓ hℓ
  have hR := relayPass_width (Flag.flagSource S) _ hsp
  have hL := relayed_sites (Flag.flagSource S) _ hsp
  rw [Flag.flag_tDepth] at hR hL
  have hN := Flag.width_le S
  rw [seed_old_width S]
  have := Envelopes.initial_le n S.tDepth ℓ (Flag.width S) (2 * Fintype.card S.TSite + 4 * S.tMax)
    (Fintype.card (relayPass (Flag.flagSource S)).resource.Wire) (seedState S).chain.sites
    (by omega) (by omega) hL hR
  omega

/-- The relayed incidence `a₀ ≤ 8 (108 ℓ' + 2) + 1`, `ℓ' = 196 (ℓ+1)`
(`lem:relayed`(h)). -/
theorem seed_incidence (S : Source n) (ℓ : ℕ) (hℓ : S.Sparse ℓ) :
    incidence (seedState S).chain ≤ 8 * (108 * (196 * (ℓ + 1)) + 2) + 1 :=
  relayed_incidence (Flag.flagSource S) _ (Flag.flag_sparse S ℓ hℓ)

/-! ## The constants -/

/-- **The absolute depth of `thm:main`**: the seed's and the merge rounds'
preparations (`max 72 (mergePrepBound 10)`), their unpreparations
(`max 288 (4 · mergePrepBound 10)`) and the terminal compiler
(`compiledDepthBound 4`). -/
def depthBound : ℕ :=
  max Relay.prepBound (mergePrepBound 10) + max (4 * Relay.prepBound) (4 * mergePrepBound 10) +
    compiledDepthBound 4

theorem depthBound_eq : depthBound = 782753985 := by
  simp only [depthBound, Relay.prepBound, GeneralClifford.depthBound, mergePrepBound,
    Pair.prepBound, Pair.catDepth, CatalystSplitting.prepWires, compiledDepthBound,
    GeneralClifford.inverseDepthBound, TerminalChain.bankDepthBound]
  norm_num

/-- The polynomial constant: `488 · 9 · 507073² · (Kw 10 + 23)²`. -/
def widthConstant : ℕ := 488 * 9 * 507073 ^ 2 * (Kw 10 + 23) ^ 2

/-- The prefactor `poly(n, d)` of the width envelope. -/
def mainPolynomial (n d : ℕ) : ℕ := widthConstant * ((n + 1) * (d + 1)) ^ 8

/-- The exponent constant of `ℓ^{O(d²)}`: `45 c(K)`, `K = bigK 4`. -/
def mainExponent : ℕ := 45 * Envelopes.logFactor (bigK 4)

/-- The prefactor of the ordinary-depth clause. -/
def ordinaryPolynomial (n D : ℕ) : ℕ := mainPolynomial n D

/-- The exponent constant of the ordinary-depth clause (`6 ≤ 2^3`). -/
def ordinaryExponent : ℕ := 3 * mainExponent

/-- The unconditional (weaker) width of `reduction_weak`:
`poly(n, d, ℓ)^{O(d³)}` (`Compression.hd_compression_clean`). -/
def weakWidth (n d ℓ : ℕ) : ℕ :=
  488 * (3 * (d + 1) * (Kw 10 + 23) * (507074 * ((n + 1) * (d + 1)) ^ 3 * (ℓ + 2))) ^ 2 *
    (bigK 4 * (507074 * ((n + 1) * (d + 1)) ^ 3 * (ℓ + 2))) ^ (4 * (3 * d + 3) ^ 3)

/-! ## Arithmetic -/

/-- The width of `hd_compression_clean_of_incidence` at the seed's parameters
is at most the envelope. -/
theorem width_arith (n d ℓ nR X B : ℕ) (hnR : 2 ^ nR ≤ 3 * d + 1 + 2)
    (hX : X ≤ 507073 * ((n + 1) * (d + 1)) ^ 3 * (ℓ + 2))
    (hB : B ≤ (ℓ + 2) ^ Envelopes.logFactor (bigK 4)) :
    488 * ((nR * (max 4 10 + Kw (max 4 10)) + 13) * X) ^ 2 *
        B ^ (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4)) ≤
      mainPolynomial n d * (ℓ + 2) ^ (mainExponent * (d + 1) ^ 2) := by
  rw [show max 4 10 = 10 from rfl]
  set A := (n + 1) * (d + 1) with hAdef
  set u := ℓ + 2 with hudef
  set c := Envelopes.logFactor (bigK 4) with hcdef
  set W := Kw 10 with hWdef
  have hu : 1 ≤ u := by omega
  have hA : 1 ≤ A := Nat.mul_pos (by omega) (by omega)
  have hd1 : d + 1 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hc2 : 2 ≤ c := Envelopes.two_le_logFactor _
  have hnR : nR ≤ 3 * d + 2 := by
    have := Nat.lt_two_pow_self (n := nR); omega
  have hY : nR * (10 + W) + 13 ≤ 3 * A * (W + 23) := by
    have h1 : nR * (10 + W) ≤ (3 * d + 2) * (10 + W) := Nat.mul_le_mul_right _ hnR
    have h2 : 3 * (d + 1) ≤ 3 * A := by omega
    have h3 : 3 * (d + 1) * (W + 23) ≤ 3 * A * (W + 23) := Nat.mul_le_mul_right _ h2
    nlinarith
  have hpoly : 488 * ((nR * (10 + W) + 13) * X) ^ 2 ≤
      widthConstant * A ^ 8 * u ^ 2 := by
    calc 488 * ((nR * (10 + W) + 13) * X) ^ 2
        ≤ 488 * ((3 * A * (W + 23)) * (507073 * A ^ 3 * u)) ^ 2 := by gcongr
      _ = widthConstant * A ^ 8 * u ^ 2 := by rw [widthConstant]; ring
  have hexp : 2 * (2 * (3 * d + 1 + 1) ^ 2 + 4) ≤ 44 * (d + 1) ^ 2 := by nlinarith
  have hpow : B ^ (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4)) ≤ u ^ (c * (44 * (d + 1) ^ 2)) := by
    calc B ^ (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4))
        ≤ (u ^ c) ^ (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4)) := Nat.pow_le_pow_left hB _
      _ = u ^ (c * (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4))) := by rw [← pow_mul]
      _ ≤ u ^ (c * (44 * (d + 1) ^ 2)) := Nat.pow_le_pow_right hu (Nat.mul_le_mul_left _ hexp)
  have hfin : 2 + c * (44 * (d + 1) ^ 2) ≤ mainExponent * (d + 1) ^ 2 := by
    have : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hX : 2 * 1 ≤ c * (d + 1) ^ 2 := Nat.mul_le_mul hc2 this
    have e1 : c * (44 * (d + 1) ^ 2) = 44 * (c * (d + 1) ^ 2) := by ring
    have e2 : mainExponent * (d + 1) ^ 2 = 45 * (c * (d + 1) ^ 2) := by
      rw [mainExponent, ← hcdef]; ring
    rw [e1, e2]; omega
  calc 488 * ((nR * (10 + W) + 13) * X) ^ 2 * B ^ (2 * (2 * (3 * d + 1 + 1) ^ 2 + 4))
      ≤ (widthConstant * A ^ 8 * u ^ 2) * u ^ (c * (44 * (d + 1) ^ 2)) :=
        Nat.mul_le_mul hpoly hpow
    _ = mainPolynomial n d * u ^ (2 + c * (44 * (d + 1) ^ 2)) := by
        rw [mainPolynomial, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu hfin)

/-- The width of `hd_compression_clean` at the seed's parameters is at most
`weakWidth`. -/
theorem weak_arith (n d ℓ nR w L : ℕ) (hnR : 2 ^ nR ≤ 3 * d + 1 + 2)
    (hX : w + L ≤ 507073 * ((n + 1) * (d + 1)) ^ 3 * (ℓ + 2)) :
    488 * ((nR * (max 4 10 + Kw (max 4 10)) + 13) * (w + 1)) ^ 2 *
        (bigK 4 * (L + 1)) ^ (4 * (3 * d + 1 + 2) ^ 3) ≤ weakWidth n d ℓ := by
  rw [show max 4 10 = 10 from rfl, show 3 * d + 1 + 2 = 3 * d + 3 by ring]
  set A := (n + 1) * (d + 1) with hAdef
  set u := ℓ + 2 with hudef
  set W := Kw 10 with hWdef
  have hu : 1 ≤ u := by omega
  have hA : 1 ≤ A := Nat.mul_pos (by omega) (by omega)
  have hd1 : d + 1 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hnR : nR ≤ 3 * d + 2 := by
    have := Nat.lt_two_pow_self (n := nR); omega
  have hY : nR * (10 + W) + 13 ≤ 3 * (d + 1) * (W + 23) := by
    have h1 : nR * (10 + W) ≤ (3 * d + 2) * (10 + W) := Nat.mul_le_mul_right _ hnR
    nlinarith
  have h1 : 1 ≤ A ^ 3 * u := Nat.mul_pos (Nat.one_le_pow _ _ hA) hu
  have hw : w + 1 ≤ 507074 * A ^ 3 * u := by
    have : 507074 * A ^ 3 * u = 507073 * A ^ 3 * u + A ^ 3 * u := by ring
    omega
  have hL : L + 1 ≤ 507074 * A ^ 3 * u := by
    have : 507074 * A ^ 3 * u = 507073 * A ^ 3 * u + A ^ 3 * u := by ring
    omega
  unfold weakWidth
  gcongr

/-! ## The reductions -/

/-- The incidence half of `lem:count` (`a' ≤ K a^4`) along the run of
`thm:hd-compression` started from the seed of `S`
(`Compression.RoundsIncidence`). -/
def IncidenceHyp (S : Source n) : Prop :=
  RoundsIncidence (seedState S) (nRounds (seedState S).chain.banks.length 4) 4

/-- **The incidence half of `lem:count` along every run** of
`thm:hd-compression`: each round's merge pass satisfies
`a_{i+1} ≤ Kc k₀ · a_i^4 + 1` (`Merge.Inc.merge_incidence_le` on the
eliminated chain, whose incidence is unchanged, `Elim.elim_incidence`). -/
theorem roundsIncidence_all (s₀ : RoundState) (h₀ : IsHD s₀.chain) {k₀ : ℕ}
    (hk₀ : DegreeLE s₀.chain k₀) (n : ℕ) : RoundsIncidence s₀ n k₀ := by
  intro i _
  rw [states_succ, onePass_chain]
  have h := Inc.merge_incidence_le (elim_isHD (states_isHD h₀ i)) (elim_degree (states_degree hk₀ i))
  rwa [elim_incidence, Kc_max] at h

/-- **`thm:hd-compression`** (chain form) with the paper's bounds and no
further hypothesis: `Compression.hd_compression_of_incidence` with
`roundsIncidence_all`. -/
theorem hd_compression_paper {x : Active} (s₀ : RoundState) (seed : Chain x s₀.model)
    (hs : seed.cliffords) (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀) :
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
  hd_compression_of_incidence s₀ seed hs h₀ k₀ hk₀ (roundsIncidence_all s₀ h₀ hk₀ _)

/-- **`thm:hd-compression`** (compiled form) with the paper's width
`poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}` and no further hypothesis. -/
theorem hd_compression_clean_paper {L F : Type} [Fintype L] [DecidableEq L] [Fintype F]
    [DecidableEq F] (label : L → Paper.Restoration.Flags F) (p : Program L)
    (s₀ : RoundState) (seed : Chain (flagged label p) s₀.model) (hs : seed.cliffords)
    (h₀ : IsHD s₀.chain) (k₀ : ℕ) (hk₀ : DegreeLE s₀.chain k₀) :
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
          B ^ (2 * (2 * (m + 1) ^ 2 + 4)) :=
  hd_compression_clean_of_incidence label p s₀ seed hs h₀ k₀ hk₀ (roundsIncidence_all s₀ h₀ hk₀ _)

/-- `IncidenceHyp S` holds for every source. -/
theorem incidenceHyp (S : Source n) : IncidenceHyp S :=
  roundsIncidence_all _ (seed_isHD S) (seed_degree S) _

/-- For `T`-depth `d ≤ 1` the seed has `m = 3d + 1 ≤ 4` blocks and degree
`≤ 4 ≤ 12`, so `thm:hd-compression` runs no round and the incidence half of
`lem:count` is not needed (`roundsIncidence_zero`). -/
theorem incidenceHyp_of_tDepth_le_one (S : Source n) (hd : S.tDepth ≤ 1) : IncidenceHyp S := by
  have h0 : nRounds (seedState S).chain.banks.length 4 = 0 := by
    rw [seed_length, nRounds, (passes_eq_zero_iff _).2 (by omega)]
    simp
  unfold IncidenceHyp
  rw [h0]
  exact roundsIncidence_zero 4

variable (S : Source n) (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
  (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ)

include hrun hcl

/-- The depth of the compiled circuit (`hd_compression_clean`) at the seed is
at most `depthBound`. -/
theorem depth_le :
    max ((seed S p hrun hcl).prepDepths.foldr max 0) (mergePrepBound (max 4 10)) +
        max ((seed S p hrun hcl).unprepDepths.foldr max 0) (4 * mergePrepBound (max 4 10)) +
        compiledDepthBound 4 ≤ depthBound := by
  have h1 := seed_prep S p hrun hcl
  have h2 := seed_unprep S p hrun hcl
  unfold depthBound
  rw [show max 4 10 = 10 from rfl]
  gcongr

/-- **`cor:main-from-hd`, under the incidence half of `lem:count`**: for a
source `S` of `T`-depth `d` whose Cliffords have spread at most `ℓ`, and a
native program `p` with the same action and the same Clifford part, there is a
clean circuit for `p` of depth `≤ depthBound` and width
`≤ mainPolynomial n d · (ℓ+2)^{mainExponent (d+1)^2}`. -/
theorem reduction_of_incidence (ℓ : ℕ) (hℓ : S.Sparse ℓ) (hinc : IncidenceHyp S) :
    ∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤
        mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2) := by
  obtain ⟨a, q, hq, hd, hw⟩ := hd_compression_clean_of_incidence Flag.driver p (seedState S)
    (seed S p hrun hcl) (seed_cliffords S p hrun hcl) (seed_isHD S) 4 (seed_degree S) hinc
  refine ⟨a, q, hq, hd.trans (depth_le S p hrun hcl), hw.trans ?_⟩
  rw [seed_length]
  exact width_arith n S.tDepth ℓ _ _ _ (nRounds_two _ _) (seed_size S ℓ hℓ)
    (Envelopes.base_le (seed_incidence S ℓ hℓ))

/-- **`cor:main-from-hd`, unconditional, weaker width**
(`Compression.hd_compression_clean`): depth `≤ depthBound`, width
`≤ weakWidth n d ℓ = poly(n, d, ℓ)^{O(d³)}`. -/
theorem reduction_weak (ℓ : ℕ) (hℓ : S.Sparse ℓ) :
    ∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ depthBound ∧ Fintype.card (Fin n ⊕ a.Wire) ≤ weakWidth n S.tDepth ℓ := by
  obtain ⟨a, q, hq, hd, hw⟩ := hd_compression_clean Flag.driver p (seedState S)
    (seed S p hrun hcl) (seed_cliffords S p hrun hcl) (seed_isHD S) 4 (seed_degree S)
  refine ⟨a, q, hq, hd.trans (depth_le S p hrun hcl), hw.trans ?_⟩
  rw [seed_length]
  exact weak_arith n S.tDepth ℓ _ _ _ (nRounds_two _ _) (seed_size S ℓ hℓ)

/-- **`cor:main-from-hd`** (the paper's statement): for a source `S` of
`T`-depth `d` whose Cliffords have spread at most `ℓ`, and a native program
`p` with the same action and the same Clifford part, there is a clean circuit
for `p` of depth `≤ depthBound` and width
`≤ mainPolynomial n d · (ℓ+2)^{mainExponent (d+1)^2}`. -/
theorem reduction (ℓ : ℕ) (hℓ : S.Sparse ℓ) :
    ∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤
        mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2) :=
  reduction_of_incidence S p hrun hcl ℓ hℓ (incidenceHyp S)

end

end DepthReduction.Manuscript.Assembly
