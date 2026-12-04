module

public import DepthReduction.Manuscript.Basic
public import DepthReduction.NativeBellMatching

/-! # The switched Bell readout (`lem:switched-readout`, `app:switched-readout`)

Formalization of `lem:switched-readout` (counting.tex, `sec:catalyst`) and its
full statement `app:switched-readout` (appendix.tex) for an abstract catalyst
register `κ_S`.

The register is a finite wire type `R` with a parity labelling
`odd : R → Bool`, a perfect matching `B` pairing every even wire with an odd
wire, and a swap layer `A` preserving parity, both involutions of `R`
(`A² = B² = I`); see `Register`.

Operator conventions (those of `Manuscript.Basic`). A ket is an amplitude
function `Ket R = (R → Bool) → ℂ` and an operator `O` acts by
`(O ψ) x = ⟨x|O|ψ⟩`; hence a bra identity `⟨β'| O = ⟨β| O'` is the statement
`(O ψ) β' = (O' ψ) β` for every `ψ`, i.e. an identity of linear functionals on
`Ket R`. A wire permutation `σ` acts on kets by `relabel σ ψ = fun x => ψ (x ∘ σ)`,
which is the unitary moving the qubit of wire `r` to wire `σ r`:
`relabel σ |y⟩ = |σ y⟩` with `σ y := y ∘ σ⁻¹` (`relabel_ket`); the product
of operators `σ τ` is `relabel (σ * τ)` (`relabel_mul`).

* `qEdges π z = Σ_{(u,v) ∈ π} z_u z_v (mod 2)` for an edge set `π`; the edge
  set of a matching is `matchEdges`; `q0 = q_B`, `qABA = q_{ABA}`,
  `dq = Δq = q_B + q_{ABA}`, and `dq = q_{B △ ABA}` (`dq_eq_symmDiff`).
* `readout π = H_all (-1)^{q_π} H_odd` (the Bell readout `R_π`), `RB = R_B`.
* `bra_switch` is part (a) of `app:switched-readout`;
  `q0_relabel` and `bra_B` are part (b); `switched_readout` is
  `lem:switched-readout`.
* `RB_apply` identifies `⟨β'| R_B` with the product of the Bell bras
  `Teleportation.bra` along `B` (the odd wire carries the `ZZ` bit, the even
  wire the `XX` bit, and `q0 β'` is the singlet parity); `native_RB` shows
  that `NativeBellMatching.matched` (the native circuit
  `H_odd; CZ_B; H_all`, with `CZ` compiled by `GraphPhase.compile`) implements
  `R_B` cleanly, in depth `7`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.SwitchedReadout

open Circuit Slots

/-- A catalyst register `κ_S` of `lem:switched-readout`: wires `R` with a
parity labelling, a perfect matching `B` pairing every even wire with an odd
wire, and a swap layer `A` preserving wire parity, with `A² = B² = I`. -/
structure Register (R : Type) where
  /-- The parity labelling (`true` = odd wire). -/
  odd : R → Bool
  /-- The fixed Bell matching `B`. -/
  B : Equiv.Perm R
  /-- The swap layer `A`. -/
  A : Equiv.Perm R
  B_invol : ∀ r, B (B r) = r
  A_invol : ∀ r, A (A r) = r
  B_odd : ∀ r, odd (B r) = !odd r
  A_odd : ∀ r, odd (A r) = odd r

variable {R : Type} [Fintype R] [DecidableEq R]

/-! ## Mod-2 quadratic forms of matchings -/

/-- `q_π(z) = Σ_{(u,v) ∈ π} z_u z_v (mod 2)`, for an edge set `π`. -/
def qEdges (π : Finset (R × R)) (z : R → Bool) : Bool :=
  Nat.bodd (∑ e ∈ π, (z e.1 && z e.2).toNat)

omit [Fintype R] in
/-- `q_{π △ π'} = q_π + q_{π'} (mod 2)`: common edges cancel. -/
theorem qEdges_symmDiff (π π' : Finset (R × R)) (z : R → Bool) :
    qEdges (symmDiff π π') z = xor (qEdges π z) (qEdges π' z) := by
  let f : R × R → ℕ := fun e => (z e.1 && z e.2).toNat
  have split : π ∪ π' = symmDiff π π' ∪ (π ∩ π') := by
    ext e; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
  have disj : Disjoint (symmDiff π π') (π ∩ π') := by
    rw [Finset.disjoint_left]; intro e h₁ h₂
    simp only [Finset.mem_symmDiff, Finset.mem_inter] at h₁ h₂; tauto
  have h := Finset.sum_union_inter (s₁ := π) (s₂ := π') (f := f)
  rw [split, Finset.sum_union disj] at h
  have : Nat.bodd (∑ e ∈ π, f e + ∑ e ∈ π', f e) =
      Nat.bodd (∑ e ∈ symmDiff π π', f e + 2 * ∑ e ∈ π ∩ π', f e) := by
    rw [← h]; congr 1; ring
  simp only [qEdges]
  rw [Nat.bodd_add, Nat.bodd_add, Nat.bodd_mul] at this
  simpa using this.symm

namespace Register

variable (K : Register R)

/-- The even wires: one endpoint of each pair of `B`. -/
abbrev Even := {u : R // K.odd u = false}

/-- The edge set `{(u, M u) : u even}` of a matching `M` (even endpoint first). -/
def matchEdges (M : Equiv.Perm R) : Finset (R × R) :=
  (Finset.univ.filter (fun u => K.odd u = false)).image (fun u => (u, M u))

/-- `q_0 = q_B`. -/
def q0 (z : R → Bool) : Bool := qEdges (K.matchEdges K.B) z

/-- `q_{ABA}`, the form of the conjugated matching `ABA`. -/
def qABA (z : R → Bool) : Bool := qEdges (K.matchEdges (K.A * K.B * K.A)) z

/-- `Δq = q_B + q_{ABA} (mod 2)`. -/
def dq (z : R → Bool) : Bool := xor (K.q0 z) (K.qABA z)

/-- The edges of `ABA` are the images of the edges of `B` under `A`. -/
theorem matchEdges_ABA :
    K.matchEdges (K.A * K.B * K.A) = (K.matchEdges K.B).image (Prod.map K.A K.A) := by
  ext ⟨a, b⟩
  simp only [matchEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Prod.exists, Prod.map_apply, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨K.A u, K.B (K.A u), ⟨K.A u, by rw [K.A_odd]; exact hu, rfl, rfl⟩, K.A_invol u, rfl⟩
  · rintro ⟨_, _, ⟨u, hu, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨K.A u, by rw [K.A_odd]; exact hu, rfl, by rw [K.A_invol]⟩

/-- `Δq(z) = Σ_{(u,v) ∈ B △ ABA} z_u z_v (mod 2)`. -/
theorem dq_eq_symmDiff (z : R → Bool) :
    K.dq z = qEdges (symmDiff (K.matchEdges K.B) (K.matchEdges (K.A * K.B * K.A))) z := by
  rw [qEdges_symmDiff]; rfl

theorem qEdges_matchEdges (M : Equiv.Perm R) (z : R → Bool) :
    qEdges (K.matchEdges M) z =
      Nat.bodd (∑ u ∈ Finset.univ.filter (fun u => K.odd u = false), (z u && z (M u)).toNat) := by
  rw [qEdges, matchEdges, Finset.sum_image]
  intro a _ b _ h
  exact (Prod.mk.inj h).1

/-- Conjugating the matching by `A` relabels the outcome:
`q_B(A z) = q_{ABA}(z)`, with `A z = z ∘ A` for the involution `A`. -/
theorem q0_comp_A (z : R → Bool) : K.q0 (z ∘ K.A) = K.qABA z := by
  simp only [q0, qABA, qEdges_matchEdges]
  congr 1
  apply Finset.sum_nbij' K.A K.A
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [K.A_odd]; exact hu
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [K.A_odd]; exact hu
  · intro u _; exact K.A_invol u
  · intro u _; exact K.A_invol u
  · intro u _
    simp [Function.comp_apply, K.A_invol]

/-! ## Wire permutations on kets and bit strings -/

/-- The relabelled bit string `σ β`, with `(σ β)_{σ r} = β_r`. -/
def relabelBits (σ : Equiv.Perm R) (β : R → Bool) : R → Bool := β ∘ σ.symm

omit [DecidableEq R] in
/-- The wire-permutation unitary `relabel σ` maps `|y⟩` to `|σ y⟩`. -/
theorem relabel_ket (σ : Equiv.Perm R) (y : R → Bool) :
    relabel σ (ket y) = ket (relabelBits σ y) := by
  funext x
  unfold relabel ket relabelBits
  have : x ∘ σ = y ↔ x = y ∘ σ.symm := by
    constructor
    · rintro rfl; funext r; simp
    · rintro rfl; funext r; simp
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.mp h1) h2
  · exact absurd (this.mpr h2) h1
  · rfl

omit [Fintype R] [DecidableEq R] in
/-- Operator products of wire permutations: `σ τ` acts as `relabel (σ * τ)`. -/
theorem relabel_mul (σ τ : Equiv.Perm R) (ψ : Ket R) :
    relabel σ (relabel τ ψ) = relabel (σ * τ) ψ := rfl

omit [Fintype R] [DecidableEq R] in
theorem A_pow_invol (h : Bool) (r : R) : (K.A ^ h.toNat) ((K.A ^ h.toNat) r) = r := by
  cases h <;> simp [K.A_invol]

omit [Fintype R] [DecidableEq R] in
theorem A_pow_symm (h : Bool) : (K.A ^ h.toNat).symm = K.A ^ h.toNat := by
  ext r
  rw [Equiv.symm_apply_eq, K.A_pow_invol]

omit [Fintype R] [DecidableEq R] in
theorem A_pow_odd (h : Bool) (r : R) : K.odd ((K.A ^ h.toNat) r) = K.odd r := by
  cases h <;> simp [K.A_odd]

/-- `q_{A^h B A^h} = q_0 + h Δq`. -/
theorem q0_comp_A_pow (h : Bool) (z : R → Bool) :
    K.q0 (z ∘ ⇑(K.A ^ h.toNat)) = xor (K.q0 z) (h && K.dq z) := by
  cases h
  · simp
  · simp only [Bool.toNat_true, pow_one, q0_comp_A, Bool.true_and, dq]
    cases K.q0 z <;> cases K.qABA z <;> rfl

/-- **`app:switched-readout` (b), relabelling of the singlet parity.**
`q_0(A^h β) = q_0(β) + h Δq(β) (mod 2)` for every control bit `h` and bit
string `β`. -/
theorem q0_relabel (h : Bool) (β : R → Bool) :
    K.q0 (relabelBits (K.A ^ h.toNat) β) = xor (K.q0 β) (h && K.dq β) := by
  rw [relabelBits, A_pow_symm, q0_comp_A_pow]

/-! ## Hadamard layers and the Bell readout -/

/-- `H_all`: Hadamards on all wires of `κ_S`. -/
noncomputable def hAll (ψ : Ket R) : Ket R := run [TerminalChain.boundary (fun _ => true)] ψ

/-- `H_odd`: Hadamards on the odd wires of `κ_S`. -/
noncomputable def hOdd (ψ : Ket R) : Ket R := run [TerminalChain.boundary K.odd] ψ

/-- The Bell readout along an edge set `π`:
`R_π = H_all (-1)^{q_π} H_odd` (as a ket map; `⟨β'|R_π` is a raw outcome). -/
noncomputable def readout (π : Finset (R × R)) (ψ : Ket R) : Ket R :=
  hAll (phaseOp (qEdges π) (K.hOdd ψ))

/-- `R_B`, the Bell readout along the fixed matching `B`. -/
noncomputable def RB (ψ : Ket R) : Ket R := K.readout (K.matchEdges K.B) ψ

/-- A Hadamard layer on a set of wires invariant under `σ` commutes with the
wire permutation `σ`. -/
theorem boundary_relabel (s : R → Bool) (σ : Equiv.Perm R) (hs : ∀ r, s (σ r) = s r)
    (ψ : Ket R) :
    run [TerminalChain.boundary s] (relabel σ ψ) = relabel σ (run [TerminalChain.boundary s] ψ) := by
  rw [boundary_sweep, boundary_sweep]
  funext x
  simp only [relabel]
  let e : (R → Bool) ≃ (R → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have he (y : R → Bool) : e y = y ∘ σ := by
    funext r; simp [e, Equiv.arrowCongr_apply]
  conv_rhs => rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [he]
  congr 1
  simp only [hKernel]
  exact (Equiv.prod_comp σ (fun w => hFactor (s w) (x w) (y w))).symm.trans
    (Finset.prod_congr rfl fun w _ => by simp [hs])

theorem phase_xor' (a b : Bool) : phase (xor a b) = phase b * phase a := by
  rw [phase_xor, mul_comm]

/-- **`app:switched-readout` (a), CZ form boxed in by Hadamards.** For every
control bit `h` and every raw outcome `β'`, with `β = A^h β'`:
`⟨β'| R_B A^h = ⟨β| H_all (-1)^{hΔq} (-1)^{q_0} H_odd`,
as an identity of linear functionals on `Ket R` (both sides applied to an
arbitrary `ψ`). The swap layer `A^h` is never applied: it becomes the
switch `(-1)^{hΔq}` and the relabelling of the outcome. -/
theorem bra_switch (h : Bool) (β' : R → Bool) (ψ : Ket R) :
    K.RB (relabel (K.A ^ h.toNat) ψ) β' =
      hAll (phaseOp (fun z => h && K.dq z) (phaseOp K.q0 (K.hOdd ψ)))
        (relabelBits (K.A ^ h.toNat) β') := by
  set σ := K.A ^ h.toNat
  have hσ := K.A_pow_odd h
  have inner : phaseOp (qEdges (K.matchEdges K.B)) (K.hOdd (relabel σ ψ)) =
      relabel σ (phaseOp (fun z => h && K.dq z) (phaseOp K.q0 (K.hOdd ψ))) := by
    rw [hOdd, boundary_relabel _ _ hσ]
    funext x
    simp only [phaseOp, relabel]
    rw [← mul_assoc, ← phase_xor']
    congr 2
    have := K.q0_comp_A_pow h x
    rw [← q0]
    have hx : x = (x ∘ σ) ∘ σ := by funext r; simp [σ, K.A_pow_invol]
    conv_lhs => rw [hx]
    rw [K.q0_comp_A_pow h (x ∘ σ)]
  rw [RB, readout, inner, hAll, boundary_relabel _ _ (fun _ => rfl)]
  simp only [relabel, relabelBits, σ, A_pow_symm]
  rfl

/-! ## The Bell bras of `R_B` -/

/-- The pairs of `B`, indexed by (even wire, side): `(u, false) ↦ u` and
`(u, true) ↦ B u`. -/
def pairs : BellMatching.Matching K.Even R where
  toFun p := if p.2 then K.B p.1.1 else p.1.1
  invFun r := if h : K.odd r then (⟨K.B r, by rw [K.B_odd, h]; rfl⟩, true)
    else (⟨r, by simpa using h⟩, false)
  left_inv := by
    rintro ⟨⟨u, hu⟩, b⟩
    cases b
    · simp [hu]
    · have : K.odd (K.B u) = true := by rw [K.B_odd, hu]; rfl
      simp [this, K.B_invol]
  right_inv r := by
    by_cases h : K.odd r
    · simp [h, K.B_invol]
    · simp [h]

omit [Fintype R] [DecidableEq R] in
theorem pairs_false (u : K.Even) : K.pairs (u, false) = u.1 := rfl

omit [Fintype R] [DecidableEq R] in
theorem pairs_true (u : K.Even) : K.pairs (u, true) = K.B u.1 := rfl

omit [Fintype R] [DecidableEq R] in
theorem odd_B_even (u : K.Even) : K.odd (K.B u.1) = true := by
  rw [K.B_odd, u.2]; rfl

omit [DecidableEq R] in
/-- A product over all wires is a product over the pairs of `B`. -/
theorem prod_pairs (f : R → ℂ) : ∏ w, f w = ∏ u : K.Even, (f u.1 * f (K.B u.1)) := by
  rw [← K.pairs.prod_comp f, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro u _
  rw [Fintype.prod_bool, pairs_true, pairs_false, mul_comm]

/-- Coordinates of a bit string pair by pair. -/
def pairCoords : (R → Bool) ≃ (K.Even → Bool × Bool) where
  toFun z u := (z u.1, z (K.B u.1))
  invFun f r := if h : K.odd r then (f ⟨K.B r, by rw [K.B_odd, h]; rfl⟩).2
    else (f ⟨r, by simpa using h⟩).1
  left_inv z := by
    funext r
    by_cases h : K.odd r
    · simp [h, K.B_invol]
    · simp [h]
  right_inv f := by
    funext ⟨u, hu⟩
    have : K.odd (K.B u) = true := by rw [K.B_odd, hu]; rfl
    simp [hu, this, K.B_invol]

/-- A sum over bit strings of a pairwise product factorizes over the pairs. -/
theorem sum_pairs (G : K.Even → Bool → Bool → ℂ) :
    ∑ z : R → Bool, ∏ u : K.Even, G u (z u.1) (z (K.B u.1)) =
      ∏ u : K.Even, ∑ a, ∑ b, G u a b := by
  rw [← K.pairCoords.symm.sum_comp]
  have (f : K.Even → Bool × Bool) (u : K.Even) :
      G u (K.pairCoords.symm f u.1) (K.pairCoords.symm f (K.B u.1)) = G u (f u).1 (f u).2 := by
    have h := congrFun (K.pairCoords.apply_symm_apply f) u
    simp only [pairCoords, Equiv.coe_fn_mk] at h
    simp only [pairCoords, Equiv.coe_fn_symm_mk] at h ⊢
    rw [← h]
  simp only [this]
  have hpair (u : K.Even) : ∑ a, ∑ b, G u a b = ∑ ab : Bool × Bool, G u ab.1 ab.2 :=
    (Fintype.sum_prod_type (fun ab : Bool × Bool => G u ab.1 ab.2)).symm
  simp only [hpair]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem phase_bodd_sum {ι : Type*} (s : Finset ι) (c : ι → Bool) :
    phase (Nat.bodd (∑ i ∈ s, (c i).toNat)) = ∏ i ∈ s, phase (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.bodd_add, phase_xor, ih]
    cases c a <;> simp

/-- `(-1)^{q_0(z)} = ∏_{(u,v) ∈ B} (-1)^{z_u z_v}`. -/
theorem phase_q0 (z : R → Bool) :
    phase (K.q0 z) = ∏ u : K.Even, phase (z u.1 && z (K.B u.1)) := by
  rw [q0, qEdges_matchEdges, phase_bodd_sum]
  exact Finset.prod_subtype _ (fun u => by simp) (fun u => phase (z u && z (K.B u)))

private theorem pair_sum (yu yB xu xB : Bool) :
    ∑ a, ∑ b, (hFactor true yu a * hFactor true yB b) * phase (a && b) *
      (hFactor false a xu * hFactor true b xB) = Teleportation.bra yB yu xu xB := by
  have h := scale_sq
  cases yu <;> cases yB <;> cases xu <;> cases xB <;>
    simp [hFactor, phase, Teleportation.bra] <;>
    first | linear_combination (2 * scale) * h | linear_combination (-2 * scale) * h

/-- **The raw Bell bras of `R_B`** (proof of `lem:switched-readout`, first
step): `⟨β'| R_B = ∏_{(u,v) ∈ B} ⟨Φ_{β'_v β'_u}|_{uv}`, the product of the
Bell bras `Teleportation.bra μ ν` along `B`, with `μ` (the `ZZ` parity) read
on the odd wire `v = B u` and `ν` (the `XX` bit) on the even wire `u`. The
singlet is `μ = ν = 1`, so `q_0(β')` is the singlet parity. -/
theorem RB_apply (ψ : Ket R) (y : R → Bool) :
    K.RB ψ y = ∑ x, BellMatching.amplitude K.pairs (fun u => y (K.B u.1)) (fun u => y u.1) x * ψ x := by
  simp only [RB, readout, hAll, hOdd, boundary_sweep, phaseOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  have key (z : R → Bool) : hKernel (fun _ => true) y z * phase (qEdges (K.matchEdges K.B) z) *
      hKernel K.odd z x = ∏ u : K.Even,
        ((hFactor true (y u.1) (z u.1) * hFactor true (y (K.B u.1)) (z (K.B u.1))) *
          phase (z u.1 && z (K.B u.1)) *
          (hFactor false (z u.1) (x u.1) * hFactor true (z (K.B u.1)) (x (K.B u.1)))) := by
    rw [← q0, phase_q0, hKernel, hKernel, K.prod_pairs, K.prod_pairs, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    rw [u.2, K.odd_B_even]
  simp only [key]
  rw [K.sum_pairs (fun u a b => (hFactor true (y u.1) a * hFactor true (y (K.B u.1)) b) *
      phase (a && b) * (hFactor false a (x u.1) * hFactor true b (x (K.B u.1))))]
  simp only [pair_sum, BellMatching.amplitude, pairs_false, pairs_true]

/-- **`app:switched-readout` (b) / `lem:catalyst-bell`: Bell bras along `B`
are swap eigenbras.** `⟨β'| R_B B = (-1)^{q_0(β')} ⟨β'| R_B`, with singlet
parity `m = q_0(β')`. Reuses `BellMatching.swap_matching`. -/
theorem bra_B (β' : R → Bool) (ψ : Ket R) :
    K.RB (relabel K.B ψ) β' = phase (K.q0 β') * K.RB ψ β' := by
  rw [RB_apply, RB_apply, Finset.mul_sum]
  let e : (R → Bool) ≃ (R → Bool) := Equiv.arrowCongr K.B.symm (Equiv.refl Bool)
  have he (y : R → Bool) : e y = y ∘ K.B := by
    funext r; simp [e, Equiv.arrowCongr_apply]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [relabel, he]
  have hx : (x ∘ K.B) ∘ K.B = x := by funext r; simp [K.B_invol]
  rw [hx, BellMatching.swap_matching K.pairs K.B, mul_assoc]
  · congr 1
    rw [BellMatching.eigenSign, phase_q0]
    exact Finset.prod_congr rfl fun u _ => by rw [Bool.and_comm]
  · intro p b
    cases b
    · rfl
    · exact K.B_invol p.1

/-- `⟨β'| R_B B^{c} = (-1)^{c q_0(β')} ⟨β'| R_B` for a control bit `c`. -/
theorem bra_B_pow (c : Bool) (β' : R → Bool) (ψ : Ket R) :
    K.RB (relabel (K.B ^ c.toNat) ψ) β' = phase (K.q0 β' && c) * K.RB ψ β' := by
  cases c
  · simp [phase]; rfl
  · simpa using K.bra_B β' ψ

omit [Fintype R] [DecidableEq R] in
theorem relabelBits_A_pow_twice (h : Bool) (β : R → Bool) :
    relabelBits (K.A ^ h.toNat) (relabelBits (K.A ^ h.toNat) β) = β := by
  funext r
  simp [relabelBits, A_pow_symm, K.A_pow_invol]

/-- **`lem:switched-readout`.** For all control bits `p, h` and every raw
Bell outcome `β'`, with the relabelled Bell string `β = A^h β'` and the
singlet parity `m = q_0(β')`:
`⟨β'| R_B (BA)^{p⊕h} = (-1)^{m (p⊕h)} ⟨β| H_all (-1)^{hΔq} (-1)^{q_0} H_odd A^p`
(as linear functionals on `Ket R`), and
`m = q_0(β') = q_0(β) + h Δq(β) (mod 2)`. -/
theorem switched_readout (p h : Bool) (β' : R → Bool) :
    let β := relabelBits (K.A ^ h.toNat) β'
    let m := K.q0 β'
    (∀ ψ : Ket R, K.RB (relabel ((K.B * K.A) ^ (xor p h).toNat) ψ) β' =
      phase (m && xor p h) *
        hAll (phaseOp (fun z => h && K.dq z) (phaseOp K.q0 (K.hOdd (relabel (K.A ^ p.toNat) ψ))))
          β) ∧
    m = xor (K.q0 β) (h && K.dq β) := by
  intro β m
  refine ⟨fun ψ => ?_, ?_⟩
  · have factor : (K.B * K.A) ^ (xor p h).toNat =
        K.B ^ (xor p h).toNat * K.A ^ h.toNat * K.A ^ p.toNat := by
      have AA : K.A * K.A = 1 := by ext r; simp [K.A_invol]
      cases p <;> cases h <;> simp [AA]
    rw [factor, ← relabel_mul, ← relabel_mul, bra_B_pow, bra_switch]
  · rw [← K.q0_relabel h β]
    simp only [β, relabelBits_A_pow_twice, m]

/-! ## The native circuit for `R_B` -/

/-- The pairs of `B` indexed by `Fin k`, `k` the number of pairs. -/
noncomputable def nativePairs : BellMatching.Matching (Fin (Fintype.card K.Even)) R :=
  (Equiv.prodCongr (Fintype.equivFin K.Even).symm (Equiv.refl Bool)).trans K.pairs

/-- The native circuit for `R_B` (`NativeBellMatching.matched`): Hadamards on
the odd wires, the `CZ` layer on the pairs of `B` (compiled by
`GraphPhase.compile` on one clean ancilla per pair, since the native gate set
has no `CZ`), and Hadamards on all wires. -/
noncomputable def nativeRB : Program (R ⊕ Fin (Fintype.card K.Even)) :=
  NativeBellMatching.matched K.nativePairs

/-- The native circuit implements `R_B = H_all (-1)^{q_0} H_odd` cleanly. -/
theorem native_RB (ψ : Ket R) : run K.nativeRB (cleanInput ψ) = cleanInput (K.RB ψ) := by
  rw [nativeRB, NativeBellMatching.matched_action]
  congr 1
  funext y
  rw [RB_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simp only [BellMatching.amplitude]
  exact Equiv.prod_comp (Fintype.equivFin K.Even).symm
    (fun u => Teleportation.bra (y (K.B u.1)) (y u.1) (x u.1) (x (K.B u.1)))

/-- The native circuit for `R_B` has depth `7` (the paper's `H; CZ; H` has
depth `3`; the native `CZ` layer costs `5`). -/
theorem nativeRB_depth : depth K.nativeRB = 7 := NativeBellMatching.matched_depth _

end Register

end DepthReduction.Manuscript.SwitchedReadout
