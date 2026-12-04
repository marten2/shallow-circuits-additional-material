module

public import DepthReduction.Manuscript.Relay.StageStep
public import DepthReduction.Manuscript.Flag

/-! # The relayed seed pass (`lem:relayed`)

The relayed seed pass as a `Paper.Composition.Pass` from the source
`U = C_{d+1} T_d C_d ⋯ T_1 C_1` (`srcActive S`, the output of the flag pass)
to the relayed chain `H_{Y_m} D_m ⋯ H_{Y_1} D_1` retained next to its
spectators (`activeOf (relayChain S) (Relay.spectators S)`), and the bundled
statement of `lem:relayed` (`construction.tex`, `sec:relay`).

* `Relay.exact`: the identity
  `C_out H_{Y_m} D_m ⋯ H_{Y_1} D_1 C_in |ψ⟩|0⟩ = U|ψ⟩ ⊗ |η⟩` with `η`
  independent of `ψ` (assembled from `reorder`, `init`,
  `stage_step`, `inv_upTo` of `Relay/StageStep.lean` and `final_step` of `Relay/Final.lean`);
* `relayPass`: the pass; `relayPass_cliffords` (Clifford exteriors),
  `relayPass_prep` (`≤ 72`), `relayPass_unprep` (`≤ 4 · 72`, the default
  inverse preparation), `relayPass_width` (`lem:relayed`(f));
* `relayed`: `lem:relayed` (a)–(h) in one statement.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript

open Circuit Bank

variable {N : ℕ} (S : Source N)

namespace Relay

/-- `lem:relayed`, main identity: `C_out H_{Y_m} D_m ⋯ H_{Y_1} D_1 C_in |ψ⟩|0⟩
= U|ψ⟩ ⊗ |η⟩` with `η` independent of `ψ` (the exteriors are `before`,
`after`; `C_in` is `prep` followed by `before`). -/
theorem exact : ∃ η : Ket (resource S).Wire, ∀ ψ,
    run (after S) ((activeOf (relayChain S) (spectators S)).op
      (run (before S) (relabel (layout S)
        (tensor ψ (run (prep S) (NativeBank.basis fun _ => false)))))) =
      relabel (layout S) (tensor (S.run ψ) η) := by
  obtain ⟨η, hη⟩ := final_step S (inv_upTo S S.tDepth le_rfl)
  refine ⟨relabel (siteEquiv S) η, fun ψ => ?_⟩
  rw [init_eq, reorder, stagesUpTo_last, after_eq, hη]
  have hx := congrFun (layout_dataSite S)
  funext x
  simp only [relabel, tensor]
  have h1 : ((x ∘ ⇑(globEquiv S)) ∘ ⇑(dataSite S)) ∘ Sum.inl = (x ∘ ⇑(layout S)) ∘ Sum.inl := by
    funext q; exact congrArg x (hx (.inl q)).symm
  have h2 : ((x ∘ ⇑(globEquiv S)) ∘ ⇑(dataSite S)) ∘ Sum.inr =
      ((x ∘ ⇑(layout S)) ∘ Sum.inr) ∘ ⇑(siteEquiv S) := by
    funext w; exact congrArg x (hx (.inr w)).symm
  rw [h1, h2]

end Relay

/-- The relayed seed pass: from the source on its data wires to the relayed
chain retained next to the data and auxiliary wires. -/
def relayPass :
    Paper.Composition.Pass (srcActive S) (activeOf (relayChain S) (Relay.spectators S)) where
  resource := Relay.resource S
  layout := Relay.layout S
  prep := Relay.prep S
  before := Relay.before S
  after := Relay.after S
  transcript := (Relay.exact S).choose
  correct := (Relay.exact S).choose_spec

/-- The exteriors of the relayed pass are Clifford. -/
theorem relayPass_cliffords : (relayPass S).cliffords :=
  ⟨Relay.before_clifford S, Relay.after_clifford S⟩

theorem relayPass_prep : depth (relayPass S).prep ≤ Relay.prepBound := Relay.prep_depth S

/-- The default unpreparation (the gate-by-gate inverse) has depth `≤ 4 · 72`. -/
theorem relayPass_unprep : depth (relayPass S).unprep ≤ 4 * Relay.prepBound := by
  change depth (Inverse.program (Relay.prep S)) ≤ _
  rw [Inverse.depth_program]
  exact Nat.mul_le_mul_left 4 (Relay.prep_depth S)

/-- `lem:relayed`(f) for the fresh register of the pass. -/
theorem relayPass_width (ℓ : ℕ) (h : S.Sparse ℓ) :
    Fintype.card (relayPass S).resource.Wire ≤
      (S.tDepth + 1) * (344 * N ^ 2 + 2 * N * ℓ + 160 * N) :=
  Relay.width S ℓ h

/-- **`lem:relayed`** (Hadamard–diagonal form with frame labels), for a source
whose Cliffords all have spread at most `ℓ ≥ 1`:
* (a) `m = d + 1` blocks;
* (b) adjacent use: `D_{j+1}` reads only its native shifts `Y_ro`, `Y_j` and
  `Y_{j+1}`; the chain is an adjacent-block Hadamard–diagonal chain;
* (c) degree `≤ 4`, and `≤ 3` for the write-only block;
* (d) `|Y_{j+1}| = 8 τ_{j+1} + 2n` (`τ_{d+1} = 0`);
* (e) `|D_{j+1}| ≤ 126 ℓ (τ_{j+1} + n)` and `L_0 ≤ (d+1) · 2n (1+6ℓ) 9`;
* (f) the fresh register has width `≤ (d+1)(344 n² + 2nℓ + 160 n)`;
* (g) `C_in` has depth `≤ 72 + 7`, `C_out` depth `≤ 7`, exteriors Clifford;
* (h) incidence `a_0 ≤ 8 (108 ℓ + 2) + 1 = O(ℓ)`;
and the exact identity `relayPass` (`Relay.exact`). -/
theorem relayed (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : S.Sparse ℓ) :
    (relayChain S).banks.length = S.tDepth + 1 ∧
    (∀ j p, (relayChain S).banks[j]? = some p → ∀ t ∈ p, ∀ w ∈ t,
      (∃ i, w = .source j i) ∨ relayCut S j w = true ∨ relayCut S (j + 1) w = true) ∧
    IsHD (relayChain S) ∧
    DegreeLE (relayChain S) 4 ∧ (∀ p ∈ (relayChain S).banks.getLast?, degreeLE p 3) ∧
    (∀ j ≤ S.tDepth, (Finset.univ.filter fun w : (relayChain S).Register =>
      relayCut S (j + 1) w.val = true).card = 8 * S.tCount j + 2 * N) ∧
    (∀ j p, (relayChain S).banks[j]? = some p → p.length ≤ 126 * ℓ * (S.tCount j + N)) ∧
    (relayChain S).sites ≤ (S.tDepth + 1) * (2 * N * ((1 + 6 * ℓ) * 9)) ∧
    Fintype.card (relayPass S).resource.Wire ≤
      (S.tDepth + 1) * (344 * N ^ 2 + 2 * N * ℓ + 160 * N) ∧
    depth (relayPass S).prep ≤ 72 ∧ depth (relayPass S).before ≤ 7 ∧
      depth (relayPass S).after ≤ 7 ∧ (relayPass S).cliffords ∧
    incidence (relayChain S) ≤ 8 * (108 * ℓ + 2) + 1 :=
  ⟨relayed_blocks S, relayed_uses S, relayChain_isHD S, relayChain_degreeLE S,
    relayed_last_degree S, relayed_register S, relayed_terms S ℓ hℓ h, relayed_sites S ℓ h,
    relayPass_width S ℓ h, Relay.prep_depth S, Relay.before_depth S, Relay.after_depth S,
    relayPass_cliffords S, relayed_incidence S ℓ h⟩

end DepthReduction.Manuscript

end
