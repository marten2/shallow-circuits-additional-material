module

public import DepthReduction.Manuscript.MergePassAux3
public import DepthReduction.Manuscript.MergePassAuxW

/-! # The merge pass as a `Paper.Composition.Pass` (`lem:pass-compose`)

One merge pass of the manuscript (arXiv v1, counting.tex,
`lem:pass-compose`, with `lem:general-merge` applied to all pairs in parallel
on one fresh register and the copies and terminal targets of `lem:count`)

The pass replaces the chain `V = H_{Y_m} D_m ⋯ H_{Y_1} D_1` of a round state
`s` (old chain `c = s.chain`, banks `0, …, m-1`, `n = nPairs c` pairs) by the
merged chain `𝓑_new = mergeChain c` (`Manuscript.MergeChain`) on
`Pos c = c.Register ⊕ Res c`, and realizes
`C_out 𝓑_new C_in P |ψ⟩|0⟩_R = (V|ψ⟩)_{Y → W_out} ⊗ |η⟩_{W_aux}`.

* **Emitter** (`mergeEmitter`): next chain `mergeChain`, fresh register
  `Res`, placement `Subtype.val` (the new chain's names already are
  `c.Register ⊕ Res c`).
* **Preparation `P`** (`prepProgram`, `lem:pass-compose`(a)): the compiled
  `P_res` of every pair (`PairData.prepProg`, `Manuscript.PairPrograms`) on
  disjoint parts of `R`, in parallel (`pairsProg`); then the copy encoders
  `E_p = H^{⊗p} R_p H` (`NativeSlots.encode`, `lem:count` invariant (a)) on
  every record wire with `p - 1 ≥ 1` copies, in parallel (`encProg`); then
  `H` on every terminal target `t^{ret}` (`|+⟩` initialization, `retLayer`).
* **`C_in`** (`enterProg`, `lem:pass-compose`(c)): one layer of routing
  Hadamards (`cInHadamard`: the original wire of a one-sided `Y_0` wire of a
  pair `J ≥ 1`, and pair `J`'s output `W_2^{(J)}(a)` of a two-sided wire),
  then the Bell measurements `𝓑` of all pairs, pair by pair, each measuring
  the input position `dataPos` (the original wire, or `W_2^{(J-1)}(a)` on a
  two-sided wire) against its port.
* **`C_out`** = `Gadget.pre ++ interactions axes.reverse`:
  `pre` (`preProg`) is one Hadamard layer on the fresh wires that are cut in
  the merged chain but read by no merged bank (`H_read` of such wires is not
  in `ActiveChain.steps`, which only touches register wires; design §14.5)
  and on the retiring `W_2` outputs (the `H_{Y_{2J+2}}` of a `leftOnly` or
  last-pair `Y_2` wire), followed by the output relabeling
  `Y → W_out` as physical swaps (`outSwaps`, three CNOTs each) of every old
  register wire `a` with its output work wire `W_out(a)` (`outRes`): `W_0`
  for `Y_0`, `W_1^{post}` for `Y_1`, the retiring `W_2` for a retiring `Y_2`
  wire. The frame axes (`mergeAxes`) are the linear controlled-Pauli
  corrections read off single transcript wires, all at positions **after**
  the swap (`axesOf`):

  | output of `a` | `X` axes | `Z` axes |
  |---|---|---|
  | `W_0^{(J)}` (`Y_0`) | `w_lab(a)` | `β_0` (`betaRes`), `α_2^{(J-1)}` (two-sided), `t^{ret}_{w0Z}` |
  | `W_1^{post,(J)}` (`Y_1`) | `β_1`, `e = W_1^{pre}`, `t^{ret}_{w1X}` | `α_1`, `t^{ret}_{w1Z}` |
  | retiring `W_2^{(J)}` | `β_2`, `t^{ret}_{w2X}` | `α_2` |

  These are the exponents of `P_out` of `lem:general-merge`, with
  `α_0 ⊕ a_in = w_lab` (`general_merge_lab`), the nonlinear parts
  `m_1^{(W_0)}, m_1^{(W_1)}, m_2^{(W_1)}, m_2^{(W_2)}` read off the terminal
  targets written by the retired-frame writers, and the retiring `W_2` frame
  exchanged by its `H`.

**Results.**
* `merge_branches`: the transcript form of `lem:pass-compose`(d)
  (`Gadget.Branches`) under `IsHD` and `Y_ro = ∅`. Proof (design §10):
  `measured_eq` (`Manuscript.MergePassAux1`) rewrites the gadget in **stage
  order** (pair `J`'s Bell measurements, merged block `J`, its whole cut, and
  the hand-off `H_{Y_{2J+2}}`), using what the merged blocks read
  (`Manuscript.MergePassAuxR`); the stage invariant `Inv`
  (`Manuscript.MergePassAux2`) holds initially (`init_inv`,
  `Manuscript.MergePassAuxInit`), is preserved by every stage (`inv_step`)
  and yields the branch identity after the last one (`final_branches`,
  `Manuscript.MergePassAux3`; one stage is `stage_formula` of
  `Manuscript.MergePassAuxV`, the final block and output swaps are in
  `Manuscript.MergePassAuxF`).
* `mergePass`: the pass (`Gadget.pass`); `mergePass_cliffords`
  (`lem:pass-compose`(c), Clifford-ness only), `mergePass_prep`
  (`lem:pass-compose`(a): depth `≤ mergePrepBound k = prepBound k + 4` for
  degree `≤ k`, a function of `k` only: the pair preparations, the encoders
  `E_p` (depth 3) and the `|+⟩` layer on the terminal targets),
  `mergePass_unprep` (the default inverse preparation, depth
  `≤ 4 · mergePrepBound k`); `mergePass_prepDepth`, `mergePass_unprepDepth`:
  the same at `max k 10`, the shape design §10/§13 iterates (the design's
  `prepBound (max k 10)` does not account for the encoders and the terminal
  targets, so the bound is `mergePrepBound (max k 10) = prepBound (max k 10) + 4`);
* `mergePass_chain`: the next chain is `mergeChain c`, an HD chain
  (`def:hd-chain`(iv)) with `m' = ⌈m/2⌉ + 1` banks and degree `≤ 10`
  (`lem:pass-compose`(b));
* `mergeRes_card`, `mergePass_width`: the fresh register `R` of the pass,
  including the destination-specific copies, the terminal targets and the
  private scratch of the compiled preparations, has at most `Kw k · L · a`
  wires for an HD chain of degree `≤ k` with `L` monomials and incidence `a`
  (`lem:general-merge`(c) and the proof of `lem:count`: `O(L + La)` inner
  catalysts and `O(La)` copies; `Manuscript.MergePassAuxW`);
* `pass_compose`: all of the above in one statement.

The circuit data (emitter, `P`, `C_in`, `C_out`, axes, gadget) are defined
in `Manuscript.MergePassAux0`. The growth of the *new chain*
(`L' ≤ K L a^5`, `a' ≤ K a^4`) is `lem:count`, a separate module; it is not
the width of `R` bounded here.
-/
@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## The pass -/

section Pass

variable (s : RoundState)

/-- **`lem:pass-compose`(d)** in transcript form: for every transcript `r` of
the fresh register, the measured state is the ordered frame word of
`mergeAxes` read off `r`, applied to `c_r · V|x⟩` with `c_r` independent of
the old basis input `x`. -/
theorem merge_branches (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    (mergeGadget s).Branches := by
  intro r
  obtain ⟨cr, hcr⟩ := final_branches h (inv_upTo h hro (nPairs s.chain) le_rfl) r
  exact ⟨cr, fun x => by rw [Gadget.measured, ← Gadget.measured, measured_eq s h x]; exact hcr x⟩

/-- **The merge pass** (`lem:pass-compose`) as a `Paper.Composition.Pass` from
the round state `s` to the next one, whose chain is `mergeChain s.chain`. -/
def mergePass (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    Paper.Composition.Pass s.model (mergeEmitter.advance s).model :=
  (mergeGadget s).pass (merge_branches s h hro)

variable {s}

/-- The exterior programs of the merge pass are Clifford
(`lem:pass-compose`(c); constant depth is not tracked). -/
theorem mergePass_cliffords (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    (mergePass s h hro).cliffords :=
  Gadget.pass_cliffords _ _

@[simp] theorem mergePass_resource (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    (mergePass s h hro).resource = mergeEmitter.fresh s := rfl

theorem mergePass_prep_eq (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    (mergePass s h hro).prep = prepProgram s.chain := rfl

theorem mergePass_unprep_eq (h : IsHD s.chain) (hro : NoReadOnly s.chain) :
    (mergePass s h hro).unprep = Inverse.program (prepProgram s.chain) := rfl

end Pass

/-! ## Depth of the preparation -/

section Depth

/-- The depth bound of the merge-pass preparation for degree `≤ k`: the pair
preparations (`prepBound k`), the encoders (`3`) and the terminal targets
(`1`). -/
def mergePrepBound (k : ℕ) : ℕ := prepBound k + 4

theorem prepBound_mono : Monotone prepBound := by
  intro a b hab
  have := catDepth_mono (max_le_max hab (le_refl 5))
  unfold prepBound
  omega

variable {c : ActiveChain}

theorem pairsProg_depth {k : ℕ} (hk : DegreeLE c k) : depth (pairsProg c) ≤ prepBound k :=
  FamilyPreparation.program_depth _ _ _ _ _ _ fun J _ =>
    ((pairData c J).prep_depth).trans (prepBound_mono (maxArity_le hk J))

theorem encProg_depth : depth (encProg c) ≤ 3 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ => (NativeSlots.encode_depth _).le

/-- **`lem:pass-compose`(a)**: the preparation has depth bounded by a function
of the degree only. -/
theorem prepProgram_depth {k : ℕ} (hk : DegreeLE c k) : depth (prepProgram c) ≤ mergePrepBound k := by
  have h1 := pairsProg_depth hk
  have h2 := encProg_depth (c := c)
  simp only [prepProgram, depth, List.length_append, List.length_singleton] at *
  unfold mergePrepBound
  omega

theorem mergePass_prep {s : RoundState} (h : IsHD s.chain) (hro : NoReadOnly s.chain) {k : ℕ}
    (hk : DegreeLE s.chain k) : depth (mergePass s h hro).prep ≤ mergePrepBound k :=
  prepProgram_depth hk

theorem mergePass_unprep {s : RoundState} (h : IsHD s.chain) (hro : NoReadOnly s.chain) {k : ℕ}
    (hk : DegreeLE s.chain k) : depth (mergePass s h hro).unprep ≤ 4 * mergePrepBound k := by
  change depth (Inverse.program (prepProgram s.chain)) ≤ _
  rw [Inverse.depth_program]
  exact Nat.mul_le_mul_left 4 (prepProgram_depth hk)

theorem mergePrepBound_mono : Monotone mergePrepBound := fun _ _ hab =>
  Nat.add_le_add_right (prepBound_mono hab) 4

/-- The preparation depth in the shape iterated by `thm:hd-compression`
(design §10 `mergePass_prepDepth`, §13): a pass from degree `≤ k` has
preparation depth `≤ mergePrepBound (max k 10)`, and every later pass (degree
`≤ 10`) the same bound. -/
theorem mergePass_prepDepth {s : RoundState} (h : IsHD s.chain) (hro : NoReadOnly s.chain)
    {k : ℕ} (hk : DegreeLE s.chain k) :
    depth (mergePass s h hro).prep ≤ mergePrepBound (max k 10) :=
  (mergePass_prep h hro hk).trans (mergePrepBound_mono (le_max_left _ _))

theorem mergePass_unprepDepth {s : RoundState} (h : IsHD s.chain) (hro : NoReadOnly s.chain)
    {k : ℕ} (hk : DegreeLE s.chain k) :
    depth (mergePass s h hro).unprep ≤ 4 * mergePrepBound (max k 10) :=
  (mergePass_unprep h hro hk).trans
    (Nat.mul_le_mul_left 4 (mergePrepBound_mono (le_max_left _ _)))

end Depth

/-! ## Width of the fresh register -/

section Width

/-- **The fresh register of one merge pass** (design §10 `mergeRes_card`;
`lem:general-merge`(c), proof of `lem:count`): for an HD chain of degree
`≤ k`, `|R| ≤ Kw k · L · a`, counting the Bell, work and label wires, the
outer and inner catalysts, the destination-specific copies, the terminal
targets and the private scratch of the compiled preparations. `IsHD` is used
only to see that every wire of a pair is read by one of its two banks. -/
theorem mergeRes_card {s : RoundState} (h : IsHD s.chain) {k : ℕ} (hk : DegreeLE s.chain k) :
    Fintype.card (mergeEmitter.fresh s).Wire ≤ Kw k * s.chain.sites * incidence s.chain :=
  Width.card_res_le h hk

/-- The resource register of the merge pass has at most `Kw k · L · a` wires. -/
theorem mergePass_width {s : RoundState} (h : IsHD s.chain) (hro : NoReadOnly s.chain) {k : ℕ}
    (hk : DegreeLE s.chain k) :
    Fintype.card (mergePass s h hro).resource.Wire ≤ Kw k * s.chain.sites * incidence s.chain :=
  mergeRes_card h hk

end Width

/-! ## The merged chain and `lem:pass-compose` -/

section Statement

variable (s : RoundState)

/-- **`lem:pass-compose`(b)** (chain part): the next chain is the merged chain,
an HD chain (`def:hd-chain`(iv)) with `m' = ⌈m/2⌉ + 1` banks and degree
`≤ 10`. No hypothesis on the old chain is needed. -/
theorem mergePass_chain :
    (mergeEmitter.advance s).chain = mergeChain s.chain ∧
    IsHD (mergeEmitter.advance s).chain ∧
    (mergeEmitter.advance s).chain.banks.length = (s.chain.banks.length + 1) / 2 + 1 ∧
    DegreeLE (mergeEmitter.advance s).chain 10 :=
  ⟨rfl, merge_IsHD s.chain, merge_length s.chain, merge_degree s.chain⟩

/-- **`lem:pass-compose`** (one merge pass). For a round state whose chain is
an HD chain with `Y_ro = ∅` and degree `≤ k`, the merge pass is a
`Paper.Composition.Pass` (the identity
`C_out 𝓑_new C_in P |ψ⟩|0⟩_R = (V|ψ⟩)_{Y → W_out} ⊗ |η⟩` with `η`
independent of `ψ` is `Pass.correct`) such that
* (c) its exteriors are Clifford;
* (a) `P` acts on `R` only and has depth `≤ prepBound k + 4`, and its
  inverse depth `≤ 4 (prepBound k + 4)`;
* (b) the new chain is the merged chain, an HD chain with
  `m' = ⌈m/2⌉ + 1` banks and degree `≤ 10`;
* the fresh register `R` has at most `Kw k · L · a` wires. -/
theorem pass_compose (h : IsHD s.chain) (hro : NoReadOnly s.chain) {k : ℕ}
    (hk : DegreeLE s.chain k) :
    (mergePass s h hro).cliffords ∧
    depth (mergePass s h hro).prep ≤ mergePrepBound k ∧
    depth (mergePass s h hro).unprep ≤ 4 * mergePrepBound k ∧
    (mergeEmitter.advance s).chain = mergeChain s.chain ∧
    IsHD (mergeEmitter.advance s).chain ∧
    (mergeEmitter.advance s).chain.banks.length = (s.chain.banks.length + 1) / 2 + 1 ∧
    DegreeLE (mergeEmitter.advance s).chain 10 ∧
    Fintype.card (mergePass s h hro).resource.Wire ≤ Kw k * s.chain.sites * incidence s.chain :=
  ⟨mergePass_cliffords h hro, mergePass_prep h hro hk, mergePass_unprep h hro hk,
    (mergePass_chain s).1, (mergePass_chain s).2.1, (mergePass_chain s).2.2.1,
    (mergePass_chain s).2.2.2, mergePass_width h hro hk⟩

end Statement

end

end DepthReduction.Manuscript.Merge
