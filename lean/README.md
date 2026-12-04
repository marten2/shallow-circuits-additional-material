# Depth reduction for Clifford+T circuits with fanout

This Lean 4 + Mathlib package formalizes the main theorem of the arXiv v1 manuscript.
Its main theorem, `thm:main`, says that every bounded-arity Clifford+T circuit
has an exact, clean implementation of absolute constant depth over
`{H, S, T, CNOT, fanout}`. The formalization is
`DepthReduction.Manuscript.main` in
[`DepthReduction/Manuscript/Main.lean`](DepthReduction/Manuscript/Main.lean).
It follows the manuscript's construction: a flag pass, the relayed seed pass
(`lem:relayed`), the merge rounds of `thm:hd-compression`, and a terminal
compiler with forward–flip–inverse restoration (`cor:main-from-hd`).

The package also contains an optimized construction with native depth 144
(`DepthReduction.Efficient.direct_144_main`) and an older construction from
an earlier single-file draft (`DepthReduction.Paper.main`).
These are described in the last sections.

## What `Manuscript.main` proves

```lean
theorem DepthReduction.Manuscript.main :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p depthBound
        (ordinaryPolynomial n p.length * 2 ^ (ordinaryExponent * (p.length + 1) ^ 2))) ∧
    (∀ (n ℓ : ℕ) (S : Source n), S.Sparse ℓ →
      Paper.implementsWithin S.program depthBound
        (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2)))
```

The notions in the statement are the following.

* **Circuits.** `Circuit.Gate` has the native gates `H`, `S`, `T`, `CNOT`
  and `fanout` (one control, any finite set of targets). A `Circuit.Layer`
  is a list of gates with pairwise disjoint supports, and a
  `Circuit.Program` is a list of layers. `Circuit.depth` is the number of
  layers. A ket is an arbitrary complex amplitude function on basis states,
  not necessarily normalized.
* **Clean implementation** (`def:clean`). `Circuit.Clean c U` holds if there
  is one phase `ζ` with `‖ζ‖ = 1` such that, for every ket `ψ`, running `c`
  on `ψ` with all ancillas at zero gives `ζ · (U ψ)` with all ancillas at
  zero. Since `ψ` is an arbitrary amplitude function and `run` is linear,
  this covers inputs entangled with a reference system.
* **`Paper.implementsWithin p D W`.** There is an ancilla register `a` and a
  program `c` on `Fin n ⊕ a.Wire` with `Circuit.Clean c (run p)`,
  `depth c ≤ D`, and at most `W` wires in total (data plus ancillas).
* **Ordinary clause.** `p` is any native program on `n` wires with no fanout
  gate (`Seed.ordinary`), so its gates are `H`, `S`, `T` and `CNOT`
  (`def:cliffordT`). Its depth is `D = p.length`. The width bound is
  `ordinaryPolynomial n D · 2^(ordinaryExponent · (D+1)²)`, that is
  `poly(n, D) · 2^O((D+1)²)`.
* **T-depth clause.** A `Manuscript.Source n` is
  `U = C_{d+1} T_d C_d ⋯ T_1 C_1` on `n` qubits. Each `C_j` is a native
  Clifford program (no `T` gate). Each `T_j` assigns to every qubit the
  identity, `T` or `T†`. `S.tDepth = d`. Since the gate set has no `T†`,
  `Manuscript.Source.run` gives the unitary semantically, and `S.program` is a native
  program for it that writes `T†` as `T^7` (`Manuscript.Source.program_run`).
  `S.Sparse ℓ` says that every `C_j`, including `C_{d+1}`, has spread at most
  `ℓ` (`def:spread`): every row and every column of its binary symplectic
  matrix (`Seed.Native.Spread.tableau`) has weight at most `ℓ`
  (`Seed.Native.Spread.Sparse`). The width bound is
  `mainPolynomial n d · (ℓ+2)^(mainExponent · (d+1)²)`, that is
  `poly(n, d) · (ℓ+2)^O((d+1)²)`.
* **Width envelopes** (`Manuscript/Assembly.lean`, namespace
  `DepthReduction.Manuscript.Assembly`).
  `mainPolynomial n d = widthConstant · ((n+1)(d+1))^8` and
  `ordinaryPolynomial = mainPolynomial`.
  `mainExponent = 45 · Manuscript.Envelopes.logFactor (Manuscript.Compression.bigK 4)`
  and `ordinaryExponent = 3 · mainExponent` are absolute constants. The
  paper writes `poly(n) 2^O(D²)` and `poly(n) ℓ^O(d²)`. Lean keeps the
  factor `poly(d)` in the prefactor and uses the base `ℓ + 2`. This also
  covers `d = 0` and `ℓ ≤ 1`. For `ℓ ≥ 2` the two forms are equivalent.
* **Depth.** Both clauses use the same absolute bound `Manuscript.depthBound`,
  and `Manuscript.depthBound_eq : depthBound = 782753985`. The bound is
  `max 72 m + max 288 (4m) + 790` with `m = Manuscript.Merge.mergePrepBound 10 = 156,550,639`,
  the preparation depth of one merge round at degree 10. This term comes from
  the generic native preparation of the arity-10 catalyst state
  (`Manuscript.CatalystSplitting.catalyst_preparation`), whose depth is linear in its
  1,057,773 wires. The preparations count once forward and at most four times
  for their inverses. The terminal compiler adds
  `Paper.Composition.compiledDepthBound 4 = 790` layers.

`Main.lean` also proves `Manuscript.source_reduction` (the T-depth clause on
its own), `Manuscript.main_spreadSource` (the second clause for the existing
sources `Seed.Native.Spread.Source`, the shape used by `Paper.main`) and
`Manuscript.main_weak` (the same circuit with the weaker width
`poly(n, d, ℓ)^O(d³)`, without the incidence half of `lem:count`).

**Axioms.** `Manuscript.main` and every other theorem in the package use no
`sorry`, `admit`, `axiom`, or `native_decide`. The only axioms used are Lean's
standard `[propext, Classical.choice, Quot.sound]`.

**Scope notes for `Manuscript.main`.**

* The explicit depth of `rem:explicit-depth` (`h* ≤ 5042`, output T-depth 122)
  is not proved in the `Manuscript` track; its constant is 782,753,985 because
  it uses the generic catalyst preparation and the 72-layer general Clifford
  compiler. The separate `Efficient` track proves native depth ≤ 144.
* For `lem:pass-compose`(c) and `lem:relayed`(g), only the Clifford property of
  the per-pass exterior Cliffords is certified. The composite exteriors are
  recompiled once by the general Clifford compiler. The relayed pass bounds
  the depths of its preparation and exteriors (≤ 72, ≤ 7, ≤ 7), without
  tracking the depth of each relayed block `H_{Y_j} D_j`.
* `lem:one-wire-merge` and `lem:one-pass-merge` are not formalized separately
  (they are special cases of `lem:general-merge`). The measured gadgets
  (`lem:t-measured`) are formalized in `Manuscript/Measured.lean` but are not
  used by `Manuscript.main`.
* The case `d = 0` is not treated separately; it runs the same pipeline.
  The ordinary clause goes through the T-depth-`D` source
  `Manuscript.ofOrdinary p` of spread at most 4, whose flagged relayed chain
  has `m = 3D + 1` blocks.

## Verified consequences

Core exact consequences (ordinary shallow circuits, quantum `NC`, shared-workspace
serial chunking, and the native fanout part of constant T-depth collapse) live in
[`Manuscript/Consequences.lean`](DepthReduction/Manuscript/Consequences.lean).
The `lem:general-merge` normalization and isolated-pair corollary are in
[`Manuscript/GeneralMergeExtras.lean`](DepthReduction/Manuscript/GeneralMergeExtras.lean).

Import `DepthReduction.Consequences` for the full set of cross-track consequences
(classical clean XOR oracles, CNOT-only fanout expansion, bounded-arity constant
T-depth collapse, approximate synthesis consequences, depth compiler, and weighted
retiming):

* Arbitrary-gate family statements use the explicit `VasconcelosBounded`
  hypothesis. [`Exact/ApproxOrdinary.lean`](DepthReduction/Exact/ApproxOrdinary.lean)
  states the polynomial synthesis-site premise of the standalone synthesis
  lemma and derives it from depth and width in the shallow and QNC
  applications (using a fixed-arity local decomposition certificate with a
  checked instance at arity two).
* [`Exact/ApproxGeneralized.lean`](DepthReduction/Exact/ApproxGeneralized.lean)
  proves the fixed-depth and serial approximate collapses for generalized
  circuits, the approximate collapse of fixed magic levels, and the exact
  clause for native local blocks, with diamond-norm bounds both against the
  encoded zero-work output and on the reduced logical output.

## Building and checking

From this directory:

```sh
lake exe cache get                    # fetch prebuilt Mathlib
lake build DepthReduction.Manuscript  # core arXiv v1 manuscript (~231 modules)
lake build DepthReduction.Efficient   # 144-layer optimized construction
lake build                            # whole package (Manuscript, Efficient, Exact, Consequences)
```

Run the axiom audit after the full build:

```sh
lake env lean Check.lean
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Source map

Labels match the arXiv v1 manuscript. Lean
names are relative to the namespace `DepthReduction`. Files are relative to
`DepthReduction/`, and `M/` stands for `DepthReduction/Manuscript/`.

| Label | Statement | Lean | File |
| --- | --- | --- | --- |
| `thm:main` | Absolute depth `h*`, clean, widths `poly(n)2^O(D²)` and `poly(n)ℓ^O(d²)` | `Manuscript.main`; `Manuscript.source_reduction`, `Manuscript.main_spreadSource`, `Manuscript.depthBound_eq` | `M/Main.lean` |
| `cor:main-from-hd` | `thm:main` from `lem:relayed` and `thm:hd-compression` | `Manuscript.Assembly.reduction`; seed passes `Manuscript.Assembly.seed`; flagging `Manuscript.Flag.pass`, `Manuscript.Flag.flag_sector`; Selinger's Toffoli `Manuscript.Toffoli.toffoli_exact`; forward–flip–inverse restoration and terminal compiler `Paper.Composition.certified_retained_banks` | `M/Assembly.lean`, `M/Flag.lean`, `M/Toffoli.lean`, `PaperCompiled.lean` |
| `thm:hd-compression` | Merging rounds until at most four blocks remain; constant depth; width `poly(w₀+L₀)2^O((m+1)² log a₀)` | `Manuscript.Assembly.hd_compression_paper`, `Manuscript.Assembly.hd_compression_clean_paper` (paper bounds); `Manuscript.Compression.hd_compression_core`, `Manuscript.Compression.hd_compression_clean` (weaker width, no incidence count) | `M/Assembly.lean`, `M/Compression.lean` |
| `lem:pass-compose` | One merge pass | `Manuscript.Merge.pass_compose` (merge pass), `Manuscript.Compression.roundPass_spec` (`Y_ro` elimination plus merge pass), `Manuscript.Elim.elim_spec`; the depth claim of (c) is not formalized, only the Clifford property | `M/MergePass.lean`, `M/Compression.lean`, `M/Elimination.lean` |
| `thm:one-pass` | Second label on `lem:pass-compose` | as for `lem:pass-compose` | |
| `lem:count` | `m' ≤ ⌈m/2⌉+1`, `k' ≤ 10`, `L' ≤ K L a⁵`, `a' ≤ K a⁴` | `Manuscript.Merge.merge_sites_le_Kc` (`L'`), `Manuscript.Merge.Inc.merge_incidence_le` (`a'`), `Manuscript.Merge.merge_degree`, `Manuscript.Merge.merge_length`; copies and receivers in `Manuscript.Merge.mergeChain` | `M/MergeCount.lean`, `M/MainAuxIncidence.lean`, `M/MergeChain.lean` |
| `lem:general-merge` | Fixed-transcript identity of one pair, degrees, frames, `P_res`, normalization, isolated-pair | `Manuscript.Pair.PairData.general_merge`, `general_merge_degree` (b), `general_merge_frame` (c); compiled `P_res`: `prep_exact`, `prep_depth` (a), `scratch_card`; normalization and isolated-pair in `Manuscript.GeneralMergeExtras` | `M/GeneralMerge.lean`, `M/PairPrograms.lean`, `M/GeneralMergeExtras.lean` |
| `lem:relayed` | Relayed Hadamard–diagonal chain of a source, (a)–(h) | `Manuscript.relayed`, `Manuscript.Relay.exact`, `Manuscript.relayPass`; block depth in (g) not tracked | `M/Relay/Pass.lean` |
| `lem:coherent-gadget` | Five-column coherent `T` correction | `Manuscript.TGadget.coherent_gadget`, `Manuscript.TGadget.frame_update`, `Manuscript.TGadget.gadget_factor`; in the chain, for `T` and `T†`: `Manuscript.Relay.frame_update_rot`; rail swap: `Manuscript.RailSwap.railSwap_pauli` | `M/TGadget.lean`, `M/Relay/Gadget.lean`, `M/RailSwap.lean` |
| `lem:t-measured` | Measured `T` gadget | `Manuscript.Measured.tMeasured_frame`, `Manuscript.Measured.tMeasured_output`; not needed for `thm:main` (the construction uses the coherent gadget) | `M/Measured.lean` |
| `lem:popout` | Catalytic pop-out | `Manuscript.Popout.popout`, `Manuscript.Popout.popout_gate` | `M/Popout.lean` |
| `lem:switched-readout` | Switched Bell readout | `Manuscript.SwitchedReadout.Register.switched_readout`; native `R_B`: `Manuscript.SwitchedReadout.Register.native_RB` | `M/SwitchedReadout.lean` |
| `lem:shared-port` | Bell port and hop port | `Manuscript.Teleport.shared_port_bell` (a), `Manuscript.Teleport.shared_port_hop` (b); circuits `Manuscript.Teleport.bell_circuit`, `Manuscript.Teleport.hop_circuit` | `M/Teleport.lean` |
| `lem:gate-teleport` | Gate teleportation | `Manuscript.Teleport.gate_teleport` | `M/Teleport.lean` |
| `lem:catalyst` | Catalyst splitting of `C_k Z` and preparation of `κ` | `Manuscript.CatalystSplitting.catalyst_splitting`, `Manuscript.CatalystSplitting.catalyst_preparation`, `Manuscript.CatalystSplitting.signed_parity_sum` | `M/Catalyst.lean` |
| `lem:catalyst-bell` | Catalyst consumed by Bell readouts | `Manuscript.CatalystSplitting.catalyst_bell` | `M/Catalyst.lean` |
| `lem:one-wire-merge` | One-wire merge | not formalized separately (special case of `lem:general-merge`) | |
| `lem:one-pass-merge` | One-pass merge | not formalized separately (special case of `lem:general-merge`) | |
| `app:coherent-rail-swap` | Coherent rail swap | `Manuscript.RailSwap.railSwap_pauli` | `M/RailSwap.lean` |
| `app:switched-readout` | Proof of `lem:switched-readout` | as for `lem:switched-readout` | `M/SwitchedReadout.lean` |
| `lem:synth` | Compiling arbitrary single-qubit gates (conditional on `VasconcelosBounded`) | `Exact.ApproxOrdinary.arbitrary_one_qubit_family` | `Exact/ApproxOrdinary.lean` |
| `lem:vas-bounded`, `lem:vas-wide`, `rem:vas-gates` | Vasconcelos's approximate synthesis | stated as explicit hypothesis `VasconcelosBounded` / `VasconcelosWide` (external synthesis input) | `Exact/ApproxFamilies.lean`, `Exact/WideFamilies.lean` |
| `lem:hs-parallel` | Høyer–Špalek parallelization | not formalized in its general form; the construction uses the specific fanout-copy compilers below | |
| `cor:parallel-phases` | Parallel bounded-degree phase gates | for Boolean phase polynomials: `Circuit.NativeBank.compile_exact` (one fanout layer of private copies per literal occurrence, AND trees per monomial, copies erased) and `Circuit.TerminalChain.depth_bound` (≤ 52 layers per bank of degree ≤ 12); the general statement is not formalized | `NativeBank.lean`, `TerminalChain.lean` |
| `def:clean` | Clean implementation | `Circuit.Clean`; composition `Manuscript.clean_comp` | `Circuit.lean`, `M/Basic.lean` |
| `def:spread` | Symplectic spread | `Seed.Native.Spread.Sparse`, `Seed.Native.Spread.tableau`; for sources `Manuscript.Source.Sparse` | `SpreadTeleport.lean`, `M/Source.lean` |
| `def:hd-chain` | Adjacent-block Hadamard–diagonal chain | `Manuscript.IsHD` (iv), `Manuscript.DegreeLE` (ii), `Manuscript.IncidenceLE` and `Manuscript.incidence` (v), bundled `Manuscript.HDChain`; four-case routing `Manuscript.route_cases` | `M/HDChain.lean` |
| `def:cliffordT` | Gate set `{H, S, T, CNOT}` | `Circuit.Gate` (also has `fanout`); `Seed.ordinary` excludes fanout; `T†` is `T^7` | `Circuit.lean`, `SeedSize.lean` |
| `def:pauli` | Pauli matrices and Clifford group | no separate definition; Pauli frames are `X`/`Z` exponents such as `Manuscript.RailSwap.pauliXZ`, and Clifford programs are `Circuit.GeneralClifford.IsClifford` (no `T` gate) | `M/RailSwap.lean`, `GeneralClifford.lean` |
| `def:circuit` | Layers, depth, width | `Circuit.Layer`, `Circuit.Program`, `Circuit.depth`, `Circuit.run`; the width is the wire count `Fintype.card (Fin n ⊕ a.Wire)` in `Paper.implementsWithin` | `Circuit.lean`, `Implements.lean` |
| `def:fanout` | Fanout gate | the constructor `Circuit.Gate.fanout` (one control, a finite set of targets) | `Circuit.lean` |
| `rem:fanout-parity` | Fanout equals parity up to Hadamards | not formalized as an identity; the relayed pass computes its shift parities with fanout copies directly | `M/Relay/Stage.lean`, `M/Relay/StageAux3.lean` |
| `def:qnc0f-w` | Classes `QNC⁰_f`, `QAC⁰_f`, `QAC⁰` | not formalized as complexity classes; circuit-family theorems are stated directly on `Circuit.Program` | |
| `def:graph-state` | Graph state | no separate definition; graph states appear inside the rail swap and the measured gadgets | `M/RailSwap.lean`, `M/Measured.lean` |
| `rem:explicit-depth` | `h* ≤ 5042`, output T-depth 122 | not formalized in `Manuscript`; `Manuscript.depthBound = 782753985` (`Efficient.direct_144_main` gives ≤ 144) | `M/Main.lean`, `Efficient/Direct144Theorem.lean` |
| `cor:shallow(i)–(ii)` | Exact and approximate shallow ordinary circuits | `Manuscript.shallow_ordinary`, `Exact.ApproxOrdinary.shallow_local_family` | `M/Consequences.lean`, `Exact/ApproxOrdinary.lean` |
| `prop:chunks` | Serial chunking with one shared workspace | `Manuscript.serial_chunking`, `Manuscript.serial_chunking_polynomial` | `M/Consequences.lean` |
| `cor:nc1(i)–(iii)` | Classical `NC`, exact and approximate quantum `NC` | `Manuscript.Classical.nc_sliced_polynomial`, `Manuscript.qnc_ordinary`, `Exact.ApproxOrdinary.nc_local_family` | `M/ClassicalBounds.lean`, `M/Consequences.lean`, `Exact/ApproxOrdinary.lean` |
| `cor:const-t` | Constant T-depth collapse (native fanout and bounded-arity) | `Manuscript.const_t_fanout`, `Exact.BoundedArity.const_t_bounded_arity` | `M/Consequences.lean`, `Exact/BoundedArity.lean` |
| `cor:approximate-magic-hierarchy`, `cor:general-collapse` | Generalized and fixed-magic approximate collapse | `Exact.ApproxGeneralized.general_collapse_family`, `Exact.ApproxGeneralized.approximate_magic_family` | `Exact/ApproxGeneralized.lean` |

## Layout of `DepthReduction/Manuscript/`

`DepthReduction/Manuscript.lean` imports the core arXiv v1 manuscript modules
(including `Main`, `Consequences`, `GeneralMergeExtras`, `Measured`, and
`BoundedAritySpread`). Cross-track consequences (such as `ApproxConsequences`,
`ClassicalBounds`, `DepthCompiler`, and `WeightedRetime`) are re-exported from
`DepthReduction/Consequences.lean`.

* **Primitives.**
  * `Basic`: amplitude-level tools: Hadamard layers, composition of clean
    implementations, basis permutations `U_F`, the pop-out rule `ZH = HX`,
    the X-shift of a diagonal, and writing polynomials onto fresh targets.
  * `Catalyst`: `lem:catalyst` and `lem:catalyst-bell`, with the clean
    native preparation of `κ`.
  * `Teleport`: `lem:gate-teleport`, `lem:shared-port` and the X-basis
    erasure rule, with native circuits.
  * `RailSwap`: the coherent graph-state rail swap (`app:coherent-rail-swap`).
  * `TGadget`: the five-column coherent `T` correction (`lem:coherent-gadget`).
  * `SwitchedReadout`: `lem:switched-readout` and the native Bell readout `R_B`.
  * `Popout`: `lem:popout`.
  * `Measured`: the measured rail swap and `T` gadget (`lem:t-measured`).
* **Seed track** (source model, flagging and `lem:relayed`).
  * `Source`: the source model `U = C_{d+1} T_d ⋯ T_1 C_1`, its native
    program, `Manuscript.Source.Sparse`, and the conversions from ordinary circuits and
    from `Seed.Native.Spread.Source`.
  * `SparseOps`: closure properties of the spread (composition, blocks,
    layers, embedding).
  * `Toffoli`: Selinger's T-depth-one Toffoli on disjoint seven-qubit blocks.
  * `Flag`: the flagged source `Ũ` and the flag pass (T-depth `3d`, spread
    `196(ℓ+1)`, sector semantics).
  * `Relay/`: the relayed seed pass. `Wires` names the registers,
    `Programs` the native preparation and exteriors, `Chain` the relayed chain
    and its parameters, and `Gadget` and `GadgetMulti` the coherent `T`
    corrections inside it. `Commute` collects commutation facts. `Stage`,
    `StageAux1`–`3`, `StageStep` and `StageStepAux1`–`11` prove the identity
    stage by stage. `Final` handles the last stage and `C_out`. `Pass`
    contains `Manuscript.relayPass`, `Manuscript.Relay.exact` and
    `Manuscript.relayed`.
* **Merge track** (`lem:general-merge`, `lem:count`, `lem:pass-compose`,
  `thm:hd-compression`).
  * `MergeCore`: Pauli frames, polynomial substitution, slicing, parallel
    families.
  * `HDChain`: `def:hd-chain` and the four-case boundary routing.
  * `Round`: emitters, gadgets and the branch condition that turn a
    one-pass identity into a `Paper.Composition.Pass`.
  * `MergeKernels`: adapters K1–K10 from the primitives to the merge.
  * `PairData`: wires, polynomials and operators of one pair.
  * `GeneralMerge`, `GeneralMergeAuxStage`, `GeneralMergeAux`,
    `GeneralMergeAux2`–`10`: the proof of `lem:general-merge`.
  * `GeneralMergeExtras`: normalization and isolated-pair corollary of
    `lem:general-merge`.
  * `PairPrograms`, `PairProgramsAux`: the compiled native `P_res`.
  * `MergeChain`: the merged chain `𝓑_new`, with copies and terminal
    receivers.
  * `MergePass`, `MergePassAux0`–`3`, `MergePassAuxF`, `MergePassAuxInit`,
    `MergePassAuxR`, `MergePassAuxS`–`W`: the merge pass as a
    `Paper.Composition.Pass`, its correctness, depth and width.
  * `Elimination`: the `Y_ro` elimination into monomial-private copies, as a
    pass.
  * `MergeCount`, `MergeCountAux1`–`5`: the monomial half of `lem:count`.
  * `Compression`: the rounds and `thm:hd-compression`.
* **Assembly & consequences.**
  * `Envelopes`: arithmetic that turns the explicit widths into the
    envelopes of `thm:main`.
  * `MainAuxTouch`, `MainAuxBlock`, `MainAuxNext`, `MainAuxIncidence`: the
    incidence half of `lem:count` (`a' ≤ K a⁴`).
  * `Assembly`: `cor:main-from-hd`, the depth constant and the width
    envelopes.
  * `Main`: `thm:main`.
  * `Consequences`, `BoundedAritySpread`: core exact consequences.

## The 144-layer optimized construction

`DepthReduction.Efficient.direct_144_main`
([`DepthReduction/Efficient/Direct144Theorem.lean`](DepthReduction/Efficient/Direct144Theorem.lean))
gives a clean implementation of native depth at most `min(source depth, 144)`
in two cases. The first is every native program `p`, with width
`ProbeSix.sourceWidth147 (OrdinaryFlag.program p)`. The second is every
`Seed.Native.Spread.Source`. If the source depth is at most 144, the
source program itself is used (`Efficient.keep_shorter_source`). The width bound
`Efficient.ProbeSix.sourceWidth147` (`DepthReduction/Efficient/ProbeSixShortFinish.lean`) is
an explicit formula in the encoded native seed `s =
Seed.Native.Spatial.roundState q` with `m` banks:
`twelveClockWidth ((foldedFactoryWidthFactor + 1) · layoutMass s ·
degreeBudget s.chain ^ (32(m+1)²))`, where `layoutMass s` is the seed's wire
count plus its monomial count.

`Efficient.direct_144_envelopes` turns this seed expression into closed-form
bounds for ordinary and bounded-spread sources. The ordinary bound is
`poly144 n D · 2^(exp144 · (D+1)²)`. The bounded-spread bound is
`poly144 n d · (b+2)^(spreadExp144 · (d+1)²)`.
`Efficient.direct_144_manuscript` also handles inverse T rotations in
`Manuscript.Source`, charging seven native T layers per source stage.
Import `DepthReduction.Efficient` for all three declarations.

The construction starts from a 153-layer schedule (`36 + 7 + 67 + 7 + 36`), which is
`Efficient.direct_153_main`. Its main changes to the paper construction are
the following:

* **Six-qubit probe.** A six-qubit right-hand probe replaces the paper's
  probe in the paired-bank rewrite (`Efficient.Probe.branch_exact`,
  `Efficient.ProbeSix.branch_action`, `Efficient.ProbeSix.swap_action`). The
  outgoing frame has degree at most six and new sites have arity at most ten.
* **Catalyst factories.** Reflected factories for a coded catalyst
  resource, built from temporary-AND trees, prepare and clear all catalysts
  of arity at most ten in 36 layers at each end of the 153-layer schedule.
  `Efficient.ProbeSix.Placement.reflected_factory_depth` gives the 35-layer
  bound used from `Efficient.direct_145_main` on.
* **Pivot middle.** The terminal banks, their Hadamards and the flag Pauli
  are folded into one live tape of T clocks with one pivot per rotation
  (`Efficient.Pivots.folded_factory_stage`,
  `Efficient.Pivots.NamedClocks.pivot_exact`,
  `Efficient.Pivots.NamedClocks.middlePivot_depth`). Terminal banks use
  Bell-pair reflections in two T clocks (`Efficient.BellInvolution.exact_action`,
  `Efficient.TerminalBellBank.bank_exact`).
* **Clifford relays.** The entrance and exit Cliffords are teleported through
  prepared Clifford Choi states. Each relay costs seven live layers, and five
  more layers clean up its retired wires (`Efficient.Relay.live_factorization`,
  `Efficient.Relay.liveProgram_depth`, `Efficient.Relay.cleanup_exact`,
  `Efficient.Relay.cleanup_depth`, `Efficient.Relay.prepareChoi_exact`).
  Stages are glued with overlapping cleanup by
  `Efficient.ScheduleGlues.schedule_exact`.

Three refinements bring 153 down to 144:

* `Efficient.direct_147_main` runs one more resource round when three banks
  remain. The final bank is paired with an empty right side, so the flag turn
  takes a cubic Boolean difference that needs one T clock. The live tape then
  has eleven T clocks and a 61-layer pivot middle.
* `Efficient.direct_145_main` shortens the pairing factories to 35 layers at
  each end. The bottom AND nodes read their literals before the leaf basis
  change. The arity-eight terminal factories (at most 32 layers) and the two
  Clifford Choi preparations (26 layers, `Efficient.FusedCliffordState.compile_depth`)
  fit inside these intervals.
* `Efficient.direct_144_main` puts the corrected output of the exit relay on
  its mask register and retires the old output wires during factory cleanup.
  Only six layers are then charged to the exit relay
  (`Efficient.Turn.certified_terminal_factories_144`).

| Segment | Layers | Lean |
| --- | ---: | --- |
| Resource preparation (pairing factories; terminal factories and Choi states run inside) | 35 | `Efficient.SeedFactorySplit.ordinary`, `Efficient.SeedFactorySplit.spread` (`Efficient.FactorySplit … 35`) |
| Entrance Clifford relay | 7 | `Efficient.Relay.liveProgram_depth` |
| Pivot middle: terminal banks, Hadamards and flag Pauli on eleven T clocks | 61 | `Efficient.Pivots.NamedClocks.middlePivot_depth` |
| Exit Clifford relay, the rest shared with cleanup | 6 | `Efficient.Turn.certified_terminal_factories_144` |
| Resource cleanup | 35 | as for preparation |
| **Total** | **144** | `Efficient.ProbeSix.encoded_144_and_width` |

### The older paper construction

`DepthReduction.Paper.main` ([`DepthReduction/PaperTheorem.lean`](DepthReduction/PaperTheorem.lean))
proves Theorem 1 of an earlier draft construction. It
has the same two clauses, with its own envelopes. Its depth bound
`Paper.depthBound` is `R + 790`, where
`R = Paper.Composition.FlaggedSeed.roundTripDepth ≤ 1004`, so the bound is at
most 1,794 (`Paper.depthBound_le`). That construction stops at four banks of
arity at most twelve. The package root still exports the older theorem. The manuscript and
optimized targets import the shared `Paper.implementsWithin` predicate
from `Implements.lean`. The manuscript construction also uses these
shared components:

* the circuit model `Circuit.Gate`, `Circuit.Layer`, `Circuit.Program`,
  `Circuit.run`, `Circuit.depth` and `Circuit.Clean` (`Circuit.lean`);
* the pass and chain framework `Paper.Composition.Pass`,
  `Paper.Composition.Chain`, `Paper.Composition.flagged` and
  `Paper.Composition.RoundState` (`PassComposition.lean`,
  `RoundComposition.lean`), and `ActiveChain` (`GeneratedMiddle.lean`);
* the terminal compiler and restoration
  `Paper.Composition.certified_retained_banks` and
  `Paper.Composition.certified_reduction_banks`, with
  `Paper.Composition.compiledDepthBound` (`PaperCompiled.lean`);
* the placement counts `Counting.unmarked_count` and `Counting.pinned_count`
  (`Counting.lean`), used by `lem:count`;
* the round count `passes` and `pairCount` (`Bounds.lean`), used by
  `Manuscript.Compression.nRounds`;
* the general Clifford compiler `Circuit.GeneralClifford.finite_depth_reduction`
  (depth ≤ 72, `GeneralClifford.lean`), for the Choi states of the relayed
  pass and the exterior Cliffords;
* the terminal bank compilers `Circuit.TerminalChain.depth_bound`
  (`TerminalChain.lean`) and `Circuit.NativeBank.compile_exact`
  (`NativeBank.lean`).

It also reuses smaller pieces such as `Circuit.GraphPhase.compile`,
`Circuit.CoherentWrite.compile`, `Efficient.ControlledSwap.compile` and the
seed banks `Seed.bank` and `Seed.frame`.

## Exactness follow-up

Import `DepthReduction.Exact` for the exact-collapse results and their
consequences. The small-register construction uses explicit bounded-synthesis
and clean controlled-unitary certificates. `signed_hth_amplify_native_width`
gives exact phase-one synthesis over the stated ring with explicit native
resources.
`signed_hth_amplify_depthBound_width` and `one_qubit_clean_approx_width`
use the common-phase convention of the fixed-depth compiler.

The catalytic QFT development verifies the native single-wire X/Y readout,
the finite product law and numeric Fourier-label decoder, and the failure
bound `1/(8*2^n)` with a linear sample budget. Integer-polynomial averaging
computes the dyadic denominator of the concrete normalized masked weight.
The physical masked and dyadic completion arms have exact forward and
adjoint work-zero blocks with the supplied catalyst factored.
`native_catalytic_qft_exact` verifies phase-one Fourier action for every
word size with constant native depth and polynomial total width, and
returns the catalyst and all work wires. `native_catalytic_qft_depthBound`
gives Theorem 3.4 at fanout depth `h_*` with one common global phase.
`mask_catalyst_reference_action` extends the action to arbitrary
reference-entangled inputs.
For Corollary 3.5, `exact_mod_exp_144` and `exact_modExpMul_144` give the
clean arbitrary-target XOR and coprime in-place modular exponentiation
circuits. Their fanout depth and expanded ordinary T-depth are at most 144.
The native and bounded-arity forward-QFT Shor endpoints restore the supplied
gradient and all zero work. These are nonuniform circuit families.

`FastCollapse.generalized_736`, `magic_736` and `serial_736` give the revised
physical depth bounds. The separately checked magic presentation may use
up to 1472 clocks. Additional modules in `DepthReduction/Exact/` formalize
SELECT, LCU, and QSVT compilers (`Select*`, `LCUContinuous`, `QSVTSignal`),
programmable fanout architectures (`FixedArchitecture`, `ProgrammableFanout`),
and the formula barrier (`FormulaBarrier`).

See [RESULTS.md](RESULTS.md) for a concise index of all formalized paper and beyond-paper results.

