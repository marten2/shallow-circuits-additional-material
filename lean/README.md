# Depth reduction for Clifford+T circuits with fanout

This Lean 4 + Mathlib package formalizes the main theorem of the manuscript:
every bounded-arity Clifford+T circuit has an exact, clean implementation of
absolute constant depth over `{H, S, T, CNOT, fanout}` (`thm:main`). The
formalization is `DepthReduction.Manuscript.main` in
[`DepthReduction/Manuscript/Main.lean`](DepthReduction/Manuscript/Main.lean).
It follows the manuscript's construction: a flag pass, the relayed seed pass
(`lem:relayed`), the merge rounds of `thm:hd-compression`, and a terminal
compiler with forward–flip–inverse restoration (`cor:main-from-hd`).

The package also includes optimized constructions reaching native depth **99**
with at most **22** T-bearing clocks (`DepthReduction.Efficient.direct_99_main`,
`direct_99_envelopes`, `direct_99_manuscript`, and
`SplitClean99.direct_99_stage2_tClocks_22`, alongside single-stage compilers at
native depth **135** and **144**), exact-collapse and approximate-synthesis
developments including unconditional bounded and wide Vasconcelos synthesis,
exact magic-hierarchy collapse to **`MagicLevel 50`** (`≤ 313` physical clocks,
`≤ 46` T-clocks), pure native collapse to **`MagicLevel 22`**
(`DepthReduction.Exact`, `DepthReduction.Consequences`), and strict-logspace
uniformity (`DepthReduction.Uniform`). See [RESULTS.md](RESULTS.md) for a
concise summary table of all formalized paper and beyond-paper theorems.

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
its own), `Manuscript.main_spreadSource` (the second clause for
`Seed.Native.Spread.Source`) and `Manuscript.main_weak` (the same circuit with
the weaker width `poly(n, d, ℓ)^O(d³)`, without the incidence half of
`lem:count`).

**Axioms.** `Manuscript.main` and every other theorem in the package use no
`sorry`, `admit`, `axiom`, or `native_decide`. The only axioms used are Lean's
standard `[propext, Classical.choice, Quot.sound]`.

**Scope notes for `Manuscript.main`.**

* The explicit depth of `rem:explicit-depth` (`h* ≤ 5042`, output T-depth 122)
  is not proved in the `Manuscript` track; its constant is 782,753,985 because
  it uses the generic catalyst preparation and the 72-layer general Clifford
  compiler. The separate `Efficient` track proves native depth ≤ 144 and ≤ 135
  in a single stage, and native depth ≤ 99 (with ≤ 22 T-clocks) via a two-stage
  compiler.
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

* [`Exact/VasconcelosBounded.lean`](DepthReduction/Exact/VasconcelosBounded.lean)
  (`Exact.Vasconcelos.bounded`) and
  [`Exact/VasconcelosWide.lean`](DepthReduction/Exact/VasconcelosWide.lean)
  (`Exact.VasconcelosWide.wide`) construct self-contained bounded-depth and
  wide-fanout single-qubit synthesis compilers implementing the interfaces in
  `Exact/ApproxFamilies.lean` and `Exact/WideFamilies.lean`.
* [`Exact/VasconcelosConsequences.lean`](DepthReduction/Exact/VasconcelosConsequences.lean)
  and [`Exact/VasconcelosWide.lean`](DepthReduction/Exact/VasconcelosWide.lean)
  instantiate the parameterized theorems of `Exact/ApproxOrdinary.lean`,
  `Exact/ApproxGeneralized.lean`, and `Exact/SharpenedApprox.lean` unconditionally:
  standalone single-qubit synthesis (`arbitrary_one_qubit_family`), shallow and
  `QNC¹` local-gate families (`shallow_local_family`, `nc_local_family`,
  `nc_reverse_family`, `wide_shallow_family`, `wide_qnc_one`, with a checked
  fixed-arity `LocalDecomposition` certificate at arity two), and fixed-depth,
  serial, and magic-hierarchy collapses (`general_collapse_family`,
  `approximate_qac_family`, `approximate_magic_family`, plus the exact native
  local-block clause `ApproxGeneralized.exact_native_magic_family`), with
  diamond-norm bounds both against the encoded zero-work output and on the
  reduced logical output.

## Building and checking

From this directory:

```sh
lake exe cache get                    # fetch prebuilt Mathlib
lake build DepthReduction.Manuscript  # core arXiv v1 manuscript (~231 modules)
lake build DepthReduction.Efficient   # optimized constructions (144/135/99 native layers)
lake build DepthReduction.Uniform     # strict-logspace uniform compilers, arithmetic, Shor, Catalytic QFT
lake build                            # whole package (Manuscript, Efficient, Exact, Consequences, Uniform)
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
| `lem:synth` | Compiling arbitrary single-qubit gates | `Exact.Vasconcelos.arbitrary_one_qubit_family` (instantiating `Exact.ApproxOrdinary.arbitrary_one_qubit_family`) | `Exact/VasconcelosConsequences.lean`, `Exact/ApproxOrdinary.lean` |
| `lem:vas-bounded`, `lem:vas-wide`, `rem:vas-gates` | Bounded-depth and wide-fanout approximate single-qubit synthesis | `Exact.Vasconcelos.bounded`, `Exact.VasconcelosWide.wide` (implementing `VasconcelosBounded`, `VasconcelosWide`) | `Exact/VasconcelosBounded.lean`, `Exact/VasconcelosWide.lean`, `Exact/ApproxFamilies.lean`, `Exact/WideFamilies.lean` |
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
| `rem:explicit-depth` | `h* ≤ 5042`, output T-depth 122 | not formalized in `Manuscript`; `Manuscript.depthBound = 782753985` (`Efficient.direct_144_main` gives ≤ 144, `direct_135_main` gives ≤ 135, `direct_99_main` gives ≤ 99 with ≤ 22 T-clocks) | `M/Main.lean`, `Efficient/Direct{144,135,99}Theorem.lean`, `Efficient/SplitClean99.lean` |
| `cor:shallow(i)–(ii)` | Exact and approximate shallow ordinary circuits | `Manuscript.shallow_ordinary`, `Exact.Vasconcelos.shallow_local_family`, `Exact.VasconcelosWide.wide_shallow_family` | `M/Consequences.lean`, `Exact/VasconcelosConsequences.lean`, `Exact/VasconcelosWide.lean` |
| `prop:chunks` | Serial chunking with one shared workspace | `Manuscript.serial_chunking`, `Manuscript.serial_chunking_polynomial` | `M/Consequences.lean` |
| `cor:nc1(i)–(iii)` | Classical `NC`, exact and approximate quantum `NC` | `Manuscript.Classical.nc_sliced_polynomial`, `Manuscript.qnc_ordinary`, `Exact.Vasconcelos.{nc_local_family, nc_reverse_family}`, `Exact.VasconcelosWide.wide_qnc_one` | `M/ClassicalBounds.lean`, `M/Consequences.lean`, `Exact/VasconcelosConsequences.lean`, `Exact/VasconcelosWide.lean` |
| `cor:const-t` | Constant T-depth collapse (native fanout and bounded-arity) | `Manuscript.const_t_fanout`, `Exact.BoundedArity.const_t_bounded_arity` | `M/Consequences.lean`, `Exact/BoundedArity.lean` |
| `cor:approximate-magic-hierarchy`, `cor:general-collapse` | Generalized and fixed-magic approximate collapse, plus native exact collapse | `Exact.Vasconcelos.{general_collapse_family, approximate_magic_family, approximate_qac_family}`, `Exact.ApproxGeneralized.exact_native_magic_family`; depth ≤ 99 / `MagicLevel 22` bounds in `Exact.MagicCollapse50.{exact_native_magic_family_22, approximate_magic_family_22, approximate_qac_family_22}` (instantiated with `Exact.Vasconcelos.bounded`) | `Exact/VasconcelosConsequences.lean`, `Exact/ApproxGeneralized.lean`, `Exact/MagicCollapse50.lean` |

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

## Optimized constructions (144 → 135 → 99 native layers)

Import `DepthReduction.Efficient` for the full stack of optimized compilers:
the original 144-layer construction, zero-width single-stage refinements down
to 135 layers, and a two-stage compiler reaching **99 native layers** with at
most **22 T-bearing clocks**.

### Single-stage constructions (`153 → 144 → 141 → 138 → 135`)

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

The construction starts from a 153-layer schedule (`36 + 7 + 67 + 7 + 36`),
`Efficient.direct_153_main`. Its main optimizations over the manuscript
construction are:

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

Further zero-width single-stage refinements bring 144 down to **135** at the
same `sourceWidth147` bound (each with matching `*_envelopes` and `*_manuscript`
closed-form theorems):

* `Efficient.direct_141_main` (`Efficient/Direct141Theorem.lean`,
  `Direct141Envelopes.lean`): interleaves entrance/exit relay overlap with the
  pivot boundary (`Efficient/InterleavedRestoration141.lean`,
  `PivotRelayOverlap.lean`), cutting 3 live relay layers.
* `Efficient.direct_138_main` (`Efficient/Direct138Theorem.lean`,
  `Direct138Envelopes.lean`): prepends an empty bank to a three-bank chain to
  expose a cubic head bank, cutting the folded terminal schedule from nine to
  eight T clocks (`ProbeSixEightFinish.lean`, `TerminalFoldedClocksEight.lean`,
  saving 6 layers).
* `Efficient.direct_135_main` (`Efficient/Direct135Theorem.lean`,
  `Direct135Envelopes.lean`): combines the interleaved relay overlap and the
  eight-clock folded terminal schedule (`35 + 65 + 35 = 135`).

### Two-stage 99-layer construction (`23 + 5 + 43 + 5 + 23 = 99`, `≤ 22` T-clocks)

`DepthReduction.Efficient.direct_99_main`
([`DepthReduction/Efficient/Direct99Theorem.lean`](DepthReduction/Efficient/Direct99Theorem.lean))
and `Efficient.direct_99_envelopes` / `Efficient.direct_99_manuscript`
([`DepthReduction/Efficient/Direct99Envelopes.lean`](DepthReduction/Efficient/Direct99Envelopes.lean))
lower the native depth bound to **99** (`min(source depth, 99)`) while
preserving closed-form `poly(n, D) · 2^(O((D+1)²))` ordinary width and
`poly(n, d) · (b+2)^(O((d+1)²))` bounded-spread / manuscript width.

The construction composes two stages (`Efficient/TwoStageBridge.lean`,
`Direct99Driver.lean`):

1. **Stage 1 (`Direct138Envelopes`).** Compresses any ordinary, bounded-spread,
   or manuscript circuit to native depth `≤ 138` with the single-stage
   `poly(n, D) · 2^(O((D+1)²))` / `poly(n, d) · (b+2)^(O((d+1)²))` width bound.
2. **Stage 2 (`Efficient.direct_99_stage2`, `stage2Compiler99`).** Because Stage 1
   fixes the depth to a constant (`≤ 138`), Stage 2 only needs polynomial width
   (`stage2Compiler99.polyConst · (W + 1) ^ stage2Compiler99.polyExp`) on its
   fixed number of merge rounds. This allows:
   * **Height-3 reflected factories in 23 layers** (`ThreeLevelReflectedFactory.lean`,
     `FactorySplitPhase.lean`, `FactorySharedTail23.lean`, `TerminalFactory23.lean`),
     using unswitched pairing (`UnswitchedCatalyst.lean`, `UnswitchedPassCore.lean`,
     `PairBlockKernel.lean`) so every catalyst fits in 3 temporary-AND levels
     (**7 T-bearing clocks** on fixed slots `prepSlots7` / `cleanSlots7`,
     `FactoryTSlots23.lean`).
   * **7-layer Clifford Choi preparation** (`FastChoi7.lean`,
     `FastCliffordState7.lean`), fitting well inside the 23-layer factory windows.
   * **3-to-2 terminal collapse and 8-T-clock folded middle** (`TrackC2AssemblyCore.lean`,
     `TerminalCollapse32Core.lean`, `FoldedCliffordTurn.lean`, `Certified99Turn.lean`),
     yielding a 43-layer live middle (`6 T-clocks` inside the online core plus
     `1 + 1` boundary cubic switches).
   * **Overlapped 5-layer entrance/exit relays** (`RelayEntrancePrefill.lean`,
     `PivotRelayOverlap.lean`).

| Segment | Native layers | T-clocks | Lean |
| --- | ---: | ---: | --- |
| Resource preparation (height-3 factories & 7-layer Choi states) | 23 | 7 | `FactoryTSlots23.prepSlots7`, `ThreeLevelReflectedFactory`, `FastChoi7` |
| Overlapped entrance Clifford relay | 5 | 0 | `RelayEntrancePrefill`, `PivotRelayOverlap` |
| Folded terminal middle (8 T-clocks) | 43 | 8 | `TrackC2AssemblyCore`, `Certified99Turn` |
| Overlapped exit Clifford relay | 5 | 0 | `PivotRelayOverlap`, `InterleavedRestorationAnyChoi` |
| Resource cleanup | 23 | 7 | `FactoryTSlots23.cleanSlots7`, `FactorySharedTail23` |
| **Total** | **99** | **22** | `Efficient.direct_99_main`, `SplitClean99.direct_99_stage2_tClocks_22` |

In addition, [`DepthReduction/Efficient/SplitClean99.lean`](DepthReduction/Efficient/SplitClean99.lean)
exports `SplitClean99.direct_99_stage2_tClocks_22` (certifying `depth ≤ 99` and
`tClocks ≤ 22`) and `SplitClean99.splitClean99_stage2` / `SplitClean.ofStage1`,
which separate ancilla-only `prep` (depth `42`, 8 T-slots `prepSlots8`),
logical+ancilla `mid` (depth `45`, `≤ 6` T-clocks), and ancilla-only `unprep`
(depth `≤ 42`, 8 T-slots `unprepSlots8`) so multiple calls can hoist their
factories in parallel.


### Shared infrastructure

The manuscript, optimized, and exact-collapse tracks share these core
components:

* the circuit model `Circuit.Gate`, `Circuit.Layer`, `Circuit.Program`,
  `Circuit.run`, `Circuit.depth`, `Circuit.Clean` (`Circuit.lean`), and the
  `Paper.implementsWithin` predicate (`Implements.lean`);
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
gradient and all zero work. The `Exact/` track proves these as nonuniform
circuit families; see *Strict-logspace uniformity* below for the uniform
`Logspace.Transducer` counterparts in `DepthReduction.Uniform`.

[`DepthReduction/Exact/MagicCollapse50.lean`](DepthReduction/Exact/MagicCollapse50.lean)
and [`DepthReduction/Exact/TightMagicNormalization.lean`](DepthReduction/Exact/TightMagicNormalization.lean)
establish the exact and native magic-hierarchy collapse bounds (alongside
`FastCollapse.{generalized_736, magic_736, serial_736}`):

* **Exact phase-one collapse (`MagicLevel 50`, `nativeTDepth ≤ 46`, physical
  depth `≤ 313`, separated witness depth `≤ 359`).** By combining tight
  non-Clifford accounting (`TightMagic.magic_of_nativePhase_tight`), hoisted
  `SplitClean99` factories (`42 + 5 × 45 + 4 + 42 = 313` clocks; `8 + 5 × 6 + 8 = 46`
  T-clocks), and zero-cost exterior/phase alignment onto existing T-slots,
  `MagicCollapse50.{native_phase_phase_one_magic_50, generalized_phase_one_magic_50,
  magic_phase_one_magic_50, magic_blocks_phase_one_50, exact_select_generalized_magic_50,
  certified_qsvt_magic_50}` collapse fixed-depth native/phase circuits,
  generalized circuits, fixed magic levels, bounded local magic blocks,
  generalized SELECT, and certified QSVT to `MagicLevel 50` at literal phase 1.
  `MagicCollapse50.serial_phase_one_313` gives reusable-workspace serial
  chunking at `cdepth ≤ 313 * f`, `nativeTDepth ≤ 46 * f`, `MagicLevel (50 * f)`,
  and separated depth `≤ 359 * f`.
* **Pure native `{H, S, T, CNOT, FO}` collapse (`depth ≤ 99`, `nativeTDepth ≤ 22`,
  `MagicLevel 22`, separated depth `≤ 121`).**
  `MagicCollapse50.{exact_native_magic_family_22, approximate_magic_family_22,
  approximate_qac_family_22}` establish native depth `≤ 99` and `MagicLevel 22`
  for exact native magic-block collapse and (instantiated with
  `Exact.Vasconcelos.bounded`) approximate magic-hierarchy and QAC collapse.

Additional modules in `DepthReduction/Exact/` formalize bounded-depth and
wide-fanout Vasconcelos single-qubit synthesis (`VasconcelosBounded`,
`VasconcelosWide`, `VasconcelosConsequences`), SELECT, LCU, and QSVT compilers
(`Select*`, `LCUContinuous`, `QSVTSignal`), programmable fanout architectures
(`FixedArchitecture`, `ProgrammableFanout`), and Spira Boolean formula balancing
with the unconditional formula-size barrier (`FormulaBalancing`,
`FormulaBarrier`).

### Strict-logspace uniformity (`DepthReduction.Uniform`)

The `DepthReduction.Uniform` umbrella (kept isolated from `DepthReduction.Manuscript`)
formalizes deterministic strict-`O(log N)`-workspace `Logspace.Transducer`
emitters (`DepthReduction/Uniform/Logspace.lean`) producing exact, constant-depth
(`≤ MainUniform.uniformDepthBound`), polynomial-width native circuits:

* **Core depth-reduction compilers (`DepthReduction/Uniform/MainUniform.lean`):**
  `fixed_depth_native_uniform`, `shallow_ordinary_uniform`, `const_t_uniform`,
  `const_t_source_uniform`, and `compiler_fixed_step` compile any fixed-depth
  native/ordinary or constant-T-depth circuit to constant depth in strict
  `O(log N)` workspace. (Uniform `NC¹` / `O(log n)`-depth compilation is open.)
* **Contracting-stack recursion & arithmetic (`ContractingStack.lean`,
  `ArithmeticUniform.lean`):** `ContractingStack.tieTransducers_spec` /
  `tieTransducers_workspace` turn doubly-contracting `O(log log N)` recursive
  systems into single strict-`O(log N)` transducers, powering
  `ArithmeticUniform.{uniformCosetBank, uniformSumCoset, uniformZeroTest,
  uniformConjunction, uniformEquality, uniformAdder, uniformSubtractor,
  uniformInPlaceAdder, uniformInPlaceSubtractor, uniformWeightFlags,
  uniformHammingWeight, uniformExactThreshold, uniformManySum}_{exact, workspace}`.
* **Shor modular exponentiation (`ShorConstDepthUniform.lean`):**
  `emits_supplied_squares : ShorUniform.EmitsSuppliedSquares MainUniform.uniformDepthBound`
  and `exists_emits_supplied_squares` emit clean constant-depth modular
  exponentiation circuits in strict `O(log N)` workspace from the supplied
  repeated-squares table (`ShorUniform.Source.ValidFor`; generating the
  repeated-squares table from binary `a, N` is outside scope).
* **Catalytic QFT (`CatalyticQFTUniformMasked.lean`, `CatalyticQFTUniform.lean`):**
  `catalyticQFT_masked_uniform` gives a **zero-advice** strict-logspace
  constant-depth masked Catalytic QFT on `1^n` implementing `p · F_{2^n}` and
  `p · F_{2^n}†` with `1 - 1/(4·2^n) ≤ p ≤ 1`; `catalyticQFT_exact_uniform` and
  `catalyticQFT_exact_uniform_exists_advice` give **literal phase-1 exact**
  Catalytic QFT on `exactQFTInput n m` given the single `O(n²)`-bit dyadic
  completion integer `m` (logspace computation of `m` from `1^n` is outside
  scope).

### Optional `cslib` / `cslib-frontier` bridge (`bridges/cslib/`)

The standalone sub-package [`bridges/cslib/`](bridges/cslib/README.md)
(`DepthReductionCslib`) connects the Mathlib-only core `DepthReduction` library
to `cslib` (`v4.36.0`) and `cslib-frontier` (`release-v4.36.0`) without adding
any dependency to `lakefile.toml`:

* **Quantum circuits (`DepthReductionCslib/QuantumCircuit.lean`):** faithful
  bidirectional semantics between `DepthReduction.Circuit` and
  `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit.eval}`
  (`eval_gateToCslib`, `eval_programToCslib`, `ofCslibLayeredCliffordT`), plus
  `manuscript_main_cslib`, `direct_144_cslib`, and `direct_99_cslib`.
* **Catalytic QFT & Shor (`DepthReductionCslib/CatalyticQFT.lean`):** exact
  identity `maskWordFourier_eq_cslibQFT` against `Cslib.Quantum.qft (2 ^ n)`,
  plus `cslib_catalytic_qft_exact`, `cslib_catalytic_qft_exact_uniform`, and
  `cslib_shor_mod_exp_144`.
* **Boolean formulas & `NC¹` (`DepthReductionCslib/BooleanCircuits.lean`):**
  De Morgan formula translation (`ofCslibFormula`),
  `cslib_formula_oracle_unconditional`,
  `cslib_superpolynomial_formula_lower_bound`, straight-line circuit leveling
  (`evaluate_cslibCircuit`), and `cslib_nc1_quantum_oracle` for
  `Cslib.Circuits.Boolean.NC 1`.

See [RESULTS.md](RESULTS.md) for a concise index of all formalized paper and
beyond-paper results.
