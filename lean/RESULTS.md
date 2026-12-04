# Formalized Results Overview

All theorems below are checked in Lean 4 (`v4.36.0` + Mathlib) with zero `sorry`, `admit`, `axiom`, or `native_decide`, depending only on `[propext, Classical.choice, Quot.sound]` (audited by `lake env lean Check.lean`).

## Paper Statements (arXiv v1)

| Paper label | Result | Lean theorem / module | Notes |
| --- | --- | --- | --- |
| `thm:main` | Constant-depth clean reduction for ordinary & bounded-spread Clifford+T circuits | `Manuscript.main` (`Manuscript/Main.lean`) | Unconditional; depth constant `782,753,985` (see `Efficient` below for `144`) |
| `cor:main-from-hd` | Assembly from relayed seed, HD compression, and terminal compiler | `Manuscript.Assembly.reduction` (`Manuscript/Assembly.lean`) | Unconditional |
| `thm:hd-compression` | Constant-depth compression of HD chains to `≤ 4` blocks | `Manuscript.Assembly.hd_compression_paper` (`Manuscript/Assembly.lean`) | Unconditional |
| `lem:pass-compose` / `thm:one-pass` | One merge pass + `Y_ro` elimination | `Manuscript.Merge.pass_compose`, `Manuscript.Compression.roundPass_spec` (`Manuscript/MergePass.lean`, `Compression.lean`) | Exterior Cliffords certified Clifford (not per-pass depth) |
| `lem:count` | Parameter growth (`m' ≤ ⌈m/2⌉+1`, `k' ≤ 10`, `L' ≤ KLa⁵`, `a' ≤ Ka⁴`) | `Manuscript.Merge.merge_sites_le_Kc`, `Manuscript.Merge.Inc.merge_incidence_le` (`Manuscript/MergeCount.lean`, `MainAuxIncidence.lean`) | Unconditional |
| `lem:general-merge` | Fixed-transcript pair merge, degrees, frames, normalization, isolated pair | `Manuscript.Pair.PairData.general_merge`, `Manuscript.GeneralMergeExtras.general_merge_normalized`, `isolated_pair_corrected` (`Manuscript/GeneralMerge.lean`, `GeneralMergeExtras.lean`) | Unconditional |
| `lem:relayed` | Relayed Hadamard–diagonal chain of a source | `Manuscript.relayed` (`Manuscript/Relay/Pass.lean`) | Unconditional (per-block depth in (g) not tracked) |
| `lem:coherent-gadget`, `lem:t-measured`, `lem:popout`, `lem:switched-readout`, `lem:shared-port`, `lem:gate-teleport`, `lem:catalyst`, `lem:catalyst-bell`, `app:coherent-rail-swap` | All core circuit primitives and gadgets | `Manuscript/{TGadget,Measured,Popout,SwitchedReadout,Teleport,Catalyst,RailSwap}.lean` | Unconditional |
| `cor:shallow(i)` | Exact shallow ordinary circuits | `Manuscript.shallow_ordinary` (`Manuscript/Consequences.lean`) | Unconditional |
| `prop:chunks` | Shared-workspace serial chunking | `Manuscript.serial_chunking`, `serial_chunking_polynomial` (`Manuscript/Consequences.lean`) | Unconditional |
| `cor:nc1(i)–(ii)` | Classical `NC` and exact quantum `NC` | `Manuscript.Classical.nc_sliced_polynomial`, `Manuscript.qnc_ordinary` (`Manuscript/ClassicalBounds.lean`, `Consequences.lean`) | Unconditional |
| `cor:const-t` | Constant T-depth collapse (native fanout & bounded-arity) | `Manuscript.const_t_fanout`, `Exact.BoundedArity.const_t_bounded_arity` (`Manuscript/Consequences.lean`, `Exact/BoundedArity.lean`) | Unconditional |
| `lem:synth`, `cor:shallow(ii)`, `cor:nc1(iii)` | Approximate synthesis for arbitrary single-qubit / local gates | `Exact.ApproxOrdinary.{arbitrary_one_qubit_family, shallow_local_family, nc_local_family}` (`Exact/ApproxOrdinary.lean`) | Conditional on explicit `VasconcelosBounded` hypothesis |
| `cor:approximate-magic-hierarchy`, `cor:general-collapse` | Approximate generalized and fixed-magic collapse | `Exact.ApproxGeneralized.{general_collapse_family, approximate_magic_family, exact_native_magic_family}` (`Exact/ApproxGeneralized.lean`) | Approximate clauses conditional on `VasconcelosBounded`; native exact clause unconditional |

*Not formalized from the paper:* `rem:explicit-depth` (`h* ≤ 5042` in the manuscript construction — superseded by `144` in `Efficient`), `lem:one-wire-merge` / `lem:one-pass-merge` (special cases of `lem:general-merge`), general `lem:hs-parallel` / `cor:parallel-phases` (only the needed Boolean phase-polynomial case is proved), complexity-class uniformity (`logspace` uniformity), and internal proofs of Vasconcelos's external synthesis theorems (`lem:vas-bounded`, `lem:vas-wide`).

## Beyond-Paper Results in Lean

| Topic | Result | Lean theorem / module |
| --- | --- | --- |
| **144-layer depth reduction** | Clean implementation of ordinary and bounded-spread Clifford+T circuits in native depth `≤ 144` | `Efficient.direct_144_main`, `direct_144_envelopes`, `direct_144_manuscript` (`Efficient/Direct144Theorem.lean`) |
| **Exact small-register synthesis & magic collapse** | Exact phase-one synthesis via signed HTH amplification; exact collapse of fixed magic levels and generalized circuits in `≤ 736` clocks (`≤ 1472` for separated magic) | `Exact.SmallRegister.NSYBranchAudit.signed_hth_amplify_native_width`, `Exact.MagicExactCollapse.exact_magic_collapse`, `Exact.FastCollapse.{generalized_736, magic_736, serial_736}` (`Exact/NSYBranchAudit.lean`, `MagicExactCollapse.lean`, `FastCollapse.lean`) |
| **Catalytic QFT** | Exact constant-depth, polynomial-width catalytic QFT restoring the phase-gradient catalyst and all work wires (including reference-entangled inputs) | `Exact.CatalyticQFT.{native_catalytic_qft_exact, native_catalytic_qft_depthBound}`, `mask_catalyst_reference_action` (`Exact/CatalyticQFTCompletion.lean`, `CatalyticQFTSector.lean`) |
| **Shor modular exponentiation** | Clean XOR and coprime in-place modular exponentiation at native depth `≤ 144`, plus forward-QFT Shor subroutine | `Exact.ShorModExp.{exact_mod_exp_144, exact_modExpMul_144}`, `Exact.ShorSubroutine` (`Exact/ShorModExp.lean`, `ShorSubroutine.lean`) |
| **SELECT, LCU & QSVT** | Constant-depth SELECT compilers, exact generalized LCU, and certified QSVT at `≤ 736` clocks | `Exact.Select.{exact_lcu_generalized}`, `Exact.QSVTSignal.{certified_qsvt, certified_qsvt_736}` (`Exact/LCUContinuous.lean`, `QSVTSignal.lean`) |
| **Fixed-architecture & programmable fanout** | Universal simulation on a fixed fanout architecture and programmable schedules at depth `≤ 144` | `Exact.FixedArchitecture.{fixed_arch_universal_sim, fixed_arch_universal_serial}`, `Exact.ProgrammableLayer.programmable_schedule_144` (`Exact/FixedArchitecture.lean`, `ProgrammableLayer.lean`) |
| **Weighted / signed retiming & multiplicative-depth classical `NC`** | Signed retiming compilation and multiplicative-depth classical oracle at depth `≤ 144` | `Manuscript.WeightedRetime.{signed_retimed_compilation, signed_retimed_serial}`, `Manuscript.Classical.nc_multiplicative_144` (`Manuscript/WeightedRetime.lean`, `ClassicalMultiplicity.lean`) |
| **Formula barrier** | Superpolynomial formula-size lower bound for the balanced oracle | `Exact.FormulaBarrier.superpolynomial_formula_lower_bound` (`Exact/FormulaBarrier.lean`) |
