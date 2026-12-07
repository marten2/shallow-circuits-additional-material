# `DepthReductionCslib` — Optional `cslib` / `cslib-frontier` Bridge

This standalone sub-package connects the Mathlib-only core `DepthReduction` library to
[`cslib`](https://github.com/leanprover/cslib) (`v4.36.0`) and
[`cslib-frontier`](https://github.com/google-deepmind/cslib-frontier) (`release-v4.36.0`)
without adding any dependency to the core `DepthReduction` package (`../../lakefile.toml`).

All three packages share Lean `v4.36.0` and the exact same Mathlib commit, so Lake reuses the
parent `DepthReduction/.lake/build` artifacts directly.

## What this bridge validates

1. **[`DepthReductionCslib/QuantumCircuit.lean`](DepthReductionCslib/QuantumCircuit.lean)** —
   faithful semantic translation between `DepthReduction.Circuit` and
   `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit.eval}`:
   - `eval_gateToCslib`, `eval_programToCslib`: every `DepthReduction` native circuit
     (`H`, `S`, `T`, `CNOT`, unbounded `fanout`) compiles to a `Cslib.Quantum.Circuit` with
     identical Hilbert-space action on `Cslib.Quantum.Qubits`.
   - `ofCslibLayeredCliffordT`: any layered Clifford+$T$ circuit over
     `Cslib.Quantum.Gate.{hadamard, phaseS, phaseT, cnot}` converts to an ordinary
     `DepthReduction` program preserving depth and semantics.
   - Headline restatements over `Cslib.Quantum.Circuit.eval`: `manuscript_main_cslib`,
     `direct_144_cslib`, and `direct_99_cslib`.

2. **[`DepthReductionCslib/CatalyticQFT.lean`](DepthReductionCslib/CatalyticQFT.lean)** —
   exact QFT and Shor modular-exponentiation bridge:
   - `maskWordFourier_eq_cslibQFT`: proves `DepthReduction.Exact.CatalyticQFT.maskWordFourier n`
     equals `Cslib.Quantum.qft (2 ^ n)` identically (same $1/\sqrt{2^n}$ scale, same
     $+2\pi i j k / 2^n$ phase, zero global phase) under `bitStringZModEquiv n`.
   - `cslib_catalytic_qft_exact` and `cslib_catalytic_qft_exact_uniform`: constant-depth,
     polynomial-width exact (and strict-logspace uniform) catalytic QFT directly against
     `Cslib.Quantum.qft (2 ^ n)` and `Cslib.Quantum.Circuit.eval`.
   - `cslib_shor_mod_exp_144`: catalyst-free exact modular exponentiation in fanout depth
     $\le 144$ (and ordinary Clifford+$T$ depth $O(\log(r+n))$ with $\le 144$ $T$-clocks)
     over `Cslib.Quantum.Circuit.eval`.

3. **[`DepthReductionCslib/BooleanCircuits.lean`](DepthReductionCslib/BooleanCircuits.lean)** —
   De Morgan formula and $\mathsf{NC}^1$ bridges:
   - `ofCslibFormula`, `eval_ofCslibFormula`, `size_ofCslibFormula_le`: negation-pushing
     translation from `Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature`.
   - `cslib_formula_oracle_unconditional` and `cslib_superpolynomial_formula_lower_bound`:
     unconditional constant-depth quantum XOR oracle and superpolynomial formula-size barrier
     directly over `Cslib.Circuits.Formula` and `Cslib.Quantum.Circuit.eval`.
   - `evaluate_cslibCircuit`, `cslib_circuit_oracle_sliced`, and `cslib_nc1_quantum_oracle`:
     levels any De Morgan `Cslib.Circuits.Circuit` and proves every language in
     `Cslib.Circuits.Boolean.NC 1` admits a clean `Cslib.Quantum` XOR oracle of polynomial width
     and depth $O(\sqrt{\log_2 n + 1})$.

## Building and auditing

First build the core `DepthReduction` package in `../..`, then from this directory:

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

[`Check.lean`](Check.lean) prints axioms for all bridge theorems and verifies they depend
exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
