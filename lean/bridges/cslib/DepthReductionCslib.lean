module

public import DepthReductionCslib.QuantumCircuit
public import DepthReductionCslib.CatalyticQFT
public import DepthReductionCslib.BooleanCircuits

/-! # Optional `cslib` / `cslib-frontier` Bridge for `DepthReduction`

Umbrella module re-exporting all three bridge pillars without adding any dependency to the
Mathlib-only core `DepthReduction` package:

* `DepthReductionCslib.QuantumCircuit` — faithful translation between `DepthReduction.Circuit`
  and `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit.eval}`, plus `manuscript_main_cslib`,
  `direct_144_cslib`, and `direct_99_cslib`.
* `DepthReductionCslib.CatalyticQFT` — exact identity between
  `DepthReduction.Exact.CatalyticQFT.maskWordFourier` and `Cslib.Quantum.qft (2 ^ n)`, plus
  `cslib_catalytic_qft_exact`, `cslib_catalytic_qft_exact_uniform`, and `cslib_shor_mod_exp_144`.
* `DepthReductionCslib.BooleanCircuits` — De Morgan formula translation and straight-line circuit
  leveling from `Cslib.Circuits.Boolean`, plus `cslib_formula_oracle_unconditional`,
  `cslib_superpolynomial_formula_lower_bound`, `cslib_circuit_oracle_sliced`, and
  `cslib_nc1_quantum_oracle`. -/
