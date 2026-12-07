import DepthReductionCslib

/-! # Axiom Audit for `DepthReductionCslib`

Run via `lake env lean Check.lean` inside `bridges/cslib/`. Every declaration below must depend
solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/

-- Pillar 1: Quantum circuit semantics & main depth-reduction theorems over Cslib.Quantum
#print axioms DepthReductionCslib.eval_gateToCslib
#print axioms DepthReductionCslib.eval_programToCslib
#print axioms DepthReductionCslib.ofCslibLayeredCliffordT
#print axioms DepthReductionCslib.manuscript_main_cslib
#print axioms DepthReductionCslib.direct_144_cslib
#print axioms DepthReductionCslib.direct_99_cslib

-- Pillar 2: Exact & strict-logspace uniform Catalytic QFT + Shor modular exponentiation over Cslib.Quantum
#print axioms DepthReductionCslib.maskWordFourier_eq_cslibQFT
#print axioms DepthReductionCslib.cslib_catalytic_qft_exact
#print axioms DepthReductionCslib.cslib_catalytic_qft_exact_uniform
#print axioms DepthReductionCslib.cslib_shor_mod_exp_144

-- Pillar 3: Boolean De Morgan formulas, superpolynomial barrier, and NC^1 over Cslib.Circuits
#print axioms DepthReductionCslib.eval_ofCslibFormula
#print axioms DepthReductionCslib.size_ofCslibFormula_le
#print axioms DepthReductionCslib.cslib_formula_oracle_unconditional
#print axioms DepthReductionCslib.cslib_superpolynomial_formula_lower_bound
#print axioms DepthReductionCslib.evaluate_cslibCircuit
#print axioms DepthReductionCslib.cslib_circuit_oracle_sliced
#print axioms DepthReductionCslib.cslib_nc1_quantum_oracle
