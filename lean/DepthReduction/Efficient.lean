module

public import DepthReduction.Efficient.Direct144Theorem
public import DepthReduction.Efficient.Direct144Envelopes
public import DepthReduction.Efficient.Direct141Theorem
public import DepthReduction.Efficient.Direct141Envelopes
public import DepthReduction.Efficient.Direct138Theorem
public import DepthReduction.Efficient.Direct138Envelopes
public import DepthReduction.Efficient.Direct135Theorem
public import DepthReduction.Efficient.Direct135Envelopes
public import DepthReduction.Efficient.Direct99Theorem
public import DepthReduction.Efficient.Direct99Envelopes
public import DepthReduction.Efficient.SplitClean99

/-! # Optimized constructions (144 → 135 → 99 native layers)

Entry point of the optimized track:
* Single-stage compilers reaching native depth `144` (`Efficient.direct_144_main`),
  `141` (`direct_141_main`), `138` (`direct_138_main`), and `135` (`direct_135_main`),
  with closed-form ordinary, bounded-spread, and manuscript envelopes.
* Two-stage compiler reaching native depth `99` (`Efficient.direct_99_main`,
  `direct_99_envelopes`, `direct_99_manuscript`) and `≤ 22` T-bearing clocks
  (`SplitClean99.direct_99_stage2_tClocks_22`, `SplitClean99.splitClean99_stage2`).
-/
