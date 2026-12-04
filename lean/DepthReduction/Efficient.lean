module

public import DepthReduction.Efficient.Direct144Theorem
public import DepthReduction.Efficient.Direct144Envelopes

/-! # Optimized construction (144 native layers)

Entry point of the optimized track. `Efficient.direct_144_main` simulates an
ordinary Clifford+T circuit, or a bounded-spread one, cleanly in native depth
at most the smaller of the source depth and 144. The intermediate 145-, 147-
and 153-layer theorems remain in the modules this one builds on.
-/
