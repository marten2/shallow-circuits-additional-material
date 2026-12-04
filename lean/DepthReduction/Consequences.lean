module

public import DepthReduction.Manuscript.Consequences
public import DepthReduction.Manuscript.ApproxConsequences
public import DepthReduction.Manuscript.ApproxMagic
public import DepthReduction.Manuscript.BoundedCollapse
public import DepthReduction.Manuscript.BoundedSynthesis
public import DepthReduction.Manuscript.ClassicalBounds
public import DepthReduction.Manuscript.ClassicalMultiplicity
public import DepthReduction.Manuscript.ContinuousBridge
public import DepthReduction.Manuscript.DepthCompiler
public import DepthReduction.Manuscript.FreshSynthesis
public import DepthReduction.Manuscript.MixedClocks
public import DepthReduction.Manuscript.MixedNormalization
public import DepthReduction.Manuscript.PartitionedConsequences
public import DepthReduction.Manuscript.SignedPath
public import DepthReduction.Manuscript.SignedRetime
public import DepthReduction.Manuscript.SynthesisWidth
public import DepthReduction.Manuscript.WeightedRetime
public import DepthReduction.Exact.ApproxOrdinary
public import DepthReduction.Exact.ApproxGeneralized

/-! # Consequences of constant-depth fanout reduction

Re-exports the arXiv v1 consequences (exact shallow/QNC/NC bounds, serial
chunking, constant-T-depth collapse, and parametric arbitrary-gate synthesis
via `VasconcelosBounded`) together with the shared `DepthCompiler` interface
and path-sensitive weighted retiming. -/
