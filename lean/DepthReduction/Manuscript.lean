module

public import DepthReduction.Manuscript.Assembly
public import DepthReduction.Manuscript.Basic
public import DepthReduction.Manuscript.BoundedAritySpread
public import DepthReduction.Manuscript.Catalyst
public import DepthReduction.Manuscript.Compression
public import DepthReduction.Manuscript.Consequences
public import DepthReduction.Manuscript.Elimination
public import DepthReduction.Manuscript.Envelopes
public import DepthReduction.Manuscript.Flag
public import DepthReduction.Manuscript.GeneralMerge
public import DepthReduction.Manuscript.GeneralMergeAux
public import DepthReduction.Manuscript.GeneralMergeAux10
public import DepthReduction.Manuscript.GeneralMergeAux2
public import DepthReduction.Manuscript.GeneralMergeAux3
public import DepthReduction.Manuscript.GeneralMergeAux4
public import DepthReduction.Manuscript.GeneralMergeAux5
public import DepthReduction.Manuscript.GeneralMergeAux6
public import DepthReduction.Manuscript.GeneralMergeAux7
public import DepthReduction.Manuscript.GeneralMergeAux8
public import DepthReduction.Manuscript.GeneralMergeAux9
public import DepthReduction.Manuscript.GeneralMergeAuxStage
public import DepthReduction.Manuscript.GeneralMergeExtras
public import DepthReduction.Manuscript.HDChain
public import DepthReduction.Manuscript.Main
public import DepthReduction.Manuscript.MainAuxBlock
public import DepthReduction.Manuscript.MainAuxIncidence
public import DepthReduction.Manuscript.MainAuxNext
public import DepthReduction.Manuscript.MainAuxTouch
public import DepthReduction.Manuscript.Measured
public import DepthReduction.Manuscript.MergeChain
public import DepthReduction.Manuscript.MergeCore
public import DepthReduction.Manuscript.MergeCount
public import DepthReduction.Manuscript.MergeCountAux1
public import DepthReduction.Manuscript.MergeCountAux2
public import DepthReduction.Manuscript.MergeCountAux3
public import DepthReduction.Manuscript.MergeCountAux4
public import DepthReduction.Manuscript.MergeCountAux5
public import DepthReduction.Manuscript.MergeKernels
public import DepthReduction.Manuscript.MergePass
public import DepthReduction.Manuscript.MergePassAux0
public import DepthReduction.Manuscript.MergePassAux1
public import DepthReduction.Manuscript.MergePassAux2
public import DepthReduction.Manuscript.MergePassAux3
public import DepthReduction.Manuscript.MergePassAuxF
public import DepthReduction.Manuscript.MergePassAuxInit
public import DepthReduction.Manuscript.MergePassAuxR
public import DepthReduction.Manuscript.MergePassAuxS
public import DepthReduction.Manuscript.MergePassAuxT
public import DepthReduction.Manuscript.MergePassAuxU
public import DepthReduction.Manuscript.MergePassAuxV
public import DepthReduction.Manuscript.MergePassAuxW
public import DepthReduction.Manuscript.PairData
public import DepthReduction.Manuscript.PairPrograms
public import DepthReduction.Manuscript.PairProgramsAux
public import DepthReduction.Manuscript.Popout
public import DepthReduction.Manuscript.RailSwap
public import DepthReduction.Manuscript.Relay.Chain
public import DepthReduction.Manuscript.Relay.Commute
public import DepthReduction.Manuscript.Relay.Final
public import DepthReduction.Manuscript.Relay.Gadget
public import DepthReduction.Manuscript.Relay.GadgetMulti
public import DepthReduction.Manuscript.Relay.Pass
public import DepthReduction.Manuscript.Relay.Programs
public import DepthReduction.Manuscript.Relay.Stage
public import DepthReduction.Manuscript.Relay.StageAux1
public import DepthReduction.Manuscript.Relay.StageAux2
public import DepthReduction.Manuscript.Relay.StageAux3
public import DepthReduction.Manuscript.Relay.StageStep
public import DepthReduction.Manuscript.Relay.StageStepAux1
public import DepthReduction.Manuscript.Relay.StageStepAux10
public import DepthReduction.Manuscript.Relay.StageStepAux11
public import DepthReduction.Manuscript.Relay.StageStepAux2
public import DepthReduction.Manuscript.Relay.StageStepAux3
public import DepthReduction.Manuscript.Relay.StageStepAux4
public import DepthReduction.Manuscript.Relay.StageStepAux5
public import DepthReduction.Manuscript.Relay.StageStepAux6
public import DepthReduction.Manuscript.Relay.StageStepAux7
public import DepthReduction.Manuscript.Relay.StageStepAux8
public import DepthReduction.Manuscript.Relay.StageStepAux9
public import DepthReduction.Manuscript.Relay.Wires
public import DepthReduction.Manuscript.Round
public import DepthReduction.Manuscript.Source
public import DepthReduction.Manuscript.SparseOps
public import DepthReduction.Manuscript.SwitchedReadout
public import DepthReduction.Manuscript.TGadget
public import DepthReduction.Manuscript.Teleport
public import DepthReduction.Manuscript.Toffoli

/-! # The arXiv v1 manuscript formalization

Entry point for the core arXiv v1 construction (`DepthReduction.Manuscript.main`,
`thm:main` in `Manuscript/Main.lean`) together with its exact Clifford+T
consequences (`Manuscript/Consequences.lean`) and auxiliary lemmas
(`Manuscript/GeneralMergeExtras.lean`, `Manuscript/Measured.lean`).

Cross-track consequences that combine `Manuscript.main`, `Efficient.direct_144_main`,
and `Exact` (classical NC/multiplicative-depth bounds, weighted retiming, and
parametric arbitrary-gate synthesis) are re-exported by `DepthReduction.Consequences`. -/
