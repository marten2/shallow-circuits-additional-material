module

public import DepthReduction.Efficient.FastRowFactoryFused
public import DepthReduction.Efficient.FactoryPhaseConstant

/-! # Clean normalization of the fast coded resource -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit NativeBank

noncomputable section

local instance exactFactorySeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance exactFactorySiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

theorem prepare_resource (k : ℕ) (lo : 3 ≤ k+1) :
    run (prepare (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work (k+1) => false)) := by
  rw [prepare_site_exact k lo, coded_phase_constant_one (k+1) lo, inv_one, one_smul]

theorem fused_prepare_resource (k : ℕ) (lo : 3 ≤ k+1) :
    run (fusedPrepare (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work (k+1) => false)) := by
  rw [fused_prepare_run, prepare_resource k lo]

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
