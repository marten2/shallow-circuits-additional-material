module

public import DepthReduction.MeasuredSites
public import DepthReduction.BareControlSites

/-! # Site-by-site native coefficient at fixed input Pauli controls -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Slots Circuit TerminalChain NativeBank Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
set_option synthInstance.maxSize 4096
variable (s : RoundState)

open scoped Classical in
theorem coefficient_sites (out : s.fresh.Wire → Bool) (c : s.ProbeControls) :
    s.nativeCoefficient out c =
      if FixedTranscript.supported s out ∧ slotsConsistent s out then
        ∑ e : Exterior s → Bool, externalWeight s e out *
          ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool,
            exteriorControl s c f e a *
            ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b out i (signSites s a b i)
      else 0 := by
  classical
  exact (s.nativeCoefficient_bare out c).trans (family_residual s out (s.bareCoeff c) (fun e f a => exteriorControl s c f e a)
    (fun e z => bareCoeff_sites s c e z))

end
end DepthReduction.Pairing.BlockResidual
