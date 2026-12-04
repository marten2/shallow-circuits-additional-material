module

public import DepthReduction.Efficient.ProbeSixForwardFactors
public import DepthReduction.Efficient.ProbeSixComponentMask
public import DepthReduction.Efficient.ProbeSixRouteIdle

/-! # The exact occupied forward column of the six-qubit pairing round -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Circuit NativeBank Paper.Composition Pairing Pairing.RoundLayout

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Every occupied physical column has exactly the specified normalized
left, receiving exit, receiving mask, and spectator components. -/
theorem forward_factors (s : RoundState) (b : PairIndex s.chain.banks) (t : SignTuples s.chain.banks) :
    ForwardFactors s b t := by
  apply forward_factors_of_loader s b t (componentLoader s b) (component_loader_factor s b)
  intro k w
  rcases k with i|((_|m)|⟨⟩)
  · have loader : componentLoader s b (.inl i) = fun x y => basis x y := by
      funext x y
      exact component_loader_off_mask s b _ (by intro m h; cases h) x y
    rw [loader]
    exact component_forward_left s b t i w
  · exact exit_component_route s b t w
  · exact component_mask_forward s b t m w
  · exact spare_component_route s b t w

end
end DepthReduction.Efficient.ProbeSix.RecordedAction
