module

public import DepthReduction.Exact.AbsoluteCollapse
public import DepthReduction.Manuscript.DepthCompiler

@[expose] public section

namespace DepthReduction.Exact

open Manuscript
open AbsoluteCollapse (PolynomialWidth)

/-- The native spread envelope is polynomial in width at fixed source depth. -/
theorem native_spread_width_polynomial (C : DepthCompiler) (d : ℕ) :
    PolynomialWidth (fun n => C.spreadWidth n d (2*n)) := by
  let v := PolynomialWidth.identity
  let c := PolynomialWidth.constant
  exact ((c C.widthFactor).mul (((v.add (c 1)).mul (c (d+1))).pow 8)).mul
    ((((c 2).mul v).add (c 2)).pow (C.spreadExponent*(d+1)^2))

end DepthReduction.Exact
