module

public import DepthReduction.SeedPathProduct
public import DepthReduction.SeedStationSum
public import DepthReduction.SeedExitContraction

/-! # Correctness of the scheduled native spatial seed

The simultaneous native circuit has a common coherent ancillary output for
every source input.  This includes empty source programs and zero wires.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots ExitReadout

theorem native_middle (p : Program (Fin n)) : ExitReadout.Middle p := by
  classical
  intro ψ y
  rw [native_station_sum,survivors]
  split
  · rename_i ok
    rw [native_paths,spatial_links]
    apply congrArg (retainedScalar p y * ·)
    apply Finset.sum_congr rfl; intro a _
    have get (b : Fin p.length → Word n) (j : Fin p.length) (q : Fin n) :
        extendWord p b j q = b j q := by simp [extendWord]
    rw [path_spatial_product p y ok.1 (μWord p y) (νWord p y) (dWord p y) (fun j q => get _ j q) (fun j q => get _ j q) (fun j q => get _ j q) a]
    exact mul_assoc _ _ _
  · rw [zero_mul]

/-- Exact tensor-product semantics of the emitted native seed for an
arbitrary source program. Its complete record is independent of the input. -/
theorem native_contracts (p : Program (Fin n)) : ∃ r, Contracts p r :=
  ExitReadout.contracts p (native_middle p)

end DepthReduction.Seed.Native.Spatial
