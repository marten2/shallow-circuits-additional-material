module

public import DepthReduction.SeedStageFactors
public import DepthReduction.SeedWriteRegister

/-! # The input-independent physical transcript weights -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

noncomputable def idleScalar (y : W → Bool) (i : Link p) : ℂ :=
  if spinning p i then 1 else
    basis (fun _ : Rails => false) (fun r => rawSlot p y i.1 (.inr (.inl (i.2,r)))) *
      (if rawSlot p y i.1 (.inr (.inr (.inl i.2))) then 0 else 1)

noncomputable def retainedScalar (y : W → Bool) : ℂ :=
  (∏ j, basis (fun _ => false) (rawLabel p y j ∘ coordinate.symm)) * ∏ i, idleScalar p y i

open scoped Classical in
noncomputable def survivors (y : W → Bool) : ℂ :=
  if (∀ j, labelsAgree p y j) ∧ terminalBits p y = (fun i => Bank.eval (prior p p.length i) (values p y))
  then retainedScalar p y else 0

end DepthReduction.Seed.Native.Spatial
