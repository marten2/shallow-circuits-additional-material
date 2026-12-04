module

public import DepthReduction.BareFamilyBlocks

/-! # End-to-end site expansion of a physical pairing pass -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Slots Circuit TerminalChain NativeBank Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
set_option synthInstance.maxSize 4096

private theorem exchange {X F A : Type} [Fintype X] [Fintype F] [Fintype A]
    (c : F → A → ℂ) (resource : A → X → ℂ) (row : X → ℂ) :
    (∑ x, (∑ f, ∑ a, c f a * resource a x) * row x) = ∑ f, ∑ a, c f a * ∑ x, resource a x * row x := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

variable (s : RoundState)

def slotsConsistent (out : s.fresh.Wire → Bool) := ∀ b : Pair s,
  agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b)

open scoped Classical in
theorem family_residual (out : s.fresh.Wire → Bool) (F : Ket s.fresh.Wire)
    (C : (Exterior s → Bool) → (Exterior s → Bool) → (s.fresh.Wire → Bool) → ℂ)
    (expand : ∀ e z, F (assemble s e z) = ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool,
      C e f a * ∏ b : Pair s, localPrepared s b (signSites s a b) (z b)) :
    (∑ z, F z * s.graphWeight z out) =
      if FixedTranscript.supported s out ∧ slotsConsistent s out then
        ∑ e : Exterior s → Bool, externalWeight s e out *
          ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool, C e f a *
            ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b out i (signSites s a b i)
      else 0 := by
  classical
  rw [residual_blocks]
  by_cases keep : FixedTranscript.supported s out
  · rw [ite_eq_left keep]
    have expanded (e : Exterior s → Bool) :
        (∑ z : Fields s, F (assemble s e z) * ∏ b : Pair s, blockRow s out b (z b)) =
          ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool, C e f a *
            (if slotsConsistent s out then ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b out i (signSites s a b i) else 0) := by
      simp only [expand]
      let c (f : Exterior s → Bool) (a : s.fresh.Wire → Bool) := C e f a
      let resource (a : s.fresh.Wire → Bool) (z : Fields s) := ∏ b : Pair s, localPrepared s b (signSites s a b) (z b)
      let row (z : Fields s) := ∏ b : Pair s, blockRow s out b (z b)
      apply (exchange c resource row).trans
      apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro a _
      apply congrArg (c f a * ·)
      have val := family_sites s out keep (signSites s a)
      by_cases ok : slotsConsistent s out
      · rw [ite_eq_left ok]
        exact val.trans (ite_eq_left ok)
      · rw [ite_eq_right ok]
        exact val.trans (ite_eq_right ok)
    simp only [expanded,keep,true_and]
    by_cases well : slotsConsistent s out <;> simp [well]
  · simp [keep]

open scoped Classical in
/-- Every term of the actual preparation, coherent entrance, native
bank schedule and terminal readout is now a product of spatial site
readouts. The exterior coefficient retains the measured Bell input halves
and the old data action. Both support tests depend only on the recorded
output bits. -/
theorem measured_sites (x y : s.old.Wire → Bool) (out : s.fresh.Wire → Bool) :
    s.measuredEntry x (Sum.elim y out) =
      if FixedTranscript.supported s out ∧ slotsConsistent s out then
        ∑ e : Exterior s → Bool, externalWeight s e out *
          ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool,
            exteriorInput s f e a x y *
            ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b out i (signSites s a b i)
      else 0 :=
  (s.measured_graph x y out).trans (family_residual s out _ (fun e f a => exteriorInput s f e a x y) (fun e z => bare_sites s e z x y))

end
end DepthReduction.Pairing.BlockResidual
