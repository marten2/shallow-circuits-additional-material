module

public import DepthReduction.Exact.SuppliedCompression
public import DepthReduction.Uniform.ShorCountPrepColumn

/-! # Cancel a count kernel's common phase on a zero reference -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit NativeBank Exact.WeightProbe ShorCountPrepRadix

theorem writeWeight_zero (b : ℕ) :
    writeWeight (basis (fun _ : Copies b ⊕ Out b => false)) = basis (fun _ => false) := by
  funext v
  let changeWord (x : Copies b ⊕ Out b → Bool) :=
    Sum.elim (x ∘ Sum.inl)
      (fun i => xor (x (.inr i)) ((weight (x ∘ Sum.inl)).testBit i.val))
  have weightZero : weight (fun _ : Copies b => false) = 0 := by simp [weight]
  have eq : changeWord v = (fun _ => false) ↔ v = (fun _ => false) := by
    constructor
    · intro h
      have copiesZero : v ∘ Sum.inl = (fun _ : Copies b => false) :=
        funext (fun j => congrFun h (.inl j))
      funext j
      cases j with
      | inl j => exact congrFun copiesZero j
      | inr j =>
        have value := congrFun h (.inr j)
        change xor (v (.inr j)) ((weight (v ∘ Sum.inl)).testBit j.val) = false at value
        simpa only [copiesZero,weightZero,Nat.zero_testBit,Bool.xor_false] using value
    · intro h
      subst v
      funext j
      cases j with
      | inl _ => rfl
      | inr i =>
        change xor false ((weight (fun _ : Copies b => false)).testBit i.val) = false
        rw [weightZero]
        simp
  change basis (fun _ : Copies b ⊕ Out b => false) (changeWord v) = basis (fun _ => false) v
  simp [basis,eq]

/-- The phase convention of the count compiler is enough. An inverse
on a disjoint all-zero sector cancels its common phase in parallel,
with no disturbance of the radix data or either workspace. -/
theorem program_radix_result_of_clean {b : ℕ} (R : Paper.Composition.Register)
    (p : Program ((Copies b ⊕ Out b) ⊕ R.Wire)) (hp : Clean p writeWeight) :
    let A := R.Wire ⊕ ((Copies b ⊕ Out b) ⊕ R.Wire)
    ∃ q : Program (Wires b A),
      depth q ≤ 4*depth p+2 ∧
      Fintype.card (Wires b A) ≤ 2*(2^b+1)^2 + (work b + 2*b + 2*Fintype.card R.Wire) ∧
      ∀ ψ : Ket (Exact.RadixColumn.StateWire b),
        run q (encoded false (relabel (logicalChart b) ψ)) =
          encoded false (relabel (logicalChart b) (Exact.RadixColumn.result ψ)) := by
  obtain ⟨q,qd,act⟩ := Exact.SuppliedCompression.exact_at_zero R p writeWeight hp (writeWeight_zero b)
  refine ⟨program q,?_,?_,program_radix_result q act⟩
  · rw [depth_program]
    exact Nat.add_le_add_right qd _
  · apply (width_program_le b _).trans
    simp only [ShorCountPrepRadix.work,Out,Exact.RadixColumn.Out,Fintype.card_sum,Fintype.card_fin]
    omega

end DepthReduction.Uniform.ShorCountPrepColumn
