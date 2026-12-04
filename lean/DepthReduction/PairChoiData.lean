module

public import DepthReduction.PairEigenvalueReadout

/-! # Contracting all measured sign-state positions with the ordered old data -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit OrderedData ExtractionClifford TerminalChain Pairing OccurrenceGraph NativeBank Slots
noncomputable section

def xorShift (μ : Fin k → Bool) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun a i := xor (a i) (μ i)
  invFun a i := xor (a i) (μ i)
  left_inv a := by funext i; change xor (xor (a i) (μ i)) (μ i) = a i; cases a i <;> cases μ i <;> rfl
  right_inv a := by funext i; change xor (xor (a i) (μ i)) (μ i) = a i; cases a i <;> cases μ i <;> rfl

theorem position_sum {Q : Type} [Fintype Q] (c μ z : Fin k → Bool)
    (resource M : (Fin k → Bool) → Q → ℂ) :
    (∑ t : (Fin k → Bool) × Q,
      walsh c (xorShift μ t.1) * walsh (xorShift μ t.1) z * resource t.1 t.2 * M t.1 t.2) =
      ∑ e, walsh c e * ∑ q, M (xorShift μ e) q * (walsh e z * resource (xorShift μ e) q) := by
  classical
  rw [Fintype.sum_prod_type]
  let f (a : Fin k → Bool) := ∑ q,
    walsh c (xorShift μ a) * walsh (xorShift μ a) z * resource a q * M a q
  change (∑ a, f a) = _
  rw [←(xorShift μ).sum_comp f]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
  change walsh c ((xorShift μ).symm (xorShift μ e)) * walsh ((xorShift μ).symm (xorShift μ e)) z * _ * _ = _
  rw [Equiv.symm_apply_apply]
  ring

variable (s : RoundState)
local notation "V" => Site s.chain.banks
abbrev ChoiDataBits (v : V) := Fin (term s.chain.banks v).length → Bool

theorem choi_position_coefficient (out : s.fresh.Wire → Bool) (c : s.ProbeControls)
    (Q : V → Type) [∀ v, Fintype (Q v)] (μ z : s.ProbeControls)
    (resource M : (v : V) → s.ChoiDataBits v → Q v → ℂ) (weight : V → ℂ)
    (signed : ∀ v (e : s.ChoiDataBits v),
      (∑ q, M v (xorShift (μ v) e) q * (walsh e (z v) * resource v (xorShift (μ v) e) q)) =
      weight v * (Slots.phase (coordAll (fun i => xor (e i) (s.rowOffset out v i))) *
        Seed.Native.character (fun i => xor (e i) (s.rowOffset out v i)) (s.rowControl out v))) :
    (∑ t : (v : V) → s.ChoiDataBits v × Q v,
      ∏ v, walsh (c v) (xorShift (μ v) (t v).1) * walsh (xorShift (μ v) (t v).1) (z v) *
        resource v (t v).1 (t v).2 * M v (t v).1 (t v).2) =
      (∏ v : V, weight v * readNormalization (s.rowOffset out v) (s.rowControl out v)) *
        ∏ v : V, s.rowCoefficient out v (c v) := by
  classical
  rw [←Fintype.prod_sum (fun (v : V) (t : s.ChoiDataBits v × Q v) =>
    walsh (c v) (xorShift (μ v) t.1) * walsh (xorShift (μ v) t.1) (z v) * resource v t.1 t.2 * M v t.1 t.2)]
  simp only [position_sum,from_eigenvalue _ _ _ _ _ _ (signed _),Finset.prod_mul_distrib,rowCoefficient]

/-- The summation variables are the actual entrance probe controls and the
data half and one-hot positions of each physical sign state. All quantities
in the resulting scalar depend only on the fixed transcript. -/
theorem choi_position_data (out : s.fresh.Wire → Bool) (ψ : Ket s.old.Wire)
    (Q : V → Type) [∀ v, Fintype (Q v)] (μ z : s.ProbeControls)
    (resource M : (v : V) → s.ChoiDataBits v → Q v → ℂ) (weight : V → ℂ)
    (signed : ∀ v (e : s.ChoiDataBits v),
      (∑ q, M v (xorShift (μ v) e) q * (walsh e (z v) * resource v (xorShift (μ v) e) q)) =
      weight v * (Slots.phase (coordAll (fun i => xor (e i) (s.rowOffset out v i))) *
        Seed.Native.character (fun i => xor (e i) (s.rowOffset out v i)) (s.rowControl out v))) :
    (∑ c : s.ProbeControls, ∑ t : (v : V) → s.ChoiDataBits v × Q v,
      (∏ v, walsh (c v) (xorShift (μ v) (t v).1) * walsh (xorShift (μ v) (t v).1) (z v) *
        resource v (t v).1 (t v).2 * M v (t v).1 (t v).2) • s.entranceWord c ψ) =
    word s.outputAxes out ((∏ v : V, weight v * readNormalization (s.rowOffset out v) (s.rowControl out v)) •
      conjugatedBanks [] s.steps ψ) := by
  classical
  rw [←s.scaled_fourier_data]
  apply Finset.sum_congr rfl; intro c _
  rw [←Finset.sum_smul,s.choi_position_coefficient out c Q μ z resource M weight signed]

end
end DepthReduction.Paper.Composition.RoundState
