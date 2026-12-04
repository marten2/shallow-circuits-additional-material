module

public import DepthReduction.PairInputFourier

/-! # Converting native signed eigenvalue readouts into a common data branch -/

@[expose] public section
namespace DepthReduction.Circuit.OrderedData
open Slots

private theorem character_shift (a b c : Fin k → Bool) :
    Seed.Native.character (fun i => xor (a i) (b i)) c = Seed.Native.character a c * Seed.Native.character b c := by
  rw [Seed.Native.character,Seed.Native.character,Seed.Native.character,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  cases a i <;> cases b i <;> cases c i <;> norm_num [Slots.phase]

noncomputable def readNormalization (d m : Fin k → Bool) := Seed.Native.character d m / (scale^k)

theorem from_eigenvalue (m d c : Fin k → Bool) (g : (Fin k → Bool) → Bool) (weight : ℂ)
    (sample : (Fin k → Bool) → ℂ) (signed : ∀ e, sample e = weight *
      (Slots.phase (g (fun i => xor (e i) (d i))) * Seed.Native.character (fun i => xor (e i) (d i)) m)) :
    (∑ e, walsh c e * sample e) = (weight * readNormalization d m) * coefficient m d c g := by
  simp only [signed,character_shift,coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  have comm : Seed.Native.character m e = Seed.Native.character e m := by simp [Seed.Native.character,Bool.and_comm]
  have nz : scale ≠ 0 := by intro h; have t := scale_sq; rw [h] at t; norm_num at t
  simp only [readNormalization,walsh,Seed.Native.Spatial.walsh,comm]
  field_simp

end DepthReduction.Circuit.OrderedData

namespace DepthReduction.Paper.Composition.RoundState
open Circuit OrderedData ExtractionClifford TerminalChain Pairing RoundLayout OccurrenceGraph NativeBank Slots
noncomputable section
variable (s : RoundState)
local notation "V" => Site s.chain.banks

theorem eigenvalue_data (r : s.fresh.Wire → Bool) (ψ : Ket s.old.Wire)
    (weight : V → ℂ) (sample : (v : V) → (Fin (term s.chain.banks v).length → Bool) → ℂ)
    (signed : ∀ v e, sample v e = weight v *
      (Slots.phase (coordAll (fun i => xor (e i) (s.rowOffset r v i))) *
        Seed.Native.character (fun i => xor (e i) (s.rowOffset r v i)) (s.rowControl r v))) :
    (∑ c : s.ProbeControls, ∑ e : s.ProbeControls, (∏ v : V, walsh (c v) (e v) * sample v (e v)) • s.entranceWord c ψ) =
    word s.outputAxes r ((∏ v : V, weight v * readNormalization (s.rowOffset r v) (s.rowControl r v)) • conjugatedBanks [] s.steps ψ) := by
  rw [←s.scaled_fourier_data]
  apply Finset.sum_congr rfl; intro c _
  rw [←Finset.sum_smul,←Fintype.prod_sum (fun (v : V) e => walsh (c v) e * sample v e)]
  simp only [from_eigenvalue _ _ _ _ _ _ (signed _),Finset.prod_mul_distrib,rowCoefficient]

end
end DepthReduction.Paper.Composition.RoundState
