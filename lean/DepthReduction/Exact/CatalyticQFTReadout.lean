module

public import DepthReduction.Exact.CatalyticQFTEstimator
public import DepthReduction.NativeToffoli
public import DepthReduction.Exact.DyadicCatalysis

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit

/-- A native X readout is H, and a native Y readout is S cubed followed by H.
The computational zero outcome is the corresponding plus result. -/
def wireReadoutProgram (y : Bool) : Program Unit :=
  serial (if y then [.S (),.S (),.S (),.H ()] else [.H ()])

noncomputable def wireInput (z : ℂ) : Ket Unit :=
  fun x => Slots.scale * if x () then z else 1

theorem wireReadoutProgram_action (y plus : Bool) (z : ℂ) :
    run (wireReadoutProgram y) (wireInput z) (fun _ => !plus) =
      readoutAmplitude y plus z := by
  cases y <;> cases plus <;>
    simp [wireReadoutProgram,run_serial,sweep_cons,Gate.act,Slots.H,Slots.phase,wireInput,
      readoutAmplitude,Function.update_self,← mul_assoc,Complex.I_mul_I] <;>
    ring_nf <;> rw [pow_two Slots.scale,Slots.scale_sq] <;> ring

/-- The order-two Fourier transform is the native Hadamard, including
the sign of the bottom-right matrix coefficient. -/
theorem fourier_order_two (b c : Bool) :
    run (wireReadoutProgram false) (fun x => if x () = b then 1 else 0) (fun _ => c) =
      Slots.scale * Slots.phase (b && c) := by
  cases b <;> cases c <;>
    simp [wireReadoutProgram,run_serial,sweep_cons,Gate.act,Slots.H,Slots.phase,Function.update_self]

/-- The order-independent label convention agrees with Lean's usual
least-significant-bit indexing. -/
theorem fourierLabelBit_testBit (u j : ℕ) : fourierLabelBit u j = u.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold fourierLabelBit
  apply decide_eq_decide.mpr
  rw [← Nat.mod_mul_right_div_self u (2^j) 2, ← pow_succ]
  let d : ℕ := 2^j
  let r := u % 2^(j+1)
  have dp : 0 < d := by dsimp [d]; positivity
  change d ≤ r ↔ r/d = 1
  have rlt : r < d*2 := by
    change u % 2^(j+1) < 2^j*2
    rw [← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have high : r/d < 2 := (Nat.div_lt_iff_lt_mul dp).mpr (by omega)
  have low : 1 ≤ r/d ↔ d ≤ r := by
    rw [Nat.le_div_iff_mul_le dp,one_mul]
  omega

/-- Decode the computational transcript as an ordinary unsigned word. -/
noncomputable def decodeReadoutNat {m n : ℕ} (X Y : Fin m → Fin n → Bool) : ℕ :=
  (DyadicCatalysis.wordValue (decodeTranscript X Y)).toNat

theorem decodeReadoutNat_of_bits {m n : ℕ} (u : ℕ) (X Y : Fin m → Fin n → Bool)
    (correct : decodeTranscript X Y = fun j : Fin m => fourierLabelBit u j) :
    decodeReadoutNat X Y = u % 2^m := by
  have word : DyadicCatalysis.wordValue (decodeTranscript X Y) = BitVec.ofNat m u := by
    apply (DyadicCatalysis.wordEquiv m).injective
    rw [show DyadicCatalysis.wordValue (decodeTranscript X Y) =
      (DyadicCatalysis.wordEquiv m).symm (decodeTranscript X Y) from rfl, Equiv.apply_symm_apply,correct]
    funext j
    change fourierLabelBit u j = (BitVec.ofNat m u).getLsbD j
    rw [fourierLabelBit_testBit,BitVec.getLsbD_ofNat]
    simp [j.isLt]
  rw [decodeReadoutNat,word,BitVec.toNat_ofNat]

/-- The concrete integer decoder reports the true label modulo the
Fourier word size except on an event within the masking budget. -/
theorem fourierReadout_nat_failure (m n u : ℕ) (budget : 32*(2*m+5) ≤ n) :
    (fourierReadout m n u).real
      {w | decodeReadoutNat (fun j => w (j,false)) (fun j => w (j,true)) ≠ u % 2^m} ≤
        1/(8*(2 : ℝ)^m) := by
  let μ := fourierReadout m n u
  have finite : MeasureTheory.IsProbabilityMeasure μ := by
    unfold μ fourierReadout
    infer_instance
  apply le_trans (MeasureTheory.measureReal_mono ?_) (fourierReadout_failure m n u budget)
  intro w hw hc
  exact hw (decodeReadoutNat_of_bits u _ _ hc)

end DepthReduction.Exact.CatalyticQFT
