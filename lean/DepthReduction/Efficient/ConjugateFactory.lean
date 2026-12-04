module

public import DepthReduction.Efficient.ConjugateFactoryProgram
public import DepthReduction.Efficient.FastRowFactoryExact
public import DepthReduction.Efficient.FactoryTranspose

/-! # A conjugate coded factory at the same clock depth -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases

open Circuit NativeBank CodeSeed
open Pairing.PreparationUndo

noncomputable section

local instance conjugateFactorySeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance conjugateFactorySiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

def replicateRows {X : Type} (ps : Polys X) : Polys X :=
  ps.flatMap fun ts => List.replicate 7 ts

private theorem power_append {X : Type} (x : X → Bool) (ps qs : Polys X) :
    power x (ps ++ qs) = power x ps + power x qs := by simp [power]

private theorem power_replicate {X : Type} (x : X → Bool) (n : ℕ) (ts : Trees X) :
    power x (List.replicate n ts) = n * (value x ts).toNat := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have h : power x (List.replicate (n+1) ts) = (value x ts).toNat + power x (List.replicate n ts) := by
      rw [List.replicate_succ]
      rfl
    rw [h, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem replicate_rows_power {X : Type} (x : X → Bool) (ps : Polys X) :
    power x (replicateRows ps) = 7 * power x ps := by
  induction ps with
  | nil => rfl
  | cons ts ps ih =>
    change power x (List.replicate 7 ts ++ replicateRows ps) = 7 * ((value x ts).toNat + power x ps)
    rw [power_append, power_replicate, ih, Nat.mul_add]

private theorem root_star : star eighthRoot = eighthRoot ^ 7 := by
  have e := congrArg Complex.normSq root_sq
  simp only [map_pow, Complex.normSq_I] at e
  have h : Complex.normSq eighthRoot = 1 := by
    nlinarith [Complex.normSq_nonneg eighthRoot]
  have unit : eighthRoot * star eighthRoot = 1 := by simpa [h] using Complex.mul_conj eighthRoot
  have ne : eighthRoot ≠ 0 := by intro he; simp [he] at unit
  apply mul_left_cancel₀ ne
  rw [unit, ← pow_succ']
  exact root_eight.symm

/-- Seven equal phase writes conjugate the diagonal without lengthening any clock. -/
theorem logical_negative (k : ℕ) (ps : Polys (Seed k)) :
    logical k (replicateRows ps) = conjKet (logical k ps) := by
  rw [logical, logical, conjKet_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [conjKet_smul, conjKet_basis, replicate_rows_power, star_mul, star_pow, star_pow, root_star, ← pow_mul]
  have realScale : star Slots.scale = Slots.scale := by simp [Slots.scale]
  rw [realScale, mul_comm]

private theorem reference_logical (k : ℕ) (lo : 3 ≤ k+1) :
    logical (k+1) (codedPhases (k+1)) =
      tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))) := by
  have h := CodedPlacement.prepare_resource k lo
  rw [CodedPlacement.prepare_sum] at h
  have flatten : (∑ x : Seed (k+1) → Bool,
        (Slots.scale ^ Fintype.card (Seed (k+1)) * eighthRoot ^ power x (codedPhases (k+1))) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed (k+1)) (controlledEncode (k+1) x)))
            (basis (fun _ : CodedPlacement.Work (k+1) => false))) =
      tensor (logical (k+1) (codedPhases (k+1))) (basis (fun _ : CodedPlacement.Work (k+1) => false)) := by
    funext w
    simp only [logical, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [flatten] at h
  funext y
  have out := congrFun h (Sum.elim y (fun _ : CodedPlacement.Work (k+1) => false))
  let z := fun _ : CodedPlacement.Work (k+1) => false
  change logical (k+1) (codedPhases (k+1)) y * basis z z =
      tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))) y * basis z z at out
  have bz : basis z z = 1 := by classical simp [basis]
  simpa only [bz, mul_one] using out

theorem positive_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (prepare (k+1) (codedPhases (k+1))) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : CodedPlacement.Work (k+1) => false)) := by
  rw [prepare_logical, reference_logical k lo]
  rfl

def negativePhases (k : ℕ) : Polys (Seed k) := replicateRows (codedPhases k)

abbrev NegativeWork (k : ℕ) := WorkFor k (negativePhases k)
abbrev NegativeRegister (k : ℕ) := RegisterFor k (negativePhases k)

def negative (k : ℕ) : Program (NegativeRegister k) := prepare k (negativePhases k)

theorem negative_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (negative (k+1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k+1) => false))
        (conjKet (siteState (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : NegativeWork (k+1) => false)) := by
  rw [negative, prepare_logical]
  have hp : logical (k+1) (negativePhases (k+1)) = conjKet (logical (k+1) (codedPhases (k+1))) :=
    logical_negative _ _
  rw [hp, reference_logical _ lo, conjKet_tensor, conjKet_basis]

theorem negative_height (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    ∀ ts ∈ negativePhases k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 5 := by
  intro ts ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨rs,hrs,ht⟩ := List.mem_flatMap.mp h
    obtain rfl := List.eq_of_mem_replicate ht
    exact coded_height k lo hi ts (List.mem_append_left _ hrs)
  · exact coded_height k lo hi ts (List.mem_append_right _ h)

theorem negative_prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (phasePrefix k (negativePhases k)) ≤ 36 := prefix_depth k _ (negative_height k lo hi)

theorem negative_exterior_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (exterior k (negativePhases k)) ≤ 15 := exterior_depth k _ (negative_height k lo hi)

theorem reverse_negative_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (reverse (negative k)) ≤ 51 := by
  rw [reverse_depth, negative, prepare_split]
  have a := negative_prefix_depth k lo hi
  have b := negative_exterior_depth k lo hi
  simp only [depth, List.length_append] at *
  omega

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases
