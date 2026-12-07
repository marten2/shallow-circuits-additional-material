module

public import DepthReduction.Exact.VasconcelosWideTree

/-! # Uniform resource bounds for the wide comparison tree -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideResources

open Circuit Manuscript LocalParallel
open VasconcelosWidePlan VasconcelosWideTree VasconcelosWideCircuit

/-- The largest branch exponent is ((1+1/(2^k-1))/2).
Taking a fixed (k) in terms of `γ` gives both exponents with slack. -/
theorem choose_levels {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℕ, 1 ≤ k ∧ (exponent k : ℝ)⁻¹ ≤ γ := by
  obtain ⟨k,hk⟩ := exists_nat_gt γ⁻¹
  have hk0 : (0 : ℝ) < k := (inv_pos.mpr hγ).trans hk
  have nk : 1 ≤ k := by exact_mod_cast hk0
  have he : k ≤ exponent k := by
    have h := Nat.lt_two_pow_self (n := k)
    unfold exponent
    omega
  have hk' : γ⁻¹ ≤ (exponent k : ℝ) := hk.le.trans (by exact_mod_cast he)
  have h := inv_anti₀ (inv_pos.mpr hγ) hk'
  exact ⟨k,nk,by simpa using h⟩

/-- A comparison level uses only a linear cap for generalized controls.
This bound counts the target in addition to the controls. -/
theorem branch_linear (r k i : ℕ) (hr : 1 ≤ r) (hi : i < k) :
    branch r i ≤ blockSize r k := by
  have hn : 1 ≤ nodes r k i := Nat.one_le_pow _ _ hr
  calc
    _ ≤ nodes r k i * branch r i := Nat.le_mul_of_pos_left _ hn
    _ ≤ _ := level_sites r k i hr hi

/-- Concrete bounds for each level and the complete padded layout. The
fanout, generalized control and layout constants depend only on `k`. -/
theorem layout_bounds (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (fit : (exponent k : ℝ)⁻¹ ≤ γ) :
    let r := radix m k
    let C : ℕ := 2^exponent k
    m ≤ width r k ∧ width r k ≤ C*m ∧
      (∀ i < k, (branch r i : ℝ) ≤ C*(m : ℝ)^(1/2+γ) ∧
        (branch r i : ℝ)+1 ≤ (C+1)*(m : ℝ)) ∧
      (Fintype.card (Arena r k) : ℝ) ≤ 5*(k+1)*C*(m : ℝ)^(1+γ) := by
  let r := radix m k
  let C : ℕ := 2^exponent k
  have hr : 1 ≤ r := radix_pos m k
  have hlo : m ≤ width r k := (width_eq r k).symm ▸ (padded_bounds m k hm hk).1
  have hhi : width r k ≤ C*m := (width_eq r k).symm ▸ (padded_bounds m k hm hk).2
  have hhiR : (width r k : ℝ) ≤ (C : ℝ)*m := by exact_mod_cast hhi
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 < exponent k := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold exponent
    norm_num at h
    omega
  have heR : (0 : ℝ) < exponent k := by exact_mod_cast he
  refine ⟨hlo,hhi,?_,?_⟩
  · intro i hi
    have hpow : 2^i ≤ exponent k := by
      have step : 2^(i+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have pos := Nat.two_pow_pos i
      rw [pow_succ] at step
      unfold exponent
      omega
    have half : 2*(2^i : ℕ) ≤ exponent k+1 := by
      have step : 2^(i+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at step
      unfold exponent
      omega
    have halfR : 2*((2^i : ℕ) : ℝ) ≤ (exponent k : ℝ)+1 := by exact_mod_cast half
    have ex : ((2^i : ℕ) : ℝ)/(exponent k : ℝ) ≤ 1/2+γ := by
      have first : ((2^i : ℕ) : ℝ)/(exponent k : ℝ) ≤ (1+(exponent k : ℝ)⁻¹)/2 := by
        apply (div_le_iff₀ heR).mpr
        field_simp
        nlinarith
      linarith
    have const : (2 : ℝ)^(2^i : ℕ) ≤ C := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hpow
    have small : (branch r i : ℝ) ≤ width r k := by
      rw [width_eq]
      exact_mod_cast branch_linear r k i hr hi
    constructor
    · exact (branch_rpow_bound m k i hm hk).trans
        (mul_le_mul const (Real.rpow_le_rpow_of_exponent_le hmR ex) (by positivity)
          (by positivity))
    · nlinarith
  · have card : (Fintype.card (Arena r k) : ℝ) ≤
        (k+1)*((r : ℝ)+3)*(width r k : ℝ) := by
      exact_mod_cast arena_card_le r k hr
    have scale : (r : ℝ)+3 ≤ 5*(m : ℝ)^((exponent k : ℝ)⁻¹) := by
      have ge := Real.one_le_rpow hmR (inv_nonneg.mpr heR.le)
      have bound := radix_rpow_bound m k hm hk
      linarith
    calc
      _ ≤ (k+1)*(5*(m : ℝ)^((exponent k : ℝ)⁻¹))*(C*(m : ℝ)) :=
        card.trans (mul_le_mul (mul_le_mul_of_nonneg_left scale (by positivity)) hhiR
          (by positivity) (by positivity))
      _ = 5*(k+1)*C*(m : ℝ)^(1+(exponent k : ℝ)⁻¹) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        ring
      _ ≤ _ := by
        gcongr

open SmallRegister.IntervalFlags (addressValue addressValue_lt addressValue_word addressWord)

noncomputable section

/-- Extend through the natural low-wire embedding and initialize all
additional high bits at zero. -/
def padWord {m n : ℕ} (h : m ≤ n) (x : Fin m → Bool) : Fin n → Bool :=
  Fin.addCases x (fun _ : Fin (n-m) => false) ∘ (finCongr (Nat.add_sub_of_le h)).symm

theorem padWord_low {m n : ℕ} (h : m ≤ n) (x : Fin m → Bool) (j : Fin m) :
    padWord h x (Fin.castLE h j) = x j := by
  have port : (finCongr (Nat.add_sub_of_le h)).symm (Fin.castLE h j) =
      Fin.castAdd (n-m) j := Fin.ext rfl
  rw [padWord,Function.comp_apply,port,Fin.addCases_left]

theorem padWord_high {m n : ℕ} (h : m ≤ n) (x : Fin m → Bool)
    (j : Fin n) (hj : m ≤ j.val) : padWord h x j = false := by
  let k : Fin (n-m) := ⟨j.val-m,by omega⟩
  have port : (finCongr (Nat.add_sub_of_le h)).symm j = Fin.natAdd m k := by
    apply Fin.ext
    change j.val = m+(j.val-m)
    omega
  rw [padWord,Function.comp_apply,port,Fin.addCases_right]

theorem addressValue_padWord {m n : ℕ} (h : m ≤ n) (x : Fin m → Bool) :
    addressValue n (padWord h x) = addressValue m x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have same : padWord h x = Fin.addCases x (fun _ : Fin k => false) := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro a
      rw [Fin.addCases_left]
      exact padWord_low h x a
    · intro a
      rw [Fin.addCases_right]
      exact padWord_high h x _ (by simp)
  rw [same, VasconcelosWideComparison.addressValue_zero_pad]

/-- With one extra high bit, the same tree evaluates all numerical
cutoffs. In particular `M ≥ 2^m` represents the constant true test. -/
theorem padded_comparison {m n : ℕ} (h : m < n) (x : Fin m → Bool) (M : ℕ) :
    decide (addressValue n (padWord h.le x) <
      addressValue n (addressWord n (min M (2^m)))) = decide (addressValue m x < M) := by
  rw [addressValue_padWord, addressValue_word n _
    ((min_le_right _ _).trans_lt (Nat.pow_lt_pow_right (by decide) h))]
  simp [lt_min_iff,addressValue_lt m x]

end

end DepthReduction.Exact.VasconcelosWideResources
