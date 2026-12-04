module

public import DepthReduction.Exact.CatalyticQFTHoeffding
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The factor on Fourier wire `j`, where wire zero has period two. -/
def wireAngle (u j : ℕ) : ℝ := 2 * Real.pi * u / 2^(j+1)

def wirePhase (u j : ℕ) : ℂ := Complex.exp ((wireAngle u j : ℂ) * Complex.I)

theorem wirePhase_norm (u j : ℕ) : ‖wirePhase u j‖ = 1 := by
  simp only [wirePhase,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]

/-- On input `(1,z)/√2` the X change is H and the Y change is
H after multiplying the second amplitude by `-i`. True denotes the
plus outcome. The two normalization factors multiply to one half. -/
def readoutAmplitude (y plus : Bool) (z : ℂ) : ℂ :=
  (1 + (if plus then 1 else -1) * (if y then -Complex.I else 1) * z) / 2

def readoutProbability (y plus : Bool) (z : ℂ) : ℝ :=
  ‖readoutAmplitude y plus z‖ ^ 2

theorem readoutProbability_formula (y plus : Bool) (z : ℂ) (hz : ‖z‖ = 1) :
    readoutProbability y plus z =
      (1 + (if plus then 1 else -1) * (if y then z.im else z.re)) / 2 := by
  have mass : z.re^2 + z.im^2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simpa [Complex.normSq_apply, pow_two] using h.symm
  unfold readoutProbability readoutAmplitude
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_pow, Complex.sq_norm]
  cases y <;> cases plus <;>
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- The plus-outcome parameter for independent copies of one wire. -/
def readoutBias (y : Bool) (z : ℂ) (hz : ‖z‖ = 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨readoutProbability y true z, by
    constructor
    · exact sq_nonneg _
    · have h : readoutProbability y false z + readoutProbability y true z = 1 := by
        rw [readoutProbability_formula _ _ _ hz,readoutProbability_formula _ _ _ hz]
        cases y <;> simp <;> ring
      have pos : 0 ≤ readoutProbability y false z := sq_nonneg _
      linarith⟩

theorem bernoulli_readout_singleton (y plus : Bool) (z : ℂ) (hz : ‖z‖ = 1) :
    bernoulliMeasure true false (readoutBias y z hz) {plus} =
      ENNReal.ofReal (readoutProbability y plus z) := by
  cases plus
  · have eq : 1 - (readoutBias y z hz : ℝ) = readoutProbability y false z := by
      change 1 - readoutProbability y true z = _
      rw [readoutProbability_formula _ _ _ hz,readoutProbability_formula _ _ _ hz]
      cases y <;> simp <;> ring
    simp only [bernoulliMeasure,add_apply,smul_apply,Measure.dirac_apply_of_mem,
      Set.mem_singleton_iff]
    simp [← ENNReal.ofReal_coe_nnreal,unitInterval.coe_symm_eq,eq]
  · simp [bernoulliMeasure, readoutBias, ← ENNReal.ofReal_coe_nnreal]

/-- The product of native single-wire Born weights is exactly the
singleton law of the independent Bernoulli transcript. -/
theorem wire_transcript_law (n u j : ℕ) (y : Bool) (x : Fin n → Bool) :
    bernoulliTranscript n (readoutBias y (wirePhase u j) (wirePhase_norm u j)) {x} =
      ENNReal.ofReal (∏ i : Fin n, readoutProbability y (x i) (wirePhase u j)) := by
  rw [bernoulliTranscript_singleton, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ =>
      bernoulli_readout_singleton y (x i) (wirePhase u j) (wirePhase_norm u j)
  · intro i _
    exact sq_nonneg _

/-- Quarter labels in the order X+, Y+, X−, Y−. -/
def quarterBias (z : ℂ) (l : Fin 4) : ℝ :=
  (1 + ![z.re,z.im,-z.re,-z.im] l) / 2

/-- Select the greatest count, giving ties to the smaller label. -/
def winningQuarter (count : Fin 4 → ℕ) : Fin 4 :=
  let a : Fin 4 := if count 1 ≤ count 0 then 0 else 1
  let b : Fin 4 := if count 3 ≤ count 2 then 2 else 3
  if count b ≤ count a then a else b

theorem winningQuarter_max (count : Fin 4 → ℕ) (l : Fin 4) :
    count l ≤ count (winningQuarter count) := by
  fin_cases l
  · change count 0 ≤ count (winningQuarter count)
    unfold winningQuarter
    split_ifs <;> dsimp only <;> split_ifs <;> omega
  · change count 1 ≤ count (winningQuarter count)
    unfold winningQuarter
    split_ifs <;> dsimp only <;> split_ifs <;> omega
  · change count 2 ≤ count (winningQuarter count)
    unfold winningQuarter
    split_ifs <;> dsimp only <;> split_ifs <;> omega
  · change count 3 ≤ count (winningQuarter count)
    unfold winningQuarter
    split_ifs <;> dsimp only <;> split_ifs <;> omega

/-- If all four empirical frequencies have error at most one eighth,
the selected direction has positive true projection. -/
theorem winningQuarter_positive (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (hn : 0 < n)
    (count : Fin 4 → ℕ)
    (close : ∀ l, |(count l : ℝ)/n - quarterBias z l| ≤ 1/8) :
    1/2 < quarterBias z (winningQuarter count) := by
  have mass : z.re^2 + z.im^2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simpa [Complex.normSq_apply, pow_two] using h.symm
  have good : ∃ l, (3/4 : ℝ) < quarterBias z l := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [quarterBias, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    have hr : z.re*z.re ≤ (1/2 : ℝ)*(1/2) := by
      nlinarith [mul_nonneg (show 0 ≤ 1/2-z.re by linarith) (show 0 ≤ 1/2+z.re by linarith)]
    have hi : z.im*z.im ≤ (1/2 : ℝ)*(1/2) := by
      nlinarith [mul_nonneg (show 0 ≤ 1/2-z.im by linarith) (show 0 ≤ 1/2+z.im by linarith)]
    nlinarith
  obtain ⟨l,hl⟩ := good
  have h := div_le_div_of_nonneg_right
    (show (count l : ℝ) ≤ count (winningQuarter count) by exact_mod_cast winningQuarter_max count l)
    (show (0 : ℝ) ≤ n by positivity)
  have h₀ := (abs_le.mp (close l)).1
  have h₁ := (abs_le.mp (close (winningQuarter count))).2
  linarith

/-- The selected quarter acts on the preceding bit by copy, clear,
flip, or set. -/
def decodeStep (l : Fin 4) (previous : Bool) : Bool :=
  ![previous,false,!previous,true] l

/-- Within one turn, a positive quarter projection certifies exactly
the decoder's bit transition. The strict score condition excludes
ambiguous endpoints for the selected direction. -/
theorem decodeStep_angle (θ : ℝ) (low : 0 ≤ θ) (high : θ < 2*Real.pi) (l : Fin 4)
    (score : 1/2 < quarterBias (Complex.exp ((θ : ℂ)*Complex.I)) l) :
    decodeStep l (decide ((Real.pi/2 ≤ θ ∧ θ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ θ)) =
      decide (Real.pi ≤ θ) := by
  have pi := Real.pi_pos
  have cosLeft (h : θ ≤ Real.pi/2) : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
  have cosRight (h : Real.pi+Real.pi/2 ≤ θ) : 0 ≤ Real.cos θ := by
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have sinRight (h : Real.pi ≤ θ) : Real.sin θ ≤ 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  fin_cases l
  · have c : 0 < Real.cos θ := by
      change 1/2 < (1+(Complex.exp ((θ : ℂ)*Complex.I)).re)/2 at score
      rw [Complex.exp_ofReal_mul_I_re] at score
      linarith
    have side : θ < Real.pi/2 ∨ Real.pi+Real.pi/2 < θ := by
      by_contra! h
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h.1 h.2]
    rcases side with h|h
    · have hp : ¬ Real.pi ≤ θ := by linarith
      have ha : ¬ Real.pi/2 ≤ θ := not_le.mpr h
      have hb : ¬ Real.pi+Real.pi/2 ≤ θ := by linarith
      change decide ((Real.pi/2 ≤ θ ∧ θ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ θ) = decide (Real.pi ≤ θ)
      simp [hp,ha,hb]
    · have hp : Real.pi ≤ θ := by linarith
      have hb : Real.pi+Real.pi/2 ≤ θ := h.le
      change decide ((Real.pi/2 ≤ θ ∧ θ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ θ) = decide (Real.pi ≤ θ)
      simp [hp,hb]
  · have z : 0 < Real.sin θ := by
      change 1/2 < (1+(Complex.exp ((θ : ℂ)*Complex.I)).im)/2 at score
      rw [Complex.exp_ofReal_mul_I_im] at score
      linarith
    have hp : ¬ Real.pi ≤ θ := fun h => (not_lt.mpr (sinRight h)) z
    change false = decide (Real.pi ≤ θ)
    simp [hp]
  · have c : Real.cos θ < 0 := by
      change 1/2 < (1+(-(Complex.exp ((θ : ℂ)*Complex.I)).re))/2 at score
      rw [Complex.exp_ofReal_mul_I_re] at score
      linarith
    have hl : Real.pi/2 ≤ θ := by by_contra! h; linarith [cosLeft h.le]
    have hr : ¬ Real.pi+Real.pi/2 ≤ θ := fun h => (not_lt.mpr (cosRight h)) c
    change Bool.not (decide ((Real.pi/2 ≤ θ ∧ θ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ θ)) = decide (Real.pi ≤ θ)
    by_cases h : Real.pi ≤ θ <;> simp [h,hl,hr,lt_of_not_ge,not_lt.mpr]
  · have s : Real.sin θ < 0 := by
      change 1/2 < (1+(-(Complex.exp ((θ : ℂ)*Complex.I)).im))/2 at score
      rw [Complex.exp_ofReal_mul_I_im] at score
      linarith
    have hp : Real.pi ≤ θ := by
      by_contra! h
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi low h.le]
    change true = decide (Real.pi ≤ θ)
    simp [hp]

/-- Fourier-wire phases depend only on the corresponding low prefix. -/
theorem wirePhase_mod (u j : ℕ) : wirePhase u j = wirePhase (u % 2^(j+1)) j := by
  let d : ℕ := 2^(j+1)
  have hc : (d : ℝ) = 2^(j+1) := by simp [d]
  have h : (u : ℝ) = (u%d : ℕ) + (d : ℝ)*(u/d : ℕ) := by
    exact_mod_cast (Nat.mod_add_div u d).symm
  have shift : wireAngle u j = wireAngle (u%d) j + (u/d : ℕ)*(2*Real.pi) := by
    unfold wireAngle
    rw [← hc]
    conv_lhs => rw [h]
    field_simp [show (d : ℝ) ≠ 0 by rw [hc]; positivity]
  change wirePhase u j = wirePhase (u%d) j
  apply Complex.ext
  · simp only [wirePhase,Complex.exp_ofReal_mul_I_re,shift,Real.cos_add_nat_mul_two_pi]
  · simp only [wirePhase,Complex.exp_ofReal_mul_I_im,shift,Real.sin_add_nat_mul_two_pi]

/-- Bit `j` is the high bit of the low `j+1`-bit prefix. -/
def fourierLabelBit (u j : ℕ) : Bool := decide (2^j ≤ u % 2^(j+1))

/-- The selected positive-projection quarter recovers the first bit
from a zero initial bit and every subsequent bit from its predecessor. -/
theorem decodeStep_wire (u j : ℕ) (l : Fin 4)
    (score : 1/2 < quarterBias (wirePhase u j) l) :
    decodeStep l (if j = 0 then false else fourierLabelBit u (j-1)) =
      fourierLabelBit u j := by
  let r := u % 2^(j+1)
  let φ := wireAngle r j
  have pi := Real.pi_pos
  have hr : r < 2^(j+1) := Nat.mod_lt _ (by positivity)
  have top : Real.pi ≤ φ ↔ 2^j ≤ r := by
    change Real.pi ≤ 2*Real.pi*(r : ℝ)/2^(j+1) ↔ _
    rw [le_div_iff₀ (by positivity),pow_succ]
    have eq : Real.pi * ((2 : ℝ)^j*2) = (2*Real.pi)*2^j := by ring
    rw [eq,mul_le_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)]
    exact_mod_cast (Iff.rfl : 2^j ≤ r ↔ 2^j ≤ r)
  have low : 0 ≤ φ := by dsimp [φ,wireAngle]; positivity
  have high : φ < 2*Real.pi := by
    dsimp [φ,wireAngle]
    rw [div_lt_iff₀ (by positivity), mul_lt_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)]
    exact_mod_cast hr
  rw [wirePhase_mod] at score
  have step := decodeStep_angle φ low high l score
  have prev :
      decide ((Real.pi/2 ≤ φ ∧ φ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ φ) =
        if j = 0 then false else fourierLabelBit u (j-1) := by
    cases j with
    | zero =>
      have eq : φ = Real.pi*(r : ℝ) := by dsimp [φ,wireAngle]; ring
      rw [eq]
      have h : r = 0 ∨ r = 1 := by omega
      rcases h with h|h
      · have a : ¬ Real.pi/2 ≤ 0 := by linarith
        have b : ¬ Real.pi+Real.pi/2 ≤ 0 := by linarith
        simp [h,a,b]
      · have b : ¬ Real.pi+Real.pi/2 ≤ Real.pi := by linarith
        simp [h,b]
    | succ k =>
      let q := 2^k
      have qpos : 0 < q := by positivity
      have d : 2^(k+1+1) = 4*q := by dsimp [q]; rw [pow_succ,pow_succ]; ring
      have mid : 2^(k+1) = 2*q := by dsimp [q]; rw [pow_succ]; ring
      have e : φ = (Real.pi/2)*((r : ℝ)/(q : ℝ)) := by
        dsimp [φ,wireAngle]
        have dr : (2 : ℝ)^(k+1+1) = 4*(q : ℝ) := by exact_mod_cast d
        rw [dr]
        ring
      have threshold (a : ℕ) : (Real.pi/2)*(a : ℝ) ≤ φ ↔ a*q ≤ r := by
        rw [e,mul_le_mul_iff_right₀ (by positivity : 0 < Real.pi/2),le_div_iff₀ (by positivity)]
        exact_mod_cast (Iff.rfl : a*q ≤ r ↔ a*q ≤ r)
      have lo : Real.pi/2 ≤ φ ↔ q ≤ r := by simpa using threshold 1
      have hi : Real.pi+Real.pi/2 ≤ φ ↔ 3*q ≤ r := by
        rw [show Real.pi+Real.pi/2 = (Real.pi/2)*(3 : ℕ) by push_cast; ring]
        exact threshold 3
      have modEq : r % (2*q) = u % 2^(k+1) := by
        change u % 2^(k+1+1) % (2*q) = u % 2^(k+1)
        rw [← mid,Nat.mod_mod_of_dvd]
        exact ⟨2,by rw [pow_succ]⟩
      change decide ((Real.pi/2 ≤ φ ∧ φ < Real.pi) ∨ Real.pi+Real.pi/2 ≤ φ) =
        decide (q ≤ u % 2^(k+1))
      apply decide_eq_decide.mpr
      rw [lo,hi,lt_iff_not_ge,top,← modEq,mid]
      have rrange : r < 4*q := d ▸ hr
      by_cases small : r < 2*q
      · rw [Nat.mod_eq_of_lt small]
        omega
      · have ge : 2*q ≤ r := by omega
        rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega : r-2*q < 2*q)]
        omega
  rw [prev,decide_eq_decide.mpr top] at step
  exact step

/-- The probability of a transcript is the Born weight of the product
of its single-wire amplitudes. -/
theorem wire_transcript_born (n u j : ℕ) (y : Bool) (x : Fin n → Bool) :
    bernoulliTranscript n (readoutBias y (wirePhase u j) (wirePhase_norm u j)) {x} =
      ENNReal.ofReal (‖∏ i : Fin n, readoutAmplitude y (x i) (wirePhase u j)‖^2) := by
  rw [wire_transcript_law, norm_prod, ← Finset.prod_pow]
  rfl

/-- Count the four outcomes in their fixed decoder order. -/
def quarterCounts {n : ℕ} (X Y : Fin n → Bool) : Fin 4 → ℕ :=
  ![∑ i, if X i = true then 1 else 0, ∑ i, if Y i = true then 1 else 0,
    ∑ i, if X i = false then 1 else 0, ∑ i, if Y i = false then 1 else 0]

private theorem counts_close {n : ℕ} (hn : 0 < n) (p : Set.Icc (0 : ℝ) 1) (x : Fin n → Bool)
    (h : x ∉ bernoulliBad n p) (b : Bool) :
    |((∑ i : Fin n, if x i = b then (1 : ℝ) else 0)/n) - (if b then (p : ℝ) else 1-p)| ≤ 1/8 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have dev : |∑ i : Fin n, ((if x i then (1 : ℝ) else 0)-(p : ℝ))| < (n : ℝ)/8 := by
    apply lt_of_not_ge
    intro contradict
    exact h (by simpa only [bernoulliBad,Set.mem_ofPred_eq] using contradict)
  rw [Finset.sum_sub_distrib] at dev
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at dev
  have negsum :
      (∑ i : Fin n, if x i = false then (1 : ℝ) else 0) -
          n*(1-(p : ℝ)) =
        -((∑ i : Fin n, if x i then (1 : ℝ) else 0) - n*(p : ℝ)) := by
    have sums : (∑ i : Fin n, if x i = false then (1 : ℝ) else 0) +
        (∑ i : Fin n, if x i then (1 : ℝ) else 0) = n := by
      rw [← Finset.sum_add_distrib]
      have one (i : Fin n) : (if x i = false then (1 : ℝ) else 0) + (if x i then 1 else 0) = 1 := by
        cases x i <;> norm_num
      simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith
  have scale (a p : ℝ) (hp : |a-n*p| ≤ (n : ℝ)/8) : |a/n-p| ≤ 1/8 := by
    have eq : a/n-p = (a-n*p)/n := by field_simp
    rw [eq,abs_div,abs_of_pos hnR]
    exact (div_le_iff₀ hnR).mpr (hp.trans_eq (by ring))
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    apply scale
    rw [negsum,abs_neg]
    exact dev.le
  · simp only [ite_true]
    exact scale _ _ dev.le

/-- Outside the two bad basis events the deterministic count decoder
recovers this bit whenever the preceding bit is correct. -/
theorem decodeStep_of_good_transcripts {n : ℕ} (hn : 0 < n) (u j : ℕ)
    (X Y : Fin n → Bool)
    (hX : X ∉ bernoulliBad n (readoutBias false (wirePhase u j) (wirePhase_norm u j)))
    (hY : Y ∉ bernoulliBad n (readoutBias true (wirePhase u j) (wirePhase_norm u j))) :
    decodeStep (winningQuarter (quarterCounts X Y)) (if j = 0 then false else fourierLabelBit u (j-1)) =
      fourierLabelBit u j := by
  let z := wirePhase u j
  have hz : ‖z‖ = 1 := wirePhase_norm u j
  apply decodeStep_wire
  apply winningQuarter_positive z hz n hn
  have cx := counts_close hn (readoutBias false z hz) X hX
  have cy := counts_close hn (readoutBias true z hz) Y hY
  have px : (readoutBias false z hz : ℝ) = (1+z.re)/2 := by
    change readoutProbability false true z = _
    simpa using readoutProbability_formula false true z hz
  have py : (readoutBias true z hz : ℝ) = (1+z.im)/2 := by
    change readoutProbability true true z = _
    simpa using readoutProbability_formula true true z hz
  have xc : 1 - (readoutBias false z hz : ℝ) = (1+-z.re)/2 := by rw [px]; ring
  have yc : 1 - (readoutBias true z hz : ℝ) = (1+-z.im)/2 := by rw [py]; ring
  intro l
  fin_cases l
  · simpa [quarterCounts,quarterBias,px,Nat.cast_sum,apply_ite] using cx true
  · simpa [quarterCounts,quarterBias,py,Nat.cast_sum,apply_ite] using cy true
  · simpa [quarterCounts,quarterBias,xc,Nat.cast_sum,apply_ite] using cx false
  · simpa [quarterCounts,quarterBias,yc,Nat.cast_sum,apply_ite] using cy false

/-- Prefix decoder initialized with a zero bit. -/
def decodeBits (quarters : ℕ → Fin 4) : ℕ → Bool
  | 0 => decodeStep (quarters 0) false
  | j+1 => decodeStep (quarters (j+1)) (decodeBits quarters j)

/-- Correct local quarter transitions recover every bit of a good prefix. -/
theorem decodeBits_correct (u : ℕ) (quarters : ℕ → Fin 4) (k : ℕ)
    (good : ∀ j ≤ k, 1/2 < quarterBias (wirePhase u j) (quarters j)) :
    decodeBits quarters k = fourierLabelBit u k := by
  induction k with
  | zero =>
    simpa [decodeBits] using decodeStep_wire u 0 (quarters 0) (good 0 le_rfl)
  | succ k ih =>
    rw [decodeBits,ih (fun j hj => good j (hj.trans (Nat.le_succ _)))]
    simpa using decodeStep_wire u (k+1) (quarters (k+1)) (good (k+1) le_rfl)

/-- Parallel specification for the prefix decoder. A position contributes
exactly when it sets one or flips, and no later position overwrites it. -/
def prefixContributors (q : ℕ → Fin 4) (b : ℕ) : Finset ℕ :=
  (Finset.range (b+1)).filter fun j =>
    (q j = 2 ∨ q j = 3) ∧ ∀ l ∈ Finset.Ioc j b, q l = 0 ∨ q l = 2

theorem decodeBits_parallel (q : ℕ → Fin 4) (b : ℕ) :
    decodeBits q b = decide (Odd (prefixContributors q b).card) := by
  induction b with
  | zero =>
    generalize h : q 0 = l
    fin_cases l <;> simp [prefixContributors,decodeBits,decodeStep,Finset.filter_singleton,h]
  | succ b ih =>
    rw [decodeBits,ih]
    by_cases nonsetting : q (b+1) = 0 ∨ q (b+1) = 2
    · have step : prefixContributors q (b+1) =
          if q (b+1) = 2 then insert (b+1) (prefixContributors q b)
          else prefixContributors q b := by
        ext j
        have later : (∀ l ∈ Finset.Ioc j (b+1), q l = 0 ∨ q l = 2) ↔
            ∀ l ∈ Finset.Ioc j b, q l = 0 ∨ q l = 2 := by
          simp only [Finset.mem_Ioc]
          constructor
          · exact fun h l hl => h l ⟨hl.1,by omega⟩
          · intro h l hl
            by_cases hl' : l = b+1
            · simpa [hl'] using nonsetting
            · exact h l ⟨hl.1,by omega⟩
        rcases nonsetting with h | h <;> by_cases hj : j = b+1
        all_goals subst_vars
        all_goals simp only [prefixContributors,Finset.mem_filter,Finset.mem_range,h,later]
        all_goals first | norm_num [Finset.mem_insert, h, hj] | norm_num [Finset.mem_insert, h]
        all_goals omega
      rw [step]
      have fresh : b+1 ∉ prefixContributors q b := by simp [prefixContributors]
      rcases nonsetting with h | h <;>
        simp [h,decodeStep,Finset.card_insert_of_notMem fresh,Nat.odd_add_one,← Nat.not_even_iff_odd]
    · have reset : prefixContributors q (b+1) =
          if q (b+1) = 3 then {b+1} else ∅ := by
        ext j
        by_cases hj : j = b+1
        · subst j
          split_ifs <;> simp_all [prefixContributors, not_or.mp nonsetting]
        · simp only [prefixContributors,Finset.mem_filter,Finset.mem_range]
          split_ifs <;> simp [hj]
          all_goals exact fun lt _ => ⟨b+1,by omega,le_rfl,(not_or.mp nonsetting).1,(not_or.mp nonsetting).2⟩
      have forced : q (b+1) = 1 ∨ q (b+1) = 3 := by
        generalize h : q (b+1) = l at nonsetting ⊢
        fin_cases l <;> simp_all
      rw [reset]
      rcases forced with h | h <;> simp [h,decodeStep]

/-- The concrete decoder on the two readout batches, with input
wires numbered from least significant to most significant. -/
def decodeTranscript {m n : ℕ} (X Y : Fin m → Fin n → Bool) : Fin m → Bool :=
  fun j => decodeBits (fun k => if h : k < m then
    winningQuarter (quarterCounts (X ⟨k,h⟩) (Y ⟨k,h⟩)) else 0) j

set_option maxHeartbeats 800000 in
theorem decodeTranscript_correct {m n : ℕ} (hn : 0 < n) (u : ℕ) (X Y : Fin m → Fin n → Bool)
    (hX : ∀ j : Fin m, X j ∉ bernoulliBad n (readoutBias false (wirePhase u j) (wirePhase_norm u j)))
    (hY : ∀ j : Fin m, Y j ∉ bernoulliBad n (readoutBias true (wirePhase u j) (wirePhase_norm u j))) :
    decodeTranscript X Y = fun j : Fin m => fourierLabelBit u j := by
  funext i
  let quarters (k : ℕ) := if h : k < m then
    winningQuarter (quarterCounts (X ⟨k,h⟩) (Y ⟨k,h⟩)) else 0
  change decodeBits quarters i = _
  have aux (k : ℕ) (hk : k < m) : decodeBits quarters k = fourierLabelBit u k := by
    induction k with
    | zero =>
      have h := decodeStep_of_good_transcripts hn u 0 (X ⟨0,hk⟩) (Y ⟨0,hk⟩)
        (hX ⟨0,hk⟩) (hY ⟨0,hk⟩)
      simpa only [quarters,dite_eq_left hk,decodeBits,ite_true] using h
    | succ k ih =>
      rw [decodeBits,ih (Nat.lt_of_succ_lt hk)]
      have h := decodeStep_of_good_transcripts hn u (k+1) (X ⟨k+1,hk⟩) (Y ⟨k+1,hk⟩)
        (hX ⟨k+1,hk⟩) (hY ⟨k+1,hk⟩)
      simpa only [quarters,dite_eq_left hk,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] using h
  exact aux i i.isLt

/-- With the product marginals of the Born readout, the concrete
full-word decoder meets the masking failure budget. Dependence
between different wires or bases is allowed by the union bound. -/
theorem decodeTranscript_failure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (m n u : ℕ) (budget : 32*(2*m+5) ≤ n)
    (X Y : Fin m → Ω → Fin n → Bool)
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (lawX : ∀ j, Measure.map (X j) μ =
      bernoulliTranscript n (readoutBias false (wirePhase u j) (wirePhase_norm u j)))
    (lawY : ∀ j, Measure.map (Y j) μ =
      bernoulliTranscript n (readoutBias true (wirePhase u j) (wirePhase_norm u j))) :
    μ.real {o | decodeTranscript (fun j => X j o) (fun j => Y j o) ≠ fun j : Fin m => fourierLabelBit u j} ≤
      1/(8*(2 : ℝ)^m) := by
  let bad (j : Fin m) :=
    X j ⁻¹' bernoulliBad n (readoutBias false (wirePhase u j) (wirePhase_norm u j)) ∪
      Y j ⁻¹' bernoulliBad n (readoutBias true (wirePhase u j) (wirePhase_norm u j))
  classical
  have hn : 0 < n := by omega
  have cover : {o | decodeTranscript (fun j => X j o) (fun j => Y j o) ≠ fun j : Fin m => fourierLabelBit u j}
      ⊆ ⋃ j, bad j := by
    intro o ho
    by_contra hb
    have hc (j) : o ∉ bad j := fun hj => hb (Set.mem_iUnion.mpr ⟨j,hj⟩)
    exact ho (decodeTranscript_correct hn u _ _
      (fun j hx => hc j (Or.inl hx)) (fun j hy => hc j (Or.inr hy)))
  have bound (j) : μ.real (bad j) ≤ 1/(8*(2 : ℝ)^(2*m)) :=
    (two_basis_bad_tail μ n _ _ (X j) (Y j) (hX j) (hY j) (lawX j) (lawY j)).trans
      (two_basis_sample_budget (2*m) n budget)
  refine (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  calc
    _ ≤ ∑ _j : Fin m, 1/(8*(2 : ℝ)^(2*m)) := Finset.sum_le_sum fun j _ => bound j
    _ = (m : ℝ)*(1/(8*(2 : ℝ)^(2*m))) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ)^m*(1/(8*(2 : ℝ)^(2*m))) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) (by positivity)
    _ = _ := by
      rw [show 2*m = m+m by omega,pow_add]
      field_simp

/-- Joint distribution of all X and Y batches obtained by taking the
Born weights of the independent Fourier-wire factors. -/
def fourierReadout (m n u : ℕ) : Measure (Fin m × Bool → Fin n → Bool) :=
  Measure.pi fun i => bernoulliTranscript n (readoutBias i.2 (wirePhase u i.1) (wirePhase_norm u i.1))

theorem fourierReadout_born (m n u : ℕ) (w : Fin m × Bool → Fin n → Bool) :
    fourierReadout m n u {w} = ∏ i : Fin m × Bool,
      ENNReal.ofReal (‖∏ a : Fin n, readoutAmplitude i.2 (w i a) (wirePhase u i.1)‖^2) := by
  let μ (i : Fin m × Bool) :=
    bernoulliTranscript n (readoutBias i.2 (wirePhase u i.1) (wirePhase_norm u i.1))
  change Measure.pi μ {w} = _
  have cfg : (Set.univ : Set (Fin m × Bool)).pi (fun i => {w i}) = {w} := by
    ext x
    simp [Set.mem_pi,funext_iff]
  rw [← cfg, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => wire_transcript_born n u i.1 i.2 (w i)

theorem fourierReadout_failure (m n u : ℕ) (budget : 32*(2*m+5) ≤ n) :
    (fourierReadout m n u).real
      {w | decodeTranscript (fun j => w (j,false)) (fun j => w (j,true)) ≠
        fun j : Fin m => fourierLabelBit u j} ≤ 1/(8*(2 : ℝ)^m) := by
  let μ (i : Fin m × Bool) :=
    bernoulliTranscript n (readoutBias i.2 (wirePhase u i.1) (wirePhase_norm u i.1))
  have (i : Fin m × Bool) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  change (Measure.pi μ).real _ ≤ _
  exact decodeTranscript_failure (Measure.pi μ) m n u budget
    (fun j w => w (j,false)) (fun j w => w (j,true))
    (fun j => measurable_pi_apply (j,false)) (fun j => measurable_pi_apply (j,true))
    (fun j => (measurePreserving_eval μ (j,false)).map_eq)
    (fun j => (measurePreserving_eval μ (j,true)).map_eq)

/-- Readout order starts with the period-two Fourier wire. Hence
wire zero is the highest-weight bit of the computational index. -/
def fourierReadoutIndex {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2^(m-1-j.val) else 0

/-- The wire phases multiply to the ordinary Fourier phase on the
computational index in that wiring order. -/
theorem wirePhase_product (m u : ℕ) (x : Fin m → Bool) :
    (∏ j : Fin m, if x j then wirePhase u j else 1) =
      Complex.exp (((2 * Real.pi * (u : ℝ) * (fourierReadoutIndex x : ℝ) / 2^m : ℝ) : ℂ)*Complex.I) := by
  let a (j : Fin m) : ℝ := if x j then wireAngle u j else 0
  have expFactor (j : Fin m) :
      (if x j then wirePhase u j else 1) = Complex.exp ((a j : ℂ)*Complex.I) := by
    cases h : x j <;> simp [h,a,wirePhase]
  have angle (j : Fin m) :
      a j = (2 * Real.pi * (u : ℝ) / 2^m) * (if x j then (2 : ℝ)^(m-1-j.val) else 0) := by
    by_cases h : x j = true
    · simp only [a,h,ite_true,wireAngle]
      have eq : m = (j.val+1)+(m-1-j.val) := by have := j.isLt; omega
      have d : (2 : ℝ)^m = 2^(j.val+1)*2^(m-1-j.val) := by rw [← pow_add]; congr 1
      rw [d]
      field_simp
    · simp [a,h]
  calc
    _ = ∏ j : Fin m, Complex.exp ((a j : ℂ)*Complex.I) := Finset.prod_congr rfl fun j _ => expFactor j
    _ = Complex.exp (∑ j : Fin m, (a j : ℂ)*Complex.I) := (Complex.exp_sum _ _).symm
    _ = _ := by
      rw [← Finset.sum_mul,← Complex.ofReal_sum]
      have angleSum :
          ∑ j : Fin m, a j =
            (2 * Real.pi * (u : ℝ) / 2^m) *
              ∑ j : Fin m, if x j then (2 : ℝ)^(m-1-j.val) else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => angle j
      rw [angleSum]
      congr 2
      simp only [fourierReadoutIndex,Nat.cast_sum,apply_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
      ring_nf

end

end DepthReduction.Exact.CatalyticQFT
