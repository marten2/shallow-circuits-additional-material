module

public import DepthReduction.Exact.CatalyticQFT
public import DepthReduction.Exact.CatalyticQFTEstimator
public import DepthReduction.Exact.CatalyticQFTEstimator
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

/-- Symmetry under the exponents congruent to one modulo four forces
the real part of an integer polynomial in the root to be integral.
The proof averages the monomials directly. -/
theorem invariant_evaluation_int_re (q : ℕ) (ζ : ℂ)
    (hq : 0 < q) (root : IsPrimitiveRoot ζ (4*q)) (fourth : ζ^q = Complex.I)
    (d : ℕ) (c : Fin d → ℤ)
    (invariant : ∀ j ∈ Finset.range q,
      (∑ k : Fin d, (c k : ℂ) * (ζ^(1+4*j))^(k : ℕ)) =
        ∑ k : Fin d, (c k : ℂ) * ζ^(k : ℕ)) :
    ∃ a : ℤ, (∑ k : Fin d, (c k : ℂ) * ζ^(k : ℕ)).re = a := by
  have intPower (e : ℕ) : ∃ a b : ℤ, (Complex.I ^ e).re = a ∧ (Complex.I ^ e).im = b := by
    induction e with
    | zero => exact ⟨1,0,by simp,by simp⟩
    | succ e ih =>
      obtain ⟨a,b,ha,hb⟩ := ih
      exact ⟨-b,a,by simp [pow_succ,Complex.mul_re,hb],by simp [pow_succ,Complex.mul_im,ha]⟩
  have monomial (k : ℕ) : ∃ a : ℤ,
      (∑ j ∈ Finset.range q, ζ ^ ((1+4*j)*k)).re = (q : ℝ) * a := by
    have split :
        (∑ j ∈ Finset.range q, ζ ^ ((1+4*j)*k)) =
          ζ^k * ∑ j ∈ Finset.range q, (ζ^(4*k))^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [split]
    by_cases h : q ∣ k
    · obtain ⟨e,rfl⟩ := h
      rw [pow_mul,fourth]
      have one : ζ^(4*(q*e)) = 1 := by
        rw [show 4*(q*e) = (4*q)*e by ring,pow_mul,root.pow_eq_one,one_pow]
      obtain ⟨a,b,ha,_⟩ := intPower e
      refine ⟨a,?_⟩
      rw [one]
      simp [Complex.mul_re,ha,mul_comm]
    · have ne : ζ^(4*k) ≠ 1 := by
        intro he
        exact h ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)) ((root.pow_eq_one_iff_dvd _).mp he))
      have one : (ζ^(4*k))^q = 1 := by
        rw [← pow_mul,show 4*k*q = (4*q)*k by ring,pow_mul,root.pow_eq_one,one_pow]
      have zero : ∑ j ∈ Finset.range q, (ζ^(4*k))^j = 0 := by
        have hprod := geom_sum_mul (ζ^(4*k)) q
        rw [one,sub_self] at hprod
        exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr ne)
      exact ⟨0,by simp [zero]⟩
  choose a ha using fun k : Fin d => monomial (k : ℕ)
  refine ⟨∑ k, c k * a k,?_⟩
  have avg :
      (q : ℂ) * (∑ k : Fin d, (c k : ℂ) * ζ^(k : ℕ)) =
        ∑ k : Fin d, (c k : ℂ) * ∑ j ∈ Finset.range q, ζ ^ ((1+4*j)*(k : ℕ)) := by
    calc
      _ = ∑ j ∈ Finset.range q, ∑ k : Fin d, (c k : ℂ) * (ζ^(1+4*j))^(k : ℕ) := by
        rw [Finset.sum_congr rfl invariant]
        simp [nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum,pow_mul]
  have re := congrArg Complex.re avg
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.re_sum,Complex.intCast_re,Complex.intCast_im,ha] at re
  push_cast
  apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
  calc
    _ = ∑ k : Fin d, (c k : ℝ) * ((q : ℝ) * a k) := by
      simpa only [Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
        zero_mul,sub_zero] using re
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Polynomial form of the averaging lemma, using the degree as the
finite monomial cutoff. -/
theorem invariant_polynomial_int_re (q : ℕ) (ζ : ℂ)
    (hq : 0 < q) (root : IsPrimitiveRoot ζ (4*q)) (fourth : ζ^q = Complex.I)
    (A : Polynomial ℤ)
    (invariant : ∀ j ∈ Finset.range q,
      A.eval₂ (Int.castRingHom ℂ) (ζ^(1+4*j)) = A.eval₂ (Int.castRingHom ℂ) ζ) :
    ∃ a : ℤ, (A.eval₂ (Int.castRingHom ℂ) ζ).re = a := by
  have eval (z : ℂ) :
      A.eval₂ (Int.castRingHom ℂ) z =
        ∑ k : Fin (A.natDegree+1), (A.coeff k : ℂ)*z^(k : ℕ) := by
    rw [Polynomial.eval₂_eq_sum_range]
    exact (Fin.sum_univ_eq_sum_range (fun i => (A.coeff i : ℂ)*z^i) _).symm
  rw [eval]
  apply invariant_evaluation_int_re q ζ hq root fourth
  intro j hj
  rw [← eval,← eval]
  exact invariant j hj

/-- Two polynomial evaluations related by a unit on the true-label
index agree on the accepted masked sum. The decoder's output index is
held fixed throughout the reindexing. -/
theorem masked_polynomial_eval_covariant {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    (P : R → R → Polynomial ℤ) (x y : ℂ) (r : Rˣ)
    (covariant : ∀ a b, (P a b).eval₂ (Int.castRingHom ℂ) y =
      (P ((r : R)*a) b).eval₂ (Int.castRingHom ℂ) x) :
    (∑ z : R, maskedWeight P z).eval₂ (Int.castRingHom ℂ) y =
      (∑ z : R, maskedWeight P z).eval₂ (Int.castRingHom ℂ) x := by
  change Polynomial.eval₂RingHom (Int.castRingHom ℂ) y (∑ z : R, maskedWeight P z) =
    Polynomial.eval₂RingHom (Int.castRingHom ℂ) x (∑ z : R, maskedWeight P z)
  simp only [maskedWeight,map_sum,map_mul]
  change (∑ z : R, ∑ a : Rˣ, ∑ b : Rˣ,
    (P (a : R) (b : R)).eval₂ (Int.castRingHom ℂ) y *
      (P ((a : R)*z) ((b : R)*z)).eval₂ (Int.castRingHom ℂ) y) = _
  apply Finset.sum_congr rfl
  intro z _
  simp only [covariant]
  have step (a : Rˣ) : Equiv.mulLeft r a = r*a := rfl
  simpa only [step,Units.val_mul,mul_assoc,Polynomial.coe_eval₂RingHom] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun a : Rˣ =>
      ∑ b : Rˣ, (P (a : R) (b : R)).eval₂ (Int.castRingHom ℂ) x *
        (P ((a : R)*z) ((b : R)*z)).eval₂ (Int.castRingHom ℂ) x)

/-- Four times one Born weight, with both powers taken in the cyclic
group and the Y factor represented by the inverse fourth root. -/
noncomputable def readoutPolynomial (q : ℕ) (e : ZMod (4*q)) (y plus : Bool) : Polynomial ℤ :=
  2 + Polynomial.C (if plus then 1 else -1) *
    (if y then Polynomial.X^(3*q) * (Polynomial.X^e.val - Polynomial.X^(-e).val)
     else Polynomial.X^e.val + Polynomial.X^(-e).val)

/-- Sum only transcripts accepted by the fixed decoder. Every factor
of the product represents four times its single-wire probability. -/
noncomputable def estimatorPolynomial {I : Type} [Fintype I] (q : ℕ)
    (scale : I → ZMod (4*q)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*q)) (a b : ZMod (4*q)) : Polynomial ℤ := by
  classical
  exact ∑ w : I → Bool, if decode w = b then
    ∏ j : I, readoutPolynomial q (scale j*a) (basis j) (w j) else 0

private theorem root_pow_mod {N : ℕ} {ζ : ℂ} (h : ζ^N = 1) (k : ℕ) :
    ζ^(k%N) = ζ^k := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem root_pow_val_mul {N : ℕ} {ζ : ℂ} (h : ζ^N = 1) (r : ℕ) (e : ZMod N) :
    (ζ^r)^e.val = ζ^((r : ZMod N)*e).val := by
  rw [ZMod.val_mul,ZMod.val_natCast,root_pow_mod h,pow_mul,root_pow_mod h]

/-- At `ζ^(1+4j)` the (1/i) factor stays fixed, and each true
phase exponent is multiplied by `1+4j`. -/
theorem readoutPolynomial_covariant (q j : ℕ) (ζ : ℂ) (root : ζ^(4*q) = 1)
    (e : ZMod (4*q)) (y plus : Bool) :
    (readoutPolynomial q e y plus).eval₂ (Int.castRingHom ℂ) (ζ^(1+4*j)) =
      (readoutPolynomial q ((1+4*(j : ZMod (4*q)))*e) y plus).eval₂ (Int.castRingHom ℂ) ζ := by
  have powFix : (ζ^(1+4*j))^(3*q) = ζ^(3*q) := by
    rw [← pow_mul,show (1+4*j)*(3*q) = 3*q + 4*q*(3*j) by ring,
      pow_add,show ζ^(4*q*(3*j)) = (ζ^(4*q))^(3*j) from pow_mul ..,root,one_pow,mul_one]
  have pos := root_pow_val_mul root (1+4*j) e
  have neg := root_pow_val_mul root (1+4*j) (-e)
  push_cast at pos neg
  rw [mul_neg] at neg
  cases y <;> cases plus <;>
    simp [readoutPolynomial,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow,pos,neg,powFix]

theorem estimatorPolynomial_covariant {I : Type} [Fintype I] (q j : ℕ)
    (ζ : ℂ) (root : ζ^(4*q) = 1)
    (scale : I → ZMod (4*q)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*q)) (a b : ZMod (4*q)) :
    (estimatorPolynomial q scale basis decode a b).eval₂ (Int.castRingHom ℂ) (ζ^(1+4*j)) =
      (estimatorPolynomial q scale basis decode ((1+4*(j : ZMod (4*q)))*a) b).eval₂ (Int.castRingHom ℂ) ζ := by
  classical
  simp only [estimatorPolynomial,← Polynomial.coe_eval₂RingHom,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs
  · rw [map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.coe_eval₂RingHom,readoutPolynomial_covariant q j _ root]
    congr 2
    ring
  · simp

/-- The mask average of the accepted integer transcript polynomials has
integral real part, for the power-of-two modulus `4 * 2^k`. -/
theorem maskedEstimatorPolynomial_integral {I : Type} [Fintype I] (k : ℕ) (ζ : ℂ)
    (root : IsPrimitiveRoot ζ (4*2^k)) (fourth : ζ^(2^k) = Complex.I)
    (scale : I → ZMod (4*2^k)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*2^k)) :
    ∃ a : ℤ,
      ((∑ z : ZMod (4*2^k), maskedWeight (estimatorPolynomial (2^k) scale basis decode) z).eval₂
        (Int.castRingHom ℂ) ζ).re = a := by
  let q := 2^k
  have hn : 0 < 4*q := by dsimp [q]; positivity
  let : NeZero (4*q) := ⟨hn.ne'⟩
  apply invariant_polynomial_int_re q ζ (by dsimp [q]; positivity) root fourth
  intro j _
  have odd : Odd (1+4*j) := ⟨2*j,by omega⟩
  have coprime : Nat.Coprime (1+4*j) (4*q) := by
    have e : 4*q = 2^(k+2) := by dsimp [q]; rw [pow_add]; norm_num; ring
    rw [e,Nat.coprime_pow_right_iff (by omega : 0 < k+2)]
    exact odd.coprime_two_right
  let r := ZMod.unitOfCoprime (1+4*j) coprime
  apply masked_polynomial_eval_covariant _ _ _ r
  intro a b
  rw [ZMod.coe_unitOfCoprime]
  push_cast
  exact estimatorPolynomial_covariant q j ζ root.pow_eq_one scale basis decode a b

/-- The canonical Fourier root has the required order, and its quarter
power is the imaginary unit. -/
theorem fourierRoot_spec (q : ℕ) (hq : 0 < q) :
    let ζ := Complex.exp (2*Real.pi*Complex.I/(4*q : ℕ))
    IsPrimitiveRoot ζ (4*q) ∧ ζ^q = Complex.I := by
  dsimp only
  constructor
  · exact Complex.isPrimitiveRoot_exp _ (by positivity)
  · rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 1
    congr 1
    push_cast
    field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']
    ring

/-- Evaluation of the integer readout polynomial is four times the
real Born weight. In particular neither component of the phase is
assumed rational. -/
theorem readoutPolynomial_eval (q : ℕ) [NeZero (4*q)] (ζ : ℂ)
    (root : ζ^(4*q) = 1) (fourth : ζ^q = Complex.I) (normRoot : ‖ζ‖ = 1)
    (e : ZMod (4*q)) (y plus : Bool) :
    (readoutPolynomial q e y plus).eval₂ (Int.castRingHom ℂ) ζ =
      (4 * readoutProbability y plus (ζ^e.val) : ℝ) := by
  let z := ζ^e.val
  have hz : ‖z‖ = 1 := by simp [z,normRoot]
  have zne : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have pair : z * ζ^(-e).val = 1 := by
    rw [show z = ζ^e.val from rfl,← pow_add,← root_pow_mod root (e.val+(-e).val),
      ← ZMod.val_add,add_neg_cancel,ZMod.val_zero,pow_zero]
  have conjugate : ζ^(-e).val = (starRingEnd ℂ) z := by
    apply mul_left_cancel₀ zne
    rw [pair,Complex.mul_conj',hz]
    norm_num
  have inverseI : ζ^(3*q) = -Complex.I := by
    rw [show 3*q = q*3 by omega,pow_mul,fourth]
    rw [show (3 : ℕ) = 2+1 by decide,pow_add,Complex.I_sq,pow_one]
    simp
  rw [readoutProbability_formula _ _ _ hz]
  change (readoutPolynomial q e y plus).eval₂ _ ζ =
    ((4 * ((1+(if plus then 1 else -1)*(if y then z.im else z.re))/2) : ℝ) : ℂ)
  have he : ζ^e.val = z := rfl
  apply Complex.ext <;> cases y <;> cases plus <;>
    simp [readoutPolynomial,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow,he,conjugate,inverseI,Complex.mul_re,Complex.mul_im] <;> ring

/-- Acceptance weight of the fixed decoder in the product Born law. -/
noncomputable def estimatorWeight {I : Type} [Fintype I] (q : ℕ) (ζ : ℂ)
    (scale : I → ZMod (4*q)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*q)) (a b : ZMod (4*q)) : ℝ := by
  classical
  exact ∑ w : I → Bool, if decode w = b then
    ∏ j : I, readoutProbability (basis j) (w j) (ζ^(scale j*a).val) else 0

theorem estimatorPolynomial_eval {I : Type} [Fintype I] (q : ℕ) [NeZero (4*q)] (ζ : ℂ)
    (root : ζ^(4*q) = 1) (fourth : ζ^q = Complex.I) (normRoot : ‖ζ‖ = 1)
    (scale : I → ZMod (4*q)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*q)) (a b : ZMod (4*q)) :
    (estimatorPolynomial q scale basis decode a b).eval₂ (Int.castRingHom ℂ) ζ =
      ((4 : ℝ)^(Fintype.card I) * estimatorWeight q ζ scale basis decode a b : ℝ) := by
  classical
  simp only [estimatorPolynomial,estimatorWeight,← Polynomial.coe_eval₂RingHom,map_sum,
    Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs
  · rw [map_prod]
    simp only [Polynomial.coe_eval₂RingHom,readoutPolynomial_eval q ζ root fourth normRoot,← Complex.ofReal_prod]
    congr 1
    rw [Finset.prod_mul_distrib]
    simp
  · simp

/-- The two masked estimators have an exact common dyadic coefficient.
For `n = k+2` and `h = card I` the denominator exponent is
`4*h + 2*n - 1`. The polynomial is averaged only after masking. -/
theorem maskedEstimatorWeight_dyadic {I : Type} [Fintype I] (k : ℕ) (ζ : ℂ)
    (root : IsPrimitiveRoot ζ (4*2^k)) (fourth : ζ^(2^k) = Complex.I) (normRoot : ‖ζ‖ = 1)
    (scale : I → ZMod (4*2^k)) (basis : I → Bool)
    (decode : (I → Bool) → ZMod (4*2^k)) :
    let R := ZMod (4*2^k)
    let W := estimatorWeight (2^k) ζ scale basis decode
    let p := (∑ z : R, maskedWeight W z) / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))
    ∃ a : ℤ, p = (a : ℝ) / (2 : ℝ)^(4*Fintype.card I+2*(k+2)-1) := by
  dsimp only
  let q := 2^k
  let N := 4*q
  let R := ZMod N
  have hn : 0 < N := by dsimp [N,q]; positivity
  let : NeZero N := ⟨hn.ne'⟩
  let W := estimatorWeight q ζ scale basis decode
  let s := ∑ z : R, maskedWeight W z
  let H := Fintype.card I
  let f := Polynomial.eval₂RingHom (Int.castRingHom ℂ) ζ
  have ev (a b : R) :
      f (estimatorPolynomial q scale basis decode a b) = ((4 : ℝ)^H * W a b : ℝ) :=
    estimatorPolynomial_eval q ζ root.pow_eq_one fourth normRoot scale basis decode a b
  have evaluation : f (∑ z : R, maskedWeight (estimatorPolynomial q scale basis decode) z) =
      (((4 : ℝ)^H)^2*s : ℝ) := by
    simp only [maskedWeight,map_sum,map_mul,ev,s,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  obtain ⟨a,ha⟩ := maskedEstimatorPolynomial_integral k ζ root fourth scale basis decode
  change (f (∑ z : R, maskedWeight (estimatorPolynomial q scale basis decode) z)).re = _ at ha
  rw [evaluation,Complex.ofReal_re] at ha
  have Npow : N = 2^(k+2) := by
    dsimp [N,q]
    rw [pow_add]
    norm_num
    ring
  have card : Fintype.card R = 2^(k+2) := (ZMod.card N).trans Npow
  have units : Fintype.card Rˣ = 2^(k+1) := by
    change Fintype.card (ZMod N)ˣ = _
    rw [ZMod.card_units_eq_totient,Npow,show k+2 = (k+1)+1 by omega,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  refine ⟨a,?_⟩
  change s / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ)) = _
  rw [card,units]
  push_cast
  have powEq : (2 : ℝ)^(4*H+2*(k+2)-1) = ((4 : ℝ)^H)^2 * ((2 : ℝ)^(k+2)*(2 : ℝ)^(k+1)) := by
    rw [show 4*H+2*(k+2)-1 = 2*H*2+((k+2)+(k+1)) by omega,pow_add,pow_add,pow_mul,pow_mul]
    norm_num
  change s / ((2 : ℝ)^(k+2)*(2 : ℝ)^(k+1)) =
    (a : ℝ)/(2 : ℝ)^(4*H+2*(k+2)-1)
  rw [powEq,← ha]
  field_simp

/-- The canonical phase for a modulus of size `2^m`. -/
noncomputable def labelRoot (m : ℕ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I/(2^m : ℕ))

/-- The exponent used by the integer polynomial is the actual Fourier
phase of the corresponding bit. -/
theorem labelRoot_wirePhase (k : ℕ) (u : ZMod (4*2^k)) (j : Fin (k+2)) :
    labelRoot (k+2) ^ (((2^(k+1-j.val) : ℕ) : ZMod (4*2^k))*u).val =
      wirePhase u.val j.val := by
  let q := 2^k
  let ζ := labelRoot (k+2)
  have size : 2^(k+2) = 4*q := by dsimp [q]; rw [pow_add]; norm_num; ring
  have root : ζ^(4*q) = 1 := by
    have h := (fourierRoot_spec q (by dsimp [q]; positivity)).1.pow_eq_one
    dsimp [ζ,labelRoot]
    rwa [size]
  change ζ ^ (((2^(k+1-j.val) : ℕ) : ZMod (4*q))*u).val = _
  rw [← root_pow_val_mul root,← pow_mul]
  dsimp [ζ,labelRoot,wirePhase,wireAngle]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have div : k+2 = (j.val+1)+(k+1-j.val) := by have := j.isLt; omega
  have d : (2 : ℝ)^(k+2) = 2^(j.val+1)*2^(k+1-j.val) := by rw [← pow_add]; congr 1
  have dc : (2 : ℂ)^(k+2) = 2^(j.val+1)*2^(k+1-j.val) := by exact_mod_cast d
  rw [dc]
  field_simp

end DepthReduction.Exact.CatalyticQFT
