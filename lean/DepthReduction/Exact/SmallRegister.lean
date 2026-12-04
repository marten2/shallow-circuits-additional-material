module

public import DepthReduction.Exact.SharpenedApprox
public import DepthReduction.Manuscript.SynthesisWidth
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # Parametric small-register synthesis and its eighth-root symmetry -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister

open Circuit Manuscript ObliviousAA
open scoped BigOperators

noncomputable section

/-- The gate syntax required of a supplied controlled-unitary synthesis
certificate. Every nonnative local unitary is single-qubit. -/
def SynthesisGate {W : Type} [DecidableEq W] : CGate W → Prop
  | .local k _ _ => k = 1
  | _ => True

/-- Slice a ket on the control bit and apply the requested unitary
only to its one branch, without reading or measuring the control. -/
def controlled {m : ℕ} (U : LocalUnitary m) (ψ : Ket (Fin m ⊕ Unit)) :
    Ket (Fin m ⊕ Unit) :=
  fun x =>
    if x (.inr ()) then
      U (WithLp.toLp 2 (fun y => ψ (Sum.elim y fun _ => true))) (x ∘ Sum.inl)
    else ψ x

/-- The controlled-unitary instance of NSY v2, Corollary 7.2, stated
as an explicit hypothesis on the returned circuit. Width counts all
wires, gate count counts occurrences, and depth counts disjoint clocks.
The equality specifies absolute phase and clean workspace on all kets. -/
structure NSYControlled where
  depthCap : ℕ
  widthConstant : ℕ
  widthExponent : ℕ
  gateConstant : ℕ
  gateExponent : ℕ
  synthesize : ∀ (m : ℕ) (U : LocalUnitary m),
    ∃ (A : Paper.Composition.Register) (p : CProgram ((Fin m ⊕ Unit) ⊕ A.Wire)),
      LocalParallel.Gatewise SynthesisGate p ∧
      cdepth p ≤ depthCap ∧
      Fintype.card ((Fin m ⊕ Unit) ⊕ A.Wire) ≤ widthConstant*(2^m+2)^widthExponent ∧
      LocalParallel.cgateCount p ≤ gateConstant*(2^m+2)^gateExponent ∧
      ∀ ψ, crun p (cleanInput ψ) = cleanInput (controlled U ψ)

/-- Compile the generalized controls in the supplied NSY circuit
exactly. The output alphabet is native gates and single-qubit phase
rotations. Both fresh work registers are included in the width bound. -/
theorem normalize_nsy (nsy : NSYControlled) :
    ∃ C E : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      ∃ (A : Paper.Composition.Register) (B : ℕ)
        (q : CProgram (((Fin m ⊕ Unit) ⊕ A.Wire) ⊕ Fin B)) (z : ℂ),
        NativePhase q ∧ ‖z‖ = 1 ∧ cdepth q ≤ GeneralizedParallel.generalizedDepth*nsy.depthCap ∧
        (∀ ψ : Ket (Fin m ⊕ Unit),
          crun q (cleanInput (A := Fin B) (cleanInput (A := A.Wire) ψ)) =
            z • cleanInput (A := Fin B) (cleanInput (A := A.Wire) (controlled U ψ))) ∧
        let n := nsy.widthConstant*(2^m+2)^nsy.widthExponent
        Fintype.card (((Fin m ⊕ Unit) ⊕ A.Wire) ⊕ Fin B) ≤ n+n*(C*(n+4)^E) := by
  obtain ⟨C,E,H⟩ := GeneralizedCollapse.compile_generalized_uniform
  refine ⟨C,E,fun m U => ?_⟩
  obtain ⟨A,p,ok,d,w,_,act⟩ := nsy.synthesize m U
  have admissible : GeneralizedParallel.Generalized p := by
    intro l hl g hg
    have h := ok l hl g hg
    cases g with
    | «local» k f u =>
      change k = 1 at h
      subst k
      change 1 ≤ 2
      decide
    | _ => trivial
  obtain ⟨q,qo,⟨z,hz,eq⟩,qd⟩ := H p admissible
  refine ⟨A,_,q,z,qo,hz,qd.trans (Nat.mul_le_mul_left _ d),?_,?_⟩
  · intro ψ
    rw [eq,act]
  · rw [Fintype.card_sum,Fintype.card_fin]
    gcongr

/-- Solovay–Kitaev input for the one-qubit corollary. Gate count is a
polynomial in the requested precision in bits. -/
structure SolovayKitaevOne where
  scale : ℕ
  exponent : ℕ
  approximate : ∀ (U : LocalUnitary 1) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (p : Program (Fin 1)) (z : ℂ), ‖z‖ = 1 ∧
      FanoutExpansion.OrdinaryProgram p ∧
      (p.map fun l => l.gates.length).sum ≤ scale*(synthesisPrecision ε+1)^exponent ∧
      ‖(nativeIsometry p).toContinuousLinearMap -
        z • U.toLinearIsometry.toContinuousLinearMap‖ ≤ ε

/-- At inverse-polynomial global precision and polynomially many sites,
independently compressing each bounded-synthesis module has polynomial
width in the Hilbert-space dimension parameter. -/
theorem per_module_width (vas : VasconcelosBounded) (N sites a b : ℕ) (ε : ℝ)
    (hp : 0 < ε) (inv : ε⁻¹ ≤ ((N : ℝ)+2)^a)
    (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let K := 2*(a+b+1)+2
    vas.moduleWidth (synthesisTolerance sites ε) ≤
      Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
        (N+2)^(16+(Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K) := by
  apply vas.moduleWidth_polynomial
  apply synthesisPrecision_log_bound N (a+b+1)
  · exact div_pos hp (by positivity)
  · exact synthesisTolerance_inv_bound N sites a b hp inv count

/-- Compile a single bounded synthesizer at the allocated site tolerance.
The width is polynomial even after the constant-depth compression. -/
theorem compile_bounded_site (vas : VasconcelosBounded) (U : LocalUnitary 1)
    (N sites a b : ℕ) (ε : ℝ) (hp : 0 < ε) (hs : ε < 1)
    (inv : ε⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let K := 2*(a+b+1)+2
    ∃ (R : Paper.Composition.Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p U.toLinearIsometry.toContinuousLinearMap (synthesisTolerance sites ε) ∧
      depth p ≤ depthBound ∧ Fintype.card R.Wire ≤
        Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K) := by
  obtain ⟨pos,lt,_⟩ := synthesisTolerance_bounds sites hp hs
  obtain ⟨R,p,approx,depth,width⟩ := vas.compile_single_clean U _ pos lt
  exact ⟨R,p,approx,depth,width.trans (per_module_width vas N sites a b ε hp inv count)⟩

abbrev K8 := CyclotomicField 8 ℚ

instance k8Cyclotomic : IsCyclotomicExtension {8} ℚ K8 := by
  letI : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 8 ℚ

def ζ : K8 := IsCyclotomicExtension.zeta 8 ℚ K8

theorem primitive_ζ : IsPrimitiveRoot ζ 8 :=
  IsCyclotomicExtension.zeta_spec 8 ℚ K8

def galPowers : Gal(K8/ℚ) ≃* (ZMod 8)ˣ :=
  IsCyclotomicExtension.autEquivPow K8 (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))

def unitFive : (ZMod 8)ˣ := ⟨5,5,by decide,by decide⟩

/-- The eighth-root involution is the automorphism of exponent five. -/
def sigma : K8 ≃ₐ[ℚ] K8 := galPowers.symm unitFive

theorem sigma_zeta : sigma ζ = -ζ := by
  have act : sigma ζ = ζ^5 := by
    exact IsCyclotomicExtension.autEquivPow_symm_apply_zeta K8
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8)) unitFive
  have fourth : ζ^4 = -1 := by
    have eight : (ζ^4)^2 = 1 := by rw [← pow_mul]; exact primitive_ζ.pow_eq_one
    have h : (ζ^4-1)*(ζ^4+1) = 0 := by linear_combination eight
    rcases mul_eq_zero.mp h with h | h
    · exact False.elim ((by decide : ¬ 8 ∣ 4)
        ((primitive_ζ.pow_eq_one_iff_dvd 4).mp (sub_eq_zero.mp h)))
    · exact eq_neg_of_add_eq_zero_left h
  rw [act,pow_succ,fourth,neg_one_mul]

theorem sigma_involutive : Function.Involutive sigma := by
  intro x
  have h : sigma * sigma = (1 : Gal(K8/ℚ)) := by
    apply galPowers.injective
    simp only [map_mul,map_one,sigma,MulEquiv.apply_symm_apply]
    decide
  exact congrArg (fun f : Gal(K8/ℚ) => f x) h

/-- In particular, sigma commutes with complex conjugation represented
as a cyclotomic automorphism of this field. -/
theorem sigma_commutes (τ : Gal(K8/ℚ)) : Commute sigma τ := by
  apply galPowers.injective
  simp only [map_mul]
  exact mul_comm _ _

theorem sigma_zeta_sq : sigma (ζ^2) = ζ^2 := by rw [map_pow,sigma_zeta,neg_sq]

def zeroBias : K8 := (2+(ζ+ζ⁻¹))/4

theorem sigma_zeroBias : sigma zeroBias = 1-zeroBias := by
  simp [zeroBias,map_div₀,sigma_zeta,map_inv₀,map_ofNat]
  ring

/-- Independent coin weight for a fixed transcript, with `q` the
probability of zero. This polynomial also makes sense in the field. -/
def coinWeight {F : Type} [CommRing F] {t : ℕ} (q : F) (w : Fin t → Bool) : F :=
  ∏ i, if w i = false then q else 1-q

def zeroCount {t : ℕ} (w : Fin t → Bool) : ℕ :=
  (Finset.univ.filter fun i => w i = false).card

/-- Weight of the selector's zero-majority branch. -/
def majorityWeight {F : Type} [CommRing F] (t : ℕ) (q : F) : F :=
  ∑ w : Fin t → Bool, if t < 2*zeroCount w then coinWeight q w else 0

def flipWord (t : ℕ) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv w := funext fun i => by simp
  right_inv w := funext fun i => by simp

theorem zeroCount_flip {t : ℕ} (w : Fin t → Bool) :
    zeroCount (flipWord t w) + zeroCount w = t := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t))) (fun i => w i = false)
  rw [add_comm]
  simpa [zeroCount,flipWord] using h

theorem coinWeight_flip {F : Type} [CommRing F] {t : ℕ} (q : F) (w : Fin t → Bool) :
    coinWeight (1-q) (flipWord t w) = coinWeight q w := by
  unfold coinWeight
  apply Finset.prod_congr rfl
  intro i _
  cases h : w i <;> simp [flipWord,h]

theorem coinWeight_total {F : Type} [CommRing F] (t : ℕ) (q : F) :
    (∑ w : Fin t → Bool, coinWeight q w) = 1 := by
  unfold coinWeight
  rw [← Fintype.prod_sum (fun (_ : Fin t) (b : Bool) => if b = false then q else 1-q)]
  simp [Fintype.sum_bool]

/-- On an odd number of coins, the bias-reversed majority probability
is exactly the complement of the original probability. -/
theorem majorityWeight_flip {F : Type} [CommRing F] (t : ℕ) (odd : Odd t) (q : F) :
    majorityWeight t (1-q) = 1-majorityWeight t q := by
  apply eq_sub_of_add_eq
  unfold majorityWeight
  rw [← Equiv.sum_comp (flipWord t) (fun w => if t < 2*zeroCount w then coinWeight (1-q) w else 0),
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ w : Fin t → Bool, coinWeight q w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [coinWeight_flip]
      have count := zeroCount_flip w
      obtain ⟨k,hk⟩ := odd
      by_cases h : t < 2*zeroCount w
      · have no : ¬ t < 2*zeroCount (flipWord t w) := by omega
        simp [h,no]
      · have yes : t < 2*zeroCount (flipWord t w) := by omega
        simp [h,yes]
    _ = _ := coinWeight_total t q

theorem sigma_majorityWeight (t : ℕ) (odd : Odd t) :
    sigma (majorityWeight t zeroBias) = 1-majorityWeight t zeroBias := by
  rw [← majorityWeight_flip t odd zeroBias]
  unfold majorityWeight coinWeight
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with h
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hw : w i = false <;> simp [hw,sigma_zeroBias]
  · simp


/-- Hadamard–T–Hadamard on a zero coin, stated in the native slot model. -/
theorem hth_coin (b : Bool) :
    Slots.H (fun x => (if x then eighthRoot else 1) *
      Slots.H (fun y => if y then 0 else 1) x) b =
      (1+Slots.phase b*eighthRoot)/2 := by
  cases b
  · simp [Slots.H,Slots.phase]
    linear_combination (1+eighthRoot)*Slots.scale_sq
  · simp [Slots.H,Slots.phase]
    linear_combination (1-eighthRoot)*Slots.scale_sq

/-- The probability of the physical zero coin. -/
def realZeroBias : ℝ := (2+Real.sqrt 2)/4

theorem hth_coin_zero_probability :
    Complex.normSq ((1+eighthRoot)/2) = realZeroBias := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [Complex.normSq_apply,Circuit.eighthRoot,Slots.scale,realZeroBias,div_eq_mul_inv,
    Complex.mul_re,Complex.mul_im]
  nlinarith

theorem coinWeight_pow {F : Type} [CommRing F] {t : ℕ} (q : F) (w : Fin t → Bool) :
    coinWeight q w = q^(zeroCount w)*(1-q)^(t-zeroCount w) := by
  have compl : (Finset.univ.filter fun i => ¬ w i = false).card = t-zeroCount w := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (fun i => w i = false)
    rw [Finset.card_univ,Fintype.card_fin] at this
    unfold zeroCount
    omega
  unfold coinWeight
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,compl]
  rfl

/-- A direct exponential tail bound at the HTH coin bias. The
constant bound uses `q*(1-q) = 1/8`; no external concentration result
is required for this selector. -/
theorem hth_majority_tail (k : ℕ) :
    1-majorityWeight (2*k+1) realZeroBias ≤ (1/2 : ℝ)^k := by
  let q := realZeroBias
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nonneg := Real.sqrt_nonneg (2 : ℝ)
  have qmin : (1/2 : ℝ) ≤ q := by dsimp [q,realZeroBias]; linarith
  have qmax : q ≤ 1 := by dsimp [q,realZeroBias]; nlinarith
  have qp : 0 ≤ q := by linarith
  have cp : 0 ≤ 1-q := by linarith
  have pair : (1-q)*q = 1/8 := by dsimp [q,realZeroBias]; nlinarith
  rw [← majorityWeight_flip _ (show Odd (2*k+1) from ⟨k,by ring⟩) realZeroBias]
  change majorityWeight (2*k+1) (1-q) ≤ _
  unfold majorityWeight
  have bound : ∀ w : Fin (2*k+1) → Bool,
      (if 2*k+1 < 2*zeroCount w then coinWeight (1-q) w else 0) ≤
        (1/8 : ℝ)^k*(1-q) := by
    intro w
    split_ifs with h
    · let j := zeroCount w
      let extra := j-(k+1)
      have jk : j = k+1+extra := by dsimp [extra,j]; omega
      have jt : j ≤ 2*k+1 := (Finset.card_filter_le _ _).trans_eq (by simp)
      have comp : extra+(2*k+1-j) = k := by omega
      rw [coinWeight_pow]
      change (1-q)^j*(1-(1-q))^(2*k+1-j) ≤ _
      rw [sub_sub_cancel,jk,pow_add]
      rw [← jk]
      calc
        _ ≤ ((1-q)^(k+1)*q^extra)*q^(2*k+1-j) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg qp _)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg cp _)
          exact pow_le_pow_left₀ cp (by linarith) _
        _ = _ := by
          rw [mul_assoc,← pow_add,comp,pow_succ]
          calc
            _ = ((1-q)*q)^k*(1-q) := by rw [mul_pow]; ring
            _ = _ := by rw [pair]
    · positivity
  calc
    _ ≤ ∑ _w : Fin (2*k+1) → Bool, (1/8 : ℝ)^k*(1-q) :=
      Finset.sum_le_sum (fun w _ => bound w)
    _ = (2 : ℝ)^(2*k+1)*((1/8 : ℝ)^k*(1-q)) := by
      simp [Fintype.card_fun,nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_succ,pow_mul]
      have h : 2*(1-q) ≤ 1 := by linarith
      calc
        _ = (1/2 : ℝ)^k*(2*(1-q)) := by
          rw [show (1/2 : ℝ) = 2^2*(1/8) by norm_num,mul_pow]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h


def eighthBasis : PowerBasis ℚ K8 := primitive_ζ.powerBasis ℚ

private theorem eighthBasis_gen : eighthBasis.gen = ζ :=
  primitive_ζ.powerBasis_gen ℚ

theorem root_aeval :
    Polynomial.aeval eighthRoot (minpoly ℚ eighthBasis.gen) = 0 := by
  letI : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  rw [eighthBasis_gen,← primitive_ζ.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))]
  have poly : Polynomial.cyclotomic 8 ℚ = Polynomial.X^4+1 := by
    change Polynomial.cyclotomic (2^(2+1)) ℚ = _
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    norm_num [Finset.sum_range_succ,add_comm]
  rw [poly]
  simp [root_four]

/-- Embed the abstract cyclotomic field into the circuit amplitudes,
sending its distinguished generator to the native T phase. -/
def complexEmbedding : K8 →ₐ[ℚ] ℂ := eighthBasis.lift eighthRoot root_aeval

theorem complexEmbedding_zeta : complexEmbedding ζ = eighthRoot := by
  rw [← eighthBasis_gen]
  exact eighthBasis.lift_gen eighthRoot root_aeval

theorem complexEmbedding_sigma_zeta : complexEmbedding (sigma ζ) = -eighthRoot := by
  rw [sigma_zeta,map_neg,complexEmbedding_zeta]

private theorem native_root_inv : eighthRoot⁻¹ = Slots.scale*(1-Complex.I) := by
  apply inv_eq_of_mul_eq_one_left
  rw [eighthRoot]
  linear_combination Slots.scale_sq * 2 - Complex.I_sq * Slots.scale^2

def unitSeven : (ZMod 8)ˣ := ⟨7,7,by decide,by decide⟩

/-- Cyclotomic conjugation is the automorphism of exponent seven. -/
def conjugation : K8 ≃ₐ[ℚ] K8 := galPowers.symm unitSeven

theorem conjugation_zeta : conjugation ζ = ζ⁻¹ := by
  have act : conjugation ζ = ζ^7 :=
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta K8
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8)) unitSeven
  rw [act]
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ]
  exact primitive_ζ.pow_eq_one

theorem complexEmbedding_conjugation (x : K8) :
    complexEmbedding (conjugation x) = star (complexEmbedding x) := by
  let f := complexEmbedding.comp conjugation.toAlgHom
  let g := (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp complexEmbedding
  have h : f = g := by
    apply eighthBasis.algHom_ext
    rw [eighthBasis_gen]
    change complexEmbedding (conjugation ζ) = star (complexEmbedding ζ)
    rw [conjugation_zeta,map_inv₀,complexEmbedding_zeta,native_root_inv]
    simp [eighthRoot,Slots.scale,sub_eq_add_neg]
  exact congrArg (fun u : K8 →ₐ[ℚ] ℂ => u x) h

theorem sigma_conjugation (x : K8) : sigma (conjugation x) = conjugation (sigma x) :=
  congrArg (fun τ : Gal(K8/ℚ) => τ x) (sigma_commutes conjugation).eq

/-- The probability polynomial has the measured HTH bias in the
physical embedding. -/
theorem complexEmbedding_zeroBias : complexEmbedding zeroBias = (realZeroBias : ℂ) := by
  rw [zeroBias,map_div₀,map_add,map_add,map_inv₀,complexEmbedding_zeta,
    map_ofNat,map_ofNat,native_root_inv,eighthRoot]
  simp only [realZeroBias,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,Slots.scale]
  ring

def hScale : K8 := (ζ+ζ⁻¹)/2

def hEntry (input output : Bool) : K8 :=
  if input && output then -hScale else hScale

def tEntry (b : Bool) : K8 := if b then ζ else 1

def sEntry (b : Bool) : K8 := if b then ζ^2 else 1

theorem sigma_hEntry (i j : Bool) : sigma (hEntry i j) = -hEntry i j := by
  have scale : sigma hScale = -hScale := by
    rw [hScale,map_div₀,map_add,map_inv₀,sigma_zeta,inv_neg,map_ofNat]
    ring
  cases i <;> cases j <;> simp [hEntry,scale]

theorem sigma_tEntry (b : Bool) : sigma (tEntry b) = (if b then -1 else 1)*tEntry b := by
  cases b <;> simp [tEntry,sigma_zeta]

theorem sigma_sEntry (b : Bool) : sigma (sEntry b) = sEntry b := by
  cases b <;> simp [sEntry,sigma_zeta_sq]

theorem complexEmbedding_hEntry (i j : Bool) :
    complexEmbedding (hEntry i j) = Slots.H (fun x => if x = i then 1 else 0) j := by
  have scale : complexEmbedding hScale = Slots.scale := by
    rw [hScale,map_div₀,map_add,map_inv₀,complexEmbedding_zeta,map_ofNat,native_root_inv,eighthRoot]
    ring
  cases i <;> cases j <;> simp [hEntry,scale,Slots.H,Slots.phase]

/-- Preparing the coins, selecting on majority, and projecting after
unpreparation contracts the transcript weights into this two-term sum. -/
theorem majority_selector_average {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (t : ℕ) (q : F) (A B : V) :
    (∑ w : Fin t → Bool, coinWeight q w • (if t < 2*zeroCount w then A else B)) =
      majorityWeight t q • A + (1-majorityWeight t q) • B := by
  have tail : (∑ w : Fin t → Bool, if t < 2*zeroCount w then 0 else coinWeight q w) =
      1-majorityWeight t q := by
    apply eq_sub_of_add_eq
    unfold majorityWeight
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ w : Fin t → Bool, coinWeight q w := by
        apply Finset.sum_congr rfl
        intro w _
        split_ifs <;> simp
      _ = _ := coinWeight_total t q
  rw [← tail,majorityWeight,Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

/-- Reversible strict zero-majority on `2*k+1` coin wires. This is
the symmetric table with output one at Hamming weights at most `k`. -/
def majorityOracle (k : ℕ) : Ket (Fin (2*k+1) ⊕ Unit) → Ket (Fin (2*k+1) ⊕ Unit) :=
  WeightFlagBank.oracle (WeightFlagDecoder.symmetricTable (fun w : Fin (2*k+2) => decide (w.val ≤ k)))

theorem zeroCount_add_weight {t : ℕ} (w : Fin t → Bool) :
    zeroCount w + WeightProbe.weight w = t := by
  unfold zeroCount WeightProbe.weight
  have count : (∑ i : Fin t, if w i = false then 1 else 0) =
      (Finset.univ.filter fun i => w i = false).card := by
    simpa using (Finset.sum_boole (R := ℕ) (fun i : Fin t => w i = false) Finset.univ)
  rw [← count,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin t, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : w i <;> simp [h]
    _ = _ := by simp

theorem majorityOracle_apply (k : ℕ) (ψ : Ket (Fin (2*k+1) ⊕ Unit))
    (x : Fin (2*k+1) ⊕ Unit → Bool) :
    majorityOracle k ψ x =
      ψ (Sum.elim (x ∘ Sum.inl)
        (fun i => xor (x (.inr i)) (decide (2*k+1 < 2*zeroCount (x ∘ Sum.inl))))) := by
  have count := zeroCount_add_weight (x ∘ Sum.inl)
  have cond : WeightProbe.weight (x ∘ Sum.inl) ≤ k ↔
      2*k+1 < 2*zeroCount (x ∘ Sum.inl) := by omega
  simp [majorityOracle,WeightFlagBank.oracle,WeightFlagDecoder.symmetricTable,cond]

/-- The majority flag has a native, clean, polynomial-width circuit
of absolute depth on arbitrary coin and target amplitudes. -/
theorem majority_native :
    ∃ C E : ℕ, ∀ k : ℕ,
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin (2*k+1) ⊕ Unit) ⊕ A.Wire)),
        Clean p (majorityOracle k) ∧ depth p ≤ depthBound ∧
        Fintype.card ((Fin (2*k+1) ⊕ Unit) ⊕ A.Wire) ≤ C*(2*k+5)^E := by
  obtain ⟨C,E,H⟩ := exact_symmetric_oracle
  exact ⟨C,E,fun k => by simpa only [majorityOracle] using H (2*k+1) (fun w => decide (w ≤ k))⟩


/-- The measured squared amplitude of either HTH coin outcome. -/
theorem hth_coin_probability (b : Bool) :
    Complex.normSq ((1+Slots.phase b*eighthRoot)/2) =
      if b then 1-realZeroBias else realZeroBias := by
  cases b
  · simpa [Slots.phase] using hth_coin_zero_probability
  · have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp [Slots.phase,Complex.normSq_apply,Circuit.eighthRoot,Slots.scale,realZeroBias,
      div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
    nlinarith

/-- Amplitude of a transcript of independent HTH coins. -/
def transcriptAmp {t : ℕ} (w : Fin t → Bool) : ℂ :=
  ∏ i, (1+Slots.phase (w i)*eighthRoot)/2

/-- The transcript term from unpreparation is the conjugate of its
preparation amplitude. Their contraction yields exactly the independent
coin weight, including for complex-valued data amplitudes. -/
theorem transcript_amp_weight {t : ℕ} (w : Fin t → Bool) :
    star (transcriptAmp w) * transcriptAmp w = coinWeight (realZeroBias : ℂ) w := by
  unfold transcriptAmp coinWeight
  rw [show star (∏ i : Fin t, (1+Slots.phase (w i)*eighthRoot)/2) =
      ∏ i : Fin t, star ((1+Slots.phase (w i)*eighthRoot)/2) from
        map_prod (starRingEnd ℂ) _ _]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm,show star ((1+Slots.phase (w i)*eighthRoot)/2) =
    (starRingEnd ℂ) ((1+Slots.phase (w i)*eighthRoot)/2) from rfl,Complex.mul_conj,
    hth_coin_probability]
  cases h : w i <;> simp [h]

/-- On the projected coin register a diagonal, majority-controlled
multiplexer produces the exact selector average. -/
theorem projected_majority_selector {V : Type} [AddCommGroup V] [Module ℂ V]
    (t : ℕ) (A B : V) :
    (∑ w : Fin t → Bool, star (transcriptAmp w) •
      (transcriptAmp w • (if t < 2*zeroCount w then A else B))) =
      majorityWeight t (realZeroBias : ℂ) • A +
        (1-majorityWeight t (realZeroBias : ℂ)) • B := by
  simp only [smul_smul,transcript_amp_weight]
  exact majority_selector_average t (realZeroBias : ℂ) A B

/-- The selected branch average inherits the error of the dominant
block plus twice the weight of the other contraction. -/
theorem selector_error {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p η : ℝ) (A B U : V) (hp : 0 ≤ p) (hp' : p ≤ 1) (failure : 1-p ≤ η)
    (close : ‖A-U‖ ≤ η) (hb : ‖B‖ ≤ 1) (hu : ‖U‖ ≤ 1) :
    ‖p • A + (1-p) • B - U‖ ≤ 3*η := by
  have split : p • A + (1-p) • B - U = p • (A-U) + (1-p) • (B-U) := by
    have hsum : p • U + (1-p) • U = U := by
      rw [← add_smul,show p+(1-p) = 1 by ring,one_smul]
    calc
      _ = p • A + (1-p) • B - (p • U + (1-p) • U) := by rw [hsum]
      _ = _ := by rw [smul_sub,smul_sub]; abel
  have bp : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have en : 0 ≤ η := (norm_nonneg _).trans close
  rw [split]
  calc
    _ ≤ ‖p • (A-U)‖ + ‖(1-p) • (B-U)‖ := norm_add_le _ _
    _ ≤ p*η+(1-p)*2 := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg bp]
      exact add_le_add (mul_le_mul_of_nonneg_left close hp)
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) bp)
    _ ≤ 3*η := by nlinarith

/-- Doubling dyadic interval numerators and the denominator makes the
unused address range even, so opposite identity branches can fill it
with exactly equal weights. -/
theorem residual_padding (b L : ℕ) (fits : b ≤ 2^L) :
    2*b + (2^L-b) + (2^L-b) = 2^(L+1) := by
  rw [pow_succ]
  omega


/-- The two components used to extract the four real dyadic Pauli
weights. Both components are fixed by the sign involution. -/
theorem split_coefficient (x : K8) :
    let a := (x+sigma x)/2
    let b := ζ⁻¹*((x-sigma x)/2)
    x = a+ζ*b ∧ sigma a = a ∧ sigma b = b := by
  intro a b
  have nz : ζ ≠ 0 := primitive_ζ.ne_zero (by decide)
  refine ⟨?_,?_,?_⟩
  · dsimp [a,b]
    field_simp
    ring
  · dsimp [a]
    rw [map_div₀,map_add,sigma_involutive,map_ofNat]
    rw [add_comm]
  · dsimp [b]
    rw [map_mul,map_inv₀,sigma_zeta,map_div₀,map_sub,sigma_involutive,map_ofNat,inv_neg]
    ring

/-- An explicit odd coin count suffices for the error budget of
Theorem 3.2 at logical dimension `2^m`. -/
theorem majority_precision (m : ℕ) :
    1-majorityWeight (2*(2*m+7)+1) realZeroBias ≤
      1/(96*((2 : ℝ)^m)^2) := by
  apply (hth_majority_tail (2*m+7)).trans
  rw [show 2*m+7 = m*2+7 by omega,pow_add,pow_mul,show (1/2 : ℝ)^m = ((2 : ℝ)^m)⁻¹ by rw [one_div,inv_pow]]
  rw [inv_pow]
  have pos : 0 < ((2 : ℝ)^m)^2 := by positivity
  calc
    _ = (1/128 : ℝ) / ((2 : ℝ)^m)^2 := by norm_num; ring
    _ ≤ 1/(96*((2 : ℝ)^m)^2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (by norm_num) pos.le

/-- Projecting a uniform address register onto its original state
weights each selected interval by its dyadic length. -/
theorem residual_interval_weight (L lo hi : ℕ) :
    (∑ _i ∈ Finset.Ico lo hi, (1 : ℝ)/2^L) = (↑(hi-lo) : ℝ)/2^L := by
  simp [nsmul_eq_mul,div_eq_mul_inv]

/-- The projections used for the real dyadic Pauli weights are
bounded by the larger of the two complex embedding error bounds. -/
theorem split_coefficient_norm (x : K8) (δ : ℝ)
    (h : ‖complexEmbedding x‖ ≤ δ) (hs : ‖complexEmbedding (sigma x)‖ ≤ δ) :
    let a := complexEmbedding ((x+sigma x)/2)
    let b := complexEmbedding (ζ⁻¹*((x-sigma x)/2))
    |a.re| ≤ δ ∧ |a.im| ≤ δ ∧ |b.re| ≤ δ ∧ |b.im| ≤ δ := by
  intro a b
  have root : ‖eighthRoot‖ = 1 := by
    have pow : ‖eighthRoot‖^8 = 1 := by rw [← norm_pow,root_eight,norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 8 ≠ 0)).mp pow
  have ha : ‖a‖ ≤ δ := by
    dsimp [a]
    rw [map_div₀,map_add,map_ofNat,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num)).mpr ((norm_add_le _ _).trans (by linarith))
  have hb : ‖b‖ ≤ δ := by
    dsimp [b]
    rw [map_mul,map_inv₀,complexEmbedding_zeta,map_div₀,map_sub,map_ofNat,
      norm_mul,norm_inv,root,inv_one,one_mul,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num)).mpr ((norm_sub_le _ _).trans (by linarith))
  exact ⟨(Complex.abs_re_le_norm _).trans ha,(Complex.abs_im_le_norm _).trans ha,
    (Complex.abs_re_le_norm _).trans hb,(Complex.abs_im_le_norm _).trans hb⟩

theorem majorityWeight_unit_interval (t : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ majorityWeight t q ∧ majorityWeight t q ≤ 1 := by
  have mass (w : Fin t → Bool) : 0 ≤ coinWeight q w := by
    unfold coinWeight
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  constructor
  · exact Finset.sum_nonneg (fun w _ => by split_ifs <;> simp [mass])
  · rw [← coinWeight_total t q]
    exact Finset.sum_le_sum (fun w _ => by split_ifs <;> simp [mass])

/-- The two embedding errors of the conditional branch average. The
conjugate selector has the complementary majority probability. -/
theorem selector_two_embeddings {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (A₀ A₁ B₀ B₁ U₀ U₁ : V)
    (ha : ‖A₀-U₀‖ ≤ 1/(96*((2 : ℝ)^m)^2))
    (hb : ‖B₁-U₁‖ ≤ 1/(96*((2 : ℝ)^m)^2))
    (hB : ‖B₀‖ ≤ 1) (hA : ‖A₁‖ ≤ 1) (hu₀ : ‖U₀‖ ≤ 1) (hu₁ : ‖U₁‖ ≤ 1) :
    let p := majorityWeight (2*(2*m+7)+1) realZeroBias
    ‖p • A₀ + (1-p) • B₀ - U₀‖ ≤ 1/(32*((2 : ℝ)^m)^2) ∧
    ‖(1-p) • A₁ + p • B₁ - U₁‖ ≤ 1/(32*((2 : ℝ)^m)^2) := by
  intro p
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nonneg := Real.sqrt_nonneg (2 : ℝ)
  obtain ⟨p0,p1⟩ := majorityWeight_unit_interval (2*(2*m+7)+1) realZeroBias
    (by unfold realZeroBias; positivity) (by unfold realZeroBias; nlinarith)
  have f := majority_precision m
  have eq : 3*(1/(96*((2 : ℝ)^m)^2)) = 1/(32*((2 : ℝ)^m)^2) := by
    ring
  exact ⟨(selector_error p _ A₀ B₀ U₀ p0 p1 f ha hB hu₀).trans_eq eq,
    (by rw [add_comm]; exact (selector_error p _ B₁ A₁ U₁ p0 p1 f hb hA hu₁).trans_eq eq)⟩

/-- Once a physical selector supplies the half-sum of an approximant
and its exact residual, the existing reflection compiler completes the
synthesis, with explicit depth and width overhead. -/
theorem amplify_residual :
    ∃ C E, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (q : CProgram (L ⊕ A)) (ok : SeparatedClocks q)
      (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (approx : Ket L → Ket L),
      (∀ ψ : RegisterKet L, FreshBlocks.block (crun q) ψ.ofLp =
        (2⁻¹ : ℂ) • (approx ψ.ofLp + ((U ψ).ofLp - approx ψ.ofLp))) →
      ∃ (R : Paper.Composition.Register) (p : CProgram (L ⊕ (A ⊕ R.Wire))),
        SeparatedClocks p ∧ CClean p (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth p ≤ 6*cdepth q+2*(70*depthBound+256) ∧
        Fintype.card (L ⊕ (A ⊕ R.Wire)) ≤ Fintype.card (L ⊕ A)+C*(Fintype.card A+5)^E := by
  obtain ⟨C,E,H⟩ := amplify_separated
  refine ⟨C,E,fun q ok U approx block => H q ok U ?_⟩
  intro ψ
  rw [block]
  congr 1
  abel


/-- Real readout of the abstract Galois selector agrees with the
physical polynomial probability. -/
theorem complexEmbedding_majorityWeight (t : ℕ) :
    complexEmbedding (majorityWeight t zeroBias) =
      (majorityWeight t realZeroBias : ℂ) := by
  have mapWeight {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (q : F) :
      f (majorityWeight t q) = majorityWeight t (f q) := by
    unfold majorityWeight coinWeight
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hw : w i = false <;> simp [hw]
    · simp
  calc
    _ = majorityWeight t (complexEmbedding zeroBias) := mapWeight complexEmbedding.toRingHom zeroBias
    _ = _ := by rw [complexEmbedding_zeroBias]

/-- Summing the four real components of each Pauli coefficient uses at
most one eighth of the LCU address range at the prescribed accuracy.
Dyadic integrality is a separate obligation from this magnitude bound. -/
theorem residual_weight_budget {ι : Type} [Fintype ι] (m : ℕ) (coef : ι → K8)
    (card : Fintype.card ι ≤ (2^m)^2)
    (h : ∀ i, ‖complexEmbedding (coef i)‖ ≤ 1/(32*((2 : ℝ)^m)^2))
    (hs : ∀ i, ‖complexEmbedding (sigma (coef i))‖ ≤ 1/(32*((2 : ℝ)^m)^2)) :
    (∑ i, let a := complexEmbedding ((coef i+sigma (coef i))/2)
          let b := complexEmbedding (ζ⁻¹*((coef i-sigma (coef i))/2))
          |a.re|+|a.im|+|b.re|+|b.im|) ≤ 1/8 := by
  let δ : ℝ := 1/(32*((2 : ℝ)^m)^2)
  calc
    _ ≤ ∑ _i : ι, 4*δ := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨ar,ai,br,bi⟩ := split_coefficient_norm (coef i) δ (h i) (hs i)
      dsimp only at ar ai br bi ⊢
      linarith
    _ = (Fintype.card ι : ℝ)*(4*δ) := by simp [nsmul_eq_mul]
    _ ≤ ((2 : ℝ)^m)^2*(4*δ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by
      dsimp [δ]
      field_simp
      norm_num


end
end DepthReduction.Exact.SmallRegister
