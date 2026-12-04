module

public import DepthReduction.Exact.SharpenedApprox

/-! # Uniform numerical envelopes for wide synthesis families -/

@[expose] public section

namespace DepthReduction.Exact.SharpenedApprox

open scoped Nat
open Circuit Manuscript ObliviousAA LocalParallel

/-- A polynomial bound on sites divided by tolerance gives logarithmic
integer precision, with the constants independent of the family index. -/
theorem wide_precision_family (n a s : ℕ) (ε : ℝ) (hp : 0 < ε)
    (budget : (s : ℝ)/ε ≤ ((n : ℝ)+2)^a) :
    ⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3 ≤ (a+5)*((n+2).log2+1) := by
  let T := (n+2).log2+1
  let N := (n : ℝ)+2
  have hn : (2 : ℝ) ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnT : N ≤ (2 : ℝ)^T := by
    have h : n+2 ≤ 2^T := Nat.lt_log2_self.le
    dsimp [N]
    exact_mod_cast h
  have lo : (1 : ℝ) ≤ N^a := one_le_pow₀ (one_le_two.trans hn)
  have bound : 2+(s : ℝ)/ε ≤ (2 : ℝ)^(T*(a+2)) := by
    calc
      _ ≤ 2+N^a := add_le_add le_rfl budget
      _ ≤ (2 : ℝ)^2 * N^a := by nlinarith
      _ ≤ N^2*N^a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn _) (by positivity)
      _ = N^(a+2) := by rw [pow_add,mul_comm]
      _ ≤ ((2 : ℝ)^T)^(a+2) := pow_le_pow_left₀ (by positivity) hnT _
      _ = _ := by rw [pow_mul]
  have hceil : ⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊ ≤ T*(a+2) := by
    apply Nat.ceil_le.mpr
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact bound
  calc
    _ ≤ T*(a+2)+3 := Nat.add_le_add_right hceil _
    _ ≤ T*(a+2)+T*3 := Nat.add_le_add_left
      (by have hT : 1 ≤ T := by dsimp [T]; omega
          simpa using Nat.mul_le_mul_right 3 hT) _
    _ = _ := by change _ = (a+5)*T; ring

/-- Explicit uniform bound on the logarithm of the module arity. -/
theorem wide_log_family (a C E K T L : ℕ) (h : L ≤ K*(T+1)) :
    let A := (a+1)*(1+C*(a+5)^E)
    Nat.clog 2 (2*(wideModuleWidth a C E L+2)+2) ≤
      Nat.clog 2 (2*A+6)+(2+2*E)*(Nat.clog 2 (K+1)+Nat.clog 2 (T+1)) := by
  intro A
  apply (wideModuleWidth_log a C E L).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have bound : L+1 ≤ (K+1)*(T+1) := by
    calc
      _ ≤ K*(T+1)+(T+1) := Nat.add_le_add h (by omega)
      _ = _ := by ring
  exact bound.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

/-- If the spread budget is at most the binary length of the input
width, the chosen chunk has positive length. -/
theorem wideChunkLength_pos (n m : ℕ)
    (h : 4*Nat.clog 2 (2*m+2) ≤ (n+2).log2) : 0 < wideChunkLength n m 1 := by
  apply Nat.sqrt_pos.mpr
  apply Nat.div_pos h
  have hc : 0 < Nat.clog 2 (2*m+2) := Nat.clog_pos (by decide) (by omega)
  positivity

/-- A log-depth input uses at most a square-root number of chunks.
Inserting the uniform log-log spread budget gives the QNC¹ depth
envelope with all integer rounding accounted for. -/
theorem wide_serial_chunks (X r d D : ℕ) (rp : 0 < r) (rh : r ≤ X) (hD : D ≤ d*X) :
    D ⌈/⌉ (X/r).sqrt ≤ 2*d*((X*r).sqrt+1) := by
  let t := (X/r).sqrt
  let u := (X*r).sqrt
  have tp : 0 < t := Nat.sqrt_pos.mpr (Nat.div_pos rh rp)
  have xbound : X ≤ (2*t)^2*r := by
    have hh := Nat.lt_succ_sqrt' (X/r)
    have h := (Nat.div_lt_iff_lt_mul rp).mp hh
    exact h.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  have square : X^2 ≤ (2*t*(u+1))^2 := by
    rw [mul_pow]
    calc
      X^2 ≤ ((2*t)^2*r)*X := by rw [pow_two]; exact Nat.mul_le_mul_right X xbound
      _ = (2*t)^2*(X*r) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' (X*r)).le
  have xx := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ X) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp square
  apply (ceilDiv_le_iff_le_mul tp).mpr
  exact hD.trans ((Nat.mul_le_mul_left d xx).trans_eq (by ring))

/-- Explicit arity and spread constants for one polynomial-precision
family, including a sufficient size threshold for positive chunks. -/
theorem wide_family_resources (a C E j n s : ℕ) (ε : ℝ) (hp : 0 < ε)
    (budget : (s : ℝ)/ε ≤ ((n : ℝ)+2)^j) :
    let T := (n+2).log2
    let A := (a+1)*(1+C*(a+5)^E)
    let B := Nat.clog 2 (2*A+6)+(2+2*E)*(Nat.clog 2 (j+6)+1)
    let m := wideModuleWidth a C E (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3)+2
    m ≤ (n+2)^(2*B) ∧
    Nat.clog 2 (2*m+2) ≤ B*(Nat.clog 2 (T+1)+1) ∧
    ((12*B)^2 ≤ T → 4*Nat.clog 2 (2*m+2) ≤ T) := by
  intro T A B m
  let c := Nat.clog 2 (2*m+2)
  let u := Nat.clog 2 (T+1)
  have hlo : 1 ≤ T := (Nat.le_log2 (by omega)).mpr (by simp)
  have hc : c ≤ B*(u+1) := by
    refine (wide_log_family a C E (j+5) T _ (wide_precision_family n j s ε hp budget)).trans ?_
    dsimp [B,u]
    have fact := Nat.mul_le_mul_right (Nat.clog 2 (T+1))
      (show 2+2*E ≤ B by dsimp [B]; nlinarith)
    dsimp [B] at fact
    nlinarith
  have upl : u ≤ T := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2))
  refine ⟨?_,hc,?_⟩
  · have cut : c ≤ (2*B)*T := by
      exact hc.trans ((Nat.mul_le_mul_left B (show u+1 ≤ 2*T by omega)).trans_eq (by ring))
    calc
      m ≤ 2*m+2 := by omega
      _ ≤ 2^c := Nat.le_pow_clog (by decide) _
      _ ≤ 2^((2*B)*T) := Nat.pow_le_pow_right (by decide) cut
      _ = (2^T)^(2*B) := by rw [← pow_mul,Nat.mul_comm T]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  · intro threshold
    let y := T.sqrt
    have ylo : 1 ≤ y := Nat.sqrt_pos.mpr hlo
    have up : u ≤ 2*y := by
      apply Nat.clog_le_of_le_pow
      calc
        T+1 ≤ (y+1)^2 := Nat.succ_le_succ_sqrt' _
        _ ≤ (2^y)^2 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)) _
        _ = _ := by rw [← pow_mul,Nat.mul_comm y]
    have ybig : 12*B ≤ y := Nat.le_sqrt'.mpr threshold
    calc
      4*c ≤ 4*(B*(u+1)) := Nat.mul_le_mul_left _ hc
      _ ≤ 4*(B*(3*y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (12*B)*y := by ring
      _ ≤ y^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ ybig
      _ ≤ T := Nat.sqrt_le' _

private theorem family_input_width (n j B s m : ℕ) (ε : ℝ)
    (ep : 0 < ε) (es : ε < 1) (budget : (s : ℝ)/ε ≤ ((n : ℝ)+2)^j)
    (mp : m ≤ (n+2)^(2*B)) : n+s*m ≤ (n+2)^(j+2*B+2) := by
  have sp : s ≤ (n+2)^j := by
    exact_mod_cast ((show (s : ℝ) ≤ (s : ℝ)/ε from
      (le_div_iff₀ ep).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) s])).trans budget)
  let N := n+2
  have hN : 1 ≤ N := by dsimp [N]; omega
  have sm : s*m ≤ N^(j+2*B) := by rw [pow_add]; exact Nat.mul_le_mul sp mp
  have up : N^(j+2*B) ≤ N^(j+2*B+1) := Nat.pow_le_pow_right hN (by omega)
  have one : N ≤ N^(j+2*B+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ j+2*B+1 by omega)
  rw [pow_succ]
  exact (Nat.add_le_add ((show n ≤ N by omega).trans one) (sm.trans up)).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem mainPolynomial_mono {n N d D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    Assembly.mainPolynomial n d ≤ Assembly.mainPolynomial N D := by
  unfold Assembly.mainPolynomial
  gcongr

private theorem two_pow_reorder (F e d : ℕ) : (2^F)^(e*d) = 2^(e*F*d) := by
  rw [← pow_mul, Nat.mul_left_comm F e d, ← Nat.mul_assoc]

/-- The uniform width curve before specializing the depth threshold.
In the subexponential range, the explicit binary exponent is the
quantity that must be sublinear in the number of logical wires. -/
theorem wide_exponential_family (a C E j n s D : ℕ) (ε : ℝ)
    (ep : 0 < ε) (es : ε < 1) (budget : (s : ℝ)/ε ≤ ((n : ℝ)+2)^j) :
    let T := (n+2).log2
    let A := (a+1)*(1+C*(a+5)^E)
    let B := Nat.clog 2 (2*A+6)+(2+2*E)*(Nat.clog 2 (j+6)+1)
    let m := wideModuleWidth a C E (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3)+2
    Assembly.mainPolynomial (n+s*m) D * (2*m+2)^(Assembly.mainExponent*(D+1)^2) ≤
      Assembly.mainPolynomial ((n+2)^(j+2*B+2)) D *
        2^(Assembly.mainExponent*(B*(Nat.clog 2 (T+1)+1))*(D+1)^2) := by
  intro T A B m
  obtain ⟨mp,clog,_⟩ := wide_family_resources a C E j n s ε ep budget
  have both := family_input_width n j B s m ε ep es budget mp
  apply Nat.mul_le_mul (mainPolynomial_mono both le_rfl)
  let c := Nat.clog 2 (2*m+2)
  let F := B*(Nat.clog 2 (T+1)+1)
  let e := Assembly.mainExponent
  let d := (D+1)^2
  calc
    _ ≤ (2^c)^(e*d) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ ≤ (2^F)^(e*d) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) clog) _
    _ = _ := two_pow_reorder F e d

/-- Uniform QNC¹ family bound for two-local sources. The logarithmic
source-depth and polynomial inverse-precision hypotheses use constants
`d` and `j` shared by all family members. The returned polynomial
width and square-root log-times-log-log depth use uniform constants. -/
theorem wide_qnc_one {γ : ℝ} (vas : VasconcelosWide γ) (j d : ℕ) :
    ∃ B K : ℕ, ∀ n : ℕ, (12*B)^2 ≤ (n+2).log2 →
      ∀ (p : CProgram (Fin n)), (∀ l ∈ p, l.Local 2) → cdepth p ≤ d*(n+2).log2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      (max 1 ((2*replacementDepth)*cgateCount p) : ℕ) / (ε : ℝ) ≤ ((n : ℝ)+2)^j →
      let T := (n+2).log2
      let F := 4*B*(Nat.clog 2 (T+1)+1)
      ∃ (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (Fin n ⊕ R.Wire)) ⊕ A.Wire))
        (U : RegisterKet (Fin n) →ₗᵢ[ℂ] RegisterKet (Fin n)) (z : ℂ),
        let J := (cleanEmbedding (Fin (Fintype.card (Fin n ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (Fin n ⊕ R.Wire))).comp (cleanEmbedding (Fin n) R.Wire))
        ‖z‖ = 1 ∧ (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
        ApproxOn J q U.toContinuousLinearMap (ε/2) ∧
        depth q ≤ K*((T*F).sqrt+1) ∧
        Fintype.card (Fin (Fintype.card (Fin n ⊕ R.Wire)) ⊕ A.Wire) ≤
          max ((n+2)^(j+2*B+2)) (Assembly.mainPolynomial ((n+2)^(j+2*B+2)) (n+2) *
            (n+2)^Assembly.mainExponent) := by
  obtain ⟨C,E,H⟩ := serial_wide_two_local vas
  let a := ⌈vas.ancillaryConstant⌉₊
  let A := (a+1)*(1+C*(a+5)^E)
  let B := Nat.clog 2 (2*A+6)+(2+2*E)*(Nat.clog 2 (j+6)+1)
  let k := max (3*(GeneralizedParallel.generalizedDepth*vas.depthConstant)) 1
  let d' := k*replacementDepth*d
  refine ⟨B,2*d'*depthBound,?_⟩
  intro n hn p hp hd ε ep es budget T F
  let s := max 1 ((2*replacementDepth)*cgateCount p)
  let m := wideModuleWidth a C E (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3)+2
  obtain ⟨mp,clog,large⟩ := wide_family_resources a C E j n s ε ep budget
  have large' : 4*Nat.clog 2 (2*m+2) ≤ T := large hn
  have ht := wideChunkLength_pos n m large'
  obtain ⟨U,z,R,W,q,hz,exactly,approx,depth,width⟩ := H p hp ε ep es (by simpa only [Fintype.card_fin] using ht)
  have pos : 0 < 4*Nat.clog 2 (2*m+2) := by
    have hc : 0 < Nat.clog 2 (2*m+2) := Nat.clog_pos (by decide) (by omega)
    positivity
  have dd : k*(replacementDepth*cdepth p) ≤ d'*T := by
    dsimp [d',T]
    calc
      _ ≤ k*(replacementDepth*(d*(n+2).log2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
      _ = _ := by ring
  have chunks : (k*(replacementDepth*cdepth p)) ⌈/⌉ (wideChunkLength n m 1) ≤
      2*d'*((T*F).sqrt+1) := by
    have bb : 4*Nat.clog 2 (2*m+2) ≤ F := by
      exact (Nat.mul_le_mul_left 4 clog).trans_eq (by dsimp [F,T]; ring)
    exact (wide_serial_chunks T _ d' _ pos large' dd).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left T bb)) 1))
  have both := family_input_width n j B s m ε ep es budget mp
  let N := n+2
  have tN : wideChunkLength n m 1 ≤ N :=
    (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _).trans
      (Nat.log2_le_self _))
  simp only [Fintype.card_fin] at depth width
  refine ⟨R,W,q,U,z,hz,exactly,approx,?_,width.trans ?_⟩
  · have h := depth.trans (Nat.mul_le_mul_right depthBound chunks)
    have eq : 2*d'*((T*F).sqrt+1)*depthBound = (2*d'*depthBound)*((T*F).sqrt+1) := by
      ac_rfl
    exact h.trans_eq eq
  · exact max_le_max both (Nat.mul_le_mul_right _ (mainPolynomial_mono both tN))


open ChannelComparison LocalNormalization in
/-- Uniform single-chunk family bound. The explicit squared-depth
times log-log budget yields polynomial width and absolute depth. -/
theorem wide_shallow_family {γ : ℝ} (vas : VasconcelosWide γ) (j : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ (p : CProgram (Fin n)), (∀ l ∈ p, l.Local 2) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      (max 1 ((2*replacementDepth)*cgateCount p) : ℕ) / (ε : ℝ) ≤ ((n : ℝ)+2)^j →
      let T := (n+2).log2
      let k := max (3*(GeneralizedParallel.generalizedDepth*vas.depthConstant)) 1
      let D := k*(replacementDepth*cdepth p)
      B*(Nat.clog 2 (T+1)+1)*(D+1)^2 ≤ T →
      ∃ (R A : Paper.Composition.Register)
        (q : Program (Fin (Fintype.card (Fin n ⊕ R.Wire)) ⊕ A.Wire))
        (U : RegisterKet (Fin n) →ₗᵢ[ℂ] RegisterKet (Fin n)) (z : ℂ),
        let J := (cleanEmbedding (Fin (Fintype.card (Fin n ⊕ R.Wire))) A.Wire).comp
          ((wireIsometry (Fintype.equivFin (Fin n ⊕ R.Wire))).comp (cleanEmbedding (Fin n) R.Wire))
        ‖z‖ = 1 ∧ (∀ ψ, (U ψ).ofLp = z • crun p ψ.ofLp) ∧
        (∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
          (X : Matrix ((Fin n → Bool) × ρ) ((Fin n → Bool) × ρ) ℂ),
          traceNorm (partialTrace (outputLayout R.Wire A.Wire ρ)
            (channel (ChannelComparison.amplify (isometryMatrix ((nativeIsometry q).comp J))) X) -
            channel (ChannelComparison.amplify (isometryMatrix U)) X) ≤ ε*traceNorm X) ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin (Fintype.card (Fin n ⊕ R.Wire)) ⊕ A.Wire) ≤
          Assembly.mainPolynomial ((n+2)^(j+2*B+2)) (n+2) * (n+2)^Assembly.mainExponent := by
  obtain ⟨C,E,H⟩ := compress_wide_two_local vas
  let a := ⌈vas.ancillaryConstant⌉₊
  let A := (a+1)*(1+C*(a+5)^E)
  let B := Nat.clog 2 (2*A+6)+(2+2*E)*(Nat.clog 2 (j+6)+1)
  refine ⟨B,?_⟩
  intro n p hp ε ep es budget T k D small
  let s := max 1 ((2*replacementDepth)*cgateCount p)
  let m := wideModuleWidth a C E (⌈Real.logb 2 (2+(s : ℝ)/ε)⌉₊+3)+2
  obtain ⟨mp,clog,_⟩ := wide_family_resources a C E j n s ε ep budget
  have both := family_input_width n j B s m ε ep es budget mp
  have spread : Nat.clog 2 (2*m+2)*(D+1)^2 ≤ 1*(n+2).log2 :=
    (Nat.mul_le_mul_right _ clog).trans (by simpa only [one_mul] using small)
  have bp : 1 ≤ B := by
    dsimp [B]
    have h : 1 * 1 ≤ (2+2*E)*(Nat.clog 2 (j+6)+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have fact : 1 ≤ B*(Nat.clog 2 (T+1)+1) :=
    (show 1*1 ≤ _ from Nat.mul_le_mul bp (by omega))
  have dN : D ≤ n+2 := by
    have d1 : D ≤ (D+1)^2 := by nlinarith
    have d2 : (D+1)^2 ≤ T := (by simpa only [one_mul] using
      (Nat.mul_le_mul_right ((D+1)^2) fact).trans small)
    exact d1.trans (d2.trans (Nat.log2_le_self _))
  obtain ⟨U,z,R,W,q,hz,exactly,err,depth,width⟩ := H p hp ε ep es
  simp only [Fintype.card_fin] at width
  refine ⟨R,W,q,U,z,hz,exactly,err,depth,width.trans ?_⟩
  have exp := spread_power_le n m Assembly.mainExponent ((D+1)^2) 1 spread
  rw [Nat.mul_one] at exp
  exact Nat.mul_le_mul (mainPolynomial_mono both dN) exp


end DepthReduction.Exact.SharpenedApprox
