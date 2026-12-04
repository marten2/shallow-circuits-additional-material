module

public import DepthReduction.Exact.SupportedCollapse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Exact synthesis on a one-wire register -/

@[expose] public section

namespace DepthReduction.Exact.LocalSynthesis

open Circuit NativeBank ObliviousAA
open scoped ComplexConjugate BigOperators
noncomputable section

def label (b : Bool) : Fin 1 → Bool := fun _ => b

def labelEquiv : (Fin 1 → Bool) ≃ Bool :=
  ⟨fun x => x 0,label,fun x => by funext i; fin_cases i; rfl,fun _ => rfl⟩

def ket (b : Bool) : RegisterKet (Fin 1) := WithLp.toLp 2 (basis (label b))

def hclock : CProgram (Fin 1) := ofNative [⟨[.H 0], by simp⟩]

def pclock (θ : ℝ) : CProgram (Fin 1) := [⟨[.phase 0 θ],by simp⟩]

theorem pclock_supported (θ : ℝ) : NativePhase (pclock θ) := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := List.mem_singleton.mp hg
  trivial

theorem hclock_action (ψ : Ket (Fin 1)) (b : Bool) :
    crun hclock ψ (label b) = Slots.H (fun c => ψ (label c)) b := by
  change Slots.H (fun c => ψ (Function.update (label b) 0 c)) b = _
  congr 1
  funext c
  congr 1
  funext i
  fin_cases i
  simp [label]

theorem pclock_action (θ : ℝ) (ψ : Ket (Fin 1)) (b : Bool) :
    crun (pclock θ) ψ (label b) =
      (if b then Complex.exp ((θ : ℂ)*Complex.I) else 1) * ψ (label b) := by
  change (if b then Complex.exp (Complex.I*(θ : ℂ)) else 1) * ψ (label b) = _
  rw [mul_comm Complex.I]

theorem norm_sq_coordinates (ψ : RegisterKet (Fin 1)) :
    ‖ψ‖^2 = ‖ψ (label false)‖^2 + ‖ψ (label true)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← labelEquiv.symm.sum_comp,Fintype.sum_bool,add_comm]
  rfl

theorem ket_eval (b c : Bool) : ket b (label c) = if c = b then 1 else 0 := by
  cases b <;> cases c <;> simp [ket,basis,label,funext_iff]

theorem ket_norm (b : Bool) : ‖ket b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_coordinates,ket_eval,ket_eval]
  cases b <;> simp

private theorem exp_two (t : ℝ) :
    Complex.exp (((2*t : ℝ) : ℂ)*Complex.I) =
      Complex.exp ((t : ℂ)*Complex.I)*Complex.exp ((t : ℂ)*Complex.I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem exp_half_sum (t : ℝ) :
    (1+Complex.exp (((2*t : ℝ) : ℂ)*Complex.I))/2 =
      Complex.exp ((t : ℂ)*Complex.I) * (Real.cos t : ℂ) := by
  have inv : Complex.exp ((t : ℂ)*Complex.I) * Complex.exp (-((t : ℂ)*Complex.I)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [Complex.ofReal_cos,Complex.cos,exp_two]
  rw [← neg_mul] at inv
  change _ = _ * ((Complex.exp ((t : ℂ)*Complex.I) + Complex.exp (-(t : ℂ)*Complex.I))/2)
  linear_combination (-1 / 2 : ℂ) * inv

private theorem exp_half_sub (t : ℝ) :
    (1-Complex.exp (((2*t : ℝ) : ℂ)*Complex.I))/2 =
      Complex.exp ((t : ℂ)*Complex.I) * (-Complex.I) * (Real.sin t : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin,exp_two]
  have inv : Complex.exp ((t : ℂ)*Complex.I) * Complex.exp (-((t : ℂ)*Complex.I)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [← neg_mul] at inv
  let v := Complex.exp ((t : ℂ)*Complex.I)
  let w := Complex.exp (-(t : ℂ)*Complex.I)
  change (1-v*v)/2 = v * -Complex.I * ((w-v)*Complex.I/2)
  calc
    _ = (v*w-v*v)/2 := by rw [show v*w = 1 from inv]
    _ = _ := by
      have hi := Complex.I_mul_I
      linear_combination (v*(w-v)/2) * hi

/-- Prepare the first column with two Hadamards and two phases, keeping
track of its common phase even when a coordinate vanishes. -/
theorem first_column (u : RegisterKet (Fin 1)) (hu : ‖u‖ = 1) :
    ∃ (q : CProgram (Fin 1)) (hs : NativePhase q) (z : ℂ),
      ‖z‖ = 1 ∧ cdepth q = 4 ∧ continuousUnitary q hs (ket false) = z • u := by
  let a := u (label false)
  let b := u (label true)
  have hn : ‖a‖^2+‖b‖^2 = 1 := by
    have h := norm_sq_coordinates u
    rw [hu,one_pow] at h
    exact h.symm
  let t := Real.arccos ‖a‖
  have an := norm_nonneg a
  have bn := norm_nonneg b
  have a1 : ‖a‖ ≤ 1 := by nlinarith
  have ct : Real.cos t = ‖a‖ := Real.cos_arccos (by linarith) a1
  have st : Real.sin t = ‖b‖ := by
    apply (sq_eq_sq₀ _ bn).mp
    · have h := Real.sin_sq_add_cos_sq t
      rw [ct] at h
      linarith
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  let θ := Complex.arg b - Complex.arg a + Real.pi/2
  let z := Complex.exp (((t - Complex.arg a : ℝ) : ℂ)*Complex.I)
  let q := hclock ++ pclock (2*t) ++ hclock ++ pclock θ
  have hH : NativePhase hclock := nativePhase_ofNative _
  have ok : NativePhase q := nativePhase_append
    (nativePhase_append (nativePhase_append hH (pclock_supported _)) hH) (pclock_supported _)
  refine ⟨q,ok,z,?_,rfl,?_⟩
  · simp [z,Complex.norm_exp]
  · apply WithLp.ofLp_injective 2
    funext x
    have hx : x = label (x 0) := (labelEquiv.symm_apply_apply x).symm
    rw [hx,continuousUnitary_apply]
    change crun q (basis (label false)) (label (x 0)) = z * u (label (x 0))
    have eval (c : Bool) : basis (label false) (label c) = if c then 0 else 1 := by
      cases c <;> simp [basis,label,funext_iff]
    have after (c : Bool) :
        crun (hclock ++ pclock (2*t) ++ hclock) (basis (label false)) (label c) =
          (1+Slots.phase c*Complex.exp (((2*t : ℝ) : ℂ)*Complex.I))/2 := by
      rw [crun_append,hclock_action]
      have g (d : Bool) : crun (hclock ++ pclock (2*t)) (basis (label false)) (label d) =
          (if d then Complex.exp (((2*t : ℝ) : ℂ)*Complex.I) else 1)*Slots.scale := by
        rw [crun_append,pclock_action,hclock_action]
        simp [Slots.H,eval]
      simp only [g,Slots.H,ite_true,Bool.false_eq_true,ite_false,one_mul]
      rw [show Slots.scale * (Slots.scale + Slots.phase c *
        (Complex.exp (((2*t : ℝ) : ℂ)*Complex.I) * Slots.scale)) =
        (Slots.scale*Slots.scale)*(1+Slots.phase c*Complex.exp (((2*t : ℝ) : ℂ)*Complex.I)) by ring,
        Slots.scale_sq]
      ring
    rw [show q = _ ++ pclock θ from rfl,crun_append,pclock_action,after]
    cases hb : x 0
    · simp only [Bool.false_eq_true,ite_false,one_mul,Slots.phase]
      rw [exp_half_sum,ct]
      change _ = z*a
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
      have hz : z * Complex.exp ((Complex.arg a : ℂ)*Complex.I) = Complex.exp ((t : ℂ)*Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast [z]
        ring
      change _ = z * (‖a‖ * _)
      rw [mul_left_comm,hz,mul_comm]
    · simp only [ite_true,Slots.phase,neg_one_mul]
      rw [← sub_eq_add_neg,exp_half_sub,st]
      change _ = z*b
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
      have hθ : Complex.exp ((θ : ℂ)*Complex.I) * (-Complex.I) =
          Complex.exp (((Complex.arg b - Complex.arg a : ℝ) : ℂ)*Complex.I) := by
        have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ)*Complex.I) = Complex.I := by
          push_cast
          exact Complex.exp_pi_div_two_mul_I
        rw [show (θ : ℂ)*Complex.I = ((Complex.arg b - Complex.arg a : ℝ) : ℂ)*Complex.I +
          ((Real.pi/2 : ℝ) : ℂ)*Complex.I by dsimp [θ]; push_cast; ring,Complex.exp_add,hI,
          mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,mul_one]
      have hz : Complex.exp (((Complex.arg b - Complex.arg a : ℝ) : ℂ)*Complex.I) *
          Complex.exp ((t : ℂ)*Complex.I) = z * Complex.exp ((Complex.arg b : ℂ)*Complex.I) := by
        rw [← Complex.exp_add,← Complex.exp_add]
        congr 1
        push_cast [z]
        ring
      change _ = z * (‖b‖ * _)
      rw [show Complex.exp ((θ : ℂ)*Complex.I) *
          (Complex.exp ((t : ℂ)*Complex.I) * -Complex.I * (‖b‖ : ℂ)) =
          ((Complex.exp ((θ : ℂ)*Complex.I) * -Complex.I)*Complex.exp ((t : ℂ)*Complex.I)) * ‖b‖ by ring,
        hθ,hz]
      ring

private theorem inner_ket_false (ψ : RegisterKet (Fin 1)) :
    inner ℂ (ket false) ψ = ψ (label false) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,← labelEquiv.symm.sum_comp,Fintype.sum_bool]
  change ψ (label true)*conj (ket false (label true)) +
    ψ (label false)*conj (ket false (label false)) = _
  simp [ket_eval]

private theorem phase_on_basis (θ : ℝ) (b : Bool) :
    crun (pclock θ) (basis (label b)) =
      (if b then Complex.exp ((θ : ℂ)*Complex.I) else 1) • basis (label b) := by
  funext x
  rw [show x = label (x 0) from (labelEquiv.symm_apply_apply x).symm,pclock_action]
  change (if x 0 then _ else 1) * ket b (label (x 0)) =
    (if b then _ else 1) * ket b (label (x 0))
  rw [ket_eval]
  cases b <;> cases x 0 <;> simp

/-- Five native/phase clocks synthesize every one-qubit unitary up to
one unit-modulus global phase, with no private work. -/
theorem one_qubit (U : LocalUnitary 1) :
    ∃ (p : CProgram (Fin 1)) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 5 ∧
      ∀ ψ : Ket (Fin 1), crun p ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  obtain ⟨q,ok,z,hz,d,h⟩ := first_column (U (ket false)) (by simp [ket_norm])
  let Q := continuousUnitary q ok
  let v := Q.symm (z • U (ket true))
  have Qv : Q v = z • U (ket true) := Q.apply_symm_apply _
  have normv : ‖v‖ = 1 := by simp [v,norm_smul,hz,ket_norm]
  have v0 : v (label false) = 0 := by
    rw [← inner_ket_false,← Q.inner_map_map,h,Qv,inner_smul_left,inner_smul_right,
      U.inner_map_map,inner_ket_false,ket_eval]
    simp
  let c := v (label true)
  have hc : ‖c‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have e := norm_sq_coordinates v
    rw [v0,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,normv] at e
    exact e.symm
  have v_eq : v = c • ket true := by
    apply WithLp.ofLp_injective 2
    funext x
    rw [show x = label (x 0) from (labelEquiv.symm_apply_apply x).symm]
    change v (label (x 0)) = c * ket true (label (x 0))
    cases h : x 0 <;> simp [ket_eval,v0,c]
  have ec : Complex.exp ((Complex.arg c : ℂ)*Complex.I) = c := by
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  let p := pclock (Complex.arg c) ++ q
  refine ⟨p,z,nativePhase_append (pclock_supported _) ok,hz,?_,?_⟩
  · have eq : cdepth p = 1+cdepth q := by
      exact List.length_append
    omega
  · intro ψ
    let V : Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1) :=
      (WithLp.linearEquiv 2 ℂ _).toLinearMap.comp
        (U.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
    let T := z • V
    have t_apply (χ : Ket (Fin 1)) : T χ = z • (U (WithLp.toLp 2 χ)).ofLp := rfl
    have onBasis (b : Bool) : crunLinear p (basis (label b)) = T (basis (label b)) := by
      rw [crunLinear_apply,show p = _ ++ q from rfl,crun_append,phase_on_basis]
      cases b
      · simp only [Bool.false_eq_true,ite_false,one_smul]
        have out := congrArg (fun x : RegisterKet (Fin 1) => x.ofLp) h
        rw [continuousUnitary_apply] at out
        rw [t_apply]
        exact out
      · rw [ite_eq_left rfl,ec,← crunLinear_apply,map_smul,crunLinear_apply]
        rw [v_eq,map_smul] at Qv
        have out := congrArg (fun x : RegisterKet (Fin 1) => x.ofLp) Qv
        change c • (continuousUnitary q ok (ket true)).ofLp = _ at out
        rw [continuousUnitary_apply] at out
        rw [t_apply]
        exact out
    have all (χ : Ket (Fin 1)) : crunLinear p χ = T χ := by
      have expn : χ = ∑ b : Bool, χ (label b) • basis (label b) := by
        funext x
        rw [show x = label (x 0) from (labelEquiv.symm_apply_apply x).symm,Fintype.sum_bool]
        change χ (label (x 0)) = χ (label true)*ket true (label (x 0)) +
          χ (label false)*ket false (label (x 0))
        cases x 0 <;> simp [ket_eval]
      nth_rw 1 2 [expn]
      simp only [map_sum,map_smul,onBasis]
    simpa only [crunLinear_apply,t_apply] using all ψ

/-- Two single-wire phases, a parity phase and uncomputation give a
controlled phase on arbitrary kets. -/
def controlledPhase {W : Type} [DecidableEq W] (c t : W) (h : c ≠ t) (θ : ℝ) :
    CProgram W :=
  [⟨[.phase c (θ/2),.phase t (θ/2)],by simp [CGate.support,h]⟩,
    ⟨[.native (.cnot c t h)],by simp⟩,
    ⟨[.phase t (-θ/2)],by simp⟩,
    ⟨[.native (.cnot c t h)],by simp⟩]

theorem controlledPhase_supported {W : Type} [DecidableEq W] (c t : W) (h : c ≠ t) (θ : ℝ) :
    NativePhase (controlledPhase c t h θ) := by
  intro l hl g hg
  simp only [controlledPhase,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
  · rcases hg with rfl | rfl <;> trivial
  all_goals subst g; trivial

theorem controlledPhase_action {W : Type} [DecidableEq W] (c t : W) (h : c ≠ t) (θ : ℝ)
    (ψ : Ket W) (x : W → Bool) :
    crun (controlledPhase c t h θ) ψ x =
      (if x c && x t then Complex.exp ((θ : ℂ)*Complex.I) else 1) * ψ x := by
  let f := flipTargets c {t} x
  have inv : flipTargets c {t} f = x := flipTargets_twice c {t} (by simpa using h) x
  have ft : f t = xor (x t) (x c) := by simp [f,flipTargets]
  change ((if f t then Complex.exp (Complex.I*((-θ/2 : ℝ) : ℂ)) else 1) *
    ((if flipTargets c {t} f t then Complex.exp (Complex.I*((θ/2 : ℝ) : ℂ)) else 1) *
      ((if flipTargets c {t} f c then Complex.exp (Complex.I*((θ/2 : ℝ) : ℂ)) else 1) *
        ψ (flipTargets c {t} f)))) = _
  rw [inv,ft]
  cases hc : x c <;> cases ht : x t <;>
    simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.false_and,
      Bool.true_and,Bool.false_eq_true,ite_true,ite_false,one_mul] <;>
    rw [← mul_assoc,← Complex.exp_add] <;>
    push_cast <;>
    ring_nf <;>
    simp [Complex.exp_zero]

/-- Two independent phases and a controlled phase synthesize every
two-wire diagonal phase pattern up to its phase at the zero word. -/
theorem two_qubit_diagonal (α : Bool → Bool → ℝ) :
    ∃ (p : CProgram (Fin 2)) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 5 ∧
      ∀ ψ x, crun p ψ x = z * Complex.exp ((α (x 0) (x 1) : ℂ)*Complex.I)*ψ x := by
  let a := α true false - α false false
  let b := α false true - α false false
  let c := α true true - α false false - a - b
  let z := Complex.exp (-((α false false : ℂ)*Complex.I))
  let p : CProgram (Fin 2) :=
    [⟨[.phase 0 a,.phase 1 b],by simp [CGate.support]⟩]
      ++ controlledPhase 0 1 (by decide) c
  have ps : NativePhase p := by
    apply nativePhase_append _ (controlledPhase_supported _ _ _ _)
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  refine ⟨p,z,ps,by simp [z,Complex.norm_exp],by change 5 ≤ 5; decide,fun ψ x => ?_⟩
  rw [show p = _ ++ controlledPhase 0 1 (by decide) c from rfl,crun_append,controlledPhase_action]
  change (if x 0 && x 1 then Complex.exp ((c : ℂ)*Complex.I) else 1) *
      ((if x 1 then Complex.exp (Complex.I*(b : ℂ)) else 1) *
        ((if x 0 then Complex.exp (Complex.I*(a : ℂ)) else 1) * ψ x)) =
    z * Complex.exp ((α (x 0) (x 1) : ℂ)*Complex.I)*ψ x
  dsimp only [z]
  rw [← Complex.exp_add]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp only [Bool.false_and,Bool.true_and,
    Bool.false_eq_true,ite_true,ite_false,one_mul]
  · simp
  · congr 1
    congr 1
    dsimp [b]
    push_cast
    ring
  · congr 1
    congr 1
    dsimp [a]
    push_cast
    ring
  · rw [← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 1
    congr 1
    dsimp [c,a,b]
    push_cast
    ring

/-- On the empty register an arbitrary unitary contributes only a
global phase. -/
theorem zero_qubit (U : LocalUnitary 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (Fin 0), ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  let x : Fin 0 → Bool := fun _ => false
  let _ : Unique (Fin 0 → Bool) := ⟨⟨x⟩,fun y => funext fun i => Fin.elim0 i⟩
  let e : RegisterKet (Fin 0) := WithLp.toLp 2 (fun _ => 1)
  have size (v : RegisterKet (Fin 0)) : ‖v‖ = ‖v x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  have he : ‖e‖ = 1 := by rw [size]; exact norm_one
  let c := U e x
  have hc : ‖c‖ = 1 := by change ‖U e x‖ = 1; rw [← size,U.norm_map,he]
  have cn : c ≠ 0 := by intro h; simp [h] at hc
  refine ⟨c⁻¹,by rw [norm_inv,hc,inv_one],fun ψ => ?_⟩
  have eq : WithLp.toLp 2 ψ = ψ x • e := by
    apply WithLp.ofLp_injective 2
    funext y
    have hy : y = x := Unique.uniq _ y
    change ψ y = ψ x * 1
    rw [hy,mul_one]
  funext y
  have hy : y = x := Unique.uniq _ y
  rw [hy,eq,map_smul]
  change ψ x = c⁻¹ * (ψ x * c)
  rw [mul_left_comm,inv_mul_cancel₀ cn,mul_one]

/-- Uniform synthesis for the two arities below the general two-wire case. -/
theorem arity_le_one {k : ℕ} (hk : k ≤ 1) (U : LocalUnitary k) :
    ∃ (p : CProgram (Fin k)) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 5 ∧
      ∀ ψ : Ket (Fin k), crun p ψ = z • (U (WithLp.toLp 2 ψ)).ofLp := by
  interval_cases k
  · obtain ⟨z,hz,h⟩ := zero_qubit U
    exact ⟨[],z,nativePhase_ofNative [],hz,by decide,h⟩
  · exact one_qubit U

end
end DepthReduction.Exact.LocalSynthesis
