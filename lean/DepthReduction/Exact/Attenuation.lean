module

public import DepthReduction.Exact.ExactCollapse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Exact amplitude adjustment on two fresh work wires -/

@[expose] public section

namespace DepthReduction.Exact.Attenuation

open Circuit NativeBank PhaseGradientBlock
open Paper.Composition (Register)
open scoped ComplexConjugate BigOperators

noncomputable section

/-- A Hadamard, phase, Hadamard sequence on one wire. -/
def sandwich (t : ℝ) : CProgram (Fin 1) :=
  prepare 1 (-t) ++ ofNative [SignedCube.uniformLayer]

theorem sandwich_separated (t : ℝ) : SeparatedClocks (sandwich t) := by
  apply separated_append _ (separated_ofNative _)
  intro l hl
  simp only [prepare,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · exact Or.inl ⟨_,rfl⟩
  · right
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial

def coefficient (t : ℝ) : ℂ := (1 + Complex.exp ((t : ℂ)*Complex.I))/2

theorem sandwich_at_zero (t : ℝ) :
    crun (sandwich t) (basis (fun _ => false)) (fun _ => false) = coefficient t := by
  have inv : unprepare 1 0 = [gradientLayer 1 0, CLayer.ofNative SignedCube.uniformLayer] := by simp [unprepare]
  have noop (ψ : Ket (Fin 1)) : csweep (gradientLayer 1 0).gates ψ = ψ := by
    funext x
    change (if x 0 then Complex.exp (Complex.I * ((-(2^0 : ℝ)*0 : ℝ) : ℂ)) else 1) * ψ x = ψ x
    simp
  rw [sandwich,crun_append]
  change crun (ofNative [SignedCube.uniformLayer]) (crun (prepare 1 (-t)) _) _ = _
  rw [← show ∀ ψ : Ket (Fin 1), crun (unprepare 1 0) ψ =
      crun (ofNative [SignedCube.uniformLayer]) ψ by
    intro ψ
    rw [inv]
    change crun (ofNative [SignedCube.uniformLayer]) (csweep (gradientLayer 1 0).gates ψ) = _
    rw [noop]]
  rw [unprepare_at_zero]
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x => x 0,fun b _ => b,fun x => by funext i; fin_cases i; rfl,fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  have word (b : Bool) : (DyadicCatalysis.wordValue (e.symm b)).toNat = b.toNat := by
    rw [bitvec_toNat_sum]
    have bit (i : Fin 1) :
        (DyadicCatalysis.wordValue (e.symm b)).getLsbD i.val = b := by
      exact congrFun ((DyadicCatalysis.wordEquiv 1).apply_symm_apply (e.symm b)) i
    rw [Fin.sum_univ_one,bit 0]
    cases b <;> rfl
  simp only [prepare_action,word,pow_one,Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,mul_one]
  rw [Fintype.sum_bool]
  have hs : conj Slots.scale = Slots.scale := by
    unfold Slots.scale
    rw [map_div₀,Complex.conj_ofReal,show (starRingEnd ℂ) 2 = 2 from map_ofNat _ _]
  rw [hs,← mul_assoc,← mul_assoc,Slots.scale_sq]
  simp [coefficient,mul_comm,div_eq_mul_inv]
  ring

theorem coefficient_pair (x : ℝ) :
    coefficient (-(2*x)) * coefficient (2*x) = ((Real.cos x : ℂ)^2) := by
  let z : ℂ := (x : ℂ)*Complex.I
  have h1 : Complex.exp (2*z) = Complex.exp z * Complex.exp z := by rw [two_mul,Complex.exp_add]
  have h2 : Complex.exp (-(2*z)) = Complex.exp (-z) * Complex.exp (-z) := by
    rw [show -(2*z) = -z + -z by ring,Complex.exp_add]
  have h3 : Complex.exp (-z) * Complex.exp z = 1 := by rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  have h4 : (Real.cos x : ℂ) = (Complex.exp z + Complex.exp (-z))/2 := by
    rw [Complex.ofReal_cos,Complex.cos]
    simp [z,neg_mul,add_comm]
  rw [h4]
  unfold coefficient
  push_cast
  change (1+Complex.exp (-(2 * (x : ℂ))*Complex.I))/2 *
    ((1+Complex.exp (2*(x : ℂ)*Complex.I))/2) = _
  rw [show -(2 * (x : ℂ))*Complex.I = -(2*z) by dsimp [z]; ring,
    show (2 : ℂ)*(x : ℂ)*Complex.I = 2*z by dsimp [z]; ring,h1,h2]
  linear_combination (Complex.exp (-z) * Complex.exp z - 1) / 4 * h3

variable {L : Type} [DecidableEq L] [Fintype L]

def onWork (t : ℝ) : CProgram (L ⊕ Fin 1) :=
  cplace (Function.Embedding.inl.trans (Equiv.sumComm (Fin 1) L).toEmbedding) (sandwich t)

theorem onWork_separated (t : ℝ) : SeparatedClocks (onWork (L := L) t) :=
  separated_place _ (sandwich_separated t)

theorem onWork_block (t : ℝ) (ψ : Ket L) :
    FreshBlocks.block (crun (onWork t)) ψ = coefficient t • ψ := by
  funext x
  change crun (onWork t) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [onWork,crun_place_split _ (separated_nativePhase (sandwich_separated t))]
  have slice : (fun y : Fin 1 → Bool =>
      cleanInput ψ (Sum.elim y ((Sum.elim x (fun _ => false)) ∘ Equiv.sumComm (Fin 1) L ∘ Sum.inr)
        ∘ (Equiv.sumComm (Fin 1) L).symm)) =
      ψ x • basis (fun _ => false) := by
    funext y
    have eq : (Sum.elim y ((Sum.elim x (fun _ => false)) ∘ Equiv.sumComm (Fin 1) L ∘ Sum.inr)
        ∘ (Equiv.sumComm (Fin 1) L).symm) = Sum.elim x y := by
      funext i
      cases i <;> rfl
    rw [eq]
    by_cases h : y = (fun _ => false)
    · subst y; simp [cleanInput,basis]
    · have h' : ¬ ∀ i, y i = false := fun hz => h (funext hz)
      simp [cleanInput,basis,h,h',Ne.symm h]
  rw [slice,← crunLinear_apply,map_smul,crunLinear_apply]
  change ψ x * crun (sandwich t) (basis (fun _ => false)) (fun _ => false) = coefficient t * ψ x
  rw [sandwich_at_zero,mul_comm]

def halfModule (t : ℝ) : PhysicalBlocks.Module L :=
  ⟨⟨⟨Fin 1,inferInstance,inferInstance⟩,crun (onWork t),
    fun z ψ => by simpa only [crunLinear_apply] using (crunLinear (onWork t)).map_smul z ψ,
    id,fun _ _ => rfl,coefficient t,onWork_block t⟩,onWork t,
    separated_nativePhase (onWork_separated t),fun _ => rfl⟩

/-- The two conjugate sandwiches cancel each other's phase. -/
def rotation (p : ℝ) : PhysicalBlocks.Module L :=
  let t := 2*Real.arccos (Real.sqrt (1/(2*p)))
  (halfModule t).then (halfModule (-t))

theorem rotation_separated (p : ℝ) : SeparatedClocks (rotation (L := L) p).program :=
  PhysicalBlocks.Module.then_separated _ _ (onWork_separated _) (onWork_separated _)

theorem rotation_depth (p : ℝ) : cdepth (rotation (L := L) p).program = 6 := by
  unfold rotation
  rw [PhysicalBlocks.Module.then_depth]
  rfl

theorem rotation_width (p : ℝ) : Fintype.card (rotation (L := L) p).spec.work.Wire = 2 := by
  change Fintype.card (Fin 1 ⊕ Fin 1) = 2
  simp

theorem rotation_amplitude (p : ℝ) (hp : 1/2 ≤ p) :
    (rotation (L := L) p).spec.amplitude = ((1/(2*p) : ℝ) : ℂ) := by
  let v : ℝ := 1/(2*p)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv' : v ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 2*p)).mpr
    linarith
  have a : -1 ≤ Real.sqrt v := by have := Real.sqrt_nonneg v; linarith
  have b : Real.sqrt v ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hv'
  change coefficient (-(2*Real.arccos (Real.sqrt v))) * coefficient (2*Real.arccos (Real.sqrt v)) = (v : ℂ)
  rw [coefficient_pair,Real.cos_arccos a b]
  exact_mod_cast Real.sq_sqrt hv

theorem rotation_zero_block (p : ℝ) (hp : 1/2 ≤ p) (ψ : Ket L) :
    FreshBlocks.block (crun (rotation p).program) ψ = ((1/(2*p) : ℝ) : ℂ) • ψ := by
  rw [show crun (rotation p).program = (rotation p).spec.apply from funext (rotation p).realizes,(rotation p).spec.correct,rotation_amplitude p hp]
  rfl

/-- Realize a half block from a physical block with a real amplitude
of at least one half, and amplify it with the native zero reflection. -/
theorem amplify_real_block :
    ∃ C E, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
      (q : CProgram (L ⊕ A)) (ok : SeparatedClocks q)
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L) (p : ℝ),
      1/2 ≤ p →
      (∀ ψ : ObliviousAA.RegisterKet L, FreshBlocks.block (crun q) ψ.ofLp = (p : ℂ) • (U ψ).ofLp) →
      ∃ (R : Register) (r : CProgram (L ⊕ R.Wire)),
        SeparatedClocks r ∧ CClean r (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth r ≤ 6*(cdepth q+6)+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (L ⊕ R.Wire) ≤ Fintype.card (L ⊕ A)+2+C*(Fintype.card A+7)^E := by
  obtain ⟨C,E,amp⟩ := amplify_separated
  refine ⟨C,E,fun {L A} _ _ _ _ q ok U p hp block => ?_⟩
  let ideal := fun ψ : Ket L => (U (WithLp.toLp 2 ψ)).ofLp
  let m : PhysicalBlocks.Module L :=
    ⟨⟨⟨A,inferInstance,inferInstance⟩,crun q,
      fun z ψ => by simpa only [crunLinear_apply] using (crunLinear q).map_smul z ψ,
      ideal,fun z ψ => by simp [ideal],(p : ℂ),fun ψ => block (WithLp.toLp 2 ψ)⟩,
      q,separated_nativePhase ok,fun _ => rfl⟩
  let r := m.then (rotation p)
  have rs : SeparatedClocks r.program := PhysicalBlocks.Module.then_separated _ _ ok (rotation_separated p)
  have hb (ψ : ObliviousAA.RegisterKet L) : FreshBlocks.block (crun r.program) ψ.ofLp =
      (2⁻¹ : ℂ) • (U ψ).ofLp := by
    rw [show crun r.program = r.spec.apply from funext r.realizes,r.spec.correct]
    change ((rotation (L := L) p).spec.amplitude * (p : ℂ)) • (U ψ).ofLp = _
    rw [rotation_amplitude p hp]
    congr 1
    push_cast
    have ne : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
    field_simp
  obtain ⟨S,u,us,clean,d,w⟩ := amp r.program rs U hb
  refine ⟨r.spec.work.sum S,u,us,clean,?_,?_⟩
  · have eq : cdepth r.program = cdepth q + 6 := by
      rw [PhysicalBlocks.Module.then_depth,rotation_depth]
    rwa [eq] at d
  · have eq : Fintype.card r.spec.work.Wire = Fintype.card A + 2 := by
      change Fintype.card (A ⊕ (rotation (L := L) p).spec.work.Wire) = _
      rw [Fintype.card_sum,rotation_width]
    simp only [Fintype.card_sum] at w ⊢
    rw [eq] at w ⊢
    simpa only [Nat.add_assoc,show 2 + 5 = 7 by decide] using w

/-- Same-wire phase schedules have an exact clean implementation after
one calibration and one amplification, with uniform resource bounds. -/
theorem exact_endpoint_schedule :
    ∃ C E A B C' E' : ℕ, ∀ (k : ℕ) (angles : List ℝ), 2*angles.length ≤ 2^k →
      ∃ (R : Register) (r : CProgram (Unit ⊕ R.Wire)),
        let n := angles.length*(2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k)
        SeparatedClocks r ∧ CClean r (crun (angles.flatMap unitPhase)) ∧
        cdepth r ≤ 6*(angles.length*(35*Manuscript.depthBound+123+Arithmetic.incrementDepth)+6)
          +2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (Unit ⊕ R.Wire) ≤ 1+n+2+C'*(n+7)^E' := by
  obtain ⟨C,E,A,B,H⟩ := endpoint_schedule_separated
  obtain ⟨C',E',amp⟩ := amplify_real_block
  refine ⟨C,E,A,B,C',E',fun k angles hk => ?_⟩
  obtain ⟨R,q,ok,d,w,b⟩ := H k angles
  let target := angles.flatMap unitPhase
  have supported : NativePhase target := by
    intro l hl g hg
    obtain ⟨θ,_,hl⟩ := List.mem_flatMap.mp hl
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    trivial
  let U := continuousUnitary target supported
  let p : ℝ := (1-((2 : ℝ)^k)⁻¹)^angles.length
  have hp : (1/2 : ℝ) ≤ p := by
    have h := success_amplitude_ge_half (M := 2^k) (by positivity) hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  have block (ψ : ObliviousAA.RegisterKet Unit) :
      FreshBlocks.block (crun q) ψ.ofLp = (p : ℂ) • (U ψ).ofLp := by
    rw [b,continuousUnitary_apply]
    simp only [p,target,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_ofNat]
  obtain ⟨S,u,us,clean,du,wu⟩ := amp q ok U p hp block
  refine ⟨S,u,us,?_,?_,?_⟩
  · simpa only [U,target,continuousUnitary_apply,WithLp.ofLp_toLp] using clean
  · exact du.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right d 6)) _)
  · apply wu.trans
    rw [Fintype.card_sum,Fintype.card_unit]
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left w 1) 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right w 7) _))

end
end DepthReduction.Exact.Attenuation
