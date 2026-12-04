module

public import DepthReduction.Exact.LocalSynthesis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Exact controlled one-qubit synthesis -/

@[expose] public section

namespace DepthReduction.Exact.ControlledSynthesis

open Circuit NativeBank ObliviousAA LocalSynthesis
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem inner_false (v : RegisterKet (Fin 1)) :
    inner ℂ (ket false) v = v (label false) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,← labelEquiv.symm.sum_comp,Fintype.sum_bool]
  change v (label true)*conj (ket false (label true)) +
    v (label false)*conj (ket false (label false)) = _
  simp [ket_eval]

private theorem expansion (v : RegisterKet (Fin 1)) :
    v = v (label false) • ket false + v (label true) • ket true := by
  apply WithLp.ofLp_injective 2
  funext x
  have e : x = label (x 0) := (labelEquiv.symm_apply_apply x).symm
  conv_lhs => rw [e]
  change v (label (x 0)) = v (label false)*ket false x + v (label true)*ket true x
  conv_rhs => rw [e]
  rw [ket_eval,ket_eval]
  cases x 0 <;> simp

/-- An eigenvector can be made the first basis column. Its orthogonal
complement is one dimensional, giving the second eigenvalue directly. -/
theorem diagonalize (U : LocalUnitary 1) :
    ∃ (q : CProgram (Fin 1)) (ok : NativePhase q) (a b : ℝ), cdepth q = 4 ∧
      ∀ v : RegisterKet (Fin 1),
        (continuousUnitary q ok).symm (U ((continuousUnitary q ok) v)) =
          WithLp.toLp 2 (fun x => Complex.exp (((if x 0 then b else a) : ℝ)*Complex.I)*v x) := by
  let T := U.toLinearEquiv.toLinearMap
  obtain ⟨eigen0,heigen⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv⟩ := heigen.exists_hasEigenvector
  obtain ⟨hv,hne⟩ := Module.End.hasEigenvector_iff.mp hv
  rw [Module.End.mem_eigenspace_iff] at hv
  change U v = eigen0 • v at hv
  let u := (↑‖v‖ : ℂ)⁻¹ • v
  have normu : ‖u‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨q,ok,z,hz,d,hq⟩ := first_column u normu
  let Q := continuousUnitary q ok
  let V := Q.trans (U.trans Q.symm)
  have he : V (ket false) = eigen0 • ket false := by
    change Q.symm (U (Q (ket false))) = _
    have hu : U u = eigen0 • u := by rw [show u = _ • v from rfl,map_smul,hv,smul_comm]
    rw [hq,map_smul,hu,smul_comm,← hq,map_smul,Q.symm_apply_apply]
  have hnorm (v : RegisterKet (Fin 1)) (c : ℂ) (hv : ‖v‖ = 1) (h : V v = c • v) :
      ‖c‖ = 1 := by
    have e := V.norm_map v
    rw [h,norm_smul,hv,mul_one] at e
    exact e
  have hn := hnorm _ _ (ket_norm false) he
  have lne : eigen0 ≠ 0 := by intro h; simp [h] at hn
  let w := V (ket true)
  have w0 : w (label false) = 0 := by
    have h := V.inner_map_map (ket false) (ket true)
    rw [he,inner_smul_left,inner_false,inner_false,ket_eval] at h
    simp only [Bool.false_eq_true,ite_false] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa using lne)
  let eigen1 := w (label true)
  have hw : w = eigen1 • ket true := by
    nth_rw 1 [expansion w]
    rw [w0,zero_smul,zero_add]
  have hn' := hnorm _ _ (ket_norm true) hw
  refine ⟨q,ok,Complex.arg eigen0,Complex.arg eigen1,d,fun v => ?_⟩
  have exp0 : Complex.exp ((Complex.arg eigen0 : ℂ)*Complex.I) = eigen0 := by
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I eigen0
  have exp1 : Complex.exp ((Complex.arg eigen1 : ℂ)*Complex.I) = eigen1 := by
    simpa [hn'] using Complex.norm_mul_exp_arg_mul_I eigen1
  change V v = _
  have hw' : V (ket true) = eigen1 • ket true := hw
  conv_lhs => rw [expansion v,map_add,map_smul,map_smul,he,hw']
  apply WithLp.ofLp_injective 2
  funext x
  rw [show x = label (x 0) from (labelEquiv.symm_apply_apply x).symm]
  change v (label false)*(eigen0*ket false (label (x 0))) +
    v (label true)*(eigen1*ket true (label (x 0))) =
      Complex.exp (((if x 0 then Complex.arg eigen1 else Complex.arg eigen0) : ℝ)*Complex.I)*v (label (x 0))
  rw [ket_eval,ket_eval]
  cases x 0 <;> simp only [Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,exp0,exp1,mul_zero,mul_one,zero_add,add_zero] <;> ring

abbrev PairWires := Fin 1 ⊕ Fin 1

/-- The placed target acts only when the right-hand control is one. -/
def controlledAction (U : LocalUnitary 1) (ψ : Ket PairWires) (x : PairWires → Bool) : ℂ :=
  if x (.inr 0) then
    (U (WithLp.toLp 2 (Spectator.slice ψ (x ∘ Sum.inr)))).ofLp (x ∘ Sum.inl)
  else ψ x

def controlledDiagonal (a b : ℝ) : CProgram PairWires :=
  cplace Function.Embedding.inr (pclock a) ++ controlledPhase (.inr 0) (.inl 0) (by simp) (b-a)

theorem controlledDiagonal_supported (a b : ℝ) : NativePhase (controlledDiagonal a b) :=
  nativePhase_append (nativePhase_place _ (pclock_supported a)) (controlledPhase_supported _ _ _ _)

theorem controlledDiagonal_slice (a b : ℝ) (ψ : Ket PairWires) (r : Fin 1 → Bool) :
    Spectator.slice (crun (controlledDiagonal a b) ψ) r =
      if r 0 then fun l => Complex.exp (((if l 0 then b else a) : ℝ)*Complex.I)*Spectator.slice ψ r l
      else Spectator.slice ψ r := by
  funext l
  let x := Sum.elim l r
  change crun (controlledDiagonal a b) ψ x = _
  rw [controlledDiagonal,crun_append,controlledPhase_action]
  have atRight : crun (cplace Function.Embedding.inr (pclock a)) ψ x =
      (if r 0 then Complex.exp ((a : ℂ)*Complex.I) else 1)*ψ x := by
    let e := Equiv.sumComm (Fin 1) (Fin 1)
    have ee : Function.Embedding.inl.trans e.toEmbedding = (Function.Embedding.inr : Fin 1 ↪ PairWires) :=
      Function.Embedding.ext fun _ => rfl
    rw [← ee,crun_place_split _ (pclock_supported a) e]
    have er : x ∘ e ∘ Sum.inl = label (r 0) := (labelEquiv.symm_apply_apply r).symm
    rw [er,pclock_action]
    have xx : Sum.elim (label (r 0)) (x ∘ e ∘ Sum.inr) ∘ e.symm = x := by
      rw [show label (r 0) = r from labelEquiv.symm_apply_apply r]
      funext j
      cases j <;> rfl
    rw [xx]
  rw [atRight]
  change (if r 0 && l 0 then _ else 1) * _ = _
  cases hr : r 0 <;> cases hl : l 0 <;>
    simp only [hl,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,ite_false,one_mul] <;> try rfl
  rw [← mul_assoc,← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- Controlled single-qubit unitaries have a fourteen-clock bound.
Only the common phase of the synthesized inverse basis change remains. -/
theorem controlled_one_qubit (U : LocalUnitary 1) :
    ∃ (p : CProgram PairWires) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 14 ∧
      ∀ ψ x, crun p ψ x = z * controlledAction U ψ x := by
  obtain ⟨q,ok,a,b,d,diag⟩ := diagonalize U
  let Q := continuousUnitary q ok
  obtain ⟨r,z,okr,hz,dr,hr⟩ := one_qubit Q.symm
  let e : Fin 1 ↪ PairWires := Function.Embedding.inl
  let p := cplace e r ++ controlledDiagonal a b ++ cplace e q
  refine ⟨p,z,nativePhase_append (nativePhase_append (nativePhase_place _ okr)
    (controlledDiagonal_supported a b)) (nativePhase_place _ ok),hz,?_,?_⟩
  · have eq : cdepth p = cdepth r + 5 + cdepth q := by
      simp [p,cdepth,cplace,controlledDiagonal,controlledPhase,pclock]
      omega
    omega
  · intro ψ x
    let l := x ∘ Sum.inl
    let s := x ∘ Sum.inr
    have parts : Sum.elim l s = x := by funext j; cases j <;> rfl
    rw [← parts]
    have act := congrFun (crun_place_slice q ok
      (crun (controlledDiagonal a b) (crun (cplace e r) ψ)) s) l
    change crun p ψ (Sum.elim l s) = _
    change crun (cplace e r ++ controlledDiagonal a b ++ cplace e q) ψ (Sum.elim l s) = _
    rw [crun_append,crun_append]
    change crun (cplace e q) _ (Sum.elim l s) = crun q _ l at act
    rw [act,controlledDiagonal_slice,crun_place_slice r okr,hr]
    let v := Q.symm (WithLp.toLp 2 (Spectator.slice ψ s))
    change crun q (if s 0 then _ else z • v.ofLp) l = _
    by_cases h : s 0 = true
    · rw [ite_eq_left h]
      have eq : (fun y : Fin 1 → Bool =>
          Complex.exp (((if y 0 then b else a) : ℝ)*Complex.I)*(z • v.ofLp) y) =
          z • (Q.symm (U (Q v))).ofLp := by
        have out := congrArg (fun u : RegisterKet (Fin 1) => u.ofLp) (diag v)
        rw [out]
        funext y
        change _ * (z * _) = z * (_ * _)
        ring
      rw [eq,← crunLinear_apply,map_smul,crunLinear_apply,← continuousUnitary_apply q ok,
        Q.apply_symm_apply,Q.apply_symm_apply]
      simp only [controlledAction,Sum.elim_inr,Sum.elim_inl,Function.comp_def,h,ite_true,Pi.smul_apply,smul_eq_mul]
    · rw [ite_eq_right h,← crunLinear_apply,map_smul,crunLinear_apply,← continuousUnitary_apply q ok,
        Q.apply_symm_apply]
      simp only [controlledAction,Sum.elim_inr,Function.comp_def,h,Pi.smul_apply,smul_eq_mul]
      rfl

end
end DepthReduction.Exact.ControlledSynthesis
