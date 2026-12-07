module

public import DepthReduction.Exact.VasconcelosAddress
public import DepthReduction.Exact.VasconcelosReflection
public import DepthReduction.Exact.LocalSynthesis

/-! # Catalyst-free bounded-arity diagonal synthesis -/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

open Circuit FanoutExpansion Manuscript
open SmallRegister SmallRegister.IntervalSelect
open scoped ComplexConjugate

noncomputable section

private theorem ordinary_serial_of {W : Type} [DecidableEq W] (gs : List (Gate W))
    (h : ∀ g ∈ gs, IsOrdinary g) : OrdinaryProgram (serial gs) := by
  intro l hl g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  exact h _ ha

private def baseline {W : Type} [DecidableEq W] (w : W) : Program W :=
  serial ([Gate.S w] ++ xGate w ++ [Gate.S w] ++ xGate w ++ zGate w)

private theorem baseline_ok {W : Type} [DecidableEq W] (w : W) :
    OrdinaryProgram (baseline w) := by
  apply ordinary_serial_of
  intro g hg
  simp [xGate,zGate] at hg
  aesop (add simp IsOrdinary)

private theorem baseline_action {W : Type} [DecidableEq W] (w : W) (ψ : Ket W) (x : W → Bool) :
    run (baseline w) ψ x = Complex.I * Slots.phase (x w) * ψ x := by
  simp only [baseline,run_serial,sweep_append,zGate_act,xGate_act,sweep_cons,sweep_nil,
    Gate.act,Function.update_self,Function.update_idem]
  cases h : x w <;> simp [Slots.phase, ← h, Function.update_eq_self]

private def minusIControl {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s) : Program W :=
  serial [.S f,.S f,.S f] ++ czLayers f s ne

private theorem minusIControl_ok {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s) :
    OrdinaryProgram (minusIControl f s ne) := by
  apply ordinary_append <;> apply ordinary_serial_of <;> intro g hg <;> simp at hg <;>
    aesop (add simp IsOrdinary)

private def conditionPhase (b c : Bool) : ℂ :=
  if b then (-Complex.I)*Slots.phase c else 1

private theorem minusIControl_action {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s)
    (ψ : Ket W) (x : W → Bool) :
    run (minusIControl f s ne) ψ x = conditionPhase (x f) (x s) * ψ x := by
  simp only [minusIControl,run_append,czLayers_act,run_serial,sweep_cons,sweep_nil,Gate.act]
  cases x f <;> cases x s <;>
    simp [conditionPhase,Slots.phase,← mul_assoc,← pow_two,Complex.I_sq]

private theorem select_phases (a b c d n : ℕ) (range : n < a+b+c+d)
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    select (diagonalMap 1) (diagonalBank a b c d) n ψ x =
      Slots.phase (decide (n<a)) *
        (conditionPhase (decide (n<a+b)) (x 0) *
          (Slots.phase (decide (n<a+b+c)) * (Complex.I * Slots.phase (x 0) * ψ x))) := by
  by_cases h₀ : n < a
  · have h₁ : n < a+b := by omega
    have h₂ : n < a+b+c := by omega
    cases hx : x 0 <;>
      simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
        h₀,h₁,h₂,← mul_assoc,← pow_two,Complex.I_sq]
  · by_cases h₁ : n < a+b
    · have h₁' : n-a < b := by omega
      have h₂ : n < a+b+c := by omega
      cases hx : x 0 <;>
        simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
          h₀,h₁,h₁',h₂,← mul_assoc,← pow_two,Complex.I_sq]
    · have h₁' : ¬ n-a < b := by omega
      by_cases h₂ : n < a+b+c
      · have h₂' : n-a-b < c := by omega
        cases hx : x 0 <;>
          simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
            h₀,h₁,h₁',h₂,h₂',hx,← mul_assoc]
      · have h₂' : ¬ n-a-b < c := by omega
        have h₃' : n-a-b-c < d := by omega
        cases hx : x 0 <;>
          simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
            h₀,h₁,h₁',h₂,h₂',h₃',hx]

/-- The three nested comparisons implement the four source intervals
without a branch-dependent phase. The comparison scratch and flag are
shared sequentially and returned to zero. -/
theorem native_interval_dispatch (d a b c k : ℕ) (tot : a+b+c+k = 2^(2^d)) :
    let m := 2^d
    let W := Fin 1 ⊕ Fin m
    ∃ q : Program (W ⊕ (Unit ⊕ VasconcelosCompare.Scratch d)),
      OrdinaryProgram q ∧ depth q ≤ 3870*(d+1)+28 ∧ gateCount q ≤ 7740*m+28 ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (dispatch (fun x =>
        select (diagonalMap 1) (diagonalBank a b c k) (IntervalFlags.addressValue m x)) ψ) := by
  let m := 2^d
  let W := Fin 1 ⊕ Fin m
  let R := VasconcelosCompare.Scratch d
  let f : W ⊕ Unit := .inr ()
  let data : W := .inl 0
  let s : W ⊕ Unit := .inl data
  have ne : f ≠ s := by simp [f,s]
  let z := serial (zGate f)
  let tz := minusIControl f s ne
  have oz : OrdinaryProgram z := by
    apply ordinary_serial_of
    intro g hg
    have h : g = Gate.S f := by simpa [zGate] using hg
    subst g
    trivial
  have zact (ψ : Ket (W ⊕ Unit)) x :
      run z ψ x = Slots.phase (x f) * ψ x := by
    rw [show z = _ from rfl, run_serial, zGate_act]
  obtain ⟨p0, op0, dp0, cp0, ap0⟩ := VasconcelosCompare.less_than_address_with_data (L := Fin 1) d a
  obtain ⟨p1, op1, dp1, cp1, ap1⟩ := VasconcelosCompare.less_than_address_with_data (L := Fin 1) d (a+b)
  obtain ⟨p2, op2, dp2, cp2, ap2⟩ := VasconcelosCompare.less_than_address_with_data (L := Fin 1) d (a+b+c)
  obtain ⟨q0, oq0, dq0, cq0, aq0⟩ := apply_flag_phase p0 z op0 oz _ _ ap0 zact
  obtain ⟨q1, oq1, dq1, cq1, aq1⟩ := apply_flag_phase p1 tz op1 (minusIControl_ok f s ne)
    _ _ ap1 (minusIControl_action f s ne)
  obtain ⟨q2, oq2, dq2, cq2, aq2⟩ := apply_flag_phase p2 z op2 oz _ _ ap2 zact
  let pre := parallel (baseline data) ([] : Program (Unit ⊕ R))
  let q := pre ++ q2 ++ q1 ++ q0
  have dp : depth pre = 12 := (parallel_depth _ _).trans rfl
  have cp : gateCount pre = 12 := by rw [show pre = _ from rfl, gateCount_parallel]; rfl
  have dz : depth z = 2 := rfl
  have cz : gateCount z = 2 := rfl
  have dt : depth tz = 6 := rfl
  have ct : gateCount tz = 6 := rfl
  refine ⟨q,ordinary_append (ordinary_append (ordinary_append
    (ordinary_parallel _ _ (baseline_ok data) (by simp [OrdinaryProgram])) oq2) oq1) oq0,?_,?_,?_⟩
  · simp only [q, depth,List.length_append] at dp dp0 dp1 dp2 dq0 dq1 dq2 dz dt ⊢
    omega
  · simp only [q, m, gateCount_append]
    omega
  · intro ψ
    simp only [q, run_append, pre, logical_action, aq2, aq1, aq0]
    apply congrArg cleanInput
    funext x
    let n := IntervalFlags.addressValue m (x ∘ Sum.inr)
    have hn : n < a+b+c+k := tot ▸ IntervalFlags.addressValue_lt m _
    have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
    rw [baseline_action]
    change _ = select (diagonalMap 1) (diagonalBank a b c k) n
      (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
    rw [select_phases a b c k n hn]
    simp only [Spectator.slice, hx]
    rfl

/-- Bounded native synthesis of a determinant-one diagonal rotation from
zero ancillas, with full output error and no supplied catalyst. -/
theorem bounded_diagonal_synthesis (u : ℂ) (hu : ‖u‖ = 1) (ε : ℝ)
    (ε0 : 0 < ε) (ε1 : ε < 1) :
    let precision := synthesisPrecision ε
    ∃ (A : Paper.Composition.Register) (q : Program (Fin 1 ⊕ A.Wire)),
      CleanApprox q (diagonalRotation u hu).toLinearIsometry.toContinuousLinearMap ε ∧
      OrdinaryProgram q ∧
      Fintype.card A.Wire ≤ 660*(precision+1) ∧
      depth q ≤ 101184*(Nat.clog 2 (precision+2)+1) ∧
      gateCount q ≤ 1178736*(precision+1) := by
  let pr := synthesisPrecision ε
  let d := Nat.clog 2 (pr+6)
  let m := 2^d
  have enough : pr+6 ≤ m := Nat.le_pow_clog (by decide : 1 < 2) _
  have cpos : 0 < d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp; omega)
  have sm : m ≤ 2*(pr+6) := by
    have hs := Nat.pow_pred_clog_lt_self 2 (show 1 < pr+6 by omega)
    have hm : m = 2^(d-1)*2 := by
      unfold m
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    change 2^(d-1) < pr+6 at hs
    omega
  have cd : d ≤ Nat.clog 2 (pr+2)+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add, show 2^2 = 4 by decide]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (pr+2)
    omega
  have ml : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  obtain ⟨a,b,c,k,tot,near⟩ := dyadic_weights_precision_of_le ε ε0 u hu m enough
  obtain ⟨p,op,dp,gp,ap⟩ := native_interval_dispatch d a b c k tot
  let R := Unit ⊕ VasconcelosCompare.Scratch d
  have act ψ : FreshBlocks.block (run p) ψ = dispatch (fun w : Fin m → Bool =>
      select (diagonalMap 1) (diagonalBank a b c k) (IntervalFlags.addressValue m w)) ψ := by
    unfold FreshBlocks.block
    rw [ap]
    funext x
    simp [FreshBlocks.projectZero, cleanInput,Function.comp_def,m]
  obtain ⟨B,q,acc,oq,dq,gq,wq⟩ := bounded_synthesize_from_dispatch p op a b c k tot act u hu ε ε1.le near
  have hR := VasconcelosCompare.scratch_card d
  have hwork : m + Fintype.card R+1 = 5*m := by
    simp only [R, Fintype.card_sum, Fintype.card_unit]
    change Fintype.card (VasconcelosCompare.Scratch d) + 2 = 4*m at hR
    omega
  have workClog : Nat.clog 2 (5*m) ≤ d+3 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add, show 2^3 = 8 by decide]
    change 5*m ≤ m*8
    omega
  let A : Paper.Composition.Register := ⟨(Fin m ⊕ R) ⊕ B.Wire,inferInstance,inferInstance⟩
  refine ⟨A,q,acc,oq,?_,?_,?_⟩
  · change Fintype.card ((Fin m ⊕ R) ⊕ B.Wire) ≤ 660*(pr+1)
    change Fintype.card ((Fin m ⊕ R) ⊕ B.Wire) ≤ 11*(m+Fintype.card R+1) at wq
    rw [hwork] at wq
    omega
  · change depth q ≤ 101184*(Nat.clog 2 (pr+2)+1)
    change depth q ≤ 6*depth p + 2580*(Nat.clog 2 (m+Fintype.card R+1)+1)+20 at dq
    rw [hwork] at dq
    calc
      _ ≤ 6*depth p + 2580*(Nat.clog 2 (5*m)+1)+20 := dq
      _ ≤ 6*(3870*(d+1)+28)+2580*(d+3+1)+20 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ dp)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right workClog 1))) _
      _ ≤ 33728*(d+1) := by omega
      _ ≤ 33728*(3*(Nat.clog 2 (pr+2)+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← Nat.mul_assoc]
  · change gateCount q ≤ 1178736*(pr+1)
    change gateCount q ≤ 6*gateCount p + 10320*(m+Fintype.card R+1)+12*m+8 at gq
    rw [hwork] at gq
    omega

open ObliviousAA (RegisterKet cleanEmbedding)

/-- A phase gate used by the exact Euler normalizer is a determinant-one
diagonal rotation up to the same scalar on both basis states. -/
theorem bounded_phase_synthesis (θ ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    let precision := synthesisPrecision ε
    let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
    ∃ (A : Paper.Composition.Register) (q : Program (Fin 1 ⊕ A.Wire)),
      CleanApprox q V.toLinearIsometry.toContinuousLinearMap ε ∧ OrdinaryProgram q ∧
      Fintype.card A.Wire ≤ 660*(precision+1) ∧
      depth q ≤ 101184*(Nat.clog 2 (precision+2)+1) ∧
      gateCount q ≤ 1178736*(precision+1) := by
  let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
  let t := (θ/2 : ℝ)
  let u := Complex.exp ((t : ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have eul : conj u * Complex.exp ((θ : ℂ)*Complex.I) = u := by
    rw [show conj u = Complex.exp (-((t : ℂ)*Complex.I)) from by
      dsimp only [u]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]]
    rw [← Complex.exp_add]
    congr 1
    dsimp [t]
    push_cast
    ring
  let U := diagonalRotation u hu
  have act (ψ : RegisterKet (Fin 1)) : U ψ = conj u • V ψ := by
    apply WithLp.ofLp_injective 2
    funext x
    rw [diagonalRotation_apply]
    change diagonalCoefficient u x * ψ.ofLp x = conj u * (V ψ).ofLp x
    rw [show x = LocalSynthesis.label (x 0) from
      (LocalSynthesis.labelEquiv.symm_apply_apply x).symm]
    have hv : (V ψ).ofLp = crun (LocalSynthesis.pclock θ) ψ.ofLp := continuousUnitary_apply ..
    rw [hv, LocalSynthesis.pclock_action]
    cases x 0 <;> simp [diagonalCoefficient, LocalSynthesis.label, ← mul_assoc, eul]
  obtain ⟨A,q,hq,oq,wq,dq,gq⟩ := bounded_diagonal_synthesis u hu ε ε0 ε1
  refine ⟨A,q,?_,oq,wq,dq,gq⟩
  obtain ⟨z,hz,h⟩ := hq
  let J := (cleanEmbedding (Fin 1) A.Wire).toContinuousLinearMap
  have coeff : J.comp U.toLinearIsometry.toContinuousLinearMap =
      conj u • J.comp V.toLinearIsometry.toContinuousLinearMap := by
    ext ψ : 1
    change J (U ψ) = conj u • J (V ψ)
    rw [act, map_smul]
  change ‖(nativeIsometry q).toContinuousLinearMap.comp J -
    z • J.comp U.toLinearIsometry.toContinuousLinearMap‖ ≤ ε at h
  rw [coeff, smul_smul] at h
  exact ⟨z * conj u, by rw [norm_mul, hz, Complex.norm_conj, hu, one_mul], h⟩

end
end DepthReduction.Exact.Vasconcelos
