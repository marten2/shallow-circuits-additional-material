module

public import DepthReduction.Exact.VasconcelosWideDiagonal
public import DepthReduction.Exact.VasconcelosWideFresh
public import DepthReduction.Exact.VasconcelosBounded
public import DepthReduction.Exact.WideFamilies

/-! # Catalyst-free wide single-qubit synthesis -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWide

open Circuit Manuscript LocalParallel
open VasconcelosWideCircuit VasconcelosWideFresh VasconcelosWideDiagonal
open VasconcelosWideResources VasconcelosWidePlan
open ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open Paper.Composition (Register)

noncomputable section

private abbrev fan (γ : ℝ) (k : ℕ) (ε : ℝ) :=
  synthesisFanout γ k*(synthesisPrecision ε+1 : ℕ)^(1/2+γ)

private abbrev cap (k : ℕ) (ε : ℝ) :=
  synthesisControl k*(synthesisPrecision ε+1 : ℕ)

private abbrev Module (γ : ℝ) (k : ℕ) (ε : ℝ) := FreshBlock (Fin 1) (fan γ k ε) (cap k ε)

private def fits (γ : ℝ) (k : ℕ) (ε : ℝ) (b : Module γ k ε) : Prop :=
  b.error = ε ∧ cdepth b.program ≤ synthesisDepth k ∧
    cgateCount b.program ≤ synthesisGates k*(synthesisPrecision ε+1) ∧
      (Fintype.card b.work.Wire : ℝ) ≤ synthesisAncillary γ k*(synthesisPrecision ε+1 : ℕ)^(1+γ)

private theorem phase_module (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k)
    (fit : (exponent k : ℝ)⁻¹ ≤ γ) (θ ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∃ b : Module γ k ε, fits γ k ε b ∧
      ∀ ψ : RegisterKet (Fin 1), (b.ideal ψ).ofLp = (CGate.phase 0 θ).act ψ.ofLp := by
  let t := θ/2
  let u := Complex.exp ((t : ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  obtain ⟨R,p,allowed,depth,count,width,err⟩ :=
    diagonal_synthesis γ hγ k hk fit u hu ε ε0 ε1
  let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
  have va (ψ : RegisterKet (Fin 1)) : (V ψ).ofLp = (CGate.phase 0 θ).act ψ.ofLp := by
    rw [show (V ψ).ofLp = crun (LocalSynthesis.pclock θ) ψ.ofLp from continuousUnitary_apply ..]
    rfl
  have approx : WideApprox p V.toLinearIsometry ε := by
    refine ⟨(-1 : ℂ)*starRingEnd ℂ u, by simp [hu], fun ψ => ?_⟩
    have h := err ψ
    rw [show Vasconcelos.diagonalRotation u hu ψ = (starRingEnd ℂ u) • V ψ from relative_phase θ ψ,
      map_smul, smul_smul] at h
    exact h
  exact ⟨⟨R,p,allowed,V.toLinearIsometry,ε,approx⟩,⟨rfl,depth,count,width⟩,va⟩

private theorem native_module (γ : ℝ) (k : ℕ) (ε : ℝ) (ε0 : 0 < ε)
    (g : Gate (Fin 1)) (gate : WideAllowed (fan γ k ε) (cap k ε) (.native g)) :
    ∃ b : Module γ k ε, fits γ k ε b ∧
      ∀ ψ : RegisterKet (Fin 1), (b.ideal ψ).ofLp = g.act ψ.ofLp := by
  let R : Register := ⟨Empty,inferInstance,inferInstance⟩
  let l : Layer (Fin 1) := ⟨[g],by simp⟩
  let b : Program (Fin 1) := [l]
  let p := cplace (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ R.Wire) (ofNative b)
  let V := nativeIsometry b
  have ok : Allowed (fan γ k ε) (cap k ε) (ofNative b) := by
    intro a ha j hj
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hj
    exact gate
  have va (ψ : RegisterKet (Fin 1)) : (V ψ).ofLp = g.act ψ.ofLp :=
    funext (nativeIsometry_apply b ψ)
  have approx : WideApprox p V ε := by
    refine ⟨1, norm_one, fun ψ => ?_⟩
    have equal : WithLp.toLp 2 (crun p (cleanEmbedding (Fin 1) R.Wire ψ).ofLp) =
        cleanEmbedding (Fin 1) R.Wire (V ψ) := by
      apply WithLp.ofLp_injective 2
      rw [show (cleanEmbedding (Fin 1) R.Wire ψ).ofLp = cleanInput ψ.ofLp from
        funext (cleanEmbedding_apply ψ), show p = _ from rfl, idle_clean]
      have h : crun (ofNative b) ψ.ofLp = (V ψ).ofLp := (va ψ).symm
      rw [h]
      exact (show (cleanEmbedding (Fin 1) R.Wire (V ψ)).ofLp = cleanInput (V ψ).ofLp from
        funext (cleanEmbedding_apply (V ψ))).symm
    rw [equal,one_smul,sub_self,norm_zero]
    positivity
  refine ⟨⟨R,p,allowed_place _ ok,V,ε,approx⟩,⟨rfl,?_,?_,?_⟩,va⟩
  · change 1 ≤ synthesisDepth k
    unfold synthesisDepth
    omega
  · change 1 ≤ synthesisGates k*(synthesisPrecision ε+1)
    exact Nat.mul_pos (by unfold synthesisGates; positivity) (by omega)
  · change (Fintype.card Empty : ℝ) ≤ _
    simp only [Fintype.card_empty,Nat.cast_zero]
    unfold synthesisAncillary
    positivity

private theorem module_for (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k)
    (fit : (exponent k : ℝ)⁻¹ ≤ γ) (g : CGate (Fin 1)) (source : g.NativePhase)
    (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∃ b : Module γ k ε, fits γ k ε b ∧
      ∀ ψ : RegisterKet (Fin 1), (b.ideal ψ).ofLp = g.act ψ.ofLp := by
  have phases := fun θ => phase_module γ hγ k hk fit θ ε ε0 ε1
  cases g with
  | phase j θ =>
    have j0 : j = 0 := Fin.eq_zero j
    subst j
    exact phases θ
  | «local» | mcx | cnz => exact False.elim source
  | native g =>
    cases g with
    | H j => exact native_module γ k ε ε0 (.H j) trivial
    | S j => exact native_module γ k ε ε0 (.S j) trivial
    | cnot s t ne => exact (ne ((Fin.eq_zero s).trans (Fin.eq_zero t).symm)).elim
    | fanout s ts no =>
      have none : ts = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j h
        have same : j = s := (Fin.eq_zero j).trans (Fin.eq_zero s).symm
        exact no (same ▸ h)
      subst ts
      apply native_module γ k ε ε0 (.fanout s ∅ no)
      simp only [WideAllowed,Finset.card_empty,Nat.cast_zero]
      dsimp [fan, synthesisFanout]
      positivity
    | T j =>
      have j0 : j = 0 := Fin.eq_zero j
      subst j
      let θ := Complex.arg eighthRoot
      have hunit : ‖eighthRoot‖ = 1 := by
        have e : ‖eighthRoot‖^2 = 1 := by rw [← norm_pow,root_sq,Complex.norm_I]
        nlinarith [norm_nonneg eighthRoot]
      have hθ : Complex.exp ((θ : ℂ)*Complex.I) = eighthRoot := by
        simpa [θ,hunit] using Complex.norm_mul_exp_arg_mul_I eighthRoot
      obtain ⟨b,hb,act⟩ := phases θ
      refine ⟨b,hb,fun ψ => (act ψ).trans ?_⟩
      funext x
      change (if x 0 then Complex.exp (Complex.I*(θ : ℂ)) else 1)*ψ.ofLp x =
        (if x 0 then eighthRoot else 1)*ψ.ofLp x
      rw [mul_comm Complex.I,hθ]

private theorem modules (γ : ℝ) (hγ : 0 < γ) (k : ℕ) (hk : 1 ≤ k)
    (fit : (exponent k : ℝ)⁻¹ ≤ γ) (gs : List (CGate (Fin 1)))
    (source : ∀ g ∈ gs, g.NativePhase) (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∃ bs : List (Module γ k ε), bs.length = gs.length ∧ (∀ b ∈ bs, fits γ k ε b) ∧
      ∀ ψ : RegisterKet (Fin 1), (FreshBlock.idealRun bs ψ).ofLp = csweep gs ψ.ofLp := by
  induction gs with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨b,h,act⟩ := module_for γ hγ k hk fit g (source g List.mem_cons_self) ε ε0 ε1
    obtain ⟨bs,len,hs,tail⟩ := ih (fun a ha => source a (List.mem_cons_of_mem _ ha))
    refine ⟨b::bs,by simp [len],?_ ,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hs a ha
    · intro ψ
      change (FreshBlock.idealRun bs (b.ideal ψ)).ofLp = csweep gs (g.act ψ.ofLp)
      rw [tail,act]

/-- The Phase 6A.2 wide compiler. The depth constant depends only on
`γ`. All wires other than the logical qubit start at zero. -/
@[no_expose] def wide (γ : ℝ) (hγ : 0 < γ) (γ1 : γ < 1) : Manuscript.VasconcelosWide γ := by
  let choice := choose_levels hγ
  let k := Classical.choose choice
  have hk : 1 ≤ k := (Classical.choose_spec choice).1
  have fit : (exponent k : ℝ)⁻¹ ≤ γ := (Classical.choose_spec choice).2
  refine {
    gammaPositive := hγ
    gammaSmall := γ1
    ancillaryConstant := 5*synthesisAncillary γ k*(4 : ℝ)^(1+γ)
    fanoutConstant := synthesisFanout γ k*(4 : ℝ)^(1/2+γ)
    controlConstant := 4*synthesisControl k
    depthConstant := 5*synthesisDepth k
    gateConstant := 20*synthesisGates k
    synthesize := ?_ }
  intro U ε ε0 ε1
  let δ := ε/5
  let P := synthesisPrecision ε+1
  let pδ := synthesisPrecision δ+1
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δ1 : δ < 1 := by dsimp [δ]; linarith
  have pr := synthesisPrecision_div_five ε ε0
  have sp : pδ ≤ 4*P := by dsimp [pδ,P,δ]; omega
  have spr : (pδ : ℝ) ≤ 4*(P : ℝ) := by exact_mod_cast sp
  obtain ⟨gs,z,ok,hz,lg,sem⟩ := VasconcelosEuler.one_qubit_flat U
  obtain ⟨bs,len,each,acts⟩ := modules γ hγ k hk fit gs ok δ δ0 δ1
  have hlen : bs.length ≤ 5 := len.trans_le lg
  have hlenR : (bs.length : ℝ) ≤ 5 := by exact_mod_cast hlen
  obtain ⟨A,q,allowed,approx,D,W,G⟩ := FreshBlock.schedule bs
  have count : cgateCount q ≤ bs.length*(synthesisGates k*pδ) := by
    rw [G]
    simpa using List.sum_le_length_nsmul (bs.map (fun b => cgateCount b.program))
      (synthesisGates k*pδ) (by simpa using fun b hb => (each b hb).2.2.1)
  have depth : cdepth q ≤ bs.length*synthesisDepth k := by
    rw [D]
    simpa using List.sum_le_length_nsmul (bs.map (fun b => cdepth b.program))
      (synthesisDepth k) (by simpa using fun b hb => (each b hb).2.1)
  have widths : (Fintype.card A.Wire : ℝ) ≤
      (bs.length : ℝ)*synthesisAncillary γ k*(pδ : ℝ)^(1+γ) := by
    rw [W]
    push_cast
    have member (b : Module γ k δ) (hb : b ∈ bs) :
        (Fintype.card b.work.Wire : ℝ) ≤ synthesisAncillary γ k*(pδ : ℝ)^(1+γ) :=
      (each b hb).2.2.2
    simpa [mul_assoc,Function.comp_def] using List.sum_le_length_nsmul
      (bs.map (fun b => (Fintype.card b.work.Wire : ℝ))) (synthesisAncillary γ k*(pδ : ℝ)^(1+γ))
      (fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; exact member b hb)
  have err : (bs.map (fun b => b.error)).sum ≤ ε := calc
    _ ≤ (bs.length : ℝ)*δ := by
      simpa using List.sum_le_length_nsmul (bs.map (fun b => b.error)) δ
        (by simpa using fun b hb => (each b hb).1.le)
    _ ≤ 5*δ := mul_le_mul_of_nonneg_right hlenR δ0.le
    _ = _ := by dsimp [δ]; ring
  have pow_bound (t : ℝ) (ht : 0 ≤ t) :
      (pδ : ℝ)^t ≤ (4 : ℝ)^t*(P : ℝ)^t := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (by positivity : (0 : ℝ) ≤ P)]
    exact Real.rpow_le_rpow (by positivity) spr ht
  have fan_bound : fan γ k δ ≤ (synthesisFanout γ k*(4 : ℝ)^(1/2+γ))*(P : ℝ)^(1/2+γ) := by
    change synthesisFanout γ k*(pδ : ℝ)^(1/2+γ) ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left (pow_bound _ (by positivity))
    unfold synthesisFanout
    positivity
  have cap_bound : cap k δ ≤ (4*synthesisControl k)*(P : ℝ) := by
    change synthesisControl k*(pδ : ℝ) ≤ _
    rw [mul_comm 4, mul_assoc]
    apply mul_le_mul_of_nonneg_left spr
    unfold synthesisControl
    positivity
  obtain ⟨phase,hphase,acc⟩ := approx
  have ideal (ψ : RegisterKet (Fin 1)) : FreshBlock.idealRun bs ψ = z • U ψ := by
    apply WithLp.ofLp_injective 2
    rw [acts, sem, WithLp.toLp_ofLp]
    rfl
  refine ⟨A,q,⟨phase*z,by simp [hphase,hz],?_⟩,
    allowed_weaken allowed (by simpa [P] using fan_bound) (by simpa [P] using cap_bound),?_,depth.trans (Nat.mul_le_mul_right _ hlen),?_⟩
  · intro ψ
    have h := acc ψ
    rw [ideal ψ,map_smul,smul_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  · change (Fintype.card A.Wire : ℝ) ≤
      5*synthesisAncillary γ k*(4 : ℝ)^(1+γ)*(P : ℝ)^(1+γ)
    calc
      _ ≤ (5 : ℝ)*synthesisAncillary γ k*((4 : ℝ)^(1+γ)*(P : ℝ)^(1+γ)) :=
        widths.trans (mul_le_mul (mul_le_mul_of_nonneg_right hlenR (by unfold synthesisAncillary; positivity))
          (pow_bound _ (by positivity)) (by positivity) (by unfold synthesisAncillary; positivity))
      _ = _ := by ring
  · change cgateCount q ≤ _
    calc
      _ ≤ 5*(synthesisGates k*(4*P)) := count.trans
        (Nat.mul_le_mul hlen (Nat.mul_le_mul_left _ sp))
      _ = _ := by ring

open ObliviousAA LocalNormalization ChannelComparison SharpenedApprox
open scoped Nat

/-- The two-local shallow family with the wide synthesis premise
discharged. The source gate and precision budgets are unchanged. -/
theorem wide_shallow_family {γ : ℝ} (hγ : 0 < γ) (γ1 : γ < 1) (j : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ (p : CProgram (Fin n)), (∀ l ∈ p, l.Local 2) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      (max 1 ((2*replacementDepth)*cgateCount p) : ℕ) / (ε : ℝ) ≤ ((n : ℝ)+2)^j →
      let T := (n+2).log2
      let k := max (3*(GeneralizedParallel.generalizedDepth*(wide γ hγ γ1).depthConstant)) 1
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
          Assembly.mainPolynomial ((n+2)^(j+2*B+2)) (n+2) * (n+2)^Assembly.mainExponent :=
  SharpenedApprox.wide_shallow_family (wide γ hγ γ1) j

/-- The logarithmic-depth two-local family with the wide synthesis
premise discharged and the same reduced depth and width bounds. -/
theorem wide_qnc_one {γ : ℝ} (hγ : 0 < γ) (γ1 : γ < 1) (j d : ℕ) :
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
            (n+2)^Assembly.mainExponent) :=
  SharpenedApprox.wide_qnc_one (wide γ hγ γ1) j d

end
end DepthReduction.Exact.VasconcelosWide
