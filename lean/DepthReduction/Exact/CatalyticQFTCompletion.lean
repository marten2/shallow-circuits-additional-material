module

public import DepthReduction.Exact.CatalyticQFTMaskPhysical
public import DepthReduction.Exact.OrdinarySelect

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit DyadicCatalysis SubtractionPreparation SmallRegister
open scoped InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 4096

/-- Apply the exact Fourier kernel, indexed by computational words. -/
def maskFourierAction (n : ℕ) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  fun y => ∑ x : Fin n → Bool, ψ x *
    wordCharacter n (Slots.scale^n) (wordResidue (wordValue x)) y

private theorem completion_hadamard_zero (n : ℕ) (ψ : Ket (Fin n)) :
    run [Seed.Native.allH n] ψ (fun _ => false) =
      Slots.scale^n * ∑ a : Fin n → Bool, ψ a := by
  classical
  have exp : ψ = ∑ a, ψ a • NativeBank.basis a := by
    funext z
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [← linearRun_apply,exp,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,
    run_singleton,Seed.Native.hadamard_basis,Seed.Native.character,Bool.and_false,
    Slots.phase,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem completion_output_slice (n : ℕ) (ψ : Ket (Fin n)) (y : Fin n → Bool) :
    run (parallel [Seed.Native.allH n] ([] : Program (Fin n))) (maskFourierLift n ψ)
      (Sum.elim (fun _ => false) y) = Slots.scale^n * maskFourierAction n ψ y := by
  rw [show run (parallel [Seed.Native.allH n] ([] : Program (Fin n))) (maskFourierLift n ψ)
      (Sum.elim (fun _ => false) y) =
      run [Seed.Native.allH n] (Spectator.slice (maskFourierLift n ψ) y) (fun _ => false) from
    congrFun (Spectator.parallel_slice _ _ _) _]
  rw [completion_hadamard_zero]
  congr 1

theorem completion_compact_parallel {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : Program I) (q : Program J)
    (χ : Ket I) (ξ : Ket J) :
    run (Inverse.compact (parallel p q)) (tensor χ ξ) =
      tensor (run (Inverse.compact p) χ) (run (Inverse.compact q) ξ) := by
  have onto {A : Type} [Fintype A] [DecidableEq A] (r : Program A) :
      Function.Surjective (linearRun r) := by
    apply LinearMap.surjective_of_injective
    intro x y he
    simp only [linearRun_apply] at he
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact r)) he
  obtain ⟨x,hx⟩ := onto p χ
  obtain ⟨y,hy⟩ := onto q ξ
  rw [linearRun_apply] at hx hy
  rw [← hx,← hy,← parallel_run,Inverse.compact_cancel,
    Inverse.compact_cancel,Inverse.compact_cancel]

/-- Native attenuated Fourier branch for dyadic completion. Testing the
old input and the fresh Hadamard bank at zero gives exactly (F/2^n).
The supplied gradient and both arithmetic workspaces factor out of the
full output before any postselection. -/
theorem native_mask_completion_branch_sector :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program (((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))) ⊕ Fin n)),
        depth p ≤ 2+2*maskProductDepth+Arithmetic.addDepth ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        (∀ ψ : Ket (Fin n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          let blank := NativeBank.basis (fun _ : Fin n => false)
          let post := parallel [Seed.Native.allH n] ([] : Program (Fin n))
          let input := tensor (embed (tensor ψ blank)) blank
          run p input = tensor (embed (run post (maskFourierLift n ψ)))
            (run [Seed.Native.allH n] blank) ∧
          ∀ (y : Fin n → Bool) (η : R.Wire ⊕ (Fin n ⊕ S.Wire) → Bool),
            run p input (Sum.elim (Sum.elim
              (Sum.elim (Sum.elim (fun _ => false) y) (fun _ => false)) η)
              (fun _ => false)) =
            ((2 : ℂ)^n)⁻¹ * maskFourierAction n ψ y * resources η) ∧
        ∀ (χ : Ket (Words n)) (ω : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          ∃ χ' ω', run (Inverse.compact p) (tensor (embed χ) ω) = tensor (embed χ') ω' := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_fourier_prep_sector
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,dp,_,wr,ws,act,sector⟩ := h n
  let post := parallel [Seed.Native.allH n] ([] : Program (Fin n))
  let postPlaced := parallel (parallel post ([] : Program (Fin n)))
    ([] : Program (R.Wire ⊕ (Fin n ⊕ S.Wire)))
  let out := parallel p ([] : Program (Fin n)) ++ parallel postPlaced [Seed.Native.allH n]
  refine ⟨R,S,out,?_,wr,ws,(fun ψ => ?_),?_⟩
  · have d : depth out = depth p + 1 := by
      rw [show depth out = depth (parallel p ([] : Program (Fin n))) +
        depth (parallel postPlaced [Seed.Native.allH n]) by simp [out,depth]]
      rw [parallel_depth,parallel_depth]
      have hp : depth postPlaced = 1 := by
        dsimp only [postPlaced,post]
        rw [parallel_depth,parallel_depth,parallel_depth]
        rfl
      rw [hp]
      simp [depth]
    omega
  · let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
      (cleanInput (A := S.Wire) (gradient n))
    let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
    let blank := NativeBank.basis (fun _ : Fin n => false)
    let input := tensor (embed (tensor ψ blank)) blank
    have complete : run out input = tensor (embed (run post (maskFourierLift n ψ)))
        (run [Seed.Native.allH n] blank) := by
      have prep : run p (embed (tensor ψ blank)) = embed (maskFourierLift n ψ) := (act ψ).1
      dsimp only [out,input]
      rw [run_append,parallel_run,run_nil,prep,parallel_run]
      dsimp only [postPlaced,embed]
      rw [parallel_run,run_nil,logical_action]
    refine ⟨complete,fun y η => ?_⟩
    change run out input _ = _
    rw [complete]
    dsimp only [tensor,embed]
    simp only [Sum.elim_comp_inl,Sum.elim_comp_inr]
    rw [show cleanInput (A := Fin n) (run post (maskFourierLift n ψ))
      (Sum.elim (Sum.elim (fun _ => false) y) (fun _ => false)) =
      run post (maskFourierLift n ψ) (Sum.elim (fun _ => false) y) by simp [cleanInput]]
    rw [completion_output_slice]
    have hs : run [Seed.Native.allH n] blank (fun _ => false) = Slots.scale^n := by
      rw [run_singleton,Seed.Native.hadamard_basis]
      simp [Seed.Native.character,Slots.phase]
    have scale : Slots.scale^n * Slots.scale^n = ((2 : ℂ)^n)⁻¹ := by
      rw [← mul_pow,Slots.scale_sq,one_div,inv_pow]
    rw [hs, ← scale]
    change Slots.scale^n * maskFourierAction n ψ y * resources η * Slots.scale^n =
      (Slots.scale^n * Slots.scale^n) * maskFourierAction n ψ y * resources η
    ring
  · intro χ ω
    dsimp only
    let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
      (cleanInput (A := S.Wire) (gradient n))
    let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
    have postAct : run (Inverse.compact postPlaced) (embed χ) =
        embed (run (Inverse.compact post) χ) := by
      change run (Inverse.compact (parallel (parallel post ([] : Program (Fin n)))
        ([] : Program (R.Wire ⊕ (Fin n ⊕ S.Wire))))) (tensor (cleanInput χ) resources) = _
      rw [completion_compact_parallel]
      simp only [Inverse.compact,run_nil]
      have mid : run (Inverse.compact (parallel post ([] : Program (Fin n)))) (cleanInput χ) =
          cleanInput (run (Inverse.compact post) χ) := by
        rw [clean_tensor,completion_compact_parallel,Inverse.compact,run_nil]
        exact (clean_tensor _).symm
      rw [mid]
    obtain ⟨χ',hχ'⟩ := (sector (run (Inverse.compact post) χ)).2
    refine ⟨χ',run (Inverse.compact [Seed.Native.allH n]) ω,?_⟩
    change run (Inverse.compact out) (tensor (embed χ) ω) = _
    rw [show out = _ from rfl,Inverse.compact_append,run_append,
      completion_compact_parallel,postAct,completion_compact_parallel,hχ']
    rfl

/-- The attenuated native Fourier branch with its original forward
coefficient interface. -/
theorem native_mask_completion_branch :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program (((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))) ⊕ Fin n)),
        depth p ≤ 2+2*maskProductDepth+Arithmetic.addDepth ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ ψ : Ket (Fin n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          let blank := NativeBank.basis (fun _ : Fin n => false)
          let post := parallel [Seed.Native.allH n] ([] : Program (Fin n))
          let input := tensor (embed (tensor ψ blank)) blank
          run p input = tensor (embed (run post (maskFourierLift n ψ)))
            (run [Seed.Native.allH n] blank) ∧
          ∀ (y : Fin n → Bool) (η : R.Wire ⊕ (Fin n ⊕ S.Wire) → Bool),
            run p input (Sum.elim (Sum.elim
              (Sum.elim (Sum.elim (fun _ => false) y) (fun _ => false)) η)
              (fun _ => false)) =
            ((2 : ℂ)^n)⁻¹ * maskFourierAction n ψ y * resources η := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_completion_branch_sector
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,d,wr,ws,act,_⟩ := h n
  exact ⟨R,S,p,d,wr,ws,act⟩

/-- Physical dyadic attenuation using the checked interval dispatcher.
A single positive identity interval and cancelling padding give exactly
(m/2^b) after testing its address and work registers at zero. -/
theorem native_completion_address_block :
    ∃ K C E M : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (b m : ℕ), m ≤ 2^b →
      ∃ (R : Paper.Composition.Register) (p : Program (L ⊕ (Fin (b+1) ⊕ R.Wire))),
        depth p ≤ 420 * Manuscript.depthBound + 1476 ∧
        Fintype.card R.Wire ≤ K*(b+1) + 3 + 3*(2*(b+2))*(C*(b+7)^E) +
          3*(1+2*Fintype.card L)*M ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          (((m : ℂ) / (2 : ℂ)^b)) • ψ := by
  obtain ⟨K,C,E,M,h⟩ := SmallRegister.OrdinarySelect.native_padded_pauli_block
  refine ⟨K,C,E,M,?_⟩
  intro L _ _ b m bound
  let idP : FlagDispatch.RealPauli L := ⟨false,fun _ => false,fun _ => false⟩
  have mass : IntervalSelect.signedMass [((m : ℤ),idP)] ≤ 2^b := by
    simpa [IntervalSelect.signedMass] using bound
  obtain ⟨R,p,d,w,act⟩ := h b [((m : ℤ),idP)] idP mass
  have ident (ψ : Ket L) : SmallRegister.OrdinarySelect.pauliMap idP ψ = ψ := by
    funext x
    simp [SmallRegister.OrdinarySelect.pauliMap,idP,FlagDispatch.RealPauli.signRow,
      Slots.phase,Bank.eval]
  refine ⟨R,p,d,by simpa using w,fun ψ => ?_⟩
  rw [act]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [LinearMap.smul_apply,ident,← Int.cast_smul_eq_zsmul ℂ,Int.cast_natCast,smul_smul]
  congr 1
  exact mul_comm _ _

/-- The address attenuation composes with the attenuated Fourier
circuit. After testing its work, the native completion branch gives
(m/(2^b 2^n)) times the Fourier output with the original gradient. -/
theorem native_mask_weighted_completion_branch :
    ∃ C E A B P U G H K C' E' M, ∀ (n b m : ℕ), m ≤ 2^b →
      ∃ (R S T : Paper.Composition.Register)
        (p : Program ((((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))) ⊕ Fin n) ⊕
          (Fin (b+1) ⊕ T.Wire))),
        depth p ≤ 2+2*maskProductDepth+Arithmetic.addDepth+420*Manuscript.depthBound+1476 ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        Fintype.card T.Wire ≤ K*(b+1) + 3 + 3*(2*(b+2))*(C'*(b+7)^E') +
          3*(1+2*Fintype.card (((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))) ⊕ Fin n))*M ∧
        ∀ (ψ : Ket (Fin n)) (y : Fin n → Bool) (η : R.Wire ⊕ (Fin n ⊕ S.Wire) → Bool),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          let blank := NativeBank.basis (fun _ : Fin n => false)
          let input := tensor (embed (tensor ψ blank)) blank
          let test := Sum.elim (Sum.elim
            (Sum.elim (Sum.elim (fun _ => false) y) (fun _ => false)) η)
            (fun _ => false)
          FreshBlocks.block (run p) input test =
            ((m : ℂ)/(2 : ℂ)^b) * ((2 : ℂ)^n)⁻¹ * maskFourierAction n ψ y * resources η := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_completion_branch
  obtain ⟨K,C',E',M,attenuate⟩ := native_completion_address_block
  refine ⟨C,E,A,B,P,U,G,H,K,C',E',M,fun n b m bound => ?_⟩
  obtain ⟨R,S,p,dp,wr,ws,act⟩ := h n
  let L := (((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))) ⊕ Fin n)
  obtain ⟨T,q,dq,wt,weight⟩ := attenuate (L := L) b m bound
  let out := parallel p ([] : Program (Fin (b+1) ⊕ T.Wire)) ++ q
  refine ⟨R,S,T,out,?_,wr,ws,wt,fun ψ y η => ?_⟩
  · have length : depth out = depth p + depth q := by
      have empty : depth (parallel p ([] : Program (Fin (b+1) ⊕ T.Wire))) = depth p := by
        rw [parallel_depth]
        exact Nat.max_zero _
      simpa only [out,depth,List.length_append] using congrArg (· + depth q) empty
    omega
  dsimp only [FreshBlocks.block, FreshBlocks.projectZero, out]
  rw [run_append,logical_action]
  have hw (φ : Ket L) := weight φ
  dsimp only [FreshBlocks.block, FreshBlocks.projectZero] at hw
  change FreshBlocks.projectZero (run q (cleanInput (run p _))) _ = _
  rw [hw]
  rw [Pi.smul_apply, smul_eq_mul, (act ψ).2 y η]
  ring

/-- The concrete decoder's dyadic address selects exactly the
coefficient required by the physical weighted completion circuit. -/
theorem mask_completion_address_matches (k s : ℕ) (budget : 32*(2*(k+2)+5) ≤ s) :
    let b := 4*((k+2)*(2*s))+2*(k+2)-1
    let p := maskScalar (fourierEstimatorWeight k s)
    ∃ m : ℕ, 4*m ≤ 2^b ∧
      (m : ℂ)/(2 : ℂ)^b * ((2 : ℂ)^(k+2))⁻¹ = 1 - (p : ℂ) := by
  obtain ⟨a,_,_,cap,exactly⟩ := concrete_masked_completion k s budget
  refine ⟨2^(k+2)*(2^(4*((k+2)*(2*s))+2*(k+2)-1)-a),cap,?_⟩
  have eq := congrArg Complex.ofReal exactly
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,maskScalar] using eq

/-- The measured forward block determines the inverse half block
once the inverse zero-work projection has no component orthogonal
to the supplied catalyst sector. -/
theorem inverse_half_of_sector_range {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →ₗᵢ[ℂ] K)
    (Q : K ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (P : K →L[ℂ] K) (Pself : P.adjoint = P)
    (preserve : ∀ x, P (J x) = J x)
    (forward : ∀ x, P (Q (J x)) = (2⁻¹ : ℂ) • J (U x))
    (inverseRange : ∀ x, ∃ y, P (Q.symm (J x)) = J y)
    (x : H) :
    P (Q.symm (J x)) = (2⁻¹ : ℂ) • J (U.symm x) := by
  obtain ⟨y,hy⟩ := inverseRange x
  rw [hy, ← map_smul]
  congr 1
  apply ext_inner_left ℂ
  intro z
  calc
    ⟪z,y⟫_ℂ = ⟪J z,J y⟫_ℂ := (J.inner_map_map _ _).symm
    _ = ⟪J z,Q.symm (J x)⟫_ℂ := by
      rw [← hy, ← ContinuousLinearMap.adjoint_inner_left, Pself, preserve]
    _ = ⟪Q (J z),J x⟫_ℂ := (Q.inner_map_eq_flip _ _).symm
    _ = ⟪P (Q (J z)),J x⟫_ℂ := by
      rw [← Pself, ContinuousLinearMap.adjoint_inner_left, preserve]
    _ = ⟪z,(2⁻¹ : ℂ) • U.symm x⟫_ℂ := by
      rw [forward, inner_smul_left, J.inner_map_map, U.inner_map_eq_flip, inner_smul_right,
        map_inv₀, map_ofNat]


end

end DepthReduction.Exact.CatalyticQFT
