module

public import DepthReduction.Exact.CatalyticQFTMaskMultiply
public import DepthReduction.NativeChoi
public import DepthReduction.Exact.CatalyticQFTReadout

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation

noncomputable section

def maskFourierLift (n : ℕ) (ψ : Ket (Fin n)) : Ket (Words n) := fun x =>
  ψ (x ∘ Sum.inl) * wordCharacter n (Slots.scale^n)
    (wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr)

/-- Prepare a Fourier word from a supplied zero register and retain its
input label. The phase uses one clean modular multiplication against the
unchanged gradient. The inverse restores the zero word on this image. -/
theorem native_mask_fourier_prep_sector :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program ((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
        depth p ≤ 1+2*maskProductDepth+Arithmetic.addDepth ∧
        depth (Inverse.compact p) ≤ 4*(1+2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        (∀ ψ : Ket (Fin n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          let input := embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false)))
          run p input = embed (maskFourierLift n ψ) ∧
          run (Inverse.compact p) (embed (maskFourierLift n ψ)) = input) ∧
        ∀ χ : Ket (Words n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          (∃ ξ, run p (embed χ) = embed ξ) ∧
            (∃ ξ, run (Inverse.compact p) (embed χ) = embed ξ) := by
  obtain ⟨C,E,A,B,P,U,M⟩ := mask_product_clean
  obtain ⟨G,H,phase⟩ := native_mask_exponent_phase
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,d,_,w,v,act⟩ := phase n maskProductDepth (maskProductWork C E A B P U n)
    (maskProduct n) (M n)
  let pre := parallel ([] : Program (Fin n)) [Seed.Native.allH n]
  let idleExponent := parallel pre ([] : Program (Fin n))
  let prep := parallel idleExponent ([] : Program (R.Wire ⊕ (Fin n ⊕ S.Wire)))
  let out := prep ++ p
  have dpre : depth prep = 1 := by
    rw [show depth prep = max (depth idleExponent) 0 from parallel_depth _ _,
      show depth idleExponent = max (depth pre) 0 from parallel_depth _ _,
      show depth pre = max 0 1 from parallel_depth _ _]
    rfl
  have dout : depth out ≤ 1+2*maskProductDepth+Arithmetic.addDepth := by
    rw [show depth out = depth prep+depth p by simp [out,depth],dpre]
    omega
  refine ⟨R,S,out,dout,(Inverse.compact_depth_le out).trans (Nat.mul_le_mul_left 4 dout),
    w,v,(fun ψ => ?_),?_⟩
  · let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
      (cleanInput (A := S.Wire) (gradient n))
    let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
    let start := tensor ψ (NativeBank.basis (fun _ : Fin n => false))
    let uniform : Ket (Fin n) := fun _ => Slots.scale^n
    have Hword : run [Seed.Native.allH n] (NativeBank.basis (fun _ : Fin n => false)) = uniform := by
      funext y
      rw [run_singleton,Seed.Native.hadamard_basis]
      simp [Seed.Native.character,Slots.phase,uniform]
    have hi : run prep (embed start) = embed (tensor ψ uniform) := by
      dsimp only [embed,prep]
      rw [parallel_run,run_nil,logical_action]
      dsimp only [start,pre]
      rw [parallel_run,run_nil,Hword]
    have hf : run out (embed start) = embed (maskFourierLift n ψ) := by
      rw [run_append,hi]
      have gradientEq : gradient n =
          wordCharacter n (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) := funext (gradient_character n)
      have h := (act (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) (tensor ψ uniform)).1
      change run p (tensor (cleanInput (tensor ψ uniform)) resources) =
        tensor (cleanInput (maskFourierLift n ψ)) resources
      rw [show resources = tensor (NativeBank.basis (fun _ : R.Wire => false))
        (cleanInput (A := S.Wire) (wordCharacter n (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1))) by
        rw [← gradientEq]]
      rw [h]
      have lifted : maskedExponentPhase n (maskProduct n) (-(-1)) (tensor ψ uniform) =
          maskFourierLift n ψ := by
        funext x
        have exp : wordResidue (wordValue (maskProduct n x)) =
            wordResidue (wordValue (x ∘ Sum.inl))*wordResidue (wordValue (x ∘ Sum.inr)) := by
          unfold maskProduct wordValue
          rw [Equiv.symm_apply_apply,← mask_wordResidue_mul]
        rw [maskedExponentPhase,neg_neg,one_mul,exp]
        simp only [tensor,uniform,maskFourierLift,wordCharacter,maskedCharacter]
        ring
      rw [lifted]
    change run out (embed start) = embed (maskFourierLift n ψ) ∧
      run (Inverse.compact out) (embed (maskFourierLift n ψ)) = embed start
    exact ⟨hf,by rw [← hf,Inverse.compact_cancel]⟩
  · intro χ
    dsimp only
    let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
      (cleanInput (A := S.Wire) (gradient n))
    let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
    let phase := maskedExponentPhase n (maskProduct n)
    have grad : gradient n =
        wordCharacter n (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) := funext (gradient_character n)
    have step (φ : Ket (Words n)) : run out (embed φ) = embed (phase 1 (run pre φ)) := by
      have hinit : run prep (embed φ) = embed (run pre φ) := by
        dsimp only [embed,prep,idleExponent]
        rw [parallel_run,run_nil,logical_action]
      rw [run_append,hinit]
      simpa only [phase,embed,resources,grad,neg_neg] using
        (act (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) (run pre φ)).1
    refine ⟨⟨_,step χ⟩,?_⟩
    have onto : Function.Surjective (linearRun pre) := by
      apply LinearMap.surjective_of_injective
      intro a b eq
      simp only [linearRun_apply] at eq
      simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact pre)) eq
    obtain ⟨ξ,hξ⟩ := onto (phase (-1) χ)
    rw [linearRun_apply] at hξ
    have image := step ξ
    have cancel := maskedExponentPhase_cancel n (maskProduct n) (-1) χ
    rw [neg_neg] at cancel
    rw [hξ] at image
    change run out (embed ξ) = embed (maskedExponentPhase n (maskProduct n) 1
      (maskedExponentPhase n (maskProduct n) (-1) χ)) at image
    rw [cancel] at image
    refine ⟨ξ,?_⟩
    change run (Inverse.compact out) (embed χ) = embed ξ
    rw [← image,Inverse.compact_cancel]

theorem native_mask_fourier_prep :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program ((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
        depth p ≤ 1+2*maskProductDepth+Arithmetic.addDepth ∧
        depth (Inverse.compact p) ≤ 4*(1+2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ ψ : Ket (Fin n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          let input := embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false)))
          run p input = embed (maskFourierLift n ψ) ∧
          run (Inverse.compact p) (embed (maskFourierLift n ψ)) = input := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_fourier_prep_sector
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,d,di,w,v,act,_⟩ := h n
  exact ⟨R,S,p,d,di,w,v,act⟩


theorem maskReversedWord_value (n : ℕ) (x : Fin n → Bool) :
    (wordValue (x ∘ Fin.rev)).toNat = fourierReadoutIndex x := by
  let a := wordValue (x ∘ Fin.rev)
  have bits (i : Fin n) : a.toNat.testBit i.val = x (Fin.rev i) :=
    congrFun ((wordEquiv n).apply_symm_apply (x ∘ Fin.rev)) i
  change a.toNat = _
  rw [← maskBinary_weight n a.toNat a.isLt]
  simp only [bits]
  let e : Equiv.Perm (Fin n) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  rw [← Equiv.sum_comp e (fun j => 2^j.val * (x (Fin.rev j)).toNat)]
  unfold fourierReadoutIndex
  apply Finset.sum_congr rfl
  intro i _
  change 2^(Fin.rev i).val * (x (Fin.rev (Fin.rev i))).toNat = _
  rw [Fin.rev_rev,Fin.val_rev]
  have eindex : n-(i.val+1) = n-1-i.val := by omega
  rw [eindex]
  cases x i <;> simp

theorem maskWordCharacter_exp (n : ℕ) (scale : ℂ) (u : BitVec n) (x : Fin n → Bool) :
    wordCharacter n scale (wordResidue u) x =
      scale * Complex.exp (((2 * Real.pi * (u.toNat : ℝ) *
        ((wordValue x).toNat : ℝ) / 2^n : ℝ) : ℂ)*Complex.I) := by
  have cast : wordResidue u * wordResidue (wordValue x) =
      ((Int.ofNat (u.toNat * (wordValue x).toNat) : ℤ) : ZMod (2^n)) := by
    simp [wordResidue]
  rw [wordCharacter,maskedCharacter,cast,ZMod.stdAddChar_coe]
  congr 2
  push_cast
  rw [show ((Int.ofNat (u.toNat * (wordValue x).toNat) : ℤ) : ℂ) =
    ((u.toNat * (wordValue x).toNat : ℕ) : ℂ) from Int.cast_natCast _,Nat.cast_mul]
  ring

/-- A word from the native Fourier preparation factors into exactly
the single-wire inputs used by the coherent estimator when addressed
in its reversed readout order. -/
theorem maskWordCharacter_readout (n : ℕ) (u : BitVec n) (x : Fin n → Bool) :
    wordCharacter n (Slots.scale^n) (wordResidue u) (x ∘ Fin.rev) =
      ∏ j : Fin n, wireInput (wirePhase u.toNat j) (fun _ => x j) := by
  rw [maskWordCharacter_exp,maskReversedWord_value,← wirePhase_product]
  simp only [wireInput,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]


def maskedAdditiveInput (n : ℕ) (ψ : Ket (Fin n)) : Ket (Words n) := fun x =>
  Slots.scale^n * ψ (wordEquiv n
    (wordValue (x ∘ Sum.inr)-wordValue (x ∘ Sum.inl)))

/-- Prepare the uniform additive mask and update the logical word in
place. The retained mask carries its exact Hadamard normalization. -/
theorem native_mask_additive_superposition :
    ∃ C E, ∀ n, ∃ (R : Paper.Composition.Register) (p : Program (Words n ⊕ R.Wire)),
      depth p ≤ 1+Arithmetic.addDepth ∧
      depth (Inverse.compact p) ≤ 4*(1+Arithmetic.addDepth) ∧
      Fintype.card (Words n ⊕ R.Wire) ≤ Arithmetic.addWidth C E n ∧
      ∀ ψ : Ket (Fin n),
        let input := cleanInput (A := R.Wire)
          (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ)
        let output := cleanInput (A := R.Wire) (maskedAdditiveInput n ψ)
        run p input = output ∧ run (Inverse.compact p) output = input := by
  obtain ⟨C,E,H⟩ := Arithmetic.addition_native
  refine ⟨C,E,fun n => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := H n
  let pre := parallel [Seed.Native.allH n] ([] : Program (Fin n))
  let pad := parallel pre ([] : Program R.Wire)
  let out := pad ++ p
  have dpre : depth pad = 1 := by
    rw [show depth pad = max (depth pre) 0 from parallel_depth _ _,
      show depth pre = max 1 0 from parallel_depth _ _]
    rfl
  have dout : depth out ≤ 1+Arithmetic.addDepth := by
    rw [show depth out = depth pad+depth p by simp [out,depth],dpre]
    exact Nat.add_le_add_left d _
  refine ⟨R,out,dout,(Inverse.compact_depth_le out).trans (Nat.mul_le_mul_left 4 dout),
    w,fun ψ => ?_⟩
  let input := cleanInput (A := R.Wire) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ)
  let goal := cleanInput (A := R.Wire) (maskedAdditiveInput n ψ)
  have f : run out input = goal := by
    dsimp only [out,input,goal,pad,pre]
    rw [run_append,logical_action,parallel_run,run_nil,act]
    apply congrArg cleanInput
    funext x
    let a := wordValue (x ∘ Sum.inl)
    let b := wordValue (x ∘ Sum.inr)
    have e : encode a b = x := by
      funext i
      rcases i with i|i
      · exact congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inl)) i
      · exact congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inr)) i
    rw [← e,Function.comp_apply,SubtractionWrite.subtraction_correct]
    simp only [tensor,run_singleton,Seed.Native.hadamard_basis,Seed.Native.character,
      Bool.false_and,Slots.phase,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one,maskedAdditiveInput]
    change Slots.scale^n * ψ (wordEquiv n (b-a)) =
      Slots.scale^n * ψ (wordEquiv n
        (wordValue (wordEquiv n b)-wordValue (wordEquiv n a)))
    simp only [wordValue,Equiv.symm_apply_apply]
  change run out input = goal ∧ run (Inverse.compact out) goal = input
  exact ⟨f,by rw [← f,Inverse.compact_cancel]⟩


def oddMaskLayout (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|j) <;> rfl
  right_inv := by intro i; cases i using Fin.cases <;> rfl

def oddMaskPrep (n : ℕ) : Program (Fin (n+1)) :=
  (parallel (serial (xGate ())) [Seed.Native.allH n]).map
    (Circuit.Layer.rename (oddMaskLayout n).toEmbedding)

def oddMaskKet (n : ℕ) : Ket (Fin (n+1)) :=
  fun x => if x 0 then Slots.scale^n else 0

/-- Uniform superposition over odd words, in four native clocks. -/
theorem oddMaskPrep_action (n : ℕ) :
    depth (oddMaskPrep n) = 4 ∧
      run (oddMaskPrep n) (NativeBank.basis (fun _ => false)) = oddMaskKet n ∧
      run (Inverse.compact (oddMaskPrep n)) (oddMaskKet n) = NativeBank.basis (fun _ => false) := by
  let e := oddMaskLayout n
  let left := NativeBank.basis (fun _ : Unit => false)
  let right := NativeBank.basis (fun _ : Fin n => false)
  have init : relabel e (tensor left right) = NativeBank.basis (fun _ => false) := by
    funext x
    have eq : (x = fun _ => false) ↔
        ((x ∘ e) ∘ Sum.inl = fun _ => false) ∧ ((x ∘ e) ∘ Sum.inr = fun _ => false) := by
      constructor
      · intro h
        rw [h]
        exact ⟨rfl,rfl⟩
      · rintro ⟨h,g⟩
        funext i
        obtain ⟨j,rfl⟩ := e.surjective i
        rcases j with j|j
        · exact congrFun h j
        · exact congrFun g j
    unfold relabel tensor left right NativeBank.basis
    simp only [eq]
    by_cases h : (x ∘ e) ∘ Sum.inl = (fun _ => false) <;>
      by_cases g : (x ∘ e) ∘ Sum.inr = (fun _ => false) <;> simp [h,g]
  have one : run (serial (xGate ())) left = NativeBank.basis (fun _ => true) := by
    funext x
    rw [run_serial,xGate_act]
    have eq : Function.update x () (!(x ())) = (fun _ => !(x ())) := by
      funext i
      cases i
      simp
    rw [eq]
    have hx : x = (fun _ : Unit => x ()) := funext (fun ⟨⟩ => rfl)
    conv_rhs => rw [hx]
    have ne : (fun _ : Unit => true) ≠ (fun _ : Unit => false) :=
      fun h => Bool.noConfusion (congrFun h ())
    cases x () <;> simp [left,NativeBank.basis,ne,Ne.symm ne]

  have uniform : run [Seed.Native.allH n] right = fun _ => Slots.scale^n := by
    funext y
    rw [run_singleton,Seed.Native.hadamard_basis]
    simp [Seed.Native.character,Slots.phase]
  have f : run (oddMaskPrep n) (NativeBank.basis (fun _ => false)) = oddMaskKet n := by
    rw [← init,oddMaskPrep,rename_run,parallel_run,one,uniform]
    funext x
    have eq : ((x ∘ e) ∘ Sum.inl = fun _ => true) ↔ x 0 = true := by
      constructor
      · exact fun h => congrFun h ()
      · intro h
        funext ⟨⟩
        exact h
    unfold relabel tensor NativeBank.basis oddMaskKet
    simp only [show oddMaskLayout n = e from rfl,eq,ite_mul,one_mul,zero_mul]

  refine ⟨?_,f,by rw [← f,Inverse.compact_cancel]⟩
  change (List.map _ _).length = 4
  rw [List.length_map]
  exact (parallel_depth (serial (xGate ())) [Seed.Native.allH n]).trans rfl


theorem mask_uniform_weight (n : ℕ) : ‖Slots.scale^n‖^2 = (1 : ℝ)/2^n := by
  have sq : (Slots.scale : ℂ)^2 = 1/2 := by rw [pow_two,Slots.scale_sq]
  have h : ‖Slots.scale‖^2 = (1 : ℝ)/2 := by
    rw [← norm_pow,sq]
    norm_num
  rw [norm_pow,← pow_mul,Nat.mul_comm,pow_mul,h,div_pow,one_pow]

/-- Product-phase unmasking changes the Fourier label by exactly the
additive mask. The same calculation works on each mask slice. -/
theorem maskUnmask_character (n : ℕ) (scale : ℂ) (z : ZMod (2^n))
    (ψ : Ket (Fin n)) (x : Words n → Bool) :
    maskedExponentPhase n (maskProduct n) (-1) (tensor ψ (wordCharacter n scale z)) x =
      ψ (x ∘ Sum.inl) * wordCharacter n scale
        (z-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr) := by
  let t := wordResidue (wordValue (x ∘ Sum.inl))
  let v := wordResidue (wordValue (x ∘ Sum.inr))
  have exp : wordResidue (wordValue (maskProduct n x)) = t*v := by
    unfold maskProduct wordValue
    rw [Equiv.symm_apply_apply,← mask_wordResidue_mul]
    rfl
  rw [maskedExponentPhase,exp,neg_one_mul]
  change ZMod.stdAddChar (-(t*v))*(ψ (x ∘ Sum.inl)*maskedCharacter scale z v) =
    ψ (x ∘ Sum.inl)*maskedCharacter scale (z-t) v
  rw [← maskedCharacter_unmask scale (z-t) t v,sub_add_cancel]
  ring

end

end DepthReduction.Exact.CatalyticQFT
