module

public import DepthReduction.Exact.CatalyticQFTMaskProjection
public import DepthReduction.Exact.CatalyticQFTCoherent

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis
open ObliviousAA (RegisterKet)
open scoped InnerProductSpace

noncomputable section

set_option synthInstance.maxSize 4096

local instance maskAcceptsWordsDecidable (n : ℕ) (x : QuotientInput n → Bool)
    (z : Fin n → Bool) : Decidable (maskAcceptsWords n x z) := Classical.propDecidable _

def maskDecodedState {I O A : Type} [Fintype A]
    (amp : Ket I) (dec : (I → Bool) → O → Bool) : Ket ((I ⊕ O) ⊕ A) :=
  cleanInput ((tensor amp (NativeBank.basis (fun _ : O => false))) ∘ writeMove dec)

theorem maskDecodedState_value {I O A : Type} [Fintype A] [DecidableEq A]
    [Fintype O] [DecidableEq O]
    (amp : Ket I) (dec : (I → Bool) → O → Bool) (x : I → Bool) (y : O → Bool) (a : A → Bool) :
    maskDecodedState (A := A) amp dec (Sum.elim (Sum.elim x y) a) =
      if a = (fun _ => false) ∧ y = dec x then amp x else 0 := by
  classical
  have cfg : (∀ i : A, a i = false) ↔ a = (fun _ => false) := by
    exact ⟨funext,fun h i => congrFun h i⟩
  have guard : (fun i => xor (y i) (dec x i)) = (fun _ => false) ↔ y = dec x := by
    constructor
    · intro h
      funext i
      have v := congrFun h i
      cases hy : y i <;> cases hd : dec x i <;> simp_all
    · intro h
      rw [h]
      funext i
      cases dec x i <;> rfl
  change (if (∀ i : A, a i = false) then
    amp x * NativeBank.basis (fun _ => false) (fun i => xor (y i) (dec x i)) else 0) = _
  simp [cfg,guard,NativeBank.basis,mul_ite]
  split <;> simp_all

theorem maskDecodedState_weight {I O A : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (amp : Ket I) (dec : (I → Bool) → O → Bool) (f : (O → Bool) → ℝ) :
    (∑ x : ((I ⊕ O) ⊕ A) → Bool, f ((x ∘ Sum.inl) ∘ Sum.inr) *
      ‖maskDecodedState (A := A) amp dec x‖^2) = ∑ x : I → Bool, f (dec x)*‖amp x‖^2 := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow (I ⊕ O) A Bool).symm.sum_comp,Fintype.sum_prod_type,
    ← (Equiv.sumArrowEquivProdArrow I O Bool).symm.sum_comp,Fintype.sum_prod_type]
  change (∑ x : I → Bool, ∑ y : O → Bool, ∑ a : A → Bool, f y *
    ‖maskDecodedState (A := A) amp dec (Sum.elim (Sum.elim x y) a)‖^2) = _
  simp_rw [maskDecodedState_value]
  apply Finset.sum_congr rfl
  intro x _
  have row (y : O → Bool) :
      (∑ a : A → Bool, f y * ‖(if a = (fun _ => false) ∧ y = dec x then amp x else 0)‖^2) =
      if y = dec x then f y*‖amp x‖^2 else 0 := by
    by_cases h : y = dec x
    · simp [h,apply_ite,norm_zero,ite_pow,Finset.sum_ite_eq']
    · simp [h]
  simp_rw [row]
  simp [Finset.sum_ite_eq']

/-- Accepted mass for two physical decoded states reduces to the
joint transcript sum, with both private work banks projected away. -/
theorem maskDecodedPair_weight {I O A : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (a b : Ket I) (dec : (I → Bool) → O → Bool) (accept : (O → Bool) → (O → Bool) → Prop)
    [∀ x y, Decidable (accept x y)] :
    let W := (I ⊕ O) ⊕ A
    (∑ x : W ⊕ W → Bool,
      if accept (((x ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((x ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr)
      then ‖tensor (maskDecodedState (A := A) a dec) (maskDecodedState (A := A) b dec) x‖^2
      else 0) =
      ∑ x : (I → Bool) × (I → Bool), if accept (dec x.1) (dec x.2)
        then ‖a x.1‖^2 * ‖b x.2‖^2 else 0 := by
  classical
  dsimp only
  let W := (I ⊕ O) ⊕ A
  let a' := maskDecodedState (A := A) a dec
  let b' := maskDecodedState (A := A) b dec
  let label (x : W → Bool) := (x ∘ Sum.inl) ∘ Sum.inr
  rw [← (Equiv.sumArrowEquivProdArrow W W Bool).symm.sum_comp,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  change (∑ x : W → Bool, ∑ y : W → Bool,
    if accept (label x) (label y) then ‖a' x*b' y‖^2 else 0) = _
  have point (x y : W → Bool) :
      (if accept (label x) (label y) then ‖a' x*b' y‖^2 else 0) =
        (if accept (label x) (label y) then 1 else 0 : ℝ) * ‖b' y‖^2 * ‖a' x‖^2 := by
    split <;> simp [mul_pow,mul_comm]
  simp_rw [point,← Finset.sum_mul]
  have right (v : O → Bool) :
      (∑ y : W → Bool, (if accept v (label y) then 1 else 0 : ℝ)*‖b' y‖^2) =
        ∑ y : I → Bool, if accept v (dec y) then ‖b y‖^2 else 0 := by
    rw [maskDecodedState_weight b dec (fun o => if accept v o then 1 else 0)]
    simp [ite_mul]
  simp_rw [right]
  rw [maskDecodedState_weight a dec (fun v => ∑ y : I → Bool, if accept v (dec y) then ‖b y‖^2 else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [mul_comm]


abbrev MaskEstimatorWire (n s : ℕ) (A : Type) := (Transcript n s ⊕ Fin n) ⊕ A

def maskEstimatorDecode (n s : ℕ) (x : Transcript n s → Bool) : Fin n → Bool :=
  decodeTranscript (fun j i => x (j,false,i)) (fun j i => x (j,true,i))

def maskEstimatorInit (n s u : ℕ) (A : Type) [Fintype A] : Ket (MaskEstimatorWire n s A) :=
  cleanInput (tensor (sampleInput n s u) (NativeBank.basis (fun _ : Fin n => false)))

def maskEstimatorPorts (n s : ℕ) (A : Type) :
    QuotientInput n ↪ MaskEstimatorWire n s A ⊕ MaskEstimatorWire n s A where
  toFun := Sum.elim (fun i => .inl (.inl (.inr i))) (fun i => .inr (.inl (.inr i)))
  inj' := by rintro (i|i) (j|j) e <;> cases e <;> rfl

/-- On each pair of supplied sample inputs, the placed estimators and
quotient uncomputation have the accepted two-transcript overlap.
The two estimator workspaces and the quotient workspace retain their
explicit bounds. -/
theorem native_mask_estimator_pair :
    ∃ (C E D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k s, ∃ (A R : Paper.Composition.Register)
        (q : Program (((MaskEstimatorWire (k+1) s A.Wire ⊕ MaskEstimatorWire (k+1) s A.Wire) ⊕
          QuotientOutput (k+1)) ⊕ R.Wire)),
        depth q ≤ 5*(3+21*(35*Manuscript.depthBound+119))+D ∧
        Fintype.card A.Wire ≤ decoderIntermediate (k+1) s +
          (decoderIntermediate (k+1) s+(k+1))*(C*(2*(k+1+s)+9)^E) ∧
        Fintype.card R.Wire ≤ work (k+1) ∧
        ∀ (u v : ℕ) (z : Fin (k+1) → Bool),
          let n := k+1
          let ψ := tensor (maskEstimatorInit n s u A.Wire) (maskEstimatorInit n s v A.Wire)
          let input := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let result : RegisterKet (MaskEstimatorWire n s A.Wire ⊕ MaskEstimatorWire n s A.Wire) :=
            WithLp.toLp 2 (fun x =>
              run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)))
          ⟪(WithLp.toLp 2 ψ : RegisterKet (MaskEstimatorWire n s A.Wire ⊕ MaskEstimatorWire n s A.Wire)),result⟫_ℂ =
            ↑(∑ x : (Transcript n s → Bool) × (Transcript n s → Bool),
              if maskAcceptsWords n (Sum.elim (maskEstimatorDecode n s x.1) (maskEstimatorDecode n s x.2)) z then
                ‖transcriptAmplitude n s u x.1‖^2 * ‖transcriptAmplitude n s v x.2‖^2 else 0) := by
  classical
  obtain ⟨C,E,H⟩ := coherent_estimator
  obtain ⟨D,w,poly,proj⟩ := native_mask_accept_overlap
  refine ⟨C,E,D,w,poly,fun k s => ?_⟩
  let n := k+1
  obtain ⟨A,p,d,size,runp⟩ := H n s
  let pc := parallel p p
  let ports := maskEstimatorPorts n s A.Wire
  obtain ⟨R,q,dq,wr,act⟩ := proj k ports pc
  have dep : depth pc ≤ 3+21*(35*Manuscript.depthBound+119) := by
    rw [show depth pc = max (depth p) (depth p) from parallel_depth _ _,max_self]
    exact d
  refine ⟨A,R,q,dq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 dep) D),size,wr,
    fun u v z => ?_⟩
  let ψ := tensor (maskEstimatorInit n s u A.Wire) (maskEstimatorInit n s v A.Wire)
  have eq := act (WithLp.toLp 2 ψ) z
  change _ = _ at eq
  have pair : run pc ψ = tensor
      (maskDecodedState (A := A.Wire) (transcriptAmplitude n s u) (maskEstimatorDecode n s))
      (maskDecodedState (A := A.Wire) (transcriptAmplitude n s v) (maskEstimatorDecode n s)) := by
    dsimp only [pc,ψ,maskEstimatorInit]
    rw [parallel_run,runp,runp]
    rfl
  change ⟪WithLp.toLp 2 ψ,_⟫_ℂ = _
  rw [eq]
  rw [pair]
  apply congrArg Complex.ofReal
  let accept (a b : Fin n → Bool) := maskAcceptsWords n (Sum.elim a b) z
  exact maskDecodedPair_weight (A := A.Wire)
    (transcriptAmplitude n s u) (transcriptAmplitude n s v) (maskEstimatorDecode n s) accept


def maskedTranscriptLayout (m s : ℕ) : ReadoutSlot m s ≃ Transcript m s :=
  Equiv.prodAssoc (Fin m) Bool (Fin s)

def maskModulusLayout (k : ℕ) : ZMod (2^(k+2)) ≃+* ZMod (4*2^k) :=
  ZMod.ringEquivCongr (by rw [pow_add]; norm_num; ring)

theorem maskEstimatorDecode_residue (k s : ℕ) (x : Transcript (k+2) s → Bool) :
    maskModulusLayout k (wordResidue (wordValue (maskEstimatorDecode (k+2) s x))) =
      decodeResidue k s (x ∘ maskedTranscriptLayout (k+2) s) := by
  unfold wordResidue
  rw [map_natCast]
  rfl

theorem maskEstimatorAmp_layout (k s u : ℕ) (x : Transcript (k+2) s → Bool) :
    transcriptAmplitude (k+2) s u x =
      maskedReadoutAmp k s u (x ∘ maskedTranscriptLayout (k+2) s) := by
  let e := maskedTranscriptLayout (k+2) s
  change (∏ i : Transcript (k+2) s, readoutAmplitude i.2.1 (x i) (wirePhase u i.1)) =
    ∏ j : ReadoutSlot (k+2) s, readoutAmplitude (e j).2.1 (x (e j)) (wirePhase u (e j).1)
  exact (Equiv.prod_comp e (fun i : Transcript (k+2) s =>
    readoutAmplitude i.2.1 (x i) (wirePhase u i.1))).symm

theorem maskEstimatorAcceptance_layout (k s : ℕ) (x y : Transcript (k+2) s → Bool)
    (z : Fin (k+2) → Bool) :
    maskAcceptsWords (k+2)
      (Sum.elim (maskEstimatorDecode (k+2) s x) (maskEstimatorDecode (k+2) s y)) z ↔
      maskAcceptance (decodeResidue k s) (decodeResidue k s)
        (maskModulusLayout k (wordResidue (wordValue z)))
        (x ∘ maskedTranscriptLayout (k+2) s,y ∘ maskedTranscriptLayout (k+2) s) := by
  let e := maskModulusLayout k
  let a := wordResidue (wordValue (maskEstimatorDecode (k+2) s x))
  let b := wordResidue (wordValue (maskEstimatorDecode (k+2) s y))
  let c := wordResidue (wordValue z)
  unfold maskAcceptance
  rw [← maskEstimatorDecode_residue,← maskEstimatorDecode_residue]
  change (∃ u : (ZMod (2^(k+2)))ˣ, a = ↑u ∧ b = ↑u*c) ↔
    ∃ u : (ZMod (4*2^k))ˣ, e a = ↑u ∧ e b = ↑u*e c
  constructor
  · rintro ⟨u,ha,hb⟩
    refine ⟨Units.map e.toMonoidHom u,?_,?_⟩
    · exact congrArg e ha
    · rw [hb,map_mul]
      rfl
  · rintro ⟨u,ha,hb⟩
    let v := Units.map e.symm.toMonoidHom u
    have hu : e (v : ZMod (2^(k+2))) = ↑u := e.apply_symm_apply _
    exact ⟨v,e.injective (ha.trans hu.symm),e.injective (by rw [map_mul,hu,hb])⟩

/-- The concrete placed pair of decoders and the quotient sandwich
produce the exact overlap appearing in the masked coefficient. -/
theorem native_mask_estimator_pair_weight :
    ∃ (C E D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k s, ∃ (A R : Paper.Composition.Register)
        (q : Program (((MaskEstimatorWire (k+2) s A.Wire ⊕ MaskEstimatorWire (k+2) s A.Wire) ⊕
          QuotientOutput (k+2)) ⊕ R.Wire)),
        depth q ≤ 5*(3+21*(35*Manuscript.depthBound+119))+D ∧
        Fintype.card A.Wire ≤ decoderIntermediate (k+2) s +
          (decoderIntermediate (k+2) s+(k+2))*(C*(2*(k+2+s)+9)^E) ∧
        Fintype.card R.Wire ≤ work (k+2) ∧
        ∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool),
          let n := k+2
          let r := maskModulusLayout k (wordResidue (wordValue z))
          let ψ := tensor (maskEstimatorInit n s (a : ZMod (4*2^k)).val A.Wire)
            (maskEstimatorInit n s ((a : ZMod (4*2^k))*r).val A.Wire)
          let input := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let result : RegisterKet (MaskEstimatorWire n s A.Wire ⊕ MaskEstimatorWire n s A.Wire) :=
            WithLp.toLp 2 (fun x =>
              run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R.Wire => false)))
          ⟪(WithLp.toLp 2 ψ : RegisterKet (MaskEstimatorWire n s A.Wire ⊕ MaskEstimatorWire n s A.Wire)),result⟫_ℂ =
            ↑(∑ b : (ZMod (4*2^k))ˣ,
              fourierEstimatorWeight k s (a : ZMod (4*2^k)) (b : ZMod (4*2^k)) *
              fourierEstimatorWeight k s ((a : ZMod (4*2^k))*r) ((b : ZMod (4*2^k))*r)) := by
  classical
  obtain ⟨C,E,D,w,poly,H⟩ := native_mask_estimator_pair
  refine ⟨C,E,D,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,q,d,ha,hr,act⟩ := H (k+1) s
  refine ⟨A,R,q,d,ha,hr,fun a z => ?_⟩
  let r := maskModulusLayout k (wordResidue (wordValue z))
  dsimp only
  rw [act (a : ZMod (4*2^k)).val ((a : ZMod (4*2^k))*r).val z]
  apply congrArg Complex.ofReal
  let e : (Transcript (k+2) s → Bool) ≃ (ReadoutSlot (k+2) s → Bool) :=
    Equiv.arrowCongr (maskedTranscriptLayout (k+2) s).symm (Equiv.refl Bool)
  have he (x : Transcript (k+2) s → Bool) : e x = x ∘ maskedTranscriptLayout (k+2) s := rfl
  let f (x : (ReadoutSlot (k+2) s → Bool) × (ReadoutSlot (k+2) s → Bool)) :=
    if maskAcceptance (decodeResidue k s) (decodeResidue k s) r x then
      ‖maskedReadoutAmp k s (a : ZMod (4*2^k)).val x.1‖^2 *
        ‖maskedReadoutAmp k s ((a : ZMod (4*2^k))*r).val x.2‖^2 else 0
  trans ∑ x, f x
  · rw [← Equiv.sum_comp (e.prodCongr e) f]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,he,maskEstimatorAmp_layout,r]
    rcases x with ⟨x,y⟩
    simp only [Prod.map,he,← maskEstimatorAcceptance_layout]
  · exact maskedReadout_overlap k s a r

end

end DepthReduction.Exact.CatalyticQFT
