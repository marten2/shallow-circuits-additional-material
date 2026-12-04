module

public import DepthReduction.Exact.CatalyticQFTMaskCode
public import DepthReduction.Spectator

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis

noncomputable section

/-- Apply the left module with an idle supplied work bank on its right. -/
theorem mask_append_action {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (ρ : Ket A) (η : Ket B) (U : Ket L → Ket L)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (U ψ) ρ) (ψ : Ket L) :
    run (appendWork (B := B) p) (tensor ψ (tensor ρ η)) =
      tensor (U ψ) (tensor ρ η) := by
  have assoc (φ : Ket L) :
      relabel (Equiv.sumAssoc L A B) (tensor (tensor φ ρ) η) =
        tensor φ (tensor ρ η) := by
    funext x
    change (φ _ * ρ _) * η _ = φ _ * (ρ _ * η _)
    exact mul_assoc _ _ _
  rw [← assoc ψ,appendWork,rename_run,parallel_run,hp,run_nil,assoc]

/-- Compose two modules with independently supplied reusable work. -/
theorem mask_shared_action {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) (ρ : Ket A) (η : Ket B)
    (U V : Ket L → Ket L)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (U ψ) ρ)
    (hq : ∀ ψ, run q (tensor ψ η) = tensor (V ψ) η) (ψ : Ket L) :
    run (onSharedData p q) (tensor ψ (tensor ρ η)) =
      tensor (V (U ψ)) (tensor ρ η) := by
  have swap (φ : Ket L) :
      relabel (swapWork (L := L) (A := B) (B := A)) (tensor φ (tensor η ρ)) =
        tensor φ (tensor ρ η) := by
    funext x
    change φ _ * (η _ * ρ _) = φ _ * (ρ _ * η _)
    rw [mul_comm (η _) (ρ _)]
    rfl
  rw [onSharedData,run_append,mask_append_action p ρ η U hp,← swap (U ψ),
    rename_run,mask_append_action q η ρ V hq,swap]

/-- A fixed Fourier character can serve as the resource of a diagonal
phase module on the exponent word, including read-only input wires. -/
theorem mask_word_phase_module :
    ∃ C E, ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ), ∃ (B : Paper.Composition.Register)
      (q : Program ((I ⊕ Fin n) ⊕ (Fin n ⊕ B.Wire))),
      depth q ≤ Arithmetic.addDepth ∧ depth (Inverse.compact q) ≤ 4*Arithmetic.addDepth ∧
      Fintype.card B.Wire ≤ Arithmetic.addWidth C E n ∧
      ∀ scale z (ψ : Ket (I ⊕ Fin n)),
        let η := cleanInput (A := B.Wire) (wordCharacter n scale z)
        run q (tensor ψ η) =
          tensor (fun x => ZMod.stdAddChar (-z*wordResidue (wordValue (x ∘ Sum.inr)))*ψ x) η := by
  obtain ⟨C,E,H⟩ := wordCharacterShift_native
  refine ⟨C,E,fun I _ _ n => ?_⟩
  obtain ⟨B,p,d,_,w,forward,_⟩ := H n
  let e := (Equiv.sumCongr (Equiv.refl I) (Equiv.sumAssoc (Fin n) (Fin n) B.Wire)).trans
    (Equiv.sumAssoc I (Fin n) (Fin n ⊕ B.Wire)).symm
  let raw := parallel ([] : Program I) p
  let q := raw.map (Layer.rename e.toEmbedding)
  have dq : depth q = depth p := by
    change (List.map _ _).length = depth p
    rw [List.length_map]
    exact (parallel_depth ([] : Program I) p).trans (zero_max _)
  refine ⟨B,q,dq ▸ d,(Inverse.compact_depth_le q).trans (Nat.mul_le_mul_left _ (dq ▸ d)),
    ?_,fun scale z ψ => ?_⟩
  · simp only [Fintype.card_sum] at w
    omega
  · dsimp only
    let η := cleanInput (A := B.Wire) (wordCharacter n scale z)
    let χ := relabel e.symm (tensor ψ η)
    have pack : relabel e χ = tensor ψ η := by
      funext x
      simp [χ,relabel,Function.comp_def]
    rw [← pack]
    change run (raw.map (Layer.rename e.toEmbedding)) (relabel e χ) = _
    rw [rename_run]
    funext x
    let i := (x ∘ Sum.inl) ∘ Sum.inl
    let v := Sum.elim ((x ∘ Sum.inl) ∘ Sum.inr) ((x ∘ Sum.inr) ∘ Sum.inl)
    let r := (x ∘ Sum.inr) ∘ Sum.inr
    let slice : Ket (Fin n) := fun y => ψ (Sum.elim i y)
    have hs : Spectator.rightSlice χ i = cleanInput (A := B.Wire)
        (tensor slice (wordCharacter n scale z)) := by
      funext y
      have coords : (Sum.elim i y ∘ e.symm) ∘ Sum.inl =
          Sum.elim i ((y ∘ Sum.inl) ∘ Sum.inl) := by
        funext j
        cases j <;> rfl
      have work : (Sum.elim i y ∘ e.symm) ∘ Sum.inr =
          Sum.elim ((y ∘ Sum.inl) ∘ Sum.inr) (y ∘ Sum.inr) := by
        funext j
        cases j <;> rfl
      change ψ ((Sum.elim i y ∘ e.symm) ∘ Sum.inl) *
        η ((Sum.elim i y ∘ e.symm) ∘ Sum.inr) = _
      rw [coords,work]
      by_cases good : ∀ a : B.Wire, y (.inr a) = false <;>
        simp [η,slice,cleanInput,tensor,good]
    have coords : x ∘ e = Sum.elim i (Sum.elim v r) := by
      funext j
      rcases j with j|((j|j)|j) <;> rfl
    simp only [relabel,coords]
    change Spectator.rightSlice (run raw χ) i (Sum.elim v r) = _
    rw [show Spectator.rightSlice (run raw χ) i = run p (Spectator.rightSlice χ i)
      from Spectator.parallel_right_slice p χ i,hs,forward]
    have data : Sum.elim i ((x ∘ Sum.inl) ∘ Sum.inr) = x ∘ Sum.inl := by
      funext j
      cases j <;> rfl
    simp [cleanInput,tensor,wordPhase,v,r,slice,data,mul_assoc]


def maskedExponentPhase {I : Type} (n : ℕ) (f : (I → Bool) → Fin n → Bool)
    (z : ZMod (2^n)) (ψ : Ket I) : Ket I :=
  fun x => ZMod.stdAddChar (z*wordResidue (wordValue (f x)))*ψ x

theorem maskedExponentPhase_cancel {I : Type} (n : ℕ) (f : (I → Bool) → Fin n → Bool)
    (z : ZMod (2^n)) (ψ : Ket I) :
    maskedExponentPhase n f (-z) (maskedExponentPhase n f z ψ) = ψ := by
  funext x
  simp only [maskedExponentPhase,neg_mul,← mul_assoc,← AddChar.map_add_eq_mul,
    neg_add_cancel,AddChar.map_zero_eq_one,one_mul]

/-- Writing an exponent into zero work, applying its phase, and writing
again multiplies exactly the corresponding input amplitude. -/
theorem mask_compute_phase_uncompute {I : Type} (n : ℕ) (f : (I → Bool) → Fin n → Bool)
    (z : ZMod (2^n)) (ψ : Ket I) :
    (fun x => ZMod.stdAddChar (z*wordResidue (wordValue (x ∘ Sum.inr))) *
      (cleanInput (A := Fin n) ψ ∘ writeMove f) x) ∘ writeMove f =
      cleanInput (A := Fin n) (maskedExponentPhase n f z ψ) := by
  have inv : Function.Involutive (writeMove f) := by
    intro x
    funext j
    rcases j with j|j
    · rfl
    · change xor (xor (x (.inr j)) (f (x ∘ Sum.inl) j)) (f (x ∘ Sum.inl) j) = _
      cases x (.inr j) <;> cases f (x ∘ Sum.inl) j <;> rfl
  funext x
  simp only [Function.comp_apply,inv x]
  by_cases h : ∀ i : Fin n, x (.inr i) = false
  · have exponent : writeMove f x ∘ Sum.inr = f (x ∘ Sum.inl) := by
      funext i
      change xor (x (.inr i)) (f (x ∘ Sum.inl) i) = _
      rw [h,Bool.false_xor]
    rw [exponent]
    simp [cleanInput,maskedExponentPhase,h]
  · simp [cleanInput,h]

/-- Use the same placed circuit for either sample batch. The supplied
Fourier label determines the kickback sign. The data and zero exponent
register may be sliced out without changing any private work register. -/
def MaskExponentPhaseAt {I : Type} [DecidableEq I] (n D work G H : ℕ)
    (f : (I → Bool) → Fin n → Bool) : Prop :=
      ∃ (R B : Paper.Composition.Register)
        (p : Program ((I ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ B.Wire)))),
        depth p ≤ 2*D+Arithmetic.addDepth ∧
        depth (Inverse.compact p) ≤ 4*(2*D+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ work ∧
        Fintype.card B.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ scale z (ψ : Ket (I)),
          let η := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := B.Wire) (wordCharacter n scale z))
          let embed := fun φ : Ket (I) => tensor (cleanInput (A := Fin n) φ) η
          run p (embed ψ) = embed (maskedExponentPhase n f (-z) ψ) ∧
          run (Inverse.compact p) (embed ψ) = embed (maskedExponentPhase n f z ψ)

theorem native_mask_exponent_phase :
    ∃ G H, ∀ {I : Type} [Fintype I] [DecidableEq I] (n D work : ℕ)
      (f : (I → Bool) → Fin n → Bool), DecoderOracle f D work →
      MaskExponentPhaseAt n D work G H f := by
  obtain ⟨G,H,word⟩ := mask_word_phase_module
  refine ⟨G,H,fun {I} _ _ n D work f h => ?_⟩
  obtain ⟨R,p,dp,wp,hp⟩ := h
  obtain ⟨B,q,dq,_,wq,hq⟩ := word (I) n
  let out := onSharedData p q ++ appendWork (B := Fin n ⊕ B.Wire) p
  have dout : depth out ≤ 2*D+Arithmetic.addDepth := by
    have dappend : depth (appendWork (B := Fin n ⊕ B.Wire) p) = depth p := by
      rw [appendWork]
      change (List.map _ _).length = depth p
      rw [List.length_map]
      exact (parallel_depth p []).trans (max_zero _)
    rw [show depth out = depth (onSharedData p q) + depth (appendWork (B := Fin n ⊕ B.Wire) p) by simp [out,depth]]
    rw [onSharedData_depth,dappend]
    omega
  refine ⟨R,B,out,dout,(Inverse.compact_depth_le out).trans (Nat.mul_le_mul_left 4 dout),
    wp,wq,fun scale z ψ => ?_⟩
  let ρ := NativeBank.basis (fun _ : R.Wire => false)
  let η := cleanInput (A := B.Wire) (wordCharacter n scale z)
  let embed (φ : Ket (I)) := tensor (cleanInput (A := Fin n) φ) (tensor ρ η)
  have ep (φ : Ket (I ⊕ Fin n)) :
      run p (tensor φ ρ) = tensor (φ ∘ writeMove f) ρ := by
    simpa only [ρ,← clean_tensor] using hp φ
  have forward (φ : Ket (I)) :
      run out (embed φ) = embed (maskedExponentPhase n f (-z) φ) := by
    dsimp only [out,embed]
    rw [run_append,mask_shared_action p q ρ η _ _ ep (hq scale z),
      mask_append_action p ρ η _ ep,mask_compute_phase_uncompute]
  change run out (embed ψ) = embed (maskedExponentPhase n f (-z) ψ) ∧
    run (Inverse.compact out) (embed ψ) = embed (maskedExponentPhase n f z ψ)
  refine ⟨forward ψ,?_⟩
  have undo := forward (maskedExponentPhase n f z ψ)
  rw [maskedExponentPhase_cancel] at undo
  rw [← undo,Inverse.compact_cancel]


abbrev MaskSamplePhaseAt (n L D work G H : ℕ) : Prop :=
  MaskExponentPhaseAt n D work G H (sampleExponent n L)

theorem native_mask_sample_batches_of_write (D : ℕ) (work : ℕ → ℕ → ℕ)
    (h : ∀ n L, DecoderOracle (sampleExponent n L) D (work n L)) :
    ∃ G H, ∀ n L, MaskSamplePhaseAt n L D (work n L) G H := by
  obtain ⟨G,H,P⟩ := native_mask_exponent_phase
  exact ⟨G,H,fun n L => P n D _ _ (h n L)⟩


theorem native_mask_sample_batches (arith : MaskSampleThreshold) :
    ∃ D C E A F G H : ℕ, ∀ n L,
      ∃ (R B : Paper.Composition.Register)
        (p : Program ((MaskSamples n L ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ B.Wire)))),
        depth p ≤ 2*D+Arithmetic.addDepth ∧
        depth (Inverse.compact p) ≤ 4*(2*D+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ C*(n*(L+1)+2)^E*(1+A*(C*(n*(L+1)+2)^E+5)^F) ∧
        Fintype.card B.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ scale z (ψ : Ket (MaskSamples n L)),
          let η := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := B.Wire) (wordCharacter n scale z))
          let embed := fun φ : Ket (MaskSamples n L) => tensor (cleanInput (A := Fin n) φ) η
          run p (embed ψ) = embed (maskedExponentPhase n (sampleExponent n L) (-z) ψ) ∧
          run (Inverse.compact p) (embed ψ) = embed (maskedExponentPhase n (sampleExponent n L) z ψ) := by
  obtain ⟨D,C,E,A,F,h⟩ := mask_sample_write arith
  obtain ⟨G,H,Hphase⟩ := native_mask_sample_batches_of_write D _ h
  exact ⟨D,C,E,A,F,G,H,Hphase⟩


/-- The placed exponent phase is the product of the individual Fourier
sample phases. The forward circuit with the gradient uses (z=-1);
the inverse circuit with the output character uses its own label (z). -/
theorem mask_sample_phase_product (n L : ℕ) (z : ZMod (2^n))
    (ψ : Ket (MaskSamples n L)) (x : MaskSamples n L → Bool) :
    maskedExponentPhase n (sampleExponent n L) z ψ x =
      (∏ j : Fin L, ZMod.stdAddChar
        ((z*wordResidue (wordValue (x ∘ Sum.inl))) *
          wordResidue (wordValue (fun i => x (.inr (j,i)))))) * ψ x := by
  rw [maskedExponentPhase,sampleExponent_residue,← mul_assoc,Finset.mul_sum]
  congr 1
  let v (j : Fin L) := (z*wordResidue (wordValue (x ∘ Sum.inl))) *
          wordResidue (wordValue (fun i => x (.inr (j,i))))
  change ZMod.stdAddChar (∑ j, v j) = ∏ j, ZMod.stdAddChar (v j)
  have f (s : Finset (Fin L)) : ZMod.stdAddChar (∑ j ∈ s, v j) = ∏ j ∈ s, ZMod.stdAddChar (v j) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]
  exact f Finset.univ

end

end DepthReduction.Exact.CatalyticQFT
