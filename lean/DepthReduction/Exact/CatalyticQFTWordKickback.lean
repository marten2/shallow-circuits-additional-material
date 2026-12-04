module

public import DepthReduction.Exact.CatalyticQFTMaskSemantics
public import DepthReduction.Exact.DyadicCatalysis
public import DepthReduction.CircuitInverseCompact

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit SubtractionPreparation SubtractionWrite DyadicCatalysis

noncomputable section

def wordResidue {k : ℕ} (a : BitVec k) : ZMod (2^k) := a.toNat

theorem wordResidue_add {k : ℕ} (a b : BitVec k) :
    wordResidue (a+b) = wordResidue a + wordResidue b := by
  simp [wordResidue,BitVec.toNat_add,ZMod.natCast_mod]

theorem wordResidue_sub {k : ℕ} (a b : BitVec k) :
    wordResidue (a-b) = wordResidue a - wordResidue b := by
  apply eq_sub_of_add_eq
  rw [← wordResidue_add,BitVec.sub_add_cancel]

/-- Equality between the supplied gradient and the negative Fourier character. -/
theorem gradient_character (k : ℕ) (x : Fin k → Bool) :
    gradient k x =
      maskedCharacter (N := 2^k) (Real.sqrt ((2 : ℝ)^k) : ℂ)⁻¹
        (-1) (wordResidue (wordValue x)) := by
  have cast : wordResidue (wordValue x) =
      ((Int.ofNat (wordValue x).toNat : ℤ) : ZMod (2^k)) := by
    simp [wordResidue]
  rw [gradient,maskedCharacter,neg_one_mul,cast,← Int.cast_neg,ZMod.stdAddChar_coe]
  congr 2
  push_cast
  unfold angle
  push_cast
  rw [show ((Int.ofNat (wordValue x).toNat : ℤ) : ℂ) = ((wordValue x).toNat : ℂ) by exact Int.cast_natCast _]
  ring

def wordCharacter (k : ℕ) (scale : ℂ) (z : ZMod (2^k)) : Ket (Fin k) :=
  fun x => maskedCharacter scale z (wordResidue (wordValue x))

def wordPhase (k : ℕ) (z : ZMod (2^k)) (ψ : Ket (Fin k)) : Ket (Fin k) := fun x =>
  ZMod.stdAddChar (z*wordResidue (wordValue x)) * ψ x

theorem wordPhase_cancel (k : ℕ) (z : ZMod (2^k)) (ψ : Ket (Fin k)) :
    wordPhase k (-z) (wordPhase k z ψ) = ψ := by
  funext x
  simp only [wordPhase,neg_mul,← mul_assoc,← AddChar.map_add_eq_mul,
    neg_add_cancel,AddChar.map_zero_eq_one,one_mul]

/-- Pulling back by modular subtraction reads the phase of a supplied
Fourier word without changing that word. -/
theorem wordCharacterShift_pullback (k : ℕ) (scale : ℂ) (z : ZMod (2^k)) (ψ : Ket (Fin k)) :
    tensor ψ (wordCharacter k scale z) ∘ subtraction =
      tensor (wordPhase k (-z) ψ) (wordCharacter k scale z) := by
  funext x
  let a := wordValue (x ∘ Sum.inl)
  let b := wordValue (x ∘ Sum.inr)
  have ea : wordEquiv k a = x ∘ Sum.inl := (wordEquiv k).apply_symm_apply _
  have eb : wordEquiv k b = x ∘ Sum.inr := (wordEquiv k).apply_symm_apply _
  have eq : encode a b = x := by
    funext j
    rcases j with j|j
    · exact congrFun ea j
    · exact congrFun eb j
  rw [← eq,Function.comp_apply,subtraction_correct]
  have first (v : BitVec k) : encode a v ∘ Sum.inl = wordEquiv k a := rfl
  have last (v : BitVec k) : encode a v ∘ Sum.inr = wordEquiv k v := rfl
  simp only [tensor,first,last,wordCharacter,wordPhase,wordValue,Equiv.symm_apply_apply,maskedCharacter]
  rw [wordResidue_sub b a,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,neg_mul]
  ring

/-- Clean native word shifts on a supplied Fourier character.
The forward and inverse identities are stated on arbitrary data kets
with the same initialized Fourier word and private workspace. -/
theorem wordCharacterShift_native :
    ∃ C E, ∀ k, ∃ (R : Paper.Composition.Register) (p : Program (Words k ⊕ R.Wire)),
      depth p ≤ Arithmetic.addDepth ∧ depth (Inverse.compact p) ≤ 4*Arithmetic.addDepth ∧
      Fintype.card (Words k ⊕ R.Wire) ≤ Arithmetic.addWidth C E k ∧
      (∀ scale z (ψ : Ket (Fin k)), run p (cleanInput (tensor ψ (wordCharacter k scale z))) =
        cleanInput (tensor (wordPhase k (-z) ψ) (wordCharacter k scale z))) ∧
      (∀ scale z (ψ : Ket (Fin k)),
        run (Inverse.compact p) (cleanInput (tensor ψ (wordCharacter k scale z))) =
        cleanInput (tensor (wordPhase k z ψ) (wordCharacter k scale z))) := by
  obtain ⟨C,E,H⟩ := Arithmetic.addition_native
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := H k
  have forward (scale : ℂ) (z : ZMod (2^k)) (ψ : Ket (Fin k)) :
      run p (cleanInput (tensor ψ (wordCharacter k scale z))) =
        cleanInput (tensor (wordPhase k (-z) ψ) (wordCharacter k scale z)) := by
    rw [act,wordCharacterShift_pullback]
  refine ⟨R,p,d,(Inverse.compact_depth_le p).trans (Nat.mul_le_mul_left 4 d),w,forward,
    fun scale z ψ => ?_⟩
  have h := forward scale z (wordPhase k z ψ)
  rw [wordPhase_cancel] at h
  rw [← h,Inverse.compact_cancel]

/-- A full word supplies the phase exponent on the prescribed
`gradient` catalyst, in both circuit directions. -/
theorem wordKickback_native :
    ∃ C E, ∀ k, ∃ (R : Paper.Composition.Register) (p : Program (Words k ⊕ R.Wire)),
      depth p ≤ Arithmetic.addDepth ∧ depth (Inverse.compact p) ≤ 4*Arithmetic.addDepth ∧
      Fintype.card (Words k ⊕ R.Wire) ≤ Arithmetic.addWidth C E k ∧
      (∀ ψ : Ket (Fin k), run p (cleanInput (tensor ψ (gradient k))) =
        cleanInput (tensor (wordPhase k 1 ψ) (gradient k))) ∧
      (∀ ψ : Ket (Fin k), run (Inverse.compact p) (cleanInput (tensor ψ (gradient k))) =
        cleanInput (tensor (wordPhase k (-1) ψ) (gradient k))) := by
  obtain ⟨C,E,H⟩ := wordCharacterShift_native
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,di,w,h,hi⟩ := H k
  have sector : gradient k = wordCharacter k (Real.sqrt ((2 : ℝ)^k) : ℂ)⁻¹ (-1) :=
    funext (gradient_character k)
  refine ⟨R,p,d,di,w,fun ψ => ?_,fun ψ => ?_⟩
  · rw [sector]
    simpa only [neg_neg] using h _ (-1) ψ
  · rw [sector]
    exact hi _ (-1) ψ

end

end DepthReduction.Exact.CatalyticQFT
