module

public import DepthReduction.Exact.VasconcelosAmplification
public import DepthReduction.Exact.VasconcelosWideCircuit
public import DepthReduction.Exact.VasconcelosWideReflection
public import DepthReduction.Manuscript.ApproxParallel

/-! # Wide amplification with address-only reflections

Comparator scratch lies outside the support of each reflection. The
forward call acts unitarily on the data and address with scratch zero,
so the physical inverse and every amplification step preserve that
sector as well. -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideAddressAmplification

open Circuit ObliviousAA Manuscript LocalParallel
open VasconcelosWideCircuit (Allowed)
open VasconcelosWideReflection

noncomputable section

variable {L A S : Type} [DecidableEq L] [DecidableEq A] [DecidableEq S]

/-- The subset of the ambient wires occupied by the address. -/
def addressWires (L A S : Type) [Fintype A]
    [DecidableEq L] [DecidableEq A] [DecidableEq S] : Finset ((L ⊕ A) ⊕ S) :=
  Finset.univ.map (Function.Embedding.inr.trans Function.Embedding.inl : A ↪ (L ⊕ A) ⊕ S)

/-- Use an existing address wire as the multi-control target. -/
def addressReflection [Fintype A] (target : A) : CProgram ((L ⊕ A) ⊕ S) :=
  workReflection (addressWires L A S) (.inl (.inr target))

private theorem target_mem [Fintype A] (target : A) :
    Sum.inl (Sum.inr target) ∈ addressWires L A S := by
  simp [addressWires]

theorem addressReflection_depth [Fintype A] (target : A) :
    cdepth (addressReflection (L := L) (S := S) target) = 5 := workReflection_depth _ _

theorem addressReflection_gate_count [Fintype A] (target : A) :
    cgateCount (addressReflection (L := L) (S := S) target) = 2*Fintype.card A+3 := by
  change ((workReflection (addressWires L A S) (.inl (.inr target))).map
    (fun l => l.gates.length)).sum = _
  rw [workReflection_gate_count]
  simp [addressWires]

theorem addressReflection_allowed [Fintype A] (target : A) {fan cap : ℝ}
    (control : (Fintype.card A : ℝ) ≤ cap) :
    Allowed fan cap (addressReflection (L := L) (S := S) target) :=
  workReflection_allowed _ (target_mem target) fan cap (by simpa [addressWires] using control)

/-- The sign depends only on the address, even on dirty scratch
or when the address is entangled with other wires. -/
theorem addressReflection_action [Fintype A] (target : A)
    (ψ : Ket ((L ⊕ A) ⊕ S)) :
    crun (addressReflection target) ψ = fun x =>
      if ∀ a : A, x (.inl (.inr a)) = false then -ψ x else ψ x := by
  change crun (workReflection (addressWires L A S) (.inl (.inr target))) ψ = _
  rw [workReflection_action _ (target_mem target)]
  funext x
  simp [reflectZeros, addressWires]

section Sector

variable [Fintype L] [Fintype A] [Fintype S]

private theorem embedding_ket {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (ψ : RegisterKet D) : (cleanEmbedding D E ψ).ofLp = cleanInput ψ.ofLp :=
  funext (cleanEmbedding_apply ψ)

theorem addressReflection_clean (target : A) (ψ : RegisterKet (L ⊕ A)) :
    crun (addressReflection target) (cleanInput (A := S) ψ.ofLp) =
      cleanInput (reflect (cleanEmbedding L A) ψ).ofLp := by
  rw [addressReflection_action, ← zeroReflection_is_reflect]
  funext x
  by_cases hs : ∀ a : S, x (.inr a) = false <;>
    by_cases h : ∀ a : A, x (.inl (.inr a)) = false <;>
    simp [cleanInput, zeroReflection, Function.comp_def, hs, h]

/-- A physical wide program acts as the supplied unitary on the
data and address when the private scratch starts at zero. -/
def CleanSector (q : CProgram ((L ⊕ A) ⊕ S))
    (Q : RegisterKet (L ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (L ⊕ A)) : Prop :=
  ∀ v : RegisterKet (L ⊕ A), crun q (cleanInput v.ofLp) = cleanInput (Q v).ofLp

/-- Preservation of the clean sector for the forward circuit gives
preservation for its exact inverse. -/
theorem inverse_cleanSector (q : CProgram ((L ⊕ A) ⊕ S)) {fan cap : ℝ}
    (ok : Allowed fan cap q) (Q : RegisterKet (L ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (L ⊕ A))
    (forward : CleanSector q Q) : CleanSector (inverse q) Q.symm := by
  intro v
  have h := forward (Q.symm v)
  rw [Q.apply_symm_apply] at h
  rw [← h, inverse_cancel q ok]

/-- The physical amplification schedule on the common nested layout. -/
def addressAmplify (q : CProgram ((L ⊕ A) ⊕ S)) (target : A) :
    CProgram ((L ⊕ A) ⊕ S) :=
  q ++ addressReflection target ++ inverse q ++ addressReflection target ++ q

omit [Fintype L] [Fintype S] in
theorem addressAmplify_resources (q : CProgram ((L ⊕ A) ⊕ S)) (target : A)
    {fan cap : ℝ} (ok : Allowed fan cap q) (control : (Fintype.card A : ℝ) ≤ cap) :
    Allowed fan cap (addressAmplify q target) ∧
      cdepth (addressAmplify q target) = 3*cdepth q+10 ∧
      cgateCount (addressAmplify q target) = 3*cgateCount q+4*Fintype.card A+6 := by
  have r := addressReflection_allowed (L := L) (S := S) target (fan := fan) control
  refine ⟨VasconcelosWideCircuit.allowed_append
    (VasconcelosWideCircuit.allowed_append
      (VasconcelosWideCircuit.allowed_append
        (VasconcelosWideCircuit.allowed_append ok r) (inverse_allowed q ok)) r) ok, ?_, ?_⟩
  · have app (u v : CProgram ((L ⊕ A) ⊕ S)) :
        cdepth (u++v) = cdepth u+cdepth v := List.length_append
    simp only [addressAmplify, app, addressReflection_depth, inverse_depth]
    omega
  · have ic : cgateCount (inverse q) = cgateCount q := inverse_gate_count q
    simp only [addressAmplify, cgateCount_append, addressReflection_gate_count, ic]
    omega

/-- The entire amplified output stays in the private scratch sector.
The abstract amplification begins with arbitrary data and address. -/
theorem addressAmplify_clean (q : CProgram ((L ⊕ A) ⊕ S)) (target : A)
    {fan cap : ℝ} (ok : Allowed fan cap q)
    (Q : RegisterKet (L ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (L ⊕ A)) (forward : CleanSector q Q)
    (v : RegisterKet (L ⊕ A)) :
    crun (addressAmplify q target) (cleanInput v.ofLp) =
      cleanInput (Q (reflect (cleanEmbedding L A)
        (Q.symm (reflect (cleanEmbedding L A) (Q v))))).ofLp := by
  have adjoint := inverse_cleanSector q ok Q forward
  unfold CleanSector at forward adjoint
  simp only [addressAmplify, crun_append]
  rw [forward v, addressReflection_clean target, adjoint, addressReflection_clean target, forward]

/-- An exact half block amplifies to the target with a common minus
sign, returning both the address and the private scratch to zero. -/
theorem addressAmplify_half (q : CProgram ((L ⊕ A) ⊕ S)) (target : A)
    {fan cap : ℝ} (ok : Allowed fan cap q)
    (Q : RegisterKet (L ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (L ⊕ A)) (forward : CleanSector q Q)
    (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L)
    (block : ∀ (ψ : RegisterKet L) (x : L → Bool),
      Q (cleanEmbedding L A ψ) (Sum.elim x fun _ => false) = (2⁻¹ : ℂ) * U ψ x)
    (ψ : RegisterKet L) :
    crun (addressAmplify q target) (cleanInput ((cleanEmbedding L A ψ).ofLp)) =
      (-1 : ℂ) • cleanInput ((cleanEmbedding L A (U ψ)).ofLp) := by
  rw [addressAmplify_clean q target ok Q forward]
  have h := amplify_register Q U block ψ
  have hs := congrArg Neg.neg h
  simp only [neg_neg] at hs
  have sign : (-cleanEmbedding L A (U ψ)).ofLp =
      (-1 : ℂ) • (cleanEmbedding L A (U ψ)).ofLp := by
    rw [neg_one_smul]
    rfl
  rw [hs, sign, cleanInput_smul]

end Sector

/-- Apply the checked robust diagonal-block estimate to the physical
wide schedule. The output layout collects all the ancillas on the
right, and the error includes any leakage into the address. -/
theorem amplify_address_diagonal_approx [Fintype A] [Fintype S]
    (q : CProgram ((Fin 1 ⊕ A) ⊕ S)) (target : A) {fan cap : ℝ}
    (ok : Allowed fan cap q) (control : (Fintype.card A : ℝ) ≤ cap)
    (Q : RegisterKet (Fin 1 ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (Fin 1 ⊕ A)) (forward : CleanSector q Q)
    (z u : ℂ) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : δ ≤ 1/8)
    (near : ‖z-(2⁻¹ : ℂ)*u‖ ≤ δ)
    (block : ∀ (ψ : RegisterKet (Fin 1)) x,
      Q (cleanEmbedding (Fin 1) A ψ) (Sum.elim x fun _ => false) = Vasconcelos.diagonalCoefficient z x * ψ x) :
    ∃ p : CProgram (Fin 1 ⊕ (A ⊕ S)),
      Allowed fan cap p ∧ cdepth p = 3*cdepth q+10 ∧
      cgateCount p = 3*cgateCount q+4*Fintype.card A+6 ∧
      ∀ ψ : RegisterKet (Fin 1),
        ‖WithLp.toLp 2 (crun p (cleanEmbedding (Fin 1) (A ⊕ S) ψ).ofLp) -
          (-1 : ℂ) • cleanEmbedding (Fin 1) (A ⊕ S) (Vasconcelos.diagonalRotation u hu ψ)‖ ≤
            14*δ*‖ψ‖ := by
  let J := cleanEmbedding (Fin 1) A
  let e := Equiv.sumAssoc (Fin 1) A S
  let lift := (wireIsometry e).comp (cleanEmbedding (Fin 1 ⊕ A) S)
  let p := cplace e.toEmbedding (addressAmplify q target)
  let amp (ψ : RegisterKet (Fin 1)) := Q (reflect J (Q.symm (reflect J (Q (J ψ)))))
  have lift_action (v : RegisterKet (Fin 1 ⊕ A)) :
      (lift v).ofLp = relabel e (cleanInput v.ofLp) := by
    change relabel e ((cleanEmbedding (Fin 1 ⊕ A) S v).ofLp) = _
    rw [embedding_ket]
  have lift_embed (ψ : RegisterKet (Fin 1)) :
      lift (J ψ) = cleanEmbedding (Fin 1) (A ⊕ S) ψ := by
    apply WithLp.ofLp_injective 2
    rw [lift_action, show (J ψ).ofLp = cleanInput ψ.ofLp from embedding_ket ψ,
      nested_input, embedding_ket]
  have arranged (ψ : RegisterKet (Fin 1)) :
      WithLp.toLp 2 (crun p (cleanEmbedding (Fin 1) (A ⊕ S) ψ).ofLp) = lift (amp ψ) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, ← lift_embed, lift_action, show p = _ from rfl,
      VasconcelosWideCircuit.place_equiv, addressAmplify_clean q target ok Q forward,
      lift_action]
  have bx (ψ : RegisterKet (Fin 1)) (x : Fin 1 → Bool) :
      ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J ψ)) x =
        Vasconcelos.diagonalCoefficient z x * ψ x := by
    rw [show J = cleanEmbedding (Fin 1) A from rfl, cleanCompression_apply]
    exact block ψ x
  obtain ⟨allowed, depth, count⟩ := addressAmplify_resources q target ok control
  refine ⟨p, VasconcelosWideCircuit.allowed_place e.toEmbedding allowed, ?_, ?_, fun ψ => ?_⟩
  · rw [show p = _ from rfl, cplace_depth, depth]
  · rw [show p = _ from rfl, VasconcelosWideCircuit.count_place, count]
  · rw [arranged, ← lift_embed, ← map_smul, ← map_sub, lift.norm_map]
    have err := Vasconcelos.amplify_diagonal_approx J Q z u hu δ hδ near bx ψ
    change ‖-amp ψ - J (Vasconcelos.diagonalRotation u hu ψ)‖ ≤ _ at err
    rw [neg_one_smul, sub_neg_eq_add]
    rw [show -amp ψ - J (Vasconcelos.diagonalRotation u hu ψ) =
      -(amp ψ + J (Vasconcelos.diagonalRotation u hu ψ)) by abel, norm_neg] at err
    exact err

end

end DepthReduction.Exact.VasconcelosWideAddressAmplification
