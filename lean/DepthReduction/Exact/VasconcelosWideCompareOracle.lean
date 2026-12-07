module

public import DepthReduction.Exact.VasconcelosWideFamily
public import DepthReduction.Exact.VasconcelosWideReflection
public import DepthReduction.Exact.PlacedReversibleRows
public import DepthReduction.Manuscript.ClassicalReadout

/-! # Clean wide readout of a reversible comparison

The data embedding splits the comparison arena into logical wires and
scratch. A CNOT reads the computed root into a separate target, followed
by the physical inverse of the placed computation.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideCompareOracle

open Circuit Manuscript Manuscript.Classical LocalParallel
open VasconcelosWideCircuit VasconcelosWideReflection
open NativeBank (basis tensor_basis)
open PlacedReversibleRows (clean_basis zeroExtend)

noncomputable section

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Arena wires outside the data embedding are the comparator scratch. -/
abbrev Scratch (e : Fin m ↪ V) := {v : V // v ∉ Set.range e}

noncomputable instance scratchFintype (e : Fin m ↪ V) : Fintype (Scratch e) :=
  Fintype.ofFinite _

omit [Fintype V] [DecidableEq V] in
def layout (e : Fin m ↪ V) : (Fin m ⊕ Scratch e) ≃ V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

theorem scratch_card_add (e : Fin m ↪ V) : m + Fintype.card (Scratch e) = Fintype.card V := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (layout e)

omit [Fintype V] [DecidableEq V] in
theorem scratch_nonempty (e : Fin m ↪ V) (root : V) (off : root ∉ Set.range e) :
    Nonempty (Scratch e) :=
  ⟨⟨root, off⟩⟩

omit [Fintype V] [DecidableEq V] in
private def oracleLayout (e : Fin m ↪ V) : ((Fin m ⊕ Unit) ⊕ Scratch e) ≃ V ⊕ Unit :=
  (Equiv.sumAssoc (Fin m) Unit (Scratch e)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc (Fin m) (Scratch e) Unit).symm.trans
        (Equiv.sumCongr (layout e) (Equiv.refl _))))

omit [Fintype V] in
private def copy (root : V) : CProgram (V ⊕ Unit) :=
  [clock (.native (.cnot (.inl root) (.inr ()) (by simp)))]

omit [Fintype V] in
private theorem copy_allowed (root : V) (fan cap : ℝ) : Allowed fan cap (copy root) := by
  simp [copy, clock, Allowed, Gatewise, WideAllowed]

omit [Fintype V] in
private theorem copy_action (root : V) (ψ : Ket (V ⊕ Unit)) :
    crun (copy root) ψ = ψ ∘ xorWrite (fun x (_ : Unit) => x root) := by
  funext x
  change ψ (flipTargets (.inl root) {.inr ()} x) = ψ (xorWrite _ x)
  apply congrArg ψ
  funext i
  rcases i with i | ⟨⟩ <;> simp [flipTargets, xorWrite]

private theorem xor_basis {A B : Type} (f : (A → Bool) → B → Bool) (x : A ⊕ B → Bool) :
    basis x ∘ xorWrite f = basis (xorWrite f x) := by
  apply Manuscript.permuteKet_ket
  intro w
  funext i
  rcases i with i | i
  · rfl
  · change xor (xor (w (.inr i)) (f (w ∘ Sum.inl) i)) (f (w ∘ Sum.inl) i) = _
    simp

omit [Fintype V] in
private theorem initialized_chart (e : Fin m ↪ V) (init : (Fin m → Bool) → V → Bool)
    (data_init : ∀ x, init x ∘ e = x)
    (zero_init : ∀ x j, j ∉ Set.range e → init x j = false)
    (w : Fin m ⊕ Unit → Bool) :
    (zeroExtend (A := Scratch e) w) ∘ (oracleLayout e).symm =
      Sum.elim (init (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
  funext j
  rcases j with j | ⟨⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have h : oracleLayout e (.inl (.inl i)) = Sum.inl (e i) := rfl
      rw [← h]
      change zeroExtend w ((oracleLayout e).symm (oracleLayout e (.inl (.inl i)))) =
        init (w ∘ Sum.inl) (e i)
      rw [Equiv.symm_apply_apply]
      exact (congrFun (data_init (w ∘ Sum.inl)) i).symm
    · have h : oracleLayout e (.inr ⟨j,hj⟩) = .inl j := rfl
      rw [← h]
      change zeroExtend w ((oracleLayout e).symm (oracleLayout e (.inr ⟨j,hj⟩))) =
        init (w ∘ Sum.inl) j
      rw [Equiv.symm_apply_apply]
      exact (zero_init _ _ hj).symm
  · have h : oracleLayout e (.inl (.inr ())) = .inr () := rfl
    rw [← h]
    change zeroExtend w ((oracleLayout e).symm (oracleLayout e (.inl (.inr ())))) = w (.inr ())
    rw [Equiv.symm_apply_apply]
    rfl

/-- Turn the basis action of a wide comparison tree into a clean XOR
oracle on all address and target kets. The copy clock and physical
inverse use the same gate bounds as the forward computation. -/
theorem clean_oracle (p : CProgram V) (e : Fin m ↪ V) (root : V)
    (pred : (Fin m → Bool) → Bool) (init result : (Fin m → Bool) → V → Bool)
    {fan cap : ℝ} (ok : Allowed fan cap p)
    (data_init : ∀ x, init x ∘ e = x)
    (zero_init : ∀ x j, j ∉ Set.range e → init x j = false)
    (compute : ∀ x, crun p (basis (init x)) = basis (result x))
    (root_value : ∀ x, result x root = pred x) :
    ∃ q : CProgram ((Fin m ⊕ Unit) ⊕ Scratch e),
      cdepth q = 2*cdepth p+1 ∧ cgateCount q = 2*cgateCount p+1 ∧ Allowed fan cap q ∧
      Fintype.card (Scratch e) ≤ Fintype.card V ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun x (_ : Unit) => pred x)) := by
  classical
  let prep := cplace (Function.Embedding.inl : V ↪ V ⊕ Unit) p
  let raw := prep ++ copy root ++ inverse prep
  let L := oracleLayout e
  let q := cplace L.symm.toEmbedding raw
  have allowed : Allowed fan cap prep := allowed_place _ ok
  refine ⟨q, ?_, ?_, allowed_place _ (allowed_append (allowed_append allowed (copy_allowed _ _ _))
    (inverse_allowed _ allowed)), ?_, ?_⟩
  · have h₁ : cdepth prep = cdepth p := cplace_depth _ _
    have h₂ : cdepth (inverse prep) = cdepth prep := inverse_depth _
    have h₃ : cdepth (copy root) = 1 := rfl
    rw [show q = _ from rfl, cplace_depth]
    simp only [raw, cdepth, List.length_append] at h₁ h₂ h₃ ⊢
    omega
  · have h₁ : cgateCount prep = cgateCount p := count_place _ _
    have h₂ : cgateCount (inverse prep) = cgateCount prep := inverse_gate_count _
    have h₃ : cgateCount (copy root) = 1 := rfl
    simp only [q, raw, count_place, cgateCount_append, h₁, h₂, h₃]
    omega
  · have h := scratch_card_add e
    omega
  · intro ψ
    let F := xorWrite (fun x (_ : Unit) => pred x)
    have packed (w : Fin m ⊕ Unit → Bool) :
        relabel L.symm (basis (Sum.elim (init (w ∘ Sum.inl)) (w ∘ Sum.inr))) =
          cleanInput (A := Scratch e) (basis w) := by
      rw [clean_basis, ← initialized_chart e init data_init zero_init, relabel_basis]
      apply congrArg basis
      funext j
      exact congrArg (zeroExtend w) (L.symm_apply_apply j)
    have prep_basis (x : Fin m → Bool) (b : Unit → Bool) :
        crun prep (basis (Sum.elim (init x) b)) = basis (Sum.elim (result x) b) := by
      rw [tensor_basis, tensor_basis, show prep = _ from rfl, left_tensor, compute]
    have raw_basis (w : Fin m ⊕ Unit → Bool) :
        crun raw (basis (Sum.elim (init (w ∘ Sum.inl)) (w ∘ Sum.inr))) =
          basis (Sum.elim (init (F w ∘ Sum.inl)) (F w ∘ Sum.inr)) := by
      rw [show raw = _ ++ _ ++ _ from rfl, crun_append, crun_append, prep_basis,
        copy_action, xor_basis]
      have copied :
          xorWrite (fun x (_ : Unit) => x root) (Sum.elim (result (w ∘ Sum.inl)) (w ∘ Sum.inr)) =
            Sum.elim (result (F w ∘ Sum.inl)) (F w ∘ Sum.inr) := by
        funext j
        rcases j with j | ⟨⟩
        · rfl
        · exact congrArg (xor (w (.inr ()))) (root_value (w ∘ Sum.inl))
      rw [copied, ← prep_basis, inverse_cancel prep allowed]
    have hBasis (w : Fin m ⊕ Unit → Bool) :
        crun q (cleanInput (A := Scratch e) (basis w)) = cleanInput (basis w ∘ F) := by
      rw [xor_basis, ← packed w, show q = _ from rfl, place_equiv, raw_basis, packed]
    have expand (f : (Fin m ⊕ Unit → Bool) → Fin m ⊕ Unit → Bool) :
        cleanInput (A := Scratch e) (ψ ∘ f) =
          ∑ w : Fin m ⊕ Unit → Bool, ψ w • cleanInput (basis w ∘ f) := by
      funext x
      by_cases h : ∀ s : Scratch e, x (.inr s) = false
      · simp [cleanInput, h, basis, Finset.sum_ite_eq, mul_ite]
      · simp only [Finset.sum_apply, cleanInput, ite_eq_right h, Pi.smul_apply, smul_eq_mul, mul_zero,
          Finset.sum_const_zero]
    have original :
        cleanInput (A := Scratch e) ψ =
          ∑ w : Fin m ⊕ Unit → Bool, ψ w • cleanInput (basis w) := by
      simpa only [Function.comp_id] using expand id
    rw [original, ← crunLinear_apply, map_sum, expand F]
    simp only [map_smul, crunLinear_apply, hBasis]

end
end DepthReduction.Exact.VasconcelosWideCompareOracle
