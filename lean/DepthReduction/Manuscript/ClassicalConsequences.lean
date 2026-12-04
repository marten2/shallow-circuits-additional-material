module

public import DepthReduction.Manuscript.ClassicalInputs

/-! # Classical fan-in-two XOR oracles -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Exact.FanoutExpansion Assembly

noncomputable section

def evalTrees {I O : Type} {d : ℕ} (f : O → Tree I d) (x : I → Bool) (o : O) :=
  value (f o) (x ∘ labels (f o))

def leafSources {I O : Type} {d : ℕ} (f : O → Tree I d) (j : Σ _ : O, Leaves d) : I :=
  labels (f j.1) j.2

theorem forest_width (O : Type) [Fintype O] (d : ℕ) :
    Fintype.card (((Σ _ : O, Leaves d) ⊕ O) ⊕ ForestScratch O d) =
      Fintype.card O * (2*2^d) := by
  have h := Fintype.card_congr (forestLayout O d)
  simp only [Fintype.card_sum,Fintype.card_sigma,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_id] at h ⊢
  calc
    _ = (Fintype.card O * Fintype.card (Leaves d) + Fintype.card (ForestScratch O d)) +
        Fintype.card O := by ac_rfl
    _ = _ := by
      rw [h, ← Nat.mul_succ]
      exact congrArg (Fintype.card O * ·) (wires_card d)

/-- Ordinary implementation of a fan-in-two forest with shared inputs.
Only the two exterior copy boundaries pay logarithmic depth. -/
theorem ordinary_oracle {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {d : ℕ} (f : O → Tree I d) :
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      OrdinaryProgram p ∧
      depth p ≤ 215*d+5+2*(2*Nat.clog 2 (Fintype.card I+Fintype.card O*2^d)+1) ∧
      Fintype.card ((I ⊕ O) ⊕ a.Wire) = Fintype.card I+Fintype.card O*(2*2^d) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (evalTrees f)) := by
  classical
  obtain ⟨p,dp,op,ep⟩ := forest_oracle f
  let L := Σ _ : O, Leaves d
  let A := ForestScratch O d
  let src : L → I := leafSources f
  let M := Fintype.card I+Fintype.card O*2^d
  have width : Fintype.card (I ⊕ L) = M := by
    simp [M,L,Fintype.card_sum,Fintype.card_sigma,leaves_card]
  let layer := Scatter.layer (some ∘ src)
  have size (g : Gate (I ⊕ L)) : g.support.card ≤ M :=
    (Finset.card_le_univ g.support).trans_eq width
  obtain ⟨copy,dc,oc,_,ec⟩ := expand_layer layer M (fun g _ => size g)
  have exact_copy (ψ : Ket (I ⊕ L)) : run copy ψ = ψ ∘ Scatter.copyWord (some ∘ src) := by
    rw [ec,run_singleton]
    exact funext (Scatter.layer_act _ _)
  obtain ⟨q,dq,oq,eq⟩ := connect_inputs src copy p (forestValue f) 1 exact_copy
    (fun ψ => by simpa only [one_smul] using ep ψ)
  let a : Paper.Composition.Register := ⟨L ⊕ A,inferInstance,inferInstance⟩
  refine ⟨a,q,oq oc op,?_,?_,fun ψ => ?_⟩
  · rw [dq]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 dc) dp).trans_eq (Nat.add_comm _ _)
  · change Fintype.card ((I ⊕ O) ⊕ (L ⊕ A)) = _
    have w := forest_width O d
    simp only [L,A,Fintype.card_sum,Nat.add_assoc] at w ⊢
    omega
  · have act := eq ψ
    rw [one_smul] at act
    exact act

/-- A slice whose shared-input fanout is placed outside the ordinary
compression. The two exterior fanout layers keep the depth at h_*+2. -/
theorem compiled_slice {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {d : ℕ} (f : O → Tree I d) (b : ℕ) (fits : d ≤ b) :
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (evalTrees f)) ∧ depth p ≤ depthBound+2 ∧
      Fintype.card ((I ⊕ O) ⊕ a.Wire) ≤ Fintype.card I+
        ordinaryPolynomial (Fintype.card O*(2*2^b)) (215*b+5) *
          2^(ordinaryExponent*(215*b+6)^2) := by
  classical
  obtain ⟨p,dp,op,ep⟩ := forest_oracle f
  let L := Σ _ : O, Leaves d
  let R : Paper.Composition.Register := ⟨ForestScratch O d,inferInstance,inferInstance⟩
  have width : Fintype.card ((L ⊕ O) ⊕ R.Wire) ≤ Fintype.card O*(2*2^b) :=
    (forest_width O d).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) fits)))
  have small : depth p ≤ 215*b+5 := dp.trans (by omega)
  obtain ⟨a,q,⟨z,hz,eq⟩,dq,wq⟩ := Exact.CleanCompression.compress R p
    (· ∘ xorWrite (forestValue f)) _ _ width small op ep
  let src : L → I := leafSources f
  let copy := [Scatter.layer (some ∘ src)]
  have exact_copy (ψ : Ket (I ⊕ L)) : run copy ψ = ψ ∘ Scatter.copyWord (some ∘ src) :=
    (run_singleton _ _).trans (funext (Scatter.layer_act _ _))
  obtain ⟨r,dr,_,hr⟩ := connect_inputs src copy q (forestValue f) z exact_copy eq
  let A : Paper.Composition.Register := ⟨L ⊕ a.Wire,inferInstance,inferInstance⟩
  refine ⟨A,r,⟨z,hz,fun ψ => ?_⟩,?_,?_⟩
  · exact hr ψ
  · rw [dr,show depth copy = 1 from rfl]
    omega
  · change Fintype.card ((I ⊕ O) ⊕ (L ⊕ a.Wire)) ≤ _
    rw [show 215*b+5+1 = 215*b+6 by omega] at wq
    simp only [L,Fintype.card_sum,Nat.add_assoc] at wq ⊢
    omega

/-- Classical part (ii) in explicit resource form. The workspace bound
uses the ordinary depth of the unrolled evaluator. -/
theorem nc_oracle_unrolled {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {d : ℕ} (f : O → Tree I d) :
    let M := Fintype.card I+Fintype.card O*(2*2^d)
    let D := 215*d+5+2*(2*Nat.clog 2 (Fintype.card I+Fintype.card O*2^d)+1)
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (evalTrees f)) ∧ depth p ≤ depthBound ∧
      Fintype.card ((I ⊕ O) ⊕ a.Wire) ≤
        ordinaryPolynomial M D * 2^(ordinaryExponent*(D+1)^2) := by
  intro M D
  obtain ⟨a,p,op,dp,wp,ep⟩ := ordinary_oracle f
  exact Exact.CleanCompression.compress a p _ M D wp.le dp op ep

end

end DepthReduction.Manuscript.Classical
