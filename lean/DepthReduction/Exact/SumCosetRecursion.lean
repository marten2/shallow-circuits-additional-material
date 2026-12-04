module

public import DepthReduction.Exact.SumTreePadding
public import DepthReduction.Exact.SumCosetSeed
public import DepthReduction.Exact.SuppliedCompression

/-! # The online parent permutation and the recursive preparations -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit NativeBank BigOperators
open SumTree
open RadixNode (Output)

noncomputable section

set_option synthInstance.maxSize 2048

private theorem idle_prep (U : Type) [DecidableEq U] :
    run ([] : Program (U ⊕ Empty)) (basis (fun _ => false)) =
      tensor (basis (fun _ => false)) (basis (fun _ => false)) := by
  rw [run_nil, ParallelKetFamilies.tensor_zero_basis]

/-- Supply the parent as two circuits, so the first compiler sees only
the online arithmetic. The preparation scratch is accounted for separately. -/
theorem parent_online :
    ∃ C E : ℕ, ∀ b r h s k D (_le : k ≤ b*r) (_fit : s ≤ (2^b)^h),
      ∀ (B : Paper.Composition.Register) (sub : Program (SubtractionPreparation.Words k ⊕ B.Wire)),
        (∀ ψ, run sub (cleanInput ψ) = cleanInput (ψ ∘ Subtraction.addition)) →
      ∀ (A : RadixColumn.Site b → Paper.Composition.Register)
        (p : (t : RadixColumn.Site b) → Program
          (WeightProbe.Coset (RadixColumn.Size b) t.2.val ⊕ (A t).Wire))
        (z : RadixColumn.Site b → ℂ),
        (∀ t, depth (p t) ≤ D) →
        (∀ t, run (p t) (basis (fun _ => false)) =
          tensor (z t • SumCoset.signed (RadixColumn.Size b + 1) t.2.val)
            (basis (fun _ => false))) →
        ∃ (R S : Paper.Composition.Register) (ρ : Ket R.Wire)
          (q : Program ((Fin (s+1) × Fin k) ⊕ R.Wire)) (prep : Program (R.Wire ⊕ S.Wire)),
          depth q ≤ 2 * (5 * (h * (5 * (r * (30 * Manuscript.depthBound + 119)) + 1)) + 1)
            + depth sub ∧ depth prep ≤ D ∧
          Fintype.card R.Wire ≤ (2^b)^h * (r*b) + k + (r*b + nodes (2^b) h *
            (r*b + ((r+1)*b + r*b) + C*(2^b+4)^E) + Fintype.card B.Wire) ∧
          Fintype.card S.Wire = nodes (2^b) h * (∑ t, Fintype.card (A t).Wire) ∧
          (∀ ψ, run q (tensor ψ ρ) = tensor (ψ ∘ (perm s k).symm) ρ) ∧
          run prep (basis (fun _ => false)) = tensor ρ (basis (fun _ => false)) := by
  obtain ⟨C,E,H⟩ := RadixNode.circuit_polynomial
  refine ⟨C,E,fun b r h s k D le fit B sub esub A p z dp ep => ?_⟩
  obtain ⟨w,n,dn,wn,en⟩ := H b r
  let R : Paper.Composition.Register :=
    ⟨RadixNode.Scratch b r ⊕ RadixColumn.Resource w,inferInstance,inferInstance⟩
  let S : Paper.Composition.Register :=
    ⟨Empty ⊕ (Σ t : RadixColumn.Site b, (A t).Wire),inferInstance,inferInstance⟩
  let θ : Ket R.Wire := tensor (basis (fun _ => false)) (RadixColumn.resource w)
  let phase : ℂ := ∏ t, z t
  obtain ⟨v,dv,ev⟩ := RadixColumn.prepare_resource_phased w A p z D dp ep
  obtain ⟨u,du,eu⟩ := ParallelKetFamilies.prepare_pair [] v _ _ (idle_prep (RadixNode.Scratch b r)) ev
  have move (ψ : Ket (RadixNode.Digits b r ⊕ Output b r)) :
      run n (tensor ψ (phase • θ)) = tensor (ψ ∘ RadixNode.radixMove) (phase • θ) :=
    RadixNode.supplied_smul n θ _ phase en ψ
  have ready : run u (basis (fun _ => false)) = tensor (phase • θ) (basis (fun _ => false)) := by
    rw [eu]
    funext x
    simp only [tensor, θ, phase, Pi.smul_apply, smul_eq_mul]
    ac_rfl
  obtain ⟨a,t,ρ,c,e,dc,de,wa,wt,ec,ee⟩ := supplied_from_node h R S _ n u move ready
  obtain ⟨x,dx,ex⟩ := subtract_root_with le a c B sub esub ρ ec
  let B' : Paper.Composition.Register := ⟨Output b r ⊕ (a.Wire ⊕ B.Wire),
    inferInstance,inferInstance⟩
  let η : Ket B'.Wire := tensor (basis (fun _ => false)) (tensor ρ (basis (fun _ => false)))
  obtain ⟨q,dq,eq⟩ := padded_pivot_supplied le fit B' x η ex
  obtain ⟨e₁,d₁,h₁⟩ := ParallelKetFamilies.prepare_pair e [] ρ _
    ee (idle_prep B.Wire)
  obtain ⟨e₂,d₂,h₂⟩ := ParallelKetFamilies.prepare_pair [] e₁ _ _
    (idle_prep (Output b r)) h₁
  obtain ⟨e₃,d₃,h₃⟩ := ParallelKetFamilies.prepare_pair [] e₂ _ _
    (idle_prep (Padding le fit)) h₂
  let T : Paper.Composition.Register := ⟨Empty ⊕ (Empty ⊕ (t.Wire ⊕ Empty)),
    inferInstance,inferInstance⟩
  let V : Paper.Composition.Register := ⟨Padding le fit ⊕ B'.Wire,inferInstance,inferInstance⟩
  refine ⟨V,T,tensor (basis (fun _ => false)) η,q,e₃,?_,?_,?_,?_,eq,h₃⟩
  · rw [dq]
    refine dx.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (dc.trans ?_)) _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left h dn)) 1
  · rw [d₃,d₂,d₁]
    exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le
      (de.trans (du.le.trans (max_le (Nat.zero_le _) dv))) (Nat.zero_le _)))
  · have pad : Fintype.card (Padding le fit) ≤ (2^b)^h * (r*b) + k := by
      have m := Fintype.card_le_of_injective (Subtype.val : Padding le fit → _) Subtype.val_injective
      rwa [Fintype.card_sum,leaf_card,Fintype.card_fin] at m
    have qwidth : Fintype.card R.Wire ≤ ((r+1)*b + r*b) + C*(2^b+4)^E := by
      change Fintype.card (RadixNode.Scratch b r ⊕ RadixColumn.Resource w) ≤ _
      simp only [RadixNode.Scratch, Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at wn ⊢
      exact Nat.add_le_add_left wn _
    change Fintype.card (Padding le fit ⊕ (Output b r ⊕ (a.Wire ⊕ B.Wire))) ≤ _
    have wA : Fintype.card a.Wire ≤ nodes (2^b) h *
        (r*b + ((r+1)*b + r*b) + C*(2^b+4)^E) := by
      rw [wa,scratch_card, ← Nat.mul_add]
      apply Nat.mul_le_mul_left
      simpa only [Nat.add_assoc] using Nat.add_le_add_left qwidth (r*b)
    simp only [Output,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · change Fintype.card (Empty ⊕ (Empty ⊕ (t.Wire ⊕ Empty))) = _
    simp only [Fintype.card_sum, Fintype.card_empty, zero_add, add_zero, wt]
    change nodes (2^b) h * Fintype.card (Empty ⊕ (Σ t : RadixColumn.Site b, (A t).Wire)) = _
    simp [Fintype.card_sum, Fintype.card_sigma]

/-- The second compiler sees a depth bound independent of the radix,
the parent shape and the width of the constituent circuits. -/
def secondDepth : ℕ := 6 * Manuscript.depthBound + 3

/-- Two compiler calls reduce the completed parent preparation to the
target depth. The bound retains the intermediate width explicitly. -/
theorem compile_parent_step {s k : ℕ}
    (R S : Paper.Composition.Register) (ρ : Ket R.Wire)
    (p : Program ((Fin (s+1) × Fin (k+1)) ⊕ R.Wire)) (q : Program (R.Wire ⊕ S.Wire))
    (M D : ℕ) (width : Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ R.Wire) ≤ M)
    (onlineDepth : depth p ≤ D) (childDepth : depth q ≤ Manuscript.depthBound)
    (prep : run q (basis (fun _ => false)) = tensor ρ (basis (fun _ => false)))
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (ψ ∘ (perm s (k+1)).symm) ρ) :
    let W := Manuscript.Assembly.mainPolynomial M D *
      (2*M+2)^(Manuscript.Assembly.mainExponent*(D+1)^2) + Fintype.card S.Wire
    ∃ (a : Paper.Composition.Register) (c : Program ((Fin (s+1) × Fin (k+1)) ⊕ a.Wire)),
      depth c ≤ Manuscript.depthBound ∧
      Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ a.Wire) ≤
        Manuscript.Assembly.mainPolynomial W secondDepth *
          (2*W+2)^(Manuscript.Assembly.mainExponent*(secondDepth+1)^2) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ run c (basis (fun _ => false)) =
        z • cleanInput (SumCoset.signed (s+1) k) := by
  intro W
  obtain ⟨a,u,⟨z,hz,eu⟩,du,wu⟩ :=
    SuppliedCompression.isolate R S ρ p q (· ∘ (perm s (k+1)).symm) M D
      width onlineDepth prep act
  obtain ⟨seed,ds,es⟩ := native_signedSeed s k
  let src := parallel seed ([] : Program a.Wire) ++ u
  let F (ψ : Ket (Fin (s+1) × Fin (k+1))) := run seed ψ ∘ (perm s (k+1)).symm
  have action : Clean src F := by
    refine ⟨z,hz,fun ψ => ?_⟩
    dsimp only [src,F]
    rw [run_append, clean_tensor, parallel_run, run_nil, ← clean_tensor, eu]
  have sourceDepth : depth src ≤ secondDepth := by
    have d : depth src = depth (parallel seed ([] : Program a.Wire)) + depth u := by
      simp [src,depth]
    rw [d, parallel_depth, show depth ([] : Program a.Wire) = 0 from rfl, max_zero, ds]
    unfold secondDepth
    omega
  obtain ⟨b,c,⟨t,ht,ec⟩,dc,wc⟩ :=
    CleanCompression.compress_native_clean a src F W secondDepth wu sourceDepth action
  refine ⟨b,c,dc,wc,t,ht,?_⟩
  rw [← ParallelKetFamilies.tensor_zero_basis, ← clean_tensor, ec]
  simp only [F, es, prepare_signed]


end
end DepthReduction.Exact.SumCosetPrep
