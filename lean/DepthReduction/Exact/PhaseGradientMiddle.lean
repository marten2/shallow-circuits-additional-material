module

public import DepthReduction.Exact.Arithmetic

/-! # The exact endpoint flag and controlled-increment middle circuit -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open Circuit SubtractionWrite
open Paper.Composition (Register)

noncomputable section

abbrev Active (k : ℕ) := (Unit ⊕ Fin k) ⊕ Unit

/-- Pull back a flip of the endpoint flag. The flag is computed before
incrementing, including in the zero-control branch. -/
def flagPull (x : Active k → Bool) : Active k → Bool :=
  Sum.elim (x ∘ Sum.inl) fun _ =>
    xor (x (.inr ())) (decide (∀ i : Fin k, x (.inl (.inr i)) = true))

/-- The pullback of controlled modular increment leaves the flag alone. -/
def incrementPull (x : Active k → Bool) : Active k → Bool :=
  Sum.elim (ControlledIncrement.backwards (x ∘ Sum.inl)) (x ∘ Sum.inr)

private def flagLayout (k : ℕ) : ((Fin k ⊕ Unit) ⊕ Unit) ≃ Active k :=
  (Equiv.sumComm (Fin k ⊕ Unit) Unit).trans (Equiv.sumAssoc Unit (Fin k) Unit).symm

private def mcxPull (v : Fin k ⊕ Unit → Bool) : Fin k ⊕ Unit → Bool :=
  Sum.elim (v ∘ Sum.inl) fun _ =>
    xor (v (.inr ())) (decide (∀ i, v (.inl i) = true))

private theorem flag_threshold :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program ((Fin k ⊕ Unit) ⊕ R.Wire)),
      depth p ≤ 35*Manuscript.depthBound+119 ∧
      Fintype.card ((Fin k ⊕ Unit) ⊕ R.Wire) ≤ k+C*(k+5)^E ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ mcxPull) := by
  obtain ⟨C,E,H⟩ := ThresholdLayer.parallel_threshold
  refine ⟨C,E,fun k => ?_⟩
  let l : ThresholdLayer.Layer (Fin k) Unit :=
    ⟨fun _ => k,fun _ i => i,fun _ => k,fun _ => false⟩
  obtain ⟨R,p,d,w,e⟩ := H l k (fun _ => le_rfl)
  refine ⟨R,p,d,by simpa [Nat.mul_assoc] using w,fun ψ => ?_⟩
  rw [e]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext j
  rcases j with i|⟨⟩
  · rfl
  · have hh : k ≤ WeightProbe.weight (x ∘ Sum.inl) ↔ ∀ i, x (.inl i) = true := by
      change _ ↔ ∀ i, (x ∘ Sum.inl) i = true
      rw [← weight_full_iff (x ∘ Sum.inl)]
      exact ⟨fun h => le_antisymm (WeightProbe.weight_le _) h,fun h => h.ge⟩
    change xor (x (.inr ())) (xor false (decide (k ≤ WeightProbe.weight (x ∘ Sum.inl)))) =
      xor (x (.inr ())) (decide (∀ i : Fin k, x (.inl i) = true))
    simp only [Bool.false_xor,hh]

/-- Native middle of the endpoint-flagged gadget, with all additional
arithmetic work initially and finally zero. -/
theorem middle_circuit :
    ∃ C E A B : ℕ, ∀ k : ℕ, ∃ (R : Register) (p : Program (Active k ⊕ R.Wire)),
      depth p ≤ 35*Manuscript.depthBound+119+Arithmetic.incrementDepth ∧
      Fintype.card (Active k ⊕ R.Wire) ≤
        2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ flagPull ∘ incrementPull) := by
  obtain ⟨C,E,H⟩ := flag_threshold
  obtain ⟨A,B,K⟩ := Arithmetic.increment_native
  refine ⟨C,E,A,B,fun k => ?_⟩
  obtain ⟨U,p,dp,wp,hp⟩ := H k
  obtain ⟨V,q,dq,wq,hq⟩ := K k
  let e := flagLayout k
  let f := Equiv.sumCongr e (Equiv.refl U.Wire)
  let r := (carrySpectator (J := Unit) p).map (Layer.rename f.toEmbedding)
  let s := carrySpectator (J := Unit) q
  refine ⟨U.sum V,onSharedData r s,?_,?_,?_⟩
  · have dr : depth r = depth p := by
      simp only [r,carrySpectator,depth,List.length_map]
      exact (parallel_depth p ([] : Program Unit)).trans (max_zero _)
    have ds : depth s = depth q := by
      simp only [s,carrySpectator,depth,List.length_map]
      exact (parallel_depth q ([] : Program Unit)).trans (max_zero _)
    rw [onSharedData_depth,dr,ds]
    omega
  · change Fintype.card (Active k ⊕ (U.Wire ⊕ V.Wire)) ≤ _
    simp only [Active,ControlledIncrement.Wire,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at *
    omega
  · have hr (ψ : Ket (Active k)) : run r (cleanInput ψ) = cleanInput (ψ ∘ flagPull) := by
      have pack (φ : Ket (Active k)) :
          relabel f (cleanInput (A := U.Wire) (relabel e.symm φ)) = cleanInput φ := by
        change cleanInput (relabel e (relabel e.symm φ)) = cleanInput φ
        apply congrArg cleanInput
        funext x
        apply congrArg φ
        funext j
        simp [Function.comp_def]
      have pull (χ : Ket ((Fin k ⊕ Unit) ⊕ Unit)) :
          relabel f (cleanInput (A := U.Wire) χ) = cleanInput (relabel e χ) := rfl
      change run r (cleanInput ψ) = _
      rw [← pack ψ]
      unfold r
      rw [rename_run,carrySpectator_exact _ _ hp,pull]
      apply congrArg cleanInput
      funext x
      apply congrArg ψ
      funext j
      rcases j with (b|i)|z
      · cases b; rfl
      · rfl
      · cases z; rfl
    have hs (ψ : Ket (Active k)) : run s (cleanInput ψ) = cleanInput (ψ ∘ incrementPull) :=
      carrySpectator_exact _ _ hq ψ
    intro ψ
    rw [onSharedData_exact _ _ _ _ hr hs]
    rfl

end
end DepthReduction.Exact.PhaseGradientBlock
