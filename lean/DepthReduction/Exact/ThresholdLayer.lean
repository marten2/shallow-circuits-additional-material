module

public import DepthReduction.Exact.Threshold

/-! # Parallel threshold gates with shared input wires -/

@[expose] public section

namespace DepthReduction.Exact.ThresholdLayer

open Circuit NativeBank BigOperators

noncomputable section

set_option synthInstance.maxSize 2048

/-- Each output lists its input occurrences. Multiple occurrences may
read the same input bit. -/
structure Layer (I O : Type) where
  arity : O → ℕ
  source : (o : O) → Fin (arity o) → I
  cutoff : O → ℕ
  negate : O → Bool

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def Layer.value (l : Layer I O) (x : I → Bool) (o : O) : Bool :=
  xor (l.negate o) (decide (l.cutoff o ≤ WeightProbe.weight (x ∘ l.source o)))

def Layer.move (l : Layer I O) (x : I ⊕ O → Bool) : I ⊕ O → Bool :=
  Sum.elim (x ∘ Sum.inl) fun o => xor (x (.inr o)) (l.value (x ∘ Sum.inl) o)

abbrev Member (l : Layer I O) (o : O) := Fin (l.arity o) ⊕ Unit
abbrev Copies (l : Layer I O) := Σ o : O, Fin (l.arity o)
abbrev Active (l : Layer I O) := I ⊕ (O ⊕ Copies l)

instance memberFamilyEq (l : Layer I O) : DecidableEq (Sigma (Member l)) := Classical.decEq _
instance copiesEq (l : Layer I O) : DecidableEq (Copies l) := Classical.decEq _

def rowMove (l : Layer I O) (o : O) (v : Member l o → Bool) : Member l o → Bool :=
  Sum.elim (v ∘ Sum.inl) fun _ => xor (v (.inr ()))
    (xor (l.negate o) (decide (l.cutoff o ≤ WeightProbe.weight (v ∘ Sum.inl))))

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem row_twice (l : Layer I O) (o : O) : Function.Involutive (rowMove l o) := by
  intro v
  funext j
  rcases j with j|⟨⟩
  · rfl
  · let c := xor (l.negate o) (decide (l.cutoff o ≤ WeightProbe.weight (v ∘ Sum.inl)))
    change xor (xor (v (.inr ())) c) c = _
    cases c <;> cases v (.inr ()) <;> rfl

def rowPerm (l : Layer I O) (o : O) : Equiv.Perm (Member l o → Bool) :=
  ⟨rowMove l o,rowMove l o,row_twice l o,row_twice l o⟩

def rowPorts (l : Layer I O) : (Σ o, Member l o) ↪ Active l where
  toFun
    | ⟨o,.inl i⟩ => .inr (.inr ⟨o,i⟩)
    | ⟨o,.inr ()⟩ => .inr (.inl o)
  inj' := by
    rintro ⟨o,i|⟨⟩⟩ ⟨q,j|⟨⟩⟩ h
    · have h' := Sum.inr.inj (Sum.inr.inj h)
      cases h'
      rfl
    · cases h
    · cases h
    · cases Sum.inl.inj (Sum.inr.inj h)
      rfl

def copySource (l : Layer I O) : O ⊕ Copies l → Option I
  | .inl _ => none
  | .inr ⟨o,i⟩ => some (l.source o i)

private theorem row_poly :
    ∃ C E, ∀ {I O : Type} (l : Layer I O) (o : O),
      ∃ (a : Paper.Composition.Register) (p : Program (Member l o ⊕ a.Wire)),
        depth p ≤ 35*Manuscript.depthBound+117 ∧
        Fintype.card (Member l o ⊕ a.Wire) ≤ C*(l.arity o+5)^E ∧
        ∀ ψ, run p (tensor ψ (basis (fun _ => false))) =
          tensor (ψ ∘ (rowPerm l o).symm) (basis (fun _ => false)) := by
  obtain ⟨C,E,H⟩ := WeightFlagBank.oracle_from_zero
  refine ⟨C,E,fun {I O} l o => ?_⟩
  obtain ⟨a,p,d,w,e⟩ := H (WeightFlagDecoder.symmetricTable
    (fun j : Fin (l.arity o+1) => xor (l.negate o) (decide (l.cutoff o ≤ j.val))))
  refine ⟨a,p,d,?_,fun ψ => ?_⟩
  · simpa [Nat.add_assoc] using w
  · simp only [← clean_tensor]
    rw [e]
    apply congrArg cleanInput
    funext x
    unfold WeightFlagBank.oracle
    rfl

/-- A batch of thresholds reads shared inputs through one parallel copy
clock. It XORs all outputs into an arbitrary target ket and restores the
copies and all private work. -/
theorem parallel_threshold :
    ∃ C E, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (l : Layer I O) (m : ℕ), (∀ o, l.arity o ≤ m) →
      ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
        depth p ≤ 35*Manuscript.depthBound+119 ∧
        Fintype.card ((I ⊕ O) ⊕ a.Wire) ≤ Fintype.card I + Fintype.card O*(C*(m+5)^E) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ l.move) := by
  obtain ⟨C,E,H⟩ := row_poly
  refine ⟨C,E,fun {I O} _ _ _ _ l m fan => ?_⟩
  classical
  choose A p dep width act using fun o => H l o
  let S := Σ o, (A o).Wire
  let D := 35*Manuscript.depthBound+117
  obtain ⟨family,df,ef⟩ := ParallelKetFamilies.supplied_family p (rowPerm l)
    (fun _ => basis (fun _ => false)) D dep act
  simp only [ParallelKetFamilies.product_zero_basis] at ef
  let j := rowPorts l
  obtain ⟨mid,g,dm,on,off,eg⟩ := RadixNode.place j family
    (ParallelKetFamilies.familyPerm (rowPerm l)).symm (basis (fun _ => false)) ef
  let step := Scatter.copyWord (copySource l)
  let clock := [Scatter.layer (copySource l)]
  let c := parallel clock ([] : Program S)
  let core := c ++ mid ++ c
  have move (ψ : Ket (Active l)) : run core (cleanInput ψ) = cleanInput (ψ ∘ step ∘ g ∘ step) := by
    have load (χ : Ket (Active l)) : run c (cleanInput χ) = cleanInput (χ ∘ step) := by
      dsimp only [c,clock]
      rw [logical_action,run_singleton]
      exact congrArg cleanInput (funext (Scatter.layer_act _ _))
    dsimp only [core]
    rw [run_append,run_append,load]
    have midAct (χ : Ket (Active l)) : run mid (cleanInput χ) = cleanInput (χ ∘ g) := by
      simpa only [clean_tensor] using eg χ
    rw [midAct,load]
    rfl
  let e : ((I ⊕ O) ⊕ (Copies l ⊕ S)) ≃ Active l ⊕ S :=
    (Equiv.sumAssoc (I ⊕ O) (Copies l) S).symm.trans
      (Equiv.sumCongr (Equiv.sumAssoc I O (Copies l)) (Equiv.refl S))
  let out := core.map (Layer.rename e.symm.toEmbedding)
  let R : Paper.Composition.Register := ⟨Copies l ⊕ S,inferInstance,inferInstance⟩
  refine ⟨R,out,?_,?_,fun ψ => ?_⟩
  · have dc : depth c = 1 := (parallel_depth clock ([] : Program S)).trans ((max_zero _).trans rfl)
    have d : depth out = depth c + (depth mid + depth c) := by simp [out,core,depth]
    rw [d,dc,dm]
    dsimp [D] at df
    omega
  · have same := Fintype.card_congr e
    rw [same]
    simp only [Active,S,Fintype.card_sum,Fintype.card_sigma]
    have local_width (o : O) : Fintype.card (Member l o ⊕ (A o).Wire) ≤ C*(m+5)^E :=
      (width o).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (fan o) 5) E))
    have wsum := Finset.sum_le_sum (s := (Finset.univ : Finset O)) fun o _ => local_width o
    simp only [Member,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at wsum ⊢
    omega
  · let data (v : Active l → Bool) : I ⊕ O → Bool :=
      Sum.elim (v ∘ Sum.inl) (fun o => v (.inr (.inl o)))
    let clear (v : Active l → Bool) := ∀ j : Copies l, v (.inr (.inr j)) = false
    let lifted (φ : Ket (I ⊕ O)) : Ket (Active l) := fun v => if clear v then φ (data v) else 0
    have pack (φ : Ket (I ⊕ O)) : relabel e (cleanInput φ) = cleanInput (lifted φ) := by
      have assoc (χ : Ket ((I ⊕ O) ⊕ Copies l)) :
          relabel (Equiv.sumCongr (Equiv.sumAssoc I O (Copies l)) (Equiv.refl S))
            (cleanInput χ) = cleanInput (relabel (Equiv.sumAssoc I O (Copies l)) χ) := rfl
      change relabel (Equiv.sumCongr (Equiv.sumAssoc I O (Copies l)) (Equiv.refl S))
        (relabel (Equiv.sumAssoc (I ⊕ O) (Copies l) S).symm (cleanInput φ)) = _
      rw [← nested_input (A := Copies l) (B := S) φ]
      have cancel : relabel (Equiv.sumAssoc (I ⊕ O) (Copies l) S).symm
          (relabel (Equiv.sumAssoc (I ⊕ O) (Copies l) S)
            (cleanInput (A := S) (cleanInput (A := Copies l) φ))) =
          cleanInput (A := S) (cleanInput (A := Copies l) φ) := by
        funext x
        simp [relabel,Function.comp_def]
      rw [cancel,assoc]
      apply congrArg cleanInput
      funext v
      have coords : (v ∘ Equiv.sumAssoc I O (Copies l)) ∘ Sum.inl = data v := by
        funext i
        cases i <;> rfl
      unfold relabel cleanInput lifted
      rw [coords]
      rfl
    have eback (φ : Ket (I ⊕ O)) : relabel e.symm (relabel e (cleanInput φ)) = cleanInput φ := by
      funext x
      simp [relabel,Function.comp_def]
    dsimp only [out]
    rw [← eback ψ, pack,rename_run,move,← eback (ψ ∘ l.move),pack]
    apply congrArg (fun φ => relabel e.symm (cleanInput φ))
    funext x
    have ex (v : Active l → Bool) (i : I) : g v (.inl i) = v (.inl i) := by
      apply off
      rintro ⟨⟨o,k|⟨⟩⟩,e⟩ <;> cases e
    have copies (v : Active l → Bool) (o : O) (i : Fin (l.arity o)) :
        g v (.inr (.inr ⟨o,i⟩)) = v (.inr (.inr ⟨o,i⟩)) :=
      congrFun (on v) ⟨o,.inl i⟩
    have target (v : Active l → Bool) (o : O) :
        g v (.inr (.inl o)) = xor (v (.inr (.inl o)))
          (xor (l.negate o) (decide (l.cutoff o ≤ WeightProbe.weight (fun i => v (.inr (.inr ⟨o,i⟩)))))) :=
      congrFun (on v) ⟨o,.inr ()⟩
    have data_in (i : I) : step (g (step x)) (.inl i) = x (.inl i) := ex _ i
    have work (ij : Copies l) : step (g (step x)) (.inr (.inr ij)) = x (.inr (.inr ij)) := by
      obtain ⟨o,i⟩ := ij
      let d := x (.inl (l.source o i))
      change xor (g (step x) (.inr (.inr ⟨o,i⟩))) (g (step x) (.inl (l.source o i))) = _
      rw [copies,ex]
      change xor (xor (x (.inr (.inr ⟨o,i⟩))) d) d = _
      cases d <;> cases x (.inr (.inr ⟨o,i⟩)) <;> rfl
    have guard : clear (step (g (step x))) ↔ clear x := by simp only [clear,work]
    change (if clear (step (g (step x))) then ψ (data (step (g (step x)))) else 0) =
      if clear x then ψ (l.move (data x)) else 0
    by_cases zero : clear x
    · rw [ite_eq_left (guard.mpr zero),ite_eq_left zero]
      apply congrArg ψ
      funext i
      rcases i with i|o
      · exact data_in i
      · have pull (j : Fin (l.arity o)) :
            step x (.inr (.inr ⟨o,j⟩)) = x (.inl (l.source o j)) := by
          change xor (x (.inr (.inr ⟨o,j⟩))) _ = _
          rw [zero ⟨o,j⟩,Bool.false_xor]
          rfl
        change xor (g (step x) (.inr (.inl o))) false = _
        rw [Bool.xor_false,target]
        change xor (xor (x (.inr (.inl o))) false) _ = _
        rw [Bool.xor_false, funext pull]
        rfl
    · rw [ite_eq_right (fun k => zero (guard.mp k)),ite_eq_right zero]

end
end DepthReduction.Exact.ThresholdLayer
