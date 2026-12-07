module

public import DepthReduction.Uniform.ShorRadixCountExistence
public import DepthReduction.Uniform.ShorCountPrepColumnCleanWrite

/-! # The existing Hamming-weight witness as a fresh-result counter

The quantified circuit inhabits the native action contract of the
variable-width digit emitter. It is an existential circuit witness.
The separate premise that one fixed transducer emits its bytes
does not follow from the action or width theorem. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit NativeBank ShorCountPrepRadix Exact.WeightProbe

noncomputable section

/-- On a zero result register, the dirty-target XOR oracle produces the
binary weight as a basis ket. -/
theorem writeWeight_basis_fresh {b : ℕ} (x : Copies b → Bool) :
    writeWeight (basis (Sum.elim x (fun _ : Out b => false))) =
      basis (Sum.elim x (fun i : Out b => (weight x).testBit i.val)) := by
  let out := fun i : Out b => (weight x).testBit i.val
  funext v
  let update := Sum.elim (v ∘ Sum.inl)
    (fun i : Out b => xor (v (.inr i)) ((weight (v ∘ Sum.inl)).testBit i.val))
  have eq : update = Sum.elim x (fun _ : Out b => false) ↔ v = Sum.elim x out := by
    constructor
    · intro h
      have same : v ∘ Sum.inl = x := funext fun j => congrFun h (.inl j)
      funext j
      rcases j with j|j
      · exact congrFun same j
      · have val := congrFun h (.inr j)
        change xor (v (.inr j)) ((weight (v ∘ Sum.inl)).testBit j.val) = false at val
        rw [same] at val
        change v (.inr j) = out j
        change xor (v (.inr j)) (out j) = false at val
        cases hv : v (.inr j) <;> cases hw : out j <;> simp_all
    · intro h
      subst v
      funext j
      rcases j with j|j
      · rfl
      · change xor (out j) (out j) = false
        simp
  change basis (Sum.elim x (fun _ : Out b => false)) update = basis (Sum.elim x out) v
  simp [basis,eq]

private theorem clean_countWord {b : ℕ} {S : Type} [Fintype S] (x : Copies b → Bool)
    (out : Out b → Bool) :
    cleanInput (A := S) (basis (Sum.elim x out)) = basis (countWord x out) := by
  rw [clean_tensor,← tensor_basis]
  rfl

/-- The nonuniform constant-depth theorem supplies a numbered native
fresh counter of the precise arity and bounded width used by the
serialized digit join. Its common phase can be passed as a constant
function of the input word. -/
theorem radix_fresh_count_exists :
    ∃ C E : ℕ, ∀ b,
      ∃ (s : ℕ) (p : Program ((Copies b ⊕ Out b) ⊕ Fin s)) (z : ℂ),
        ‖z‖ = 1 ∧ depth p ≤ Manuscript.depthBound ∧
        work b+2*b+s ≤ C*(work b+4)^E ∧
        ∀ x : Copies b → Bool,
          run p (basis (countWord (R := Fin s) x (fun _ => false))) =
            z • basis (countWord x (fun i : Out b => (weight x).testBit i.val)) := by
  obtain ⟨C,E,h⟩ := radix_weight_exists
  refine ⟨C,E,fun b => ?_⟩
  obtain ⟨A,q,⟨z,unit,act⟩,dep,cap⟩ := h b
  let s := Fintype.card A.Wire
  let e := Fintype.equivFin A.Wire
  let j := Equiv.sumCongr (Equiv.refl (Copies b ⊕ Out b)) e
  let p := q.map (Layer.rename j.toEmbedding)
  have carry (ψ : Ket (Copies b ⊕ Out b)) :
      relabel j (cleanInput (A := A.Wire) ψ) = cleanInput ψ := by
    funext w
    have hz : (∀ i : A.Wire, w (.inr (e i)) = false) ↔ ∀ i : Fin s, w (.inr i) = false :=
      ⟨fun h i => by simpa only [Equiv.apply_symm_apply] using h (e.symm i),fun h i => h (e i)⟩
    change (if ∀ i : A.Wire, w (.inr (e i)) = false then ψ (w ∘ Sum.inl) else 0) = _
    unfold cleanInput
    by_cases h : ∀ i : Fin s, w (.inr i) = false
    · exact (ite_eq_left (hz.mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (mt hz.mp h)).trans (ite_eq_right h).symm
  refine ⟨s,p,z,unit,?_,?_,?_⟩
  · simpa only [p,depth,List.length_map] using dep
  · simpa only [s,Fintype.card_sum,Fintype.card_fin] using cap
  · intro x
    rw [← clean_countWord x,← clean_countWord x,← carry,rename_run,act,writeWeight_basis_fresh,
      ← Manuscript.cleanInput_smul,carry,Manuscript.cleanInput_smul]

end

end DepthReduction.Uniform.ShorCountPrepColumn
