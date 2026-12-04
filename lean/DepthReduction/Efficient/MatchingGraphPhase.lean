module

public import DepthReduction.GraphPhase

/-! # Three clocks for the graph phase of a bipartite matching -/

@[expose] public section
namespace DepthReduction.Circuit.GraphPhase

open CoherentWrite

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

/-- Preserve the old graph workspace even when it initially carries data.
Its bits contribute a sign together with the second endpoints. -/
theorem compile_full_action (u v : B → A) (ψ : Ket (A ⊕ B)) :
    run (compile u v) ψ =
      fun x => (∏ i, Slots.phase (x (.inl (u i)) && xor (x (.inr i)) (x (.inl (v i))))) * ψ x := by
  have decomp : compile u v =
      [Scatter.layer (some ∘ v)] ++ ports u ++ [Scatter.layer (some ∘ v)] := rfl
  rw [decomp, run_append, run_append]
  funext x
  rw [run_singleton, Scatter.layer_act, ports_action, run_singleton, Scatter.layer_act, Scatter.copy_twice]
  simp [Scatter.copyWord, Function.comp_apply, Bool.and_comm]

variable (u v : B → A) (hv : Function.Injective v) (separate : ∀ i j, u i ≠ v j)

abbrev Control := {a : A // a ∉ Set.range v}

noncomputable def matchingLayout : Control v ⊕ (B ⊕ B) ≃ A ⊕ B := by
  classical
  let dest := Equiv.ofInjective v hv
  let combine := (Equiv.sumCongr (Equiv.refl (Control v)) dest).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun a : A => a ∈ Set.range v)))
  exact (Equiv.sumAssoc (Control v) B B).symm.trans (Equiv.sumCongr combine (Equiv.refl _))


def matchingControl (j : B ⊕ B) : Control v :=
  ⟨u (j.elim id id), fun h => by obtain ⟨i, hi⟩ := h; exact separate _ i hi.symm⟩

/-- Both the target endpoint and its old port receive a fanout from the
first endpoint in the conjugated basis. -/
noncomputable def matchingCompile : Program (A ⊕ B) := by
  classical
  exact (ports (matchingControl u v separate)).map (Layer.rename (matchingLayout v hv).toEmbedding)

theorem matching_compile_depth : depth (matchingCompile u v hv separate) = 3 := by
  simp only [matchingCompile, depth, List.length_map]
  rfl

theorem matching_compile_exact (ψ : Ket (A ⊕ B)) :
    run (matchingCompile u v hv separate) ψ = run (compile u v) ψ := by
  classical
  let e := matchingLayout v hv
  have inv (x : (A ⊕ B) → Bool) : (x ∘ e) ∘ e.symm = x := by
    funext x
    simp [Function.comp_def]
  have ready : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    exact congrArg ψ (inv x)
  conv_lhs => arg 2; rw [← ready]
  change run ((ports (matchingControl u v separate)).map (Layer.rename e.toEmbedding)) _ = _
  rw [rename_run, compile_full_action]
  funext x
  change run (ports (matchingControl u v separate)) (relabel e.symm ψ) (x ∘ e) = _
  rw [ports_action, Fintype.prod_sum_type]
  change ((∏ i, Slots.phase (x (.inl (v i)) && x (.inl (u i)))) *
    (∏ i, Slots.phase (x (.inr i) && x (.inl (u i))))) * ψ ((x ∘ e) ∘ e.symm) = _
  rw [inv, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases x (.inl (u i)) <;> cases x (.inl (v i)) <;> cases x (.inr i) <;> norm_num [Slots.phase]

end DepthReduction.Circuit.GraphPhase
