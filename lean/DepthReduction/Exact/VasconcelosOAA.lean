module

public import DepthReduction.Exact.VasconcelosAmplification
public import DepthReduction.Exact.ZeroReflection
public import DepthReduction.Exact.ContinuousIsometry
public import DepthReduction.Manuscript.ApproxParallel
public import DepthReduction.CircuitGateCount

/-! # Native robust amplification for an approximate diagonal block

The phase comparison covers the entire output register. The workspace of
the reflection is separate from the address and can be reused on each call.
-/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

open Circuit ObliviousAA Manuscript FanoutExpansion

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem ordinary_inverse {W : Type} [DecidableEq W] (p : Program W)
    (ok : OrdinaryProgram p) : OrdinaryProgram (Inverse.program p) := by
  have correction (l : Layer W) (b : Bool) (g : Gate W)
      (hg : g ∈ (Inverse.correctionLayer l b).gates) : IsOrdinary g := by
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hg
    cases a <;> cases b <;> simp [Inverse.corrector] at ha <;> subst g <;> trivial
  induction p with
  | nil => simp [OrdinaryProgram, Inverse.program]
  | cons l p ih =>
    apply ordinary_append (ih (fun l' hm => ok l' (List.mem_cons_of_mem _ hm)))
    intro l' hm g hg
    change l' ∈ [_, _, _, Inverse.reversed l] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact correction _ _ _ hg
    · exact correction _ _ _ hg
    · exact correction _ _ _ hg
    · exact ok l List.mem_cons_self g (List.mem_reverse.mp hg)

private theorem native_inverse_action {W : Type} [Fintype W] [DecidableEq W]
    (q : Program W) (ψ : RegisterKet W) :
    let Q := continuousUnitary (ofNative q) (nativePhase_ofNative q)
    run (Inverse.program q) ψ.ofLp = (Q.symm ψ).ofLp := by
  dsimp only
  let Q := continuousUnitary (ofNative q) (nativePhase_ofNative q)
  have act (v : RegisterKet W) : (Q v).ofLp = run q v.ofLp := by
    rw [continuousUnitary_apply, crun_ofNative]
  rw [← show (Q (Q.symm ψ)).ofLp = ψ.ofLp by rw [Q.apply_symm_apply], act, Inverse.cancel]

/-- Compile the two reflections and the forward/inverse calls on a
common layout. Zero-initialized reflection workspace is restored even
when the input to a reflection has leaked out of the logical sector. -/
theorem amplify_native_approx
    (q : Program (Fin 1 ⊕ A)) (f : Program ((Fin 1 ⊕ A) ⊕ B))
    (oq : OrdinaryProgram q) (ofl : OrdinaryProgram f)
    (reflection : ∀ ψ, run f (cleanInput ψ) = cleanInput (zeroReflection ψ))
    (z u : ℂ) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : δ ≤ 1/8)
    (near : ‖z-(2⁻¹ : ℂ)*u‖ ≤ δ)
    (block : ∀ (ψ : Ket (Fin 1)) (x : Fin 1 → Bool),
      run q (cleanInput ψ) (Sum.elim x (fun _ => false)) = diagonalCoefficient z x * ψ x) :
    ∃ p : Program (Fin 1 ⊕ (A ⊕ B)),
      CleanApprox p (diagonalRotation u hu).toLinearIsometry.toContinuousLinearMap (14*δ) ∧
      OrdinaryProgram p ∧ depth p = 6*depth q+2*depth f ∧
      gateCount p ≤ 6*gateCount q+2*gateCount f := by
  let Q := continuousUnitary (ofNative q) (nativePhase_ofNative q)
  let J := cleanEmbedding (Fin 1) A
  let e := Equiv.sumAssoc (Fin 1) A B
  let lift := (wireIsometry e).comp (cleanEmbedding (Fin 1 ⊕ A) B)
  let a := parallel q ([] : Program B)
  let inv := parallel (Inverse.program q) ([] : Program B)
  let p := (a++f++inv++f++a).map (Layer.rename e.toEmbedding)
  let amp (ψ : RegisterKet (Fin 1)) :=
    Q (reflect J (Q.symm (reflect J (Q (J ψ)))))
  have embed {L S : Type} [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
      (ψ : RegisterKet L) : (cleanEmbedding L S ψ).ofLp = cleanInput ψ.ofLp :=
    funext (cleanEmbedding_apply ψ)
  have act (v : RegisterKet (Fin 1 ⊕ A)) : (Q v).ofLp = run q v.ofLp := by
    rw [continuousUnitary_apply, crun_ofNative]
  have inverse (v : RegisterKet (Fin 1 ⊕ A)) : (Q.symm v).ofLp = run (Inverse.program q) v.ofLp :=
    (native_inverse_action q v).symm
  have bx (ψ : RegisterKet (Fin 1)) (x : Fin 1 → Bool) :
      (ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J ψ))) x =
        diagonalCoefficient z x * ψ x := by
    rw [show J = cleanEmbedding (Fin 1) A from rfl, cleanCompression_apply]
    exact congrFun (act (J ψ)) _ |>.trans (by rw [show (J ψ).ofLp = cleanInput ψ.ofLp from embed ψ]; exact block _ _)
  have lift_action (v : RegisterKet (Fin 1 ⊕ A)) :
      (lift v).ofLp = relabel e (cleanInput v.ofLp) := by
    change relabel e ((cleanEmbedding (Fin 1 ⊕ A) B v).ofLp) = _
    rw [embed]
  have lift_embed (ψ : RegisterKet (Fin 1)) :
      lift (J ψ) = cleanEmbedding (Fin 1) (A ⊕ B) ψ := by
    apply WithLp.ofLp_injective 2
    rw [lift_action, show (J ψ).ofLp = cleanInput ψ.ofLp from embed ψ, nested_input, embed]
  have arranged (ψ : RegisterKet (Fin 1)) :
      nativeIsometry p (cleanEmbedding (Fin 1) (A ⊕ B) ψ) = lift (amp ψ) := by
    apply WithLp.ofLp_injective 2
    have native (v : RegisterKet (Fin 1 ⊕ (A ⊕ B))) :
        (nativeIsometry p v).ofLp = run p v.ofLp := funext (nativeIsometry_apply p v)
    rw [native, ←lift_embed, lift_action, show p = _ from rfl, rename_run]
    rw [lift_action]
    congr 2
    dsimp only [amp]
    rw [act, ←zeroReflection_is_reflect, inverse, ←zeroReflection_is_reflect, act]
    simp only [a, inv, run_append, logical_action, reflection]
  have err (ψ : RegisterKet (Fin 1)) : ‖amp ψ - (-1 : ℂ) • J (diagonalRotation u hu ψ)‖ ≤ 14*δ*‖ψ‖ := by
    have robust := amplify_diagonal_approx J Q z u hu δ hδ near bx ψ
    rw [neg_one_smul, sub_neg_eq_add]
    change ‖-amp ψ - J (diagonalRotation u hu ψ)‖ ≤ _ at robust
    rw [show -amp ψ - J (diagonalRotation u hu ψ) = -(amp ψ + J (diagonalRotation u hu ψ)) by
      abel, norm_neg] at robust
    exact robust
  have δ0 := (norm_nonneg _).trans near
  refine ⟨p, cleanApprox_of_pointwise (by positivity) (-1) (by simp) (fun ψ => ?_), ?_, ?_, ?_⟩
  · change ‖nativeIsometry p (cleanEmbedding (Fin 1) (A ⊕ B) ψ) -
      (-1 : ℂ) • cleanEmbedding (Fin 1) (A ⊕ B) (diagonalRotation u hu ψ)‖ ≤ _
    rw [arranged, ←lift_embed, ←map_smul, ←map_sub, lift.norm_map]
    exact err ψ
  · apply ordinary_rename
    have aOk := ordinary_parallel q ([] : Program B) oq (by simp [OrdinaryProgram])
    have iOk := ordinary_parallel (Inverse.program q) ([] : Program B)
      (ordinary_inverse q oq) (by simp [OrdinaryProgram])
    exact ordinary_append (ordinary_append (ordinary_append (ordinary_append aOk ofl) iOk) ofl) aOk
  · have aDepth : depth a = depth q := by
      simp only [a, parallel_depth, show depth ([] : Program B) = 0 from rfl, Nat.max_zero]
    have iDepth : depth inv = 4*depth q := by
      simp [inv, parallel_depth, Inverse.depth_program, show depth ([] : Program B) = 0 from rfl]
    have eq : depth p = depth a+depth f+depth inv+depth f+depth a := by
      simp only [p, depth, List.length_map, List.length_append]
    rw [eq, aDepth, iDepth]
    omega
  · have ic := gateCount_inverse q
    simp only [p, a, inv, gateCount_rename, gateCount_append, gateCount_parallel, gateCount_nil, add_zero]
    omega

end
end DepthReduction.Exact.Vasconcelos
