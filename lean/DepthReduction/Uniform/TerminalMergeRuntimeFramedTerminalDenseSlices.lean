module

public import DepthReduction.Uniform.TerminalMergeRuntimeFramedTerminalDense

/-! # The framed terminal dense operator on every ambient slice -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

open Circuit Manuscript.Pair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- An exact clean-preserving native lift determines the arbitrary-ambient
operator slice by slice. Its value on any complementary word is obtained
using the same dense operator as the zero-slice recovery. -/
theorem ambient_eq_placed_restrictAction {B : Type} [Fintype B] [DecidableEq B] {w a : ℕ}
    (e : Fin w ↪ B) (q : Program (Fin (w+a))) (U : Ket B → Ket B)
    (action :
      let E : Fin (w+a) ↪ B ⊕ Fin a :=
        finSumFinEquiv.symm.toEmbedding.trans (e.sumMap (Function.Embedding.refl (Fin a)))
      ∀ φ : Ket B, run (q.map (Layer.rename E)) (cleanInput φ) = cleanInput (U φ))
    (φ : Ket B) :
    U φ = placedKetAction e (restrictAction e U) φ := by
  let L : Fin w ⊕ Fin a ≃ Fin (w+a) := finSumFinEquiv
  let E := L.symm.toEmbedding.trans (e.sumMap (Function.Embedding.refl (Fin a)))
  let room := Nat.le_add_right w a
  funext y
  let out : B ⊕ Fin a → Bool := Sum.elim y (fun _ => false)
  let data : Ket (Fin w) := fun x => φ (glue e x y)
  let test : Fin (w+a) → Bool := out ∘ E
  have slice : (fun z => cleanInput φ (glue E z out)) = cleanPrefix room data := by
    funext z
    exact cleanInput_slice (a := a) e φ out z
  have onChart : test ∘ L = Sum.elim (y ∘ e) (fun _ => false) := by
    funext z
    change out (Sum.map e id (L.symm (L z))) = _
    rw [Equiv.symm_apply_apply]
    cases z <;> rfl
  have value : cleanInput (U φ) out = U φ y := by
    unfold cleanInput
    have same : out ∘ Sum.inl = y := funext (fun _ => rfl)
    have zero : ∀ i : Fin a, out (.inr i) = false := fun _ => rfl
    rw [ite_eq_left zero,same]
  have output : cleanPrefix room (restrictAction e U data) test = restrictAction e U data (y ∘ e) := by
    rw [← relabel_prefix_clean L room (fun _ => rfl)]
    change cleanInput (restrictAction e U data) (test ∘ L) = _
    rw [onChart]
    unfold cleanInput
    have zero : ∀ i : Fin a, Sum.elim (y ∘ e) (fun _ => false) (.inr i) = false := fun _ => rfl
    rw [ite_eq_left zero]
    rfl
  have h := congrFun (action φ) out
  change run (q.map (Layer.rename E)) (cleanInput φ) out = _ at h
  rw [← placeProg_eq,placeProg_apply,slice,value] at h
  change run q (cleanPrefix room data) test = U φ y at h
  rw [cleanPrefix_of_ambient e q U action data,output] at h
  exact h.symm

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal
