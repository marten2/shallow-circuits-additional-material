module

public import DepthReduction.Exact.ContinuousCircuit
public import DepthReduction.LinearAction

/-! # Linear and coordinate semantics for continuous circuits -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit

noncomputable section

variable {W V : Type} [DecidableEq W] [DecidableEq V]

/-- Every extended gate acts linearly on the ambient amplitudes. -/
def CGate.linear (g : CGate W) : Ket W →ₗ[ℂ] Ket W where
  toFun := g.act
  map_add' := by
    intro ψ φ
    funext x
    cases g with
    | native g => exact congrFun (g.linear.map_add ψ φ) x
    | phase => simp only [CGate.act,Pi.add_apply,mul_add]
    | mcx => rfl
    | cnz => simp only [CGate.act,Pi.add_apply,mul_add]
    | «local» k p U =>
      have e : WithLp.toLp 2 (fun v => (ψ+φ) (overwrite p x v)) =
          (WithLp.toLp 2 (fun v => ψ (overwrite p x v)) : ObliviousAA.RegisterKet (Fin k)) +
            WithLp.toLp 2 (fun v => φ (overwrite p x v)) := rfl
      simp only [CGate.act]
      rw [e,map_add]
      rfl
  map_smul' := by
    intro z ψ
    funext x
    cases g with
    | native g => exact congrFun (g.linear.map_smul z ψ) x
    | phase => simp only [CGate.act,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
    | mcx => rfl
    | cnz => simp only [CGate.act,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
    | «local» k p U =>
      have e : WithLp.toLp 2 (fun v => (z • ψ) (overwrite p x v)) =
          z • (WithLp.toLp 2 (fun v => ψ (overwrite p x v)) : ObliviousAA.RegisterKet (Fin k)) := rfl
      simp only [CGate.act]
      rw [e,map_smul]
      rfl

def csweepLinear : List (CGate W) → Ket W →ₗ[ℂ] Ket W
  | [] => LinearMap.id
  | g :: gs => (csweepLinear gs).comp g.linear

theorem csweepLinear_apply (gs : List (CGate W)) (ψ : Ket W) :
    csweepLinear gs ψ = csweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.act ψ)

/-- Relabeling the port embedding commutes with replacing the port bits. -/
theorem overwrite_equiv {k : ℕ} (p : Fin k ↪ W) (e : W ≃ V)
    (x : V → Bool) (v : Fin k → Bool) :
    overwrite (p.trans e.toEmbedding) x v ∘ e = overwrite p (x ∘ e) v := by
  funext w
  by_cases hw : w ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hw
    exact (congrFun (overwrite_on (p.trans e.toEmbedding) x v) i).trans
      (congrFun (overwrite_on p (x ∘ e) v) i).symm
  · have h : e w ∉ Set.range (p.trans e.toEmbedding) := by
      rintro ⟨i,hi⟩
      exact hw ⟨i,e.injective hi⟩
    change overwrite (p.trans e.toEmbedding) x v (e w) = _
    rw [overwrite_off _ _ _ _ h,overwrite_off _ _ _ _ hw]
    rfl

theorem local_equiv {k : ℕ} (p : Fin k ↪ W) (e : W ≃ V) (U : LocalUnitary k)
    (ψ : Ket W) :
    (CGate.local k (p.trans e.toEmbedding) U).act (relabel e ψ) =
      relabel e ((CGate.local k p U).act ψ) := by
  funext x
  change U (WithLp.toLp 2 (fun v => ψ (overwrite (p.trans e.toEmbedding) x v ∘ e))) _ =
    U (WithLp.toLp 2 (fun v => ψ (overwrite p (x ∘ e) v))) _
  simp only [overwrite_equiv]
  rfl

end
end DepthReduction.Exact
