module

public import DepthReduction.Uniform.Logspace

/-! # Placing a bounded counter program in a larger register file -/

@[expose] public section

namespace DepthReduction.Uniform

variable {r s cap : ℕ}

def Expr.place (e : Fin r ↪ Fin s) : Expr r → Expr s
  | .const n => .const n
  | .reg i => .reg (e i)
  | .length => .length
  | .position => .position
  | .bit a => .bit (a.place e)
  | .arith op a b => .arith op (a.place e) (b.place e)

theorem Expr.eval_place (e : Fin r ↪ Fin s) (h : 0 < cap) (t : Input)
    (pos : ℕ) (u : Fin s → Fin cap) (a : Expr r) :
    (a.place e).eval h t pos u = a.eval h t pos (u ∘ e) := by
  induction a <;> simp_all [Expr.place, Expr.eval]

def Code.place (e : Fin r ↪ Fin s) : Code r → Code s
  | .skip => .skip
  | .set i a => .set (e i) (a.place e)
  | .seq a b => .seq (a.place e) (b.place e)
  | .branch a b c => .branch (a.place e) (b.place e) (c.place e)
  | .repeat a b => .repeat (a.place e) (b.place e)

/-- The selected registers run the smaller program. All other
registers are available to retain the caller's bounded state. -/
theorem Code.run_place (e : Fin r ↪ Fin s) (h : 0 < cap) (t : Input)
    (pos : ℕ) (u : Fin s → Fin cap) (c : Code r) :
    let v := (c.place e).run h t pos u
    v ∘ e = c.run h t pos (u ∘ e) ∧ ∀ i ∉ Set.range e, v i = u i := by
  induction c generalizing u with
  | skip => exact ⟨rfl,fun _ _ => rfl⟩
  | set i a =>
    simp only [Code.place, Code.run, Expr.eval_place]
    refine ⟨?_,?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simp
      · have ne : e j ≠ e i := fun q => hj (e.injective q)
        simp [Function.comp_apply,Function.update_of_ne hj,Function.update_of_ne ne]
    · intro j hj
      exact Function.update_of_ne (fun q => hj ⟨i,q.symm⟩) _ _
  | seq a b ha hb =>
    simp only [Code.place, Code.run]
    obtain ⟨eq,off⟩ := ha u
    obtain ⟨out,other⟩ := hb ((a.place e).run h t pos u)
    exact ⟨out.trans (congrArg (b.run h t pos) eq),fun j hj => (other j hj).trans (off j hj)⟩
  | branch a b c hb hc =>
    simp only [Code.place, Code.run, Expr.eval_place]
    split
    · exact hc u
    · exact hb u
  | «repeat» a b hb =>
    simp only [Code.place,Code.run,Expr.eval_place]
    generalize ((a.eval h t pos (u ∘ e)).val) = n
    induction n with
    | zero => exact ⟨rfl,fun _ _ => rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨eq,off⟩ := ih
      obtain ⟨out,other⟩ := hb (((b.place e).run h t pos)^[n] u)
      exact ⟨out.trans (congrArg (b.run h t pos) eq),fun j hj => (other j hj).trans (off j hj)⟩

end DepthReduction.Uniform
