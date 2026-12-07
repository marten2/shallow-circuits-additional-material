module

public import DepthReduction.Exact.VasconcelosWideCircuit

/-! # Wide circuits on disjoint finite banks -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideCircuit

open Circuit Manuscript LocalParallel

noncomputable section

variable {W V : Type} [DecidableEq W] [DecidableEq V]

def familyLayout (n : ℕ) (W : Type) : (W ⊕ (Fin n × W)) ≃ Fin (n+1) × W where
  toFun
    | .inl w => (0,w)
    | .inr (i,w) => (i.succ,w)
  invFun x := Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
  left_inv := by rintro (w|⟨i,w⟩) <;> simp
  right_inv := by rintro ⟨i,w⟩; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Run circuits on disjoint copies of the same register, zipping
their clocks and padding the shorter components with idle clocks. -/
def family : (n : ℕ) → (Fin n → CProgram W) → CProgram (Fin n × W)
  | 0, _ => []
  | n+1, p => cplace (familyLayout n W).toEmbedding
      (cparallel (p 0) (family n (p ∘ Fin.succ)))

theorem family_depth_le (n D : ℕ) (p : Fin n → CProgram W)
    (h : ∀ j, cdepth (p j) ≤ D) :
    cdepth (family n p) ≤ D := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [family, cplace_depth, cparallel_depth]
    exact max_le (h 0) (ih _ (fun i => h i.succ))

theorem family_count (n : ℕ) (p : Fin n → CProgram W) :
    cgateCount (family n p) = ∑ j, cgateCount (p j) := by
  induction n with
  | zero => simp [family,cgateCount]
  | succ n ih =>
    rw [family, count_place, count_parallel, ih, Fin.sum_univ_succ]
    rfl

theorem family_allowed {fan cap : ℝ} (n : ℕ) (p : Fin n → CProgram W)
    (h : ∀ j, Allowed fan cap (p j)) : Allowed fan cap (family n p) := by
  induction n with
  | zero => simp [family, Allowed, LocalParallel.Gatewise]
  | succ n ih =>
    exact allowed_place _ (allowed_parallel _ _ (h 0) (ih _ (fun i => h i.succ)))

open NativeBank (basis tensor_basis)

omit [DecidableEq W] [DecidableEq V] in
theorem relabel_basis (e : W ≃ V) (x : W → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext w
  have he : w ∘ e = x ↔ w = x ∘ e.symm := by
    constructor
    · intro same
      funext j
      exact (congrArg w (e.apply_symm_apply j)).symm.trans (congrFun same (e.symm j))
    · intro same
      funext i
      exact (congrFun same (e i)).trans (congrArg x (e.symm_apply_apply i))
  simp [basis, relabel, he]

/-- A family of clean basis transitions is simultaneous even when the
whole bank is used as part of a larger reversible computation. -/
theorem family_basis [Fintype W] (n : ℕ) (p : Fin n → CProgram W)
    (x y : Fin n × W → Bool)
    (h : ∀ j, crun (p j) (basis (fun w => x (j,w))) = basis (fun w => y (j,w))) :
    crun (family n p) (basis x) = basis y := by
  induction n with
  | zero =>
    have eq : x = y := funext (fun z => Fin.elim0 z.1)
    rw [eq]
    rfl
  | succ n ih =>
    let p' := p ∘ Fin.succ
    let x' : Fin n × W → Bool := fun z => x (z.1.succ,z.2)
    let y' : Fin n × W → Bool := fun z => y (z.1.succ,z.2)
    let e := familyLayout n W
    have part (z : Fin (n+1) × W → Bool) :
        relabel e (tensor (basis (fun w => z (0,w))) (basis (fun t => z (t.1.succ,t.2)))) = basis z := by
      rw [← tensor_basis, relabel_basis]
      apply congrArg basis
      funext v
      obtain ⟨u,rfl⟩ := e.surjective v
      rw [Function.comp_apply, e.symm_apply_apply]
      cases u <;> rfl
    rw [family, ← part x, place_equiv, parallel_tensor, h 0]
    have tail : crun (family n p') (basis x') = basis y' :=
      ih p' x' y' (fun j => h j.succ)
    change relabel e (tensor (basis (fun w => y (0,w))) (crun (family n p') (basis x'))) = _
    rw [tail]
    exact part y

/-- A placed basis transition changes exactly the embedded wires. -/
theorem place_basis [Fintype W] [Fintype V] (f : W ↪ V) (p : CProgram W)
    (x y : V → Bool)
    (h : crun p (basis (x ∘ f)) = basis (y ∘ f))
    (off : ∀ j ∉ Set.range f, x j = y j) :
    crun (cplace f p) (basis x) = basis y := by
  classical
  let C := {j : V // j ∉ Set.range f}
  let _ : Fintype C := Fintype.ofFinite C
  let e : W ⊕ C ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  have port : Function.Embedding.inl.trans e.toEmbedding = f := by
    ext j
    rfl
  have glue (z : V → Bool) :
      relabel e (tensor (basis (z ∘ f)) (basis (fun j : C => z j))) = basis z := by
    rw [← tensor_basis, relabel_basis]
    apply congrArg basis
    funext j
    obtain ⟨u,rfl⟩ := e.surjective j
    rw [Function.comp_apply, e.symm_apply_apply]
    cases u <;> rfl
  have same : (fun j : C => x j) = (fun j : C => y j) :=
    funext fun j => off j j.property
  rw [← port, ← cplace_comp, ← glue x, place_equiv, left_tensor]
  change relabel e (tensor (crun p (basis (x ∘ f))) (basis (fun j : C => x j))) = _
  rw [h, same, glue]

end
end DepthReduction.Exact.VasconcelosWideCircuit
