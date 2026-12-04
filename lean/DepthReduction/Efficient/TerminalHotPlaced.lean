module

public import DepthReduction.Efficient.TerminalHotInverse

/-! # Reuse scratch for an unreflected terminal catalyst

The hot wires retain their terminal labels. The positive and conjugate
factories may use different embeddings into the same clean scratch.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal

open Circuit NativeBank
open TerminalBellBank (HotWires hotState)

noncomputable section

section Placement

variable {H S W X : Type}

def placedLayout (e : (S ⊕ W) ↪ X) :
    (H ⊕ (S ⊕ W)) ⊕ Placement.Unused e ≃ H ⊕ X :=
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl H) (Placement.scratchLayout e))

variable [DecidableEq H] [DecidableEq S] [DecidableEq W] [DecidableEq X]

/-- Place the factory scratch beside the terminal hot labels. -/
def placeHot (e : (S ⊕ W) ↪ X) (p : Program (H ⊕ (S ⊕ W))) : Program (H ⊕ X) :=
  (parallel p ([] : Program (Placement.Unused e))).map (Layer.rename (placedLayout e).toEmbedding)

theorem place_hot_depth (e : (S ⊕ W) ↪ X) (p : Program (H ⊕ (S ⊕ W))) :
    depth (placeHot e p) = depth p := by
  simp only [placeHot, depth, List.length_map]
  change depth (parallel p ([] : Program (Placement.Unused e))) = depth p
  rw [parallel_depth]
  exact Nat.max_zero _

theorem place_hot_append (e : (S ⊕ W) ↪ X) (p q : Program (H ⊕ (S ⊕ W))) :
    placeHot e (p ++ q) = placeHot e p ++ placeHot e q := by
  have pad (r : Program (H ⊕ (S ⊕ W))) :
      parallel r ([] : Program (Placement.Unused e)) = r.map (parallelLayer · idle) := by
    cases r <;> rfl
  simp only [placeHot, pad, List.map_append]

theorem place_hot_clifford (e : (S ⊕ W) ↪ X) (p : Program (H ⊕ (S ⊕ W)))
    (h : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (placeHot e p) := by
  unfold placeHot
  exact CubicStage.map_clifford _
    (CubicStage.clifford_parallel _ _ h (by simp [GeneralClifford.IsClifford]))

variable [Fintype S] [Fintype W] [Fintype X]

omit [DecidableEq H] [DecidableEq S] [DecidableEq W] [DecidableEq X] in
theorem placed_clean (e : (S ⊕ W) ↪ X) (ψ : Ket H) :
    relabel (placedLayout e) (tensor (cleanInput ψ) (basis (fun _ : Placement.Unused e => false))) =
      cleanInput ψ := by
  classical
  let E := Placement.scratchLayout e
  let R := (Equiv.sumCongr (Equiv.refl H) E)
  let J := Equiv.sumAssoc H (S ⊕ W) (Placement.Unused e)
  rw [← clean_tensor (A := Placement.Unused e)]
  change relabel R (relabel J (cleanInput (A := Placement.Unused e) (cleanInput ψ))) = _
  rw [show relabel J (cleanInput (A := Placement.Unused e) (cleanInput ψ)) = cleanInput ψ
    from nested_input ψ]
  funext y
  have zeros : (∀ j, y (.inr (E j)) = false) ↔ ∀ j, y (.inr j) = false :=
    ⟨fun h j => by simpa using h (E.symm j), fun h j => h (E j)⟩
  change (if ∀ j, y (.inr (E j)) = false then ψ (y ∘ Sum.inl) else 0) =
    (if ∀ j, y (.inr j) = false then ψ (y ∘ Sum.inl) else 0)
  simp only [zeros]

theorem place_hot_exact (e : (S ⊕ W) ↪ X) (p : Program (H ⊕ (S ⊕ W)))
    (ψ φ : Ket H) (h : run p (cleanInput ψ) = cleanInput φ) :
    run (placeHot e p) (cleanInput ψ) = cleanInput φ := by
  rw [placeHot, ← placed_clean e ψ, rename_run, parallel_run, run_nil, h, placed_clean]

end Placement

variable {X : Type} [DecidableEq X]

def placedHotPrefix (k : ℕ) (e : HotScratch k ↪ X) : Program (HotWires k ⊕ X) :=
  placeHot e (hotPrefix k)

def placedHotTail (k : ℕ) (e : HotScratch k ↪ X) : Program (HotWires k ⊕ X) :=
  placeHot e (hotTail k)

def placedHotInverseExterior (k : ℕ) (e : NegativeHotScratch k ↪ X) : Program (HotWires k ⊕ X) :=
  placeHot e (reverseHotExterior k)

def placedHotInverseSuffix (k : ℕ) (e : NegativeHotScratch k ↪ X) : Program (HotWires k ⊕ X) :=
  placeHot e (reverseHotSuffix k)

theorem placed_hot_prefix_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) (e : HotScratch k ↪ X) :
    depth (placedHotPrefix k e) ≤ 36 := by
  rw [placedHotPrefix, place_hot_depth]
  exact hot_prefix_depth k lo hi

theorem placed_hot_tail_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) (e : HotScratch k ↪ X) :
    depth (placedHotTail k e) ≤ 15 := by
  rw [placedHotTail, place_hot_depth]
  exact hot_tail_depth k lo hi

theorem placed_hot_inverse_exterior_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10)
    (e : NegativeHotScratch k ↪ X) : depth (placedHotInverseExterior k e) ≤ 15 := by
  rw [placedHotInverseExterior, place_hot_depth]
  exact reverse_hot_exterior_depth k lo hi

theorem placed_hot_inverse_suffix_depth (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10)
    (e : NegativeHotScratch k ↪ X) : depth (placedHotInverseSuffix k e) ≤ 36 := by
  rw [placedHotInverseSuffix, place_hot_depth]
  exact reverse_hot_suffix_depth k lo hi

theorem placed_hot_tail_clifford (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10) (e : HotScratch k ↪ X) :
    GeneralClifford.IsClifford (placedHotTail k e) :=
  place_hot_clifford e _ (hot_tail_clifford k lo hi)

theorem placed_hot_inverse_exterior_clifford (k : ℕ) (lo : 3 ≤ k+1) (hi : k+1 ≤ 10)
    (e : NegativeHotScratch k ↪ X) : GeneralClifford.IsClifford (placedHotInverseExterior k e) :=
  place_hot_clifford e _ (reverse_hot_exterior_clifford k lo hi)

private theorem clean_basis_zero {H W : Type} [Fintype W] :
    cleanInput (A := W) (basis (fun _ : H => false)) = basis (fun _ : H ⊕ W => false) := by
  rw [clean_tensor, ← tensor_basis]
  apply congrArg basis
  funext j
  cases j <;> rfl

variable [Fintype X]

theorem placed_hot_exact (k : ℕ) (lo : 3 ≤ k+1) (e : HotScratch k ↪ X) :
    run (placedHotPrefix k e ++ placedHotTail k e) (basis fun _ => false) =
      cleanInput (hotState k (codedAmplitude k (Encoded.normalization k))) := by
  rw [placedHotPrefix, placedHotTail, ← place_hot_append, ← clean_basis_zero]
  apply place_hot_exact
  rw [clean_basis_zero]
  exact hot_exact k lo

theorem placed_clear_hot_exact (k : ℕ) (lo : 3 ≤ k+1) (e : NegativeHotScratch k ↪ X) :
    run (placedHotInverseExterior k e ++ placedHotInverseSuffix k e)
      (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) =
        basis (fun _ => false) := by
  rw [placedHotInverseExterior, placedHotInverseSuffix, ← place_hot_append, ← clean_basis_zero]
  apply place_hot_exact
  rw [clean_basis_zero]
  exact clear_hot_exact k lo

theorem placed_hot_cancel (k : ℕ) (lo : 3 ≤ k+1)
    (ep : HotScratch k ↪ X) (en : NegativeHotScratch k ↪ X) :
    run (placedHotInverseExterior k en ++ placedHotInverseSuffix k en)
      (run (placedHotPrefix k ep ++ placedHotTail k ep) (basis fun _ => false)) =
        basis (fun _ => false) := by
  rw [placed_hot_exact k lo ep, placed_clear_hot_exact k lo en]

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.Terminal
