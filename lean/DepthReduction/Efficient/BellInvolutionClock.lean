module

public import DepthReduction.Efficient.BellInvolution

/-! # The two T clocks of the physical signed shift -/

@[expose] public section

namespace DepthReduction.Efficient.BellInvolution

open Circuit CubicStage GeneralClifford

set_option synthInstance.maxSize 4096

section Padding

variable {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]

/-- Pad a single clock in the workspace order used by `appendWork`. -/
def padLayer (l : Layer (L ⊕ A)) : Layer (L ⊕ (A ⊕ B)) :=
  (parallelLayer l (idle : Layer B)).rename (Equiv.sumAssoc L A B).toEmbedding

private theorem appendWork_map (p : Program (L ⊕ A)) :
    appendWork (B := B) p = p.map padLayer := by
  have h : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [appendWork, h, List.map_map]
  rfl

private theorem pad_clifford {p : Program (L ⊕ A)} (h : IsClifford p) :
    IsClifford (appendWork (B := B) p) :=
  map_clifford _ (clifford_parallel _ _ h (by simp [IsClifford]))

private theorem pad_only_T {l : Layer (L ⊕ A)}
    (h : ∀ g ∈ l.gates, ∃ i, g = Gate.T i) (g : Gate (L ⊕ (A ⊕ B)))
    (hg : g ∈ (padLayer l).gates) : ∃ i, g = Gate.T i := by
  simp only [padLayer, Layer.rename, parallelLayer, idle, List.map_nil, List.append_nil] at hg
  obtain ⟨g₁,h₁,rfl⟩ := List.mem_map.mp hg
  obtain ⟨g₂,h₂,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨i,rfl⟩ := h g₂ h₂
  exact ⟨_,rfl⟩

end Padding

variable {C : Type} [DecidableEq C] [Fintype C] (n : ℕ) [NeZero n]

abbrev ClockWire (positive : Bool) (xs : List C) := (C ⊕ Fin n) ⊕ Work n positive xs

noncomputable def before (positive : Bool) (xs : List C) : Program (ClockWire n positive xs) :=
  appendWork (ControlledInvolution.before (first n positive) (first_involutive n positive) xs)

noncomputable def firstClock (positive : Bool) (xs : List C) : Layer (ClockWire n positive xs) :=
  padLayer (ControlledInvolution.clock (first n positive) (first_involutive n positive) xs)

noncomputable def between (positive : Bool) (xs : List C) : Program (ClockWire n positive xs) :=
  appendWork (ControlledInvolution.after (first n positive) (first_involutive n positive) xs) ++
    (appendWork (ControlledInvolution.before (second n) (second_involutive n) xs)).map
      (Layer.rename swapWork.toEmbedding)

noncomputable def secondClock (positive : Bool) (xs : List C) : Layer (ClockWire n positive xs) :=
  (padLayer (B := ControlledInvolution.Work (first n positive) xs)
    (ControlledInvolution.clock (second n) (second_involutive n) xs)).rename swapWork.toEmbedding

noncomputable def after (positive : Bool) (xs : List C) : Program (ClockWire n positive xs) :=
  (appendWork (ControlledInvolution.after (second n) (second_involutive n) xs)).map
    (Layer.rename swapWork.toEmbedding)

theorem program_split (positive : Bool) (xs : List C) :
    program n positive xs = before n positive xs ++ [firstClock n positive xs] ++
      between n positive xs ++ [secondClock n positive xs] ++ after n positive xs := by
  simp only [program, onSharedData, ControlledInvolution.compile_split,
    before, firstClock, between, secondClock, after, appendWork_map,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc]

theorem before_clifford (positive : Bool) (xs : List C) : IsClifford (before n positive xs) :=
  pad_clifford (ControlledInvolution.before_clifford _ _ _)

theorem between_clifford (positive : Bool) (xs : List C) : IsClifford (between n positive xs) :=
  clifford_append (pad_clifford (ControlledInvolution.after_clifford _ _ _))
    (map_clifford _ (pad_clifford (ControlledInvolution.before_clifford _ _ _)))

theorem after_clifford (positive : Bool) (xs : List C) : IsClifford (after n positive xs) :=
  map_clifford _ (pad_clifford (ControlledInvolution.after_clifford _ _ _))

omit [Fintype C] in
theorem firstClock_only_T (positive : Bool) (xs : List C) (g : Gate (ClockWire n positive xs))
    (hg : g ∈ (firstClock n positive xs).gates) : ∃ i, g = Gate.T i :=
  pad_only_T (ControlledInvolution.clock_only_T _ _ _) g hg

omit [Fintype C] in
theorem secondClock_only_T (positive : Bool) (xs : List C) (g : Gate (ClockWire n positive xs))
    (hg : g ∈ (secondClock n positive xs).gates) : ∃ i, g = Gate.T i := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,rfl⟩ := pad_only_T (ControlledInvolution.clock_only_T _ _ _) f hf
  exact ⟨_,rfl⟩

end DepthReduction.Efficient.BellInvolution
