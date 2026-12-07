module

public import DepthReduction.Uniform.TerminalMergePrepTelSchedule

/-! # Exact coefficients of independent preparations on the canonical merge chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace TelFamily

variable {I B : Type} (W : I → Type) (place : ((i : I) × W i) ↪ B) (is : List I)

/-- The wires actually named by a member of the scheduled roster. -/
def uses (b : B) : Prop := ∃ i ∈ is, ∃ q : W i, place ⟨i,q⟩ = b

theorem uses_iff_range [DecidableEq I] [∀ i, DecidableEq (W i)] (nd : is.Nodup) (b : B) :
    uses W place is b ↔ b ∈ Set.range (FamilyPreparation.embedding W place is nd) := by
  constructor
  · rintro ⟨i,hi,q,rfl⟩
    obtain ⟨z,hz⟩ := Pair.index_surj W is i hi q
    exact ⟨z,congrArg place hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,FamilyPreparation.index_mem W is z,(FamilyPreparation.index W is z).2,rfl⟩

/-- Product of local coefficients, evaluated in the common physical chart. -/
def amps (φ : (i : I) → Ket (W i)) (x : B → Bool) : ℂ :=
  (is.map fun i => φ i (fun q => x (place ⟨i,q⟩))).prod

theorem amps_congr (φ : (i : I) → Ket (W i)) (x y : B → Bool)
    (agree : ∀ b, uses W place is b → x b = y b) : amps W place is φ x = amps W place is φ y := by
  unfold amps
  congr 1
  apply List.map_congr_left
  intro i hi
  congr 1
  exact funext fun q => agree _ ⟨i,hi,q,rfl⟩

variable [DecidableEq I] [∀ i, DecidableEq (W i)] (nd : is.Nodup) [DecidableEq B]

/-- Matrix coefficient form of `FamilyPreparation.program_exact`, with the arbitrary
spectator expressed by a function on the ambient words. -/
theorem program_amps (p : (i : I) → Program (W i)) (φ : (i : I) → Ket (W i)) (rest : Ket B)
    (independent : ∀ x y, (∀ b, ¬ uses W place is b → x b = y b) → rest x = rest y) :
    run (FamilyPreparation.program W place is nd p) (fun x => amps W place is φ x * rest x) =
      fun x => amps W place is (fun i => run (p i) (φ i)) x * rest x := by
  classical
  let E := FamilyPreparation.layout W place is nd
  let unused := FamilyPreparation.Unused W place is nd
  let ψ : Ket unused := fun x => rest (fun b => if h : ¬ uses W place is b then
    x ⟨b,fun h' => h ((uses_iff_range W place is nd b).2 h')⟩ else false)
  have factored (f : (i : I) → Ket (W i)) :
      relabel E (tensor (FamilyPreparation.product W f is) ψ) =
        fun x => amps W place is f x * rest x := by
    funext x
    change FamilyPreparation.product W f is (x ∘ E ∘ Sum.inl) * ψ (x ∘ E ∘ Sum.inr) = _
    have prodEq : FamilyPreparation.product W f is (x ∘ E ∘ Sum.inl) = amps W place is f x :=
      Pair.product_apply W f place x is _ (fun b => congrArg x (Pair.layout_inl W place is nd b))
    rw [prodEq]
    change amps W place is f x * ψ (x ∘ E ∘ Sum.inr) = _
    congr 1
    apply independent
    intro b hb
    simp only [dif_pos hb,Function.comp_apply]
    exact congrArg x (Pair.layout_inr W place is nd _)
  rw [← factored φ,FamilyPreparation.program_exact,factored]

/-- Transporting a placed family to a larger ambient chart preserves its action. -/
theorem program_widen {C : Type} [DecidableEq C] (e : B ↪ C) (p : (i : I) → Program (W i)) (ψ : Ket C) :
    run ((FamilyPreparation.program W place is nd p).map (Layer.rename e)) ψ =
      run (FamilyPreparation.program W (place.trans e) is nd p) ψ := by
  classical
  unfold FamilyPreparation.program
  rw [Pair.parallel_nil_eq,Pair.parallel_nil_eq,Pair.map_rename_rename,Pair.map_rename_rename,
    Pair.map_rename_rename]
  congr 1

end TelFamily

end

end DepthReduction.Uniform.TerminalMergeReceiver
