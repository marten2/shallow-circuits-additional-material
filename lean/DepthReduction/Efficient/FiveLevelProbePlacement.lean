module

public import DepthReduction.Efficient.FiveLevelReflectedFactory
public import DepthReduction.Efficient.ProbeSixPlacement

/-! # Place the reflected catalyst at the six-probe Bell addresses -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank
open Pairing RoundLayout
open OccurrenceGraph (Site term)

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev FactoryInput := Fresh ps cut ⊕ FactoryExtra ps ConjugateExtra
abbrev FactoryProbe := Physical ps cut ⊕ FactoryExtra ps ConjugateExtra

def factoryEmbed : FactoryInput ps cut ↪ FactoryProbe ps cut :=
  (oldWire ps cut).sumMap (Function.Embedding.refl _)

/-- Both Bell halves and the occupied mask rows use the original Choi addresses. -/
theorem factory_choi_address (v : Site ps) (w : ChoiBits (term ps v).length) :
    factoryEmbed ps cut (factoryAddresses ps cut ConjugateExtra ⟨v,.inl (.inl w)⟩) =
      .inl (oldWire ps cut (siteRegisters ps cut ⟨v,.inl w⟩)) := rfl

private theorem choi_name_ne_port (id : SiteId) (n : ℕ) (w : ChoiBits n)
    (j : RoundJob ps cut) (p : Ports) : choiName id n w ≠ name ps cut j p := by
  rcases n with _|k
  · exact nomatch w
  · rcases w with (a|a)|⟨m,q⟩
    · intro he
      cases he
    · intro he
      cases he
    · let subset := (SiteCompiler.maskPositions (k+1) m.val).map Fin.val
      change (if id.bank % 2 = 0 then Wire.early id subset q.val none else Wire.lateBell id subset q.val) ≠ _
      by_cases h : id.bank % 2 = 0
      · rw [ite_eq_left h]
        intro eq
        cases eq
      · rw [ite_eq_right h]
        intro eq
        cases eq

/-- Detector readout records never name either Bell half or a catalyst row. -/
theorem factory_choi_ne_port (v : Site ps) (w : ChoiBits (term ps v).length) (j : RoundJob ps cut) (p : Ports) :
    factoryEmbed ps cut (factoryAddresses ps cut ConjugateExtra ⟨v,.inl (.inl w)⟩) ≠
      .inl (embed ps cut ⟨j,.inl (.inr p)⟩) := by
  rw [factory_choi_address, embed_port]
  intro he
  have eq := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj he)))
  exact choi_name_ne_port ps cut (RoundLayout.siteId ps v) _ w j p eq

abbrev FactoryUnused := {i : FactoryProbe ps cut // i ∉ Set.range (factoryEmbed ps cut)}

def reflectedLayout : FactoryInput ps cut ⊕ FactoryUnused ps cut ≃ FactoryProbe ps cut := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (factoryEmbed ps cut).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (factoryEmbed ps cut)))

def reflectedBody (p : Program (FactoryInput ps cut)) : Program (FactoryProbe ps cut) :=
  (parallel p ([] : Program (FactoryUnused ps cut))).map (Layer.rename (reflectedLayout ps cut).toEmbedding)

def reflectedState (φ : Ket (FactoryInput ps cut)) : Ket (FactoryProbe ps cut) :=
  relabel (reflectedLayout ps cut) (tensor φ (basis (fun _ : FactoryUnused ps cut => false)))

/-- Evaluate the placed resource using the original addresses and an
independent vacuum test on the new detector wires. -/
theorem reflected_state_at (φ : Ket (FactoryInput ps cut)) (x : FactoryProbe ps cut → Bool) :
    reflectedState ps cut φ x =
      φ (x ∘ factoryEmbed ps cut) * basis (fun _ : FactoryUnused ps cut => false) (fun w => x w.val) :=
  rfl

theorem reflected_body_depth (p : Program (FactoryInput ps cut)) :
    depth (reflectedBody ps cut p) = depth p := by
  simp only [reflectedBody, depth, List.length_map]
  change depth (parallel p ([] : Program (FactoryUnused ps cut))) = depth p
  rw [parallel_depth]
  exact Nat.max_zero _

theorem reflected_body_clifford (p : Program (FactoryInput ps cut))
    (h : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (reflectedBody ps cut p) := by
  unfold reflectedBody
  have empty : GeneralClifford.IsClifford ([] : Program (FactoryUnused ps cut)) := by
    intro l mem
    cases mem
  exact CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ h empty)

theorem reflected_body_run (p : Program (FactoryInput ps cut)) (φ : Ket (FactoryInput ps cut)) :
    run (reflectedBody ps cut p) (reflectedState ps cut φ) = reflectedState ps cut (run p φ) := by
  rw [reflectedBody, reflectedState, rename_run, parallel_run, run_nil]
  rfl

private theorem reflected_vacuum :
    reflectedState ps cut (basis fun _ => false) = basis (fun _ => false) := by
  rw [reflectedState, ← tensor_basis]
  classical
  funext x
  have zero : (Sum.elim (fun _ : FactoryInput ps cut => false) (fun _ : FactoryUnused ps cut => false)) =
      (fun _ => false) := by funext j; cases j <;> rfl
  have test : x ∘ reflectedLayout ps cut = (fun _ => false) ↔ x = fun _ => false :=
    ⟨fun h => funext fun j => by simpa [Function.comp_apply] using congrFun h ((reflectedLayout ps cut).symm j),
      fun h => h ▸ rfl⟩
  by_cases h : x = (fun _ => false)
  · simp only [relabel, basis, zero, h, Function.comp_def, ite_true]
  · have no : x ∘ reflectedLayout ps cut ≠ (fun _ => false) := fun hx => h (test.mp hx)
    simp only [relabel, basis, zero, ite_eq_right no, ite_eq_right h]

/-- Batch the first factory interval and its Clifford tail on the six-probe
register, with the native detector ports still at zero. -/
theorem reflected_factory_exact :
    run (reflectedBody ps cut (fiveLevelReflected.placedPrefix ps cut) ++
      reflectedBody ps cut (fiveLevelReflected.placedExterior ps cut)) (basis fun _ => false) =
      reflectedState ps cut (tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false)) := by
  rw [run_append, ← reflected_vacuum ps cut, reflected_body_run, reflected_body_run, ← run_append,
    fiveLevelReflected.placed_exact]

theorem reflected_factory_clear :
    run (reflectedBody ps cut (fiveLevelReflected.placedInverseExterior ps cut) ++
      reflectedBody ps cut (fiveLevelReflected.placedInverseSuffix ps cut))
      (reflectedState ps cut (tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false))) =
      basis fun _ => false := by
  rw [run_append, reflected_body_run, reflected_body_run, ← run_append,
    fiveLevelReflected.placed_clear, reflected_vacuum]

theorem reflected_factory_depth (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    depth (reflectedBody ps cut (fiveLevelReflected.placedPrefix ps cut)) ≤ 35 ∧
      depth (reflectedBody ps cut (fiveLevelReflected.placedInverseSuffix ps cut)) ≤ 35 := by
  rw [reflected_body_depth, reflected_body_depth]
  exact ⟨fiveLevelReflected.placed_prefix_depth ps cut h, fiveLevelReflected.placed_suffix_depth ps cut h⟩

theorem reflected_factory_cliffords :
    GeneralClifford.IsClifford (reflectedBody ps cut (fiveLevelReflected.placedExterior ps cut)) ∧
      GeneralClifford.IsClifford (reflectedBody ps cut (fiveLevelReflected.placedInverseExterior ps cut)) :=
  ⟨reflected_body_clifford ps cut _ (fiveLevelReflected.placed_exterior_clifford ps cut),
    reflected_body_clifford ps cut _ (fiveLevelReflected.placed_inverse_exterior_clifford ps cut)⟩

end
end DepthReduction.Efficient.ProbeSix.Placement
