module

public import DepthReduction.PositionedStages
public import DepthReduction.SeedRoundState

/-! # Feeding a resource-assisted stage directly to the numbered spatial seed

Two parallel register exchanges undo the final change in logical wire
positions. This six-clock Clifford acts outside the seed.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread.Stage
open Circuit NativeBank Paper.Composition
noncomputable section
variable {W : Type} [Fintype W] [DecidableEq W]

def exchange (e : W ≃ W) : Program (W ⊕ W) :=
  Reversible.swapRegisters ++ Reversible.swapRegisters.map (Circuit.Layer.rename (Equiv.sumCongr e (Equiv.refl W)).toEmbedding)

private theorem swap_tensor_eq (φ τ : Ket W) :
    run Reversible.swapRegisters (tensor φ τ) = tensor τ φ := by
  funext x; rw [Reversible.swap_action]; exact mul_comm ..

theorem exchange_exact (e : W ≃ W) (φ : Ket W) :
    run (exchange e) (tensor φ (basis fun _ => false)) = tensor (relabel e φ) (basis fun _ => false) := by
  classical
  have pull (τ : Ket W) : relabel (Equiv.sumCongr e (Equiv.refl W)) (tensor (basis fun _ => false) τ) =
      tensor (basis fun _ => false) τ := by
    funext y
    apply congrArg₂ (· * ·) _ rfl
    have z : (fun i => y (.inl (e i))) = (fun _ => false) ↔ (fun i => y (.inl i)) = (fun _ => false) := by
      simp only [funext_iff]
      constructor
      · intro h i; obtain ⟨j,rfl⟩ := e.surjective i; exact h j
      · intro h i; exact h (e i)
    have eq : ((y ∘ ⇑(Equiv.sumCongr e (Equiv.refl W))) ∘ Sum.inl) = (fun _ => false) ↔
        y ∘ Sum.inl = (fun _ => false) := z
    by_cases h : y ∘ Sum.inl = (fun _ => false)
    · simp [basis,eq.mpr h,h]
    · simp [basis,h]; exact fun j => h (eq.mp j)
  rw [exchange,run_append,swap_tensor_eq,←pull φ,rename_run,swap_tensor_eq]; rfl

theorem exchange_clifford (e : W ≃ W) : CliffordProgram (exchange e) := by
  let l := Scatter.layer (some : W → Option W)
  have gate : CliffordProgram [l] := by
    intro z hz r hr; obtain rfl := List.mem_singleton.mp hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; rfl
  have s : CliffordProgram (Reversible.swapRegisters (A := W)) :=
    (gate.append (gate.rename (Equiv.sumComm W W).toEmbedding)).append gate
  exact s.append (s.rename _)

variable {I : Type} [Fintype I] [DecidableEq I] {U : Ket I → Ket I} (s : Stage I U)

def number := Fintype.equivFin (s.ambient.Wire ⊕ s.ambient.Wire)
def numbered := (parallel s.program ([] : Program s.ambient.Wire)).map (Circuit.Layer.rename s.number.toEmbedding)
def active : Active := ⟨⟨I,inferInstance,inferInstance⟩,U⟩

omit [Fintype I] in
theorem pass_action (ψ : Ket I) :
    run ((exchange (s.last.symm.trans s.first)).map (Circuit.Layer.rename s.number.toEmbedding))
      (run ((parallel s.program ([] : Program s.ambient.Wire)).map (Circuit.Layer.rename s.number.toEmbedding))
      (relabel s.number (relabel (assoc s.first _) (tensor (ψ : Ket I) (run (parallel s.prepare []) (basis fun _ => false)))))) =
      relabel s.number (relabel (assoc s.first _) (tensor (U ψ) (tensor s.record (basis fun _ => false)))) := by
    have zero : basis (fun _ : s.ancillary.Wire ⊕ s.ambient.Wire => false) = tensor (basis fun _ => false) (basis fun _ => false) := by
      rw [←tensor_basis]; congr 1; funext i; cases i <;> rfl
    rw [zero,parallel_run,run_nil]
    rw [assoc_tensor s.first ψ,assoc_tensor s.first (U ψ),rename_run,parallel_run,run_nil,s.exact_action,rename_run,exchange_exact]
    congr 2
    funext y; apply congrArg (tensor (U ψ) s.record)
    funext j
    change y (s.first (s.last.symm (s.last j))) = _
    rw [s.last.symm_apply_apply]; rfl

def toPass : Paper.Composition.Pass (active (I := I) (U := U)) (Spatial.source s.numbered) where
  resource := s.ancillary.sum s.ambient
  layout := (assoc s.first s.ambient.Wire).trans s.number
  prep := parallel s.prepare ([] : Program s.ambient.Wire)
  before := []
  after := (exchange (s.last.symm.trans s.first)).map (Circuit.Layer.rename s.number.toEmbedding)
  transcript := tensor s.record (basis fun _ => false)
  correct := pass_action s

theorem pass_cliffords : s.toPass.cliffords :=
  ⟨fun _ h => (List.not_mem_nil h).elim,(exchange_clifford _).rename _⟩

theorem pass_resources :
    depth s.toPass.prep = depth s.prepare ∧ depth s.numbered = depth s.program ∧
    Fintype.card (s.ambient.Wire ⊕ s.ambient.Wire) = 2*(Fintype.card I + Fintype.card s.ancillary.Wire) := by
  have h := Fintype.card_congr s.first
  rw [Fintype.card_sum] at h
  refine ⟨?_,?_,?_⟩
  · exact (parallel_depth ..).trans (Nat.max_zero _)
  · unfold numbered depth; rw [List.length_map]; exact (parallel_depth ..).trans (Nat.max_zero _)
  · rw [Fintype.card_sum,←h,two_mul]

omit [Fintype I] in
theorem numbered_support {k : ℕ} (h : Bound k s.program) : Bound k s.numbered := h.pad.rename _

end
end DepthReduction.Seed.Native.Spread.Stage
