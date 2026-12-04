module

public import DepthReduction.SpreadStages
public import DepthReduction.OrdinaryFlag
public import DepthReduction.Spectator

/-! # Sparse Clifford transactions on arbitrary joint data and flag inputs -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank
noncomputable section

namespace Stage

def carryLayout {I R W : Type} (e : I ⊕ R ≃ W) (F : Type) : (I ⊕ F) ⊕ R ≃ W ⊕ F :=
  shuffle.trans (Equiv.sumCongr e (Equiv.refl F))

theorem slice_carry {I R W F : Type} (e : I ⊕ R ≃ W) (φ : Ket (I ⊕ F)) (χ : Ket R) (b : F → Bool) :
    Spectator.slice (relabel (carryLayout e F) (tensor φ χ)) b = relabel e (tensor (Spectator.slice φ b) χ) := by
  funext v
  apply congrArg₂ (· * ·)
  · apply congrArg φ; funext j; cases j <;> rfl
  · rfl

def carry {I : Type} [DecidableEq I] (F : Type) [Fintype F] [DecidableEq F]
    (p : Program I) (s : Stage I (run p)) : Stage (I ⊕ F) (run (parallel p ([] : Program F))) where
  ancillary := s.ancillary
  ambient := s.ambient.sum ⟨F,inferInstance,inferInstance⟩
  first := carryLayout s.first F
  last := carryLayout s.last F
  prepare := s.prepare
  program := parallel s.program []
  record := s.record
  exact_action ψ := by
    funext x
    let b := x ∘ Sum.inr
    have eq : Sum.elim (x ∘ Sum.inl) b = x := by funext i; cases i <;> rfl
    rw [←eq]
    change Spectator.slice (run (parallel s.program []) _) b _ = Spectator.slice (relabel (carryLayout s.last F) _) b _
    rw [Spectator.parallel_slice,slice_carry,s.exact_action,slice_carry,Spectator.parallel_slice]

end Stage

private theorem withoutT (l : Circuit.Layer (Fin n)) (cl : GeneralClifford.IsClifford [l]) :
    FlagEncoding.ts l = [] ∧ FlagEncoding.selected (fun _ => false) l = l := by
  have no (g) (hg : g ∈ l.gates) : FlagEncoding.tWire g = none := by
    cases g <;> first | rfl | exact (cl l (by simp) _ hg _ rfl).elim
  refine ⟨List.filterMap_eq_nil_iff.mpr no,?_⟩
  cases l with
  | mk gs h =>
    have eq : gs.filter (FlagEncoding.keep (fun _ => false)) = gs := by
      apply List.filter_eq_self.mpr
      intro g hg; simp [FlagEncoding.keep,no g hg]
    simp [FlagEncoding.selected,eq]

private theorem flag_clifford (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (φ : Ket (OrdinaryFlag.Data n)) :
    FlagEncoding.action OrdinaryFlag.label p φ = run (parallel p ([] : Program (Paper.Restoration.Flags (Fin n)))) φ := by
  induction p generalizing φ with
  | nil => rfl
  | cons l ls ih =>
    have head : GeneralClifford.IsClifford [l] := fun u hu => (List.mem_singleton.mp hu) ▸ cl l (List.mem_cons_self ..)
    have tail : GeneralClifford.IsClifford ls := fun u hu => cl u (List.mem_cons_of_mem _ hu)
    obtain ⟨nt,eq⟩ := withoutT l head
    have old (x : Fin (FlagEncoding.ts l).length) : False := by simpa [nt] using x.isLt
    have empty : IsEmpty (Fin (FlagEncoding.ts l).length) := ⟨fun x => old x⟩
    have clock : FlagEncoding.clockAction OrdinaryFlag.label l φ = run (parallel [l] []) φ := by
      funext x
      simp [FlagEncoding.clockAction,PhaseLayer.factor,eq]
    change FlagEncoding.action _ ls (FlagEncoding.clockAction _ l φ) = _
    rw [ih tail,clock]
    cases ls <;> rfl

def flaggedClifford (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) :
    Stage (OrdinaryFlag.Data n) (FlagEncoding.action OrdinaryFlag.label p) :=
  let s := Stage.carry (Paper.Restoration.Flags (Fin n)) p (cliffordStage p cl)
  { s with exact_action := fun ψ => by rw [flag_clifford p cl]; exact s.exact_action ψ }

def flaggedT (l : Circuit.Layer (Fin n)) :
    Stage (OrdinaryFlag.Data n) (FlagEncoding.clockAction OrdinaryFlag.label l) where
  ancillary := ⟨Fin n,inferInstance,inferInstance⟩
  ambient := ⟨OrdinaryFlag.Ambient n,inferInstance,inferInstance⟩
  first := Equiv.refl _
  last := Equiv.refl _
  prepare := []
  program := OrdinaryFlag.clock l
  record := basis fun _ => false
  exact_action φ := by
    change run (OrdinaryFlag.clock l) (tensor φ (basis fun _ => false)) =
      tensor (FlagEncoding.clockAction OrdinaryFlag.label l φ) (basis fun _ => false)
    rw [←clean_tensor,OrdinaryFlag.clock_exact,clean_tensor]

end
end DepthReduction.Seed.Native.Spread
