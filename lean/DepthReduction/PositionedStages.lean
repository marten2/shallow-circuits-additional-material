module

public import DepthReduction.SpreadGateSize
public import DepthReduction.PassComposition

/-! # Sequential resource-assisted clocks with moving logical output wires

The next block can consume the live output at its current physical
location. Joining two circuits renames its gates, preserves all earlier
records, and prepares their two resources in parallel.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank
noncomputable section
abbrev Reg := Paper.Composition.Register

structure Stage (I : Type) [DecidableEq I] (U : Ket I → Ket I) where
  ancillary : Reg
  ambient : Reg
  first : I ⊕ ancillary.Wire ≃ ambient.Wire
  last : I ⊕ ancillary.Wire ≃ ambient.Wire
  prepare : Program ancillary.Wire
  program : Program ambient.Wire
  record : Ket ancillary.Wire
  exact_action (ψ : Ket I) :
    run program (relabel first (tensor ψ (run prepare (basis fun _ => false)))) =
      relabel last (tensor (U ψ) record)

namespace Stage
set_option linter.unusedSectionVars false
variable {I : Type} [DecidableEq I] {U V : Ket I → Ket I} (a : Stage I U) (b : Stage I V)

def assoc (e : I ⊕ A ≃ B) (S : Type) : I ⊕ (A ⊕ S) ≃ B ⊕ S :=
  (Equiv.sumAssoc I A S).symm.trans (Equiv.sumCongr e (Equiv.refl _))

theorem assoc_tensor (e : I ⊕ A ≃ B) (φ : Ket I) (χ : Ket A) (τ : Ket S) :
    relabel (assoc e S) (tensor φ (tensor χ τ)) = tensor (relabel e (tensor φ χ)) τ := by
  funext y; exact (mul_assoc ..).symm

def shuffle : (I ⊕ A) ⊕ B ≃ (I ⊕ B) ⊕ A where
  toFun := Sum.elim (Sum.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr)
  invFun := Sum.elim (Sum.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr)
  left_inv z := by rcases z with (i|a)|b <;> rfl
  right_inv z := by rcases z with (i|a)|b <;> rfl

def rearrange (a : I ⊕ R ≃ A) (b : I ⊕ S ≃ B) : B ⊕ R ≃ A ⊕ S :=
  (Equiv.sumCongr b.symm (Equiv.refl _)).trans (shuffle.trans (Equiv.sumCongr a (Equiv.refl _)))

theorem swap_tensor (a : I ⊕ R ≃ A) (b : I ⊕ S ≃ B) (Φ : Ket I) (χ : Ket R) (τ : Ket S) :
    relabel (rearrange a b) (tensor (relabel b (tensor Φ τ)) χ) = tensor (relabel a (tensor Φ χ)) τ := by
  funext y
  have act (i : I) : rearrange a b (.inl (b (.inl i))) = .inl (a (.inl i)) := by simp [rearrange,shuffle]
  have keep (i : S) : rearrange a b (.inl (b (.inr i))) = .inr i := by simp [rearrange,shuffle]
  change (Φ (fun i => y (rearrange a b (.inl (b (.inl i))))) * τ (fun i => y (rearrange a b (.inl (b (.inr i)))))) *
      χ (fun i => y (.inl (a (.inr i)))) = _
  simp only [act,keep]
  exact mul_right_comm ..

def endLayout : I ⊕ (a.ancillary.Wire ⊕ b.ancillary.Wire) ≃ a.ambient.Wire ⊕ b.ancillary.Wire :=
  (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm _ _)).trans ((assoc b.last _).trans (rearrange a.last b.first))

theorem endTensor (ψ : Ket I) (χ : Ket a.ancillary.Wire) (τ : Ket b.ancillary.Wire) :
    relabel (endLayout a b) (tensor ψ (tensor χ τ)) =
      relabel (rearrange a.last b.first) (tensor (relabel b.last (tensor ψ τ)) χ) := by
  funext y
  let e := rearrange a.last b.first
  change ψ (fun i => y (e (.inl (b.last (.inl i))))) *
    (χ (fun j => y (e (.inr j))) * τ (fun k => y (e (.inl (b.last (.inr k)))))) =
      (ψ (fun i => y (e (.inl (b.last (.inl i))))) * τ (fun k => y (e (.inl (b.last (.inr k)))))) * χ (fun j => y (e (.inr j)))
  ring

def thenDo : Stage I (V ∘ U) where
  ancillary := a.ancillary.sum b.ancillary
  ambient := a.ambient.sum b.ancillary
  first := assoc a.first _
  last := endLayout a b
  prepare := parallel a.prepare b.prepare
  program := parallel a.program ([] : Program b.ancillary.Wire) ++
    (parallel b.program ([] : Program a.ancillary.Wire)).map (Circuit.Layer.rename (rearrange a.last b.first).toEmbedding)
  record := tensor a.record b.record
  exact_action ψ := by
    have zero : basis (fun _ : a.ancillary.Wire ⊕ b.ancillary.Wire => false) =
        tensor (basis fun _ => false) (basis fun _ => false) := by
      rw [←tensor_basis]; congr 1; funext j; cases j <;> rfl
    change run (_ ++ _) (relabel (assoc a.first _) (tensor ψ (run (parallel a.prepare b.prepare) (basis fun _ => false)))) = _
    rw [zero,parallel_run,assoc_tensor,run_append,parallel_run,run_nil,a.exact_action,
      ←swap_tensor a.last b.first,rename_run,parallel_run,run_nil,b.exact_action,endTensor]
    rfl

theorem resources : depth (a.thenDo b).prepare = max (depth a.prepare) (depth b.prepare) ∧
    depth (a.thenDo b).program = depth a.program + depth b.program ∧
    Fintype.card (a.thenDo b).ancillary.Wire = Fintype.card a.ancillary.Wire + Fintype.card b.ancillary.Wire := by
  refine ⟨parallel_depth ..,?_,Fintype.card_sum⟩
  change (parallel a.program ([] : Program b.ancillary.Wire) ++
    (parallel b.program ([] : Program a.ancillary.Wire)).map (Circuit.Layer.rename (rearrange a.last b.first).toEmbedding)).length = _
  rw [List.length_append,List.length_map]
  simpa only [depth,List.length_nil,Nat.max_zero] using
    congrArg₂ (·+·) (parallel_depth a.program ([] : Program b.ancillary.Wire)) (parallel_depth b.program ([] : Program a.ancillary.Wire))

theorem preserves (h : Bound k a.program) (j : Bound k b.program) : Bound k (a.thenDo b).program :=
  h.pad.append (j.pad.rename _)

end Stage
end
end DepthReduction.Seed.Native.Spread
