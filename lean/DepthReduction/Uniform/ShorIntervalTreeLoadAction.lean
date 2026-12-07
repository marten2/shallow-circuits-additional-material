module

public import DepthReduction.Uniform.ShorIntervalTreeLoad
public import DepthReduction.Uniform.ShorIntervalRootCopyEmit
public import DepthReduction.Uniform.ShorIntervalFrameAction

/-! # The numbered tree load on the exact checked interval frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank Exact.PlacedReversibleRows

def literalPort (w : ℕ) (r : Fin (clauseRows w)) (k : Fin (w+1)) : FrameAbstract w :=
  .inr (.inl (.inl (.inl (rowAddress r k))))

private theorem frameTreeChart_control (w : ℕ) (r : Fin (clauseRows w)) (k : Fin (w+1)) :
    frameTreeChart w (literalPort w r k) = .inl (literalControl w r k) := by
  have h := congrFun (congrArg Equiv.toFun (frameTreeChart_numbered w)) (literalPort w r k)
  apply finSumFinEquiv.injective
  change finSumFinEquiv (frameTreeChart w (literalPort w r k)) = frameChart w (literalPort w r k) at h
  rw [h]
  apply Fin.ext
  rw [literalPort,frameChart_literal]
  change railWires w+(k.val+(w+1)*r.val) = railWires w+r.val*(w+1)+k.val
  rw [Nat.mul_comm r.val (w+1)]
  omega

/-- The legal payload in one row after its literal fanout. -/
def frameTreeLoaded (w : ℕ) (x : FrameAbstract w → Bool) (r : Fin (clauseRows w)) (a : RowScratch w) : Bool :=
  (ShorCountingReadout.tree w).loaded (fun k => x (literalPort w r k))
    ((ShorCountingReadout.workChart w).symm a)

def frameTreeLoadWord (w : ℕ) (x : FrameAbstract w → Bool) : FrameAbstract w → Bool
  | .inr (.inr (.inl (r,a))) => xor (x (.inr (.inr (.inl (r,a))))) (frameTreeLoaded w x r a)
  | j => x j

private theorem loaded_control (w : ℕ) (x : FrameAbstract w → Bool) (r : Fin (clauseRows w)) (a : RowScratch w) :
    ((treeLeafOrigin w (finProdFinEquiv (r,a))).map
      (fun k => x ((frameTreeChart w).symm (.inl k)))).getD false = frameTreeLoaded w x r a := by
  let U := ShorCountingReadout.workChart w
  obtain ⟨i,rfl⟩ := U.surjective a
  change ((treeLeafOrigin w (finProdFinEquiv (r,U i))).map _).getD false = _
  rw [show U i = ShorCountingReadout.workChart w i from rfl,treeLeafOrigin_numbered]
  simp only [frameTreeLoaded,Equiv.symm_apply_apply,AndTree.loaded,Option.map_map,Function.comp_def]
  have coordinate (k : Fin (w+1)) :
      (frameTreeChart w).symm (.inl (literalControl w r k)) = literalPort w r k :=
    congrArg (frameTreeChart w).symm (frameTreeChart_control w r k).symm |>.trans
      (Equiv.symm_apply_apply _ _)
  simp only [coordinate]

private theorem transportLoadWord (w : ℕ) (x : FrameAbstract w → Bool) :
    Scatter.copyWord (treeLeafOrigin w) (x ∘ (frameTreeChart w).symm) ∘ frameTreeChart w =
      frameTreeLoadWord w x := by
  funext j
  let e := frameTreeChart w
  change Scatter.copyWord (treeLeafOrigin w) (x ∘ e.symm) (e j) = _
  rcases hj : e j with k|u
  · have same : x (e.symm (.inl k)) = x j := by rw [← hj,Equiv.symm_apply_apply]
    change x (e.symm (.inl k)) = _
    rw [same]
    rcases j with (r|(((i|f)|t)|(⟨r,a⟩|g))) <;> try rfl
    have neq := (frameTreeChart_work w (r,a)).symm.trans hj
    contradiction
  · let E : Fin (clauseRows w) × RowScratch w ≃ Fin (rowBankWidth w) := finProdFinEquiv
    obtain ⟨⟨r,a⟩,eq⟩ := E.surjective u
    subst u
    have whereJ : j = .inr (.inr (.inl (r,a))) := e.injective (hj.trans (frameTreeChart_work w (r,a)).symm)
    subst j
    change xor (x (e.symm (.inr (E (r,a)))))
      (((treeLeafOrigin w (E (r,a))).map (fun k => x (e.symm (.inl k)))).getD false) = _
    rw [← hj,Equiv.symm_apply_apply]
    congr 1
    exact loaded_control w x r a

private theorem load_involution (w : ℕ) : Function.Involutive (frameTreeLoadWord w) := by
  intro x
  have h := transportLoadWord w x
  have q := transportLoadWord w (frameTreeLoadWord w x)
  have slice : frameTreeLoadWord w x ∘ (frameTreeChart w).symm =
      Scatter.copyWord (treeLeafOrigin w) (x ∘ (frameTreeChart w).symm) := by
    rw [← h]
    funext j
    simp [Function.comp_def]
  rw [← q,slice,Scatter.copy_twice]
  funext j
  simp [Function.comp_def]

/-- Exact load and unload on arbitrary entangled kets in the interval frame chart. -/
theorem treeLoad_frame_exact (w : ℕ) (ψ : Ket (FrameAbstract w)) :
    run [treeLoadLayer w] (relabel (frameChart w) ψ) =
      relabel (frameChart w) (ψ ∘ frameTreeLoadWord w) := by
  let e := frameTreeChart w
  have lift (ξ : Ket (FrameAbstract w)) : relabel finSumFinEquiv (relabel e ξ) = relabel (frameChart w) ξ := by
    rw [← frameTreeChart_numbered]
    rfl
  rw [← lift,← lift,treeLoad_exact]
  congr 1
  funext x
  change ψ (Scatter.copyWord (treeLeafOrigin w) x ∘ e) = ψ (frameTreeLoadWord w (x ∘ e))
  have h := transportLoadWord w (x ∘ e)
  have same : (x ∘ e) ∘ e.symm = x := by
    funext j
    simp [Function.comp_def]
  rw [show (x ∘ e) ∘ (frameTreeChart w).symm = x from same] at h
  rw [h]

/-- Basis form used to splice the clean literal bus into the native up/down passes. -/
theorem treeLoad_frame_basis (w : ℕ) (x : FrameAbstract w → Bool) :
    run [treeLoadLayer w] (relabel (frameChart w) (basis x)) =
      relabel (frameChart w) (basis (frameTreeLoadWord w x)) := by
  rw [treeLoad_frame_exact]
  congr 1
  classical
  funext y
  have inv := load_involution w
  have hit : frameTreeLoadWord w y = x ↔ y = frameTreeLoadWord w x :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  by_cases eq : y = frameTreeLoadWord w x
  · simp [basis,eq,inv x]
  · have neq' := mt hit.mp eq
    simp [basis,eq,neq']

end DepthReduction.Uniform.ShorIntervalSource
