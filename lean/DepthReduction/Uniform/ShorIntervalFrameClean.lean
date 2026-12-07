module

public import DepthReduction.Uniform.ShorIntervalFrameAction

/-! # Exact initialized dual-rail interface for the full native interval frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank ShorUniform Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (parallel_nil_eq map_rename_rename rename_congr)

abbrev ScatterTail (w : ℕ) := Fin (clauseRows w) ⊕ (Fin (w+1) ⊕ ReadoutScratch w)

private def splitWires (w : ℕ) :
    (Fin (railWires w) ⊕ Fin (literalWires w)) ⊕ ScatterTail w ≃ FrameAbstract w where
  toFun
    | .inl (.inl r) => .inl r
    | .inl (.inr i) => .inr (.inl (.inl (.inl i)))
    | .inr (.inl f) => .inr (.inl (.inl (.inr f)))
    | .inr (.inr (.inl j)) => .inr (.inl (.inr j))
    | .inr (.inr (.inr a)) => .inr (.inr a)
  invFun
    | .inl r => .inl (.inl r)
    | .inr (.inl (.inl (.inl i))) => .inl (.inr i)
    | .inr (.inl (.inl (.inr f))) => .inr (.inl f)
    | .inr (.inl (.inr j)) => .inr (.inr (.inl j))
    | .inr (.inr a) => .inr (.inr (.inr a))
  left_inv := by rintro ((r|i)|(f|(j|a))) <;> rfl
  right_inv := by rintro (r|(((i|f)|j)|a)) <;> rfl

@[no_expose] def frameScatterLayout (w : ℕ) : Fin (scatterWidth w) ⊕ ScatterTail w ≃ Fin (frameWidth w) :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans ((splitWires w).trans (frameChart w))

private theorem scatterAddress (w : ℕ) (q : Fin (scatterWidth w)) :
    frameScatterLayout w (.inl q) = frameScatterEmbedding w q := by
  let e : Fin (railWires w) ⊕ Fin (literalWires w) ≃ Fin (scatterWidth w) := finSumFinEquiv
  obtain ⟨q,rfl⟩ := e.surjective q
  change frameChart w (splitWires w (.inl (e.symm (e q)))) = frameScatterEmbedding w (e q)
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  cases q with
  | inl r => exact frameChart_rail w r
  | inr i => exact frameChart_literal w i

private theorem placedScatter_eq (src : Source) :
    placedScatterProgram src = (parallel [literalLayer src] ([] : Program (ScatterTail src.paddedWidth))).map
      (Layer.rename (frameScatterLayout src.paddedWidth).toEmbedding) := by
  rw [parallel_nil_eq,map_rename_rename]
  change [literalLayer src].map (Layer.rename (frameScatterEmbedding src.paddedWidth)) = _
  apply rename_congr
  intro i
  exact (scatterAddress src.paddedWidth i).symm

private theorem scatter_basis (src : Source)
    (u : Fin (railWires src.paddedWidth) ⊕ Fin (literalWires src.paddedWidth) → Bool)
    (v : ScatterTail src.paddedWidth → Bool) :
    run (placedScatterProgram src)
      (relabel (frameChart src.paddedWidth) (basis (Sum.elim u v ∘ (splitWires src.paddedWidth).symm))) =
      relabel (frameChart src.paddedWidth)
        (basis (Sum.elim (Scatter.copyWord (literalOrigin src) u) v ∘ (splitWires src.paddedWidth).symm)) := by
  let w := src.paddedWidth
  let e : Fin (railWires w) ⊕ Fin (literalWires w) ≃ Fin (scatterWidth w) := finSumFinEquiv
  let q := frameScatterLayout w
  have chart (x : Fin (railWires w) ⊕ Fin (literalWires w) → Bool) :
      relabel (frameChart w) (basis (Sum.elim x v ∘ (splitWires w).symm)) =
      relabel q (tensor (relabel e (basis x)) (basis v)) := by
    rw [relabel_basis,relabel_basis,← tensor_basis,relabel_basis]
    congr 1
    funext j
    have h : ((Equiv.sumCongr e.symm (Equiv.refl _)).symm
        ((splitWires w).symm ((frameChart w).symm j))) = q.symm j := rfl
    simp only [Function.comp_apply]
    rw [← h]
    cases (splitWires w).symm ((frameChart w).symm j) <;> simp
  have small : run [literalLayer src] (relabel e (basis u)) =
      relabel e (basis (Scatter.copyWord (literalOrigin src) u)) := by
    rw [(emitIntervalLiterals_roundtrip src).2,run_singleton]
    congr 1
    classical
    funext y
    rw [Scatter.layer_act]
    have inv := Scatter.copy_twice (literalOrigin src)
    have h : Scatter.copyWord (literalOrigin src) y = u ↔ y = Scatter.copyWord (literalOrigin src) u :=
      ⟨fun eq => by rw [← eq,inv],fun eq => by rw [eq,inv]⟩
    by_cases hit : y = Scatter.copyWord (literalOrigin src) u <;> simp [basis,h,hit,inv]
  rw [chart u,chart (Scatter.copyWord (literalOrigin src) u),placedScatter_eq,rename_run,parallel_run,run_nil,small]

/-- The logical part of the clean frame word keeps literals, clause flags, and
interval targets in separate banks. The work banks are added by `cleanInput`. -/
def frameLogicalWord {w : ℕ} (l : Fin (literalWires w) → Bool) (f : Fin (clauseRows w) → Bool)
    (b : Fin (w+1) → Bool) : ReadoutLogical w → Bool := Sum.elim (Sum.elim l f) b

noncomputable def initializedFrameKet (src : Source) (x : Fin src.paddedWidth → Bool)
    (l : Fin (literalWires src.paddedWidth) → Bool) (f : Fin (clauseRows src.paddedWidth) → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) : Ket (Fin (frameWidth src.paddedWidth)) :=
  relabel (frameChart src.paddedWidth) (tensor (basis (rails x)) (cleanInput (basis (frameLogicalWord l f b))))

theorem placedScatter_initialized (src : Source) (x : Fin src.paddedWidth → Bool)
    (l : Fin (literalWires src.paddedWidth) → Bool) (f : Fin (clauseRows src.paddedWidth) → Bool)
    (b : Fin (src.paddedWidth+1) → Bool) :
    run (placedScatterProgram src) (initializedFrameKet src x l f b) =
      initializedFrameKet src x (fun j => xor (l j) (loadedLiteral src x j)) f b := by
  let w := src.paddedWidth
  let u : Fin (railWires w) ⊕ Fin (literalWires w) → Bool := Sum.elim (rails x) l
  let v : ScatterTail w → Bool := Sum.elim f (Sum.elim b (fun _ => false))
  have chart (l' : Fin (literalWires w) → Bool) :
      initializedFrameKet src x l' f b =
      relabel (frameChart w) (basis (Sum.elim (Sum.elim (rails x) l') v ∘ (splitWires w).symm)) := by
    rw [initializedFrameKet,clean_basis,← tensor_basis]
    congr 2
    funext j
    rcases j with (r|(((i|j)|k)|a)) <;> rfl
  have move : Scatter.copyWord (literalOrigin src) u =
      Sum.elim (rails x) (fun j => xor (l j) (loadedLiteral src x j)) := by
    funext j
    cases j with
    | inl r => rfl
    | inr j =>
      change (l j ^^ ((literalOrigin src j).map (rails x)).getD false) =
        xor (l j) (loadedLiteral src x j)
      rfl
  rw [chart,chart,← move,scatter_basis]

open Exact.ShorModExp Exact.DyadicCatalysis

/-- With the initialized dual rails, the physical frame writes the
remainder interval bank and restores every temporary literal and flag. -/
theorem nativeIntervalFrame_loaded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    run (nativeIntervalFrame src)
      (initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false) (fun _ => false)) =
      initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false)
        (ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s) := by
  let w := src.paddedWidth
  let x : Fin w → Bool := padIntervalData s
  let l := loadedLiteral src x
  let b := ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s
  have exactWord : intervalReadoutMove w (loadedIntervalWord src x) = frameLogicalWord l (fun _ => false) b := by
    funext j
    cases j with
    | inl q => rw [intervalReadout_preserves]; cases q <;> rfl
    | inr j => exact congrFun (intervalReadout_loaded src a valid s subtotal) j
  have mid := placedReadoutGather_exact src (basis (rails x)) (basis (loadedIntervalWord src x))
  have pulled : basis (loadedIntervalWord src x) ∘ intervalReadoutMove w =
      basis (frameLogicalWord l (fun _ => false) b) := by
    have clean := intervalReadout_basis w (loadedIntervalWord src x)
    rw [intervalReadout_exact,exactWord] at clean
    funext y
    simpa [cleanInput,zeroExtend] using congrFun clean (zeroExtend (A := ReadoutScratch w) y)
  rw [nativeIntervalFrame_def,run_append,run_append]
  rw [placedScatter_initialized]
  simp only [Bool.false_xor]
  change run (placedScatterProgram src)
    (run (placedFullReadout w ++ placedGatherProgram src ++ placedFullReadout w)
      (relabel (frameChart w) (tensor (basis (rails x)) (cleanInput (basis (loadedIntervalWord src x)))))) = _
  rw [mid,pulled]
  change run (placedScatterProgram src) (initializedFrameKet src x l (fun _ => false) b) = _
  rw [placedScatter_initialized]
  have wipe : (fun j => xor (l j) (loadedLiteral src x j)) = fun _ => false := by
    funext j
    change xor (l j) (l j) = false
    cases l j <;> rfl
  rw [wipe]

end DepthReduction.Uniform.ShorIntervalSource
