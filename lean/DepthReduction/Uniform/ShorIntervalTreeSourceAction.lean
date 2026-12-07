module

public import DepthReduction.Uniform.ShorIntervalTreePassAction
public import DepthReduction.Uniform.ShorIntervalFrameClean

/-! # Clean source interval flags from the numbered native tree pipeline -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank ShorUniform Exact.ShorModExp Exact.DyadicCatalysis
open Exact.PlacedReversibleRows (zeroExtend)

private theorem cleanRailTensor (w : ℕ) (φ : Ket (Fin (railWires w))) (ψ : Ket (ReadoutLogical w)) :
    relabel (cleanFrameChart w) (cleanInput (A := ReadoutScratch w) (tensor φ ψ)) =
      relabel (frameChart w) (tensor φ (cleanInput ψ)) := by
  rw [Manuscript.Pair.cleanInput_eq_tensor,Manuscript.Pair.cleanInput_eq_tensor]
  funext y
  change ((φ (y ∘ frameChart w ∘ Sum.inl) * ψ (y ∘ frameChart w ∘ Sum.inr ∘ Sum.inl)) * _) =
    φ (y ∘ frameChart w ∘ Sum.inl) * (ψ (y ∘ frameChart w ∘ Sum.inr ∘ Sum.inl) * _)
  rw [mul_assoc]
  rfl

theorem nativeTreeReadout_rails (w : ℕ) (φ : Ket (Fin (railWires w))) (ψ : Ket (ReadoutLogical w)) :
    run (nativeTreeReadout w) (relabel (frameChart w) (tensor φ (cleanInput (A := ReadoutScratch w) ψ))) =
      relabel (frameChart w) (tensor φ (cleanInput (ψ ∘ fullReadoutMove w))) := by
  rw [← cleanRailTensor, nativeTreeReadout_exact,← cleanRailTensor]
  rfl

@[no_expose] noncomputable def nativeTreeIntervalFrame (src : Source) : Program (Fin (frameWidth src.paddedWidth)) :=
  placedScatterProgram src ++
    (nativeTreeReadout src.paddedWidth ++ placedGatherProgram src ++ nativeTreeReadout src.paddedWidth) ++
    placedScatterProgram src

theorem nativeTreeIntervalFrame_def (src : Source) : nativeTreeIntervalFrame src =
    placedScatterProgram src ++ nativeTreeReadout src.paddedWidth ++ placedGatherProgram src ++
    nativeTreeReadout src.paddedWidth ++ placedScatterProgram src := by
  rw [nativeTreeIntervalFrame]
  simp only [List.append_assoc]

theorem nativeTreeIntervalFrame_depth (src : Source) :
    depth (nativeTreeIntervalFrame src) = 40*ShorCountingReadout.height src.paddedWidth+61 := by
  let w := src.paddedWidth
  have pos : 0 < w := by unfold w Source.paddedWidth; omega
  have rg : depth (nativeTreeReadout w) = 20*ShorCountingReadout.height w+27 := by
    rw [nativeTreeReadout_def, treeReadoutWithLoads_depth,
      ShorIntervalTreeClock.frameTree_depth true _ _ _ pos,
      ShorIntervalTreeClock.frameTree_depth false _ _ _ pos]
    change 10*ShorCountingReadout.height w + 10*ShorCountingReadout.height w+27 = _
    omega
  have g := intervalFlagsProgram_depth w
  simp only [nativeTreeIntervalFrame_def,depth,List.length_append,placedGatherProgram_def,
    placedScatterProgram,List.length_map,List.length_singleton]
  simp only [depth,w] at rg g
  omega

/-- The native placed, source-driven gather and the two clean readouts agree
with the original typed interval action on the full clean subspace. -/
theorem nativeTreeReadoutGather (src : Source)
    (φ : Ket (Fin (railWires src.paddedWidth))) (ψ : Ket (ReadoutLogical src.paddedWidth)) :
    let w := src.paddedWidth
    run (nativeTreeReadout w ++ placedGatherProgram src ++ nativeTreeReadout w)
      (relabel (frameChart w) (tensor φ (cleanInput (A := ReadoutScratch w) ψ))) =
      relabel (frameChart w) (tensor φ (cleanInput (ψ ∘ intervalReadoutMove w))) := by
  dsimp only
  rw [run_append,run_append,nativeTreeReadout_rails,placedGather_exact,nativeTreeReadout_rails,
    intervalReadoutMove_def]
  rfl

/-- With initialized dual rails, the numbered native schedule produces
the original padded remainder flags and restores all of its scratch. -/
theorem nativeTreeIntervalFrame_loaded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat) :
    run (nativeTreeIntervalFrame src)
      (initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false) (fun _ => false)) =
      initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false)
        (ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s) := by
  have old := nativeIntervalFrame_loaded src a valid s subtotal
  rw [nativeIntervalFrame_def,run_append,run_append,placedScatter_initialized] at old
  rw [nativeTreeIntervalFrame,run_append,run_append,placedScatter_initialized]
  unfold initializedFrameKet at old ⊢
  rw [nativeTreeReadoutGather]
  rwa [placedReadoutGather_exact] at old

theorem nativeTreeIntervalFrame_xor (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (subtotal : (wordValue s).toNat < (oddBankSize src.crtBound+1)*src.modulus.toNat)
    (target : Fin (src.paddedWidth+1) → Bool) :
    run (nativeTreeIntervalFrame src)
      (initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false) target) =
      initializedFrameKet src (padIntervalData s) (fun _ => false) (fun _ => false)
        (fun i => xor (target i) (ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s i)) := by
  let w := src.paddedWidth
  let x : Fin w → Bool := padIntervalData s
  let l := loadedLiteral src x
  let b := ShorCorrectionSchedule.paddedFlags src (oddBankSize src.crtBound) _ s
  let init := frameLogicalWord l (fun _ => false) target
  let out := frameLogicalWord l (fun _ => false) (fun i => xor (target i) (b i))
  have exactWord : intervalReadoutMove w init = out := by
    funext j
    cases j with
    | inl i => rw [intervalReadout_preserves]; rfl
    | inr i =>
      change intervalReadoutMove w (Sum.elim (Sum.elim l (fun _ => false)) target) (.inr i) = _
      rw [intervalReadout_target_xor]
      exact congrArg (xor (target i)) (congrFun (intervalReadout_loaded src a valid s subtotal) i)
  have pulled : basis init ∘ intervalReadoutMove w = basis out := by
    have clean := intervalReadout_basis w init
    rw [intervalReadout_exact,exactWord] at clean
    funext y
    simpa [cleanInput,zeroExtend] using congrFun clean (zeroExtend (A := ReadoutScratch w) y)
  rw [nativeTreeIntervalFrame,run_append,run_append,placedScatter_initialized]
  simp only [Bool.false_xor]
  change run (placedScatterProgram src)
    (run (nativeTreeReadout w ++ placedGatherProgram src ++ nativeTreeReadout w)
      (relabel (frameChart w) (tensor (basis (rails x)) (cleanInput (basis init))))) = _
  rw [nativeTreeReadoutGather,pulled]
  change run (placedScatterProgram src)
    (initializedFrameKet src x l (fun _ => false) (fun i => xor (target i) (b i))) = _
  rw [placedScatter_initialized]
  have wipe : (fun i => xor (l i) (loadedLiteral src x i)) = fun _ => false := by
    funext i; change xor (l i) (l i) = false; cases l i <;> rfl
  rw [wipe]

end DepthReduction.Uniform.ShorIntervalSource
