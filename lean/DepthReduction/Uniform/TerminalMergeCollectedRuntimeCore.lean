module

public import DepthReduction.Uniform.TerminalMergeCollectedPreparedBytes
public import DepthReduction.Uniform.TerminalMergeCollectedGeometry
public import DepthReduction.Uniform.TerminalMergeRuntimeFramedTerminalDense
public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalBounds

/-! # The source-emitted merge exteriors and stopped terminal

All three native streams read the original ordinary encoding. The entry
and exit are the merge exteriors, while the middle executes the actual
terminal operand with its final elimination frame on the old-wire chart. The result isolates the exact
prepared-register action before the intervening elimination and seed
stages are attached.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Circuit.TerminalChain TransferExecutor CollectedStream
open Manuscript.Pair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def ordinaryRuntimeCoreWriter (C E : ℕ) (root : Input) : ExitBytes.Writer :=
  let j := ordinaryMergeRoundCount.eval root 0
  collectedCoreWriter C E j root (RuntimeFramedTerminal.writer C E j root)

def ordinaryRuntimeCoreClockBound : ℕ := 6+211+22

theorem ordinaryRuntimeCoreClockBound_eq : ordinaryRuntimeCoreClockBound = 239 := rfl

def ordinaryRuntimeCoreWidthCoefficient (C E : ℕ) : ℕ :=
  (denseWidthCoefficient C+2)^3 + denseWidthCoefficient C + (6*C+6)^RuntimeTerminalBytes.localByteExponent RuntimeFramedTerminal.emitter C E

def ordinaryRuntimeCoreWidthExponent (C E : ℕ) : ℕ :=
  max (3*denseWidthExponent E) ((E+1)*RuntimeTerminalBytes.localByteExponent RuntimeFramedTerminal.emitter C E)

/-- Since the terminal stops at four banks and all work uses the
proved numerical prefixes, the physical core has one absolute clock
bound and one polynomial width bound over the ordinary input. -/
theorem ordinaryRuntimeCore_exact_of_fits (C E parent : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let w := ordinaryCollectedDenseWidth p ord j
    let chart := ordinaryDenseCollectedChart p ord j
    let ops := ordinaryPreparationSet p ord j
    ∃ (r : ℕ) (s : w ≤ r) (bytes : List Bool) (q : Program (Fin r))
      (entry pre : Program (Fin w)) (axes : List (ExitTransfer.Axis (Fin w))),
      ExitBytes.complete (ordinaryRuntimeCoreWriter C E root) bytes ∧
      read bytes = some ⟨r,q⟩ ∧ depth q ≤ ordinaryRuntimeCoreClockBound ∧
      r ≤ ordinaryRuntimeCoreWidthCoefficient C E*(root.length+2)^ordinaryRuntimeCoreWidthExponent C E ∧
      (∀ ψ, run q (cleanPrefix s ψ) = cleanPrefix s
        (run (pre++ExitTransfer.program axes) ((RuntimeFramedTerminal.restrictAction chart (ordinaryParentNamedAction p ord j ⟨parent,by omega⟩)) (run entry ψ)))) ∧
      (∀ ξ, run (entry.map (Layer.rename chart)) ξ =
        run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord j) (batchResourceTransfer ops n)) ξ) ∧
      (∀ ξ, run ((pre++ExitTransfer.program axes).map (Layer.rename chart)) ξ =
        run ((ordinaryExitChronology j).flatMap (ordinaryPlacedExit p ord j)) ξ) := by
  intro root j w chart ops
  have jk : j = ordinaryMergeRoundCount.eval root 0 := cutoff
  have valid : j ≤ ordinaryMergeRoundCount.eval root 0+1 := by omega
  have fits' : PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root :=
    jk ▸ fits
  obtain ⟨A,mid,midBytes,tr,rd,dep,wide,clean,_⟩ :=
    RuntimeFramedTerminal.ordinary_dense_exact_of_fits p ord C E parent cutoff fits
  let M := RuntimeFramedTerminal.restrictAction chart (ordinaryParentNamedAction p ord j ⟨parent,by omega⟩)
  let room := Nat.le_add_right w A
  obtain ⟨r,fit,out,q,entry,pre,axes,writes,decoded,depthQ,width,action,entryEq,exitEq⟩ :=
    ordinaryCollectedCoreBytes_of_fits C E j p ord valid fits' room
      (RuntimeFramedTerminal.writer C E j root) midBytes mid tr rd M clean
  have writerEq : collectedCoreWriter C E j root (RuntimeFramedTerminal.writer C E j root) =
      ordinaryRuntimeCoreWriter C E root := by
    conv_lhs => rw [jk]
    rfl
  refine ⟨r,fit,out,q,entry,pre,axes,writerEq ▸ writes,decoded,?_,?_,action,entryEq,exitEq⟩
  · rw [depthQ]
    exact Nat.add_le_add_right (Nat.add_le_add_left dep 6) 22
  · let X := root.length+2
    let B := ordinaryRuntimeCoreWidthExponent C E
    let A₁ := denseWidthCoefficient C
    let A₂ := (6*C+6)^RuntimeTerminalBytes.localByteExponent RuntimeFramedTerminal.emitter C E
    let A₃ := (A₁+2)^3
    have xp : 0 < X := by change 0 < root.length+2; omega
    have d₁ : w ≤ A₁*X^B := (ordinaryCollectedDenseWidth_le_of_fits C E p ord j valid fits').trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp
        ((by omega : denseWidthExponent E ≤ 3*denseWidthExponent E).trans (le_max_left ..))))
    have d₂ : paddedLocalByteCapacity RuntimeFramedTerminal.emitter C E root.length ≤ A₂*X^B :=
      (RuntimeTerminalBytes.localByteCapacity_polynomial RuntimeFramedTerminal.emitter C E root.length).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (le_max_right ..)))
    have d₃ : 2*w+(1+w)*w^2 ≤ A₃*X^B :=
      (ordinaryCollectedExitWidth_le_of_fits C E p ord j _ valid fits' le_rfl).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (le_max_left ..)))
    have left : w+A ≤ (A₁+A₂)*X^B := by
      have h := Nat.add_le_add d₁ (wide.le.trans d₂)
      simpa only [Nat.add_mul] using h
    apply width.trans (max_le _ _)
    · exact left.trans (Nat.mul_le_mul_right _ (by dsimp [ordinaryRuntimeCoreWidthCoefficient,A₁,A₂,A₃]; omega))
    · exact d₃.trans (Nat.mul_le_mul_right _ (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))

end

end DepthReduction.Uniform.TerminalMergeReceiver
