module

public import DepthReduction.Uniform.ShorCRTCorrectionSelect

/-! # Clean correction, remainder, and uncomputation on a shared layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTReconstructionCircuit

open Circuit NativeBank ShorUniform ShorManySum ShorCRTBankRank
open Exact.ShorModExp Exact.DyadicCatalysis Exact.VasconcelosWideCircuit
open ShorSubtotalReconstruction
open ShorSubtotalRemainderBridge (sumW remW ArmInput sumWord remWord)
open ShorCRTCorrectionSelect (Answer SumBits Scratch roundedTotal roundedWidth_eq)
open Manuscript.Pair (placeProg placeProg_depth)
open ShorResidueSource (residuePlaced_basis)

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

abbrev Round (src : Source) := ShorManySum.Wires (sourceArms src) (roundedWordWidth src)
abbrev Tail (src : Source) := Fin (sumW src+remW src)
abbrev Wires (src : Source) := Round src ⊕ (Tail src ⊕ Scratch src)

def sumPorts (src : Source) : Round src ↪ Wires src := Function.Embedding.inl
def tailPorts (src : Source) : Tail src ↪ Wires src :=
  Function.Embedding.inl.trans Function.Embedding.inr

def correctionColumn (src : Source) (j : Answer src) : Fin (subtotalWordWidth src) :=
  Fin.castLE (Nat.le_add_right ..) j

def tailRowWire (src : Source) (i : ArmInput src) : Tail src :=
  finSumFinEquiv (.inl (chart (sourceArms src+1) (subtotalWordWidth src) (input i.1 i.2)))

def correctionPorts (src : Source) : ShorCRTCorrectionSelect.Wires src ↪ Wires src where
  toFun
    | .inl (.inl j) => .inl (ShorManySum.output (j.cast (roundedWidth_eq src)))
    | .inl (.inr j) => .inr (.inl (tailRowWire src (0,correctionColumn src j)))
    | .inr q => .inr (.inr q)
  inj' := by
    rintro ((a|a)|a) ((b|b)|b) h
    · have hh := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))
      exact congrArg (fun i => Sum.inl (Sum.inl i)) (Fin.cast_injective _ hh)
    · cases h
    · cases h
    · cases h
    · have hh := finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj h))
      have eq := (chart _ _).injective (Sum.inl.inj hh)
      have col := congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj eq))
      have values := congrArg (fun i : Fin (subtotalWordWidth src) => i.val) col
      have same : a = b := Fin.ext values
      exact congrArg (fun i => Sum.inl (Sum.inr i)) same
    · cases Sum.inr.inj h
    · cases h
    · cases Sum.inr.inj h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

def sumStage (src : Source) : Program (Wires src) :=
  placeProg (sumPorts src) (ShorManySum.program (sourceArms src) (roundedWordWidth src))

def correctionStage (src : Source) : Program (Wires src) :=
  placeProg (correctionPorts src) (ShorCRTCorrectionSelect.program src)

def tailStage (src : Source) : Program (Wires src) :=
  placeProg (tailPorts src) (ShorSubtotalRemainderBridge.program src)

def program (src : Source) : Program (Wires src) :=
  sumStage src ++ correctionStage src ++ tailStage src ++ correctionStage src ++ sumStage src

def roundedRows (src : Source) (x : Fin src.exponentWidth → Bool) :
    Inputs (sourceArms src) (roundedWordWidth src) → Bool :=
  fun i => (rounded src x (sortedPermutation src.crtBound i.1)).testBit i.2.val

def withoutCorrection (src : Source) (x : Fin src.exponentWidth → Bool) (i : ArmInput src) : Bool :=
  if i.1 = 0 then false else rows src x i

def roundedAnswer (src : Source) (x : Fin src.exponentWidth → Bool) :
    Fin (roundedWordWidth src) → Bool := fun i => (∑ j, rounded src x j).testBit i.val

def roundWord (src : Source) (x : Fin src.exponentWidth → Bool)
    (sum : Fin (roundedWordWidth src) → Bool) : Round src → Bool :=
  ShorManySum.state (roundedRows src x) sum (fun _ => false)

def tailWord (src : Source) (a : ArmInput src → Bool) (out : Answer src → Bool) : Tail src → Bool :=
  Sum.elim (sumWord src a (fun _ => false)) (remWord src (fun _ => false) out) ∘ finSumFinEquiv.symm

def frame (src : Source) (x : Fin src.exponentWidth → Bool)
    (sum : Fin (roundedWordWidth src) → Bool) (a : ArmInput src → Bool) (out : Answer src → Bool) :
    Wires src → Bool :=
  Sum.elim (roundWord src x sum) (Sum.elim (tailWord src a out) (fun _ => false))

theorem tailWord_row (src : Source) (a : ArmInput src → Bool) (out : Answer src → Bool)
    (i : ArmInput src) :
    tailWord src a out (tailRowWire src i) = a i := by
  unfold tailWord tailRowWire
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  change sumWord src a (fun _ => false) (chart _ _ (input i.1 i.2)) = a i
  rw [sumWord,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

private theorem tailOff (src : Source) (x : Fin src.exponentWidth → Bool)
    (u : Tail src) (out : Answer src → Bool)
    (outside : ∀ j : Answer src, tailRowWire src (0,correctionColumn src j) ≠ u)
    (valid : 0 < src.modulus.toNat) (within : src.modulus.toNat ≤ 2^src.residueWidth) :
    tailWord src (rows src x) out u = tailWord src (withoutCorrection src x) out u := by
  obtain ⟨q,rfl⟩ := finSumFinEquiv.surjective u
  simp only [tailWord,Function.comp_apply,Equiv.symm_apply_apply]
  rcases q with q|q
  · obtain ⟨w,rfl⟩ := (chart (sourceArms src+1) (subtotalWordWidth src)).surjective q
    simp only [Sum.elim_inl,sumWord,Function.comp_apply,Equiv.symm_apply_apply]
    rcases w with (a|a)|a
    · change rows src x a = withoutCorrection src x a
      by_cases h : a.1 = 0
      · have low : ¬ a.2.val < src.residueWidth := by
          intro hit
          let j : Answer src := ⟨a.2.val,hit⟩
          have col : correctionColumn src j = a.2 := Fin.ext rfl
          have pair : (0,correctionColumn src j) = a := Prod.ext h.symm col
          exact outside j (congrArg (tailRowWire src) pair)
        obtain ⟨i,j⟩ := a
        change i = 0 at h
        subst i
        letI : NeZero src.modulus.toNat := ⟨valid.ne'⟩
        have value : correction src x < src.modulus.toNat := ZMod.val_lt _
        have hi : correction src x < 2^j.val :=
          (value.trans_le within).trans_le (Nat.pow_le_pow_right (by decide) (by exact Nat.le_of_not_gt low))
        simp only [withoutCorrection,rows,Fin.cases_zero,ite_true]
        exact Nat.testBit_eq_false_of_lt hi
      · simp [withoutCorrection,h]
    · rfl
    · rfl
  · rfl

private theorem correctionRestriction (src : Source)
    (x : Fin src.exponentWidth → Bool) (a : ArmInput src → Bool) (out : Answer src → Bool) :
    frame src x (roundedAnswer src x) a out ∘ correctionPorts src =
      ShorCRTCorrectionSelect.state src (roundedTotal src x) (fun j => a (0,correctionColumn src j)) := by
  funext i
  rcases i with (i|i)|i
  · rfl
  · exact tailWord_row src a out _
  · rfl

private theorem correctionOff (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) (w : Wires src)
    (away : w ∉ Set.range (correctionPorts src)) :
    frame src x (roundedAnswer src x) (rows src x) out w =
      frame src x (roundedAnswer src x) (withoutCorrection src x) out w := by
  rcases w with w|(w|w)
  · rfl
  · exact tailOff src x w out (fun j h => away ⟨.inl (.inr j),congrArg (fun i => Sum.inr (Sum.inl i)) h⟩)
      valid.1 valid.2.1
  · rfl

theorem correctionStage_load (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (correctionStage src)
      (basis (frame src x (roundedAnswer src x) (withoutCorrection src x) out)) =
        basis (frame src x (roundedAnswer src x) (rows src x) out) := by
  unfold correctionStage
  apply residuePlaced_basis
  · rw [correctionRestriction,correctionRestriction,ShorCRTCorrectionSelect.program_basis]
    simp only [withoutCorrection,ite_true,Bool.false_xor]
    congr 2
    funext j
    exact ShorCRTCorrectionSelect.sourceTable_roundedTotal src base valid x j
  · exact fun w => correctionOff src base valid x out w

theorem correctionStage_erase (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (correctionStage src)
      (basis (frame src x (roundedAnswer src x) (rows src x) out)) =
        basis (frame src x (roundedAnswer src x) (withoutCorrection src x) out) := by
  unfold correctionStage
  apply residuePlaced_basis
  · rw [correctionRestriction,correctionRestriction,ShorCRTCorrectionSelect.program_basis]
    simp only [withoutCorrection,ite_true]
    congr 2
    funext j
    rw [ShorCRTCorrectionSelect.sourceTable_roundedTotal src base valid]
    change xor (rows src x (0,correctionColumn src j)) (rows src x (0,correctionColumn src j)) = false
    exact Bool.xor_self _
  · exact fun w h => (correctionOff src base valid x out w h).symm

theorem sumStage_load (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (a : ArmInput src → Bool) (out : Answer src → Bool) :
    run (sumStage src) (basis (frame src x (fun _ => false) a out)) =
      basis (frame src x (roundedAnswer src x) a out) := by
  unfold sumStage
  apply residuePlaced_basis
  · change run _ (basis (roundWord src x (fun _ => false))) = basis (roundWord src x (roundedAnswer src x))
    unfold roundWord
    rw [ShorManySum.program_basis]
    have h : Exact.CatalyticQFT.manySumFunction (sourceArms src) (roundedWordWidth src)
        (roundedRows src x) = roundedAnswer src x := roundedAccumulator_value src base valid x
    rw [h]
    simp only [Bool.false_xor]
  · rintro (w|w) off
    · exact (off ⟨w,rfl⟩).elim
    · rfl

theorem sumStage_erase (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (a : ArmInput src → Bool) (out : Answer src → Bool) :
    run (sumStage src) (basis (frame src x (roundedAnswer src x) a out)) =
      basis (frame src x (fun _ => false) a out) := by
  unfold sumStage
  apply residuePlaced_basis
  · change run _ (basis (roundWord src x (roundedAnswer src x))) = basis (roundWord src x (fun _ => false))
    unfold roundWord
    rw [ShorManySum.program_basis]
    have h : Exact.CatalyticQFT.manySumFunction (sourceArms src) (roundedWordWidth src)
        (roundedRows src x) = roundedAnswer src x := roundedAccumulator_value src base valid x
    rw [h]
    simp only [Bool.xor_self]
  · rintro (w|w) off
    · exact (off ⟨w,rfl⟩).elim
    · rfl

theorem tailStage_basis (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (sum : Fin (roundedWordWidth src) → Bool) (out : Answer src → Bool) :
    run (tailStage src) (basis (frame src x sum (rows src x) out)) =
      basis (frame src x sum (rows src x) (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat base x j))) := by
  unfold tailStage
  apply residuePlaced_basis
  · change run _ (basis (tailWord src (rows src x) out)) =
      basis (tailWord src (rows src x) (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat base x j)))
    simpa only [tailWord,Exact.VasconcelosWideCircuit.relabel_basis] using reconstruction_tail_basis src base valid x out
  · rintro (w|(w|w)) off
    · rfl
    · exact (off ⟨w,rfl⟩).elim
    · rfl

/-- Both prepared CRT arm banks are preserved. The rounded accumulator,
unsigned correction row and all additional work are zero again. -/
theorem program_basis (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (program src) (basis (frame src x (fun _ => false) (withoutCorrection src x) out)) =
      basis (frame src x (fun _ => false) (withoutCorrection src x)
        (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat base x j))) := by
  rw [program,run_append,run_append,run_append,run_append,sumStage_load src base valid,
    correctionStage_load src base valid,tailStage_basis src base valid,correctionStage_erase src base valid,
    sumStage_erase src base valid]

theorem program_depth (src : Source) :
    depth (program src) ≤ 2*(126*sourceArms src*roundedWordWidth src+1)+
      2*(40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65)+
      depth (ShorSubtotalRemainderBridge.program src) := by
  have hSum : (sumStage src).length = 126*sourceArms src*roundedWordWidth src+1 := by
    change depth (sumStage src) = _
    rw [sumStage,placeProg_depth,ShorManySum.program_depth]
  have hCorr : (correctionStage src).length ≤
      40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65 := by
    change depth (correctionStage src) ≤ _
    rw [correctionStage,placeProg_depth]
    exact ShorCRTCorrectionSelect.program_depth src
  have hTail : (tailStage src).length = depth (ShorSubtotalRemainderBridge.program src) := by
    change depth (tailStage src) = _
    rw [tailStage,placeProg_depth]
  simp only [program,depth,List.length_append,hSum,hTail]
  omega

end

end DepthReduction.Uniform.ShorCRTReconstructionCircuit
