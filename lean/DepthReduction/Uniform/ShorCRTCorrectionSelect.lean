module

public import DepthReduction.Uniform.ShorCRTTruthSelect
public import DepthReduction.Uniform.ShorSubtotalReconstruction

/-! # Native selection of the unsigned CRT correction

The quotient is read in place from the high bits of the rounded sum.
The physical selector receives its table from the original source tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionSelect

open Circuit NativeBank ShorUniform ShorManySum ShorCRTBankRank
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.PlacedReversibleRows
open ShorWideCorrectionTape ShorProductRemainderSource
open Manuscript.Pair (placeProg placeProg_depth)
open ShorResidueSource (residuePlaced_basis)

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

abbrev quotientWidth (src : Source) := sourceLog src+1
abbrev scaleWidth (src : Source) := sourceLog src+2
abbrev SumBits (src : Source) := Fin (quotientWidth src+scaleWidth src)
abbrev Answer (src : Source) := Fin src.residueWidth
abbrev Data (src : Source) := SumBits src ⊕ Answer src
abbrev Scratch (src : Source) := ShorCRTTruthSelect.Work (quotientWidth src) src.residueWidth
abbrev Wires (src : Source) := Data src ⊕ Scratch src

def sourceTable (src : Source) : ShorCRTTruthSelect.Table (quotientWidth src) src.residueWidth :=
  fun q => ((sourceCorrectionMatrix productRemainderBits.query).output src.tape).read
    (q.1.val*src.residueWidth+q.2.val)

theorem sourceTable_value (src : Source) (positive : 0 < src.modulus.toNat)
    (i : Fin (2^quotientWidth src)) (j : Answer src) :
    sourceTable src (i,j) =
      ShorCorrection.correctionTable (quotientWidth src) src.residueWidth
        (ShorSubtotalReconstruction.product src) src.modulus.toNat (i,j) :=
  sourceCorrectionMatrix_cell productRemainderBits src positive i j

/-- Scale bits are left on their original wires and do not participate
in the selector. -/
def highPort (src : Source) (j : Fin (quotientWidth src)) : SumBits src :=
  ⟨j.val+scaleWidth src,Nat.add_lt_add_right j.isLt _⟩

def ports (src : Source) :
    ShorCRTTruthSelect.Wires (quotientWidth src) src.residueWidth ↪ Wires src where
  toFun
    | .inl (.inl j) => .inl (.inl (highPort src j))
    | .inl (.inr j) => .inl (.inr j)
    | .inr w => .inr w
  inj' := by
    rintro ((a|a)|a) ((b|b)|b) eq <;> simp [highPort] at eq
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (Fin.ext eq)
    · subst b; rfl
    · subst b; rfl

def program (src : Source) : Program (Wires src) :=
  placeProg (ports src) (ShorCRTTruthSelect.program (sourceTable src))

def quotient (src : Source) (x : SumBits src → Bool) : Fin (2^quotientWidth src) :=
  ShorCRTTruthSelect.index (maskCRTHighWord (quotientWidth src) (scaleWidth src) x)

def move (src : Source) (v : Data src → Bool) : Data src → Bool :=
  Sum.elim (v ∘ Sum.inl) (fun j => xor (v (.inr j)) (sourceTable src (quotient src (v ∘ Sum.inl),j)))

theorem move_involutive (src : Source) : Function.Involutive (move src) := by
  intro v
  funext j
  rcases j with j|j
  · rfl
  · let b := sourceTable src (quotient src (v ∘ Sum.inl),j)
    change xor (xor (v (.inr j)) b) b = v (.inr j)
    simp

def state (src : Source) (x : SumBits src → Bool) (z : Answer src → Bool) : Wires src → Bool :=
  zeroExtend (Sum.elim x z)

theorem program_basis (src : Source) (x : SumBits src → Bool) (z : Answer src → Bool) :
    let z' := fun j => xor (z j) (sourceTable src (quotient src x,j))
    run (program src) (basis (state src x z)) = basis (state src x z') := by
  dsimp only
  unfold program
  apply residuePlaced_basis
  · have fit (y : Answer src → Bool) : state src x y ∘ ports src =
        ShorCRTTruthSelect.state (maskCRTHighWord (quotientWidth src) (scaleWidth src) x)
          y (fun _ => false) (fun _ => false) := by
      funext w
      rcases w with (w|w)|((w|w)|(w|w)) <;> rfl
    rw [fit,fit]
    exact ShorCRTTruthSelect.program_basis (sourceTable src) _ z
  · rintro ((j|j)|w) outside
    · rfl
    · exact (outside ⟨.inl (.inr j),rfl⟩).elim
    · rfl

theorem program_clean (src : Source) (ψ : Ket (Data src)) :
    run (program src) (cleanInput (A := Scratch src) ψ) = cleanInput (ψ ∘ move src) := by
  refine of_basis (program src) (move_involutive src).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have make (p : Data src → Bool) : zeroExtend (A := Scratch src) p =
      state src (p ∘ Sum.inl) (p ∘ Sum.inr) := by
    funext j
    rcases j with (j|j)|j <;> rfl
  rw [make,make,program_basis]
  rfl

theorem program_depth (src : Source) :
    depth (program src) ≤ 40*ShorCountingReadout.height (quotientWidth src)+65 := by
  rw [program,placeProg_depth]
  exact ShorCRTTruthSelect.program_depth _

theorem roundedWidth_eq (src : Source) : quotientWidth src+scaleWidth src = roundedWordWidth src := by
  dsimp [quotientWidth,scaleWidth,roundedWordWidth]
  omega

open ShorSubtotalReconstruction

def roundedTotal (src : Source) (x : Fin src.exponentWidth → Bool) : SumBits src → Bool :=
  fun j => (∑ i, rounded src x i).testBit j.val

theorem quotient_roundedTotal (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    (quotient src (roundedTotal src x)).val = (∑ i, rounded src x i)/D src := by
  change (wordValue (maskCRTHighWord _ _ (roundedTotal src x))).toNat = _
  rw [maskCRTHighWord_value]
  congr 1
  have fits : (∑ i, rounded src x i) < 2^(quotientWidth src+scaleWidth src) := by
    rw [roundedWidth_eq]
    exact rounded_sum_bound src a valid x
  let w := BitVec.ofNat (quotientWidth src+scaleWidth src) (∑ i, rounded src x i)
  have same : wordValue (roundedTotal src x) = w := by
    apply (wordEquiv _).injective
    simp only [wordValue,Equiv.apply_symm_apply]
    funext j
    change (∑ i, rounded src x i).testBit j.val = w.getLsbD j.val
    rw [BitVec.getLsbD_ofNat]
    simp [j.isLt]
  rw [same,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]

theorem sourceTable_roundedTotal (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (j : Answer src) :
    sourceTable src (quotient src (roundedTotal src x),j) =
      rows src x (0,Fin.castLE (Nat.le_add_right ..) j) := by
  rw [sourceTable_value src valid.1]
  unfold ShorCorrection.correctionTable
  rw [quotient_roundedTotal src a valid x]
  rfl

end

end DepthReduction.Uniform.ShorCRTCorrectionSelect
