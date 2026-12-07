module

public import DepthReduction.Uniform.ShorTableOutput

/-! # The final CRT correction from a supplied table

The correction depends on the high part of the rounded subtotal. A
row of the read-only table is the word `(-row * M) mod N`. The checked
machine reads one table bit and never stores the wide residue word.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCorrection

open CircuitCode ShorTables ShorTableOutput
open DepthReduction.Exact.CatalyticQFT
open DepthReduction.Exact.ShorModExp
open DepthReduction.Exact.DyadicCatalysis

/-- Row index for the final CRT lookup, using the actual occurrence
weights of the checked threshold reconstruction. -/
def correctionCount (b d : ℕ) (x : Fin (b+d) → Bool) : ℕ :=
  ∑ i : Fin b, 2^i.val * (maskCRTHighWord b d x i).toNat

theorem correctionCount_eq (b d : ℕ) (x : Fin (b+d) → Bool) :
    correctionCount b d x = (wordValue x).toNat/2^d := by
  let v := wordValue (maskCRTHighWord b d x)
  have bits (i : Fin b) : maskCRTHighWord b d x i = v.toNat.testBit i.val :=
    (congrFun ((wordEquiv b).apply_symm_apply (maskCRTHighWord b d x)) i).symm
  unfold correctionCount
  simp only [bits]
  rw [maskBinary_weight _ _ v.isLt]
  exact maskCRTHighWord_value b d x

theorem correctionCount_lt (b d : ℕ) (x : Fin (b+d) → Bool) :
    correctionCount b d x < 2^b := by
  rw [correctionCount_eq, ← maskCRTHighWord_value]
  exact (wordValue _).isLt

/-- The supplied table contains the exact unsigned correction residue
for each possible quotient and output bit. -/
def correctionTable (b n M N : ℕ) (i : Fin (2^b) × Fin n) : Bool :=
  (-(i.1.val : ZMod N)*(M : ZMod N)).val.testBit i.2.val

theorem correctionTable_reduced (b n M N : ℕ) :
    correctionTable b n (M % N) N = correctionTable b n M N := by
  funext i
  simp only [correctionTable,ZMod.natCast_mod]

/-- The row count is a positive power of two. An inverse field of one
reuses the checked wide-word fetch with the row index unchanged. -/
def correctionTape (b n M N : ℕ) : Input :=
  wordTape (2^b) 1 n (correctionTable b n M N) []

theorem correctionTape_length (b n M N : ℕ) :
    (correctionTape b n M N).length = 2^b*n + 2^b + n + 4 := by
  simp [correctionTape, wordTape, armTape, Input.ofList, putNat]
  omega

/-- The exact bit used in the final large-modulus correction. The output
index is packed with the high-word occurrence count in the query position. -/
def correctionBit (b d n M N : ℕ) (x : Fin (b+d) → Bool) (j : Fin n) : Bool :=
  let input := correctionTape b n M N
  (wordBitQuery.eval input (packedPosition input (correctionCount b d x) j.val)).testBit 0

theorem correctionBit_eval (b d n M N : ℕ) (x : Fin (b+d) → Bool) (j : Fin n) :
    correctionBit b d n M N x j =
      (-(((wordValue x).toNat/2^d : ℕ) : ZMod N)*(M : ZMod N)).val.testBit j.val := by
  have fit : correctionCount b d x < ((correctionTape b n M N).length+2)^3 := by
    have h := correctionCount_lt b d x
    have bound : 2^b ≤ (correctionTape b n M N).length+2 := by
      rw [correctionTape_length]
      omega
    exact h.trans_le (bound.trans (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _))
  have same : coefficient (2^b) 1 (correctionCount b d x) = correctionCount b d x := by
    unfold coefficient
    simp [Nat.mod_eq_of_lt (correctionCount_lt b d x)]
  change (wordBitQuery.eval (wordTape (2^b) 1 n (correctionTable b n M N) [])
    (packedPosition (wordTape (2^b) 1 n (correctionTable b n M N) [])
      (correctionCount b d x) j.val)).testBit 0 = _
  rw [wordBitQuery_eval (2^b) 1 n _ (correctionTable b n M N) [] j
    (Nat.two_pow_pos b) fit]
  change (-(coefficient (2^b) 1 (correctionCount b d x) : ZMod N) *
    (M : ZMod N)).val.testBit j.val = _
  rw [same, correctionCount_eq]

/-- The lookup is logarithmic in the supplied tape length. -/
theorem correctionBit_space (b n M N : ℕ) :
    wordBitQuery.workspaceBits (correctionTape b n M N).length ≤
      (wordBitQuery.workWords * 8) * Nat.clog 2 ((correctionTape b n M N).length+2) :=
  wordBitQuery_space _

/-- For the checked choice `b = clog₂(s+1)`, the supplied table has
polynomial size in the number of CRT arms and the correction width. -/
theorem correctionTape_size_crt (s n M N : ℕ) :
    (correctionTape (Nat.clog 2 (s+1)) n M N).length ≤ 2*(s+2)*(n+1)+n+4 := by
  have size : 2^(Nat.clog 2 (s+1)) ≤ 2*(s+2) := by
    by_cases hs : s = 0
    · simp [hs]
    · have mid : 1 < s+1 := by omega
      have pos : 0 < Nat.clog 2 (s+1) := Nat.clog_pos (by decide) mid
      have lt : 2^(Nat.clog 2 (s+1)-1) < s+1 := Nat.pow_pred_clog_lt_self 2 mid
      calc
        2^(Nat.clog 2 (s+1)) = 2^(Nat.clog 2 (s+1)-1)*2 := by
          rw [← pow_succ, show Nat.clog 2 (s+1)-1+1 = Nat.clog 2 (s+1) by omega]
        _ ≤ 2*(s+2) := by omega
  rw [correctionTape_length]
  have b := Nat.mul_le_mul_right (n+1) size
  rw [Nat.mul_add, Nat.mul_one] at b
  omega

/-- Substitute the emitted correction bits into the existing final
weighted sum, with the unsigned arm outputs unchanged. -/
noncomputable def reconstructionFinishFromTable (s b d n w M N : ℕ)
    (x : Fin s × (Fin (b+d) ⊕ Fin n) → Bool) : Fin w → Bool :=
  let rounded := manySumFunction s (b+d) (fun j => x (j.1,.inl j.2))
  let correction (j : Fin n) := correctionBit b d n M N rounded j
  let y := Sum.elim correction (fun j : ManyWords s n => x (j.1,.inr j.2))
  manySumFunction (s+1) w (fun j => ((extendCorrection s n w j).map y).getD false)

theorem reconstructionFinishFromTable_eq (s b d n w M N : ℕ)
    (x : Fin s × (Fin (b+d) ⊕ Fin n) → Bool) :
    reconstructionFinishFromTable s b d n w M N x =
      reconstructionFinish s b d n w M N x := by
  unfold reconstructionFinishFromTable reconstructionFinish
  simp only [correctionBit_eval]

/-- Preparing the emitted correction rows from `M % N` gives the same
weighted-sum inputs as preparing them from the full CRT product. -/
theorem reconstructionFinishFromReducedTable_eq (s b d n w M N : ℕ)
    (x : Fin s × (Fin (b+d) ⊕ Fin n) → Bool) :
    reconstructionFinishFromTable s b d n w (M % N) N x =
      reconstructionFinish s b d n w M N x := by
  rw [← reconstructionFinishFromTable_eq]
  unfold reconstructionFinishFromTable correctionBit correctionTape
  rw [correctionTable_reduced]

end DepthReduction.Uniform.ShorCorrection
