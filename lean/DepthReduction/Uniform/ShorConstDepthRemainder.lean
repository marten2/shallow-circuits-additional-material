module

public import DepthReduction.Uniform.ShorConstDepthSubtotal

/-! # Stage 3: Constant-Depth Uniform Bounded Remainder (`ShorConstDepthRemainder`)

Given a `w = n + c`-bit subtotal `sub` representing `S < (s + 1) * N ≤ 2 ^ w` (with `0 < N ≤ 2 ^ n`),
computes `|sub, y⟩ ↦ |sub, y ⊕ (S % N)⟩` in constant depth `≤ MainUniform.uniformDepthBound`,
polynomial width, and strict `O(log N)` space:
1. Fan out `sub[0..w-1]` to `s + 2` copies (`emitRangeFanout`), load `k * N` (`w + 2` bits,
   `k < s + 2`) via `emitMaskX` with `sourceEndpointBit`, and run `s + 2` parallel copies of
   `emitSubtractor (w + 2)` to obtain `lt[k] = decide (S < k * N)` on sign bit `w + 1`.
2. Copy and negate `lt[k]` (`k < s + 1`), then run `emitToffoliBank` to compute the one-hot
   interval flags `flag[k] = (!lt[k]) && lt[k + 1] = decide (k * N ≤ S ∧ S < (k + 1) * N)`.
3. Fan out `flag[k]` to `n` copies, masked-CNOT with `sourceRemainderBit` (`-(k * N) mod 2^n`),
   and parity-XOR across `k < s + 1` via `replicateCircuit n (emitParityFanin (s + 2) 0 1 (s + 1))`
   to form the `n`-bit correction `corr = -(k* * N) mod 2^n`.
4. Run ONE `emitAdder n` on `(sub[0..n-1], corr[0..n-1])` directly into logical output `y[0..n-1]`.
5. Uncompute Steps 3, 2, 1 in reverse order and compress with `MainUniform.compileStep`. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorConstDepth

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ArithmeticUniform
open ShorUniform ShorCRTBankRank ShorManySum ShorSubtotalReconstruction
open ShorParityEmit (serialGen)
open Exact.ShorModExp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Endpoint/Remainder Bounds and Logical Stage-3 Word Map -/

theorem subtotalWidth_add_two_le_padded (src : Source) :
    subtotalWordWidth src + 2 ≤ src.paddedWidth := by
  have hlen := src.tape_length
  have hs : sourceArms src ≤ src.crtBound + 1 := oddBankSize_bound _
  have hlog : sourceLog src ≤ sourceArms src :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src))
  unfold subtotalWordWidth Source.paddedWidth
  unfold Source.crtBound at hs
  omega

/-- Endpoint bit `(k * N).testBit u` read via `ShorUniform.sourceEndpointBit`. -/
def endpointBitFn (src : Source) (k u : ℕ) : Bool :=
  (sourceEndpointBit.eval src.tape (k * (src.paddedWidth + 1) + u)).testBit 0

/-- Remainder correction bit `(-(k * N) mod 2^n).testBit j` read via `ShorUniform.sourceRemainderBit`. -/
def remainderBitFn (src : Source) (k j : ℕ) : Bool :=
  (sourceRemainderBit.eval src.tape (k * (src.paddedWidth + 1) + j)).testBit 0

/-- Sign-bit comparison `lt[k]` produced by `(w + 2)`-bit subtraction of `sub` and `endpoint[k]`. -/
def remLtBit (src : Source) (sub : Fin (subtotalWordWidth src) → Bool) (k : ℕ) : Bool :=
  let w := subtotalWordWidth src
  let sVal := wordVal sub
  let eVal := wordVal (fun u : Fin (w + 2) => endpointBitFn src k u.val)
  (((sVal : ZMod (2 ^ (w + 2))) - (eVal : ZMod (2 ^ (w + 2)))).val).testBit (w + 1)

/-- Interval flag `flag[k] = (!lt[k]) && lt[k + 1]`. -/
def remFlagBit (src : Source) (sub : Fin (subtotalWordWidth src) → Bool) (k : ℕ) : Bool :=
  (!remLtBit src sub k) && remLtBit src sub (k + 1)

/-- Parity-accumulated `n`-bit correction word `corr[j] = ⨁_{k < s + 1} (flag[k] && remBit(k, j))`. -/
def remCorrWord (src : Source) (sub : Fin (subtotalWordWidth src) → Bool) :
    Fin src.residueWidth → Bool :=
  fun j =>
    (List.finRange (sourceArms src + 1)).foldl
      (fun acc k => xor acc (remFlagBit src sub k.val && remainderBitFn src k.val j.val)) false

/-- Exact logical XOR action of Stage 3 on `Fin (w + n)`:
preserves `sub : Fin w` and XORs `(wordVal (sub[0..n-1]) + wordVal (remCorrWord src sub)).testBit j`
into output wire `w + j`. -/
def boundedRemainderWord (src : Source)
    (x : Fin (subtotalWordWidth src + src.residueWidth) → Bool) :
    Fin (subtotalWordWidth src + src.residueWidth) → Bool :=
  fun q =>
    let w := subtotalWordWidth src
    let n := src.residueWidth
    if h : w ≤ q.val then
      let sub : Fin w → Bool := fun j => x ⟨j.val, by omega⟩
      let subLow : Fin n → Bool := fun j => x ⟨j.val, by dsimp only [w, subtotalWordWidth]; omega⟩
      xor (x q) ((wordVal subLow + wordVal (remCorrWord src sub)).testBit (q.val - w))
    else x q

theorem boundedRemainderWord_involutive (src : Source) :
    Function.Involutive (boundedRemainderWord src) := by
  intro x; funext q
  let w := subtotalWordWidth src
  let n := src.residueWidth
  by_cases hq : w ≤ q.val
  · have hsub : (fun j : Fin w => boundedRemainderWord src x ⟨j.val, by omega⟩) =
        (fun j : Fin w => x ⟨j.val, by omega⟩) := by
      funext j; dsimp only [boundedRemainderWord]; rw [dite_eq_right (by omega)]
    have hlow : (fun j : Fin n => boundedRemainderWord src x ⟨j.val, by dsimp only [w, subtotalWordWidth]; omega⟩) =
        (fun j : Fin n => x ⟨j.val, by dsimp only [w, subtotalWordWidth]; omega⟩) := by
      funext j; dsimp only [boundedRemainderWord]; rw [dite_eq_right (by dsimp only [w, subtotalWordWidth]; omega)]
    have hstep (y : Fin (w + n) → Bool) :
        boundedRemainderWord src y q =
          xor (y q) ((wordVal (fun j : Fin n => y ⟨j.val, by dsimp only [w, subtotalWordWidth]; omega⟩) +
            wordVal (remCorrWord src (fun j : Fin w => y ⟨j.val, by omega⟩))).testBit (q.val - w)) := by
      unfold boundedRemainderWord; rw [dite_eq_left hq]
    rw [hstep, hsub, hlow, hstep, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · unfold boundedRemainderWord; rw [dite_eq_right hq, dite_eq_right hq]

/-! ## Section 2: Constant-Depth Uniform Stage-3 Emitter -/

private def rem_s1Q : Query := addQ srcArmsQ (smallQuery 1)
private def rem_s2Q : Query := addQ srcArmsQ (smallQuery 2)
private def rem_w1Q : Query := addQ srcSubtotalWidthQ (smallQuery 1)
private def rem_w2Q : Query := addQ srcSubtotalWidthQ (smallQuery 2)
private def rem_pad1Q : Query := addQ srcPaddedWidthQ (smallQuery 1)
private noncomputable def rem_subW2 : Transducer := emitSubtractor rem_w2Q
private def rem_parS1 : Transducer := emitParityFanin rem_s2Q (smallQuery 0) (smallQuery 1) rem_s1Q
private noncomputable def rem_addN : Transducer := emitAdder srcResWidthQ
private noncomputable def rem_W_sub_Q : Query := constQ (declaredCircuitWidth rem_subW2)
private noncomputable def rem_W_add_Q : Query := constQ (declaredCircuitWidth rem_addN)
private def rem_subData_Q : Query := mulQ (smallQuery 3) rem_w2Q
private noncomputable def rem_subScr_Q : Query := subQ rem_W_sub_Q rem_subData_Q
private def rem_addData_Q : Query := mulQ (smallQuery 3) srcResWidthQ
private noncomputable def rem_addScr_Q : Query := subQ rem_W_add_Q rem_addData_Q
private def rem_dataW_Q : Query := addQ srcSubtotalWidthQ srcResWidthQ
private def rem_subCopyBase_Q : Query := rem_dataW_Q
private def rem_zeroPadBase_Q : Query := addQ rem_subCopyBase_Q (mulQ srcSubtotalWidthQ rem_s2Q)
private def rem_endBase_Q : Query := addQ rem_zeroPadBase_Q (mulQ rem_s2Q (smallQuery 2))
private def rem_diffBase_Q : Query := addQ rem_endBase_Q (mulQ rem_s2Q rem_w2Q)
private def rem_subScrBase_Q : Query := addQ rem_diffBase_Q (mulQ rem_s2Q rem_w2Q)
private noncomputable def rem_ltCopyBase_Q : Query := addQ rem_subScrBase_Q (mulQ rem_s2Q rem_subScr_Q)
private noncomputable def rem_flagBase_Q : Query := addQ rem_ltCopyBase_Q rem_s1Q
private noncomputable def rem_flagCopyBase_Q : Query := addQ rem_flagBase_Q rem_s1Q
private noncomputable def rem_maskedRemBase_Q : Query := addQ rem_flagCopyBase_Q (mulQ rem_s1Q srcResWidthQ)
private noncomputable def rem_corrBase_Q : Query := addQ rem_maskedRemBase_Q (mulQ srcResWidthQ rem_s1Q)
private noncomputable def rem_addScrBase_Q : Query := addQ rem_corrBase_Q srcResWidthQ
private noncomputable def rem_W_raw_Q : Query := addQ rem_addScrBase_Q rem_addScr_Q
private def rem_twoW2_Q : Query := mulQ (smallQuery 2) rem_w2Q
private def rem_totalRem_Q : Query := mulQ rem_s1Q srcResWidthQ
private def rem_twoN_Q : Query := mulQ (smallQuery 2) srcResWidthQ

private noncomputable def rem_tFanSub : Transducer :=
  emitRangeFanout rem_W_raw_Q srcSubtotalWidthQ id
    (fun j => addQ rem_subCopyBase_Q (mulQ j rem_s2Q)) (fun _ => rem_s2Q)

private def rem_endMaskQ (q : Query) : Query :=
  chooseLtQ q rem_endBase_Q (smallQuery 0)
    (chooseLtQ q rem_diffBase_Q
      (let rel := subQ q rem_endBase_Q
       let k := divQ rel rem_w2Q
       let u := modQ rel rem_w2Q
       bit0Q (.reindex sourceEndpointBit (addQ (mulQ k rem_pad1Q) u)))
      (smallQuery 0))

private noncomputable def rem_tLoadEnd : Transducer :=
  emitMaskX rem_W_raw_Q rem_endMaskQ

private noncomputable def rem_subPort (k u : Query) : Query :=
  chooseLtQ u srcSubtotalWidthQ
    (addQ rem_subCopyBase_Q (addQ (mulQ u rem_s2Q) k))
    (chooseLtQ u rem_w2Q
      (addQ rem_zeroPadBase_Q (addQ (mulQ k (smallQuery 2)) (subQ u srcSubtotalWidthQ)))
      (chooseLtQ u rem_twoW2_Q
        (addQ rem_endBase_Q (addQ (mulQ k rem_w2Q) (subQ u rem_w2Q)))
        (chooseLtQ u rem_subData_Q
          (addQ rem_diffBase_Q (addQ (mulQ k rem_w2Q) (subQ u rem_twoW2_Q)))
          (addQ rem_subScrBase_Q (addQ (mulQ k rem_subScr_Q) (subQ u rem_subData_Q))))))

private noncomputable def rem_tSubBank : Transducer :=
  replicateCircuit rem_s2Q rem_subW2 rem_W_raw_Q rem_subPort

private noncomputable def rem_tCopyLt : Transducer :=
  emitCNOTClock rem_W_raw_Q rem_s1Q
    (fun k => addQ rem_diffBase_Q (addQ (mulQ k rem_w2Q) rem_w1Q))
    (fun k => addQ rem_ltCopyBase_Q k)
    (fun _ => smallQuery 1)

private noncomputable def rem_flipLtMaskQ (q : Query) : Query :=
  chooseLtQ q rem_ltCopyBase_Q (smallQuery 0)
    (chooseLtQ q rem_flagBase_Q (smallQuery 1) (smallQuery 0))

private noncomputable def rem_tFlipLt : Transducer :=
  emitMaskX rem_W_raw_Q rem_flipLtMaskQ

private noncomputable def rem_tToff : Transducer :=
  emitToffoliBank rem_W_raw_Q rem_s1Q
    (fun k => addQ rem_ltCopyBase_Q k)
    (fun k => addQ rem_diffBase_Q (addQ (mulQ (addQ k (smallQuery 1)) rem_w2Q) rem_w1Q))
    (fun k => addQ rem_flagBase_Q k)

private noncomputable def rem_tFanFlag : Transducer :=
  emitRangeFanout rem_W_raw_Q rem_s1Q
    (fun k => addQ rem_flagBase_Q k)
    (fun k => addQ rem_flagCopyBase_Q (mulQ k srcResWidthQ))
    (fun _ => srcResWidthQ)

private noncomputable def rem_tMaskRem : Transducer :=
  emitCNOTClock rem_W_raw_Q rem_totalRem_Q
    (fun g => addQ rem_flagCopyBase_Q g)
    (fun g =>
      let k := divQ g srcResWidthQ
      let j := modQ g srcResWidthQ
      addQ rem_maskedRemBase_Q (addQ (mulQ j rem_s1Q) k))
    (fun g =>
      let k := divQ g srcResWidthQ
      let j := modQ g srcResWidthQ
      bit0Q (.reindex sourceRemainderBit (addQ (mulQ k rem_pad1Q) j)))

private noncomputable def rem_parPort (j u : Query) : Query :=
  chooseEqQ u (smallQuery 0)
    (addQ rem_corrBase_Q j)
    (addQ rem_maskedRemBase_Q (addQ (mulQ j rem_s1Q) (subQ u (smallQuery 1))))

private noncomputable def rem_tParCorr : Transducer :=
  replicateCircuit srcResWidthQ rem_parS1 rem_W_raw_Q rem_parPort

private noncomputable def rem_addPort (u : Query) : Query :=
  chooseLtQ u srcResWidthQ u
    (chooseLtQ u rem_twoN_Q
      (addQ rem_corrBase_Q (subQ u srcResWidthQ))
      (chooseLtQ u rem_addData_Q
        (addQ srcSubtotalWidthQ (subQ u rem_twoN_Q))
        (chooseLtQ u rem_W_add_Q (addQ rem_addScrBase_Q (subQ u rem_addData_Q)) (smallQuery 0))))

private noncomputable def rem_tAddOut : Transducer :=
  routeCircuit rem_addN rem_W_raw_Q rem_addPort

private noncomputable def rem_raw : Transducer :=
  serialGen rem_tFanSub <|
  serialGen rem_tLoadEnd <|
  serialGen rem_tSubBank <|
  serialGen rem_tCopyLt <|
  serialGen rem_tFlipLt <|
  serialGen rem_tToff <|
  serialGen rem_tFanFlag <|
  serialGen rem_tMaskRem <|
  serialGen rem_tParCorr <|
  serialGen rem_tAddOut <|
  serialGen rem_tParCorr <|
  serialGen rem_tMaskRem <|
  serialGen rem_tFanFlag <|
  serialGen rem_tToff <|
  serialGen rem_tFlipLt <|
  serialGen rem_tCopyLt <|
  serialGen rem_tSubBank <|
  serialGen rem_tLoadEnd rem_tFanSub

/-- Constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width, strict-logspace
emitter for Stage 3 (bounded remainder modulo `N`). -/
@[no_expose] noncomputable def emitBoundedRemainder : Transducer :=
  MainUniform.compileStep.comp rem_raw

/-! ## Section 3: Exact Circuit Semantics of `emitBoundedRemainder` -/

private theorem pos_right_mul {a b c : ℕ} (h : c < a * b) : 0 < b := by
  by_contra hb
  have hb0 : b = 0 := by omega
  rw [hb0, Nat.mul_zero] at h; omega

private abbrev remDataW (src : Source) : ℕ := subtotalWordWidth src + src.residueWidth
private abbrev remSubCopyBase (src : Source) : ℕ := remDataW src
private abbrev remZeroPadBase (src : Source) : ℕ := remSubCopyBase src + subtotalWordWidth src * (sourceArms src + 2)
private abbrev remEndBase (src : Source) : ℕ := remZeroPadBase src + (sourceArms src + 2) * 2
private abbrev remDiffBase (src : Source) : ℕ := remEndBase src + (sourceArms src + 2) * (subtotalWordWidth src + 2)
private abbrev remSubScrBase (src : Source) : ℕ := remDiffBase src + (sourceArms src + 2) * (subtotalWordWidth src + 2)
private abbrev remLtCopyBase (src : Source) (W_sub : ℕ) : ℕ :=
  remSubScrBase src + (sourceArms src + 2) * (W_sub - 3 * (subtotalWordWidth src + 2))
private abbrev remFlagBase (src : Source) (W_sub : ℕ) : ℕ := remLtCopyBase src W_sub + (sourceArms src + 1)
private abbrev remFlagCopyBase (src : Source) (W_sub : ℕ) : ℕ := remFlagBase src W_sub + (sourceArms src + 1)
private abbrev remMaskedRemBase (src : Source) (W_sub : ℕ) : ℕ :=
  remFlagCopyBase src W_sub + (sourceArms src + 1) * src.residueWidth
private abbrev remCorrBase (src : Source) (W_sub : ℕ) : ℕ :=
  remMaskedRemBase src W_sub + src.residueWidth * (sourceArms src + 1)
private abbrev remAddScrBase (src : Source) (W_sub : ℕ) : ℕ := remCorrBase src W_sub + src.residueWidth

/-- Pure forward algebraic trace of Stage 3 on clean scratch, parameterized by opaque
`eSub`/`ePar`/`eAdd` and `f1..f10`. -/
private theorem rem_forward_trace (src : Source)
    (W_sub W_add W_raw : ℕ)
    (fitsSub : 3 * (subtotalWordWidth src + 2) ≤ W_sub)
    (fitsAdd : 3 * src.residueWidth ≤ W_add)
    (fitsRaw : remDataW src ≤ W_raw)
    (hW_raw : W_raw = remAddScrBase src W_sub + (W_add - 3 * src.residueWidth))
    (eSub : Fin (sourceArms src + 2) → Fin W_sub ↪ Fin W_raw)
    (heSub_disj : ∀ k₁ k₂ : Fin (sourceArms src + 2), k₁ ≠ k₂ → ∀ a b, eSub k₁ a ≠ eSub k₂ b)
    (eAdd : Fin W_add ↪ Fin W_raw)
    (heSub_val : ∀ (k : Fin (sourceArms src + 2)) (u : Fin W_sub),
      let w := subtotalWordWidth src; let w2 := w + 2; let s2 := sourceArms src + 2
      let subData := 3 * w2; let subScr := W_sub - subData
      (eSub k u).val =
        if u.val < w then remSubCopyBase src + u.val * s2 + k.val
        else if u.val < w2 then remZeroPadBase src + k.val * 2 + (u.val - w)
        else if u.val < 2 * w2 then remEndBase src + k.val * w2 + (u.val - w2)
        else if u.val < subData then remDiffBase src + k.val * w2 + (u.val - 2 * w2)
        else remSubScrBase src + k.val * subScr + (u.val - subData))
    (heAdd_val : ∀ u : Fin W_add,
      let n := src.residueWidth; let w := subtotalWordWidth src; let addData := 3 * n
      (eAdd u).val =
        if u.val < n then u.val
        else if u.val < 2 * n then remCorrBase src W_sub + (u.val - n)
        else if u.val < addData then w + (u.val - 2 * n)
        else remAddScrBase src W_sub + (u.val - addData))
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : (Fin W_raw → Bool) → Fin W_raw → Bool)
    (hf3_def : f3 = repPlacedWord fitsSub eSub (subtractorWord (subtotalWordWidth src + 2)))
    (hf10_def : f10 = placedInvolutive fitsAdd eAdd (adderWord src.residueWidth))
    (hf1_out : ∀ x q, ¬ (remSubCopyBase src ≤ q.val ∧ q.val < remZeroPadBase src) → f1 x q = x q)
    (hf2_out : ∀ x q, ¬ (remEndBase src ≤ q.val ∧ q.val < remDiffBase src) → f2 x q = x q)
    (hf3_out : ∀ x q, ¬ (remDiffBase src ≤ q.val ∧ q.val < remSubScrBase src) → f3 x q = x q)
    (hf4_out : ∀ x q, ¬ (remLtCopyBase src W_sub ≤ q.val ∧ q.val < remFlagBase src W_sub) → f4 x q = x q)
    (hf5_out : ∀ x q, ¬ (remLtCopyBase src W_sub ≤ q.val ∧ q.val < remFlagBase src W_sub) → f5 x q = x q)
    (hf6_out : ∀ x q, ¬ (remFlagBase src W_sub ≤ q.val ∧ q.val < remFlagCopyBase src W_sub) → f6 x q = x q)
    (hf7_out : ∀ x q, ¬ (remFlagCopyBase src W_sub ≤ q.val ∧ q.val < remMaskedRemBase src W_sub) → f7 x q = x q)
    (hf8_out : ∀ x q, ¬ (remMaskedRemBase src W_sub ≤ q.val ∧ q.val < remCorrBase src W_sub) → f8 x q = x q)
    (hf9_out : ∀ x q, ¬ (remCorrBase src W_sub ≤ q.val ∧ q.val < remAddScrBase src W_sub) → f9 x q = x q)
    (hf1_at : ∀ (x : Fin W_raw → Bool) (j : Fin (subtotalWordWidth src)) (k : Fin (sourceArms src + 2))
      (h1 : remSubCopyBase src + j.val * (sourceArms src + 2) + k.val < W_raw) (h2 : j.val < W_raw),
      f1 x ⟨remSubCopyBase src + j.val * (sourceArms src + 2) + k.val, h1⟩ =
        xor (x ⟨remSubCopyBase src + j.val * (sourceArms src + 2) + k.val, h1⟩) (x ⟨j.val, h2⟩))
    (hf2_at : ∀ (x : Fin W_raw → Bool) (k : Fin (sourceArms src + 2)) (u : Fin (subtotalWordWidth src + 2))
      (h1 : remEndBase src + k.val * (subtotalWordWidth src + 2) + u.val < W_raw),
      f2 x ⟨remEndBase src + k.val * (subtotalWordWidth src + 2) + u.val, h1⟩ =
        xor (x ⟨remEndBase src + k.val * (subtotalWordWidth src + 2) + u.val, h1⟩) (endpointBitFn src k.val u.val))
    (hf4_at : ∀ (x : Fin W_raw → Bool) (k : Fin (sourceArms src + 1))
      (h1 : remLtCopyBase src W_sub + k.val < W_raw)
      (h2 : remDiffBase src + k.val * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1) < W_raw),
      f4 x ⟨remLtCopyBase src W_sub + k.val, h1⟩ =
        xor (x ⟨remLtCopyBase src W_sub + k.val, h1⟩)
          (x ⟨remDiffBase src + k.val * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1), h2⟩))
    (hf5_at : ∀ (x : Fin W_raw → Bool) (k : Fin (sourceArms src + 1))
      (h1 : remLtCopyBase src W_sub + k.val < W_raw),
      f5 x ⟨remLtCopyBase src W_sub + k.val, h1⟩ = !(x ⟨remLtCopyBase src W_sub + k.val, h1⟩))
    (hf6_at : ∀ (x : Fin W_raw → Bool) (k : Fin (sourceArms src + 1))
      (h1 : remFlagBase src W_sub + k.val < W_raw)
      (h2 : remLtCopyBase src W_sub + k.val < W_raw)
      (h3 : remDiffBase src + (k.val + 1) * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1) < W_raw),
      f6 x ⟨remFlagBase src W_sub + k.val, h1⟩ =
        xor (x ⟨remFlagBase src W_sub + k.val, h1⟩)
          (x ⟨remLtCopyBase src W_sub + k.val, h2⟩ &&
           x ⟨remDiffBase src + (k.val + 1) * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1), h3⟩))
    (hf7_at : ∀ (x : Fin W_raw → Bool) (k : Fin (sourceArms src + 1)) (j : Fin src.residueWidth)
      (h1 : remFlagCopyBase src W_sub + k.val * src.residueWidth + j.val < W_raw)
      (h2 : remFlagBase src W_sub + k.val < W_raw),
      f7 x ⟨remFlagCopyBase src W_sub + k.val * src.residueWidth + j.val, h1⟩ =
        xor (x ⟨remFlagCopyBase src W_sub + k.val * src.residueWidth + j.val, h1⟩)
          (x ⟨remFlagBase src W_sub + k.val, h2⟩))
    (hf8_at : ∀ (x : Fin W_raw → Bool) (j : Fin src.residueWidth) (k : Fin (sourceArms src + 1))
      (h1 : remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + k.val < W_raw)
      (h2 : remFlagCopyBase src W_sub + k.val * src.residueWidth + j.val < W_raw),
      f8 x ⟨remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + k.val, h1⟩ =
        xor (x ⟨remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + k.val, h1⟩)
          (if remainderBitFn src k.val j.val then
            x ⟨remFlagCopyBase src W_sub + k.val * src.residueWidth + j.val, h2⟩
           else false))
    (hf9_at : ∀ (x : Fin W_raw → Bool) (j : Fin src.residueWidth)
      (h1 : remCorrBase src W_sub + j.val < W_raw)
      (h2 : ∀ k : Fin (sourceArms src + 1), remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + k.val < W_raw),
      f9 x ⟨remCorrBase src W_sub + j.val, h1⟩ =
        xor (x ⟨remCorrBase src W_sub + j.val, h1⟩)
          ((List.finRange (sourceArms src + 1)).foldl (fun acc (k : Fin (sourceArms src + 1)) =>
            xor acc (x ⟨remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + k.val, h2 k⟩)) false))
    (x : Fin W_raw → Bool)
    (hxc : ∀ q : Fin W_raw, remDataW src ≤ q.val → x q = false)
    (outIdx : Fin (remDataW src))
    (hout_ge : subtotalWordWidth src ≤ outIdx.val) :
    f10 ((f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3 ∘ f2 ∘ f1) x) ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
      boundedRemainderWord src (x ∘ writePrefixLayout (remDataW src) W_raw fitsRaw ∘ Sum.inl) outIdx := by
  let s := sourceArms src
  let s1 := s + 1
  let s2 := s + 2
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let w1 := w + 1
  let w2 := w + 2
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  let subData := 3 * w2
  let subScr := W_sub - subData
  let addData := 3 * n
  let addScr := W_add - addData
  let dataW := w + n
  let subCopyBase := dataW
  let zeroPadBase := subCopyBase + w * s2
  let endBase := zeroPadBase + s2 * 2
  let diffBase := endBase + s2 * w2
  let subScrBase := diffBase + s2 * w2
  let ltCopyBase := subScrBase + s2 * subScr
  let flagBase := ltCopyBase + s1
  let flagCopyBase := flagBase + s1
  let maskedRemBase := flagCopyBase + s1 * n
  let corrBase := maskedRemBase + n * s1
  let addScrBase := corrBase + n
  change W_raw = addScrBase + addScr at hW_raw
  change subData ≤ W_sub at fitsSub
  change addData ≤ W_add at fitsAdd
  change dataW ≤ W_raw at fitsRaw
  change w ≤ outIdx.val at hout_ge
  have hout_lt : outIdx.val < dataW := outIdx.isLt
  change ∀ q : Fin W_raw, dataW ≤ q.val → x q = false at hxc
  change ∀ (k : Fin s2) (u : Fin W_sub), (eSub k u).val =
    if u.val < w then subCopyBase + u.val * s2 + k.val
    else if u.val < w2 then zeroPadBase + k.val * 2 + (u.val - w)
    else if u.val < 2 * w2 then endBase + k.val * w2 + (u.val - w2)
    else if u.val < subData then diffBase + k.val * w2 + (u.val - 2 * w2)
    else subScrBase + k.val * subScr + (u.val - subData) at heSub_val
  change ∀ u : Fin W_add, (eAdd u).val =
    if u.val < n then u.val
    else if u.val < 2 * n then corrBase + (u.val - n)
    else if u.val < addData then w + (u.val - 2 * n)
    else addScrBase + (u.val - addData) at heAdd_val
  change ∀ x q, ¬ (subCopyBase ≤ q.val ∧ q.val < zeroPadBase) → f1 x q = x q at hf1_out
  change ∀ x q, ¬ (endBase ≤ q.val ∧ q.val < diffBase) → f2 x q = x q at hf2_out
  change ∀ x q, ¬ (diffBase ≤ q.val ∧ q.val < subScrBase) → f3 x q = x q at hf3_out
  change ∀ x q, ¬ (ltCopyBase ≤ q.val ∧ q.val < flagBase) → f4 x q = x q at hf4_out
  change ∀ x q, ¬ (ltCopyBase ≤ q.val ∧ q.val < flagBase) → f5 x q = x q at hf5_out
  change ∀ x q, ¬ (flagBase ≤ q.val ∧ q.val < flagCopyBase) → f6 x q = x q at hf6_out
  change ∀ x q, ¬ (flagCopyBase ≤ q.val ∧ q.val < maskedRemBase) → f7 x q = x q at hf7_out
  change ∀ x q, ¬ (maskedRemBase ≤ q.val ∧ q.val < corrBase) → f8 x q = x q at hf8_out
  change ∀ x q, ¬ (corrBase ≤ q.val ∧ q.val < addScrBase) → f9 x q = x q at hf9_out
  let z1 := f1 x
  let z2 := f2 z1
  let z3 := f3 z2
  let z4 := f4 z3
  let z5 := f5 z4
  let z6 := f6 z5
  let z7 := f7 z6
  let z8 := f8 z7
  let z9 := f9 z8
  dsimp only [Function.comp_apply]
  change f10 z9 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
    boundedRemainderWord src (x ∘ writePrefixLayout dataW W_raw fitsRaw ∘ Sum.inl) outIdx
  let subIn : Fin w → Bool := fun j => x ⟨j.val, by omega⟩
  have hz1_copy (j : Fin w) (k : Fin s2) :
      z1 ⟨subCopyBase + j.val * s2 + k.val, by
        have h1 := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ = subIn j := by
    have h1 := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h1
    dsimp only [z1]
    rw [hf1_at x j k (by change subCopyBase + j.val * s2 + k.val < W_raw; have := k.isLt; omega) (by have := j.isLt; omega),
      hxc _ (by change dataW ≤ subCopyBase + j.val * s2 + k.val; omega), Bool.false_xor]
  have hz2_end (k : Fin s2) (u : Fin w2) :
      z2 ⟨endBase + k.val * w2 + u.val, by
        have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1; have := u.isLt; omega⟩ =
        endpointBitFn src k.val u.val := by
    have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1
    dsimp only [z2]
    rw [hf2_at z1 k u (by change endBase + k.val * w2 + u.val < W_raw; have := u.isLt; omega)]
    have h0 : z1 ⟨endBase + k.val * w2 + u.val, by have := u.isLt; omega⟩ = false := by
      dsimp only [z1]; rw [hf1_out x _ (by dsimp only; omega)]; exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
  have hz3_lt (k : Fin s2) :
      z3 ⟨diffBase + k.val * w2 + w1, by
        have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1; omega⟩ =
        remLtBit src subIn k.val := by
    have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1
    have he : eSub k ⟨2 * w2 + w1, by omega⟩ = ⟨diffBase + k.val * w2 + w1, by omega⟩ := by
      apply Fin.ext; rw [heSub_val]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [z3]; rw [hf3_def]; conv_lhs => rw [← he]
    rw [repPlacedWord_at_data fitsSub eSub heSub_disj _ z2 k ⟨2 * w2 + w1, by omega⟩]
    dsimp only [subtractorWord]; rw [ite_eq_left (by change 2 * w2 ≤ 2 * w2 + w1; omega), he]
    have h0 : z2 ⟨diffBase + k.val * w2 + w1, by omega⟩ = false := by
      dsimp only [z2, z1]; rw [hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor, show 2 * w2 + w1 - 2 * w2 = w1 by omega]
    have hA : wordVal (wordA (fun u : Fin subData => z2 (eSub k ⟨u.val, u.isLt.trans_le fitsSub⟩))) = wordVal subIn := by
      have hfn : wordA (fun u : Fin subData => z2 (eSub k ⟨u.val, u.isLt.trans_le fitsSub⟩)) =
          (fun u : Fin w2 => (wordVal subIn).testBit u.val) := by
        funext u; dsimp only [wordA]
        by_cases hu : u.val < w
        · have h2 := Nat.mul_le_mul_right s2 hu; rw [Nat.succ_mul] at h2
          have heu : eSub k ⟨u.val, by have := u.isLt; omega⟩ = ⟨subCopyBase + u.val * s2 + k.val, by omega⟩ := by
            apply Fin.ext; rw [heSub_val]; dsimp only; rw [ite_eq_left hu]
          rw [heu]; dsimp only [z2]; rw [hf2_out _ _ (by dsimp only; omega), hz1_copy ⟨u.val, hu⟩ k]
          exact (wordVal_testBit subIn ⟨u.val, hu⟩).symm
        · have h2 := Nat.mul_le_mul_right 2 k.isLt; rw [Nat.succ_mul] at h2
          have heu : eSub k ⟨u.val, by have := u.isLt; omega⟩ = ⟨zeroPadBase + k.val * 2 + (u.val - w), by have := u.isLt; omega⟩ := by
            apply Fin.ext; rw [heSub_val]; dsimp only; rw [ite_eq_right hu, ite_eq_left u.isLt]
          rw [heu]; dsimp only [z2, z1]
          rw [hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega), hxc _ (by dsimp only; omega)]
          exact (Nat.testBit_lt_two_pow ((wordVal_lt subIn).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hu)))).symm
      rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt ((wordVal_lt subIn).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hB : wordVal (wordB (fun u : Fin subData => z2 (eSub k ⟨u.val, u.isLt.trans_le fitsSub⟩))) =
        wordVal (fun u : Fin w2 => endpointBitFn src k.val u.val) := by
      apply congrArg wordVal; funext u; dsimp only [wordB]
      have heu : eSub k ⟨w2 + u.val, by have := u.isLt; omega⟩ = ⟨endBase + k.val * w2 + u.val, by have := u.isLt; omega⟩ := by
        apply Fin.ext; rw [heSub_val]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by have := u.isLt; omega)]; omega
      rw [heu, hz2_end k u]
    dsimp only [remLtBit]; rw [hA, hB]
  have hz5_ltc (k : Fin s1) : z5 ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ = !remLtBit src subIn k.val := by
    have h1 := Nat.mul_le_mul_right w2 (show k.val < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1
    dsimp only [z5]
    rw [hf5_at z4 k (by change ltCopyBase + k.val < W_raw; have := k.isLt; omega)]
    apply congrArg Bool.not
    dsimp only [z4]
    rw [hf4_at z3 k (by change ltCopyBase + k.val < W_raw; have := k.isLt; omega)
      (by change diffBase + k.val * w2 + w1 < W_raw; omega)]
    have h0 : z3 ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ = false := by
      dsimp only [z3, z2, z1]
      rw [hf3_out _ _ (by dsimp only; omega), hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    exact hz3_lt ⟨k.val, by have := k.isLt; dsimp only [s1, s2] at *; omega⟩
  have hz6_flag (k : Fin s1) : z6 ⟨flagBase + k.val, by have := k.isLt; omega⟩ = remFlagBit src subIn k.val := by
    have h1 := Nat.mul_le_mul_right w2 (show k.val + 1 < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1
    dsimp only [z6]
    rw [hf6_at z5 k (by change flagBase + k.val < W_raw; have := k.isLt; omega)
      (by change ltCopyBase + k.val < W_raw; have := k.isLt; omega)
      (by change diffBase + (k.val + 1) * w2 + w1 < W_raw; omega)]
    have h0 : z5 ⟨flagBase + k.val, by have := k.isLt; omega⟩ = false := by
      dsimp only [z5, z4, z3, z2, z1]
      rw [hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega), hf3_out _ _ (by dsimp only; omega),
        hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor, hz5_ltc k]
    have hlt_next : z5 ⟨diffBase + (k.val + 1) * w2 + w1, by omega⟩ = remLtBit src subIn (k.val + 1) := by
      dsimp only [z5, z4]
      rw [hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega)]
      exact hz3_lt ⟨k.val + 1, by have := k.isLt; dsimp only [s1, s2] at *; omega⟩
    rw [hlt_next]; rfl
  have hz8_mrem (j : Fin n) (k : Fin s1) :
      z8 ⟨maskedRemBase + j.val * s1 + k.val, by
        have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ =
        (remFlagBit src subIn k.val && remainderBitFn src k.val j.val) := by
    have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h2
    dsimp only [z8]
    rw [hf8_at z7 j k (by change maskedRemBase + j.val * s1 + k.val < W_raw; have := k.isLt; omega)
      (by change flagCopyBase + k.val * n + j.val < W_raw; have := j.isLt; omega)]
    have h0 : z7 ⟨maskedRemBase + j.val * s1 + k.val, by have := k.isLt; omega⟩ = false := by
      dsimp only [z7, z6, z5, z4, z3, z2, z1]
      rw [hf7_out _ _ (by dsimp only; omega), hf6_out _ _ (by dsimp only; omega), hf5_out _ _ (by dsimp only; omega),
        hf4_out _ _ (by dsimp only; omega), hf3_out _ _ (by dsimp only; omega), hf2_out _ _ (by dsimp only; omega),
        hf1_out _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    have hfc : z7 ⟨flagCopyBase + k.val * n + j.val, by have := j.isLt; omega⟩ = remFlagBit src subIn k.val := by
      dsimp only [z7]
      rw [hf7_at z6 k j (by change flagCopyBase + k.val * n + j.val < W_raw; have := j.isLt; omega)
        (by change flagBase + k.val < W_raw; have := k.isLt; omega)]
      have h0' : z6 ⟨flagCopyBase + k.val * n + j.val, by have := j.isLt; omega⟩ = false := by
        dsimp only [z6, z5, z4, z3, z2, z1]
        rw [hf6_out _ _ (by dsimp only; omega), hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega),
          hf3_out _ _ (by dsimp only; omega), hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
        exact hxc _ (by dsimp only; omega)
      rw [h0', Bool.false_xor, hz6_flag k]
    cases remainderBitFn src k.val j.val
    · simp
    · simp only [↓reduceIte, Bool.and_true]; exact hfc
  have hz9_corr (j : Fin n) :
      z9 ⟨corrBase + j.val, by have := j.isLt; omega⟩ = remCorrWord src subIn j := by
    have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1
    dsimp only [z9]
    rw [hf9_at z8 j (by change corrBase + j.val < W_raw; have := j.isLt; omega)
      (fun k => by change maskedRemBase + j.val * s1 + k.val < W_raw; have := k.isLt; omega)]
    have h0 : z8 ⟨corrBase + j.val, by have := j.isLt; omega⟩ = false := by
      dsimp only [z8, z7, z6, z5, z4, z3, z2, z1]
      rw [hf8_out _ _ (by dsimp only; omega), hf7_out _ _ (by dsimp only; omega), hf6_out _ _ (by dsimp only; omega),
        hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega), hf3_out _ _ (by dsimp only; omega),
        hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    dsimp only [remCorrWord]
    have hstep : ∀ (ks : List (Fin s1)) (init : Bool),
        ks.foldl (fun acc (k : Fin s1) => xor acc (z8 ⟨maskedRemBase + j.val * s1 + k.val, by
          have := k.isLt; omega⟩)) init =
        ks.foldl (fun acc (k : Fin s1) => xor acc (remFlagBit src subIn k.val && remainderBitFn src k.val j.val)) init := by
      intro ks; induction ks with
      | nil => intro _; rfl
      | cons k rest ih => intro init; simp only [List.foldl_cons, hz8_mrem j k]; exact ih _
    exact hstep (List.finRange s1) false
  let jOut : Fin n := ⟨outIdx.val - w, by omega⟩
  have he_out : eAdd ⟨2 * n + jOut.val, by have := jOut.isLt; omega⟩ = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    apply Fin.ext; rw [heAdd_val]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by have := jOut.isLt; omega)]
    dsimp only [jOut]; omega
  rw [hf10_def]; conv_lhs => rw [← he_out]
  rw [placedInvolutive_at_data fitsAdd eAdd _ z9 ⟨2 * n + jOut.val, by have := jOut.isLt; omega⟩]
  dsimp only [adderWord]; rw [ite_eq_left (by change 2 * n ≤ 2 * n + jOut.val; omega), he_out]
  have hz9_out : z9 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ = x ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    dsimp only [z9, z8, z7, z6, z5, z4, z3, z2, z1]
    rw [hf9_out _ _ (by dsimp only; omega), hf8_out _ _ (by dsimp only; omega), hf7_out _ _ (by dsimp only; omega),
      hf6_out _ _ (by dsimp only; omega), hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega),
      hf3_out _ _ (by dsimp only; omega), hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
  rw [hz9_out]
  have hfin_out : writePrefixLayout dataW W_raw fitsRaw (.inl outIdx) = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ :=
    Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw outIdx)
  dsimp only [boundedRemainderWord]; rw [dite_eq_left hout_ge]
  dsimp only [Function.comp_apply]; rw [hfin_out]
  apply congrArg (xor _)
  rw [show 2 * n + jOut.val - 2 * n = jOut.val by omega]
  have hA : wordA (fun u : Fin addData => z9 (eAdd ⟨u.val, u.isLt.trans_le fitsAdd⟩)) =
      (fun j : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) := by
    funext j; dsimp only [wordA]
    have hej : eAdd ⟨j.val, by have := j.isLt; omega⟩ = ⟨j.val, by omega⟩ := by
      apply Fin.ext; rw [heAdd_val]; dsimp only; rw [ite_eq_left j.isLt]
    rw [hej]; dsimp only [z9, z8, z7, z6, z5, z4, z3, z2, z1]
    rw [hf9_out _ _ (by dsimp only; omega), hf8_out _ _ (by dsimp only; omega), hf7_out _ _ (by dsimp only; omega),
      hf6_out _ _ (by dsimp only; omega), hf5_out _ _ (by dsimp only; omega), hf4_out _ _ (by dsimp only; omega),
      hf3_out _ _ (by dsimp only; omega), hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
    apply congrArg x; apply Fin.ext
    exact (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨j.val, by omega⟩).symm
  have hB : wordB (fun u : Fin addData => z9 (eAdd ⟨u.val, u.isLt.trans_le fitsAdd⟩)) =
      remCorrWord src (fun j : Fin w => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) := by
    have hsub_eq : (fun j : Fin w => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) = subIn := by
      funext j; apply congrArg x; apply Fin.ext
      exact writePrefixLayout_left_val dataW W_raw fitsRaw ⟨j.val, by omega⟩
    rw [hsub_eq]; funext j; dsimp only [wordB]
    have hej : eAdd ⟨n + j.val, by have := j.isLt; omega⟩ = ⟨corrBase + j.val, by have := j.isLt; omega⟩ := by
      apply Fin.ext; rw [heAdd_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by have := j.isLt; omega)]; omega
    rw [hej, hz9_corr j]
  rw [hA, hB]

/-- Pure Query-free, Transducer-free semantic proof of the raw 19-step Stage-3 circuit. -/
private theorem rem_raw_semantic (src : Source)
    (W_sub W_add W_raw : ℕ)
    (fitsSub : 3 * (subtotalWordWidth src + 2) ≤ W_sub)
    (fitsAdd : 3 * src.residueWidth ≤ W_add)
    (fitsRaw : remDataW src ≤ W_raw)
    (hW_raw : W_raw = remAddScrBase src W_sub + (W_add - 3 * src.residueWidth))
    (eSub : Fin (sourceArms src + 2) → Fin W_sub ↪ Fin W_raw)
    (heSub_disj : ∀ k₁ k₂ : Fin (sourceArms src + 2), k₁ ≠ k₂ → ∀ a b, eSub k₁ a ≠ eSub k₂ b)
    (heSub_val : ∀ (k : Fin (sourceArms src + 2)) (u : Fin W_sub),
      let w := subtotalWordWidth src; let w2 := w + 2; let s2 := sourceArms src + 2
      let subData := 3 * w2; let subScr := W_sub - subData
      (eSub k u).val =
        if u.val < w then remSubCopyBase src + u.val * s2 + k.val
        else if u.val < w2 then remZeroPadBase src + k.val * 2 + (u.val - w)
        else if u.val < 2 * w2 then remEndBase src + k.val * w2 + (u.val - w2)
        else if u.val < subData then remDiffBase src + k.val * w2 + (u.val - 2 * w2)
        else remSubScrBase src + k.val * subScr + (u.val - subData))
    (ePar : Fin src.residueWidth → Fin (sourceArms src + 2) ↪ Fin W_raw)
    (hePar_disj : ∀ j₁ j₂ : Fin src.residueWidth, j₁ ≠ j₂ → ∀ a b, ePar j₁ a ≠ ePar j₂ b)
    (hePar_val : ∀ (j : Fin src.residueWidth) (u : Fin (sourceArms src + 2)),
      (ePar j u).val =
        if u.val = 0 then remCorrBase src W_sub + j.val
        else remMaskedRemBase src W_sub + j.val * (sourceArms src + 1) + (u.val - 1))
    (eAdd : Fin W_add ↪ Fin W_raw)
    (heAdd_val : ∀ u : Fin W_add,
      let n := src.residueWidth; let w := subtotalWordWidth src; let addData := 3 * n
      (eAdd u).val =
        if u.val < n then u.val
        else if u.val < 2 * n then remCorrBase src W_sub + (u.val - n)
        else if u.val < addData then w + (u.val - 2 * n)
        else remAddScrBase src W_sub + (u.val - addData))
    (hlt_f1 : ∀ j : Fin (subtotalWordWidth src), j.val < W_raw)
    (hlt_f4 : ∀ k : Fin (sourceArms src + 1),
      remDiffBase src + k.val * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1) < W_raw)
    (hlt_f6a : ∀ k : Fin (sourceArms src + 1), remLtCopyBase src W_sub + k.val < W_raw)
    (hlt_f6b : ∀ k : Fin (sourceArms src + 1),
      remDiffBase src + (k.val + 1) * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1) < W_raw)
    (hlt_f7 : ∀ k : Fin (sourceArms src + 1), remFlagBase src W_sub + k.val < W_raw)
    (hlt_f8 : ∀ g : Fin ((sourceArms src + 1) * src.residueWidth), remFlagCopyBase src W_sub + g.val < W_raw)
    (pFanSub pLoadEnd pCopyLt pFlipLt pToff pFanFlag pMaskRem : Program (Fin W_raw))
    (pSub : Program (Fin W_sub)) (pPar : Program (Fin (sourceArms src + 2))) (pAdd : Program (Fin W_add))
    (hFanSub_act : ∀ ψ : Ket (Fin W_raw), run pFanSub ψ = ψ ∘ fun x q =>
      if h : ∃ j : Fin (subtotalWordWidth src),
          remSubCopyBase src + j.val * (sourceArms src + 2) ≤ q.val ∧
          q.val < remSubCopyBase src + j.val * (sourceArms src + 2) + (sourceArms src + 2) then
        xor (x q) (x ⟨h.choose.val, hlt_f1 h.choose⟩)
      else x q)
    (hLoadEnd_act : ∀ ψ : Ket (Fin W_raw), run pLoadEnd ψ = ψ ∘ maskFlipWord (fun q : Fin W_raw =>
      if remEndBase src ≤ q.val ∧ q.val < remDiffBase src then
        endpointBitFn src ((q.val - remEndBase src) / (subtotalWordWidth src + 2))
          ((q.val - remEndBase src) % (subtotalWordWidth src + 2))
      else false))
    (hCopyLt_act : ∀ ψ : Ket (Fin W_raw), run pCopyLt ψ = ψ ∘ fun x q =>
      if h : ∃ k : Fin (sourceArms src + 1), true = true ∧ remLtCopyBase src W_sub + k.val = q.val then
        xor (x q) (x ⟨remDiffBase src + h.choose.val * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1), hlt_f4 h.choose⟩)
      else x q)
    (hFlipLt_act : ∀ ψ : Ket (Fin W_raw), run pFlipLt ψ = ψ ∘ maskFlipWord (fun q : Fin W_raw =>
      decide (remLtCopyBase src W_sub ≤ q.val ∧ q.val < remFlagBase src W_sub)))
    (hToff_act : ∀ ψ : Ket (Fin W_raw), run pToff ψ = ψ ∘ fun x q =>
      if h : ∃ k : Fin (sourceArms src + 1), remFlagBase src W_sub + k.val = q.val then
        xor (x q) (x ⟨remLtCopyBase src W_sub + h.choose.val, hlt_f6a h.choose⟩ &&
          x ⟨remDiffBase src + (h.choose.val + 1) * (subtotalWordWidth src + 2) + (subtotalWordWidth src + 1), hlt_f6b h.choose⟩)
      else x q)
    (hFanFlag_act : ∀ ψ : Ket (Fin W_raw), run pFanFlag ψ = ψ ∘ fun x q =>
      if h : ∃ k : Fin (sourceArms src + 1),
          remFlagCopyBase src W_sub + k.val * src.residueWidth ≤ q.val ∧
          q.val < remFlagCopyBase src W_sub + k.val * src.residueWidth + src.residueWidth then
        xor (x q) (x ⟨remFlagBase src W_sub + h.choose.val, hlt_f7 h.choose⟩)
      else x q)
    (hMaskRem_act : ∀ ψ : Ket (Fin W_raw), run pMaskRem ψ = ψ ∘ fun x q =>
      if h : ∃ g : Fin ((sourceArms src + 1) * src.residueWidth),
          remainderBitFn src (g.val / src.residueWidth) (g.val % src.residueWidth) = true ∧
          remMaskedRemBase src W_sub + (g.val % src.residueWidth) * (sourceArms src + 1) + g.val / src.residueWidth = q.val then
        xor (x q) (x ⟨remFlagCopyBase src W_sub + h.choose.val, hlt_f8 h.choose⟩)
      else x q)
    (hSub_act : ∀ χ, run pSub (cleanPrefix fitsSub χ) = cleanPrefix fitsSub (χ ∘ subtractorWord (subtotalWordWidth src + 2)))
    (hPar_act : ∀ χ : Ket (Fin (sourceArms src + 2)), run pPar χ = χ ∘ fun v =>
      Function.update v ⟨0, Nat.zero_lt_succ _⟩
        (xor (v ⟨0, Nat.zero_lt_succ _⟩)
          ((List.finRange (sourceArms src + 1)).foldl
            (fun acc k => xor acc (v ⟨1 + k.val, by have := k.isLt; omega⟩)) false)))
    (hAdd_act : ∀ χ, run pAdd (cleanPrefix fitsAdd χ) = cleanPrefix fitsAdd (χ ∘ adderWord src.residueWidth))
    (φ : Ket (Fin (remDataW src))) :
    let pSubBank := repProgram eSub heSub_disj pSub
    let pParCorr := repProgram ePar hePar_disj pPar
    let pAddOut := pAdd.map (Layer.rename eAdd)
    run (pFanSub ++ (pLoadEnd ++ (pSubBank ++ (pCopyLt ++ (pFlipLt ++ (pToff ++ (pFanFlag ++
      (pMaskRem ++ (pParCorr ++ (pAddOut ++ (pParCorr ++ (pMaskRem ++ (pFanFlag ++ (pToff ++
        (pFlipLt ++ (pCopyLt ++ (pSubBank ++ (pLoadEnd ++ pFanSub)))))))))))))))))) (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw (φ ∘ boundedRemainderWord src) := by
  let s := sourceArms src
  let s1 := s + 1
  let s2 := s + 2
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let w1 := w + 1
  let w2 := w + 2
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  let subData := 3 * w2
  let subScr := W_sub - subData
  let addData := 3 * n
  let addScr := W_add - addData
  let dataW := w + n
  let subCopyBase := dataW
  let zeroPadBase := subCopyBase + w * s2
  let endBase := zeroPadBase + s2 * 2
  let diffBase := endBase + s2 * w2
  let subScrBase := diffBase + s2 * w2
  let ltCopyBase := subScrBase + s2 * subScr
  let flagBase := ltCopyBase + s1
  let flagCopyBase := flagBase + s1
  let maskedRemBase := flagCopyBase + s1 * n
  let corrBase := maskedRemBase + n * s1
  let addScrBase := corrBase + n
  let totalRem := s1 * n
  have htotalRem_eq : n * s1 = totalRem := Nat.mul_comm n s1
  change W_raw = addScrBase + addScr at hW_raw
  change subData ≤ W_sub at fitsSub
  change addData ≤ W_add at fitsAdd
  change dataW ≤ W_raw at fitsRaw
  change ∀ (k : Fin s2) (u : Fin W_sub), (eSub k u).val =
    if u.val < w then subCopyBase + u.val * s2 + k.val
    else if u.val < w2 then zeroPadBase + k.val * 2 + (u.val - w)
    else if u.val < 2 * w2 then endBase + k.val * w2 + (u.val - w2)
    else if u.val < subData then diffBase + k.val * w2 + (u.val - 2 * w2)
    else subScrBase + k.val * subScr + (u.val - subData) at heSub_val
  change ∀ (j : Fin n) (u : Fin s2), (ePar j u).val =
    if u.val = 0 then corrBase + j.val
    else maskedRemBase + j.val * s1 + (u.val - 1) at hePar_val
  change ∀ u : Fin W_add, (eAdd u).val =
    if u.val < n then u.val
    else if u.val < 2 * n then corrBase + (u.val - n)
    else if u.val < addData then w + (u.val - 2 * n)
    else addScrBase + (u.val - addData) at heAdd_val
  let pSubBank := repProgram eSub heSub_disj pSub
  let pParCorr := repProgram ePar hePar_disj pPar
  let pAddOut := pAdd.map (Layer.rename eAdd)
  let pRaw := pFanSub ++ (pLoadEnd ++ (pSubBank ++ (pCopyLt ++ (pFlipLt ++ (pToff ++ (pFanFlag ++
    (pMaskRem ++ (pParCorr ++ (pAddOut ++ (pParCorr ++ (pMaskRem ++ (pFanFlag ++ (pToff ++
      (pFlipLt ++ (pCopyLt ++ (pSubBank ++ (pLoadEnd ++ pFanSub)))))))))))))))))
  change run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ boundedRemainderWord src)
  let endMaskFn : Fin W_raw → Bool := fun q =>
    if endBase ≤ q.val ∧ q.val < diffBase then
      endpointBitFn src ((q.val - endBase) / w2) ((q.val - endBase) % w2)
    else false
  let flipLtFn : Fin W_raw → Bool := fun q => decide (ltCopyBase ≤ q.val ∧ q.val < flagBase)
  let toffA (k : ℕ) : ℕ := ltCopyBase + k
  let toffB (k : ℕ) : ℕ := diffBase + (k + 1) * w2 + w1
  let toffT (k : ℕ) : ℕ := flagBase + k
  let remCtrl (g : ℕ) : ℕ := flagCopyBase + g
  let remTgt (g : ℕ) : ℕ := maskedRemBase + (g % n) * s1 + g / n
  let remAct (g : ℕ) : Bool := remainderBitFn src (g / n) (g % n)
  have hremTgt_inj : ∀ g₁ g₂, g₁ < totalRem → g₂ < totalRem → remTgt g₁ = remTgt g₂ → g₁ = g₂ := by
    intro g₁ g₂ hg1 hg2 heq
    have hn_pos : 0 < n := pos_right_mul hg1
    have hk1 : g₁ / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr hg1
    have hk2 : g₂ / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr hg2
    have hrel : (g₁ % n) * s1 + g₁ / n = (g₂ % n) * s1 + g₂ / n := by dsimp only [remTgt] at heq; omega
    have hmod := congrArg (· % s1) hrel
    rw [Nat.mul_add_mod_of_lt hk1, Nat.mul_add_mod_of_lt hk2] at hmod
    have hdiv := congrArg (· / s1) hrel
    rw [mul_add_div_right_eq hk1, mul_add_div_right_eq hk2] at hdiv
    rw [← Nat.div_add_mod' g₁ n, ← Nat.div_add_mod' g₂ n, hmod, hdiv]
  let f1 : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ j : Fin w, subCopyBase + j.val * s2 ≤ q.val ∧ q.val < subCopyBase + j.val * s2 + s2 then
      xor (x q) (x ⟨h.choose.val, hlt_f1 h.choose⟩)
    else x q
  let f2 : (Fin W_raw → Bool) → Fin W_raw → Bool := maskFlipWord endMaskFn
  let f3 : (Fin W_raw → Bool) → Fin W_raw → Bool := repPlacedWord fitsSub eSub (subtractorWord w2)
  let f4 : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ k : Fin s1, true = true ∧ ltCopyBase + k.val = q.val then
      xor (x q) (x ⟨diffBase + h.choose.val * w2 + w1, hlt_f4 h.choose⟩)
    else x q
  let f5 : (Fin W_raw → Bool) → Fin W_raw → Bool := maskFlipWord flipLtFn
  let f6 : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ k : Fin s1, toffT k.val = q.val then
      xor (x q) (x ⟨toffA h.choose.val, hlt_f6a h.choose⟩ && x ⟨toffB h.choose.val, hlt_f6b h.choose⟩)
    else x q
  let f7 : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ k : Fin s1, flagCopyBase + k.val * n ≤ q.val ∧ q.val < flagCopyBase + k.val * n + n then
      xor (x q) (x ⟨flagBase + h.choose.val, hlt_f7 h.choose⟩)
    else x q
  let f8 : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ g : Fin totalRem, remAct g.val = true ∧ remTgt g.val = q.val then
      xor (x q) (x ⟨remCtrl h.choose.val, hlt_f8 h.choose⟩)
    else x q
  let fParWord : (Fin s2 → Bool) → Fin s2 → Bool := fun v =>
    Function.update v ⟨0, Nat.zero_lt_succ _⟩
      (xor (v ⟨0, Nat.zero_lt_succ _⟩)
        ((List.finRange s1).foldl (fun acc k => xor acc (v ⟨1 + k.val, by have := k.isLt; omega⟩)) false))
  let f9 : (Fin W_raw → Bool) → Fin W_raw → Bool := repPlacedWord (le_refl s2) ePar fParWord
  let f10 : (Fin W_raw → Bool) → Fin W_raw → Bool := placedInvolutive fitsAdd eAdd (adderWord n)
  have hf3_def : f3 = repPlacedWord fitsSub eSub (subtractorWord w2) := rfl
  have hf10_def : f10 = placedInvolutive fitsAdd eAdd (adderWord n) := rfl
  have hf1_run (ψ : Ket (Fin W_raw)) : run pFanSub ψ = ψ ∘ f1 := hFanSub_act ψ
  have hf2_run (ψ : Ket (Fin W_raw)) : run pLoadEnd ψ = ψ ∘ f2 := hLoadEnd_act ψ
  have hf4_run (ψ : Ket (Fin W_raw)) : run pCopyLt ψ = ψ ∘ f4 := hCopyLt_act ψ
  have hf5_run (ψ : Ket (Fin W_raw)) : run pFlipLt ψ = ψ ∘ f5 := hFlipLt_act ψ
  have hf6_run (ψ : Ket (Fin W_raw)) : run pToff ψ = ψ ∘ f6 := hToff_act ψ
  have hf7_run (ψ : Ket (Fin W_raw)) : run pFanFlag ψ = ψ ∘ f7 := hFanFlag_act ψ
  have hf8_run (ψ : Ket (Fin W_raw)) : run pMaskRem ψ = ψ ∘ f8 := hMaskRem_act ψ
  have hf1_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (subCopyBase ≤ q.val ∧ q.val < zeroPadBase)) : f1 x q = x q := by
    dsimp only [f1]; have hno : ¬ ∃ j : Fin w, subCopyBase + j.val * s2 ≤ q.val ∧ q.val < subCopyBase + j.val * s2 + s2 := by
      rintro ⟨j, h1, h2⟩; have h := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h; omega
    rw [dite_eq_right hno]
  have hf2_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (endBase ≤ q.val ∧ q.val < diffBase)) : f2 x q = x q := by
    dsimp only [f2, maskFlipWord, endMaskFn]; rw [ite_eq_right hq, Bool.xor_false]
  have hf3_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (diffBase ≤ q.val ∧ q.val < subScrBase)) : f3 x q = x q := by
    by_cases hmem : ∃ u : Fin s2 × Fin subData, eSub u.1 ⟨u.2.val, u.2.isLt.trans_le fitsSub⟩ = q
    · obtain ⟨⟨k, i⟩, rfl⟩ := hmem
      by_cases hi : i.val < 2 * w2
      · dsimp only [f3]; rw [repPlacedWord_at_data fitsSub eSub heSub_disj _ x k i]
        dsimp only [subtractorWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hq; rw [heSub_val]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi, ite_eq_left i.isLt]
        have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1; omega
    · dsimp only [f3, repPlacedWord]; rw [dite_eq_right hmem]
  have hf4_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (ltCopyBase ≤ q.val ∧ q.val < flagBase)) : f4 x q = x q := by
    dsimp only [f4]; have hno : ¬ ∃ k : Fin s1, true = true ∧ ltCopyBase + k.val = q.val := by
      rintro ⟨k, _, hk⟩; have := k.isLt; omega
    rw [dite_eq_right hno]
  have hf5_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (ltCopyBase ≤ q.val ∧ q.val < flagBase)) : f5 x q = x q := by
    dsimp only [f5, maskFlipWord, flipLtFn]; rw [decide_eq_false hq, Bool.xor_false]
  have hf6_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (flagBase ≤ q.val ∧ q.val < flagCopyBase)) : f6 x q = x q := by
    dsimp only [f6]; have hno : ¬ ∃ k : Fin s1, toffT k.val = q.val := by
      rintro ⟨k, hk⟩; dsimp only [toffT] at hk; have := k.isLt; omega
    rw [dite_eq_right hno]
  have hf7_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (flagCopyBase ≤ q.val ∧ q.val < maskedRemBase)) : f7 x q = x q := by
    dsimp only [f7]; have hno : ¬ ∃ k : Fin s1, flagCopyBase + k.val * n ≤ q.val ∧ q.val < flagCopyBase + k.val * n + n := by
      rintro ⟨k, h1, h2⟩; have h := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h; omega
    rw [dite_eq_right hno]
  have hf8_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (maskedRemBase ≤ q.val ∧ q.val < corrBase)) : f8 x q = x q := by
    dsimp only [f8]; have hno : ¬ ∃ g : Fin totalRem, remAct g.val = true ∧ remTgt g.val = q.val := by
      rintro ⟨g, _, htgt⟩
      have hn_pos : 0 < n := pos_right_mul g.isLt
      have hk : g.val / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr g.isLt
      have hj : g.val % n < n := Nat.mod_lt _ hn_pos
      have h1 := Nat.mul_le_mul_right s1 hj; rw [Nat.succ_mul] at h1
      have hge : maskedRemBase ≤ q.val := by
        dsimp only [remTgt] at htgt; rw [← htgt]
        exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      have hlt : q.val < corrBase := by
        dsimp only [remTgt] at htgt; rw [← htgt, Nat.add_assoc]
        exact Nat.add_lt_add_left ((Nat.add_lt_add_left hk _).trans_le h1) maskedRemBase
      exact hq ⟨hge, hlt⟩
    rw [dite_eq_right hno]
  have hf9_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (corrBase ≤ q.val ∧ q.val < addScrBase)) : f9 x q = x q := by
    by_cases hmem : ∃ u : Fin n × Fin s2, ePar u.1 u.2 = q
    · obtain ⟨⟨j, u⟩, rfl⟩ := hmem
      by_cases hu : u.val = 0
      · exfalso; apply hq; rw [hePar_val]; dsimp only; rw [ite_eq_left hu]; have := j.isLt; omega
      · dsimp only [f9]; rw [repPlacedWord_at_data (le_refl s2) ePar hePar_disj _ x j u]
        dsimp only [fParWord]; rw [Function.update_of_ne (fun h => hu (congrArg Fin.val h))]
    · dsimp only [f9, repPlacedWord]; rw [dite_eq_right hmem]
  have hf10_only_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (w ≤ q.val ∧ q.val < dataW)) : f10 x q = x q := by
    by_cases hmem : ∃ u : Fin addData, eAdd ⟨u.val, u.isLt.trans_le fitsAdd⟩ = q
    · obtain ⟨u, rfl⟩ := hmem
      by_cases hu : u.val < 2 * n
      · dsimp only [f10]; rw [placedInvolutive_at_data fitsAdd eAdd _ x u]
        dsimp only [adderWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hq; rw [heAdd_val]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right hu, ite_eq_left u.isLt]; omega
    · dsimp only [f10, placedInvolutive]; rw [dite_eq_right hmem]
  have hf1_at (x : Fin W_raw → Bool) (j : Fin w) (k : Fin s2) :
      f1 x ⟨subCopyBase + j.val * s2 + k.val, by
        have h1 := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ =
        xor (x ⟨subCopyBase + j.val * s2 + k.val, by
          have h1 := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩)
          (x ⟨j.val, by omega⟩) := by
    dsimp only [f1]
    have hex : ∃ j' : Fin w, subCopyBase + j'.val * s2 ≤ subCopyBase + j.val * s2 + k.val ∧
        subCopyBase + j.val * s2 + k.val < subCopyBase + j'.val * s2 + s2 := ⟨j, by omega, by have := k.isLt; omega⟩
    have hch : hex.choose.val = j.val := by
      have h1 := hex.choose_spec
      have hlt : subCopyBase + j.val * s2 + k.val - (subCopyBase + hex.choose.val * s2) < s2 := by omega
      have hrel : j.val * s2 + k.val = hex.choose.val * s2 +
          (subCopyBase + j.val * s2 + k.val - (subCopyBase + hex.choose.val * s2)) := by omega
      have hdiv := congrArg (· / s2) hrel
      rw [mul_add_div_right_eq k.isLt, mul_add_div_right_eq hlt] at hdiv; exact hdiv.symm
    rw [dite_eq_left hex]; exact congrArg (xor _) (congrArg x (Fin.ext hch))
  have hf2_at (x : Fin W_raw → Bool) (k : Fin s2) (u : Fin w2) :
      f2 x ⟨endBase + k.val * w2 + u.val, by
        have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1; have := u.isLt; omega⟩ =
        xor (x ⟨endBase + k.val * w2 + u.val, by
          have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1; have := u.isLt; omega⟩)
          (endpointBitFn src k.val u.val) := by
    have h1 := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at h1
    dsimp only [f2, maskFlipWord, endMaskFn]
    rw [ite_eq_left (by have := u.isLt; omega)]
    have hrel : endBase + k.val * w2 + u.val - endBase = k.val * w2 + u.val := by omega
    rw [hrel, mul_add_div_right_eq u.isLt, Nat.mul_add_mod_of_lt u.isLt]
  have hf4_at (x : Fin W_raw → Bool) (k : Fin s1) :
      f4 x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ =
        xor (x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩)
          (x ⟨diffBase + k.val * w2 + w1, by
            have h1 := Nat.mul_le_mul_right w2 (show k.val < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
            rw [Nat.succ_mul] at h1; omega⟩) := by
    dsimp only [f4]
    have hex : ∃ k' : Fin s1, true = true ∧ ltCopyBase + k'.val = ltCopyBase + k.val := ⟨k, rfl, rfl⟩
    have hch : hex.choose.val = k.val := by have := hex.choose_spec.2; omega
    rw [dite_eq_left hex]; exact congrArg (xor _) (congrArg x (Fin.ext (by dsimp only; rw [hch])))
  have hf5_at (x : Fin W_raw → Bool) (k : Fin s1) :
      f5 x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ = !(x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩) := by
    dsimp only [f5, maskFlipWord, flipLtFn]
    rw [decide_eq_true (by have := k.isLt; omega), Bool.xor_true]
  have hf6_at (x : Fin W_raw → Bool) (k : Fin s1) :
      f6 x ⟨flagBase + k.val, by have := k.isLt; omega⟩ =
        xor (x ⟨flagBase + k.val, by have := k.isLt; omega⟩)
          (x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ &&
           x ⟨diffBase + (k.val + 1) * w2 + w1, by
             have h1 := Nat.mul_le_mul_right w2 (show k.val + 1 < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
             rw [Nat.succ_mul] at h1; omega⟩) := by
    dsimp only [f6]
    have hex : ∃ k' : Fin s1, toffT k'.val = flagBase + k.val := ⟨k, rfl⟩
    have hch : hex.choose.val = k.val := by have := hex.choose_spec; dsimp only [toffT] at this; omega
    rw [dite_eq_left hex]; apply congrArg (xor _)
    exact congrArg₂ (· && ·)
      (congrArg x (Fin.ext (by dsimp only [toffA]; rw [hch])))
      (congrArg x (Fin.ext (by dsimp only [toffB]; rw [hch])))
  have hf7_at (x : Fin W_raw → Bool) (k : Fin s1) (j : Fin n) :
      f7 x ⟨flagCopyBase + k.val * n + j.val, by
        have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩ =
        xor (x ⟨flagCopyBase + k.val * n + j.val, by
          have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩)
          (x ⟨flagBase + k.val, by have := k.isLt; omega⟩) := by
    dsimp only [f7]
    have hex : ∃ k' : Fin s1, flagCopyBase + k'.val * n ≤ flagCopyBase + k.val * n + j.val ∧
        flagCopyBase + k.val * n + j.val < flagCopyBase + k'.val * n + n := ⟨k, by omega, by have := j.isLt; omega⟩
    have hch : hex.choose.val = k.val := by
      have h1 := hex.choose_spec
      have hlt : flagCopyBase + k.val * n + j.val - (flagCopyBase + hex.choose.val * n) < n := by omega
      have hrel : k.val * n + j.val = hex.choose.val * n +
          (flagCopyBase + k.val * n + j.val - (flagCopyBase + hex.choose.val * n)) := by omega
      have hdiv := congrArg (· / n) hrel
      rw [mul_add_div_right_eq j.isLt, mul_add_div_right_eq hlt] at hdiv; exact hdiv.symm
    rw [dite_eq_left hex]; exact congrArg (xor _) (congrArg x (Fin.ext (by dsimp only; rw [hch])))
  have hf8_at (x : Fin W_raw → Bool) (j : Fin n) (k : Fin s1) :
      f8 x ⟨maskedRemBase + j.val * s1 + k.val, by
        have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ =
        xor (x ⟨maskedRemBase + j.val * s1 + k.val, by
          have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩)
          (if remainderBitFn src k.val j.val then
            x ⟨flagCopyBase + k.val * n + j.val, by
              have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩
           else false) := by
    let g0 := k.val * n + j.val
    have hg0_lt : g0 < totalRem := by
      have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; dsimp only [g0, totalRem]; omega
    have hg0_div : g0 / n = k.val := mul_add_div_right_eq j.isLt
    have hg0_mod : g0 % n = j.val := Nat.mul_add_mod_of_lt j.isLt
    have hg0_tgt : remTgt g0 = maskedRemBase + j.val * s1 + k.val := by
      dsimp only [remTgt]; rw [hg0_div, hg0_mod]
    dsimp only [f8]
    cases hact : remainderBitFn src k.val j.val
    · rw [ite_eq_right (by decide), Bool.xor_false]
      have hno : ¬ ∃ g : Fin totalRem, remAct g.val = true ∧ remTgt g.val = maskedRemBase + j.val * s1 + k.val := by
        rintro ⟨g, ha, ht⟩
        have hge : g.val = g0 := hremTgt_inj g.val g0 g.isLt hg0_lt (ht.trans hg0_tgt.symm)
        rw [hge] at ha; dsimp only [remAct] at ha; rw [hg0_div, hg0_mod, hact] at ha; cases ha
      rw [dite_eq_right hno]
    · rw [ite_eq_left rfl]
      have hex : ∃ g : Fin totalRem, remAct g.val = true ∧ remTgt g.val = maskedRemBase + j.val * s1 + k.val :=
        ⟨⟨g0, hg0_lt⟩, by dsimp only [remAct]; rw [hg0_div, hg0_mod, hact], hg0_tgt⟩
      have hch : hex.choose.val = g0 := hremTgt_inj hex.choose.val g0 hex.choose.isLt hg0_lt (hex.choose_spec.2.trans hg0_tgt.symm)
      rw [dite_eq_left hex]; exact congrArg (xor _) (congrArg x (Fin.ext (by dsimp only [remCtrl]; rw [hch]; dsimp only [g0]; omega)))
  have hf9_at (x : Fin W_raw → Bool) (j : Fin n) :
      f9 x ⟨corrBase + j.val, by have := j.isLt; omega⟩ =
        xor (x ⟨corrBase + j.val, by have := j.isLt; omega⟩)
          ((List.finRange s1).foldl (fun acc (k : Fin s1) =>
            xor acc (x ⟨maskedRemBase + j.val * s1 + k.val, by
              have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩)) false) := by
    have he : ePar j ⟨0, Nat.zero_lt_succ _⟩ = ⟨corrBase + j.val, by have := j.isLt; omega⟩ := by
      apply Fin.ext; rw [hePar_val]; dsimp only; rw [ite_eq_left rfl]
    have he0 : ePar j ⟨0, Nat.zero_lt_succ _⟩ = ⟨corrBase + j.val, by have := j.isLt; omega⟩ := he
    dsimp only [f9]; conv_lhs => rw [← he]
    rw [repPlacedWord_at_data (le_refl s2) ePar hePar_disj _ x j ⟨0, Nat.zero_lt_succ _⟩]
    dsimp only [fParWord]; rw [Function.update_self, he0]
    apply congrArg (xor _)
    have hstep : ∀ (ks : List (Fin s1)) (init : Bool),
        ks.foldl (fun acc (k : Fin s1) => xor acc (x (ePar j ⟨1 + k.val, by have := k.isLt; omega⟩))) init =
        ks.foldl (fun acc (k : Fin s1) => xor acc (x ⟨maskedRemBase + j.val * s1 + k.val, by
          have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩)) init := by
      intro ks; induction ks with
      | nil => intro _; rfl
      | cons k rest ih =>
        intro init; simp only [List.foldl_cons]
        have hek : ePar j ⟨1 + k.val, by have := k.isLt; omega⟩ =
            ⟨maskedRemBase + j.val * s1 + k.val, by
              have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ := by
          apply Fin.ext; rw [hePar_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
        rw [hek]; exact ih _
    exact hstep (List.finRange s1) false
  have hrun_ParCorr (ξ : Ket (Fin W_raw)) : run pParCorr ξ = ξ ∘ f9 := by
    have hpPar_clean : ∀ χ : Ket (Fin s2),
        run pPar (cleanPrefix (le_refl s2) χ) = cleanPrefix (le_refl s2) (χ ∘ fParWord) := by
      intro χ
      have hcp (η : Ket (Fin s2)) : cleanPrefix (le_refl s2) η = η := by
        funext v; simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
        rw [ite_eq_left (fun a : Fin (s2 - s2) => Fin.elim0 (a.cast (Nat.sub_self s2)))]
        exact congrArg η (funext fun u => congrArg v (Fin.ext rfl))
      rw [hcp, hcp]; exact hPar_act χ
    refine repProgram_placed_cleanPrefix_perm (le_refl s2) ePar hePar_disj pPar fParWord hpPar_clean ξ ?_
    intro _ h; obtain ⟨_, u, hu, _⟩ := h; exact absurd u.isLt (Nat.not_lt_of_ge hu)
  have hsubScr_rng (k : Fin s2) (u : Fin W_sub) (hu : subData ≤ u.val) :
      subScrBase ≤ (eSub k u).val ∧ (eSub k u).val < ltCopyBase := by
    rw [heSub_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 := Nat.mul_le_mul_right subScr k.isLt; rw [Nat.succ_mul] at h1; have := u.isLt; omega
  have haddScr_rng (u : Fin W_add) (hu : addData ≤ u.val) :
      addScrBase ≤ (eAdd u).val ∧ (eAdd u).val < W_raw := by
    rw [heAdd_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have := u.isLt; omega
  let gFwd := f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6 ∘ f7 ∘ f8 ∘ f9
  let gRev := f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3 ∘ f2 ∘ f1
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ gRev) := by
    have t1 : run pFanSub (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ f1 := hf1_run _
    have t2 : run pLoadEnd (cleanPrefix fitsRaw φ ∘ f1) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2) := by
      rw [hf2_run, Function.comp_assoc]
    have t3 : run pSubBank (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3) := by
      have h := repProgram_placed_cleanPrefix_perm fitsSub eSub heSub_disj pSub (subtractorWord w2) hSub_act
        (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2)) (by
          intro x ⟨k, u, hu, hxt⟩; have hr := hsubScr_rng k u hu
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (f1 ∘ f2) x (eSub k u) (by omega)
            (by dsimp only [Function.comp_apply]; rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega)]) hxt)
      rw [h, ← hf3_def]; simp only [Function.comp_assoc]
    have t4 : run pCopyLt (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4) := by
      rw [hf4_run]; simp only [Function.comp_assoc]
    have t5 : run pFlipLt (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5) := by
      rw [hf5_run]; simp only [Function.comp_assoc]
    have t6 : run pToff (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6) := by
      rw [hf6_run]; simp only [Function.comp_assoc]
    have t7 : run pFanFlag (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6 ∘ f7) := by
      rw [hf7_run]; simp only [Function.comp_assoc]
    have t8 : run pMaskRem (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6 ∘ f7)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6 ∘ f7 ∘ f8) := by
      rw [hf8_run]; simp only [Function.comp_assoc]
    have t9 : run pParCorr (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3 ∘ f4 ∘ f5 ∘ f6 ∘ f7 ∘ f8)) = cleanPrefix fitsRaw φ ∘ gFwd := by
      rw [hrun_ParCorr]; simp only [gFwd, Function.comp_assoc]
    have t10 : run pAddOut (cleanPrefix fitsRaw φ ∘ gFwd) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10) := by
      have h := placed_cleanPrefix_perm fitsAdd eAdd pAdd (adderWord n) hAdd_act (cleanPrefix fitsRaw φ ∘ gFwd) (by
        intro x ⟨u, hu, hxt⟩; have hr := haddScr_rng u hu
        exact cleanPrefix_zero_of_step_fix fitsRaw φ gFwd x (eAdd u) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega), hf3_out _ _ (by omega),
                hf4_out _ _ (by omega), hf5_out _ _ (by omega), hf6_out _ _ (by omega),
                hf7_out _ _ (by omega), hf8_out _ _ (by omega), hf9_out _ _ (by omega)]) hxt)
      rw [h, ← hf10_def]; simp only [Function.comp_assoc]
    have t11 : run pParCorr (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9) := by
      rw [hrun_ParCorr]; simp only [Function.comp_assoc]
    have t12 : run pMaskRem (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8) := by
      rw [hf8_run]; simp only [Function.comp_assoc]
    have t13 : run pFanFlag (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7) := by
      rw [hf7_run]; simp only [Function.comp_assoc]
    have t14 : run pToff (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6) := by
      rw [hf6_run]; simp only [Function.comp_assoc]
    have t15 : run pFlipLt (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5) := by
      rw [hf5_run]; simp only [Function.comp_assoc]
    have t16 : run pCopyLt (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4) := by
      rw [hf4_run]; simp only [Function.comp_assoc]
    have t17 : run pSubBank (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3) := by
      have h := repProgram_placed_cleanPrefix_perm fitsSub eSub heSub_disj pSub (subtractorWord w2) hSub_act
        (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4)) (by
          intro x ⟨k, u, hu, hxt⟩; have hr := hsubScr_rng k u hu
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4) x (eSub k u) (by omega)
            (by dsimp only [gFwd, Function.comp_apply]
                rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega), hf3_out _ _ (by omega),
                  hf4_out _ _ (by omega), hf5_out _ _ (by omega), hf6_out _ _ (by omega),
                  hf7_out _ _ (by omega), hf8_out _ _ (by omega), hf9_out _ _ (by omega),
                  hf10_only_out _ _ (by omega), hf9_out _ _ (by omega), hf8_out _ _ (by omega),
                  hf7_out _ _ (by omega), hf6_out _ _ (by omega), hf5_out _ _ (by omega),
                  hf4_out _ _ (by omega)]) hxt)
      rw [h, ← hf3_def]; simp only [Function.comp_assoc]
    have t18 : run pLoadEnd (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3 ∘ f2) := by
      rw [hf2_run]; simp only [Function.comp_assoc]
    have t19 : run pFanSub (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ f9 ∘ f8 ∘ f7 ∘ f6 ∘ f5 ∘ f4 ∘ f3 ∘ f2)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f10 ∘ gRev) := by
      rw [hf1_run]; simp only [gRev, Function.comp_assoc]
    simp only [pRaw, run_append]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]
  rw [hrun_all, ← Function.comp_assoc, ← Function.comp_assoc]
  have hf1_inv : Function.Involutive f1 := by
    intro x; funext q
    by_cases hq : subCopyBase ≤ q.val ∧ q.val < zeroPadBase
    · let j : Fin w := ⟨(q.val - subCopyBase) / s2, (Nat.div_lt_iff_lt_mul (by dsimp only [s2]; omega)).mpr (by omega)⟩
      let k : Fin s2 := ⟨(q.val - subCopyBase) % s2, Nat.mod_lt _ (by dsimp only [s2]; omega)⟩
      have hq_fin : q = ⟨subCopyBase + j.val * s2 + k.val, by
          have h1 := Nat.mul_le_mul_right s2 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [j, k]; have := Nat.div_add_mod' (q.val - subCopyBase) s2; omega
      rw [hq_fin, hf1_at, hf1_at, hf1_out x ⟨j.val, by omega⟩ (by dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hf1_out _ q hq, hf1_out x q hq]
  have hf2_inv : Function.Involutive f2 := fun x => funext fun q => by
    dsimp only [f2, maskFlipWord]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hf3_inv : Function.Involutive f3 :=
    repPlacedWord_involutive fitsSub eSub heSub_disj (subtractorWord_involutive w2)
  have hf4_inv : Function.Involutive f4 := by
    intro x; funext q
    by_cases hq : ltCopyBase ≤ q.val ∧ q.val < flagBase
    · let k : Fin s1 := ⟨q.val - ltCopyBase, by omega⟩
      have hq_fin : q = ⟨ltCopyBase + k.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      have h1 := Nat.mul_le_mul_right w2 (show k.val < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
      rw [Nat.succ_mul] at h1
      rw [hq_fin, hf4_at, hf4_at, hf4_out x _ (by dsimp only; omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hf4_out _ q hq, hf4_out x q hq]
  have hf5_inv : Function.Involutive f5 := fun x => funext fun q => by
    dsimp only [f5, maskFlipWord]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hf6_inv : Function.Involutive f6 := by
    intro x; funext q
    by_cases hq : flagBase ≤ q.val ∧ q.val < flagCopyBase
    · let k : Fin s1 := ⟨q.val - flagBase, by omega⟩
      have hq_fin : q = ⟨flagBase + k.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      have h1 := Nat.mul_le_mul_right w2 (show k.val + 1 < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
      rw [Nat.succ_mul] at h1
      rw [hq_fin, hf6_at, hf6_at, hf6_out x ⟨ltCopyBase + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega),
        hf6_out x _ (by dsimp only; omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hf6_out _ q hq, hf6_out x q hq]
  have hf7_inv : Function.Involutive f7 := by
    intro x; funext q
    by_cases hq : flagCopyBase ≤ q.val ∧ q.val < maskedRemBase
    · have hn_pos : 0 < n := pos_right_mul (show q.val - flagCopyBase < s1 * n by omega)
      let k : Fin s1 := ⟨(q.val - flagCopyBase) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr (by omega)⟩
      let j : Fin n := ⟨(q.val - flagCopyBase) % n, Nat.mod_lt _ hn_pos⟩
      have hq_fin : q = ⟨flagCopyBase + k.val * n + j.val, by
          have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [k, j]; have := Nat.div_add_mod' (q.val - flagCopyBase) n; omega
      rw [hq_fin, hf7_at, hf7_at, hf7_out x ⟨flagBase + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hf7_out _ q hq, hf7_out x q hq]
  have hf8_inv : Function.Involutive f8 := by
    intro x; funext q
    by_cases hq : maskedRemBase ≤ q.val ∧ q.val < corrBase
    · have hs1_pos : 0 < s1 := by dsimp only [s1]; omega
      let j : Fin n := ⟨(q.val - maskedRemBase) / s1, (Nat.div_lt_iff_lt_mul hs1_pos).mpr (by omega)⟩
      let k : Fin s1 := ⟨(q.val - maskedRemBase) % s1, Nat.mod_lt _ hs1_pos⟩
      have hq_fin : q = ⟨maskedRemBase + j.val * s1 + k.val, by
          have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := k.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [j, k]; have := Nat.div_add_mod' (q.val - maskedRemBase) s1; omega
      have h1 := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h1
      rw [hq_fin, hf8_at, hf8_at, hf8_out x ⟨flagCopyBase + k.val * n + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hf8_out _ q hq, hf8_out x q hq]
  have hfParWord_inv : Function.Involutive fParWord := by
    intro v; funext u
    by_cases hu : u.val = 0
    · have hu0 : u = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hu
      rw [hu0]; dsimp only [fParWord]; rw [Function.update_self, Function.update_self]
      have hfold (b : Bool) : (List.finRange s1).foldl (fun acc (k : Fin s1) =>
            xor acc (Function.update v ⟨0, Nat.zero_lt_succ _⟩ b ⟨1 + k.val, by have := k.isLt; omega⟩)) false =
          (List.finRange s1).foldl (fun acc (k : Fin s1) => xor acc (v ⟨1 + k.val, by have := k.isLt; omega⟩)) false := by
        have hst : ∀ (ks : List (Fin s1)) (init : Bool),
            ks.foldl (fun acc (k : Fin s1) => xor acc (Function.update v ⟨0, Nat.zero_lt_succ _⟩ b ⟨1 + k.val, by have := k.isLt; omega⟩)) init =
            ks.foldl (fun acc (k : Fin s1) => xor acc (v ⟨1 + k.val, by have := k.isLt; omega⟩)) init := by
          intro ks; induction ks with
          | nil => intro _; rfl
          | cons k rest ih =>
            intro init; simp only [List.foldl_cons]
            rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
            exact ih _
        exact hst (List.finRange s1) false
      rw [hfold _, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [fParWord]
      rw [Function.update_of_ne (fun h => hu (congrArg Fin.val h)),
        Function.update_of_ne (fun h => hu (congrArg Fin.val h))]
  have hf9_inv : Function.Involutive f9 := repPlacedWord_involutive (le_refl s2) ePar hePar_disj hfParWord_inv
  have hInv (x : Fin W_raw → Bool) : gFwd (gRev x) = x := by
    dsimp only [gFwd, gRev, Function.comp_apply]
    rw [hf9_inv, hf8_inv, hf7_inv, hf6_inv, hf5_inv, hf4_inv, hf3_inv, hf2_inv, hf1_inv]
  have hgFwd_fix_out (x : Fin W_raw → Bool) (q : Fin W_raw) (h1 : w ≤ q.val) (h2 : q.val < dataW) :
      gFwd x q = x q := by
    dsimp only [gFwd, Function.comp_apply]
    rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega), hf3_out _ _ (by omega),
      hf4_out _ _ (by omega), hf5_out _ _ (by omega), hf6_out _ _ (by omega),
      hf7_out _ _ (by omega), hf8_out _ _ (by omega), hf9_out _ _ (by omega)]
  have hgFwd_indep_out : ∀ x₁ x₂ : Fin W_raw → Bool,
      (∀ q : Fin W_raw, ¬ (w ≤ q.val ∧ q.val < dataW) → x₁ q = x₂ q) →
      ∀ q : Fin W_raw, ¬ (w ≤ q.val ∧ q.val < dataW) → gFwd x₁ q = gFwd x₂ q := by
    have i1 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f1 a q = f1 b q := fun a b hab q hq => by
      dsimp only [f1]; split_ifs with h
      · rw [hab q hq, hab ⟨h.choose.val, hlt_f1 h.choose⟩ (by dsimp only; omega)]
      · exact hab q hq
    have i2 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f2 a q = f2 b q := fun a b hab q hq => by
      dsimp only [f2, maskFlipWord]; rw [hab q hq]
    have i3 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f3 a q = f3 b q := fun a b hab q hq => by
      dsimp only [f3, repPlacedWord]; split_ifs with h
      · have hfn : (fun u : Fin subData => a (eSub h.choose.1 ⟨u.val, u.isLt.trans_le fitsSub⟩)) =
            (fun u : Fin subData => b (eSub h.choose.1 ⟨u.val, u.isLt.trans_le fitsSub⟩)) := by
          funext u; apply hab; rw [heSub_val]; dsimp only; split_ifs <;> omega
        rw [hfn]
      · exact hab q hq
    have i4 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f4 a q = f4 b q := fun a b hab q hq => by
      dsimp only [f4]; split_ifs with h
      · rw [hab q hq, hab _ (by dsimp only; omega)]
      · exact hab q hq
    have i5 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f5 a q = f5 b q := fun a b hab q hq => by
      dsimp only [f5, maskFlipWord]; rw [hab q hq]
    have i6 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f6 a q = f6 b q := fun a b hab q hq => by
      dsimp only [f6]; split_ifs with h
      · rw [hab q hq, hab _ (by dsimp only [toffA]; omega), hab _ (by dsimp only [toffB]; omega)]
      · exact hab q hq
    have i7 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f7 a q = f7 b q := fun a b hab q hq => by
      dsimp only [f7]; split_ifs with h
      · rw [hab q hq, hab _ (by dsimp only; omega)]
      · exact hab q hq
    have i8 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f8 a q = f8 b q := fun a b hab q hq => by
      dsimp only [f8]; split_ifs with h
      · rw [hab q hq, hab _ (by dsimp only [remCtrl]; omega)]
      · exact hab q hq
    have i9 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (w ≤ q.val ∧ q.val < dataW) → f9 a q = f9 b q := fun a b hab q hq => by
      dsimp only [f9, repPlacedWord]; split_ifs with h
      · have hfn : (fun u : Fin s2 => a (ePar h.choose.1 u)) = (fun u : Fin s2 => b (ePar h.choose.1 u)) := by
          funext u; apply hab; rw [hePar_val]; split_ifs <;> omega
        rw [hfn]
      · exact hab q hq
    intro x₁ x₂ h12 q hq
    dsimp only [gFwd, Function.comp_apply]
    have h9 := i9 x₁ x₂ h12
    have h8 := i8 (f9 x₁) (f9 x₂) h9
    have h7 := i7 (f8 (f9 x₁)) (f8 (f9 x₂)) h8
    have h6 := i6 (f7 (f8 (f9 x₁))) (f7 (f8 (f9 x₂))) h7
    have h5 := i5 (f6 (f7 (f8 (f9 x₁)))) (f6 (f7 (f8 (f9 x₂)))) h6
    have h4 := i4 (f5 (f6 (f7 (f8 (f9 x₁))))) (f5 (f6 (f7 (f8 (f9 x₂))))) h5
    have h3 := i3 (f4 (f5 (f6 (f7 (f8 (f9 x₁)))))) (f4 (f5 (f6 (f7 (f8 (f9 x₂)))))) h4
    have h2 := i2 (f3 (f4 (f5 (f6 (f7 (f8 (f9 x₁))))))) (f3 (f4 (f5 (f6 (f7 (f8 (f9 x₂))))))) h3
    exact i1 (f2 (f3 (f4 (f5 (f6 (f7 (f8 (f9 x₁)))))))) (f2 (f3 (f4 (f5 (f6 (f7 (f8 (f9 x₂)))))))) h2 q hq
  refine conjugate_cleanPrefix (inW := w) fitsRaw φ gFwd gRev f10 hInv
    hgFwd_fix_out hgFwd_indep_out hf10_only_out (boundedRemainderWord src)
    (fun v i hi => by dsimp only [boundedRemainderWord]; rw [dite_eq_right (by omega)]) ?_
  intro x hxc outIdx hout_ge
  exact rem_forward_trace src W_sub W_add W_raw fitsSub fitsAdd fitsRaw hW_raw
    eSub heSub_disj eAdd heSub_val heAdd_val
    f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 hf3_def hf10_def
    hf1_out hf2_out hf3_out hf4_out hf5_out hf6_out hf7_out hf8_out hf9_out
    (fun x j k _ _ => hf1_at x j k)
    (fun x k u _ => hf2_at x k u)
    (fun x k _ _ => hf4_at x k)
    (fun x k _ => hf5_at x k)
    (fun x k _ _ _ => hf6_at x k)
    (fun x k j _ _ => hf7_at x k j)
    (fun x j k _ _ => hf8_at x j k)
    (fun x j _ _ => hf9_at x j)
    x hxc outIdx hout_ge

private theorem remSubAddr_pair_inj (w s2 subCopyBase W_sub : ℕ)
    (fitsSub : 3 * (w + 2) ≤ W_sub)
    (k₁ k₂ : Fin s2) (a b : Fin W_sub)
    (hv :
      let w2 := w + 2; let subData := 3 * w2; let subScr := W_sub - subData
      let zeroPadBase := subCopyBase + w * s2
      let endBase := zeroPadBase + s2 * 2
      let diffBase := endBase + s2 * w2
      let subScrBase := diffBase + s2 * w2
      (if a.val < w then subCopyBase + a.val * s2 + k₁.val
       else if a.val < w2 then zeroPadBase + k₁.val * 2 + (a.val - w)
       else if a.val < 2 * w2 then endBase + k₁.val * w2 + (a.val - w2)
       else if a.val < subData then diffBase + k₁.val * w2 + (a.val - 2 * w2)
       else subScrBase + k₁.val * subScr + (a.val - subData)) =
      (if b.val < w then subCopyBase + b.val * s2 + k₂.val
       else if b.val < w2 then zeroPadBase + k₂.val * 2 + (b.val - w)
       else if b.val < 2 * w2 then endBase + k₂.val * w2 + (b.val - w2)
       else if b.val < subData then diffBase + k₂.val * w2 + (b.val - 2 * w2)
       else subScrBase + k₂.val * subScr + (b.val - subData))) :
    k₁ = k₂ ∧ a = b := by
  let w2 := w + 2; let subData := 3 * w2; let subScr := W_sub - subData
  let zeroPadBase := subCopyBase + w * s2
  let endBase := zeroPadBase + s2 * 2
  let diffBase := endBase + s2 * w2
  let subScrBase := diffBase + s2 * w2
  let subAddr (k u : ℕ) : ℕ :=
    if u < w then subCopyBase + u * s2 + k
    else if u < w2 then zeroPadBase + k * 2 + (u - w)
    else if u < 2 * w2 then endBase + k * w2 + (u - w2)
    else if u < subData then diffBase + k * w2 + (u - 2 * w2)
    else subScrBase + k * subScr + (u - subData)
  change subAddr k₁.val a.val = subAddr k₂.val b.val at hv
  have hk1 := k₁.isLt; have hk2 := k₂.isLt; have ha := a.isLt; have hb := b.isLt
  have hlt_zp (k : Fin s2) (u : Fin W_sub) (h : u.val < w) : subAddr k.val u.val < zeroPadBase := by
    dsimp only [subAddr]; rw [ite_eq_left h]
    have hm := Nat.mul_le_mul_right s2 h; rw [Nat.succ_mul] at hm; have := k.isLt; omega
  have hge_zp (k : Fin s2) (u : Fin W_sub) (h : ¬ u.val < w) : zeroPadBase ≤ subAddr k.val u.val := by
    dsimp only [subAddr]; rw [ite_eq_right h]; split_ifs <;> omega
  have hlt_eb (k : Fin s2) (u : Fin W_sub) (h : u.val < w2) : subAddr k.val u.val < endBase := by
    by_cases h0 : u.val < w
    · exact (hlt_zp k u h0).trans_le (by omega)
    · dsimp only [subAddr]; rw [ite_eq_right h0, ite_eq_left h]
      have hm := Nat.mul_le_mul_right 2 k.isLt; rw [Nat.succ_mul] at hm; omega
  have hge_eb (k : Fin s2) (u : Fin W_sub) (h : ¬ u.val < w2) : endBase ≤ subAddr k.val u.val := by
    dsimp only [subAddr]; rw [ite_eq_right (by omega), ite_eq_right h]; split_ifs <;> omega
  have hlt_db (k : Fin s2) (u : Fin W_sub) (h : u.val < 2 * w2) : subAddr k.val u.val < diffBase := by
    by_cases h0 : u.val < w2
    · exact (hlt_eb k u h0).trans_le (by omega)
    · dsimp only [subAddr]; rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_left h]
      have hm := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at hm; omega
  have hge_db (k : Fin s2) (u : Fin W_sub) (h : ¬ u.val < 2 * w2) : diffBase ≤ subAddr k.val u.val := by
    dsimp only [subAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
    split_ifs <;> omega
  have hlt_sb (k : Fin s2) (u : Fin W_sub) (h : u.val < subData) : subAddr k.val u.val < subScrBase := by
    by_cases h0 : u.val < 2 * w2
    · exact (hlt_db k u h0).trans_le (by omega)
    · dsimp only [subAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h0, ite_eq_left h]
      have hm := Nat.mul_le_mul_right w2 k.isLt; rw [Nat.succ_mul] at hm; omega
  have hge_sb (k : Fin s2) (u : Fin W_sub) (h : ¬ u.val < subData) : subScrBase ≤ subAddr k.val u.val := by
    dsimp only [subAddr]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; omega
  by_cases ha1 : a.val < w
  · have hb1 : b.val < w := by by_contra h; exact absurd (hv ▸ hlt_zp k₁ a ha1) (Nat.not_lt_of_ge (hge_zp k₂ b h))
    dsimp only [subAddr] at hv; rw [ite_eq_left ha1, ite_eq_left hb1] at hv
    have hrel : a.val * s2 + k₁.val = b.val * s2 + k₂.val := by omega
    have hmod := congrArg (· % s2) hrel; rw [Nat.mul_add_mod_of_lt hk1, Nat.mul_add_mod_of_lt hk2] at hmod
    have hdiv := congrArg (· / s2) hrel; rw [mul_add_div_right_eq hk1, mul_add_div_right_eq hk2] at hdiv
    exact ⟨Fin.ext hmod, Fin.ext hdiv⟩
  · by_cases ha2 : a.val < w2
    · have hb1 : ¬ b.val < w := fun h => absurd (hv.symm ▸ hlt_zp k₂ b h) (Nat.not_lt_of_ge (hge_zp k₁ a ha1))
      have hb2 : b.val < w2 := by by_contra h; exact absurd (hv ▸ hlt_eb k₁ a ha2) (Nat.not_lt_of_ge (hge_eb k₂ b h))
      dsimp only [subAddr] at hv; rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb1, ite_eq_left hb2] at hv
      have hrel : k₁.val * 2 + (a.val - w) = k₂.val * 2 + (b.val - w) := by omega
      have hdiv := congrArg (· / 2) hrel
      rw [mul_add_div_right_eq (show a.val - w < 2 by omega), mul_add_div_right_eq (show b.val - w < 2 by omega)] at hdiv
      have hmod := congrArg (· % 2) hrel
      rw [Nat.mul_add_mod_of_lt (show a.val - w < 2 by omega), Nat.mul_add_mod_of_lt (show b.val - w < 2 by omega)] at hmod
      exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩
    · by_cases ha3 : a.val < 2 * w2
      · have hb2 : ¬ b.val < w2 := fun h => absurd (hv.symm ▸ hlt_eb k₂ b h) (Nat.not_lt_of_ge (hge_eb k₁ a ha2))
        have hb3 : b.val < 2 * w2 := by by_contra h; exact absurd (hv ▸ hlt_db k₁ a ha3) (Nat.not_lt_of_ge (hge_db k₂ b h))
        dsimp only [subAddr] at hv
        rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left ha3, ite_eq_right (by omega), ite_eq_right hb2, ite_eq_left hb3] at hv
        have hrel : k₁.val * w2 + (a.val - w2) = k₂.val * w2 + (b.val - w2) := by omega
        have hdiv := congrArg (· / w2) hrel
        rw [mul_add_div_right_eq (show a.val - w2 < w2 by omega), mul_add_div_right_eq (show b.val - w2 < w2 by omega)] at hdiv
        have hmod := congrArg (· % w2) hrel
        rw [Nat.mul_add_mod_of_lt (show a.val - w2 < w2 by omega), Nat.mul_add_mod_of_lt (show b.val - w2 < w2 by omega)] at hmod
        exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩
      · by_cases ha4 : a.val < subData
        · have hb3 : ¬ b.val < 2 * w2 := fun h => absurd (hv.symm ▸ hlt_db k₂ b h) (Nat.not_lt_of_ge (hge_db k₁ a ha3))
          have hb4 : b.val < subData := by by_contra h; exact absurd (hv ▸ hlt_sb k₁ a ha4) (Nat.not_lt_of_ge (hge_sb k₂ b h))
          dsimp only [subAddr] at hv
          rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right ha3, ite_eq_left ha4,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb3, ite_eq_left hb4] at hv
          have hrel : k₁.val * w2 + (a.val - 2 * w2) = k₂.val * w2 + (b.val - 2 * w2) := by omega
          have hdiv := congrArg (· / w2) hrel
          rw [mul_add_div_right_eq (show a.val - 2 * w2 < w2 by omega), mul_add_div_right_eq (show b.val - 2 * w2 < w2 by omega)] at hdiv
          have hmod := congrArg (· % w2) hrel
          rw [Nat.mul_add_mod_of_lt (show a.val - 2 * w2 < w2 by omega), Nat.mul_add_mod_of_lt (show b.val - 2 * w2 < w2 by omega)] at hmod
          exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩
        · have hb4 : ¬ b.val < subData := fun h => absurd (hv.symm ▸ hlt_sb k₂ b h) (Nat.not_lt_of_ge (hge_sb k₁ a ha4))
          dsimp only [subAddr] at hv
          rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right ha3, ite_eq_right ha4,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb4] at hv
          have hrel : k₁.val * subScr + (a.val - subData) = k₂.val * subScr + (b.val - subData) := by omega
          have hdiv := congrArg (· / subScr) hrel
          rw [mul_add_div_right_eq (show a.val - subData < subScr by omega), mul_add_div_right_eq (show b.val - subData < subScr by omega)] at hdiv
          have hmod := congrArg (· % subScr) hrel
          rw [Nat.mul_add_mod_of_lt (show a.val - subData < subScr by omega), Nat.mul_add_mod_of_lt (show b.val - subData < subScr by omega)] at hmod
          exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩

set_option maxHeartbeats 1200000 in
theorem emitBoundedRemainder_exact (src : Source) :
    ∃ (W : ℕ) (fits : subtotalWordWidth src + src.residueWidth ≤ W)
      (p : Program (Fin W)),
      read (emitBoundedRemainder.output src.tape).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (src.tape.length + 2) ^ emitBoundedRemainder.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (subtotalWordWidth src + src.residueWidth)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ boundedRemainderWord src) := by
  let t := src.tape
  let s := sourceArms src
  let s1 := s + 1
  let s2 := s + 2
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let w1 := w + 1
  let w2 := w + 2
  let pad1 := src.paddedWidth + 1
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  -- Queries matching `emitBoundedRemainder` (reusing named `rem_*` constants for O(1) kernel defeq)
  let sQ := srcArmsQ
  let s1Q := rem_s1Q
  let s2Q := rem_s2Q
  let nQ := srcResWidthQ
  let wQ := srcSubtotalWidthQ
  let w1Q := rem_w1Q
  let w2Q := rem_w2Q
  let pad1Q := rem_pad1Q
  have hsQ (i : ℕ) : sQ.eval t i = s := srcArmsQ_eval src i
  have hs1Q (i : ℕ) : s1Q.eval t i = s1 := by rw [show s1Q = addQ sQ (smallQuery 1) from rfl, addQ_eval, hsQ, smallQuery_eval]
  have hs2Q (i : ℕ) : s2Q.eval t i = s2 := by rw [show s2Q = addQ sQ (smallQuery 2) from rfl, addQ_eval, hsQ, smallQuery_eval]
  have hnQ (i : ℕ) : nQ.eval t i = n := srcResWidthQ_eval src i
  have hwQ (i : ℕ) : wQ.eval t i = w := srcSubtotalWidthQ_eval src i
  have hw1Q (i : ℕ) : w1Q.eval t i = w1 := by rw [show w1Q = addQ wQ (smallQuery 1) from rfl, addQ_eval, hwQ, smallQuery_eval]
  have hw2Q (i : ℕ) : w2Q.eval t i = w2 := by rw [show w2Q = addQ wQ (smallQuery 2) from rfl, addQ_eval, hwQ, smallQuery_eval]
  have hpad1Q (i : ℕ) : pad1Q.eval t i = pad1 := by rw [show pad1Q = addQ srcPaddedWidthQ (smallQuery 1) from rfl, addQ_eval, srcPaddedWidthQ_eval, smallQuery_eval]
  let subW2 := rem_subW2
  let parS1 := rem_parS1
  let addN := rem_addN
  -- Decode the 3 sub-circuits
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, hdropSub, hSub_act⟩ :=
    emitSubtractor_exact w2Q t (hw2Q 0)
  obtain ⟨clSub, hbytesSub, hdropSub2⟩ := decodedWidthSource subW2 t pSub hSub_read
  have hWsub : (declaredCircuitWidth subW2).eval t 0 = W_sub :=
    declaredCircuitWidth_coded subW2 t ⟨W_sub, clSub⟩ hbytesSub 0
  obtain ⟨pPar, hPar_read, hPar_dep, hdropPar, hPar_act⟩ :=
    emitParityFanin_read s2Q (smallQuery 0) (smallQuery 1) s1Q t
      (W := s2) (tgt := 0) (base := 1) (len := s1)
      (hs2Q 0) (smallQuery_eval 0 t 0) (smallQuery_eval 1 t 0) (hs1Q 0)
      (by omega) (by omega) (by omega)
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, hdropAdd, hAdd_act⟩ :=
    emitAdder_exact nQ t (hnQ 0)
  obtain ⟨clAdd, hbytesAdd, hdropAdd2⟩ := decodedWidthSource addN t pAdd hAdd_read
  have hWadd : (declaredCircuitWidth addN).eval t 0 = W_add :=
    declaredCircuitWidth_coded addN t ⟨W_add, clAdd⟩ hbytesAdd 0
  clear hdropSub hdropSub2 hbytesSub clSub hdropPar hdropAdd hdropAdd2 hbytesAdd clAdd
  -- Wire layout constants
  let subData := 3 * w2
  let subScr := W_sub - subData
  let addData := 3 * n
  let addScr := W_add - addData
  let dataW := w + n
  let subCopyBase := dataW
  let zeroPadBase := subCopyBase + w * s2
  let endBase := zeroPadBase + s2 * 2
  let diffBase := endBase + s2 * w2
  let subScrBase := diffBase + s2 * w2
  let ltCopyBase := subScrBase + s2 * subScr
  let flagBase := ltCopyBase + s1
  let flagCopyBase := flagBase + s1
  let maskedRemBase := flagCopyBase + s1 * n
  let corrBase := maskedRemBase + n * s1
  let addScrBase := corrBase + n
  let W_raw := addScrBase + addScr
  let totalRem := s1 * n
  have htotalRem_eq : n * s1 = totalRem := Nat.mul_comm n s1
  -- Query abbreviations (reusing named `rem_*` constants!)
  let W_sub_Q := rem_W_sub_Q
  let W_add_Q := rem_W_add_Q
  let subData_Q := rem_subData_Q
  let subScr_Q := rem_subScr_Q
  let addData_Q := rem_addData_Q
  let addScr_Q := rem_addScr_Q
  let dataW_Q := rem_dataW_Q
  let subCopyBase_Q := rem_subCopyBase_Q
  let zeroPadBase_Q := rem_zeroPadBase_Q
  let endBase_Q := rem_endBase_Q
  let diffBase_Q := rem_diffBase_Q
  let subScrBase_Q := rem_subScrBase_Q
  let ltCopyBase_Q := rem_ltCopyBase_Q
  let flagBase_Q := rem_flagBase_Q
  let flagCopyBase_Q := rem_flagCopyBase_Q
  let maskedRemBase_Q := rem_maskedRemBase_Q
  let corrBase_Q := rem_corrBase_Q
  let addScrBase_Q := rem_addScrBase_Q
  let W_raw_Q := rem_W_raw_Q
  let twoW2_Q := rem_twoW2_Q
  let totalRem_Q := rem_totalRem_Q
  let twoN_Q := rem_twoN_Q
  have hW_sub_Q (i : ℕ) : W_sub_Q.eval t i = W_sub := (constQ_eval _ t i).trans hWsub
  have hW_add_Q (i : ℕ) : W_add_Q.eval t i = W_add := (constQ_eval _ t i).trans hWadd
  have hsubData_Q (i : ℕ) : subData_Q.eval t i = subData := by rw [show subData_Q = mulQ (smallQuery 3) w2Q from rfl, mulQ_eval, smallQuery_eval, hw2Q]
  have hsubScr_Q (i : ℕ) : subScr_Q.eval t i = subScr := by rw [show subScr_Q = subQ W_sub_Q subData_Q from rfl, subQ_eval, hW_sub_Q, hsubData_Q]
  have haddData_Q (i : ℕ) : addData_Q.eval t i = addData := by rw [show addData_Q = mulQ (smallQuery 3) nQ from rfl, mulQ_eval, smallQuery_eval, hnQ]
  have haddScr_Q (i : ℕ) : addScr_Q.eval t i = addScr := by rw [show addScr_Q = subQ W_add_Q addData_Q from rfl, subQ_eval, hW_add_Q, haddData_Q]
  have hdataW_Q (i : ℕ) : dataW_Q.eval t i = dataW := by rw [show dataW_Q = addQ wQ nQ from rfl, addQ_eval, hwQ, hnQ]
  have hsubCopyBase_Q (i : ℕ) : subCopyBase_Q.eval t i = subCopyBase := hdataW_Q i
  have hzeroPadBase_Q (i : ℕ) : zeroPadBase_Q.eval t i = zeroPadBase := by rw [show zeroPadBase_Q = addQ subCopyBase_Q (mulQ wQ s2Q) from rfl, addQ_eval, hsubCopyBase_Q, mulQ_eval, hwQ, hs2Q]
  have hendBase_Q (i : ℕ) : endBase_Q.eval t i = endBase := by rw [show endBase_Q = addQ zeroPadBase_Q (mulQ s2Q (smallQuery 2)) from rfl, addQ_eval, hzeroPadBase_Q, mulQ_eval, hs2Q, smallQuery_eval]
  have hdiffBase_Q (i : ℕ) : diffBase_Q.eval t i = diffBase := by rw [show diffBase_Q = addQ endBase_Q (mulQ s2Q w2Q) from rfl, addQ_eval, hendBase_Q, mulQ_eval, hs2Q, hw2Q]
  have hsubScrBase_Q (i : ℕ) : subScrBase_Q.eval t i = subScrBase := by rw [show subScrBase_Q = addQ diffBase_Q (mulQ s2Q w2Q) from rfl, addQ_eval, hdiffBase_Q, mulQ_eval, hs2Q, hw2Q]
  have hltCopyBase_Q (i : ℕ) : ltCopyBase_Q.eval t i = ltCopyBase := by rw [show ltCopyBase_Q = addQ subScrBase_Q (mulQ s2Q subScr_Q) from rfl, addQ_eval, hsubScrBase_Q, mulQ_eval, hs2Q, hsubScr_Q]
  have hflagBase_Q (i : ℕ) : flagBase_Q.eval t i = flagBase := by rw [show flagBase_Q = addQ ltCopyBase_Q s1Q from rfl, addQ_eval, hltCopyBase_Q, hs1Q]
  have hflagCopyBase_Q (i : ℕ) : flagCopyBase_Q.eval t i = flagCopyBase := by rw [show flagCopyBase_Q = addQ flagBase_Q s1Q from rfl, addQ_eval, hflagBase_Q, hs1Q]
  have hmaskedRemBase_Q (i : ℕ) : maskedRemBase_Q.eval t i = maskedRemBase := by rw [show maskedRemBase_Q = addQ flagCopyBase_Q (mulQ s1Q nQ) from rfl, addQ_eval, hflagCopyBase_Q, mulQ_eval, hs1Q, hnQ]
  have hcorrBase_Q (i : ℕ) : corrBase_Q.eval t i = corrBase := by rw [show corrBase_Q = addQ maskedRemBase_Q (mulQ nQ s1Q) from rfl, addQ_eval, hmaskedRemBase_Q, mulQ_eval, hnQ, hs1Q]
  have haddScrBase_Q (i : ℕ) : addScrBase_Q.eval t i = addScrBase := by rw [show addScrBase_Q = addQ corrBase_Q nQ from rfl, addQ_eval, hcorrBase_Q, hnQ]
  have hW_eval (i : ℕ) : W_raw_Q.eval t i = W_raw := by rw [show W_raw_Q = addQ addScrBase_Q addScr_Q from rfl, addQ_eval, haddScrBase_Q, haddScr_Q]
  have htwoW2_Q (i : ℕ) : twoW2_Q.eval t i = 2 * w2 := by rw [show twoW2_Q = mulQ (smallQuery 2) w2Q from rfl, mulQ_eval, smallQuery_eval, hw2Q]
  have htotalRem_Q (i : ℕ) : totalRem_Q.eval t i = totalRem := by rw [show totalRem_Q = mulQ s1Q nQ from rfl, mulQ_eval, hs1Q, hnQ]
  have htwoN_Q (i : ℕ) : twoN_Q.eval t i = 2 * n := by rw [show twoN_Q = mulQ (smallQuery 2) nQ from rfl, mulQ_eval, smallQuery_eval, hnQ]
  have hW_0 : W_raw_Q.eval t 0 = W_raw := hW_eval 0
  -- Decode Step 1: `tFanSub`
  obtain ⟨lFanSub, hFanSub_read, hdrop1, hFanSub_act⟩ := emitRangeFanout_read W_raw_Q wQ id
    (fun j => addQ subCopyBase_Q (mulQ j s2Q)) (fun _ => s2Q) t
    (fun j => j) (fun j => subCopyBase + j * s2) (fun _ => s2) hW_0 (hwQ 0) (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hs2Q, hsubCopyBase_Q])
    (fun _ i _ => hs2Q i)
    (fun j hj => by omega)
    (fun j hj => by have h1 := Nat.mul_le_mul_right s2 hj; rw [Nat.succ_mul] at h1; omega)
    (fun j hj => by omega)
    (fun j₁ j₂ h1 h2 hne => ⟨hne, by omega, by omega, fun q ⟨ha, hb, hc, hd⟩ => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h := Nat.mul_le_mul_right s2 hlt; rw [Nat.succ_mul] at h; omega
      · have h := Nat.mul_le_mul_right s2 hgt; rw [Nat.succ_mul] at h; omega⟩)
  clear hdrop1
  -- Decode Step 2: `tLoadEnd`
  let endMaskFn : Fin W_raw → Bool := fun q =>
    if endBase ≤ q.val ∧ q.val < diffBase then
      endpointBitFn src ((q.val - endBase) / w2) ((q.val - endBase) % w2)
    else false
  obtain ⟨pLoadEnd, hLoadEnd_read, hLoadEnd_dep, hdrop2, hLoadEnd_act⟩ :=
    emitMaskX_read W_raw_Q rem_endMaskQ t endMaskFn hW_0
      (fun gQ i hg => by
        simp only [rem_endMaskQ, chooseLtQ_eval, smallQuery_eval,
          show rem_endBase_Q.eval t i = endBase from hendBase_Q i,
          show rem_diffBase_Q.eval t i = diffBase from hdiffBase_Q i, endMaskFn]
        by_cases h1 : gQ.eval t i < endBase
        · rw [ite_eq_left h1, ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right h1]
          by_cases h2 : gQ.eval t i < diffBase
          · rw [ite_eq_left h2, ite_eq_left (by omega), bit0Q_eval]
            change ((sourceEndpointBit.eval t _).testBit 0).toNat = _
            simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, subQ_eval,
              show rem_w2Q.eval t i = w2 from hw2Q i,
              show rem_pad1Q.eval t i = pad1 from hpad1Q i,
              show rem_endBase_Q.eval t i = endBase from hendBase_Q i]; rfl
          · rw [ite_eq_right h2, ite_eq_right (by omega)]; rfl)
  clear hdrop2
  -- Decode Step 3: `tSubBank`
  let subAddr (k u : ℕ) : ℕ :=
    if u < w then subCopyBase + u * s2 + k
    else if u < w2 then zeroPadBase + k * 2 + (u - w)
    else if u < 2 * w2 then endBase + k * w2 + (u - w2)
    else if u < subData then diffBase + k * w2 + (u - 2 * w2)
    else subScrBase + k * subScr + (u - subData)
  have hsub_lt (k : Fin s2) (u : Fin W_sub) : subAddr k.val u.val < W_raw := by
    dsimp only [subAddr]; have hu := u.isLt; have hk := k.isLt
    split_ifs with h1 h2 h3 h4
    · have h := Nat.mul_le_mul_right s2 h1; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right 2 hk; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right w2 hk; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right w2 hk; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right subScr hk; rw [Nat.succ_mul] at h; omega
  let eSub (k : Fin s2) : Fin W_sub ↪ Fin W_raw :=
    ⟨fun u => ⟨subAddr k.val u.val, hsub_lt k u⟩, fun a b hab =>
      (remSubAddr_pair_inj w s2 subCopyBase W_sub fitsSub k k a b (congrArg Fin.val hab)).2⟩
  have heSub_disj : ∀ k₁ k₂ : Fin s2, k₁ ≠ k₂ → ∀ a b, eSub k₁ a ≠ eSub k₂ b :=
    fun k₁ k₂ hne a b heq => hne (remSubAddr_pair_inj w s2 subCopyBase W_sub fitsSub k₁ k₂ a b (congrArg Fin.val heq)).1
  obtain ⟨hSubBank_read, hdrop3⟩ := replicateCircuit_read_of_read s2Q subW2 W_raw_Q rem_subPort t
    subAddr pSub eSub heSub_disj hSub_read (hs2Q 0) hW_0
    (fun sQ' uQ i _ => by
      simp only [rem_subPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        show rem_s2Q.eval t i = s2 from hs2Q i,
        show srcSubtotalWidthQ.eval t i = w from hwQ i,
        show rem_w2Q.eval t i = w2 from hw2Q i,
        show rem_subData_Q.eval t i = subData from hsubData_Q i,
        show rem_subScr_Q.eval t i = subScr from hsubScr_Q i,
        show rem_twoW2_Q.eval t i = 2 * w2 from htwoW2_Q i,
        show rem_subCopyBase_Q.eval t i = subCopyBase from hsubCopyBase_Q i,
        show rem_zeroPadBase_Q.eval t i = zeroPadBase from hzeroPadBase_Q i,
        show rem_endBase_Q.eval t i = endBase from hendBase_Q i,
        show rem_diffBase_Q.eval t i = diffBase from hdiffBase_Q i,
        show rem_subScrBase_Q.eval t i = subScrBase from hsubScrBase_Q i, subAddr, Nat.add_assoc])
    (fun _ _ => rfl)
  clear hdrop3
  -- Decode Step 4: `tCopyLt`
  obtain ⟨pCopyLt, hCopyLt_read, hCopyLt_dep, hdrop4, hCopyLt_act⟩ :=
    emitCNOTClock_action W_raw_Q s1Q
      (fun k => addQ diffBase_Q (addQ (mulQ k w2Q) w1Q))
      (fun k => addQ ltCopyBase_Q k) (fun _ => smallQuery 1) t
      (fun k => diffBase + k * w2 + w1) (fun k => ltCopyBase + k) (fun _ => true)
      hW_0 (hs1Q 0)
      (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hw1Q, hw2Q, hdiffBase_Q, Nat.add_assoc])
      (fun gQ i _ => by simp only [addQ_eval, hltCopyBase_Q])
      (fun _ i _ => by rw [smallQuery_eval]; rfl)
      (fun k hk => by have h1 := Nat.mul_le_mul_right w2 (show k < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1; omega)
      (fun k hk => by omega)
      (fun k hk => by have h1 := Nat.mul_le_mul_right w2 (show k < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1; omega)
      (fun k₁ k₂ hk1 hk2 hne =>
        have h1 := Nat.mul_le_mul_right w2 (show k₁ < s2 by dsimp only [s1, s2] at *; omega)
        have h2 := Nat.mul_le_mul_right w2 (show k₂ < s2 by dsimp only [s1, s2] at *; omega)
        ⟨fun heq => hne (Nat.eq_of_mul_eq_mul_right (show 0 < w2 by omega) (by omega)),
         by rw [Nat.succ_mul] at h1; omega,
         by rw [Nat.succ_mul] at h2; omega,
         by omega⟩)
  clear hdrop4
  -- Decode Step 5: `tFlipLt`
  let flipLtFn : Fin W_raw → Bool := fun q => decide (ltCopyBase ≤ q.val ∧ q.val < flagBase)
  obtain ⟨pFlipLt, hFlipLt_read, hFlipLt_dep, hdrop5, hFlipLt_act⟩ :=
    emitMaskX_read W_raw_Q rem_flipLtMaskQ t flipLtFn hW_0
      (fun gQ i hg => by
        simp only [rem_flipLtMaskQ, chooseLtQ_eval, smallQuery_eval,
          show rem_ltCopyBase_Q.eval t i = ltCopyBase from hltCopyBase_Q i,
          show rem_flagBase_Q.eval t i = flagBase from hflagBase_Q i, flipLtFn]
        by_cases h1 : gQ.eval t i < ltCopyBase
        · rw [ite_eq_left h1, decide_eq_false (by omega)]; rfl
        · rw [ite_eq_right h1]
          by_cases h2 : gQ.eval t i < flagBase
          · rw [ite_eq_left h2, decide_eq_true (by omega)]; rfl
          · rw [ite_eq_right h2, decide_eq_false (by omega)]; rfl)
  clear hdrop5
  -- Decode Step 6: `tToff`
  let toffA (k : ℕ) : ℕ := ltCopyBase + k
  let toffB (k : ℕ) : ℕ := diffBase + (k + 1) * w2 + w1
  let toffT (k : ℕ) : ℕ := flagBase + k
  obtain ⟨pToff, hToff_read, hToff_dep, hdrop6, hToff_act⟩ :=
    emitToffoliBank_read W_raw_Q s1Q
      (fun k => addQ ltCopyBase_Q k)
      (fun k => addQ diffBase_Q (addQ (mulQ (addQ k (smallQuery 1)) w2Q) w1Q))
      (fun k => addQ flagBase_Q k) t toffA toffB toffT hW_0 (hs1Q 0)
      (fun sQ' i _ => by simp only [addQ_eval, hltCopyBase_Q, toffA])
      (fun sQ' i _ => by simp only [addQ_eval, mulQ_eval, smallQuery_eval, hw1Q, hw2Q, hdiffBase_Q, toffB, Nat.add_assoc])
      (fun sQ' i _ => by simp only [addQ_eval, hflagBase_Q, toffT])
      (fun k hk => by dsimp only [toffA]; omega)
      (fun k hk => by
        have h1 := Nat.mul_le_mul_right w2 (show k + 1 < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1
        dsimp only [toffB]; omega)
      (fun k hk => by dsimp only [toffT]; omega)
      (fun k hk => by
        have h1 := Nat.mul_le_mul_right w2 (show k + 1 < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1
        dsimp only [toffA, toffB, toffT]; omega)
      (fun k₁ k₂ hk1 hk2 hne x hx => by
        have h1 := Nat.mul_le_mul_right w2 (show k₁ + 1 < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right w2 (show k₂ + 1 < s2 by dsimp only [s1, s2] at *; omega); rw [Nat.succ_mul] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rintro (h | h | h) <;> rcases hx with rfl | rfl | rfl
        all_goals dsimp only [toffA, toffB, toffT] at h
        all_goals try omega
        · have heq := Nat.eq_of_mul_eq_mul_right (show 0 < w2 by omega) (show (k₁ + 1) * w2 = (k₂ + 1) * w2 by omega)
          exact hne (by omega))
  clear hdrop6
  -- Decode Step 7: `tFanFlag`
  obtain ⟨lFanFlag, hFanFlag_read, hdrop7, hFanFlag_act⟩ := emitRangeFanout_read W_raw_Q s1Q
    (fun k => addQ flagBase_Q k) (fun k => addQ flagCopyBase_Q (mulQ k nQ)) (fun _ => nQ) t
    (fun k => flagBase + k) (fun k => flagCopyBase + k * n) (fun _ => n) hW_0 (hs1Q 0)
    (fun gQ i _ => by simp only [addQ_eval, hflagBase_Q])
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hnQ, hflagCopyBase_Q])
    (fun _ i _ => hnQ i)
    (fun k hk => by omega)
    (fun k hk => by have h1 := Nat.mul_le_mul_right n hk; rw [Nat.succ_mul] at h1; omega)
    (fun k hk => by omega)
    (fun k₁ k₂ h1 h2 hne => ⟨by omega, by omega, by omega, fun q ⟨ha, hb, hc, hd⟩ => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h := Nat.mul_le_mul_right n hlt; rw [Nat.succ_mul] at h; omega
      · have h := Nat.mul_le_mul_right n hgt; rw [Nat.succ_mul] at h; omega⟩)
  clear hdrop7
  -- Decode Step 8: `tMaskRem`
  let remCtrl (g : ℕ) : ℕ := flagCopyBase + g
  let remTgt (g : ℕ) : ℕ := maskedRemBase + (g % n) * s1 + g / n
  let remAct (g : ℕ) : Bool := remainderBitFn src (g / n) (g % n)
  have hremTgt_inj : ∀ g₁ g₂, g₁ < totalRem → g₂ < totalRem → remTgt g₁ = remTgt g₂ → g₁ = g₂ := by
    intro g₁ g₂ hg1 hg2 heq
    have hn_pos : 0 < n := pos_right_mul hg1
    have hk1 : g₁ / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr hg1
    have hk2 : g₂ / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr hg2
    have hrel : (g₁ % n) * s1 + g₁ / n = (g₂ % n) * s1 + g₂ / n := by dsimp only [remTgt] at heq; omega
    have hmod := congrArg (· % s1) hrel
    rw [Nat.mul_add_mod_of_lt hk1, Nat.mul_add_mod_of_lt hk2] at hmod
    have hdiv := congrArg (· / s1) hrel
    rw [mul_add_div_right_eq hk1, mul_add_div_right_eq hk2] at hdiv
    rw [← Nat.div_add_mod' g₁ n, ← Nat.div_add_mod' g₂ n, hmod, hdiv]
  obtain ⟨pMaskRem, hMaskRem_read, hMaskRem_dep, hdrop8, hMaskRem_act⟩ :=
    emitCNOTClock_action W_raw_Q totalRem_Q
      (fun g => addQ flagCopyBase_Q g)
      (fun g => addQ maskedRemBase_Q (addQ (mulQ (modQ g nQ) s1Q) (divQ g nQ)))
      (fun g => bit0Q (.reindex sourceRemainderBit (addQ (mulQ (divQ g nQ) pad1Q) (modQ g nQ))))
      t remCtrl remTgt remAct hW_0 (htotalRem_Q 0)
      (fun gQ i _ => by simp only [addQ_eval, hflagCopyBase_Q, remCtrl])
      (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, hs1Q, hnQ, hmaskedRemBase_Q, remTgt, Nat.add_assoc])
      (fun gQ i _ => by
        rw [bit0Q_eval]
        change ((sourceRemainderBit.eval t _).testBit 0).toNat = _
        simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, hnQ, hpad1Q]; rfl)
      (fun g hg => by dsimp only [remCtrl]; omega)
      (fun g hg => by
        have hn_pos : 0 < n := pos_right_mul hg
        have hk : g / n < s1 := (Nat.div_lt_iff_lt_mul hn_pos).mpr hg
        have hj : g % n < n := Nat.mod_lt _ hn_pos
        have h1 := Nat.mul_le_mul_right s1 hj; rw [Nat.succ_mul] at h1
        have hlt : remTgt g < corrBase := by
          dsimp only [remTgt]; rw [Nat.add_assoc]
          exact Nat.add_lt_add_left ((Nat.add_lt_add_left hk _).trans_le h1) maskedRemBase
        omega)
      (fun g hg => Nat.ne_of_lt ((show remCtrl g < maskedRemBase by dsimp only [remCtrl]; omega).trans_le
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
      (fun g₁ g₂ hg1 hg2 hne =>
        ⟨by dsimp only [remCtrl]; omega,
         Nat.ne_of_lt ((show remCtrl g₁ < maskedRemBase by dsimp only [remCtrl]; omega).trans_le
           ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))),
         (Nat.ne_of_lt ((show remCtrl g₂ < maskedRemBase by dsimp only [remCtrl]; omega).trans_le
           ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).symm,
         fun heq => hne (hremTgt_inj g₁ g₂ hg1 hg2 heq)⟩)
  clear hdrop8
  -- Decode Step 9: `tParCorr`
  let parAddr (j u : ℕ) : ℕ := if u = 0 then corrBase + j else maskedRemBase + j * s1 + (u - 1)
  have hpar_lt (j : Fin n) (u : Fin s2) : parAddr j.val u.val < W_raw := by
    dsimp only [parAddr]; split_ifs with h0
    · have := j.isLt; omega
    · have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1; have := u.isLt; omega
  let ePar (j : Fin n) : Fin s2 ↪ Fin W_raw :=
    ⟨fun u => ⟨parAddr j.val u.val, hpar_lt j u⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [parAddr] at hv
      have h1 := Nat.mul_le_mul_right s1 j.isLt; rw [Nat.succ_mul] at h1
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  have hePar_disj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ a b, ePar j₁ a ≠ ePar j₂ b := by
    intro j₁ j₂ hne a b heq
    have hv := congrArg Fin.val heq; dsimp only [Function.Embedding.coeFn_mk, ePar, parAddr] at hv
    have h1 := Nat.mul_le_mul_right s1 j₁.isLt; rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right s1 j₂.isLt; rw [Nat.succ_mul] at h2
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hv with ha0 hb0 hb1
    · exact hne (Fin.ext (by omega))
    · omega
    · omega
    · have hrel : j₁.val * s1 + (a.val - 1) = j₂.val * s1 + (b.val - 1) := by omega
      have hdiv := congrArg (· / s1) hrel
      rw [mul_add_div_right_eq (show a.val - 1 < s1 by omega), mul_add_div_right_eq (show b.val - 1 < s1 by omega)] at hdiv
      exact hne (Fin.ext hdiv)
  obtain ⟨hParCorr_read, hdrop9⟩ := replicateCircuit_read_of_read nQ parS1 W_raw_Q rem_parPort t
    parAddr pPar ePar hePar_disj hPar_read (hnQ 0) hW_0
    (fun jQ uQ i _ => by
      simp only [rem_parPort, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        show rem_s1Q.eval t i = s1 from hs1Q i,
        show rem_maskedRemBase_Q.eval t i = maskedRemBase from hmaskedRemBase_Q i,
        show rem_corrBase_Q.eval t i = corrBase from hcorrBase_Q i, parAddr, Nat.add_assoc])
    (fun _ _ => rfl)
  clear hdrop9
  -- Decode Step 10: `tAddOut`
  let addAddr (u : ℕ) : ℕ :=
    if u < n then u
    else if u < 2 * n then corrBase + (u - n)
    else if u < addData then w + (u - 2 * n)
    else if u < W_add then addScrBase + (u - addData)
    else 0
  let eAdd : Fin W_add ↪ Fin W_raw :=
    ⟨fun u => ⟨addAddr u.val, by dsimp only [addAddr]; have := u.isLt; split_ifs <;> omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [addAddr] at hv
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hAddOut_read, hdrop10⟩ := routeCircuit_read_of_read addN W_raw_Q rem_addPort t
    addAddr pAdd eAdd hAdd_read hW_eval
    (fun uQ i => by
      simp only [rem_addPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show srcResWidthQ.eval t i = n from hnQ i,
        show srcSubtotalWidthQ.eval t i = w from hwQ i,
        show rem_W_add_Q.eval t i = W_add from hW_add_Q i,
        show rem_addData_Q.eval t i = addData from haddData_Q i,
        show rem_twoN_Q.eval t i = 2 * n from htwoN_Q i,
        show rem_corrBase_Q.eval t i = corrBase from hcorrBase_Q i,
        show rem_addScrBase_Q.eval t i = addScrBase from haddScrBase_Q i, addAddr])
    (fun _ => rfl) (fun u => by dsimp only [addAddr]; split_ifs <;> omega)
  clear hdrop10
  -- Assemble `pRaw`
  let pFanSub : Program (Fin W_raw) := [lFanSub]
  let pSubBank := repProgram eSub heSub_disj pSub
  let pFanFlag : Program (Fin W_raw) := [lFanFlag]
  let pParCorr := repProgram ePar hePar_disj pPar
  let pAddOut := pAdd.map (Layer.rename eAdd)
  let pRaw := pFanSub ++ (pLoadEnd ++ (pSubBank ++ (pCopyLt ++ (pFlipLt ++ (pToff ++ (pFanFlag ++
    (pMaskRem ++ (pParCorr ++ (pAddOut ++ (pParCorr ++ (pMaskRem ++ (pFanFlag ++ (pToff ++
      (pFlipLt ++ (pCopyLt ++ (pSubBank ++ (pLoadEnd ++ pFanSub)))))))))))))))))
  have h1_read : read (rem_tFanSub.output t).toList = some ⟨W_raw, pFanSub⟩ := by
    rw [show rem_tFanSub = emitRangeFanout W_raw_Q wQ id
      (fun j => addQ subCopyBase_Q (mulQ j s2Q)) (fun _ => s2Q) from rfl]; exact hFanSub_read
  have h2_read : read (rem_tLoadEnd.output t).toList = some ⟨W_raw, pLoadEnd⟩ := by
    rw [show rem_tLoadEnd = emitMaskX W_raw_Q rem_endMaskQ from rfl]; exact hLoadEnd_read
  have h3_read : read (rem_tSubBank.output t).toList = some ⟨W_raw, pSubBank⟩ := by
    rw [show rem_tSubBank = replicateCircuit s2Q subW2 W_raw_Q rem_subPort from rfl]; exact hSubBank_read
  have h4_read : read (rem_tCopyLt.output t).toList = some ⟨W_raw, pCopyLt⟩ := by
    rw [show rem_tCopyLt = emitCNOTClock W_raw_Q s1Q
      (fun k => addQ diffBase_Q (addQ (mulQ k w2Q) w1Q))
      (fun k => addQ ltCopyBase_Q k) (fun _ => smallQuery 1) from rfl]; exact hCopyLt_read
  have h5_read : read (rem_tFlipLt.output t).toList = some ⟨W_raw, pFlipLt⟩ := by
    rw [show rem_tFlipLt = emitMaskX W_raw_Q rem_flipLtMaskQ from rfl]; exact hFlipLt_read
  have h6_read : read (rem_tToff.output t).toList = some ⟨W_raw, pToff⟩ := by
    rw [show rem_tToff = emitToffoliBank W_raw_Q s1Q
      (fun k => addQ ltCopyBase_Q k)
      (fun k => addQ diffBase_Q (addQ (mulQ (addQ k (smallQuery 1)) w2Q) w1Q))
      (fun k => addQ flagBase_Q k) from rfl]; exact hToff_read
  have h7_read : read (rem_tFanFlag.output t).toList = some ⟨W_raw, pFanFlag⟩ := by
    rw [show rem_tFanFlag = emitRangeFanout W_raw_Q s1Q
      (fun k => addQ flagBase_Q k) (fun k => addQ flagCopyBase_Q (mulQ k nQ)) (fun _ => nQ) from rfl]; exact hFanFlag_read
  have h8_read : read (rem_tMaskRem.output t).toList = some ⟨W_raw, pMaskRem⟩ := by
    rw [show rem_tMaskRem = emitCNOTClock W_raw_Q totalRem_Q
      (fun g => addQ flagCopyBase_Q g)
      (fun g => addQ maskedRemBase_Q (addQ (mulQ (modQ g nQ) s1Q) (divQ g nQ)))
      (fun g => bit0Q (.reindex sourceRemainderBit (addQ (mulQ (divQ g nQ) pad1Q) (modQ g nQ)))) from rfl]; exact hMaskRem_read
  have h9_read : read (rem_tParCorr.output t).toList = some ⟨W_raw, pParCorr⟩ := by
    rw [show rem_tParCorr = replicateCircuit nQ parS1 W_raw_Q rem_parPort from rfl]; exact hParCorr_read
  have h10_read : read (rem_tAddOut.output t).toList = some ⟨W_raw, pAddOut⟩ := by
    rw [show rem_tAddOut = routeCircuit addN W_raw_Q rem_addPort from rfl]; exact hAddOut_read
  have hRaw_read : read (rem_raw.output t).toList = some ⟨W_raw, pRaw⟩ := by
    dsimp only [rem_raw, pRaw]
    refine serialGen_read _ _ t W_raw _ _ h1_read ?_
    refine serialGen_read _ _ t W_raw _ _ h2_read ?_
    refine serialGen_read _ _ t W_raw _ _ h3_read ?_
    refine serialGen_read _ _ t W_raw _ _ h4_read ?_
    refine serialGen_read _ _ t W_raw _ _ h5_read ?_
    refine serialGen_read _ _ t W_raw _ _ h6_read ?_
    refine serialGen_read _ _ t W_raw _ _ h7_read ?_
    refine serialGen_read _ _ t W_raw _ _ h8_read ?_
    refine serialGen_read _ _ t W_raw _ _ h9_read ?_
    refine serialGen_read _ _ t W_raw _ _ h10_read ?_
    refine serialGen_read _ _ t W_raw _ _ h9_read ?_
    refine serialGen_read _ _ t W_raw _ _ h8_read ?_
    refine serialGen_read _ _ t W_raw _ _ h7_read ?_
    refine serialGen_read _ _ t W_raw _ _ h6_read ?_
    refine serialGen_read _ _ t W_raw _ _ h5_read ?_
    refine serialGen_read _ _ t W_raw _ _ h4_read ?_
    refine serialGen_read _ _ t W_raw _ _ h3_read ?_
    exact serialGen_read _ _ t W_raw _ _ h2_read h1_read
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd : depth pRaw = 2 * depth pSub + depth pAdd + 52 := by
      simp only [pRaw, pFanSub, pSubBank, pFanFlag, pParCorr, pAddOut, depth,
        List.length_append, List.length_singleton, List.length_map]
      have d1 : pLoadEnd.length = 4 := hLoadEnd_dep
      have d2 : (repProgram eSub heSub_disj pSub).length = pSub.length := repProgram_depth eSub heSub_disj pSub
      have d3 : pCopyLt.length = 1 := hCopyLt_dep
      have d4 : pFlipLt.length = 4 := hFlipLt_dep
      have d5 : pToff.length = 11 := hToff_dep
      have d6 : pMaskRem.length = 1 := hMaskRem_dep
      have d7 : (repProgram ePar hePar_disj pPar).length = 3 :=
        (repProgram_depth ePar hePar_disj pPar).trans hPar_dep
      rw [d1, d2, d3, d4, d5, d6, d7]; ring
    exact le_stepDepthCap_of_linear (h := MainUniform.uniformDepthBound) (by
      have h1 : 2 * depth pSub ≤ 2 * MainUniform.uniformDepthBound := Nat.mul_le_mul_left 2 hSub_dep
      have h2 : 2 * depth pSub + depth pAdd ≤ 2 * MainUniform.uniformDepthBound + MainUniform.uniformDepthBound :=
        Nat.add_le_add h1 hAdd_dep
      have h3 : depth pRaw ≤ 3 * MainUniform.uniformDepthBound + 52 := by
        rw [hd]; calc
          2 * depth pSub + depth pAdd + 52 ≤ (2 * MainUniform.uniformDepthBound + MainUniform.uniformDepthBound) + 52 :=
            Nat.add_le_add_right h2 52
          _ = 3 * MainUniform.uniformDepthBound + 52 := by ring
      have h4 : 3 * MainUniform.uniformDepthBound + 52 ≤ 100 * MainUniform.uniformDepthBound + 500 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
      exact h3.trans h4) rfl
  clear hSub_dep hAdd_dep hLoadEnd_dep hCopyLt_dep hFlipLt_dep hToff_dep hMaskRem_dep hPar_dep
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hdropW, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  clear hRaw_dep hRaw_read hdropW h1_read h2_read h3_read h4_read h5_read h6_read h7_read h8_read h9_read h10_read
    hFanSub_read hLoadEnd_read hSubBank_read hCopyLt_read hFlipLt_read hToff_read hFanFlag_read hMaskRem_read
    hParCorr_read hAddOut_read hSub_read hPar_read hAdd_read
  have hq_read' : read (emitBoundedRemainder.output t).toList = some ⟨W, q⟩ := by
    rw [emitBoundedRemainder, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by clear hq_dep hq_read hq_read' hq_act; omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg emitBoundedRemainder q hq_read', fun φ => ?_⟩
  clear hq_dep hq_read' hq_read
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ boundedRemainderWord src) by
    rw [hRaw_act, cleanPrefix_trans]
  clear hq_act fitsFin q W
  have hlt_f1 (j : Fin w) : j.val < W_raw := by omega
  have hlt_f4 (k : Fin s1) : diffBase + k.val * w2 + w1 < W_raw := by
    have h1 := Nat.mul_le_mul_right w2 (show k.val < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
    rw [Nat.succ_mul] at h1; omega
  have hlt_f6a (k : Fin s1) : ltCopyBase + k.val < W_raw := by omega
  have hlt_f6b (k : Fin s1) : diffBase + (k.val + 1) * w2 + w1 < W_raw := by
    have h1 := Nat.mul_le_mul_right w2 (show k.val + 1 < s2 by have := k.isLt; dsimp only [s1, s2] at *; omega)
    rw [Nat.succ_mul] at h1; omega
  have hlt_f7 (k : Fin s1) : flagBase + k.val < W_raw := by omega
  have hlt_f8 (g : Fin totalRem) : flagCopyBase + g.val < W_raw := by omega
  exact rem_raw_semantic src W_sub W_add W_raw fitsSub fitsAdd fitsRaw rfl
    eSub heSub_disj (fun k u => rfl)
    ePar hePar_disj (fun j u => rfl)
    eAdd (fun u => by
      dsimp only [Function.Embedding.coeFn_mk, eAdd, addAddr]
      split_ifs with h1 h2 h3 h4
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd u.isLt h4)
    hlt_f1 hlt_f4 hlt_f6a hlt_f6b hlt_f7 hlt_f8
    pFanSub pLoadEnd pCopyLt pFlipLt pToff pFanFlag pMaskRem pSub pPar pAdd
    hFanSub_act hLoadEnd_act hCopyLt_act hFlipLt_act hToff_act hFanFlag_act hMaskRem_act
    hSub_act hPar_act hAdd_act φ

/-! ## Section 4: Algebraic Correctness on Bounded Subtotals -/

private theorem zmod_sub_sign_bit (w S E : ℕ) (hS : S < 2 ^ (w + 1)) (hE : E < 2 ^ (w + 1)) :
    (((S : ZMod (2 ^ (w + 2))) - (E : ZMod (2 ^ (w + 2)))).val).testBit (w + 1) = decide (S < E) := by
  have hM2 : 2 ^ (w + 2) = 2 ^ (w + 1) + 2 ^ (w + 1) := by rw [pow_succ]; omega
  by_cases hlt : S < E
  · rw [decide_eq_true hlt]
    have h1 : E ≤ 2 ^ (w + 2) + S := by omega
    have hcast : ((2 ^ (w + 2) + S - E : ℕ) : ZMod (2 ^ (w + 2))) =
        (S : ZMod (2 ^ (w + 2))) - (E : ZMod (2 ^ (w + 2))) := by
      rw [Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_self, zero_add]
    have hsub_val : (((S : ZMod (2 ^ (w + 2))) - (E : ZMod (2 ^ (w + 2)))).val) = 2 ^ (w + 2) + S - E := by
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub_val, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ (w + 2) + S - E) / 2 ^ (w + 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]; rfl
  · rw [decide_eq_false hlt]
    have hle : E ≤ S := Nat.le_of_not_lt hlt
    have hcast : ((S - E : ℕ) : ZMod (2 ^ (w + 2))) =
        (S : ZMod (2 ^ (w + 2))) - (E : ZMod (2 ^ (w + 2))) := Nat.cast_sub hle
    have hsub_val : (((S : ZMod (2 ^ (w + 2))) - (E : ZMod (2 ^ (w + 2)))).val) = S - E := by
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub_val]
    exact Nat.testBit_lt_two_pow (by omega)

private theorem bitvec_sub_mod_eq (n S N : ℕ) (hN_pos : 0 < N) (hN_le : N ≤ 2 ^ n) :
    (S % 2 ^ n + (-(BitVec.ofNat n ((S / N) * N))).toNat) % 2 ^ n = S % N := by
  have h1 : BitVec.ofNat n (S % 2 ^ n) = BitVec.ofNat n S := by
    apply BitVec.eq_of_toNat_eq; simp
  have hbv_eq : (BitVec.ofNat n (S % 2 ^ n) + -(BitVec.ofNat n ((S / N) * N))).toNat = S % N := by
    rw [h1, ← sub_eq_add_neg]
    have hle : (S / N) * N ≤ S := Nat.div_mul_le_self S N
    have hsub_bv : BitVec.ofNat n S - BitVec.ofNat n ((S / N) * N) = BitVec.ofNat n (S - (S / N) * N) := by
      have hadd : BitVec.ofNat n (S - (S / N) * N) + BitVec.ofNat n ((S / N) * N) = BitVec.ofNat n S := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
      rw [← hadd, add_sub_cancel_right]
    rw [hsub_bv, BitVec.toNat_ofNat]
    have hrem_eq : S - (S / N) * N = S % N := by have := Nat.div_add_mod' S N; omega
    rw [hrem_eq, Nat.mod_eq_of_lt ((Nat.mod_lt S hN_pos).trans_le hN_le)]
  have h2 : (BitVec.ofNat n (S % 2 ^ n) + -(BitVec.ofNat n ((S / N) * N))).toNat =
      (S % 2 ^ n + (-(BitVec.ofNat n ((S / N) * N))).toNat) % 2 ^ n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod]
  exact h2.symm.trans hbv_eq

/-- When `0 < N ≤ 2 ^ n` and `S = wordVal sub < (s + 1) * N`, the Stage-3 XOR term
`(wordVal subLow + wordVal (remCorrWord src sub)).testBit j` equals `(S % N).testBit j`! -/
theorem boundedRemainder_on_bounded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (sub : Fin (subtotalWordWidth src) → Bool)
    (hS_bound : wordVal sub < (sourceArms src + 1) * src.modulus.toNat) (j : Fin src.residueWidth) :
    let w := subtotalWordWidth src
    let n := src.residueWidth
    let subLow : Fin n → Bool := fun u => sub ⟨u.val, by dsimp only [w, subtotalWordWidth]; omega⟩
    (wordVal subLow + wordVal (remCorrWord src sub)).testBit j.val =
      (wordVal sub % src.modulus.toNat).testBit j.val := by
  let s := sourceArms src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let N := src.modulus.toNat
  let S := wordVal sub
  have hN_pos : 0 < N := valid.1
  have hN_le : N ≤ 2 ^ n := valid.2.1
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  have hscale : (s + 1) * N ≤ 2 ^ w := by
    change (s + 1) * N ≤ 2 ^ (n + sourceLog src)
    rw [pow_add, Nat.mul_comm (2 ^ n)]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hN_le
  have hS_lt_2w : S < 2 ^ w := wordVal_lt sub
  have hw2_pad : w + 2 ≤ src.paddedWidth := subtotalWidth_add_two_le_padded src
  have hs1_pad : s + 1 ≤ src.paddedWidth := (sourceRemainderParameters_fit src).1
  -- Step 1: `remLtBit src sub k = decide (S < k * N)` for all `k ≤ s + 1`
  have hlt_eq (k : ℕ) (hk : k ≤ s + 1) : remLtBit src sub k = decide (S < k * N) := by
    have hkN_le : k * N ≤ 2 ^ w := (Nat.mul_le_mul_right N hk).trans hscale
    have hkN_lt_2w1 : k * N < 2 ^ (w + 1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
    have hkN_lt_2w2 : k * N < 2 ^ (w + 2) := by rw [pow_succ]; have := Nat.two_pow_pos (w + 1); omega
    have hS_lt_2w1 : S < 2 ^ (w + 1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
    have heVal : wordVal (fun u : Fin (w + 2) => endpointBitFn src k u.val) = k * N := by
      have hfn : (fun u : Fin (w + 2) => endpointBitFn src k u.val) = (fun u : Fin (w + 2) => (k * N).testBit u.val) := by
        funext u; exact sourceEndpointBit_eval src (w + 2) k u hw2_pad (hk.trans hs1_pad)
      rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt hkN_lt_2w2]
    dsimp only [remLtBit]; rw [heVal]
    exact zmod_sub_sign_bit w S (k * N) hS_lt_2w1 hkN_lt_2w1
  -- Step 2: `remFlagBit src sub k = decide (S / N = k)` for `k < s + 1`
  let kStar := S / N
  have hkStar_lt : kStar < s + 1 := (Nat.div_lt_iff_lt_mul hN_pos).mpr hS_bound
  have hflag_eq (k : Fin (s + 1)) : remFlagBit src sub k.val = decide (kStar = k.val) := by
    dsimp only [remFlagBit]
    rw [hlt_eq k.val (by omega), hlt_eq (k.val + 1) (by omega)]
    have hiff : (¬ S < k.val * N ∧ S < (k.val + 1) * N) ↔ kStar = k.val := by
      constructor
      · intro ⟨h1, h2⟩
        have hle : k.val * N ≤ S := Nat.le_of_not_lt h1
        exact Nat.div_eq_of_lt_le hle h2
      · intro heq
        have hdm : kStar * N + S % N = S := Nat.div_add_mod' S N
        have hrm : S % N < N := Nat.mod_lt S hN_pos
        rw [heq] at hdm; rw [Nat.succ_mul]; omega
    by_cases h1 : S < k.val * N <;> by_cases h2 : S < (k.val + 1) * N
    · simp [h1, h2, show kStar ≠ k.val from fun h => (hiff.mpr h).1 h1]
    · simp [h1, h2, show kStar ≠ k.val from fun h => (hiff.mpr h).1 h1]
    · simp [h1, h2, hiff.mp ⟨h1, h2⟩]
    · simp [h1, h2, show kStar ≠ k.val from fun h => h2 (hiff.mpr h).2]
  -- Step 3: `remCorrWord src sub u = (-(BitVec.ofNat n (kStar * N))).getLsbD u.val`
  have hcorr_eq : remCorrWord src sub = fun u : Fin n => (-(BitVec.ofNat n (kStar * N))).getLsbD u.val := by
    funext u
    dsimp only [remCorrWord]
    have hfold : (List.finRange (s + 1)).foldl
          (fun acc (k : Fin (s + 1)) => xor acc (remFlagBit src sub k.val && remainderBitFn src k.val u.val)) false =
        (List.finRange (s + 1)).foldl
          (fun acc (k : Fin (s + 1)) => xor acc (decide (kStar = k.val) && remainderBitFn src k.val u.val)) false := by
      have hst : ∀ (ks : List (Fin (s + 1))) (init : Bool),
          ks.foldl (fun acc (k : Fin (s + 1)) => xor acc (remFlagBit src sub k.val && remainderBitFn src k.val u.val)) init =
          ks.foldl (fun acc (k : Fin (s + 1)) => xor acc (decide (kStar = k.val) && remainderBitFn src k.val u.val)) init := by
        intro ks; induction ks with
        | nil => intro _; rfl
        | cons k rest ih => intro init; simp only [List.foldl_cons, hflag_eq k]; exact ih _
      exact hst (List.finRange (s + 1)) false
    rw [hfold, foldl_xor_oneHot (s + 1) kStar (fun k => remainderBitFn src k u.val), ite_eq_left hkStar_lt]
    have hrem := sourceRemainderBit_eval src s n u ⟨kStar, hkStar_lt⟩ (by omega) (by omega)
    change remainderBitFn src kStar u.val = _ at hrem
    rw [hrem]
    simp only [Exact.ShorModExp.correctionSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.decide_eq_true]; rfl
  -- Step 4: Modular `2 ^ n` sum equals `S % N`!
  let subLow : Fin n → Bool := fun u => sub ⟨u.val, by omega⟩
  have hsubLow_val : wordVal subLow = S % 2 ^ n := wordVal_mod_pow2 hn_le_w sub
  have hcorr_val : wordVal (remCorrWord src sub) = (-(BitVec.ofNat n (kStar * N))).toNat := by
    rw [hcorr_eq]
    have hfn : (fun u : Fin n => (-(BitVec.ofNat n (kStar * N))).getLsbD u.val) =
        (fun u : Fin n => (-(BitVec.ofNat n (kStar * N))).toNat.testBit u.val) := by
      funext u; rw [BitVec.testBit_toNat]
    rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have htest_mod (v : ℕ) : v.testBit j.val = (v % 2 ^ n).testBit j.val := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  change (wordVal subLow + wordVal (remCorrWord src sub)).testBit j.val = (S % N).testBit j.val
  rw [htest_mod (wordVal subLow + wordVal (remCorrWord src sub)), hsubLow_val, hcorr_val]
  rw [bitvec_sub_mod_eq n S N hN_pos hN_le]

theorem emitBoundedRemainder_workspace :
    ∃ C, ∀ N, emitBoundedRemainder.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, emitBoundedRemainder.workspaceBits_le⟩

end DepthReduction.Uniform.ShorConstDepth
