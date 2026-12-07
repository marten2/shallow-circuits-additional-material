module

public import DepthReduction.Uniform.ShorConstDepthResidues

/-! # Stage 2: Constant-Depth Uniform CRT Subtotal Reconstruction (`ShorConstDepthSubtotal`)

Computes the `w = n + c`-bit CRT subtotal from the `s` `b`-bit sorted odd CRT residues in
constant depth `≤ MainUniform.uniformDepthBound`, polynomial width, and strict `O(log N)` space:
1. `roundLU`: parallel lookup of the `s` `h`-bit rounded quotient arms (`ShorRawCRTArm.emitTruth false`).
2. `wideLU`: parallel lookup of the `s` `n`-bit modular CRT arms (`ShorRawCRTArm.emitTruth true`),
   written directly into rows `1 .. s` of the `(s + 1) × w` subtotal matrix.
3. `roundSum`: `emitManySum s h` summing the `s` rounded arms into `T[0 .. h - 1]`.
4. `corrLU`: 1-site lookup of the `n`-bit unsigned CRT correction from top `c + 1` bits
   `T[d .. d + c]` (`ShorWideCorrectionTape.sourceCorrectionMatrix`), written directly into row `0`.
5. `subSum`: `emitManySum (s + 1) w` summing all `s + 1` rows directly into logical output `sub`.
6. Reverse uncomputation of Steps 4, 3, 2, 1, compressed by `MainUniform.compileStep`.

Also proves the algebraic bridge `crtSubtotalWord_on_residues` showing that when input `res` holds
the sorted CRT residues of `selectedProduct src.factor x`, the computed subtotal word has integer
value `< (s + 1) * N ≤ 2 ^ w` and remainder modulo `N` equal to `selectedProduct src.factor x % N`. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorConstDepth

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ArithmeticUniform
open ShorUniform ShorCRTBankRank ShorManySum ShorRawCRTArm
open ShorWideCorrectionTape ShorProductRemainderSource ShorSubtotalReconstruction
open ShorParityEmit (serialGen)
open Exact.ShorModExp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Stage-2 Table Functions & Logical Word Map -/

/-- Truth-table lookup for rounded CRT arm `(i, v, bit)` read from `ShorRawCRTArm.emitTruth false`. -/
def roundedTableFn (src : Source) (i v bit : ℕ) : Bool :=
  ((ShorRawCRTArm.emitTruth false).output src.tape).read
    ((i * 2 ^ addressWidth src + v) * roundedWordWidth src + bit)

/-- Truth-table lookup for wide modular CRT arm `(i, v, bit)` read from `ShorRawCRTArm.emitTruth true`. -/
def wideTableFn (src : Source) (i v bit : ℕ) : Bool :=
  ((ShorRawCRTArm.emitTruth true).output src.tape).read
    ((i * 2 ^ addressWidth src + v) * src.residueWidth + bit)

/-- Truth-table lookup for the unsigned CRT correction row `(row, bit)` read from
`ShorWideCorrectionTape.sourceCorrectionMatrix productRemainderBits.query`. -/
def corrTableFn (src : Source) (_ row bit : ℕ) : Bool :=
  ((ShorWideCorrectionTape.sourceCorrectionMatrix productRemainderBits.query).output src.tape).read
    (row * src.residueWidth + bit)

/-- Purely algebraic subtotal integer computed from an arbitrary `s * b`-bit residue bank `res`. -/
noncomputable def crtSubtotalVal (src : Source)
    (res : Fin (sourceArms src * addressWidth src) → Bool) : ℕ :=
  let s := sourceArms src
  let b := addressWidth src
  let c := sourceLog src
  let d := c + 2
  let h := roundedWordWidth src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let resVal (i : Fin s) : ℕ :=
    wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
      have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; dsimp only [s, b] at *; omega⟩)
  let roundSumVal : ℕ :=
    ∑ i : Fin s, wordVal (fun bit : Fin h => roundedTableFn src i.val (resVal i) bit.val)
  let qHat : ℕ :=
    wordVal (fun j : Fin (c + 1) => roundSumVal.testBit (d + j.val))
  let row0Val : ℕ :=
    wordVal (fun j : Fin w => if j.val < n then corrTableFn src 0 qHat j.val else false)
  let armVal (i : Fin s) : ℕ :=
    wordVal (fun j : Fin w => if j.val < n then wideTableFn src i.val (resVal i) j.val else false)
  row0Val + ∑ i : Fin s, armVal i

/-- Exact logical XOR action of Stage 2 on `Fin (s * b + w)`:
preserves `res : Fin (s * b)` and XORs `(crtSubtotalVal src res).testBit j` into `sub[j]`. -/
noncomputable def crtSubtotalWord (src : Source)
    (x : Fin (sourceArms src * addressWidth src + subtotalWordWidth src) → Bool) :
    Fin (sourceArms src * addressWidth src + subtotalWordWidth src) → Bool :=
  fun q =>
    let sb := sourceArms src * addressWidth src
    if h : sb ≤ q.val then
      let res : Fin sb → Bool := fun j => x ⟨j.val, by omega⟩
      xor (x q) ((crtSubtotalVal src res).testBit (q.val - sb))
    else x q

theorem crtSubtotalWord_involutive (src : Source) : Function.Involutive (crtSubtotalWord src) := by
  intro x; funext q
  let sb := sourceArms src * addressWidth src
  by_cases hq : sb ≤ q.val
  · have hres : (fun j : Fin sb => crtSubtotalWord src x ⟨j.val, by omega⟩) =
        (fun j : Fin sb => x ⟨j.val, by omega⟩) := by
      funext j; dsimp only [crtSubtotalWord]; rw [dite_eq_right (by omega)]
    have hstep (y : Fin (sb + subtotalWordWidth src) → Bool) :
        crtSubtotalWord src y q =
          xor (y q) ((crtSubtotalVal src (fun j : Fin sb => y ⟨j.val, by omega⟩)).testBit (q.val - sb)) := by
      unfold crtSubtotalWord; rw [dite_eq_left hq]
    rw [hstep, hres, hstep, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · unfold crtSubtotalWord; rw [dite_eq_right hq, dite_eq_right hq]

/-! ## Section 2: Strict-Logspace Table Queries & Stage-2 Emitter -/

def roundedTableBitQ (iQ vQ bitQ : Query) : Query :=
  bit0Q (.reindex (ShorRawCRTArm.emitTruth false).bitQuery
    (addQ (mulQ (addQ (mulQ iQ srcAddrRowsQ) vQ) srcRoundedWidthQ) bitQ))

def wideTableBitQ (iQ vQ bitQ : Query) : Query :=
  bit0Q (.reindex (ShorRawCRTArm.emitTruth true).bitQuery
    (addQ (mulQ (addQ (mulQ iQ srcAddrRowsQ) vQ) srcResWidthQ) bitQ))

def corrTableBitQ (_ rowQ bitQ : Query) : Query :=
  bit0Q (.reindex (ShorWideCorrectionTape.sourceCorrectionMatrix productRemainderBits.query).bitQuery
    (addQ (mulQ rowQ srcResWidthQ) bitQ))

private def st_s1Q : Query := addQ srcArmsQ (smallQuery 1)
private noncomputable def st_roundLU : Transducer :=
  emitParallelTableLookup srcArmsQ srcAddrWidthQ srcAddrRowsQ srcRoundedWidthQ roundedTableBitQ
private noncomputable def st_wideLU : Transducer :=
  emitParallelTableLookup srcArmsQ srcAddrWidthQ srcAddrRowsQ srcResWidthQ wideTableBitQ
private noncomputable def st_roundSum : Transducer := emitManySum srcArmsQ srcRoundedWidthQ
private noncomputable def st_corrLU : Transducer :=
  emitParallelTableLookup (smallQuery 1) srcHighWidthQ srcCorrRowsQ srcResWidthQ corrTableBitQ
private noncomputable def st_subSum : Transducer := emitManySum st_s1Q srcSubtotalWidthQ
private noncomputable def st_W_rLU_Q : Query := constQ (declaredCircuitWidth st_roundLU)
private noncomputable def st_W_wLU_Q : Query := constQ (declaredCircuitWidth st_wideLU)
private noncomputable def st_W_rSum_Q : Query := constQ (declaredCircuitWidth st_roundSum)
private noncomputable def st_W_cLU_Q : Query := constQ (declaredCircuitWidth st_corrLU)
private noncomputable def st_W_sSum_Q : Query := constQ (declaredCircuitWidth st_subSum)
private def st_sbQ : Query := mulQ srcArmsQ srcAddrWidthQ
private def st_shQ : Query := mulQ srcArmsQ srcRoundedWidthQ
private def st_snQ : Query := mulQ srcArmsQ srcResWidthQ
private def st_s1wQ : Query := mulQ st_s1Q srcSubtotalWidthQ
private def st_rLUData_Q : Query := addQ st_sbQ st_shQ
private def st_wLUData_Q : Query := addQ st_sbQ st_snQ
private def st_rSumData_Q : Query := addQ st_shQ srcRoundedWidthQ
private def st_cLUData_Q : Query := addQ srcHighWidthQ srcResWidthQ
private def st_sSumData_Q : Query := addQ st_s1wQ srcSubtotalWidthQ
private noncomputable def st_rLUScr_Q : Query := subQ st_W_rLU_Q st_rLUData_Q
private noncomputable def st_wLUScr_Q : Query := subQ st_W_wLU_Q st_wLUData_Q
private noncomputable def st_rSumScr_Q : Query := subQ st_W_rSum_Q st_rSumData_Q
private noncomputable def st_cLUScr_Q : Query := subQ st_W_cLU_Q st_cLUData_Q
private noncomputable def st_sSumScr_Q : Query := subQ st_W_sSum_Q st_sSumData_Q
private def st_dataW_Q : Query := addQ st_sbQ srcSubtotalWidthQ
private def st_roundRowBase_Q : Query := st_dataW_Q
private def st_roundTotBase_Q : Query := addQ st_roundRowBase_Q st_shQ
private def st_wideRowsBase_Q : Query := addQ st_roundTotBase_Q srcRoundedWidthQ
private def st_rLUScrBase_Q : Query := addQ st_wideRowsBase_Q st_s1wQ
private noncomputable def st_wLUScrBase_Q : Query := addQ st_rLUScrBase_Q st_rLUScr_Q
private noncomputable def st_rSumScrBase_Q : Query := addQ st_wLUScrBase_Q st_wLUScr_Q
private noncomputable def st_cLUScrBase_Q : Query := addQ st_rSumScrBase_Q st_rSumScr_Q
private noncomputable def st_sSumScrBase_Q : Query := addQ st_cLUScrBase_Q st_cLUScr_Q
private noncomputable def st_W_raw_Q : Query := addQ st_sSumScrBase_Q st_sSumScr_Q

private noncomputable def st_rLUPort (j : Query) : Query :=
  chooseLtQ j st_sbQ j
    (chooseLtQ j st_rLUData_Q
      (addQ st_roundRowBase_Q (subQ j st_sbQ))
      (chooseLtQ j st_W_rLU_Q (addQ st_rLUScrBase_Q (subQ j st_rLUData_Q)) (smallQuery 0)))

private noncomputable def st_tRoundLU : Transducer := routeCircuit st_roundLU st_W_raw_Q st_rLUPort

private noncomputable def st_wLUPort (j : Query) : Query :=
  chooseLtQ j st_sbQ j
    (chooseLtQ j st_wLUData_Q
      (let rel := subQ j st_sbQ
       addQ st_wideRowsBase_Q (addQ (mulQ (addQ (divQ rel srcResWidthQ) (smallQuery 1)) srcSubtotalWidthQ) (modQ rel srcResWidthQ)))
      (chooseLtQ j st_W_wLU_Q (addQ st_wLUScrBase_Q (subQ j st_wLUData_Q)) (smallQuery 0)))

private noncomputable def st_tWideLU : Transducer := routeCircuit st_wideLU st_W_raw_Q st_wLUPort

private noncomputable def st_rSumPort (j : Query) : Query :=
  chooseLtQ j st_shQ (addQ st_roundRowBase_Q j)
    (chooseLtQ j st_rSumData_Q
      (addQ st_roundTotBase_Q (subQ j st_shQ))
      (chooseLtQ j st_W_rSum_Q (addQ st_rSumScrBase_Q (subQ j st_rSumData_Q)) (smallQuery 0)))

private noncomputable def st_tRoundSum : Transducer := routeCircuit st_roundSum st_W_raw_Q st_rSumPort

private noncomputable def st_cLUPort (j : Query) : Query :=
  chooseLtQ j srcHighWidthQ (addQ st_roundTotBase_Q (addQ srcShiftQ j))
    (chooseLtQ j st_cLUData_Q
      (addQ st_wideRowsBase_Q (subQ j srcHighWidthQ))
      (chooseLtQ j st_W_cLU_Q (addQ st_cLUScrBase_Q (subQ j st_cLUData_Q)) (smallQuery 0)))

private noncomputable def st_tCorrLU : Transducer := routeCircuit st_corrLU st_W_raw_Q st_cLUPort

private noncomputable def st_sSumPort (j : Query) : Query :=
  chooseLtQ j st_s1wQ (addQ st_wideRowsBase_Q j)
    (chooseLtQ j st_sSumData_Q
      (addQ st_sbQ (subQ j st_s1wQ))
      (chooseLtQ j st_W_sSum_Q (addQ st_sSumScrBase_Q (subQ j st_sSumData_Q)) (smallQuery 0)))

private noncomputable def st_tSubSum : Transducer := routeCircuit st_subSum st_W_raw_Q st_sSumPort

private noncomputable def st_raw : Transducer :=
  serialGen st_tRoundLU <|
  serialGen st_tWideLU <|
  serialGen st_tRoundSum <|
  serialGen st_tCorrLU <|
  serialGen st_tSubSum <|
  serialGen st_tCorrLU <|
  serialGen st_tRoundSum <|
  serialGen st_tWideLU st_tRoundLU

/-- Constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width, strict-logspace
emitter for Stage 2 (CRT rounded-quotient + unsigned correction + wide subtotal sum). -/
@[no_expose] noncomputable def emitCRTSubtotal : Transducer :=
  MainUniform.compileStep.comp st_raw

/-! ## Section 3: Exact Circuit Semantics of `emitCRTSubtotal` -/

private theorem pos_of_lt_mul_right' {a b c : ℕ} (h : c < a * b) : 0 < b := by
  by_contra hb
  have hb0 : b = 0 := by omega
  rw [hb0, Nat.mul_zero] at h; omega

/-- Pure forward algebraic trace of Stage 2 on clean scratch, parameterized by opaque
`eRLU..eSSum` and `f1..f5`. -/
private theorem st_forward_trace (src : Source)
    (W_rLU W_wLU W_rSum W_cLU W_sSum W_raw : ℕ)
    (fitsRLU : sourceArms src * addressWidth src + sourceArms src * roundedWordWidth src ≤ W_rLU)
    (fitsWLU : sourceArms src * addressWidth src + sourceArms src * src.residueWidth ≤ W_wLU)
    (fitsRSum : sourceArms src * roundedWordWidth src + roundedWordWidth src ≤ W_rSum)
    (fitsCLU : 1 * (sourceLog src + 1) + 1 * src.residueWidth ≤ W_cLU)
    (fitsSSum : (sourceArms src + 1) * subtotalWordWidth src + subtotalWordWidth src ≤ W_sSum)
    (fitsRaw : sourceArms src * addressWidth src + subtotalWordWidth src ≤ W_raw)
    (hW_raw :
      let s := sourceArms src; let b := addressWidth src; let hc := sourceLog src + 1
      let h := roundedWordWidth src; let n := src.residueWidth; let w := subtotalWordWidth src
      let s1 := s + 1; let sb := s * b; let sh := s * h; let sn := s * n; let s1w := s1 * w
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let rSumScr := W_rSum - (sh + h); let cLUScr := W_cLU - (hc + n); let sSumScr := W_sSum - (s1w + w)
      W_raw = sb + w + sh + h + s1w + rLUScr + wLUScr + rSumScr + cLUScr + sSumScr)
    (eRLU : Fin W_rLU ↪ Fin W_raw)
    (eWLU : Fin W_wLU ↪ Fin W_raw)
    (eRSum : Fin W_rSum ↪ Fin W_raw)
    (eCLU : Fin W_cLU ↪ Fin W_raw)
    (eSSum : Fin W_sSum ↪ Fin W_raw)
    (heRLU_val : ∀ j : Fin W_rLU,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let sb := s * b; let sh := s * h; let s1w := (s + 1) * w
      let rLUData := sb + sh; let roundRowBase := sb + w; let rLUScrBase := roundRowBase + sh + h + s1w
      (eRLU j).val =
        if j.val < sb then j.val
        else if j.val < rLUData then roundRowBase + (j.val - sb)
        else rLUScrBase + (j.val - rLUData))
    (heWLU_val : ∀ j : Fin W_wLU,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let rLUData := sb + sh; let wLUData := sb + sn
      let rLUScr := W_rLU - rLUData; let wideRowsBase := sb + w + sh + h
      let wLUScrBase := wideRowsBase + s1w + rLUScr
      (eWLU j).val =
        if j.val < sb then j.val
        else if j.val < wLUData then wideRowsBase + ((j.val - sb) / n + 1) * w + (j.val - sb) % n
        else wLUScrBase + (j.val - wLUData))
    (heRSum_val : ∀ j : Fin W_rSum,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let rSumData := sh + h
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let roundRowBase := sb + w; let roundTotBase := roundRowBase + sh
      let rSumScrBase := roundTotBase + h + s1w + rLUScr + wLUScr
      (eRSum j).val =
        if j.val < sh then roundRowBase + j.val
        else if j.val < rSumData then roundTotBase + (j.val - sh)
        else rSumScrBase + (j.val - rSumData))
    (heCLU_val : ∀ j : Fin W_cLU,
      let s := sourceArms src; let b := addressWidth src; let c := sourceLog src
      let d := c + 2; let hc := c + 1; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let cLUData := hc + n
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn); let rSumScr := W_rSum - (sh + h)
      let roundTotBase := sb + w + sh; let wideRowsBase := roundTotBase + h
      let cLUScrBase := wideRowsBase + s1w + rLUScr + wLUScr + rSumScr
      (eCLU j).val =
        if j.val < hc then roundTotBase + (d + j.val)
        else if j.val < cLUData then wideRowsBase + (j.val - hc)
        else cLUScrBase + (j.val - cLUData))
    (heSSum_val : ∀ j : Fin W_sSum,
      let s := sourceArms src; let b := addressWidth src; let hc := sourceLog src + 1
      let h := roundedWordWidth src; let n := src.residueWidth; let w := subtotalWordWidth src
      let sb := s * b; let sh := s * h; let sn := s * n; let s1w := (s + 1) * w; let sSumData := s1w + w
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let rSumScr := W_rSum - (sh + h); let cLUScr := W_cLU - (hc + n)
      let wideRowsBase := sb + w + sh + h
      let sSumScrBase := wideRowsBase + s1w + rLUScr + wLUScr + rSumScr + cLUScr
      (eSSum j).val =
        if j.val < s1w then wideRowsBase + j.val
        else if j.val < sSumData then sb + (j.val - s1w)
        else sSumScrBase + (j.val - sSumData))
    (f1 f2 f3 f4 f5 : (Fin W_raw → Bool) → Fin W_raw → Bool)
    (hf1_def : f1 = placedInvolutive fitsRLU eRLU
      (parallelLookupWord (sourceArms src) (addressWidth src) (2 ^ addressWidth src) (roundedWordWidth src) (roundedTableFn src)))
    (hf2_def : f2 = placedInvolutive fitsWLU eWLU
      (parallelLookupWord (sourceArms src) (addressWidth src) (2 ^ addressWidth src) src.residueWidth (wideTableFn src)))
    (hf3_def : f3 = placedInvolutive fitsRSum eRSum (sumTreeWord (sourceArms src) (roundedWordWidth src)))
    (hf4_def : f4 = placedInvolutive fitsCLU eCLU
      (parallelLookupWord 1 (sourceLog src + 1) (2 ^ (sourceLog src + 1)) src.residueWidth (corrTableFn src)))
    (hf5_def : f5 = placedInvolutive fitsSSum eSSum (sumTreeWord (sourceArms src + 1) (subtotalWordWidth src)))
    (hf1_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let roundRowBase := s * b + w; let roundTotBase := roundRowBase + s * h
      ¬ (roundRowBase ≤ q.val ∧ q.val < roundTotBase) → f1 x q = x q)
    (hf2_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let wideRowsBase := s * b + w + s * h + h
      let rLUScrBase := wideRowsBase + (s + 1) * w
      ¬ (wideRowsBase + w ≤ q.val ∧ q.val < rLUScrBase) → f2 x q = x q)
    (hf3_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let roundTotBase := s * b + w + s * h; let wideRowsBase := roundTotBase + h
      ¬ (roundTotBase ≤ q.val ∧ q.val < wideRowsBase) → f3 x q = x q)
    (hf4_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let wideRowsBase := s * b + w + s * h + h
      ¬ (wideRowsBase ≤ q.val ∧ q.val < wideRowsBase + w) → f4 x q = x q)
    (x : Fin W_raw → Bool)
    (hxc : ∀ q : Fin W_raw, sourceArms src * addressWidth src + subtotalWordWidth src ≤ q.val → x q = false)
    (outIdx : Fin (sourceArms src * addressWidth src + subtotalWordWidth src))
    (hout_ge : sourceArms src * addressWidth src ≤ outIdx.val) :
    f5 ((f4 ∘ f3 ∘ f2 ∘ f1) x) ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
      crtSubtotalWord src (x ∘ writePrefixLayout (sourceArms src * addressWidth src + subtotalWordWidth src) W_raw fitsRaw ∘ Sum.inl) outIdx := by
  let s := sourceArms src
  let b := addressWidth src
  let B := 2 ^ b
  let c := sourceLog src
  let d := c + 2
  let hc := c + 1
  let h := roundedWordWidth src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let C := 2 ^ (c + 1)
  let s1 := s + 1
  have hh_eq : h = d + hc := by dsimp only [h, d, hc, roundedWordWidth]; omega
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  let sb := s * b
  let sh := s * h
  let sn := s * n
  let s1w := s1 * w
  let rLUData := sb + sh
  let wLUData := sb + sn
  let rSumData := sh + h
  let cLUData := hc + n
  let sSumData := s1w + w
  let rLUScr := W_rLU - rLUData
  let wLUScr := W_wLU - wLUData
  let rSumScr := W_rSum - rSumData
  let cLUScr := W_cLU - cLUData
  let sSumScr := W_sSum - sSumData
  let dataW := sb + w
  let roundRowBase := dataW
  let roundTotBase := roundRowBase + sh
  let wideRowsBase := roundTotBase + h
  let rLUScrBase := wideRowsBase + s1w
  let wLUScrBase := rLUScrBase + rLUScr
  let rSumScrBase := wLUScrBase + wLUScr
  let cLUScrBase := rSumScrBase + rSumScr
  let sSumScrBase := cLUScrBase + cLUScr
  change W_raw = sSumScrBase + sSumScr at hW_raw
  change rLUData ≤ W_rLU at fitsRLU
  change wLUData ≤ W_wLU at fitsWLU
  change rSumData ≤ W_rSum at fitsRSum
  change 1 * hc + 1 * n ≤ W_cLU at fitsCLU
  change sSumData ≤ W_sSum at fitsSSum
  change dataW ≤ W_raw at fitsRaw
  change sb ≤ outIdx.val at hout_ge
  change ∀ q : Fin W_raw, dataW ≤ q.val → x q = false at hxc
  change ∀ j : Fin W_rLU, (eRLU j).val =
    if j.val < sb then j.val
    else if j.val < rLUData then roundRowBase + (j.val - sb)
    else rLUScrBase + (j.val - rLUData) at heRLU_val
  change ∀ j : Fin W_wLU, (eWLU j).val =
    if j.val < sb then j.val
    else if j.val < wLUData then wideRowsBase + ((j.val - sb) / n + 1) * w + (j.val - sb) % n
    else wLUScrBase + (j.val - wLUData) at heWLU_val
  change ∀ j : Fin W_rSum, (eRSum j).val =
    if j.val < sh then roundRowBase + j.val
    else if j.val < rSumData then roundTotBase + (j.val - sh)
    else rSumScrBase + (j.val - rSumData) at heRSum_val
  change ∀ j : Fin W_cLU, (eCLU j).val =
    if j.val < hc then roundTotBase + (d + j.val)
    else if j.val < cLUData then wideRowsBase + (j.val - hc)
    else cLUScrBase + (j.val - cLUData) at heCLU_val
  change ∀ j : Fin W_sSum, (eSSum j).val =
    if j.val < s1w then wideRowsBase + j.val
    else if j.val < sSumData then sb + (j.val - s1w)
    else sSumScrBase + (j.val - sSumData) at heSSum_val
  change ∀ x q, ¬ (roundRowBase ≤ q.val ∧ q.val < roundTotBase) → f1 x q = x q at hf1_outside
  change ∀ x q, ¬ (wideRowsBase + w ≤ q.val ∧ q.val < rLUScrBase) → f2 x q = x q at hf2_outside
  change ∀ x q, ¬ (roundTotBase ≤ q.val ∧ q.val < wideRowsBase) → f3 x q = x q at hf3_outside
  change ∀ x q, ¬ (wideRowsBase ≤ q.val ∧ q.val < wideRowsBase + w) → f4 x q = x q at hf4_outside
  let z1 := f1 x
  let z2 := f2 z1
  let z3 := f3 z2
  let z4 := f4 z3
  dsimp only [Function.comp_apply]
  change f5 z4 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
    crtSubtotalWord src (x ∘ writePrefixLayout dataW W_raw fitsRaw ∘ Sum.inl) outIdx
  let res : Fin sb → Bool := fun j => x ⟨j.val, by omega⟩
  let resVal (i : Fin s) : ℕ :=
    wordVal (fun bit : Fin b => res ⟨i.val * b + bit.val, by
      have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩)
  have hresVal_lt (i : Fin s) : resVal i < B := wordVal_lt _
  -- Step 1: `z1` at `roundRow[i, bit]`
  have hz1_round (i : Fin s) (bit : Fin h) :
      z1 ⟨roundRowBase + i.val * h + bit.val, by
        have h1 := Nat.mul_le_mul_right h i.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩ =
        roundedTableFn src i.val (resVal i) bit.val := by
    have h1 := Nat.mul_le_mul_right h i.isLt; rw [Nat.succ_mul] at h1
    have he : eRLU ⟨sb + (i.val * h + bit.val), by have := bit.isLt; omega⟩ =
        ⟨roundRowBase + i.val * h + bit.val, by have := bit.isLt; omega⟩ := by
      apply Fin.ext; rw [heRLU_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by have := bit.isLt; omega)]; omega
    dsimp only [z1]; rw [hf1_def]
    conv_lhs => rw [← he]
    rw [placedInvolutive_at_data fitsRLU eRLU _ x ⟨sb + (i.val * h + bit.val), by have := bit.isLt; omega⟩]
    dsimp only [parallelLookupWord]
    rw [dite_eq_left (by change sb ≤ sb + (i.val * h + bit.val); omega), he, hxc _ (by dsimp only; omega), Bool.false_xor]
    have hsub : sb + (i.val * h + bit.val) - sb = i.val * h + bit.val := by omega
    have hdiv : (sb + (i.val * h + bit.val) - sb) / h = i.val := by rw [hsub]; exact mul_add_div_right_eq bit.isLt
    have hmod : (sb + (i.val * h + bit.val) - sb) % h = bit.val := by rw [hsub]; exact Nat.mul_add_mod_of_lt bit.isLt
    have harg : wordVal (fun t' : Fin b => x (eRLU ⟨((sb + (i.val * h + bit.val) - sb) / h) * b + t'.val, by
          rw [hdiv]; have h2 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h2; have := t'.isLt; omega⟩)) =
        resVal i := by
      apply congrArg wordVal; funext t'
      have h2 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h2
      have het : eRLU ⟨((sb + (i.val * h + bit.val) - sb) / h) * b + t'.val, by rw [hdiv]; have := t'.isLt; omega⟩ =
          ⟨i.val * b + t'.val, by have := t'.isLt; omega⟩ := by
        apply Fin.ext; rw [heRLU_val]; dsimp only; simp only [hdiv]; rw [ite_eq_left (by have := t'.isLt; omega)]
      rw [het]
    rw [harg, ite_eq_left (hresVal_lt i), hdiv, hmod]
  -- Step 2: `z2` at `wideRows[i + 1, j]`
  have hz2_arm (i : Fin s) (j : Fin w) :
      z2 ⟨wideRowsBase + (i.val + 1) * w + j.val, by
        have h1 := Nat.mul_le_mul_right w (show i.val + 1 < s1 by dsimp only [s1]; omega)
        rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩ =
        (if j.val < n then wideTableFn src i.val (resVal i) j.val else false) := by
    have h1 := Nat.mul_le_mul_right w (show i.val + 1 < s1 by dsimp only [s1]; omega); rw [Nat.succ_mul] at h1
    by_cases hj : j.val < n
    · have h2 := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at h2
      have he : eWLU ⟨sb + (i.val * n + j.val), by omega⟩ =
          ⟨wideRowsBase + (i.val + 1) * w + j.val, by have := j.isLt; omega⟩ := by
        apply Fin.ext; rw [heWLU_val]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Nat.add_sub_cancel_left, mul_add_div_right_eq hj, Nat.mul_add_mod_of_lt hj]
      dsimp only [z2]; rw [hf2_def]
      conv_lhs => rw [← he]
      rw [placedInvolutive_at_data fitsWLU eWLU _ z1 ⟨sb + (i.val * n + j.val), by omega⟩]
      dsimp only [parallelLookupWord]
      rw [dite_eq_left (by change sb ≤ sb + (i.val * n + j.val); omega), he, ite_eq_left hj]
      have h0 : z1 ⟨wideRowsBase + (i.val + 1) * w + j.val, by have := j.isLt; omega⟩ = false := by
        dsimp only [z1]; rw [hf1_outside x _ (by dsimp only; omega)]; exact hxc _ (by dsimp only; omega)
      rw [h0, Bool.false_xor]
      have hsub : sb + (i.val * n + j.val) - sb = i.val * n + j.val := by omega
      have hdiv : (sb + (i.val * n + j.val) - sb) / n = i.val := by rw [hsub]; exact mul_add_div_right_eq hj
      have hmod : (sb + (i.val * n + j.val) - sb) % n = j.val := by rw [hsub]; exact Nat.mul_add_mod_of_lt hj
      have harg : wordVal (fun t' : Fin b => z1 (eWLU ⟨((sb + (i.val * n + j.val) - sb) / n) * b + t'.val, by
            rw [hdiv]; have h3 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h3; have := t'.isLt; omega⟩)) =
          resVal i := by
        apply congrArg wordVal; funext t'
        have h3 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h3
        have het : eWLU ⟨((sb + (i.val * n + j.val) - sb) / n) * b + t'.val, by rw [hdiv]; have := t'.isLt; omega⟩ =
            ⟨i.val * b + t'.val, by have := t'.isLt; omega⟩ := by
          apply Fin.ext; rw [heWLU_val]; dsimp only; simp only [hdiv]; rw [ite_eq_left (by have := t'.isLt; omega)]
        rw [het]; dsimp only [z1]; rw [hf1_outside x _ (by dsimp only; omega)]
      rw [harg, ite_eq_left (hresVal_lt i), hdiv, hmod]
    · rw [ite_eq_right hj]
      have hnot_mem : ¬ ∃ u : Fin wLUData, eWLU ⟨u.val, u.isLt.trans_le fitsWLU⟩ =
          ⟨wideRowsBase + (i.val + 1) * w + j.val, by have := j.isLt; omega⟩ := by
        rintro ⟨u, hu⟩
        have hv := congrArg Fin.val hu; rw [heWLU_val] at hv; dsimp only at hv
        by_cases hu1 : u.val < sb
        · rw [ite_eq_left hu1] at hv; omega
        · rw [ite_eq_right hu1, ite_eq_left u.isLt] at hv
          have hn_pos : 0 < n := pos_of_lt_mul_right' (show u.val - sb < s * n by omega)
          have hmod_lt : (u.val - sb) % n < w := (Nat.mod_lt _ hn_pos).trans_le hn_le_w
          have hrel : ((u.val - sb) / n + 1) * w + (u.val - sb) % n = (i.val + 1) * w + j.val := by omega
          have hmod := congrArg (· % w) hrel
          rw [Nat.mul_add_mod_of_lt hmod_lt, Nat.mul_add_mod_of_lt j.isLt] at hmod
          have : (u.val - sb) % n < n := Nat.mod_lt _ hn_pos
          omega
      dsimp only [z2]; rw [hf2_def]; dsimp only [placedInvolutive]; rw [dite_eq_right hnot_mem]
      dsimp only [z1]; rw [hf1_outside x _ (by dsimp only; omega)]; exact hxc _ (by dsimp only; omega)
  -- Step 3: `z3` at `roundTot[bit]`
  let roundSumVal : ℕ :=
    ∑ i : Fin s, wordVal (fun bit : Fin h => roundedTableFn src i.val (resVal i) bit.val)
  have hz3_tot (bit : Fin h) :
      z3 ⟨roundTotBase + bit.val, by have := bit.isLt; omega⟩ = roundSumVal.testBit bit.val := by
    have he : eRSum ⟨sh + bit.val, by have := bit.isLt; omega⟩ =
        ⟨roundTotBase + bit.val, by have := bit.isLt; omega⟩ := by
      apply Fin.ext; rw [heRSum_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by have := bit.isLt; omega)]; omega
    dsimp only [z3]; rw [hf3_def]
    conv_lhs => rw [← he]
    rw [placedInvolutive_at_data fitsRSum eRSum _ z2 ⟨sh + bit.val, by have := bit.isLt; omega⟩]
    dsimp only [sumTreeWord]
    rw [dite_eq_left (by change sh ≤ sh + bit.val; omega), he]
    have h0 : z2 ⟨roundTotBase + bit.val, by have := bit.isLt; omega⟩ = false := by
      dsimp only [z2, z1]
      rw [hf2_outside _ _ (by dsimp only; omega), hf1_outside _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor, show sh + bit.val - s * h = bit.val by dsimp only [sh]; omega]
    apply congrArg (fun v : ℕ => v.testBit bit.val)
    refine Finset.sum_congr rfl fun i _ => congrArg wordVal (funext fun k => ?_)
    have h1 := Nat.mul_le_mul_right h (show i.val < s from i.isLt); rw [Nat.succ_mul] at h1
    have hek : eRSum ⟨i.val * h + k.val, by have := k.isLt; omega⟩ =
        ⟨roundRowBase + i.val * h + k.val, by have := k.isLt; omega⟩ := by
      apply Fin.ext; rw [heRSum_val]; dsimp only; rw [ite_eq_left (by have := k.isLt; omega)]; omega
    rw [hek]; dsimp only [z2]; rw [hf2_outside _ _ (by dsimp only; omega), hz1_round i k]
  -- Step 4: `z4` at `wideRows[0, j]`
  let qHat : ℕ := wordVal (fun j : Fin hc => roundSumVal.testBit (d + j.val))
  have hz4_row0 (j : Fin w) :
      z4 ⟨wideRowsBase + j.val, by
        have h1 : 1 * w ≤ s1w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
        rw [Nat.one_mul] at h1; have := j.isLt; omega⟩ =
        (if j.val < n then corrTableFn src 0 qHat j.val else false) := by
    have h1 : 1 * w ≤ s1w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega); rw [Nat.one_mul] at h1
    by_cases hj : j.val < n
    · have he : eCLU ⟨hc + j.val, by omega⟩ = ⟨wideRowsBase + j.val, by have := j.isLt; omega⟩ := by
        apply Fin.ext; rw [heCLU_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      dsimp only [z4]; rw [hf4_def]
      conv_lhs => rw [← he]
      rw [placedInvolutive_at_data fitsCLU eCLU _ z3 ⟨hc + j.val, by omega⟩]
      dsimp only [parallelLookupWord]
      rw [dite_eq_left (by change 1 * hc ≤ hc + j.val; omega), he, ite_eq_left hj]
      have h0 : z3 ⟨wideRowsBase + j.val, by have := j.isLt; omega⟩ = false := by
        dsimp only [z3, z2, z1]
        rw [hf3_outside _ _ (by dsimp only; omega), hf2_outside _ _ (by dsimp only; omega),
          hf1_outside _ _ (by dsimp only; omega)]
        exact hxc _ (by dsimp only; omega)
      rw [h0, Bool.false_xor]
      have hsub : hc + j.val - 1 * hc = j.val := by omega
      have hdiv : (hc + j.val - 1 * hc) / n = 0 := by rw [hsub]; exact Nat.div_eq_of_lt hj
      have hmod : (hc + j.val - 1 * hc) % n = j.val := by rw [hsub]; exact Nat.mod_eq_of_lt hj
      have harg : wordVal (fun k : Fin hc => z3 (eCLU ⟨((hc + j.val - 1 * hc) / n) * hc + k.val, by
            rw [hdiv]; have := k.isLt; omega⟩)) = qHat := by
        apply congrArg wordVal; funext k
        have hek : eCLU ⟨((hc + j.val - 1 * hc) / n) * hc + k.val, by rw [hdiv]; have := k.isLt; omega⟩ =
            ⟨roundTotBase + (d + k.val), by have := k.isLt; omega⟩ := by
          apply Fin.ext; rw [heCLU_val]; dsimp only
          simp only [hdiv, Nat.zero_mul, Nat.zero_add]; rw [ite_eq_left k.isLt]
        rw [hek]; exact hz3_tot ⟨d + k.val, by have := k.isLt; omega⟩
      have hqHat_lt : qHat < C := wordVal_lt _
      rw [harg, ite_eq_left hqHat_lt, hdiv, hmod]
    · rw [ite_eq_right hj]
      have hnot_mem : ¬ ∃ u : Fin (1 * hc + 1 * n), eCLU ⟨u.val, u.isLt.trans_le fitsCLU⟩ =
          ⟨wideRowsBase + j.val, by have := j.isLt; omega⟩ := by
        rintro ⟨u, hu⟩
        have hv := congrArg Fin.val hu; rw [heCLU_val] at hv; dsimp only at hv
        by_cases hu1 : u.val < hc
        · rw [ite_eq_left hu1] at hv; omega
        · have hu2 : u.val < cLUData := by have := u.isLt; omega
          rw [ite_eq_right hu1, ite_eq_left hu2] at hv; omega
      dsimp only [z4]; rw [hf4_def]; dsimp only [placedInvolutive]; rw [dite_eq_right hnot_mem]
      dsimp only [z3, z2, z1]
      rw [hf3_outside _ _ (by dsimp only; omega), hf2_outside _ _ (by dsimp only; omega),
        hf1_outside _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
  -- Step 5: `f5 z4` at logical output wire `outIdx` (`sb ≤ outIdx.val < sb + w`)
  let jOut : Fin w := ⟨outIdx.val - sb, by have hout_lt : outIdx.val < sb + w := outIdx.isLt; omega⟩
  have he_out : eSSum ⟨s1w + jOut.val, by have := jOut.isLt; omega⟩ =
      ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    apply Fin.ext; rw [heSSum_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by have := jOut.isLt; omega)]
    dsimp only [jOut]; omega
  rw [hf5_def]
  conv_lhs => rw [← he_out]
  rw [placedInvolutive_at_data fitsSSum eSSum _ z4 ⟨s1w + jOut.val, by have := jOut.isLt; omega⟩]
  dsimp only [sumTreeWord]
  rw [dite_eq_left (by change s1w ≤ s1w + jOut.val; omega), he_out]
  have hout_lt : outIdx.val < dataW := outIdx.isLt
  have hw_le_s1w : w ≤ s1w := by
    have h1 : 1 * w ≤ s1 * w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
    rwa [Nat.one_mul] at h1
  have hz4_out : z4 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ = x ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    dsimp only [z4, z3, z2, z1]
    rw [hf4_outside _ _ (by dsimp only; omega), hf3_outside _ _ (by dsimp only; omega),
      hf2_outside _ _ (by dsimp only; omega), hf1_outside _ _ (by dsimp only; omega)]
  rw [hz4_out]
  have hfin_out : writePrefixLayout dataW W_raw fitsRaw (.inl outIdx) = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ :=
    Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw outIdx)
  dsimp only [crtSubtotalWord]
  rw [dite_eq_left hout_ge]
  dsimp only [Function.comp_apply]; rw [hfin_out]
  apply congrArg (xor _)
  rw [show s1w + jOut.val - s1 * w = jOut.val by dsimp only [s1w]; omega]
  have hres_eq : (fun j : Fin sb => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) = res := by
    funext j; apply congrArg x; apply Fin.ext; exact writePrefixLayout_left_val dataW W_raw fitsRaw _
  rw [hres_eq]
  apply congrArg (fun v : ℕ => v.testBit jOut.val)
  rw [Fin.sum_univ_succ]
  dsimp only [crtSubtotalVal]
  apply congrArg₂ (· + ·)
  · apply congrArg wordVal; funext j
    simp only [Fin.val_zero]
    have hej : eSSum ⟨0 * w + j.val, by have := j.isLt; omega⟩ = ⟨wideRowsBase + j.val, by have := j.isLt; omega⟩ := by
      apply Fin.ext; rw [heSSum_val]; dsimp only; rw [ite_eq_left (by have := j.isLt; omega)]; omega
    rw [hej, hz4_row0 j]
  · refine Finset.sum_congr rfl fun i _ => congrArg wordVal (funext fun j => ?_)
    simp only [Fin.val_succ]
    have h1 := Nat.mul_le_mul_right w (show i.val + 1 < s1 by dsimp only [s1]; omega); rw [Nat.succ_mul] at h1
    have hej : eSSum ⟨(i.val + 1) * w + j.val, by have := j.isLt; omega⟩ =
        ⟨wideRowsBase + (i.val + 1) * w + j.val, by have := j.isLt; omega⟩ := by
      apply Fin.ext; rw [heSSum_val]; dsimp only; rw [ite_eq_left (by have := j.isLt; omega)]; omega
    rw [hej]
    have hge1 : 1 * w ≤ (i.val + 1) * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.one_mul] at hge1
    dsimp only [z4, z3]
    rw [hf4_outside _ _ (by dsimp only; omega), hf3_outside _ _ (by dsimp only; omega), hz2_arm i j]

/-- Pure Query-free, Transducer-free semantic proof of the raw 9-step Stage-2 circuit. -/
private theorem st_raw_semantic (src : Source)
    (W_rLU W_wLU W_rSum W_cLU W_sSum W_raw : ℕ)
    (fitsRLU : sourceArms src * addressWidth src + sourceArms src * roundedWordWidth src ≤ W_rLU)
    (fitsWLU : sourceArms src * addressWidth src + sourceArms src * src.residueWidth ≤ W_wLU)
    (fitsRSum : sourceArms src * roundedWordWidth src + roundedWordWidth src ≤ W_rSum)
    (fitsCLU : 1 * (sourceLog src + 1) + 1 * src.residueWidth ≤ W_cLU)
    (fitsSSum : (sourceArms src + 1) * subtotalWordWidth src + subtotalWordWidth src ≤ W_sSum)
    (fitsRaw : sourceArms src * addressWidth src + subtotalWordWidth src ≤ W_raw)
    (hW_raw :
      let s := sourceArms src; let b := addressWidth src; let hc := sourceLog src + 1
      let h := roundedWordWidth src; let n := src.residueWidth; let w := subtotalWordWidth src
      let s1 := s + 1; let sb := s * b; let sh := s * h; let sn := s * n; let s1w := s1 * w
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let rSumScr := W_rSum - (sh + h); let cLUScr := W_cLU - (hc + n); let sSumScr := W_sSum - (s1w + w)
      W_raw = sb + w + sh + h + s1w + rLUScr + wLUScr + rSumScr + cLUScr + sSumScr)
    (eRLU : Fin W_rLU ↪ Fin W_raw)
    (eWLU : Fin W_wLU ↪ Fin W_raw)
    (eRSum : Fin W_rSum ↪ Fin W_raw)
    (eCLU : Fin W_cLU ↪ Fin W_raw)
    (eSSum : Fin W_sSum ↪ Fin W_raw)
    (heRLU_val : ∀ j : Fin W_rLU,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let w := subtotalWordWidth src; let sb := s * b; let sh := s * h; let s1w := (s + 1) * w
      let rLUData := sb + sh; let roundRowBase := sb + w; let rLUScrBase := roundRowBase + sh + h + s1w
      (eRLU j).val =
        if j.val < sb then j.val
        else if j.val < rLUData then roundRowBase + (j.val - sb)
        else rLUScrBase + (j.val - rLUData))
    (heWLU_val : ∀ j : Fin W_wLU,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let rLUData := sb + sh; let wLUData := sb + sn
      let rLUScr := W_rLU - rLUData; let wideRowsBase := sb + w + sh + h
      let wLUScrBase := wideRowsBase + s1w + rLUScr
      (eWLU j).val =
        if j.val < sb then j.val
        else if j.val < wLUData then wideRowsBase + ((j.val - sb) / n + 1) * w + (j.val - sb) % n
        else wLUScrBase + (j.val - wLUData))
    (heRSum_val : ∀ j : Fin W_rSum,
      let s := sourceArms src; let b := addressWidth src; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let rSumData := sh + h
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let roundRowBase := sb + w; let roundTotBase := roundRowBase + sh
      let rSumScrBase := roundTotBase + h + s1w + rLUScr + wLUScr
      (eRSum j).val =
        if j.val < sh then roundRowBase + j.val
        else if j.val < rSumData then roundTotBase + (j.val - sh)
        else rSumScrBase + (j.val - rSumData))
    (heCLU_val : ∀ j : Fin W_cLU,
      let s := sourceArms src; let b := addressWidth src; let c := sourceLog src
      let d := c + 2; let hc := c + 1; let h := roundedWordWidth src
      let n := src.residueWidth; let w := subtotalWordWidth src; let sb := s * b; let sh := s * h
      let sn := s * n; let s1w := (s + 1) * w; let cLUData := hc + n
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn); let rSumScr := W_rSum - (sh + h)
      let roundTotBase := sb + w + sh; let wideRowsBase := roundTotBase + h
      let cLUScrBase := wideRowsBase + s1w + rLUScr + wLUScr + rSumScr
      (eCLU j).val =
        if j.val < hc then roundTotBase + (d + j.val)
        else if j.val < cLUData then wideRowsBase + (j.val - hc)
        else cLUScrBase + (j.val - cLUData))
    (heSSum_val : ∀ j : Fin W_sSum,
      let s := sourceArms src; let b := addressWidth src; let hc := sourceLog src + 1
      let h := roundedWordWidth src; let n := src.residueWidth; let w := subtotalWordWidth src
      let sb := s * b; let sh := s * h; let sn := s * n; let s1w := (s + 1) * w; let sSumData := s1w + w
      let rLUScr := W_rLU - (sb + sh); let wLUScr := W_wLU - (sb + sn)
      let rSumScr := W_rSum - (sh + h); let cLUScr := W_cLU - (hc + n)
      let wideRowsBase := sb + w + sh + h
      let sSumScrBase := wideRowsBase + s1w + rLUScr + wLUScr + rSumScr + cLUScr
      (eSSum j).val =
        if j.val < s1w then wideRowsBase + j.val
        else if j.val < sSumData then sb + (j.val - s1w)
        else sSumScrBase + (j.val - sSumData))
    (pRLU : Program (Fin W_rLU))
    (pWLU : Program (Fin W_wLU))
    (pRSum : Program (Fin W_rSum))
    (pCLU : Program (Fin W_cLU))
    (pSSum : Program (Fin W_sSum))
    (hRLU_act : ∀ χ, run pRLU (cleanPrefix fitsRLU χ) =
      cleanPrefix fitsRLU (χ ∘ parallelLookupWord (sourceArms src) (addressWidth src) (2 ^ addressWidth src) (roundedWordWidth src) (roundedTableFn src)))
    (hWLU_act : ∀ χ, run pWLU (cleanPrefix fitsWLU χ) =
      cleanPrefix fitsWLU (χ ∘ parallelLookupWord (sourceArms src) (addressWidth src) (2 ^ addressWidth src) src.residueWidth (wideTableFn src)))
    (hRSum_act : ∀ χ, run pRSum (cleanPrefix fitsRSum χ) =
      cleanPrefix fitsRSum (χ ∘ sumTreeWord (sourceArms src) (roundedWordWidth src)))
    (hCLU_act : ∀ χ, run pCLU (cleanPrefix fitsCLU χ) =
      cleanPrefix fitsCLU (χ ∘ parallelLookupWord 1 (sourceLog src + 1) (2 ^ (sourceLog src + 1)) src.residueWidth (corrTableFn src)))
    (hSSum_act : ∀ χ, run pSSum (cleanPrefix fitsSSum χ) =
      cleanPrefix fitsSSum (χ ∘ sumTreeWord (sourceArms src + 1) (subtotalWordWidth src)))
    (φ : Ket (Fin (sourceArms src * addressWidth src + subtotalWordWidth src))) :
    let p1 := pRLU.map (Layer.rename eRLU)
    let p2 := pWLU.map (Layer.rename eWLU)
    let p3 := pRSum.map (Layer.rename eRSum)
    let p4 := pCLU.map (Layer.rename eCLU)
    let p5 := pSSum.map (Layer.rename eSSum)
    run (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ p1)))))))) (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw (φ ∘ crtSubtotalWord src) := by
  let s := sourceArms src
  let b := addressWidth src
  let B := 2 ^ b
  let c := sourceLog src
  let d := c + 2
  let hc := c + 1
  let h := roundedWordWidth src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let C := 2 ^ (c + 1)
  let s1 := s + 1
  have hh_eq : h = d + hc := by dsimp only [h, d, hc, roundedWordWidth]; omega
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  let sb := s * b
  let sh := s * h
  let sn := s * n
  let s1w := s1 * w
  let rLUData := sb + sh
  let wLUData := sb + sn
  let rSumData := sh + h
  let cLUData := hc + n
  let sSumData := s1w + w
  let rLUScr := W_rLU - rLUData
  let wLUScr := W_wLU - wLUData
  let rSumScr := W_rSum - rSumData
  let cLUScr := W_cLU - cLUData
  let sSumScr := W_sSum - sSumData
  let dataW := sb + w
  let roundRowBase := dataW
  let roundTotBase := roundRowBase + sh
  let wideRowsBase := roundTotBase + h
  let rLUScrBase := wideRowsBase + s1w
  let wLUScrBase := rLUScrBase + rLUScr
  let rSumScrBase := wLUScrBase + wLUScr
  let cLUScrBase := rSumScrBase + rSumScr
  let sSumScrBase := cLUScrBase + cLUScr
  change W_raw = sSumScrBase + sSumScr at hW_raw
  change rLUData ≤ W_rLU at fitsRLU
  change wLUData ≤ W_wLU at fitsWLU
  change rSumData ≤ W_rSum at fitsRSum
  change 1 * hc + 1 * n ≤ W_cLU at fitsCLU
  change sSumData ≤ W_sSum at fitsSSum
  change dataW ≤ W_raw at fitsRaw
  change ∀ j : Fin W_rLU, (eRLU j).val =
    if j.val < sb then j.val
    else if j.val < rLUData then roundRowBase + (j.val - sb)
    else rLUScrBase + (j.val - rLUData) at heRLU_val
  change ∀ j : Fin W_wLU, (eWLU j).val =
    if j.val < sb then j.val
    else if j.val < wLUData then wideRowsBase + ((j.val - sb) / n + 1) * w + (j.val - sb) % n
    else wLUScrBase + (j.val - wLUData) at heWLU_val
  change ∀ j : Fin W_rSum, (eRSum j).val =
    if j.val < sh then roundRowBase + j.val
    else if j.val < rSumData then roundTotBase + (j.val - sh)
    else rSumScrBase + (j.val - rSumData) at heRSum_val
  change ∀ j : Fin W_cLU, (eCLU j).val =
    if j.val < hc then roundTotBase + (d + j.val)
    else if j.val < cLUData then wideRowsBase + (j.val - hc)
    else cLUScrBase + (j.val - cLUData) at heCLU_val
  change ∀ j : Fin W_sSum, (eSSum j).val =
    if j.val < s1w then wideRowsBase + j.val
    else if j.val < sSumData then sb + (j.val - s1w)
    else sSumScrBase + (j.val - sSumData) at heSSum_val
  have hwLU_mid_lt (j : ℕ) (h1 : ¬ j < sb) (h2 : j < wLUData) :
      wideRowsBase + ((j - sb) / n + 1) * w + (j - sb) % n < rLUScrBase := by
    have hn_pos : 0 < n := pos_of_lt_mul_right' (show j - sb < s * n by omega)
    have hdiv : (j - sb) / n < s := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by omega)
    have hmod : (j - sb) % n < n := Nat.mod_lt _ hn_pos
    have hmul : ((j - sb) / n + 1 + 1) * w ≤ s1 * w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
    rw [Nat.succ_mul] at hmul; omega
  let p1 := pRLU.map (Layer.rename eRLU)
  let p2 := pWLU.map (Layer.rename eWLU)
  let p3 := pRSum.map (Layer.rename eRSum)
  let p4 := pCLU.map (Layer.rename eCLU)
  let p5 := pSSum.map (Layer.rename eSSum)
  let pRaw := p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ p1)))))))
  change run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ crtSubtotalWord src)
  let f1 := placedInvolutive fitsRLU eRLU (parallelLookupWord s b B h (roundedTableFn src))
  let f2 := placedInvolutive fitsWLU eWLU (parallelLookupWord s b B n (wideTableFn src))
  let f3 := placedInvolutive fitsRSum eRSum (sumTreeWord s h)
  let f4 := placedInvolutive fitsCLU eCLU (parallelLookupWord 1 hc C n (corrTableFn src))
  let f5 := placedInvolutive fitsSSum eSSum (sumTreeWord s1 w)
  have hf1_def : f1 = placedInvolutive fitsRLU eRLU (parallelLookupWord s b B h (roundedTableFn src)) := rfl
  have hf2_def : f2 = placedInvolutive fitsWLU eWLU (parallelLookupWord s b B n (wideTableFn src)) := rfl
  have hf3_def : f3 = placedInvolutive fitsRSum eRSum (sumTreeWord s h) := rfl
  have hf4_def : f4 = placedInvolutive fitsCLU eCLU (parallelLookupWord 1 hc C n (corrTableFn src)) := rfl
  have hf5_def : f5 = placedInvolutive fitsSSum eSSum (sumTreeWord s1 w) := rfl
  have hf1_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (roundRowBase ≤ q.val ∧ q.val < roundTotBase)) : f1 x q = x q := by
    by_cases hmem : ∃ i : Fin rLUData, eRLU ⟨i.val, i.isLt.trans_le fitsRLU⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < sb
      · dsimp only [f1]; rw [placedInvolutive_at_data fitsRLU eRLU _ x i]
        dsimp only [parallelLookupWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heRLU_val]; dsimp only; rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f1, placedInvolutive]; rw [dite_eq_right hmem]
  have hf2_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (wideRowsBase + w ≤ q.val ∧ q.val < rLUScrBase)) : f2 x q = x q := by
    by_cases hmem : ∃ i : Fin wLUData, eWLU ⟨i.val, i.isLt.trans_le fitsWLU⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < sb
      · dsimp only [f2]; rw [placedInvolutive_at_data fitsWLU eWLU _ x i]
        dsimp only [parallelLookupWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heWLU_val]; dsimp only; rw [ite_eq_right hi, ite_eq_left i.isLt]
        have hlt := hwLU_mid_lt i.val hi i.isLt
        have hge : 1 * w ≤ ((i.val - sb) / n + 1) * w := Nat.mul_le_mul_right w (Nat.succ_le_succ (Nat.zero_le _))
        rw [Nat.one_mul] at hge; omega
    · dsimp only [f2, placedInvolutive]; rw [dite_eq_right hmem]
  have hf3_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (roundTotBase ≤ q.val ∧ q.val < wideRowsBase)) : f3 x q = x q := by
    by_cases hmem : ∃ i : Fin rSumData, eRSum ⟨i.val, i.isLt.trans_le fitsRSum⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < sh
      · dsimp only [f3]; rw [placedInvolutive_at_data fitsRSum eRSum _ x i]
        dsimp only [sumTreeWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heRSum_val]; dsimp only; rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f3, placedInvolutive]; rw [dite_eq_right hmem]
  have hf4_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (wideRowsBase ≤ q.val ∧ q.val < wideRowsBase + w)) : f4 x q = x q := by
    by_cases hmem : ∃ i : Fin (1 * hc + 1 * n), eCLU ⟨i.val, i.isLt.trans_le fitsCLU⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < hc
      · dsimp only [f4]; rw [placedInvolutive_at_data fitsCLU eCLU _ x i]
        dsimp only [parallelLookupWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heCLU_val]; dsimp only
        have hi2 : i.val < cLUData := by have := i.isLt; omega
        rw [ite_eq_right hi, ite_eq_left hi2]; omega
    · dsimp only [f4, placedInvolutive]; rw [dite_eq_right hmem]
  have hf5_only_out (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (sb ≤ q.val ∧ q.val < dataW)) : f5 x q = x q := by
    by_cases hmem : ∃ i : Fin sSumData, eSSum ⟨i.val, i.isLt.trans_le fitsSSum⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < s1w
      · dsimp only [f5]; rw [placedInvolutive_at_data fitsSSum eSSum _ x i]
        dsimp only [sumTreeWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heSSum_val]; dsimp only; rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f5, placedInvolutive]; rw [dite_eq_right hmem]
  have hr1_scr (j : Fin W_rLU) (hj : rLUData ≤ j.val) : rLUScrBase ≤ (eRLU j).val := by
    rw [heRLU_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hr2_scr (j : Fin W_wLU) (hj : wLUData ≤ j.val) : rLUScrBase ≤ (eWLU j).val := by
    rw [heWLU_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hr3_scr (j : Fin W_rSum) (hj : rSumData ≤ j.val) : rLUScrBase ≤ (eRSum j).val := by
    rw [heRSum_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hr4_scr (j : Fin W_cLU) (hj : 1 * hc + 1 * n ≤ j.val) : rLUScrBase ≤ (eCLU j).val := by
    rw [heCLU_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hr5_scr (j : Fin W_sSum) (hj : sSumData ≤ j.val) : rLUScrBase ≤ (eSSum j).val := by
    rw [heSSum_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hw_le_s1w : w ≤ s1w := by
    have h1 : 1 * w ≤ s1 * w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
    rwa [Nat.one_mul] at h1
  let gFwd := f1 ∘ f2 ∘ f3 ∘ f4
  let gRev := f4 ∘ f3 ∘ f2 ∘ f1
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ gRev) := by
    have s1_act : run p1 (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ f1 := by
      have h := placed_cleanPrefix_perm fitsRLU eRLU pRLU
        (parallelLookupWord s b B h (roundedTableFn src)) hRLU_act (cleanPrefix fitsRaw φ) (by
        intro x ⟨j, hj, hxt⟩; have := hr1_scr j hj
        have h0 := cleanPrefix_zero_of_step_fix fitsRaw φ id x (eRLU j) (by omega) rfl hxt
        simpa only [Function.comp_apply, id_eq] using h0)
      rw [h, ← hf1_def]
    have s2_act : run p2 (cleanPrefix fitsRaw φ ∘ f1) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2) := by
      have h := placed_cleanPrefix_perm fitsWLU eWLU pWLU
        (parallelLookupWord s b B n (wideTableFn src)) hWLU_act (cleanPrefix fitsRaw φ ∘ f1) (by
        intro x ⟨j, hj, hxt⟩; have := hr2_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ f1 x (eWLU j) (by omega) (hf1_outside x _ (by omega)) hxt)
      rw [h, ← hf2_def]; simp only [Function.comp_assoc]
    have s3_act : run p3 (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2)) = cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3) := by
      have h := placed_cleanPrefix_perm fitsRSum eRSum pRSum
        (sumTreeWord s h) hRSum_act (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2)) (by
        intro x ⟨j, hj, hxt⟩; have := hr3_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (f1 ∘ f2) x (eRSum j) (by omega)
          (by dsimp only [Function.comp_apply]; rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega)]) hxt)
      rw [h, ← hf3_def]; simp only [Function.comp_assoc]
    have s4_act : run p4 (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3)) = cleanPrefix fitsRaw φ ∘ gFwd := by
      have h := placed_cleanPrefix_perm fitsCLU eCLU pCLU
        (parallelLookupWord 1 hc C n (corrTableFn src)) hCLU_act (cleanPrefix fitsRaw φ ∘ (f1 ∘ f2 ∘ f3)) (by
        intro x ⟨j, hj, hxt⟩; have := hr4_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (f1 ∘ f2 ∘ f3) x (eCLU j) (by omega)
          (by dsimp only [Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega)]) hxt)
      rw [h, ← hf4_def]; simp only [gFwd, Function.comp_assoc]
    have s5_act : run p5 (cleanPrefix fitsRaw φ ∘ gFwd) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5) := by
      have h := placed_cleanPrefix_perm fitsSSum eSSum pSSum
        (sumTreeWord s1 w) hSSum_act (cleanPrefix fitsRaw φ ∘ gFwd) (by
        intro x ⟨j, hj, hxt⟩; have := hr5_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ gFwd x (eSSum j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega),
                hf4_outside _ _ (by omega)]) hxt)
      rw [h, ← hf5_def]; simp only [Function.comp_assoc]
    have s6_act : run p4 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4) := by
      have h := placed_cleanPrefix_perm fitsCLU eCLU pCLU
        (parallelLookupWord 1 hc C n (corrTableFn src)) hCLU_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5)) (by
        intro x ⟨j, hj, hxt⟩; have := hr4_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f5) x (eCLU j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega),
                hf4_outside _ _ (by omega), hf5_only_out _ _ (by omega)]) hxt)
      rw [h, ← hf4_def]; simp only [Function.comp_assoc]
    have s7_act : run p3 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3) := by
      have h := placed_cleanPrefix_perm fitsRSum eRSum pRSum
        (sumTreeWord s h) hRSum_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4)) (by
        intro x ⟨j, hj, hxt⟩; have := hr3_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f5 ∘ f4) x (eRSum j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega),
                hf4_outside _ _ (by omega), hf5_only_out _ _ (by omega), hf4_outside _ _ (by omega)]) hxt)
      rw [h, ← hf3_def]; simp only [Function.comp_assoc]
    have s8_act : run p2 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3 ∘ f2) := by
      have h := placed_cleanPrefix_perm fitsWLU eWLU pWLU
        (parallelLookupWord s b B n (wideTableFn src)) hWLU_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3)) (by
        intro x ⟨j, hj, hxt⟩; have := hr2_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f5 ∘ f4 ∘ f3) x (eWLU j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega),
                hf4_outside _ _ (by omega), hf5_only_out _ _ (by omega), hf4_outside _ _ (by omega),
                hf3_outside _ _ (by omega)]) hxt)
      rw [h, ← hf2_def]; simp only [Function.comp_assoc]
    have s9_act : run p1 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3 ∘ f2)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ gRev) := by
      have h := placed_cleanPrefix_perm fitsRLU eRLU pRLU
        (parallelLookupWord s b B h (roundedTableFn src)) hRLU_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f5 ∘ f4 ∘ f3 ∘ f2)) (by
        intro x ⟨j, hj, hxt⟩; have := hr1_scr j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f5 ∘ f4 ∘ f3 ∘ f2) x (eRLU j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]
              rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega), hf3_outside _ _ (by omega),
                hf4_outside _ _ (by omega), hf5_only_out _ _ (by omega), hf4_outside _ _ (by omega),
                hf3_outside _ _ (by omega), hf2_outside _ _ (by omega)]) hxt)
      rw [h, ← hf1_def]; simp only [gRev, Function.comp_assoc]
    simp only [pRaw, run_append]
    rw [s1_act, s2_act, s3_act, s4_act, s5_act, s6_act, s7_act, s8_act, s9_act]
  rw [hrun_all, ← Function.comp_assoc, ← Function.comp_assoc]
  have hf1_inv : Function.Involutive f1 :=
    placedInvolutive_involutive fitsRLU eRLU (parallelLookupWord_involutive s b B h (roundedTableFn src))
  have hf2_inv : Function.Involutive f2 :=
    placedInvolutive_involutive fitsWLU eWLU (parallelLookupWord_involutive s b B n (wideTableFn src))
  have hf3_inv : Function.Involutive f3 :=
    placedInvolutive_involutive fitsRSum eRSum (sumTreeWord_involutive s h)
  have hf4_inv : Function.Involutive f4 :=
    placedInvolutive_involutive fitsCLU eCLU (parallelLookupWord_involutive 1 hc C n (corrTableFn src))
  have hInv (x : Fin W_raw → Bool) : gFwd (gRev x) = x := by
    dsimp only [gFwd, gRev, Function.comp_apply]
    rw [hf4_inv, hf3_inv, hf2_inv, hf1_inv]
  have hgFwd_fix_out (x : Fin W_raw → Bool) (q : Fin W_raw) (h1 : sb ≤ q.val) (h2 : q.val < dataW) :
      gFwd x q = x q := by
    dsimp only [gFwd, Function.comp_apply]
    rw [hf1_outside _ _ (by omega), hf2_outside _ _ (by omega),
      hf3_outside _ _ (by omega), hf4_outside _ _ (by omega)]
  have hgFwd_indep_out : ∀ x₁ x₂ : Fin W_raw → Bool,
      (∀ q : Fin W_raw, ¬ (sb ≤ q.val ∧ q.val < dataW) → x₁ q = x₂ q) →
      ∀ q : Fin W_raw, ¬ (sb ≤ q.val ∧ q.val < dataW) → gFwd x₁ q = gFwd x₂ q := by
    have hi1 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → f1 a q = f1 b q := by
      intro a b hab q hq; dsimp only [f1, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin rLUData => a (eRLU ⟨j.val, j.isLt.trans_le fitsRLU⟩)) =
            (fun j : Fin rLUData => b (eRLU ⟨j.val, j.isLt.trans_le fitsRLU⟩)) := by
          funext j; apply hab; rw [heRLU_val]; dsimp only; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    have hi2 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → f2 a q = f2 b q := by
      intro a b hab q hq; dsimp only [f2, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin wLUData => a (eWLU ⟨j.val, j.isLt.trans_le fitsWLU⟩)) =
            (fun j : Fin wLUData => b (eWLU ⟨j.val, j.isLt.trans_le fitsWLU⟩)) := by
          funext j; apply hab; rw [heWLU_val]; dsimp only; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    have hi3 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → f3 a q = f3 b q := by
      intro a b hab q hq; dsimp only [f3, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin rSumData => a (eRSum ⟨j.val, j.isLt.trans_le fitsRSum⟩)) =
            (fun j : Fin rSumData => b (eRSum ⟨j.val, j.isLt.trans_le fitsRSum⟩)) := by
          funext j; apply hab; rw [heRSum_val]; dsimp only; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    have hi4 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (sb ≤ q.val ∧ q.val < dataW) → f4 a q = f4 b q := by
      intro a b hab q hq; dsimp only [f4, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin (1 * hc + 1 * n) => a (eCLU ⟨j.val, j.isLt.trans_le fitsCLU⟩)) =
            (fun j : Fin (1 * hc + 1 * n) => b (eCLU ⟨j.val, j.isLt.trans_le fitsCLU⟩)) := by
          funext j; apply hab; rw [heCLU_val]; dsimp only; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    intro x₁ x₂ h12 q hq
    dsimp only [gFwd, Function.comp_apply]
    have h4 := hi4 x₁ x₂ h12
    have h3 := hi3 (f4 x₁) (f4 x₂) h4
    have h2 := hi2 (f3 (f4 x₁)) (f3 (f4 x₂)) h3
    exact hi1 (f2 (f3 (f4 x₁))) (f2 (f3 (f4 x₂))) h2 q hq
  refine conjugate_cleanPrefix (inW := sb) fitsRaw φ gFwd gRev f5 hInv
    hgFwd_fix_out hgFwd_indep_out hf5_only_out (crtSubtotalWord src)
    (fun v i hi => by dsimp only [crtSubtotalWord]; rw [dite_eq_right (by dsimp only [sb, s, b] at hi; omega)]) ?_
  intro x hxc outIdx hout_ge
  exact st_forward_trace src W_rLU W_wLU W_rSum W_cLU W_sSum W_raw
    fitsRLU fitsWLU fitsRSum fitsCLU fitsSSum fitsRaw hW_raw
    eRLU eWLU eRSum eCLU eSSum heRLU_val heWLU_val heRSum_val heCLU_val heSSum_val
    f1 f2 f3 f4 f5 hf1_def hf2_def hf3_def hf4_def hf5_def
    hf1_outside hf2_outside hf3_outside hf4_outside x hxc outIdx hout_ge

set_option maxHeartbeats 1200000 in
theorem emitCRTSubtotal_exact (src : Source) :
    ∃ (W : ℕ) (fits : sourceArms src * addressWidth src + subtotalWordWidth src ≤ W)
      (p : Program (Fin W)),
      read (emitCRTSubtotal.output src.tape).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (src.tape.length + 2) ^ emitCRTSubtotal.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (sourceArms src * addressWidth src + subtotalWordWidth src)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ crtSubtotalWord src) := by
  let t := src.tape
  let s := sourceArms src
  let b := addressWidth src
  let B := 2 ^ b
  let c := sourceLog src
  let d := c + 2
  let hc := c + 1
  let h := roundedWordWidth src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let C := 2 ^ (c + 1)
  let s1 := s + 1
  have hh_eq : h = d + hc := by dsimp only [h, d, hc, roundedWordWidth]; omega
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  -- Queries matching `emitCRTSubtotal`
  let sQ := srcArmsQ
  let bQ := srcAddrWidthQ
  let B_Q := srcAddrRowsQ
  let dQ := srcShiftQ
  let hcQ := srcHighWidthQ
  let hQ := srcRoundedWidthQ
  let nQ := srcResWidthQ
  let wQ := srcSubtotalWidthQ
  let C_Q := srcCorrRowsQ
  let s1Q := st_s1Q
  let roundLU := st_roundLU
  let wideLU := st_wideLU
  let roundSum := st_roundSum
  let corrLU := st_corrLU
  let subSum := st_subSum
  have hsQ (i : ℕ) : sQ.eval t i = s := srcArmsQ_eval src i
  have hbQ (i : ℕ) : bQ.eval t i = b := srcAddrWidthQ_eval src i
  have hB_Q (i : ℕ) : B_Q.eval t i = B := srcAddrRowsQ_eval src i
  have hdQ (i : ℕ) : dQ.eval t i = d := srcShiftQ_eval src i
  have hhcQ (i : ℕ) : hcQ.eval t i = hc := srcHighWidthQ_eval src i
  have hhQ (i : ℕ) : hQ.eval t i = h := srcRoundedWidthQ_eval src i
  have hnQ (i : ℕ) : nQ.eval t i = n := srcResWidthQ_eval src i
  have hwQ (i : ℕ) : wQ.eval t i = w := srcSubtotalWidthQ_eval src i
  have hC_Q (i : ℕ) : C_Q.eval t i = C := srcCorrRowsQ_eval src i
  have hs1Q (i : ℕ) : s1Q.eval t i = s1 := by rw [show s1Q = addQ sQ (smallQuery 1) from rfl, addQ_eval, hsQ, smallQuery_eval]
  -- Verify table queries match `roundedTableFn`, `wideTableFn`, `corrTableFn`
  have hroundTable : ∀ (iQ vQ bitQ : Query) (pos : ℕ),
      iQ.eval t pos < s → vQ.eval t pos < B → bitQ.eval t pos < h →
      (roundedTableBitQ iQ vQ bitQ).eval t pos =
        (roundedTableFn src (iQ.eval t pos) (vQ.eval t pos) (bitQ.eval t pos)).toNat := by
    intro iQ vQ bitQ pos hi hv hbit
    let idx := (iQ.eval t pos * B + vQ.eval t pos) * h + bitQ.eval t pos
    have hidx_lt : idx < ((ShorRawCRTArm.emitTruth false).output t).length := by
      rw [ShorRawCRTArm.emitTruth_length false src]
      change idx < s * (B * h)
      have h1 : (iQ.eval t pos + 1) * B ≤ s * B := Nat.mul_le_mul_right B hi
      rw [Nat.succ_mul] at h1
      have h2 : (iQ.eval t pos * B + vQ.eval t pos + 1) * h ≤ (s * B) * h :=
        Nat.mul_le_mul_right h (by omega)
      rw [Nat.succ_mul] at h2
      dsimp only [idx]; rw [← Nat.mul_assoc]; omega
    rw [roundedTableBitQ, bit0Q_eval]
    have harg : (addQ (mulQ (addQ (mulQ iQ srcAddrRowsQ) vQ) srcRoundedWidthQ) bitQ).eval t pos = idx := by
      rw [addQ_eval, mulQ_eval, addQ_eval, mulQ_eval, hB_Q pos, hhQ pos]
    change (((ShorRawCRTArm.emitTruth false).bitQuery.eval t _).testBit 0).toNat = _
    rw [harg]
    apply congrArg Bool.toNat
    dsimp only [roundedTableFn]
    rw [Input.read, dite_eq_left hidx_lt]; rfl
  have hwideTable : ∀ (iQ vQ bitQ : Query) (pos : ℕ),
      iQ.eval t pos < s → vQ.eval t pos < B → bitQ.eval t pos < n →
      (wideTableBitQ iQ vQ bitQ).eval t pos =
        (wideTableFn src (iQ.eval t pos) (vQ.eval t pos) (bitQ.eval t pos)).toNat := by
    intro iQ vQ bitQ pos hi hv hbit
    let idx := (iQ.eval t pos * B + vQ.eval t pos) * n + bitQ.eval t pos
    have hidx_lt : idx < ((ShorRawCRTArm.emitTruth true).output t).length := by
      rw [ShorRawCRTArm.emitTruth_length true src]
      change idx < s * (B * n)
      have h1 : (iQ.eval t pos + 1) * B ≤ s * B := Nat.mul_le_mul_right B hi
      rw [Nat.succ_mul] at h1
      have h2 : (iQ.eval t pos * B + vQ.eval t pos + 1) * n ≤ (s * B) * n :=
        Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h2
      dsimp only [idx]; rw [← Nat.mul_assoc]; omega
    rw [wideTableBitQ, bit0Q_eval]
    have harg : (addQ (mulQ (addQ (mulQ iQ srcAddrRowsQ) vQ) srcResWidthQ) bitQ).eval t pos = idx := by
      rw [addQ_eval, mulQ_eval, addQ_eval, mulQ_eval, hB_Q pos, hnQ pos]
    change (((ShorRawCRTArm.emitTruth true).bitQuery.eval t _).testBit 0).toNat = _
    rw [harg]
    apply congrArg Bool.toNat
    dsimp only [wideTableFn]
    rw [Input.read, dite_eq_left hidx_lt]; rfl
  have hcorrTable : ∀ (sQ' rowQ bitQ : Query) (pos : ℕ),
      sQ'.eval t pos < 1 → rowQ.eval t pos < C → bitQ.eval t pos < n →
      (corrTableBitQ sQ' rowQ bitQ).eval t pos =
        (corrTableFn src (sQ'.eval t pos) (rowQ.eval t pos) (bitQ.eval t pos)).toNat := by
    intro sQ' rowQ bitQ pos _ hrow hbit
    let idx := rowQ.eval t pos * n + bitQ.eval t pos
    have hidx_lt : idx < ((ShorWideCorrectionTape.sourceCorrectionMatrix productRemainderBits.query).output t).length := by
      change idx < sourceMatrixLength.eval t 0
      rw [sourceMatrixLength_eval src]
      have h1 : (rowQ.eval t pos + 1) * n ≤ C * n := Nat.mul_le_mul_right n hrow
      rw [Nat.succ_mul] at h1
      dsimp only [idx, C, c, n, sourceLog, sourceArms] at *; omega
    rw [corrTableBitQ, bit0Q_eval]
    have harg : (addQ (mulQ rowQ srcResWidthQ) bitQ).eval t pos = idx := by
      rw [addQ_eval, mulQ_eval, hnQ pos]
    change (((ShorWideCorrectionTape.sourceCorrectionMatrix productRemainderBits.query).bitQuery.eval t _).testBit 0).toNat = _
    rw [harg]
    apply congrArg Bool.toNat
    dsimp only [corrTableFn]
    rw [Input.read, dite_eq_left hidx_lt]; rfl
  -- Decode all 5 constant-depth sub-circuits
  obtain ⟨W_rLU, fitsRLU, pRLU, hRLU_read, hRLU_dep, hd1, hRLU_act⟩ :=
    emitParallelTableLookup_exact sQ bQ B_Q hQ roundedTableBitQ t (roundedTableFn src)
      (hsQ 0) (hbQ 0) (hB_Q 0) (hhQ 0) (le_refl B) hroundTable
  obtain ⟨clRLU, hbytesRLU, hd1b⟩ := decodedWidthSource roundLU t pRLU hRLU_read
  have hWrLU : (declaredCircuitWidth roundLU).eval t 0 = W_rLU :=
    declaredCircuitWidth_coded roundLU t ⟨W_rLU, clRLU⟩ hbytesRLU 0
  clear hd1 hd1b hbytesRLU clRLU hroundTable
  obtain ⟨W_wLU, fitsWLU, pWLU, hWLU_read, hWLU_dep, hd2, hWLU_act⟩ :=
    emitParallelTableLookup_exact sQ bQ B_Q nQ wideTableBitQ t (wideTableFn src)
      (hsQ 0) (hbQ 0) (hB_Q 0) (hnQ 0) (le_refl B) hwideTable
  obtain ⟨clWLU, hbytesWLU, hd2b⟩ := decodedWidthSource wideLU t pWLU hWLU_read
  have hWwLU : (declaredCircuitWidth wideLU).eval t 0 = W_wLU :=
    declaredCircuitWidth_coded wideLU t ⟨W_wLU, clWLU⟩ hbytesWLU 0
  clear hd2 hd2b hbytesWLU clWLU hwideTable
  obtain ⟨W_rSum, fitsRSum, pRSum, hRSum_read, hRSum_dep, hd3, hRSum_act⟩ :=
    emitManySum_exact sQ hQ t (hsQ 0) (hhQ 0)
  obtain ⟨clRSum, hbytesRSum, hd3b⟩ := decodedWidthSource roundSum t pRSum hRSum_read
  have hWrSum : (declaredCircuitWidth roundSum).eval t 0 = W_rSum :=
    declaredCircuitWidth_coded roundSum t ⟨W_rSum, clRSum⟩ hbytesRSum 0
  clear hd3 hd3b hbytesRSum clRSum
  obtain ⟨W_cLU, fitsCLU, pCLU, hCLU_read, hCLU_dep, hd4, hCLU_act⟩ :=
    emitParallelTableLookup_exact (smallQuery 1) hcQ C_Q nQ corrTableBitQ t (corrTableFn src)
      (smallQuery_eval 1 t 0) (hhcQ 0) (hC_Q 0) (hnQ 0) (le_refl C) hcorrTable
  obtain ⟨clCLU, hbytesCLU, hd4b⟩ := decodedWidthSource corrLU t pCLU hCLU_read
  have hWcLU : (declaredCircuitWidth corrLU).eval t 0 = W_cLU :=
    declaredCircuitWidth_coded corrLU t ⟨W_cLU, clCLU⟩ hbytesCLU 0
  clear hd4 hd4b hbytesCLU clCLU hcorrTable
  obtain ⟨W_sSum, fitsSSum, pSSum, hSSum_read, hSSum_dep, hd5, hSSum_act⟩ :=
    emitManySum_exact s1Q wQ t (hs1Q 0) (hwQ 0)
  obtain ⟨clSSum, hbytesSSum, hd5b⟩ := decodedWidthSource subSum t pSSum hSSum_read
  have hWsSum : (declaredCircuitWidth subSum).eval t 0 = W_sSum :=
    declaredCircuitWidth_coded subSum t ⟨W_sSum, clSSum⟩ hbytesSSum 0
  clear hd5 hd5b hbytesSSum clSSum
  -- Wire layout constants
  let sb := s * b
  let sh := s * h
  let sn := s * n
  let s1w := s1 * w
  let rLUData := sb + sh
  let wLUData := sb + sn
  let rSumData := sh + h
  let cLUData := hc + n
  let sSumData := s1w + w
  have hcLUData_eq : 1 * hc + 1 * n = cLUData := by dsimp only [cLUData]; omega
  have fitsCLU' : cLUData ≤ W_cLU := by omega
  let rLUScr := W_rLU - rLUData
  let wLUScr := W_wLU - wLUData
  let rSumScr := W_rSum - rSumData
  let cLUScr := W_cLU - cLUData
  let sSumScr := W_sSum - sSumData
  let dataW := sb + w
  let roundRowBase := dataW
  let roundTotBase := roundRowBase + sh
  let wideRowsBase := roundTotBase + h
  let rLUScrBase := wideRowsBase + s1w
  let wLUScrBase := rLUScrBase + rLUScr
  let rSumScrBase := wLUScrBase + wLUScr
  let cLUScrBase := rSumScrBase + rSumScr
  let sSumScrBase := cLUScrBase + cLUScr
  let W_raw := sSumScrBase + sSumScr
  -- Query abbreviations matching `emitCRTSubtotal` (reusing named `st_*` constants!)
  let W_rLU_Q := st_W_rLU_Q
  let W_wLU_Q := st_W_wLU_Q
  let W_rSum_Q := st_W_rSum_Q
  let W_cLU_Q := st_W_cLU_Q
  let W_sSum_Q := st_W_sSum_Q
  let sbQ := st_sbQ
  let shQ := st_shQ
  let snQ := st_snQ
  let s1wQ := st_s1wQ
  let rLUData_Q := st_rLUData_Q
  let wLUData_Q := st_wLUData_Q
  let rSumData_Q := st_rSumData_Q
  let cLUData_Q := st_cLUData_Q
  let sSumData_Q := st_sSumData_Q
  let rLUScr_Q := st_rLUScr_Q
  let wLUScr_Q := st_wLUScr_Q
  let rSumScr_Q := st_rSumScr_Q
  let cLUScr_Q := st_cLUScr_Q
  let sSumScr_Q := st_sSumScr_Q
  let dataW_Q := st_dataW_Q
  let roundRowBase_Q := st_roundRowBase_Q
  let roundTotBase_Q := st_roundTotBase_Q
  let wideRowsBase_Q := st_wideRowsBase_Q
  let rLUScrBase_Q := st_rLUScrBase_Q
  let wLUScrBase_Q := st_wLUScrBase_Q
  let rSumScrBase_Q := st_rSumScrBase_Q
  let cLUScrBase_Q := st_cLUScrBase_Q
  let sSumScrBase_Q := st_sSumScrBase_Q
  let W_raw_Q := st_W_raw_Q
  have hW_rLU_Q (i : ℕ) : W_rLU_Q.eval t i = W_rLU := (constQ_eval _ t i).trans hWrLU
  have hW_wLU_Q (i : ℕ) : W_wLU_Q.eval t i = W_wLU := (constQ_eval _ t i).trans hWwLU
  have hW_rSum_Q (i : ℕ) : W_rSum_Q.eval t i = W_rSum := (constQ_eval _ t i).trans hWrSum
  have hW_cLU_Q (i : ℕ) : W_cLU_Q.eval t i = W_cLU := (constQ_eval _ t i).trans hWcLU
  have hW_sSum_Q (i : ℕ) : W_sSum_Q.eval t i = W_sSum := (constQ_eval _ t i).trans hWsSum
  have hsbQ (i : ℕ) : sbQ.eval t i = sb := by rw [show sbQ = mulQ sQ bQ from rfl, mulQ_eval, hsQ, hbQ]
  have hshQ (i : ℕ) : shQ.eval t i = sh := by rw [show shQ = mulQ sQ hQ from rfl, mulQ_eval, hsQ, hhQ]
  have hsnQ (i : ℕ) : snQ.eval t i = sn := by rw [show snQ = mulQ sQ nQ from rfl, mulQ_eval, hsQ, hnQ]
  have hs1wQ (i : ℕ) : s1wQ.eval t i = s1w := by rw [show s1wQ = mulQ s1Q wQ from rfl, mulQ_eval, hs1Q, hwQ]
  have hrLUData_Q (i : ℕ) : rLUData_Q.eval t i = rLUData := by rw [show rLUData_Q = addQ sbQ shQ from rfl, addQ_eval, hsbQ, hshQ]
  have hwLUData_Q (i : ℕ) : wLUData_Q.eval t i = wLUData := by rw [show wLUData_Q = addQ sbQ snQ from rfl, addQ_eval, hsbQ, hsnQ]
  have hrSumData_Q (i : ℕ) : rSumData_Q.eval t i = rSumData := by rw [show rSumData_Q = addQ shQ hQ from rfl, addQ_eval, hshQ, hhQ]
  have hcLUData_Q (i : ℕ) : cLUData_Q.eval t i = cLUData := by rw [show cLUData_Q = addQ hcQ nQ from rfl, addQ_eval, hhcQ, hnQ]
  have hsSumData_Q (i : ℕ) : sSumData_Q.eval t i = sSumData := by rw [show sSumData_Q = addQ s1wQ wQ from rfl, addQ_eval, hs1wQ, hwQ]
  have hrLUScr_Q (i : ℕ) : rLUScr_Q.eval t i = rLUScr := by rw [show rLUScr_Q = subQ W_rLU_Q rLUData_Q from rfl, subQ_eval, hW_rLU_Q, hrLUData_Q]
  have hwLUScr_Q (i : ℕ) : wLUScr_Q.eval t i = wLUScr := by rw [show wLUScr_Q = subQ W_wLU_Q wLUData_Q from rfl, subQ_eval, hW_wLU_Q, hwLUData_Q]
  have hrSumScr_Q (i : ℕ) : rSumScr_Q.eval t i = rSumScr := by rw [show rSumScr_Q = subQ W_rSum_Q rSumData_Q from rfl, subQ_eval, hW_rSum_Q, hrSumData_Q]
  have hcLUScr_Q (i : ℕ) : cLUScr_Q.eval t i = cLUScr := by rw [show cLUScr_Q = subQ W_cLU_Q cLUData_Q from rfl, subQ_eval, hW_cLU_Q, hcLUData_Q]
  have hsSumScr_Q (i : ℕ) : sSumScr_Q.eval t i = sSumScr := by rw [show sSumScr_Q = subQ W_sSum_Q sSumData_Q from rfl, subQ_eval, hW_sSum_Q, hsSumData_Q]
  have hroundRowBase_Q (i : ℕ) : roundRowBase_Q.eval t i = roundRowBase := by rw [show roundRowBase_Q = addQ sbQ wQ from rfl, addQ_eval, hsbQ, hwQ]
  have hroundTotBase_Q (i : ℕ) : roundTotBase_Q.eval t i = roundTotBase := by rw [show roundTotBase_Q = addQ roundRowBase_Q shQ from rfl, addQ_eval, hroundRowBase_Q, hshQ]
  have hwideRowsBase_Q (i : ℕ) : wideRowsBase_Q.eval t i = wideRowsBase := by rw [show wideRowsBase_Q = addQ roundTotBase_Q hQ from rfl, addQ_eval, hroundTotBase_Q, hhQ]
  have hrLUScrBase_Q (i : ℕ) : rLUScrBase_Q.eval t i = rLUScrBase := by rw [show rLUScrBase_Q = addQ wideRowsBase_Q s1wQ from rfl, addQ_eval, hwideRowsBase_Q, hs1wQ]
  have hwLUScrBase_Q (i : ℕ) : wLUScrBase_Q.eval t i = wLUScrBase := by rw [show wLUScrBase_Q = addQ rLUScrBase_Q rLUScr_Q from rfl, addQ_eval, hrLUScrBase_Q, hrLUScr_Q]
  have hrSumScrBase_Q (i : ℕ) : rSumScrBase_Q.eval t i = rSumScrBase := by rw [show rSumScrBase_Q = addQ wLUScrBase_Q wLUScr_Q from rfl, addQ_eval, hwLUScrBase_Q, hwLUScr_Q]
  have hcLUScrBase_Q (i : ℕ) : cLUScrBase_Q.eval t i = cLUScrBase := by rw [show cLUScrBase_Q = addQ rSumScrBase_Q rSumScr_Q from rfl, addQ_eval, hrSumScrBase_Q, hrSumScr_Q]
  have hsSumScrBase_Q (i : ℕ) : sSumScrBase_Q.eval t i = sSumScrBase := by rw [show sSumScrBase_Q = addQ cLUScrBase_Q cLUScr_Q from rfl, addQ_eval, hcLUScrBase_Q, hcLUScr_Q]
  have hW_eval (i : ℕ) : W_raw_Q.eval t i = W_raw := by rw [show W_raw_Q = addQ sSumScrBase_Q sSumScr_Q from rfl, addQ_eval, hsSumScrBase_Q, hsSumScr_Q]
  -- Decode the 5 routed programs
  let rLUAddr (j : ℕ) : ℕ :=
    if j < sb then j
    else if j < rLUData then roundRowBase + (j - sb)
    else if j < W_rLU then rLUScrBase + (j - rLUData)
    else 0
  let eRLU : Fin W_rLU ↪ Fin W_raw :=
    ⟨fun j => ⟨rLUAddr j.val, by dsimp only [rLUAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [rLUAddr] at hv
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hTRLU_read, hdropTRLU⟩ := routeCircuit_read_of_read roundLU W_raw_Q st_rLUPort t
    rLUAddr pRLU eRLU hRLU_read hW_eval
    (fun jQ i => by
      simp only [st_rLUPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show st_W_rLU_Q.eval t i = W_rLU from hW_rLU_Q i,
        show st_sbQ.eval t i = sb from hsbQ i,
        show st_rLUData_Q.eval t i = rLUData from hrLUData_Q i,
        show st_roundRowBase_Q.eval t i = roundRowBase from hroundRowBase_Q i,
        show st_rLUScrBase_Q.eval t i = rLUScrBase from hrLUScrBase_Q i, rLUAddr])
    (fun _ => rfl) (fun j => by dsimp only [rLUAddr]; split_ifs <;> omega)
  clear hdropTRLU
  let wLUAddr (j : ℕ) : ℕ :=
    if j < sb then j
    else if j < wLUData then wideRowsBase + ((j - sb) / n + 1) * w + (j - sb) % n
    else if j < W_wLU then wLUScrBase + (j - wLUData)
    else 0
  have hwLU_mid_lt (j : ℕ) (h1 : ¬ j < sb) (h2 : j < wLUData) :
      wideRowsBase + ((j - sb) / n + 1) * w + (j - sb) % n < rLUScrBase := by
    have hn_pos : 0 < n := pos_of_lt_mul_right' (show j - sb < s * n by omega)
    have hdiv : (j - sb) / n < s := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by omega)
    have hmod : (j - sb) % n < n := Nat.mod_lt _ hn_pos
    have hmul : ((j - sb) / n + 1 + 1) * w ≤ s1 * w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
    rw [Nat.succ_mul] at hmul; omega
  let eWLU : Fin W_wLU ↪ Fin W_raw :=
    ⟨fun j => ⟨wLUAddr j.val, by
        dsimp only [wLUAddr]; have := j.isLt; split_ifs with h1 h2
        · omega
        · exact (hwLU_mid_lt j.val h1 h2).trans_le (by omega)
        · omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [wLUAddr] at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases ha1 : a.val < sb
      · rw [ite_eq_left ha1] at hv
        by_cases hb1 : b.val < sb
        · rw [ite_eq_left hb1] at hv; exact Fin.ext (by omega)
        · rw [ite_eq_right hb1] at hv
          by_cases hb2 : b.val < wLUData
          · rw [ite_eq_left hb2] at hv; have := hwLU_mid_lt b.val hb1 hb2; omega
          · rw [ite_eq_right hb2, ite_eq_left hb] at hv; omega
      · rw [ite_eq_right ha1] at hv
        by_cases ha2 : a.val < wLUData
        · rw [ite_eq_left ha2] at hv
          have ha_mid := hwLU_mid_lt a.val ha1 ha2
          by_cases hb1 : b.val < sb
          · rw [ite_eq_left hb1] at hv; omega
          · rw [ite_eq_right hb1] at hv
            by_cases hb2 : b.val < wLUData
            · rw [ite_eq_left hb2] at hv
              have hn_pos : 0 < n := pos_of_lt_mul_right' (show a.val - sb < s * n by omega)
              have hma : (a.val - sb) % n < w := (Nat.mod_lt _ hn_pos).trans_le hn_le_w
              have hmb : (b.val - sb) % n < w := (Nat.mod_lt _ hn_pos).trans_le hn_le_w
              have hrel : ((a.val - sb) / n + 1) * w + (a.val - sb) % n =
                  ((b.val - sb) / n + 1) * w + (b.val - sb) % n := by omega
              have hmod := congrArg (· % w) hrel
              rw [Nat.mul_add_mod_of_lt hma, Nat.mul_add_mod_of_lt hmb] at hmod
              have hdiv := congrArg (· / w) hrel
              rw [mul_add_div_right_eq hma, mul_add_div_right_eq hmb] at hdiv
              have heq_sub : a.val - sb = b.val - sb := by
                rw [← Nat.div_add_mod' (a.val - sb) n, ← Nat.div_add_mod' (b.val - sb) n,
                  show (a.val - sb) / n = (b.val - sb) / n by omega, hmod]
              exact Fin.ext (by omega)
            · rw [ite_eq_right hb2, ite_eq_left hb] at hv; omega
        · rw [ite_eq_right ha2, ite_eq_left ha] at hv
          by_cases hb1 : b.val < sb
          · rw [ite_eq_left hb1] at hv; omega
          · rw [ite_eq_right hb1] at hv
            by_cases hb2 : b.val < wLUData
            · rw [ite_eq_left hb2] at hv; have := hwLU_mid_lt b.val hb1 hb2; omega
            · rw [ite_eq_right hb2, ite_eq_left hb] at hv; exact Fin.ext (by omega)⟩
  obtain ⟨hTWLU_read, hdropTWLU⟩ := routeCircuit_read_of_read wideLU W_raw_Q st_wLUPort t
    wLUAddr pWLU eWLU hWLU_read hW_eval
    (fun jQ i => by
      simp only [st_wLUPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval,
        smallQuery_eval,
        show srcResWidthQ.eval t i = n from hnQ i,
        show srcSubtotalWidthQ.eval t i = w from hwQ i,
        show st_W_wLU_Q.eval t i = W_wLU from hW_wLU_Q i,
        show st_sbQ.eval t i = sb from hsbQ i,
        show st_wLUData_Q.eval t i = wLUData from hwLUData_Q i,
        show st_wideRowsBase_Q.eval t i = wideRowsBase from hwideRowsBase_Q i,
        show st_wLUScrBase_Q.eval t i = wLUScrBase from hwLUScrBase_Q i,
        wLUAddr, Nat.add_assoc])
    (fun _ => rfl)
    (fun j => by
      dsimp only [wLUAddr]; split_ifs with h1 h2 h3
      · omega
      · exact (hwLU_mid_lt j h1 h2).le.trans (by omega)
      · omega
      · omega)
  clear hdropTWLU
  let rSumAddr (j : ℕ) : ℕ :=
    if j < sh then roundRowBase + j
    else if j < rSumData then roundTotBase + (j - sh)
    else if j < W_rSum then rSumScrBase + (j - rSumData)
    else 0
  let eRSum : Fin W_rSum ↪ Fin W_raw :=
    ⟨fun j => ⟨rSumAddr j.val, by dsimp only [rSumAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [rSumAddr] at hv
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hTRSum_read, hdropTRSum⟩ := routeCircuit_read_of_read roundSum W_raw_Q st_rSumPort t
    rSumAddr pRSum eRSum hRSum_read hW_eval
    (fun jQ i => by
      simp only [st_rSumPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show st_W_rSum_Q.eval t i = W_rSum from hW_rSum_Q i,
        show st_shQ.eval t i = sh from hshQ i,
        show st_rSumData_Q.eval t i = rSumData from hrSumData_Q i,
        show st_roundRowBase_Q.eval t i = roundRowBase from hroundRowBase_Q i,
        show st_roundTotBase_Q.eval t i = roundTotBase from hroundTotBase_Q i,
        show st_rSumScrBase_Q.eval t i = rSumScrBase from hrSumScrBase_Q i, rSumAddr])
    (fun _ => rfl) (fun j => by dsimp only [rSumAddr]; split_ifs <;> omega)
  clear hdropTRSum
  have hw_le_s1w : w ≤ s1w := by
    have h1 : 1 * w ≤ s1 * w := Nat.mul_le_mul_right w (by dsimp only [s1]; omega)
    rwa [Nat.one_mul] at h1
  let cLUAddr (j : ℕ) : ℕ :=
    if j < hc then roundTotBase + (d + j)
    else if j < cLUData then wideRowsBase + (j - hc)
    else if j < W_cLU then cLUScrBase + (j - cLUData)
    else 0
  let eCLU : Fin W_cLU ↪ Fin W_raw :=
    ⟨fun j => ⟨cLUAddr j.val, by dsimp only [cLUAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [cLUAddr] at hv
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hTCLU_read, hdropTCLU⟩ := routeCircuit_read_of_read corrLU W_raw_Q st_cLUPort t
    cLUAddr pCLU eCLU hCLU_read hW_eval
    (fun jQ i => by
      simp only [st_cLUPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show srcShiftQ.eval t i = d from hdQ i,
        show srcHighWidthQ.eval t i = hc from hhcQ i,
        show st_W_cLU_Q.eval t i = W_cLU from hW_cLU_Q i,
        show st_cLUData_Q.eval t i = cLUData from hcLUData_Q i,
        show st_roundTotBase_Q.eval t i = roundTotBase from hroundTotBase_Q i,
        show st_wideRowsBase_Q.eval t i = wideRowsBase from hwideRowsBase_Q i,
        show st_cLUScrBase_Q.eval t i = cLUScrBase from hcLUScrBase_Q i, cLUAddr])
    (fun _ => rfl) (fun j => by dsimp only [cLUAddr]; split_ifs <;> omega)
  clear hdropTCLU
  let sSumAddr (j : ℕ) : ℕ :=
    if j < s1w then wideRowsBase + j
    else if j < sSumData then sb + (j - s1w)
    else if j < W_sSum then sSumScrBase + (j - sSumData)
    else 0
  let eSSum : Fin W_sSum ↪ Fin W_raw :=
    ⟨fun j => ⟨sSumAddr j.val, by dsimp only [sSumAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab; have hv := congrArg Fin.val hab; dsimp only [sSumAddr] at hv
      have ha := a.isLt; have hb := b.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hTSSum_read, hdropTSSum⟩ := routeCircuit_read_of_read subSum W_raw_Q st_sSumPort t
    sSumAddr pSSum eSSum hSSum_read hW_eval
    (fun jQ i => by
      simp only [st_sSumPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show st_W_sSum_Q.eval t i = W_sSum from hW_sSum_Q i,
        show st_sbQ.eval t i = sb from hsbQ i,
        show st_s1wQ.eval t i = s1w from hs1wQ i,
        show st_sSumData_Q.eval t i = sSumData from hsSumData_Q i,
        show st_wideRowsBase_Q.eval t i = wideRowsBase from hwideRowsBase_Q i,
        show st_sSumScrBase_Q.eval t i = sSumScrBase from hsSumScrBase_Q i, sSumAddr])
    (fun _ => rfl) (fun j => by dsimp only [sSumAddr]; split_ifs <;> omega)
  clear hdropTSSum
  -- Assemble `pRaw`
  let p1 := pRLU.map (Layer.rename eRLU)
  let p2 := pWLU.map (Layer.rename eWLU)
  let p3 := pRSum.map (Layer.rename eRSum)
  let p4 := pCLU.map (Layer.rename eCLU)
  let p5 := pSSum.map (Layer.rename eSSum)
  let pRaw := p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ p1)))))))
  have h1_read : read (st_tRoundLU.output t).toList = some ⟨W_raw, p1⟩ := hTRLU_read
  have h2_read : read (st_tWideLU.output t).toList = some ⟨W_raw, p2⟩ := hTWLU_read
  have h3_read : read (st_tRoundSum.output t).toList = some ⟨W_raw, p3⟩ := hTRSum_read
  have h4_read : read (st_tCorrLU.output t).toList = some ⟨W_raw, p4⟩ := hTCLU_read
  have h5_read : read (st_tSubSum.output t).toList = some ⟨W_raw, p5⟩ := hTSSum_read
  have hRaw_read : read (st_raw.output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read st_tRoundLU _ t W_raw p1 _ h1_read <|
    serialGen_read st_tWideLU _ t W_raw p2 _ h2_read <|
    serialGen_read st_tRoundSum _ t W_raw p3 _ h3_read <|
    serialGen_read st_tCorrLU _ t W_raw p4 _ h4_read <|
    serialGen_read st_tSubSum _ t W_raw p5 _ h5_read <|
    serialGen_read st_tCorrLU _ t W_raw p4 _ h4_read <|
    serialGen_read st_tRoundSum _ t W_raw p3 _ h3_read <|
    serialGen_read st_tWideLU st_tRoundLU t W_raw p2 p1 h2_read h1_read
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd : depth pRaw = 2 * depth pRLU + 2 * depth pWLU + 2 * depth pRSum + 2 * depth pCLU + depth pSSum := by
      simp only [pRaw, p1, p2, p3, p4, p5, depth, List.length_append, List.length_map]; omega
    have d1 : depth pRLU ≤ MainUniform.uniformDepthBound := hRLU_dep
    have d2 : depth pWLU ≤ MainUniform.uniformDepthBound := hWLU_dep
    have d3 : depth pRSum ≤ MainUniform.uniformDepthBound := hRSum_dep
    have d4 : depth pCLU ≤ MainUniform.uniformDepthBound := hCLU_dep
    have d5 : depth pSSum ≤ MainUniform.uniformDepthBound := hSSum_dep
    generalize hH : MainUniform.uniformDepthBound = Hvar at d1 d2 d3 d4 d5
    exact le_stepDepthCap_of_linear (h := Hvar) (by omega) hH.symm
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hdropW, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read (emitCRTSubtotal.output t).toList = some ⟨W, q⟩ := by
    rw [emitCRTSubtotal, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg emitCRTSubtotal q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ crtSubtotalWord src) by
    rw [hRaw_act, cleanPrefix_trans]
  exact st_raw_semantic src W_rLU W_wLU W_rSum W_cLU W_sSum W_raw
    fitsRLU fitsWLU fitsRSum fitsCLU fitsSSum fitsRaw rfl
    eRLU eWLU eRSum eCLU eSSum
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eRLU, rLUAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eWLU, wLUAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eRSum, rSumAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eCLU, cLUAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eSSum, sSumAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    pRLU pWLU pRSum pCLU pSSum hRLU_act hWLU_act hRSum_act hCLU_act hSSum_act φ

/-! ## Section 4: Algebraic Bridge to `ShorSubtotalReconstruction` -/

/-- When the residue bank holds the sorted CRT residues of `selectedProduct src.factor x`,
`crtSubtotalVal` equals `(∑ i, unsigned src x i) + correction src x`, is strictly less than
`(sourceArms src + 1) * src.modulus.toNat ≤ 2 ^ subtotalWordWidth src`, and reduces modulo
`src.modulus.toNat` to `selectedProduct src.factor x % src.modulus.toNat`. -/
theorem crtSubtotalVal_on_residues (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    let s := sourceArms src
    let b := addressWidth src
    let res : Fin (s * b) → Bool := fun p =>
      have hb : 0 < b := Nat.clog_pos (by decide) (by unfold Source.crtBound; omega)
      let i : Fin s := ⟨p.val / b, (Nat.div_lt_iff_lt_mul hb).mpr p.isLt⟩
      (selectedProduct src.factor x % oddBankModulus src.crtBound (sortedPermutation src.crtBound i)).testBit (p.val % b)
    crtSubtotalVal src res = (∑ i, unsigned src x i) + correction src x ∧
    crtSubtotalVal src res < (s + 1) * src.modulus.toNat ∧
    crtSubtotalVal src res < 2 ^ subtotalWordWidth src ∧
    (fun j : Fin src.residueWidth => (crtSubtotalVal src res % src.modulus.toNat).testBit j.val) =
      modExpBits src.residueWidth src.modulus.toNat a x := by
  let s := sourceArms src
  let b := addressWidth src
  let c := sourceLog src
  let d := c + 2
  let h := roundedWordWidth src
  let n := src.residueWidth
  let w := subtotalWordWidth src
  let N := src.modulus.toNat
  have hK7 : 7 ≤ src.crtBound := bankLower src
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by unfold Source.crtBound; omega)
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  let res : Fin (s * b) → Bool := fun p =>
    let i : Fin s := ⟨p.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr p.isLt⟩
    (selectedProduct src.factor x % oddBankModulus src.crtBound (sortedPermutation src.crtBound i)).testBit (p.val % b)
  -- Each `resVal i` equals `bankAddress src x i`
  have hresVal (i : Fin s) :
      wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
        have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩) =
      (bankAddress src x i).val := by
    rw [bankAddress_val]
    have hfn : (fun t : Fin b => res ⟨i.val * b + t.val, by
          have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩) =
        (fun t : Fin b => (selectedProduct src.factor x % oddBankModulus src.crtBound (sortedPermutation src.crtBound i)).testBit t.val) := by
      funext t
      dsimp only [res]
      have hdiv : (i.val * b + t.val) / b = i.val := mul_add_div_right_eq t.isLt
      have hmod : (i.val * b + t.val) % b = t.val := Nat.mul_add_mod_of_lt t.isLt
      have hfi : (⟨(i.val * b + t.val) / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr (by
            have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega)⟩ : Fin s) = i :=
        Fin.ext hdiv
      rw [hfi, hmod]
    rw [hfn, wordVal_of_testBit]
    have hqp := oddBankPrime_properties hK7 (sortedPermutation src.crtBound i)
    have hlt : selectedProduct src.factor x % oddBankModulus src.crtBound (sortedPermutation src.crtBound i) < 2 ^ b :=
      (Nat.mod_lt _ (Nat.pow_pos hqp.1.pos)).trans_le (hqp.2.2.trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))
    exact Nat.mod_eq_of_lt hlt
  -- Sum of rounded arms equals `∑ k, rounded src x k`
  have hround_sum : (∑ i : Fin s, wordVal (fun bit : Fin h =>
        roundedTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
          have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩)) bit.val)) =
      ∑ k : Fin s, rounded src x k := by
    have hterm (i : Fin s) : wordVal (fun bit : Fin h =>
          roundedTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
            have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩)) bit.val) =
        rounded src x (sortedPermutation src.crtBound i) := by
      have hfn : (fun bit : Fin h => roundedTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
            have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩)) bit.val) =
          (fun bit : Fin h => (rounded src x (sortedPermutation src.crtBound i)).testBit bit.val) := by
        funext bit; rw [hresVal i]; exact rounded_table_selected src x i bit
      rw [hfn, wordVal_of_testBit]
      have hle : rounded src x (sortedPermutation src.crtBound i) ≤ ∑ k, rounded src x k :=
        Finset.single_le_sum (f := rounded src x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact Nat.mod_eq_of_lt (hle.trans_lt (rounded_sum_bound src a valid x))
    simp only [hterm]
    exact Equiv.sum_comp (sortedPermutation src.crtBound) (rounded src x)
  -- `qHat` equals `(∑ k, rounded src x k) / D src`
  have hqHat_val : wordVal (fun j : Fin (c + 1) => (∑ k : Fin s, rounded src x k).testBit (d + j.val)) =
      (∑ k : Fin s, rounded src x k) / D src := by
    have hlt_pow : (∑ k : Fin s, rounded src x k) / D src < 2 ^ (c + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have := rounded_sum_bound src a valid x
      rwa [show (c + 1) + (c + 2) = roundedWordWidth src by dsimp only [c, roundedWordWidth]; omega]
    have hfn : (fun j : Fin (c + 1) => (∑ k : Fin s, rounded src x k).testBit (d + j.val)) =
        (fun j : Fin (c + 1) => ((∑ k : Fin s, rounded src x k) / D src).testBit j.val) := by
      funext j
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      dsimp only [D, d, c]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt hlt_pow]
  -- Row 0 equals `correction src x`
  have hrow0_eq : wordVal (fun j : Fin w =>
        if j.val < n then corrTableFn src 0 ((∑ k : Fin s, rounded src x k) / D src) j.val else false) =
      correction src x := by
    let : NeZero N := ⟨valid.1.ne'⟩
    have hq_lt : (∑ k : Fin s, rounded src x k) / D src < 2 ^ (c + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have := rounded_sum_bound src a valid x
      rwa [show (c + 1) + (c + 2) = roundedWordWidth src by dsimp only [c, roundedWordWidth]; omega]
    have hcorr_lt_2n : correction src x < 2 ^ n := (ZMod.val_lt _).trans_le valid.2.1
    have hcorr_lt_2w : correction src x < 2 ^ w := hcorr_lt_2n.trans_le (Nat.pow_le_pow_right (by decide) hn_le_w)
    have hfn : (fun j : Fin w => if j.val < n then corrTableFn src 0 ((∑ k : Fin s, rounded src x k) / D src) j.val else false) =
        (fun j : Fin w => (correction src x).testBit j.val) := by
      funext j
      by_cases hj : j.val < n
      · rw [ite_eq_left hj]
        exact sourceCorrectionMatrix_cell productRemainderBits src valid.1
          ⟨(∑ k : Fin s, rounded src x k) / D src, hq_lt⟩ ⟨j.val, hj⟩
      · rw [ite_eq_right hj, Nat.testBit_lt_two_pow (hcorr_lt_2n.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))]
    rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt hcorr_lt_2w]
  -- Each arm `i` equals `unsigned src x (sortedPermutation src.crtBound i)`
  have harm_eq (i : Fin s) : wordVal (fun j : Fin w =>
        if j.val < n then wideTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
          have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩)) j.val else false) =
      unsigned src x (sortedPermutation src.crtBound i) := by
    have hu_lt_2n : unsigned src x (sortedPermutation src.crtBound i) < 2 ^ n :=
      (Nat.mod_lt _ valid.1).trans_le valid.2.1
    have hu_lt_2w : unsigned src x (sortedPermutation src.crtBound i) < 2 ^ w :=
      hu_lt_2n.trans_le (Nat.pow_le_pow_right (by decide) hn_le_w)
    have hfn : (fun j : Fin w => if j.val < n then wideTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
            have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; omega⟩)) j.val else false) =
        (fun j : Fin w => (unsigned src x (sortedPermutation src.crtBound i)).testBit j.val) := by
      funext j
      by_cases hj : j.val < n
      · rw [ite_eq_left hj, hresVal i]
        dsimp only [wideTableFn]
        exact wide_table_selected src a valid x i ⟨j.val, hj⟩
      · rw [ite_eq_right hj, Nat.testBit_lt_two_pow (hu_lt_2n.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))]
    rw [hfn, wordVal_of_testBit, Nat.mod_eq_of_lt hu_lt_2w]
  -- Combine with `ShorSubtotalReconstruction`!
  have hval : crtSubtotalVal src res = (∑ i, unsigned src x i) + correction src x := by
    dsimp only [crtSubtotalVal]
    rw [hround_sum, hqHat_val, hrow0_eq, Nat.add_comm]
    apply congrArg (· + correction src x)
    have hsum : (∑ i : Fin s, wordVal (fun j : Fin w =>
          if j.val < n then wideTableFn src i.val (wordVal (fun t : Fin b => res ⟨i.val * b + t.val, by
            have h1 := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at h1; have := t.isLt; dsimp only [s, b] at *; omega⟩)) j.val else false)) =
        ∑ i : Fin s, unsigned src x (sortedPermutation src.crtBound i) :=
      Finset.sum_congr rfl fun i _ => harm_eq i
    rw [hsum]
    exact Equiv.sum_comp (sortedPermutation src.crtBound) (unsigned src x)
  have hsub_eq : crtSubtotalVal src res =
      (Exact.DyadicCatalysis.wordValue (ShorSubtotalRemainderBridge.subtotal src (rows src x))).toNat :=
    hval.trans (subtotal_value src a valid x).symm
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [hsub_eq]; exact rows_bounded src a valid x
  · rw [hsub_eq]; exact (Exact.DyadicCatalysis.wordValue _).isLt
  · rw [hsub_eq]; exact rows_result src a valid x

theorem emitCRTSubtotal_workspace :
    ∃ C, ∀ N, emitCRTSubtotal.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, emitCRTSubtotal.workspaceBits_le⟩

end DepthReduction.Uniform.ShorConstDepth
