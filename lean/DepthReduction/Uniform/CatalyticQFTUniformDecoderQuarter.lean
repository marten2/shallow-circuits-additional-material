module

public import DepthReduction.Uniform.CatalyticQFTUniformBase
public import DepthReduction.Exact.CatalyticQFTDecoder

/-! # Strict-Logspace Constant-Depth Readout Decoder (`emitReadoutDecoder`)

Implements the exact transcript decoder `Exact.CatalyticQFT.decodeTranscript` in constant depth
(`≤ H₀ = MainUniform.uniformDepthBound`), polynomial width, and strict `O(log N)` classical space,
via three clean stages:
1. `emitQuarterWinners`: computes the `4 * m` signed trial counts via parallel `emitHammingWeight`,
   compares all `16 * m` count pairs via `(K + 1)`-bit `emitSubtractor`, and extracts the `4 * m`
   tie-broken winner flags via `emitConjunction 4`.
2. `emitWinnersToBits`: evaluates all `2 * m * m` contributor flags via `emitConjunction (2 * m + 1)`
   and XORs each output bit's parity via `emitParityFanin` (3 clocks!).
3. `emitReadoutDecoder`: composes Stages 1 and 2 cleanly with uncomputation and `MainUniform.compileStep`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 1: Arithmetic & parity helper lemmas -/

/-- Canonical flat-wire layout for `Transcript m s = Fin m × Bool × Fin s` into `Fin (m * (2 * s))`. -/
def transcriptIndex (s : ℕ) (j : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  j * (2 * s) + b.toNat * s + i

theorem transcriptIndex_lt {m s : ℕ} (j : Fin m) (b : Bool) (i : Fin s) :
    transcriptIndex s j.val b i.val < m * (2 * s) := by
  have h1 : (j.val + 1) * (2 * s) ≤ m * (2 * s) := Nat.mul_le_mul_right (2 * s) j.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold transcriptIndex
  cases b <;> simp <;> omega

/-- Unfold flat transcript bits into `(X, Y)` for `decodeTranscript`. -/
def flatX {m s : ℕ} (x : Fin (m * (2 * s)) → Bool) (j : Fin m) (i : Fin s) : Bool :=
  x ⟨transcriptIndex s j.val false i.val, transcriptIndex_lt j false i⟩

def flatY {m s : ℕ} (x : Fin (m * (2 * s)) → Bool) (j : Fin m) (i : Fin s) : Bool :=
  x ⟨transcriptIndex s j.val true i.val, transcriptIndex_lt j true i⟩

theorem foldl_xor_eq_decide_odd_weight {L : ℕ} (v : Fin L → Bool) :
    (List.finRange L).foldl (fun acc j => xor acc (v j)) false =
      decide (Odd (Exact.WeightProbe.weight v)) := by
  have hgen : ∀ (js : List (Fin L)) (init : Bool),
      js.foldl (fun acc j => xor acc (v j)) init =
        xor init (decide (Odd (js.map (fun j => (v j).toNat)).sum)) := by
    intro js
    induction js with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      cases init <;> cases v a <;>
        rcases Nat.mod_two_eq_zero_or_one (rest.map (fun j => (v j).toNat)).sum with h | h <;>
        simp [Nat.odd_iff, Nat.add_mod, h]
  rw [hgen (List.finRange L) false, Bool.false_xor]
  apply congrArg (fun k : ℕ => decide (Odd k))
  unfold Exact.WeightProbe.weight
  exact (Fin.sum_univ_def (fun j : Fin L => (v j).toNat)).symm

/-- Word value of a `(K + 1)`-bit word with MSB `false` is strictly `< 2 ^ K`. -/
theorem wordVal_msb_false_lt {K : ℕ} (a : Fin (K + 1) → Bool)
    (hmsb : a ⟨K, Nat.lt_succ_self K⟩ = false) :
    wordVal a < 2 ^ K := by
  have hsplit : wordVal a = wordVal (fun i : Fin K => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
    unfold wordVal
    rw [Fin.sum_univ_castSucc]
    have hlast : a (Fin.last K) = false := hmsb
    simp [hlast]; rfl
  rw [hsplit]
  exact wordVal_lt _

/-- MSB of `(a - b) mod 2^(K + 1)` when `a, b < 2^K` equals `decide (a < b)`. -/
theorem zmod_sub_msb_eq_lt {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
    (((a : ZMod (2 ^ (K + 1))) - (b : ZMod (2 ^ (K + 1)))).val).testBit K = decide (a < b) := by
  have hne : NeZero (2 ^ (K + 1)) := ⟨by positivity⟩
  have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ, Nat.mul_two]
  by_cases hlt : a < b
  · rw [decide_eq_true hlt]
    have hval : ((a : ZMod (2 ^ (K + 1))) - (b : ZMod (2 ^ (K + 1)))).val =
        2 ^ (K + 1) + a - b := by
      have hcast : ((2 ^ (K + 1) + a - b : ℕ) : ZMod (2 ^ (K + 1))) =
          (a : ZMod (2 ^ (K + 1))) - (b : ZMod (2 ^ (K + 1))) := by
        apply eq_sub_of_add_eq
        have heq : (2 ^ (K + 1) + a - b) + b = 2 ^ (K + 1) + a := by omega
        exact_mod_cast (by
          rw [← Nat.cast_add, heq, Nat.cast_add, ZMod.natCast_self, zero_add] :
            ((2 ^ (K + 1) + a - b : ℕ) : ZMod (2 ^ (K + 1))) + (b : ZMod (2 ^ (K + 1))) =
              (a : ZMod (2 ^ (K + 1))))
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ (K + 1) + a - b) / 2 ^ K = 1 := by
      have h1 : 2 ^ K ≤ 2 ^ (K + 1) + a - b := by omega
      have h2 : 2 ^ (K + 1) + a - b < 2 ^ K * 2 := by omega
      have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hge := (Nat.le_div_iff_mul_le hpos).mpr (by omega : 1 * 2 ^ K ≤ 2 ^ (K + 1) + a - b)
      have hlt2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega : 2 ^ (K + 1) + a - b < 2 * 2 ^ K)
      omega
    rw [hdiv]; rfl
  · rw [decide_eq_false hlt]
    have hval : ((a : ZMod (2 ^ (K + 1))) - (b : ZMod (2 ^ (K + 1)))).val = a - b := by
      have hcast : ((a - b : ℕ) : ZMod (2 ^ (K + 1))) =
          (a : ZMod (2 ^ (K + 1))) - (b : ZMod (2 ^ (K + 1))) := by
        rw [Nat.cast_sub (by omega)]
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    exact Nat.testBit_eq_false_of_lt (by omega)

/-! ## Section 2: Stage 1 — Quarter Winners (`emitQuarterWinners`) -/

/-- Flat-wire XOR bijection for Stage 1 on `Fin (m * (2 * s) + 4 * m)`:
writes `decide (winningQuarter (quarterCounts X_j Y_j) = l)` into wire `m * (2 * s) + j * 4 + l`. -/
def quarterWinnersWord (m s : ℕ) (x : Fin (m * (2 * s) + 4 * m) → Bool) :
    Fin (m * (2 * s) + 4 * m) → Bool :=
  fun q =>
    if h : m * (2 * s) ≤ q.val then
      let rel := q.val - m * (2 * s)
      let j : Fin m := ⟨rel / 4, by have := q.isLt; omega⟩
      let l : Fin 4 := ⟨rel % 4, Nat.mod_lt _ (by decide)⟩
      let Xj : Fin s → Bool := fun i => x ⟨transcriptIndex s j.val false i.val,
        (transcriptIndex_lt j false i).trans_le (Nat.le_add_right _ _)⟩
      let Yj : Fin s → Bool := fun i => x ⟨transcriptIndex s j.val true i.val,
        (transcriptIndex_lt j true i).trans_le (Nat.le_add_right _ _)⟩
      xor (x q) (decide (winningQuarter (quarterCounts Xj Yj) = l))
    else x q

theorem quarterWinnersWord_ge (m s : ℕ) (x : Fin (m * (2 * s) + 4 * m) → Bool)
    (q : Fin (m * (2 * s) + 4 * m)) (hq : m * (2 * s) ≤ q.val) :
    quarterWinnersWord m s x q =
      let rel := q.val - m * (2 * s)
      let j : Fin m := ⟨rel / 4, by have := q.isLt; omega⟩
      let l : Fin 4 := ⟨rel % 4, Nat.mod_lt _ (by decide)⟩
      let Xj : Fin s → Bool := fun i => x ⟨transcriptIndex s j.val false i.val,
        (transcriptIndex_lt j false i).trans_le (Nat.le_add_right _ _)⟩
      let Yj : Fin s → Bool := fun i => x ⟨transcriptIndex s j.val true i.val,
        (transcriptIndex_lt j true i).trans_le (Nat.le_add_right _ _)⟩
      xor (x q) (decide (winningQuarter (quarterCounts Xj Yj) = l)) := by
  unfold quarterWinnersWord; exact dite_eq_left hq

theorem quarterWinnersWord_lt (m s : ℕ) (x : Fin (m * (2 * s) + 4 * m) → Bool)
    (q : Fin (m * (2 * s) + 4 * m)) (hq : ¬ (m * (2 * s) ≤ q.val)) :
    quarterWinnersWord m s x q = x q := by
  unfold quarterWinnersWord; exact dite_eq_right hq

/-- Constant-depth (`≤ H₀`), strict-logspace Stage 1 emitter computing all `4 * m` quarter winner flags. -/
noncomputable def emitQuarterWinners (mQ sQ : Query) : Transducer :=
  let m := constQ mQ
  let s := constQ sQ
  let twoS := mulQ (smallQuery 2) s
  let inW := mulQ m twoS
  let fourM := mulQ (smallQuery 4) m
  let sixteenM := mulQ (smallQuery 16) m
  let dataW := addQ inW fourM
  let K := clog2SuccQ s
  let K1 := addQ K (smallQuery 1)
  let hwM := emitHammingWeight s
  let subM := emitSubtractor K1
  let conjM := emitConjunction (smallQuery 4)
  let hwScr := subQ (constQ (declaredCircuitWidth hwM)) (addQ s K)
  let subScr := subQ (constQ (declaredCircuitWidth subM)) (mulQ (smallQuery 3) K1)
  let conjScr := subQ (constQ (declaredCircuitWidth conjM)) (smallQuery 5)
  let trialsLen := mulQ fourM s
  let cntLen := mulQ fourM K
  let copyLen := mulQ cntLen (smallQuery 8)
  let zeroPadLen := mulQ (smallQuery 2) sixteenM
  let diffLowLen := mulQ sixteenM K
  let trialBase := dataW
  let cntBase := addQ trialBase trialsLen
  let copyBase := addQ cntBase cntLen
  let zeroPadBase := addQ copyBase copyLen
  let diffLowBase := addQ zeroPadBase zeroPadLen
  let cmpBase := addQ diffLowBase diffLowLen
  let hwScrBase := addQ cmpBase sixteenM
  let subScrBase := addQ hwScrBase (mulQ fourM hwScr)
  let conjScrBase := addQ subScrBase (mulQ sixteenM subScr)
  let W := addQ conjScrBase (mulQ fourM conjScr)
  -- Copy inputs into `trial[j, l, i]`:
  -- CNOT1 copies `X(j, i) → trial[j, 0, i]` and `Y(j, i) → trial[j, 1, i]`
  -- CNOT2 copies `X(j, i) → trial[j, 2, i]` and `Y(j, i) → trial[j, 3, i]`
  let copyTarget (hi : ℕ) (g : Query) : Query :=
    let j := divQ g twoS
    let rem := modQ g twoS
    let b := divQ rem s
    let i := modQ rem s
    let l := addQ (smallQuery hi) b
    addQ trialBase (addQ (mulQ (addQ (mulQ j (smallQuery 4)) l) s) i)
  let cnot1 := emitCNOTClock W inW id (copyTarget 0) (fun _ => smallQuery 1)
  let cnot2 := emitCNOTClock W inW id (copyTarget 2) (fun _ => smallQuery 1)
  -- Flip trials with `l ∈ {2, 3}` so `trial[j, l, i] = decide (x(j, basis l, i) = sign l)`!
  let trialFlipAct (g : Query) : Query :=
    chooseLtQ g trialBase (smallQuery 0)
      (chooseLtQ g cntBase
        (let rel := subQ g trialBase
         let u := divQ rel s
         let l := modQ u (smallQuery 4)
         chooseLtQ l (smallQuery 2) (smallQuery 0) (smallQuery 1))
        (smallQuery 0))
  let trialX := emitMaskX W trialFlipAct
  -- Parallel `4 * m` Hamming weights: `trial[u, 0..s-1]` → `cnt[u, 0..K-1]`
  let hwPort (u j : Query) : Query :=
    chooseLtQ j s (addQ trialBase (addQ (mulQ u s) j))
      (chooseLtQ j (addQ s K) (addQ cntBase (addQ (mulQ u K) (subQ j s)))
        (addQ hwScrBase (addQ (mulQ u hwScr) (subQ j (addQ s K)))))
  let repHW := replicateCircuit fourM hwM W hwPort
  -- Fanout every bit `cnt[c]` (`c < 4 * m * K`) to 8 contiguous copies `copy[c * 8 .. c * 8 + 7]`
  let cntFan := emitRangeFanout W cntLen (fun c => addQ cntBase c)
    (fun c => addQ copyBase (mulQ c (smallQuery 8))) (fun _ => smallQuery 8)
  -- Parallel `16 * m` `(K + 1)`-bit subtractors on `(j, l, k)` (`p = (j * 4 + l) * 4 + k`)
  let subPort (p j : Query) : Query :=
    let jl := divQ p (smallQuery 4)
    let k := modQ p (smallQuery 4)
    let jIdx := divQ jl (smallQuery 4)
    let l := modQ jl (smallQuery 4)
    let uL := addQ (mulQ jIdx (smallQuery 4)) l
    let uK := addQ (mulQ jIdx (smallQuery 4)) k
    let kLtL := lessQuery k l
    let twoK1 := mulQ (smallQuery 2) K1
    let threeK1 := mulQ (smallQuery 3) K1
    chooseLtQ j K
      -- Operand A bit `j`: if `k < l` use `(uK, 4 + l)`, else use `(uL, k)`
      (chooseEqQ kLtL (smallQuery 0)
        (addQ copyBase (addQ (mulQ (addQ (mulQ uL K) j) (smallQuery 8)) k))
        (addQ copyBase (addQ (mulQ (addQ (mulQ uK K) j) (smallQuery 8)) (addQ (smallQuery 4) l))))
      (chooseEqQ j K
        (addQ zeroPadBase (mulQ (smallQuery 2) p))
        (chooseLtQ j (addQ K1 K)
          -- Operand B bit `b = j - K1`: if `k < l` use `(uL, k)`, else use `(uK, 4 + l)`
          (let b := subQ j K1
           chooseEqQ kLtL (smallQuery 0)
             (addQ copyBase (addQ (mulQ (addQ (mulQ uK K) b) (smallQuery 8)) (addQ (smallQuery 4) l)))
             (addQ copyBase (addQ (mulQ (addQ (mulQ uL K) b) (smallQuery 8)) k)))
          (chooseEqQ j (addQ K1 K)
            (addQ zeroPadBase (addQ (mulQ (smallQuery 2) p) (smallQuery 1)))
            (chooseLtQ j (addQ twoK1 K)
              (addQ diffLowBase (addQ (mulQ p K) (subQ j twoK1)))
              (chooseEqQ j (addQ twoK1 K)
                (addQ cmpBase p)
                (addQ subScrBase (addQ (mulQ p subScr) (subQ j threeK1))))))))
  let repSub := replicateCircuit sixteenM subM W subPort
  -- Flip `cmp[(j * 4 + l) * 4 + k]` iff `l ≤ k` (i.e. `¬ (k < l)`)
  let cmpFlipAct (g : Query) : Query :=
    chooseLtQ g cmpBase (smallQuery 0)
      (chooseLtQ g hwScrBase
        (let p := subQ g cmpBase
         let jl := divQ p (smallQuery 4)
         let k := modQ p (smallQuery 4)
         let l := modQ jl (smallQuery 4)
         chooseLtQ k l (smallQuery 0) (smallQuery 1))
        (smallQuery 0))
  let cmpX := emitMaskX W cmpFlipAct
  -- Parallel `4 * m` 4-input conjunctions: `cmp[u * 4 .. u * 4 + 3]` → `win[u]` (`inW + u`)
  let conjPort (u j : Query) : Query :=
    chooseLtQ j (smallQuery 4) (addQ cmpBase (addQ (mulQ u (smallQuery 4)) j))
      (chooseEqQ j (smallQuery 4) (addQ inW u)
        (addQ conjScrBase (addQ (mulQ u conjScr) (subQ j (smallQuery 5)))))
  let repConj := replicateCircuit fourM conjM W conjPort
  let prep := serialGen cnot1 (serialGen cnot2 (serialGen trialX
    (serialGen repHW (serialGen cntFan (serialGen repSub cmpX)))))
  let unprep := serialGen cmpX (serialGen repSub (serialGen cntFan
    (serialGen repHW (serialGen trialX (serialGen cnot2 cnot1)))))
  MainUniform.compileStep.comp (serialGen prep (serialGen repConj unprep))



private structure QWLayout where
  m : ℕ
  s : ℕ
  W_hw : ℕ
  W_sub : ℕ
  W_conj : ℕ
  fitsHW : s + Nat.clog 2 (s + 1) ≤ W_hw
  fitsSub : 3 * (Nat.clog 2 (s + 1) + 1) ≤ W_sub
  fitsConj : 4 + 1 ≤ W_conj

namespace QWLayout

private abbrev K (L : QWLayout) : ℕ := Nat.clog 2 (L.s + 1)
private abbrev K1 (L : QWLayout) : ℕ := L.K + 1
private abbrev twoS (L : QWLayout) : ℕ := 2 * L.s
private abbrev inW (L : QWLayout) : ℕ := L.m * L.twoS
private abbrev fourM (L : QWLayout) : ℕ := 4 * L.m
private abbrev sixteenM (L : QWLayout) : ℕ := 16 * L.m
private abbrev dataW (L : QWLayout) : ℕ := L.inW + L.fourM
private abbrev hwScr (L : QWLayout) : ℕ := L.W_hw - (L.s + L.K)
private abbrev subScr (L : QWLayout) : ℕ := L.W_sub - 3 * L.K1
private abbrev conjScr (L : QWLayout) : ℕ := L.W_conj - 5
private abbrev trialsLen (L : QWLayout) : ℕ := L.fourM * L.s
private abbrev cntLen (L : QWLayout) : ℕ := L.fourM * L.K
private abbrev copyLen (L : QWLayout) : ℕ := L.cntLen * 8
private abbrev zeroPadLen (L : QWLayout) : ℕ := 2 * L.sixteenM
private abbrev diffLowLen (L : QWLayout) : ℕ := L.sixteenM * L.K
private abbrev trialBase (L : QWLayout) : ℕ := L.dataW
private abbrev cntBase (L : QWLayout) : ℕ := L.trialBase + L.trialsLen
private abbrev copyBase (L : QWLayout) : ℕ := L.cntBase + L.cntLen
private abbrev zeroPadBase (L : QWLayout) : ℕ := L.copyBase + L.copyLen
private abbrev diffLowBase (L : QWLayout) : ℕ := L.zeroPadBase + L.zeroPadLen
private abbrev cmpBase (L : QWLayout) : ℕ := L.diffLowBase + L.diffLowLen
private abbrev hwScrBase (L : QWLayout) : ℕ := L.cmpBase + L.sixteenM
private abbrev subScrBase (L : QWLayout) : ℕ := L.hwScrBase + L.fourM * L.hwScr
private abbrev conjScrBase (L : QWLayout) : ℕ := L.subScrBase + L.sixteenM * L.subScr
private abbrev W_raw (L : QWLayout) : ℕ := L.conjScrBase + L.fourM * L.conjScr

private theorem layout_arith (L : QWLayout) :
    L.K = Nat.clog 2 (L.s + 1) ∧
    L.K1 = L.K + 1 ∧
    L.twoS = 2 * L.s ∧
    L.inW = L.m * L.twoS ∧
    L.fourM = 4 * L.m ∧
    L.sixteenM = 16 * L.m ∧
    L.dataW = L.inW + L.fourM ∧
    L.hwScr = L.W_hw - (L.s + L.K) ∧
    L.subScr = L.W_sub - 3 * L.K1 ∧
    L.conjScr = L.W_conj - 5 ∧
    L.trialsLen = L.fourM * L.s ∧
    L.cntLen = L.fourM * L.K ∧
    L.copyLen = L.cntLen * 8 ∧
    L.zeroPadLen = 2 * L.sixteenM ∧
    L.diffLowLen = L.sixteenM * L.K ∧
    L.trialBase = L.dataW ∧
    L.cntBase = L.trialBase + L.trialsLen ∧
    L.copyBase = L.cntBase + L.cntLen ∧
    L.zeroPadBase = L.copyBase + L.copyLen ∧
    L.diffLowBase = L.zeroPadBase + L.zeroPadLen ∧
    L.cmpBase = L.diffLowBase + L.diffLowLen ∧
    L.hwScrBase = L.cmpBase + L.sixteenM ∧
    L.subScrBase = L.hwScrBase + L.fourM * L.hwScr ∧
    L.conjScrBase = L.subScrBase + L.sixteenM * L.subScr ∧
    L.W_raw = L.conjScrBase + L.fourM * L.conjScr ∧
    L.s + L.K ≤ L.W_hw ∧
    3 * L.K1 ≤ L.W_sub ∧
    5 ≤ L.W_conj :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, L.fitsHW, L.fitsSub, L.fitsConj⟩

private theorem fitsRaw (L : QWLayout) : L.dataW ≤ L.W_raw := by
  have _hL := L.layout_arith; omega


private def copyTgtFn (L : QWLayout) (hi g : ℕ) : ℕ :=
  let j := g / L.twoS; let rem := g % L.twoS; let b := rem / L.s; let i := rem % L.s
  L.trialBase + ((j * 4 + (hi + b)) * L.s + i)

private theorem hcopy_lt (L : QWLayout) (hi : ℕ) (hhi : hi ≤ 2) (g : ℕ) (hg : g < L.inW) :
    L.trialBase ≤ L.copyTgtFn hi g ∧ L.copyTgtFn hi g < L.cntBase := by
  have _hL := L.layout_arith
  have hs_pos : 0 < L.s := by
    by_contra h0; have hs0 : L.s = 0 := by omega
    simp [inW, twoS, hs0] at hg
  have h2s_pos : 0 < L.twoS := by dsimp [twoS]; omega
  have hj : g / L.twoS < L.m := (Nat.div_lt_iff_lt_mul h2s_pos).mpr hg
  have hrem : g % L.twoS < L.twoS := Nat.mod_lt g h2s_pos
  have hb : g % L.twoS / L.s < 2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by dsimp [twoS] at hrem; omega)
  have hi_lt : g % L.twoS % L.s < L.s := Nat.mod_lt _ hs_pos
  have hu_lt : g / L.twoS * 4 + (hi + g % L.twoS / L.s) < L.fourM := by dsimp [fourM]; omega
  have hmul : (g / L.twoS * 4 + (hi + g % L.twoS / L.s) + 1) * L.s ≤ L.fourM * L.s :=
    Nat.mul_le_mul_right L.s hu_lt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [copyTgtFn, cntBase, trialsLen]
  omega

private theorem hcopy_inj (L : QWLayout) (hi : ℕ) (hhi : hi ≤ 2) (g1 g2 : ℕ) (h1 : g1 < L.inW) (h2 : g2 < L.inW)
    (heq : L.copyTgtFn hi g1 = L.copyTgtFn hi g2) : g1 = g2 := by
  have _hL := L.layout_arith
  have hs_pos : 0 < L.s := by
    by_contra h0; have hs0 : L.s = 0 := by omega
    simp [inW, twoS, hs0] at h1
  have h2s_pos : 0 < L.twoS := by dsimp [twoS]; omega
  have hrem1 : g1 % L.twoS < L.twoS := Nat.mod_lt g1 h2s_pos
  have hrem2 : g2 % L.twoS < L.twoS := Nat.mod_lt g2 h2s_pos
  have hb1 : g1 % L.twoS / L.s < 2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by dsimp [twoS] at hrem1; omega)
  have hb2 : g2 % L.twoS / L.s < 2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by dsimp [twoS] at hrem2; omega)
  have hi1 : g1 % L.twoS % L.s < L.s := Nat.mod_lt _ hs_pos
  have hi2 : g2 % L.twoS % L.s < L.s := Nat.mod_lt _ hs_pos
  have hsum : (g1 / L.twoS * 4 + (hi + g1 % L.twoS / L.s)) * L.s + g1 % L.twoS % L.s =
      (g2 / L.twoS * 4 + (hi + g2 % L.twoS / L.s)) * L.s + g2 % L.twoS % L.s := by
    dsimp only [copyTgtFn] at heq; omega
  have hdiv := congrArg (· / L.s) hsum
  have hmod := congrArg (· % L.s) hsum
  rw [Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hi1, Nat.add_zero,
      Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hi2, Nat.add_zero] at hdiv
  rw [Nat.mul_comm _ L.s, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1,
      Nat.mul_comm _ L.s, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2] at hmod
  have hj_eq : g1 / L.twoS = g2 / L.twoS := by
    have h1 := hb1; have h2 := hb2; have hd := hdiv
    generalize g1 % L.twoS / L.s = b1 at hd h1
    generalize g2 % L.twoS / L.s = b2 at hd h2
    omega
  have hb_eq : g1 % L.twoS / L.s = g2 % L.twoS / L.s := by omega
  have hr1 := Nat.div_add_mod' (g1 % L.twoS) L.s
  have hr2 := Nat.div_add_mod' (g2 % L.twoS) L.s
  have hrem_eq : g1 % L.twoS = g2 % L.twoS := by rw [← hr1, ← hr2, hb_eq, hmod]
  have hg1 := Nat.div_add_mod' g1 L.twoS
  have hg2 := Nat.div_add_mod' g2 L.twoS
  rw [← hg1, ← hg2, hj_eq, hrem_eq]

private def trialMask (L : QWLayout) : Fin L.W_raw → Bool := fun q =>
  if L.trialBase ≤ q.val ∧ q.val < L.cntBase then
    decide (2 ≤ ((q.val - L.trialBase) / L.s) % 4)
  else false

private def hwAddr (L : QWLayout) (u j : ℕ) : ℕ :=
  if j < L.s then L.trialBase + (u * L.s + j)
  else if j < L.s + L.K then L.cntBase + (u * L.K + (j - L.s))
  else L.hwScrBase + (u * L.hwScr + (j - (L.s + L.K)))

private theorem hhw_lt (L : QWLayout) (u : Fin L.fourM) (j : Fin L.W_hw) : L.hwAddr u.val j.val < L.W_raw := by
  have _hL := L.layout_arith
  dsimp [hwAddr]
  split_ifs with h1 h2
  · have hle : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  · have hle : (u.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  · have hle : (u.val + 1) * L.hwScr ≤ L.fourM * L.hwScr := Nat.mul_le_mul_right L.hwScr u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := j.isLt; omega

private def eHW (L : QWLayout) (u : Fin L.fourM) : Fin L.W_hw ↪ Fin L.W_raw :=
  ⟨fun j => ⟨L.hwAddr u.val j.val, L.hhw_lt u j⟩, by
    intro a b hab; have h := congrArg Fin.val hab; dsimp [hwAddr] at h
    split_ifs at h with h1 h2 h3 h4 <;> exact Fin.ext (by
      have h1' : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
      have h2' : (u.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K u.isLt
      have h3' : (u.val + 1) * L.hwScr ≤ L.fourM * L.hwScr := Nat.mul_le_mul_right L.hwScr u.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1' h2' h3'
      have := a.isLt; have := b.isLt; (have _hL := L.layout_arith; omega))⟩

private theorem heHW_disj (L : QWLayout) : ∀ u1 u2 : Fin L.fourM, u1 ≠ u2 → ∀ a b, L.eHW u1 a ≠ L.eHW u2 b := by
  have _hL := L.layout_arith
  intro u1 u2 hne a b hab
  have h := congrArg Fin.val hab; dsimp [eHW, hwAddr] at h
  have h1a : (u1.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u1.isLt
  have h1b : (u2.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u2.isLt
  have h2a : (u1.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K u1.isLt
  have h2b : (u2.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K u2.isLt
  have h3a : (u1.val + 1) * L.hwScr ≤ L.fourM * L.hwScr := Nat.mul_le_mul_right L.hwScr u1.isLt
  have h3b : (u2.val + 1) * L.hwScr ≤ L.fourM * L.hwScr := Nat.mul_le_mul_right L.hwScr u2.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1a h1b h2a h2b h3a h3b
  have hu_ne : u1.val ≠ u2.val := fun e => hne (Fin.ext e)
  have ha := a.isLt; have hb := b.isLt
  split_ifs at h with c1 c2 c3 c4
  all_goals try omega
  · by_cases hlt : u1.val < u2.val
    · have := Nat.mul_le_mul_right L.s hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right L.s (show u2.val + 1 ≤ u1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  · by_cases hlt : u1.val < u2.val
    · have := Nat.mul_le_mul_right L.K hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right L.K (show u2.val + 1 ≤ u1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  · by_cases hlt : u1.val < u2.val
    · have := Nat.mul_le_mul_right L.hwScr hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right L.hwScr (show u2.val + 1 ≤ u1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega

private def subAddr (L : QWLayout) (p j : ℕ) : ℕ :=
  let jl := p / 4; let k := p % 4; let jIdx := jl / 4; let l := jl % 4
  let uL := jIdx * 4 + l; let uK := jIdx * 4 + k
  if j < L.K then
    if k < l then L.copyBase + ((uK * L.K + j) * 8 + (4 + l))
    else L.copyBase + ((uL * L.K + j) * 8 + k)
  else if j = L.K then L.zeroPadBase + 2 * p
  else if j < L.K1 + L.K then
    let b := j - L.K1
    if k < l then L.copyBase + ((uL * L.K + b) * 8 + k)
    else L.copyBase + ((uK * L.K + b) * 8 + (4 + l))
  else if j = L.K1 + L.K then L.zeroPadBase + (2 * p + 1)
  else if j < 2 * L.K1 + L.K then L.diffLowBase + (p * L.K + (j - 2 * L.K1))
  else if j = 2 * L.K1 + L.K then L.cmpBase + p
  else L.subScrBase + (p * L.subScr + (j - 3 * L.K1))

private theorem hcopy_slot_lt (L : QWLayout) (jIdx l b slot : ℕ) (hj : jIdx < L.m) (hl : l < 4) (hb : b < L.K) (hs' : slot < 8) :
    ((jIdx * 4 + l) * L.K + b) * 8 + slot < L.copyLen := by
  have _hL := L.layout_arith
  have hu : jIdx * 4 + l < L.fourM := by dsimp [fourM]; omega
  have hmul : (jIdx * 4 + l + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K hu
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hc : (jIdx * 4 + l) * L.K + b < L.cntLen := by dsimp [cntLen]; omega
  dsimp [copyLen]; omega

private theorem hsub_lt (L : QWLayout) (p : Fin L.sixteenM) (j : Fin L.W_sub) : L.subAddr p.val j.val < L.W_raw := by
  have _hL := L.layout_arith
  have hp := p.isLt; have hj := j.isLt
  have hjIdx : p.val / 4 / 4 < L.m := by dsimp [sixteenM] at hp; omega
  have hl : p.val / 4 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hk : p.val % 4 < 4 := Nat.mod_lt _ (by decide)
  dsimp [subAddr]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) j.val (4 + p.val / 4 % 4) hjIdx hk h1 (by omega)
    omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) j.val (p.val % 4) hjIdx hl h1 (by omega)
    omega
  · omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) (j.val - L.K1) (p.val % 4) hjIdx hl (by omega) (by omega)
    omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) (j.val - L.K1) (4 + p.val / 4 % 4) hjIdx hk (by omega) (by omega)
    omega
  · omega
  · have hmul : (p.val + 1) * L.K ≤ L.sixteenM * L.K := Nat.mul_le_mul_right L.K hp
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · omega
  · have hmul : (p.val + 1) * L.subScr ≤ L.sixteenM * L.subScr := Nat.mul_le_mul_right L.subScr hp
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private def subRegion (L : QWLayout) (j : ℕ) : ℕ :=
  if j < L.K then 0
  else if j = L.K then 1
  else if j < L.K1 + L.K then 0
  else if j = L.K1 + L.K then 1
  else if j < 2 * L.K1 + L.K then 2
  else if j = 2 * L.K1 + L.K then 3
  else 4

private def subLo (L : QWLayout) : ℕ → ℕ
  | 0 => L.copyBase
  | 1 => L.zeroPadBase
  | 2 => L.diffLowBase
  | 3 => L.cmpBase
  | _ => L.subScrBase

private def subHi (L : QWLayout) : ℕ → ℕ
  | 0 => L.zeroPadBase
  | 1 => L.diffLowBase
  | 2 => L.cmpBase
  | 3 => L.hwScrBase
  | _ => L.conjScrBase

private theorem subHi_le_subLo (L : QWLayout) {r1 r2 : ℕ} (hlt : r1 < r2) (h2 : r2 ≤ 4) :
    L.subHi r1 ≤ L.subLo r2 := by
  have _hL := L.layout_arith
  rcases (by omega : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4) with rfl | rfl | rfl | rfl <;>
    first | omega | (simp only [subLo, subHi]; omega)

private theorem subAddr_in_band (L : QWLayout) (p : Fin L.sixteenM) (j : Fin L.W_sub) :
    L.subLo (L.subRegion j.val) ≤ L.subAddr p.val j.val ∧
    L.subAddr p.val j.val < L.subHi (L.subRegion j.val) := by
  have _hL := L.layout_arith
  have hp := p.isLt; have hj := j.isLt
  have hjIdx : p.val / 4 / 4 < L.m := by omega
  have hl : p.val / 4 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hk : p.val % 4 < 4 := Nat.mod_lt _ (by decide)
  dsimp only [subRegion, subAddr]
  by_cases c1 : j.val < L.K
  · rw [ite_eq_left c1, ite_eq_left c1]; simp only [subLo, subHi]
    split_ifs
    · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) j.val (4 + p.val / 4 % 4) hjIdx hk c1 (by omega); omega
    · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) j.val (p.val % 4) hjIdx hl c1 (by omega); omega
  · rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : j.val = L.K
    · rw [ite_eq_left c2, ite_eq_left c2]; simp only [subLo, subHi]; omega
    · rw [ite_eq_right c2, ite_eq_right c2]
      by_cases c3 : j.val < L.K1 + L.K
      · rw [ite_eq_left c3, ite_eq_left c3]; simp only [subLo, subHi]
        split_ifs
        · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) (j.val - L.K1) (p.val % 4) hjIdx hl (by omega) (by omega); omega
        · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) (j.val - L.K1) (4 + p.val / 4 % 4) hjIdx hk (by omega) (by omega); omega
      · rw [ite_eq_right c3, ite_eq_right c3]
        by_cases c4 : j.val = L.K1 + L.K
        · rw [ite_eq_left c4, ite_eq_left c4]; simp only [subLo, subHi]; omega
        · rw [ite_eq_right c4, ite_eq_right c4]
          by_cases c5 : j.val < 2 * L.K1 + L.K
          · rw [ite_eq_left c5, ite_eq_left c5]; simp only [subLo, subHi]
            have hmul : (p.val + 1) * L.K ≤ L.sixteenM * L.K := Nat.mul_le_mul_right L.K hp
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          · rw [ite_eq_right c5, ite_eq_right c5]
            by_cases c6 : j.val = 2 * L.K1 + L.K
            · rw [ite_eq_left c6, ite_eq_left c6]; simp only [subLo, subHi]; omega
            · rw [ite_eq_right c6, ite_eq_right c6]; simp only [subLo, subHi]
              have hmul : (p.val + 1) * L.subScr ≤ L.sixteenM * L.subScr := Nat.mul_le_mul_right L.subScr hp
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private theorem subRegion_le_four (L : QWLayout) (j : ℕ) : L.subRegion j ≤ 4 := by
  dsimp only [subRegion]; split_ifs <;> omega

private theorem subRegion_eq_of_subAddr_eq (L : QWLayout) (p1 p2 : Fin L.sixteenM) (a b : Fin L.W_sub)
    (heq : L.subAddr p1.val a.val = L.subAddr p2.val b.val) :
    L.subRegion a.val = L.subRegion b.val := by
  have hba := L.subAddr_in_band p1 a
  have hbb := L.subAddr_in_band p2 b
  have hra_le := L.subRegion_le_four a.val
  have hrb_le := L.subRegion_le_four b.val
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := L.subHi_le_subLo h hrb_le; omega
  · have := L.subHi_le_subLo h hra_le; omega

private theorem hsub_inj_all (L : QWLayout) : ∀ (p1 p2 : Fin L.sixteenM) (a b : Fin L.W_sub),
    L.subAddr p1.val a.val = L.subAddr p2.val b.val → p1 = p2 ∧ a = b := by
  have _hL := L.layout_arith
  intro p1 p2 a b heq
  have hp1 := p1.isLt; have hp2 := p2.isLt; have ha := a.isLt; have hb := b.isLt
  have hra_le := L.subRegion_le_four a.val
  have hreg_eq : L.subRegion a.val = L.subRegion b.val := L.subRegion_eq_of_subAddr_eq p1 p2 a b heq
  have hcopy_dec {u1 b1 s1 u2 b2 s2 : ℕ}
      (h : (u1 * L.K + b1) * 8 + s1 = (u2 * L.K + b2) * 8 + s2)
      (hb1 : b1 < L.K) (hb2 : b2 < L.K) (hs1 : s1 < 8) (hs2 : s2 < 8) : u1 = u2 ∧ b1 = b2 ∧ s1 = s2 := by
    have hs_eq : s1 = s2 := by omega
    have hmid : u1 * L.K + b1 = u2 * L.K + b2 := by omega
    have hK_pos : 0 < L.K := by omega
    have hd := congrArg (· / L.K) hmid
    have hm := congrArg (· % L.K) hmid
    rw [Nat.mul_comm _ L.K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hb1, Nat.add_zero,
        Nat.mul_comm _ L.K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hb2, Nat.add_zero] at hd
    rw [Nat.mul_comm _ L.K, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
        Nat.mul_comm _ L.K, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hm
    exact ⟨hd, hm, hs_eq⟩
  have h_eq_region : ∀ r : ℕ, L.subRegion a.val = r → L.subRegion b.val = r → r ≤ 4 → p1 = p2 ∧ a = b := by
    intro r hra hrb hrle
    match r with
    | 0 =>
      -- Both `a` and `b` are in the copy region (`j < K` or `K < j < K1 + K`).
      have ha_cases : a.val < L.K ∨ (¬ a.val < L.K ∧ a.val ≠ L.K ∧ a.val < L.K1 + L.K) := by
        dsimp only [subRegion] at hra; split_ifs at hra <;> omega
      have hb_cases : b.val < L.K ∨ (¬ b.val < L.K ∧ b.val ≠ L.K ∧ b.val < L.K1 + L.K) := by
        dsimp only [subRegion] at hrb; split_ifs at hrb <;> omega
      dsimp only [subAddr] at heq
      rcases ha_cases with ca1 | ⟨ca1, ca2, ca3⟩ <;> rcases hb_cases with cb1 | ⟨cb1, cb2, cb3⟩
      · rw [ite_eq_left ca1, ite_eq_left cb1] at heq
        split_ifs at heq with c1 c2
        · obtain ⟨hu, hb_eq, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 cb1 (by omega) (by omega)
          exact ⟨Fin.ext (by omega), Fin.ext hb_eq⟩
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 cb1 (by omega) (by omega); omega
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 cb1 (by omega) (by omega); omega
        · obtain ⟨hu, hb_eq, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 cb1 (by omega) (by omega)
          exact ⟨Fin.ext (by omega), Fin.ext hb_eq⟩
      · rw [ite_eq_left ca1, ite_eq_right cb1, ite_eq_right cb2, ite_eq_left cb3] at heq
        split_ifs at heq with c1 c2
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 (by omega) (by omega) (by omega); omega
        · obtain ⟨hu, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 (by omega) (by omega) (by omega); omega
        · obtain ⟨hu, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 (by omega) (by omega) (by omega); omega
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) ca1 (by omega) (by omega) (by omega); omega
      · rw [ite_eq_right ca1, ite_eq_right ca2, ite_eq_left ca3, ite_eq_left cb1] at heq
        split_ifs at heq with c1 c2
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) cb1 (by omega) (by omega); omega
        · obtain ⟨hu, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) cb1 (by omega) (by omega); omega
        · obtain ⟨hu, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) cb1 (by omega) (by omega); omega
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) cb1 (by omega) (by omega); omega
      · rw [ite_eq_right ca1, ite_eq_right ca2, ite_eq_left ca3, ite_eq_right cb1, ite_eq_right cb2, ite_eq_left cb3] at heq
        split_ifs at heq with c1 c2
        · obtain ⟨hu, hb_eq, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) (by omega) (by omega) (by omega)
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) (by omega) (by omega) (by omega); omega
        · obtain ⟨_, _, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) (by omega) (by omega) (by omega); omega
        · obtain ⟨hu, hb_eq, hs_eq⟩ := hcopy_dec (Nat.add_left_cancel heq) (by omega) (by omega) (by omega) (by omega)
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    | 1 =>
      have ha_cases : a.val = L.K ∨ a.val = L.K1 + L.K := by
        dsimp only [subRegion] at hra; split_ifs at hra <;> omega
      have hb_cases : b.val = L.K ∨ b.val = L.K1 + L.K := by
        dsimp only [subRegion] at hrb; split_ifs at hrb <;> omega
      dsimp only [subAddr] at heq
      rcases ha_cases with ca | ca <;> rcases hb_cases with cb | cb
      · rw [ite_eq_right (by omega), ite_eq_left ca, ite_eq_right (by omega), ite_eq_left cb] at heq
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · rw [ite_eq_right (by omega), ite_eq_left ca, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left cb] at heq; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ca,
            ite_eq_right (by omega), ite_eq_left cb] at heq; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ca,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left cb] at heq
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    | 2 =>
      have ha_r : 2 * L.K1 ≤ a.val ∧ a.val < 2 * L.K1 + L.K := by
        dsimp only [subRegion] at hra; split_ifs at hra <;> omega
      have hb_r : 2 * L.K1 ≤ b.val ∧ b.val < 2 * L.K1 + L.K := by
        dsimp only [subRegion] at hrb; split_ifs at hrb <;> omega
      dsimp only [subAddr] at heq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left ha_r.2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left hb_r.2] at heq
      have hp_eq : p1.val = p2.val := by
        by_contra hne
        by_cases hlt : p1.val < p2.val
        · have := Nat.mul_le_mul_right L.K hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right L.K (show p2.val + 1 ≤ p1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hp_eq] at heq
      exact ⟨Fin.ext hp_eq, Fin.ext (by omega)⟩
    | 3 =>
      have ha_r : a.val = 2 * L.K1 + L.K := by dsimp only [subRegion] at hra; split_ifs at hra <;> omega
      have hb_r : b.val = 2 * L.K1 + L.K := by dsimp only [subRegion] at hrb; split_ifs at hrb <;> omega
      dsimp only [subAddr] at heq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left ha_r, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb_r] at heq
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    | 4 =>
      have ha_r : 3 * L.K1 ≤ a.val := by dsimp only [subRegion] at hra; split_ifs at hra <;> omega
      have hb_r : 3 * L.K1 ≤ b.val := by dsimp only [subRegion] at hrb; split_ifs at hrb <;> omega
      dsimp only [subAddr] at heq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at heq
      have hp_eq : p1.val = p2.val := by
        by_contra hne
        by_cases hlt : p1.val < p2.val
        · have := Nat.mul_le_mul_right L.subScr hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right L.subScr (show p2.val + 1 ≤ p1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hp_eq] at heq
      exact ⟨Fin.ext hp_eq, Fin.ext (by omega)⟩
    | r + 5 => omega
  exact h_eq_region (L.subRegion a.val) rfl hreg_eq.symm hra_le

private def eSub (L : QWLayout) (p : Fin L.sixteenM) : Fin L.W_sub ↪ Fin L.W_raw :=
  ⟨fun j => ⟨L.subAddr p.val j.val, L.hsub_lt p j⟩,
    fun a b h => (L.hsub_inj_all p p a b (congrArg Fin.val h)).2⟩

private theorem heSub_disj (L : QWLayout) : ∀ p1 p2 : Fin L.sixteenM, p1 ≠ p2 → ∀ a b, L.eSub p1 a ≠ L.eSub p2 b :=
  fun p1 p2 hne a b h => hne (L.hsub_inj_all p1 p2 a b (congrArg Fin.val h)).1

private def cmpMask (L : QWLayout) : Fin L.W_raw → Bool := fun q =>
  if L.cmpBase ≤ q.val ∧ q.val < L.hwScrBase then
    decide (¬ ((q.val - L.cmpBase) % 4 < ((q.val - L.cmpBase) / 4) % 4))
  else false

private def conjAddr (L : QWLayout) (u j : ℕ) : ℕ :=
  if j < 4 then L.cmpBase + (u * 4 + j)
  else if j = 4 then L.inW + u
  else L.conjScrBase + (u * L.conjScr + (j - 5))

private theorem hconj_lt (L : QWLayout) (u : Fin L.fourM) (j : Fin L.W_conj) : L.conjAddr u.val j.val < L.W_raw := by
  have _hL := L.layout_arith
  dsimp [conjAddr]
  split_ifs with h1 h2
  · omega
  · omega
  · have hmul : (u.val + 1) * L.conjScr ≤ L.fourM * L.conjScr := Nat.mul_le_mul_right L.conjScr u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul; have := j.isLt; omega

private def eConj (L : QWLayout) (u : Fin L.fourM) : Fin L.W_conj ↪ Fin L.W_raw :=
  ⟨fun j => ⟨L.conjAddr u.val j.val, L.hconj_lt u j⟩, by
    intro a b hab; have h := congrArg Fin.val hab; dsimp [conjAddr] at h
    have hmul : (u.val + 1) * L.conjScr ≤ L.fourM * L.conjScr := Nat.mul_le_mul_right L.conjScr u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := a.isLt; have := b.isLt
    split_ifs at h <;> exact Fin.ext (by (have _hL := L.layout_arith; omega))⟩

private theorem heConj_disj (L : QWLayout) : ∀ u1 u2 : Fin L.fourM, u1 ≠ u2 → ∀ a b, L.eConj u1 a ≠ L.eConj u2 b := by
  have _hL := L.layout_arith
  intro u1 u2 hne a b hab
  have h := congrArg Fin.val hab; dsimp [eConj, conjAddr] at h
  have hmul1 : (u1.val + 1) * L.conjScr ≤ L.fourM * L.conjScr := Nat.mul_le_mul_right L.conjScr u1.isLt
  have hmul2 : (u2.val + 1) * L.conjScr ≤ L.fourM * L.conjScr := Nat.mul_le_mul_right L.conjScr u2.isLt
  rw [Nat.add_mul, Nat.one_mul] at hmul1 hmul2
  have hu_ne : u1.val ≠ u2.val := fun e => hne (Fin.ext e)
  have ha := a.isLt; have hb := b.isLt
  split_ifs at h
  all_goals try omega
  by_cases hlt : u1.val < u2.val
  · have := Nat.mul_le_mul_right L.conjScr hlt; rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right L.conjScr (show u2.val + 1 ≤ u1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega

private noncomputable def fCN (L : QWLayout) (hi : ℕ) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool := fun q =>
  if h : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val then
    xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; (have _hL := L.layout_arith; omega)⟩)
  else y q

private def fTX (L : QWLayout) := maskFlipWord L.trialMask

private noncomputable def fCF (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool := fun q =>
  if h : ∃ c : Fin L.cntLen, L.copyBase + c.val * 8 ≤ q.val ∧ q.val < L.copyBase + c.val * 8 + 8 then
    xor (y q) (y ⟨L.cntBase + h.choose.val, by have := h.choose.isLt; (have _hL := L.layout_arith; omega)⟩)
  else y q

private def fCX (L : QWLayout) := maskFlipWord L.cmpMask

private def fHW (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool := fun q =>
  if h : L.cntBase ≤ q.val ∧ q.val < L.copyBase then
    let rel := q.val - L.cntBase
    let u := rel / L.K; let b := rel % L.K
    have hK_pos : 0 < L.K := by
      by_contra h0; have hK0 : L.K = 0 := by (have _hL := L.layout_arith; omega)
      simp [copyBase, cntLen, hK0] at h; (have _hL := L.layout_arith; omega)
    let wt := Exact.WeightProbe.weight (fun i : Fin L.s =>
      y ⟨L.trialBase + (u * L.s + i.val), by
        have hu : u < L.fourM := (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [copyBase, cntLen] at h ⊢; (have _hL := L.layout_arith; omega))
        have hmul : (u + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
        rw [Nat.add_mul, Nat.one_mul] at hmul; (have _hL := L.layout_arith; omega)⟩)
    xor (y q) (wt.testBit b)
  else y q

private def fSub (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool := fun q =>
  if h : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase then
    if hlo : q.val < L.cmpBase then
      let rel := q.val - L.diffLowBase
      have hK_pos : 0 < L.K := by
        by_contra h0; have hK0 : L.K = 0 := by (have _hL := L.layout_arith; omega)
        simp [cmpBase, diffLowLen, hK0] at hlo h; (have _hL := L.layout_arith; omega)
      let p := rel / L.K; let b := rel % L.K
      have hp : p < L.sixteenM := (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [cmpBase, diffLowLen] at h hlo ⊢; (have _hL := L.layout_arith; omega))
      let pF : Fin L.sixteenM := ⟨p, hp⟩
      let aW : Fin L.K1 → Bool := fun r => y (L.eSub pF ⟨r.val, by (have _hL := L.layout_arith; omega)⟩)
      let bW : Fin L.K1 → Bool := fun r => y (L.eSub pF ⟨L.K1 + r.val, by (have _hL := L.layout_arith; omega)⟩)
      xor (y q) (((wordVal aW : ZMod (2 ^ L.K1)) - (wordVal bW : ZMod (2 ^ L.K1))).val.testBit b)
    else
      let p := q.val - L.cmpBase
      have hp : p < L.sixteenM := by dsimp [hwScrBase] at h; (have _hL := L.layout_arith; omega)
      let pF : Fin L.sixteenM := ⟨p, hp⟩
      let aW : Fin L.K1 → Bool := fun r => y (L.eSub pF ⟨r.val, by (have _hL := L.layout_arith; omega)⟩)
      let bW : Fin L.K1 → Bool := fun r => y (L.eSub pF ⟨L.K1 + r.val, by (have _hL := L.layout_arith; omega)⟩)
      xor (y q) (((wordVal aW : ZMod (2 ^ L.K1)) - (wordVal bW : ZMod (2 ^ L.K1))).val.testBit L.K)
  else y q

private def fConj (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool := fun q =>
  if h : L.inW ≤ q.val ∧ q.val < L.dataW then
    let u := q.val - L.inW
    xor (y q) (decide (∀ k : Fin 4, y ⟨L.cmpBase + (u * 4 + k.val), by dsimp [dataW, fourM, sixteenM] at h ⊢; (have _hL := L.layout_arith; omega)⟩ = true))
  else y q

private theorem hfCN_out (L : QWLayout) (hi : ℕ) (hhi : hi ≤ 2) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.trialBase ≤ q.val ∧ q.val < L.cntBase)) : L.fCN hi y q = y q := by
  have _hL := L.layout_arith
  have hno : ¬ ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val := by
    rintro ⟨g, _, heq⟩; have := L.hcopy_lt hi hhi g.val g.isLt; omega
  exact dite_eq_right hno

private theorem hfTX_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.trialBase ≤ q.val ∧ q.val < L.cntBase)) : L.fTX y q = y q := by
  have _hL := L.layout_arith
  dsimp [fTX, maskFlipWord, trialMask]; rw [ite_eq_right hq, Bool.xor_false]

private theorem hfHW_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.cntBase ≤ q.val ∧ q.val < L.copyBase)) : L.fHW y q = y q := dite_eq_right hq

private theorem hfCF_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.copyBase ≤ q.val ∧ q.val < L.zeroPadBase)) : L.fCF y q = y q := by
  have _hL := L.layout_arith
  have hno : ¬ ∃ c : Fin L.cntLen, L.copyBase + c.val * 8 ≤ q.val ∧ q.val < L.copyBase + c.val * 8 + 8 := by
    rintro ⟨c, h1, h2⟩; have := c.isLt; dsimp [zeroPadBase, copyLen] at hq; omega
  exact dite_eq_right hno

private theorem hfSub_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase)) : L.fSub y q = y q := dite_eq_right hq

private theorem hfCX_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.cmpBase ≤ q.val ∧ q.val < L.hwScrBase)) : L.fCX y q = y q := by
  have _hL := L.layout_arith
  dsimp [fCX, maskFlipWord, cmpMask]; rw [ite_eq_right hq, Bool.xor_false]

private theorem hfConj_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : ¬ (L.inW ≤ q.val ∧ q.val < L.dataW)) : L.fConj y q = y q := dite_eq_right hq

private noncomputable def fPrep (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool :=
  L.fCX (L.fSub (L.fCF (L.fHW (L.fTX (L.fCN 2 (L.fCN 0 y))))))

private noncomputable def fUnprep (L : QWLayout) (y : Fin L.W_raw → Bool) : Fin L.W_raw → Bool :=
  L.fCN 0 (L.fCN 2 (L.fTX (L.fHW (L.fCF (L.fSub (L.fCX y))))))

private theorem hfPrep_out (L : QWLayout) (y : Fin L.W_raw → Bool) (q : Fin L.W_raw)
    (hq : q.val < L.dataW ∨ L.hwScrBase ≤ q.val) : L.fPrep y q = y q := by
  have _hL := L.layout_arith
  dsimp only [fPrep]
  rw [L.hfCX_out _ _ (by omega), L.hfSub_out _ _ (by omega), L.hfCF_out _ _ (by omega),
    L.hfHW_out _ _ (by omega), L.hfTX_out _ _ (by omega),
    L.hfCN_out 2 (by omega) _ _ (by omega), L.hfCN_out 0 (by omega) _ _ (by omega)]

private theorem hfCN_inv (L : QWLayout) (hi : ℕ) (hhi : hi ≤ 2) (y : Fin L.W_raw → Bool) : L.fCN hi (L.fCN hi y) = y := by
  have _hL := L.layout_arith
  funext q; by_cases h : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val
  · change (if h' : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val then
      xor (L.fCN hi y q) (L.fCN hi y ⟨h'.choose.val, by have := h'.choose.isLt; omega⟩) else L.fCN hi y q) = y q
    rw [dite_eq_left h]
    have hsrc : L.fCN hi y ⟨h.choose.val, by have := h.choose.isLt; omega⟩ = y ⟨h.choose.val, by have := h.choose.isLt; omega⟩ :=
      L.hfCN_out hi hhi y _ (by have := h.choose.isLt; dsimp; omega)
    have hq' : L.fCN hi y q = xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
    rw [hq', hsrc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · change (if h' : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val then
      xor (L.fCN hi y q) (L.fCN hi y ⟨h'.choose.val, by have := h'.choose.isLt; omega⟩) else L.fCN hi y q) = y q
    rw [dite_eq_right h]; exact dite_eq_right h

private theorem hfTX_inv (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fTX (L.fTX y) = y := maskFlipWord_involutive L.trialMask y

private theorem hfHW_inv (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fHW (L.fHW y) = y := by
  have _hL := L.layout_arith
  funext q; by_cases h : L.cntBase ≤ q.val ∧ q.val < L.copyBase
  · have hK_pos : 0 < L.K := by
      by_contra h0; have hK0 : L.K = 0 := (by omega)
      simp [copyBase, cntLen, hK0] at h; omega
    have hu : (q.val - L.cntBase) / L.K < L.fourM := (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [copyBase, cntLen] at h ⊢; omega)
    have htr : ∀ i : Fin L.s, L.fHW y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
        have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
        y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
        have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ := fun i => L.hfHW_out y _ (by
      have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
      rw [Nat.add_mul, Nat.one_mul] at hmul; have := i.isLt
      have hcnt_eq : L.cntBase = L.trialBase + L.fourM * L.s := rfl
      intro ⟨hge, _⟩; dsimp only at hge; omega)
    have h1 : L.fHW (L.fHW y) q = xor (L.fHW y q) ((Exact.WeightProbe.weight (fun i : Fin L.s =>
        L.fHW y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
          have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)).testBit ((q.val - L.cntBase) % L.K)) := dite_eq_left h
    have h2 : L.fHW y q = xor (y q) ((Exact.WeightProbe.weight (fun i : Fin L.s =>
        y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
          have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)).testBit ((q.val - L.cntBase) % L.K)) := dite_eq_left h
    rw [h1, h2]
    have hwt : Exact.WeightProbe.weight (fun i : Fin L.s =>
        L.fHW y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
          have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩) =
        Exact.WeightProbe.weight (fun i : Fin L.s =>
        y ⟨L.trialBase + ((q.val - L.cntBase) / L.K * L.s + i.val), by
          have hmul : ((q.val - L.cntBase) / L.K + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩) :=
      congrArg Exact.WeightProbe.weight (funext htr)
    rw [hwt, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [L.hfHW_out _ q h, L.hfHW_out y q h]

private theorem hfCF_inv (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fCF (L.fCF y) = y := by
  have _hL := L.layout_arith
  funext q; by_cases h : ∃ c : Fin L.cntLen, L.copyBase + c.val * 8 ≤ q.val ∧ q.val < L.copyBase + c.val * 8 + 8
  · have h1 : L.fCF (L.fCF y) q = xor (L.fCF y q) (L.fCF y ⟨L.cntBase + h.choose.val, by have := h.choose.isLt; omega⟩) :=
      dite_eq_left h
    have h2 : L.fCF y q = xor (y q) (y ⟨L.cntBase + h.choose.val, by have := h.choose.isLt; omega⟩) :=
      dite_eq_left h
    have hsrc : L.fCF y ⟨L.cntBase + h.choose.val, by have := h.choose.isLt; omega⟩ =
        y ⟨L.cntBase + h.choose.val, by have := h.choose.isLt; omega⟩ :=
      L.hfCF_out y _ (by have := h.choose.isLt; dsimp; omega)
    rw [h1, h2, hsrc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have h1 : L.fCF (L.fCF y) q = L.fCF y q := dite_eq_right h
    have h2 : L.fCF y q = y q := dite_eq_right h
    rw [h1, h2]

private theorem hfSub_in_lt (L : QWLayout) (p : Fin L.sixteenM) (j : Fin L.W_sub) (hj : j.val < 2 * L.K1) :
    (L.eSub p j).val < L.diffLowBase := by
  have _hL := L.layout_arith
  have hp := p.isLt
  have hjIdx : p.val / 4 / 4 < L.m := by dsimp [sixteenM] at hp; omega
  have hl : p.val / 4 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hk : p.val % 4 < 4 := Nat.mod_lt _ (by decide)
  dsimp [eSub, subAddr]
  split_ifs with h1 h2 h3 h4 h5
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) j.val (4 + p.val / 4 % 4) hjIdx hk h1 (by omega); omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) j.val (p.val % 4) hjIdx hl h1 (by omega); omega
  · omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val / 4 % 4) (j.val - L.K1) (p.val % 4) hjIdx hl (by omega) (by omega); omega
  · have := L.hcopy_slot_lt (p.val / 4 / 4) (p.val % 4) (j.val - L.K1) (4 + p.val / 4 % 4) hjIdx hk (by omega) (by omega); omega
  all_goals omega

private theorem hfSub_inv (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fSub (L.fSub y) = y := by
  have _hL := L.layout_arith
  funext q; by_cases h : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase
  · by_cases hlo : q.val < L.cmpBase
    · have hK_pos : 0 < L.K := by
        by_contra h0; have hK0 : L.K = 0 := (by omega)
        simp [cmpBase, diffLowLen, hK0] at hlo h; omega
      let pF : Fin L.sixteenM := ⟨(q.val - L.diffLowBase) / L.K, (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [cmpBase, diffLowLen] at h hlo ⊢; omega)⟩
      have h1 : L.fSub (L.fSub y) q = xor (L.fSub y q)
          (((wordVal (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1)) -
            (wordVal (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1))).val.testBit
            ((q.val - L.diffLowBase) % L.K)) := by
        change (if h' : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase then _ else _) = _
        rw [dite_eq_left h, dite_eq_left hlo]
      have h2 : L.fSub y q = xor (y q)
          (((wordVal (fun r : Fin L.K1 => y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1)) -
            (wordVal (fun r : Fin L.K1 => y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1))).val.testBit
            ((q.val - L.diffLowBase) % L.K)) := by
        change (if h' : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase then _ else _) = _
        rw [dite_eq_left h, dite_eq_left hlo]
      have ha : (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) =
          (fun r : Fin L.K1 => y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) :=
        funext fun r => L.hfSub_out y _ (by have := L.hfSub_in_lt pF ⟨r.val, by have := r.isLt; omega⟩ (by have := r.isLt; dsimp; omega); omega)
      have hb : (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) =
          (fun r : Fin L.K1 => y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) :=
        funext fun r => L.hfSub_out y _ (by have := L.hfSub_in_lt pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩ (by have := r.isLt; dsimp; omega); omega)
      rw [h1, h2, ha, hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · let pF : Fin L.sixteenM := ⟨q.val - L.cmpBase, by dsimp [hwScrBase] at h; omega⟩
      have h1 : L.fSub (L.fSub y) q = xor (L.fSub y q)
          (((wordVal (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1)) -
            (wordVal (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1))).val.testBit L.K) := by
        change (if h' : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase then _ else _) = _
        rw [dite_eq_left h, dite_eq_right hlo]
      have h2 : L.fSub y q = xor (y q)
          (((wordVal (fun r : Fin L.K1 => y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1)) -
            (wordVal (fun r : Fin L.K1 => y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) : ZMod (2 ^ L.K1))).val.testBit L.K) := by
        change (if h' : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase then _ else _) = _
        rw [dite_eq_left h, dite_eq_right hlo]
      have ha : (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) =
          (fun r : Fin L.K1 => y (L.eSub pF ⟨r.val, by have := r.isLt; omega⟩)) :=
        funext fun r => L.hfSub_out y _ (by have := L.hfSub_in_lt pF ⟨r.val, by have := r.isLt; omega⟩ (by have := r.isLt; dsimp; omega); omega)
      have hb : (fun r : Fin L.K1 => L.fSub y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) =
          (fun r : Fin L.K1 => y (L.eSub pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩)) :=
        funext fun r => L.hfSub_out y _ (by have := L.hfSub_in_lt pF ⟨L.K1 + r.val, by have := r.isLt; omega⟩ (by have := r.isLt; dsimp; omega); omega)
      rw [h1, h2, ha, hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [L.hfSub_out _ q h, L.hfSub_out y q h]

private theorem hfCX_inv (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fCX (L.fCX y) = y := maskFlipWord_involutive L.cmpMask y

private theorem hfCN_indep (L : QWLayout) (hi : ℕ) (hhi : hi ≤ 2) (y z : Fin L.W_raw → Bool)
    (h : ∀ q : Fin L.W_raw, ¬ (L.inW ≤ q.val ∧ q.val < L.dataW) → y q = z q) :
    ∀ q : Fin L.W_raw, ¬ (L.inW ≤ q.val ∧ q.val < L.dataW) → L.fCN hi y q = L.fCN hi z q := by
  have _hL := L.layout_arith
  intro q hq; dsimp only [fCN]
  by_cases hex : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val
  · rw [dite_eq_left hex, dite_eq_left hex, h q hq, h _ (by have := hex.choose.isLt; dsimp; omega)]
  · rw [dite_eq_right hex, dite_eq_right hex, h q hq]

private theorem hfUnprep_fPrep (L : QWLayout) (y : Fin L.W_raw → Bool) : L.fUnprep (L.fPrep y) = y := by
  have _hL := L.layout_arith
  dsimp only [fUnprep, fPrep]
  rw [L.hfCX_inv, L.hfSub_inv, L.hfCF_inv, L.hfHW_inv, L.hfTX_inv, L.hfCN_inv 2 (by omega), L.hfCN_inv 0 (by omega)]

private theorem hrun_repHW (L : QWLayout)
    (pHW : Program (Fin L.W_hw))
    (hHW_act : ∀ φ : Ket (Fin (L.s + L.K)), run pHW (cleanPrefix L.fitsHW φ) = cleanPrefix L.fitsHW (φ ∘ hammingWeightWord L.s)) (ξ : Ket (Fin L.W_raw))
    (hclean : ∀ y : Fin L.W_raw → Bool, (∃ u : Fin L.fourM, ∃ j : Fin L.W_hw, L.s + L.K ≤ j.val ∧ y (L.eHW u j) = true) → ξ y = 0) :
    run (repProgram L.eHW L.heHW_disj pHW) ξ = ξ ∘ L.fHW := by
  have _hL := L.layout_arith
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (us : List (Fin L.fourM)), us.Nodup →
      ∀ χ : Ket (Fin L.W_raw),
        (∀ y : Fin L.W_raw → Bool, (∃ u ∈ us, ∃ j : Fin L.W_hw, L.s + L.K ≤ j.val ∧ y (L.eHW u j) = true) → χ y = 0) →
        run (us.flatMap fun u => pHW.map (Layer.rename (L.eHW u))) χ =
          fun y => χ (fun q =>
            if h : ∃ u ∈ us, L.cntBase + u.val * L.K ≤ q.val ∧ q.val < L.cntBase + u.val * L.K + L.K then
              let u := h.choose
              let wt := Exact.WeightProbe.weight (fun i : Fin L.s =>
                y ⟨L.trialBase + (u.val * L.s + i.val), by
                  have hmul : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)
              xor (y q) (wt.testBit (q.val - (L.cntBase + u.val * L.K)))
            else y q) := by
    intro us hnd
    induction us with
    | nil => intro χ _; funext y; simp [run_nil]
    | cons u rest ih =>
      obtain ⟨hu_not, hrest⟩ := List.nodup_cons.mp hnd
      intro χ hcl
      rw [List.flatMap_cons, run_append]
      have hu_act : run (pHW.map (Layer.rename (L.eHW u))) χ = χ ∘ placedInvolutive L.fitsHW (L.eHW u) (hammingWeightWord L.s) :=
        placed_cleanPrefix_perm L.fitsHW (L.eHW u) pHW (hammingWeightWord L.s) hHW_act χ
          (fun y ⟨j, hj, hyt⟩ => hcl y ⟨u, List.mem_cons_self, j, hj, hyt⟩)
      rw [hu_act]
      have hcl_rest : ∀ y : Fin L.W_raw → Bool,
          (∃ u' ∈ rest, ∃ j : Fin L.W_hw, L.s + L.K ≤ j.val ∧ y (L.eHW u' j) = true) →
          (χ ∘ placedInvolutive L.fitsHW (L.eHW u) (hammingWeightWord L.s)) y = 0 := by
        intro y ⟨u', hu', j, hj, hyt⟩
        apply hcl _ ⟨u', List.mem_cons_of_mem _ hu', j, hj, ?_⟩
        have hne : u ≠ u' := fun h => hu_not (h ▸ hu')
        have hout : L.eHW u' j ∉ Set.range (L.eHW u) := by
          rintro ⟨j', hj'⟩; exact L.heHW_disj u u' hne j' j hj'
        rw [placedInvolutive_outside L.fitsHW (L.eHW u) _ y _ hout, hyt]
      rw [ih hrest _ hcl_rest]
      funext y; dsimp only [Function.comp_apply]; apply congrArg χ; funext q
      let inner (q' : Fin L.W_raw) : Bool :=
        if h : ∃ u' ∈ rest, L.cntBase + u'.val * L.K ≤ q'.val ∧ q'.val < L.cntBase + u'.val * L.K + L.K then
          let u' := h.choose
          let wt := Exact.WeightProbe.weight (fun i : Fin L.s =>
            y ⟨L.trialBase + (u'.val * L.s + i.val), by
              have hmul : (u'.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u'.isLt
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)
          xor (y q') (wt.testBit (q'.val - (L.cntBase + u'.val * L.K)))
        else y q'
      change placedInvolutive L.fitsHW (L.eHW u) (hammingWeightWord L.s) inner q = _
      have hinner_trial (i : Fin L.s) : inner ⟨L.trialBase + (u.val * L.s + i.val), by
          have hmul : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
          y ⟨L.trialBase + (u.val * L.s + i.val), by
            have hmul : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ := by
        have hno : ¬ ∃ u' ∈ rest, L.cntBase + u'.val * L.K ≤ L.trialBase + (u.val * L.s + i.val) ∧
            L.trialBase + (u.val * L.s + i.val) < L.cntBase + u'.val * L.K + L.K := by
          rintro ⟨u', _, h1, _⟩
          have hmul : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        exact dite_eq_right hno
      by_cases hqu : L.cntBase + u.val * L.K ≤ q.val ∧ q.val < L.cntBase + u.val * L.K + L.K
      · let b : Fin L.K := ⟨q.val - (L.cntBase + u.val * L.K), by omega⟩
        have heq_q : L.eHW u ⟨L.s + b.val, by omega⟩ = q := by
          apply Fin.ext; dsimp [eHW, hwAddr, b]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        have hno_rest : ¬ ∃ u' ∈ rest, L.cntBase + u'.val * L.K ≤ q.val ∧ q.val < L.cntBase + u'.val * L.K + L.K := by
          rintro ⟨u', hu', h1, h2⟩
          have hne : u.val ≠ u'.val := fun h => hu_not (Fin.ext h ▸ hu')
          by_cases hlt : u.val < u'.val
          · have := Nat.mul_le_mul_right L.K hlt; rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right L.K (show u'.val + 1 ≤ u.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hinner_q : inner q = y q := dite_eq_right hno_rest
        have hex : ∃ u' ∈ u :: rest, L.cntBase + u'.val * L.K ≤ q.val ∧ q.val < L.cntBase + u'.val * L.K + L.K :=
          ⟨u, List.mem_cons_self, hqu⟩
        have hch : hex.choose = u := by
          rcases List.mem_cons.mp hex.choose_spec.1 with h | h
          · exact h
          · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
        rw [← heq_q, placedInvolutive_at_data L.fitsHW (L.eHW u) _ inner ⟨L.s + b.val, by omega⟩, heq_q]
        dsimp only [hammingWeightWord]
        rw [dite_eq_left (by omega), heq_q, hinner_q, dite_eq_left hex]
        have hch_v : hex.choose.val = u.val := congrArg Fin.val hch
        apply congrArg (xor (y q))
        have hsub_eq : L.s + b.val - L.s = q.val - (L.cntBase + hex.choose.val * L.K) := by rw [hch_v]; dsimp [b]; omega
        rw [hsub_eq]
        apply congrArg (fun k : ℕ => k.testBit _)
        apply congrArg (Exact.WeightProbe.weight : (Fin L.s → Bool) → ℕ)
        funext i
        have he_i : L.eHW u ⟨i.val, by omega⟩ = ⟨L.trialBase + (u.val * L.s + i.val), by
            have hmul : (u.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s u.isLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ := by
          apply Fin.ext; dsimp [eHW, hwAddr]; rw [ite_eq_left i.isLt]
        rw [he_i, hinner_trial i]
        exact congrArg y (Fin.ext (by dsimp; rw [hch_v]))
      · have hout_u : placedInvolutive L.fitsHW (L.eHW u) (hammingWeightWord L.s) inner q = inner q := by
          by_cases hmem : ∃ j : Fin (L.s + L.K), L.eHW u ⟨j.val, j.isLt.trans_le L.fitsHW⟩ = q
          · obtain ⟨j, rfl⟩ := hmem
            by_cases hjs : j.val < L.s
            · rw [placedInvolutive_at_data L.fitsHW (L.eHW u) _ inner j]
              dsimp [hammingWeightWord]; rw [dite_eq_right (by omega)]
            · exfalso; apply hqu; dsimp [eHW, hwAddr]; rw [ite_eq_right hjs, ite_eq_left j.isLt]; omega
          · dsimp only [placedInvolutive]; rw [dite_eq_right hmem]
        rw [hout_u]
        by_cases hrest_ex : ∃ u' ∈ rest, L.cntBase + u'.val * L.K ≤ q.val ∧ q.val < L.cntBase + u'.val * L.K + L.K
        · have hex : ∃ u' ∈ u :: rest, L.cntBase + u'.val * L.K ≤ q.val ∧ q.val < L.cntBase + u'.val * L.K + L.K := by
            obtain ⟨u', hu', h⟩ := hrest_ex; exact ⟨u', List.mem_cons_of_mem _ hu', h⟩
          have hch : hex.choose = hrest_ex.choose := by
            by_contra hne
            have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2
            have hv : hex.choose.val ≠ hrest_ex.choose.val := fun e => hne (Fin.ext e)
            by_cases hlt : hex.choose.val < hrest_ex.choose.val
            · have := Nat.mul_le_mul_right L.K hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right L.K (show hrest_ex.choose.val + 1 ≤ hex.choose.val by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
          have hch_v : hex.choose.val = hrest_ex.choose.val := congrArg Fin.val hch
          apply congrArg (xor (y q))
          have hsub_eq : q.val - (L.cntBase + hrest_ex.choose.val * L.K) =
              q.val - (L.cntBase + hex.choose.val * L.K) := by rw [hch_v]
          rw [hsub_eq]
          apply congrArg (fun k : ℕ => k.testBit _)
          apply congrArg (Exact.WeightProbe.weight : (Fin L.s → Bool) → ℕ)
          funext i; exact congrArg y (Fin.ext (by dsimp; rw [hch_v]))
        · have hno : ¬ ∃ u' ∈ u :: rest, L.cntBase + u'.val * L.K ≤ q.val ∧ q.val < L.cntBase + u'.val * L.K + L.K := by
            rintro ⟨u', hu', h⟩
            rcases List.mem_cons.mp hu' with rfl | hu'
            · exact hqu h
            · exact hrest_ex ⟨u', hu', h⟩
          dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
  rw [hrec (List.finRange L.fourM) (List.nodup_finRange L.fourM) ξ
    (fun y ⟨u, _, j, hj, hyt⟩ => hclean y ⟨u, j, hj, hyt⟩)]
  funext y; apply congrArg ξ; funext q
  by_cases hq : L.cntBase ≤ q.val ∧ q.val < L.copyBase
  · have hK_pos : 0 < L.K := by
      by_contra h0; have hK0 : L.K = 0 := by omega
      simp [copyBase, cntLen, hK0] at hq; omega
    let u0 : Fin L.fourM := ⟨(q.val - L.cntBase) / L.K, (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [copyBase, cntLen] at hq ⊢; omega)⟩
    have hdm := Nat.div_add_mod' (q.val - L.cntBase) L.K
    have hmod_lt := Nat.mod_lt (q.val - L.cntBase) hK_pos
    have hex : ∃ u ∈ List.finRange L.fourM, L.cntBase + u.val * L.K ≤ q.val ∧ q.val < L.cntBase + u.val * L.K + L.K :=
      ⟨u0, List.mem_finRange u0, by dsimp [u0]; omega, by dsimp [u0]; omega⟩
    have hch : hex.choose = u0 := by
      by_contra hne
      have hs := hex.choose_spec.2
      have hv : hex.choose.val ≠ u0.val := fun e => hne (Fin.ext e)
      by_cases hlt : hex.choose.val < u0.val
      · have := Nat.mul_le_mul_right L.K hlt; rw [Nat.succ_mul] at this; dsimp [u0] at this; omega
      · have := Nat.mul_le_mul_right L.K (show u0.val + 1 ≤ hex.choose.val by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; dsimp [u0] at this; omega
    have hch_v : hex.choose.val = (q.val - L.cntBase) / L.K := congrArg Fin.val hch
    dsimp only [fHW]; rw [dite_eq_left hex, dite_eq_left hq]
    apply congrArg (xor (y q))
    have hsub_eq : q.val - (L.cntBase + hex.choose.val * L.K) = (q.val - L.cntBase) % L.K := by rw [hch_v]; omega
    rw [hsub_eq]
    apply congrArg (fun k : ℕ => k.testBit _)
    apply congrArg (Exact.WeightProbe.weight : (Fin L.s → Bool) → ℕ)
    funext i; exact congrArg y (Fin.ext (by dsimp; rw [hch_v]))
  · have hno : ¬ ∃ u ∈ List.finRange L.fourM, L.cntBase + u.val * L.K ≤ q.val ∧ q.val < L.cntBase + u.val * L.K + L.K := by
      rintro ⟨u, _, h1, h2⟩
      have hmul : (u.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K u.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    dsimp only [fHW]; rw [dite_eq_right hno, dite_eq_right hq]

private theorem hrun_repSub (L : QWLayout)
    (pSub : Program (Fin L.W_sub))
    (hSub_act : ∀ φ : Ket (Fin (3 * L.K1)), run pSub (cleanPrefix L.fitsSub φ) = cleanPrefix L.fitsSub (φ ∘ subtractorWord L.K1)) (ξ : Ket (Fin L.W_raw))
    (hclean : ∀ y : Fin L.W_raw → Bool, (∃ p : Fin L.sixteenM, ∃ j : Fin L.W_sub, 3 * L.K1 ≤ j.val ∧ y (L.eSub p j) = true) → ξ y = 0) :
    run (repProgram L.eSub L.heSub_disj pSub) ξ = ξ ∘ L.fSub := by
  have _hL := L.layout_arith
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (ps : List (Fin L.sixteenM)), ps.Nodup →
      ∀ χ : Ket (Fin L.W_raw),
        (∀ y : Fin L.W_raw → Bool, (∃ p ∈ ps, ∃ j : Fin L.W_sub, 3 * L.K1 ≤ j.val ∧ y (L.eSub p j) = true) → χ y = 0) →
        run (ps.flatMap fun p => pSub.map (Layer.rename (L.eSub p))) χ =
          fun y => χ (fun q =>
            if h : ∃ p ∈ ps, ∃ r : Fin L.K1, L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ = q then
              let p := h.choose
              let r := h.choose_spec.2.choose
              let aW : Fin L.K1 → Bool := fun i => y (L.eSub p ⟨i.val, by omega⟩)
              let bW : Fin L.K1 → Bool := fun i => y (L.eSub p ⟨L.K1 + i.val, by omega⟩)
              xor (y q) (((wordVal aW : ZMod (2 ^ L.K1)) - (wordVal bW : ZMod (2 ^ L.K1))).val.testBit r.val)
            else y q) := by
    intro ps hnd
    induction ps with
    | nil => intro χ _; funext y; simp [run_nil]
    | cons p rest ih =>
      obtain ⟨hp_not, hrest⟩ := List.nodup_cons.mp hnd
      intro χ hcl
      rw [List.flatMap_cons, run_append]
      have hp_act : run (pSub.map (Layer.rename (L.eSub p))) χ = χ ∘ placedInvolutive L.fitsSub (L.eSub p) (subtractorWord L.K1) :=
        placed_cleanPrefix_perm L.fitsSub (L.eSub p) pSub (subtractorWord L.K1) hSub_act χ
          (fun y ⟨j, hj, hyt⟩ => hcl y ⟨p, List.mem_cons_self, j, hj, hyt⟩)
      rw [hp_act]
      have hcl_rest : ∀ y : Fin L.W_raw → Bool,
          (∃ p' ∈ rest, ∃ j : Fin L.W_sub, 3 * L.K1 ≤ j.val ∧ y (L.eSub p' j) = true) →
          (χ ∘ placedInvolutive L.fitsSub (L.eSub p) (subtractorWord L.K1)) y = 0 := by
        intro y ⟨p', hp', j, hj, hyt⟩
        apply hcl _ ⟨p', List.mem_cons_of_mem _ hp', j, hj, ?_⟩
        have hne : p ≠ p' := fun h => hp_not (h ▸ hp')
        have hout : L.eSub p' j ∉ Set.range (L.eSub p) := by
          rintro ⟨j', hj'⟩; exact L.heSub_disj p p' hne j' j hj'
        rw [placedInvolutive_outside L.fitsSub (L.eSub p) _ y _ hout, hyt]
      rw [ih hrest _ hcl_rest]
      funext y; dsimp only [Function.comp_apply]; apply congrArg χ; funext q
      let inner (q' : Fin L.W_raw) : Bool :=
        if h : ∃ p' ∈ rest, ∃ r : Fin L.K1, L.eSub p' ⟨2 * L.K1 + r.val, by omega⟩ = q' then
          let p' := h.choose
          let r := h.choose_spec.2.choose
          let aW : Fin L.K1 → Bool := fun i => y (L.eSub p' ⟨i.val, by omega⟩)
          let bW : Fin L.K1 → Bool := fun i => y (L.eSub p' ⟨L.K1 + i.val, by omega⟩)
          xor (y q') (((wordVal aW : ZMod (2 ^ L.K1)) - (wordVal bW : ZMod (2 ^ L.K1))).val.testBit r.val)
        else y q'
      change placedInvolutive L.fitsSub (L.eSub p) (subtractorWord L.K1) inner q = _
      have hinner_at_p (j : Fin L.W_sub) : inner (L.eSub p j) = y (L.eSub p j) := by
        have hno : ¬ ∃ p' ∈ rest, ∃ r : Fin L.K1, L.eSub p' ⟨2 * L.K1 + r.val, by omega⟩ = L.eSub p j := by
          rintro ⟨p', hp', r, heq⟩
          exact L.heSub_disj p p' (fun h => hp_not (h ▸ hp')) j _ heq.symm
        exact dite_eq_right hno
      by_cases hqp : ∃ r : Fin L.K1, L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ = q
      · obtain ⟨r, rfl⟩ := hqp
        have hex : ∃ p' ∈ p :: rest, ∃ r' : Fin L.K1,
            L.eSub p' ⟨2 * L.K1 + r'.val, by omega⟩ = L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ :=
          ⟨p, List.mem_cons_self, r, rfl⟩
        have hch_p : hex.choose = p := by
          rcases List.mem_cons.mp hex.choose_spec.1 with h | h
          · exact h
          · exfalso
            obtain ⟨r', hr'⟩ := hex.choose_spec.2
            exact L.heSub_disj p hex.choose (fun e => hp_not (e ▸ h)) _ _ hr'.symm
        have hch_r : hex.choose_spec.2.choose = r := by
          let r' : Fin L.K1 := hex.choose_spec.2.choose
          have hr' : L.eSub hex.choose ⟨2 * L.K1 + r'.val, by omega⟩ = L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ :=
            hex.choose_spec.2.choose_spec
          rw [hch_p] at hr'
          have hfin := (L.eSub p).injective hr'
          exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
        rw [placedInvolutive_at_data L.fitsSub (L.eSub p) _ inner ⟨2 * L.K1 + r.val, by omega⟩,
          dite_eq_left hex]
        dsimp only [subtractorWord]
        rw [ite_eq_left (by omega), hinner_at_p]
        apply congrArg (xor _)
        have hr_eq : 2 * L.K1 + r.val - 2 * L.K1 = hex.choose_spec.2.choose.val := by rw [hch_r]; omega
        rw [hr_eq]
        apply congrArg (fun z : ℕ => z.testBit _)
        apply congrArg ZMod.val
        have ha_eq : wordVal (wordA (fun j : Fin (3 * L.K1) => inner (L.eSub p ⟨j.val, j.isLt.trans_le L.fitsSub⟩))) =
            wordVal (fun i : Fin L.K1 => y (L.eSub hex.choose ⟨i.val, by omega⟩)) := by
          apply congrArg wordVal; funext i; dsimp [wordA]; rw [hinner_at_p, hch_p]
        have hb_eq : wordVal (wordB (fun j : Fin (3 * L.K1) => inner (L.eSub p ⟨j.val, j.isLt.trans_le L.fitsSub⟩))) =
            wordVal (fun i : Fin L.K1 => y (L.eSub hex.choose ⟨L.K1 + i.val, by omega⟩)) := by
          apply congrArg wordVal; funext i; dsimp [wordB]; rw [hinner_at_p, hch_p]
        rw [ha_eq, hb_eq]
      · have hout_p : placedInvolutive L.fitsSub (L.eSub p) (subtractorWord L.K1) inner q = inner q := by
          by_cases hmem : ∃ j : Fin (3 * L.K1), L.eSub p ⟨j.val, j.isLt.trans_le L.fitsSub⟩ = q
          · obtain ⟨j, rfl⟩ := hmem
            by_cases hj : j.val < 2 * L.K1
            · rw [placedInvolutive_at_data L.fitsSub (L.eSub p) _ inner j]
              dsimp [subtractorWord]; rw [ite_eq_right (by omega)]
            · exfalso; exact hqp ⟨⟨j.val - 2 * L.K1, by omega⟩, congrArg (L.eSub p) (Fin.ext (by dsimp; omega))⟩
          · dsimp only [placedInvolutive]; rw [dite_eq_right hmem]
        rw [hout_p]
        by_cases hrest_ex : ∃ p' ∈ rest, ∃ r : Fin L.K1, L.eSub p' ⟨2 * L.K1 + r.val, by omega⟩ = q
        · have hex : ∃ p' ∈ p :: rest, ∃ r : Fin L.K1, L.eSub p' ⟨2 * L.K1 + r.val, by omega⟩ = q := by
            obtain ⟨p', hp', h⟩ := hrest_ex; exact ⟨p', List.mem_cons_of_mem _ hp', h⟩
          have hch_p : hex.choose = hrest_ex.choose := by
            by_contra hne
            exact L.heSub_disj _ _ hne _ _ (hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm)
          have hch_r : hex.choose_spec.2.choose = hrest_ex.choose_spec.2.choose := by
            let r1 : Fin L.K1 := hex.choose_spec.2.choose
            let r2 : Fin L.K1 := hrest_ex.choose_spec.2.choose
            have h1 : L.eSub hex.choose ⟨2 * L.K1 + r1.val, by omega⟩ = L.eSub hrest_ex.choose ⟨2 * L.K1 + r2.val, by omega⟩ :=
              hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm
            rw [hch_p] at h1
            have hfin := (L.eSub hrest_ex.choose).injective h1
            exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
          dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
          apply congrArg (xor (y q))
          rw [congrArg Fin.val hch_r]
          apply congrArg (fun k : ℕ => k.testBit _); apply congrArg ZMod.val
          refine congrArg₂ (· - ·) ?_ ?_ <;>
            (apply congrArg (Nat.cast : ℕ → ZMod (2 ^ L.K1)); apply congrArg wordVal; funext i; rw [hch_p])
        · have hno : ¬ ∃ p' ∈ p :: rest, ∃ r : Fin L.K1, L.eSub p' ⟨2 * L.K1 + r.val, by omega⟩ = q := by
            rintro ⟨p', hp', h⟩
            rcases List.mem_cons.mp hp' with rfl | hp'
            · exact hqp h
            · exact hrest_ex ⟨p', hp', h⟩
          dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
  rw [hrec (List.finRange L.sixteenM) (List.nodup_finRange L.sixteenM) ξ
    (fun y ⟨p, _, j, hj, hyt⟩ => hclean y ⟨p, j, hj, hyt⟩)]
  funext y; apply congrArg ξ; funext q
  by_cases hq : L.diffLowBase ≤ q.val ∧ q.val < L.hwScrBase
  · dsimp only [fSub]; rw [dite_eq_left hq]
    by_cases hlo : q.val < L.cmpBase
    · rw [dite_eq_left hlo]
      have hK_pos : 0 < L.K := by
        by_contra h0; have hK0 : L.K = 0 := (by omega)
        simp [cmpBase, diffLowLen, hK0] at hlo hq; omega
      let p0 : Fin L.sixteenM := ⟨(q.val - L.diffLowBase) / L.K, (Nat.div_lt_iff_lt_mul hK_pos).mpr (by dsimp [cmpBase, diffLowLen] at hq hlo ⊢; omega)⟩
      let r0 : Fin L.K1 := ⟨(q.val - L.diffLowBase) % L.K, (Nat.mod_lt _ hK_pos).trans (Nat.lt_succ_self L.K)⟩
      have heq0 : L.eSub p0 ⟨2 * L.K1 + r0.val, by omega⟩ = q := by
        apply Fin.ext; dsimp [eSub, subAddr, p0, r0]
        have hdm := Nat.div_add_mod' (q.val - L.diffLowBase) L.K
        have hrm := Nat.mod_lt (q.val - L.diffLowBase) hK_pos
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
      have hex : ∃ p ∈ List.finRange L.sixteenM, ∃ r : Fin L.K1, L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ = q :=
        ⟨p0, List.mem_finRange p0, r0, heq0⟩
      have hch_p : hex.choose = p0 := by
        by_contra hne
        exact L.heSub_disj _ _ hne _ _ (hex.choose_spec.2.choose_spec.trans heq0.symm)
      have hch_r : hex.choose_spec.2.choose = r0 := by
        have h0 := hex.choose_spec.2.choose_spec.trans heq0.symm
        have h1 : L.eSub p0 ⟨2 * L.K1 + hex.choose_spec.2.choose.val, by omega⟩ = L.eSub p0 ⟨2 * L.K1 + r0.val, by omega⟩ :=
          (congrFun (congrArg (fun u : Fin L.sixteenM => (L.eSub u : Fin L.W_sub → Fin L.W_raw)) hch_p) _).symm.trans h0
        have hfin := (L.eSub p0).injective h1
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
      rw [dite_eq_left hex]
      apply congrArg (xor (y q))
      rw [congrArg Fin.val hch_r]
      apply congrArg (fun k : ℕ => k.testBit _); apply congrArg ZMod.val
      refine congrArg₂ (· - ·) ?_ ?_ <;>
        (apply congrArg (Nat.cast : ℕ → ZMod (2 ^ L.K1)); apply congrArg wordVal; funext i; rw [hch_p])
    · rw [dite_eq_right hlo]
      let p0 : Fin L.sixteenM := ⟨q.val - L.cmpBase, by dsimp [hwScrBase] at hq; omega⟩
      let r0 : Fin L.K1 := ⟨L.K, Nat.lt_succ_self L.K⟩
      have heq0 : L.eSub p0 ⟨2 * L.K1 + r0.val, by omega⟩ = q := by
        apply Fin.ext; dsimp [eSub, subAddr, p0, r0]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
      have hex : ∃ p ∈ List.finRange L.sixteenM, ∃ r : Fin L.K1, L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ = q :=
        ⟨p0, List.mem_finRange p0, r0, heq0⟩
      have hch_p : hex.choose = p0 := by
        by_contra hne
        exact L.heSub_disj _ _ hne _ _ (hex.choose_spec.2.choose_spec.trans heq0.symm)
      have hch_r : hex.choose_spec.2.choose = r0 := by
        have h0 := hex.choose_spec.2.choose_spec.trans heq0.symm
        have h1 : L.eSub p0 ⟨2 * L.K1 + hex.choose_spec.2.choose.val, by omega⟩ = L.eSub p0 ⟨2 * L.K1 + r0.val, by omega⟩ :=
          (congrFun (congrArg (fun u : Fin L.sixteenM => (L.eSub u : Fin L.W_sub → Fin L.W_raw)) hch_p) _).symm.trans h0
        have hfin := (L.eSub p0).injective h1
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
      rw [dite_eq_left hex]
      apply congrArg (xor (y q))
      rw [congrArg Fin.val hch_r]
      apply congrArg (fun k : ℕ => k.testBit _); apply congrArg ZMod.val
      refine congrArg₂ (· - ·) ?_ ?_ <;>
        (apply congrArg (Nat.cast : ℕ → ZMod (2 ^ L.K1)); apply congrArg wordVal; funext i; rw [hch_p])
  · have hno : ¬ ∃ p ∈ List.finRange L.sixteenM, ∃ r : Fin L.K1, L.eSub p ⟨2 * L.K1 + r.val, by omega⟩ = q := by
      rintro ⟨p, _, r, rfl⟩
      apply hq; dsimp [eSub, subAddr]
      have hr := r.isLt; have hp := p.isLt
      by_cases hrK : r.val < L.K
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        have hmul : (p.val + 1) * L.K ≤ L.sixteenM * L.K := Nat.mul_le_mul_right L.K hp
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    dsimp only [fSub]; rw [dite_eq_right hno, dite_eq_right hq]

private theorem hrun_repConj (L : QWLayout)
    (pConj : Program (Fin L.W_conj))
    (hConj_act : ∀ φ : Ket (Fin (4 + 1)), run pConj (cleanPrefix L.fitsConj φ) = cleanPrefix L.fitsConj (φ ∘ conjunctionWord 4)) (ξ : Ket (Fin L.W_raw))
    (hclean : ∀ y : Fin L.W_raw → Bool, (∃ u : Fin L.fourM, ∃ j : Fin L.W_conj, 5 ≤ j.val ∧ y (L.eConj u j) = true) → ξ y = 0) :
    run (repProgram L.eConj L.heConj_disj pConj) ξ = ξ ∘ L.fConj := by
  have _hL := L.layout_arith
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (us : List (Fin L.fourM)), us.Nodup →
      ∀ χ : Ket (Fin L.W_raw),
        (∀ y : Fin L.W_raw → Bool, (∃ u ∈ us, ∃ j : Fin L.W_conj, 5 ≤ j.val ∧ y (L.eConj u j) = true) → χ y = 0) →
        run (us.flatMap fun u => pConj.map (Layer.rename (L.eConj u))) χ =
          fun y => χ (fun q =>
            if h : ∃ u ∈ us, L.inW + u.val = q.val then
              xor (y q) (decide (∀ k : Fin 4, y ⟨L.cmpBase + (h.choose.val * 4 + k.val), by
                have := h.choose.isLt; dsimp [fourM, sixteenM] at *; omega⟩ = true))
            else y q) := by
    intro us hnd
    induction us with
    | nil => intro χ _; funext y; simp [run_nil]
    | cons u rest ih =>
      obtain ⟨hu_not, hrest⟩ := List.nodup_cons.mp hnd
      intro χ hcl
      rw [List.flatMap_cons, run_append]
      have hu_act : run (pConj.map (Layer.rename (L.eConj u))) χ = χ ∘ placedInvolutive L.fitsConj (L.eConj u) (conjunctionWord 4) :=
        placed_cleanPrefix_perm L.fitsConj (L.eConj u) pConj (conjunctionWord 4) hConj_act χ
          (fun y ⟨j, hj, hyt⟩ => hcl y ⟨u, List.mem_cons_self, j, hj, hyt⟩)
      rw [hu_act]
      have hcl_rest : ∀ y : Fin L.W_raw → Bool,
          (∃ u' ∈ rest, ∃ j : Fin L.W_conj, 5 ≤ j.val ∧ y (L.eConj u' j) = true) →
          (χ ∘ placedInvolutive L.fitsConj (L.eConj u) (conjunctionWord 4)) y = 0 := by
        intro y ⟨u', hu', j, hj, hyt⟩
        apply hcl _ ⟨u', List.mem_cons_of_mem _ hu', j, hj, ?_⟩
        have hne : u ≠ u' := fun h => hu_not (h ▸ hu')
        have hout : L.eConj u' j ∉ Set.range (L.eConj u) := by
          rintro ⟨j', hj'⟩; exact L.heConj_disj u u' hne j' j hj'
        rw [placedInvolutive_outside L.fitsConj (L.eConj u) _ y _ hout, hyt]
      rw [ih hrest _ hcl_rest]
      funext y; dsimp only [Function.comp_apply]; apply congrArg χ; funext q
      let inner (q' : Fin L.W_raw) : Bool :=
        if h : ∃ u' ∈ rest, L.inW + u'.val = q'.val then
          xor (y q') (decide (∀ k : Fin 4, y ⟨L.cmpBase + (h.choose.val * 4 + k.val), by
            have := h.choose.isLt; dsimp [fourM, sixteenM] at *; omega⟩ = true))
        else y q'
      change placedInvolutive L.fitsConj (L.eConj u) (conjunctionWord 4) inner q = _
      have hinner_cmp (k : Fin 4) : inner ⟨L.cmpBase + (u.val * 4 + k.val), by
          have := u.isLt; dsimp [fourM, sixteenM] at *; omega⟩ =
          y ⟨L.cmpBase + (u.val * 4 + k.val), by
            have := u.isLt; dsimp [fourM, sixteenM] at *; omega⟩ := by
        have hno : ¬ ∃ u' ∈ rest, L.inW + u'.val = L.cmpBase + (u.val * 4 + k.val) := by
          rintro ⟨u', _, heq⟩; have := u'.isLt; omega
        exact dite_eq_right hno
      by_cases hqu : L.inW + u.val = q.val
      · have heq_q : L.eConj u ⟨4, by omega⟩ = q := Fin.ext (by dsimp [eConj, conjAddr]; exact hqu)
        have hno_rest : ¬ ∃ u' ∈ rest, L.inW + u'.val = q.val := by
          rintro ⟨u', hu', heq⟩
          have hu_eq : u' = u := Fin.ext (by omega)
          exact hu_not (hu_eq ▸ hu')
        have hex : ∃ u' ∈ u :: rest, L.inW + u'.val = q.val := ⟨u, List.mem_cons_self, hqu⟩
        have hch : hex.choose = u := by
          rcases List.mem_cons.mp hex.choose_spec.1 with h | h
          · exact h
          · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
        rw [← heq_q, placedInvolutive_at_data L.fitsConj (L.eConj u) _ inner ⟨4, by omega⟩, heq_q]
        dsimp only [conjunctionWord]
        rw [ite_eq_left rfl, heq_q, show inner q = y q from dite_eq_right hno_rest, dite_eq_left hex]
        apply congrArg (xor (y q))
        have hch_v : hex.choose.val = u.val := congrArg Fin.val hch
        apply decide_eq_decide.mpr
        refine forall_congr' fun k => ?_
        have he_k : L.eConj u ⟨k.val, by omega⟩ = ⟨L.cmpBase + (u.val * 4 + k.val), by
            have := u.isLt; dsimp [fourM, sixteenM] at *; omega⟩ := by
          apply Fin.ext; dsimp [eConj, conjAddr]; rw [ite_eq_left k.isLt]
        rw [he_k, hinner_cmp k]
        exact eq_iff_eq_cancel_right.mpr (congrArg y (Fin.ext (by dsimp; rw [hch_v]))).symm
      · have hout_u : placedInvolutive L.fitsConj (L.eConj u) (conjunctionWord 4) inner q = inner q := by
          by_cases hmem : ∃ j : Fin 5, L.eConj u ⟨j.val, j.isLt.trans_le L.fitsConj⟩ = q
          · obtain ⟨j, rfl⟩ := hmem
            by_cases hj : j.val = 4
            · exfalso; apply hqu; dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_left hj]
            · rw [placedInvolutive_at_data L.fitsConj (L.eConj u) _ inner j]
              dsimp [conjunctionWord]; rw [ite_eq_right hj]
          · dsimp only [placedInvolutive]; rw [dite_eq_right hmem]
        rw [hout_u]
        by_cases hrest_ex : ∃ u' ∈ rest, L.inW + u'.val = q.val
        · have hex : ∃ u' ∈ u :: rest, L.inW + u'.val = q.val := by
            obtain ⟨u', hu', h⟩ := hrest_ex; exact ⟨u', List.mem_cons_of_mem _ hu', h⟩
          have hch : hex.choose = hrest_ex.choose :=
            Fin.ext (by have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2; omega)
          dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
          have hch_v : hex.choose.val = hrest_ex.choose.val := congrArg Fin.val hch
          apply congrArg (xor (y q))
          exact decide_eq_decide.mpr (forall_congr' fun k => by
            rw [show y ⟨L.cmpBase + (hex.choose.val * 4 + k.val), by have := hex.choose.isLt; have := k.isLt; dsimp [fourM, sixteenM] at *; omega⟩ =
              y ⟨L.cmpBase + (hrest_ex.choose.val * 4 + k.val), by have := hrest_ex.choose.isLt; have := k.isLt; dsimp [fourM, sixteenM] at *; omega⟩ from
              congrArg y (Fin.ext (by dsimp; rw [hch_v]))])
        · have hno : ¬ ∃ u' ∈ u :: rest, L.inW + u'.val = q.val := by
            rintro ⟨u', hu', h⟩
            rcases List.mem_cons.mp hu' with rfl | hu'
            · exact hqu h
            · exact hrest_ex ⟨u', hu', h⟩
          dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
  rw [hrec (List.finRange L.fourM) (List.nodup_finRange L.fourM) ξ
    (fun y ⟨u, _, j, hj, hyt⟩ => hclean y ⟨u, j, hj, hyt⟩)]
  funext y; apply congrArg ξ; funext q
  by_cases hq : L.inW ≤ q.val ∧ q.val < L.dataW
  · let u0 : Fin L.fourM := ⟨q.val - L.inW, by dsimp [dataW] at hq; omega⟩
    have hex : ∃ u ∈ List.finRange L.fourM, L.inW + u.val = q.val := ⟨u0, List.mem_finRange u0, by dsimp [u0]; omega⟩
    have hch_v : hex.choose.val = q.val - L.inW := by have := hex.choose_spec.2; omega
    dsimp only [fConj]; rw [dite_eq_left hex, dite_eq_left hq]
    apply congrArg (xor (y q))
    exact decide_eq_decide.mpr (forall_congr' fun k => by
      rw [show y ⟨L.cmpBase + (hex.choose.val * 4 + k.val), by have := hex.choose.isLt; have := k.isLt; dsimp [fourM, sixteenM] at *; omega⟩ =
        y ⟨L.cmpBase + ((q.val - L.inW) * 4 + k.val), by have := u0.isLt; have := k.isLt; dsimp [u0, fourM, sixteenM] at *; omega⟩ from
        congrArg y (Fin.ext (by dsimp; rw [hch_v]))])
  · have hno : ¬ ∃ u ∈ List.finRange L.fourM, L.inW + u.val = q.val := by
      rintro ⟨u, _, heq⟩; have := u.isLt; omega
    dsimp only [fConj]; rw [dite_eq_right hno, dite_eq_right hq]

private theorem pointwise_exact (L : QWLayout) (φ : Ket (Fin (L.m * (2 * L.s) + 4 * L.m))) :
    ((cleanPrefix L.fitsRaw φ ∘ L.fUnprep) ∘ L.fConj) ∘ L.fPrep =
      cleanPrefix L.fitsRaw (φ ∘ quarterWinnersWord L.m L.s) := by
  have _hL := L.layout_arith
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let z := L.fUnprep (L.fConj (L.fPrep x))
  -- Key observation: `L.fConj (L.fPrep x)` agrees with `L.fPrep x` on ALL wires outside `[L.inW, L.dataW)`,
  -- and `L.fUnprep` depends ONLY on wires outside `[L.inW, L.dataW)` (because `L.fPrep` does)!
  have hz_out (q : Fin L.W_raw) (hq : ¬ (L.inW ≤ q.val ∧ q.val < L.dataW)) : z q = x q := by
    have h1 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → L.fConj (L.fPrep x) r = L.fPrep x r :=
      fun r hr => L.hfConj_out (L.fPrep x) r hr
    have h2 : L.fUnprep (L.fConj (L.fPrep x)) q = L.fUnprep (L.fPrep x) q := by
      have hcomm : ∀ y1 y2 : Fin L.W_raw → Bool,
          (∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → y1 r = y2 r) →
          ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → L.fUnprep y1 r = L.fUnprep y2 r := by
        intro y1 y2 hy
        -- Since `L.fPrep (L.fUnprep y) = y`, just check directly each of the 7 steps!
        have s1 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → L.fCX y1 r = L.fCX y2 r :=
          fun r hr => by dsimp [fCX, maskFlipWord]; rw [hy r hr]
        have s2 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → L.fSub (L.fCX y1) r = L.fSub (L.fCX y2) r := by
          intro r hr; dsimp only [fSub]
          by_cases hq' : L.diffLowBase ≤ r.val ∧ r.val < L.hwScrBase
          · rw [dite_eq_left hq', dite_eq_left hq']
            have hin (p : Fin L.sixteenM) (j : Fin L.W_sub) (hj : j.val < 2 * L.K1) :
                ¬ (L.inW ≤ (L.eSub p j).val ∧ (L.eSub p j).val < L.dataW) := by
              dsimp [eSub, subAddr]; split_ifs <;> omega
            by_cases hlo : r.val < L.cmpBase
            · rw [dite_eq_left hlo, dite_eq_left hlo, s1 r hr]
              apply congrArg (xor _); apply congrArg (fun k : ℕ => k.testBit _); apply congrArg ZMod.val
              have ha : ∀ (p : Fin L.sixteenM) (i : Fin L.K1),
                  L.fCX y1 (L.eSub p ⟨i.val, by omega⟩) = L.fCX y2 (L.eSub p ⟨i.val, by omega⟩) :=
                fun p i => s1 _ (hin p ⟨i.val, by omega⟩ (by have := i.isLt; dsimp; omega))
              have hb : ∀ (p : Fin L.sixteenM) (i : Fin L.K1),
                  L.fCX y1 (L.eSub p ⟨L.K1 + i.val, by omega⟩) = L.fCX y2 (L.eSub p ⟨L.K1 + i.val, by omega⟩) :=
                fun p i => s1 _ (hin p ⟨L.K1 + i.val, by omega⟩ (by have := i.isLt; dsimp; omega))
              simp_rw [ha, hb]
            · rw [dite_eq_right hlo, dite_eq_right hlo, s1 r hr]
              apply congrArg (xor _); apply congrArg (fun k : ℕ => k.testBit _); apply congrArg ZMod.val
              have ha : ∀ (p : Fin L.sixteenM) (i : Fin L.K1),
                  L.fCX y1 (L.eSub p ⟨i.val, by omega⟩) = L.fCX y2 (L.eSub p ⟨i.val, by omega⟩) :=
                fun p i => s1 _ (hin p ⟨i.val, by omega⟩ (by have := i.isLt; dsimp; omega))
              have hb : ∀ (p : Fin L.sixteenM) (i : Fin L.K1),
                  L.fCX y1 (L.eSub p ⟨L.K1 + i.val, by omega⟩) = L.fCX y2 (L.eSub p ⟨L.K1 + i.val, by omega⟩) :=
                fun p i => s1 _ (hin p ⟨L.K1 + i.val, by omega⟩ (by have := i.isLt; dsimp; omega))
              simp_rw [ha, hb]
          · rw [dite_eq_right hq', dite_eq_right hq', s1 r hr]
        have s3 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) → L.fCF (L.fSub (L.fCX y1)) r = L.fCF (L.fSub (L.fCX y2)) r := by
          intro r hr; dsimp only [fCF]
          by_cases hex : ∃ c : Fin L.cntLen, L.copyBase + c.val * 8 ≤ r.val ∧ r.val < L.copyBase + c.val * 8 + 8
          · rw [dite_eq_left hex, dite_eq_left hex, s2 r hr, s2 _ (by dsimp [cntBase, trialBase]; omega)]
          · rw [dite_eq_right hex, dite_eq_right hex, s2 r hr]
        have s4 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) →
            L.fHW (L.fCF (L.fSub (L.fCX y1))) r = L.fHW (L.fCF (L.fSub (L.fCX y2))) r := by
          intro r hr; dsimp only [fHW]
          by_cases hq' : L.cntBase ≤ r.val ∧ r.val < L.copyBase
          · rw [dite_eq_left hq', dite_eq_left hq', s3 r hr]
            apply congrArg (xor _); apply congrArg (fun k : ℕ => k.testBit _)
            apply congrArg (Exact.WeightProbe.weight : (Fin L.s → Bool) → ℕ); funext i
            exact s3 _ (by dsimp [trialBase]; omega)
          · rw [dite_eq_right hq', dite_eq_right hq', s3 r hr]
        have s5 : ∀ r : Fin L.W_raw, ¬ (L.inW ≤ r.val ∧ r.val < L.dataW) →
            L.fTX (L.fHW (L.fCF (L.fSub (L.fCX y1)))) r = L.fTX (L.fHW (L.fCF (L.fSub (L.fCX y2)))) r :=
          fun r hr => by dsimp [fTX, maskFlipWord]; rw [s4 r hr]
        have s6 := L.hfCN_indep 2 (by omega) _ _ s5
        exact L.hfCN_indep 0 (by omega) _ _ s6
      exact hcomm _ _ h1 q hq
    rw [show z q = L.fUnprep (L.fConj (L.fPrep x)) q from rfl, h2, L.hfUnprep_fPrep]
  have hclean_iff : (∀ r : Fin L.W_raw, L.dataW ≤ r.val → z r = false) ↔
      (∀ r : Fin L.W_raw, L.dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hz_out r (by omega)]
  by_cases hxc : ∀ r : Fin L.W_raw, L.dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hval := writePrefixLayout_left_val L.dataW L.W_raw L.fitsRaw i
    have hfin : writePrefixLayout L.dataW L.W_raw L.fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : L.inW ≤ i.val
    · -- Trace the value of `L.fPrep x` on `L.cmpBase + (u * 4 + k)`!
      let rel := i.val - L.inW
      let j : Fin L.m := ⟨rel / 4, by have := i.isLt; dsimp [dataW, fourM] at *; omega⟩
      let l : Fin 4 := ⟨rel % 4, Nat.mod_lt _ (by decide)⟩
      let Xj : Fin L.s → Bool := fun a => x ⟨transcriptIndex L.s j.val false a.val,
        (transcriptIndex_lt j false a).trans_le ((Nat.le_add_right _ _).trans L.fitsRaw)⟩
      let Yj : Fin L.s → Bool := fun a => x ⟨transcriptIndex L.s j.val true a.val,
        (transcriptIndex_lt j true a).trans_le ((Nat.le_add_right _ _).trans L.fitsRaw)⟩
      have hz_win : z ⟨i.val, by omega⟩ =
          xor (x ⟨i.val, by omega⟩)
            (decide (∀ k : Fin 4, L.fPrep x ⟨L.cmpBase + (rel * 4 + k.val), by
              have := i.isLt; dsimp [dataW, fourM, sixteenM] at *; omega⟩ = true)) := by
        dsimp only [z, fUnprep]
        rw [L.hfCN_out 0 (by omega) _ _ (by dsimp; omega), L.hfCN_out 2 (by omega) _ _ (by dsimp; omega),
          L.hfTX_out _ _ (by dsimp; omega), L.hfHW_out _ _ (by dsimp; omega),
          L.hfCF_out _ _ (by dsimp; omega), L.hfSub_out _ _ (by dsimp; omega),
          L.hfCX_out _ _ (by dsimp; omega)]
        dsimp only [fConj]
        rw [dite_eq_left ⟨hi, i.isLt⟩, L.hfPrep_out x _ (Or.inl i.isLt)]
      change z ⟨i.val, by omega⟩ = _
      rw [hz_win]
      -- Compute each intermediate stage of `L.fPrep x` on clean scratch `hxc`:
      let x1 := L.fCN 0 x
      let x2 := L.fCN 2 x1
      let x3 := L.fTX x2
      let x4 := L.fHW x3
      let x5 := L.fCF x4
      let x6 := L.fSub x5
      have hx3_trial (l' : Fin 4) (a : Fin L.s) :
          x3 ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by
            have hu : j.val * 4 + l'.val < L.fourM := by have := j.isLt; have := l'.isLt; dsimp [fourM]; omega
            have hmul : (j.val * 4 + l'.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
          decide ((if quarterBasis l' then Yj a else Xj a) = quarterSign l') := by
        have hs_pos : 0 < L.s := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
        have h2s_pos : 0 < L.twoS := by dsimp [twoS]; omega
        have hu : j.val * 4 + l'.val < L.fourM := by have := j.isLt; have := l'.isLt; dsimp [fourM]; omega
        have hmul : (j.val * 4 + l'.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
        rw [Nat.add_mul, Nat.one_mul] at hmul
        let bBool : Bool := quarterBasis l'
        let g0 : Fin L.inW := ⟨transcriptIndex L.s j.val bBool a.val, transcriptIndex_lt j bBool a⟩
        have hg0_div : g0.val / L.twoS = j.val := by
          dsimp [g0, transcriptIndex, twoS]
          have hrem : bBool.toNat * L.s + a.val < 2 * L.s := by cases bBool <;> simp <;> omega
          rw [Nat.add_assoc, Nat.mul_comm j.val _, Nat.mul_add_div h2s_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
        have hg0_rem : g0.val % L.twoS = bBool.toNat * L.s + a.val := by
          dsimp [g0, transcriptIndex, twoS]
          have hrem : bBool.toNat * L.s + a.val < 2 * L.s := by cases bBool <;> simp <;> omega
          rw [Nat.add_assoc, Nat.mul_comm j.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hg0_b : g0.val % L.twoS / L.s = bBool.toNat := by
          rw [hg0_rem, Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
        have hg0_a : g0.val % L.twoS % L.s = a.val := by
          rw [hg0_rem, Nat.mul_comm _ L.s, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
        have hdiv_u : ((j.val * 4 + l'.val) * L.s + a.val) / L.s = j.val * 4 + l'.val := by
          rw [Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
        have hmod_l : (j.val * 4 + l'.val) % 4 = l'.val := by
          rw [Nat.mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt l'.isLt]
        dsimp only [x3, fTX, maskFlipWord, trialMask]
        rw [ite_eq_left (by dsimp [cntBase, trialsLen]; omega),
          show L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val) - L.trialBase = (j.val * 4 + l'.val) * L.s + a.val by omega,
          hdiv_u, hmod_l]
        have hno_half (hi_other : ℕ) (hhi_le : hi_other ≤ 2)
            (hdisj : hi_other + 2 ≤ l'.val ∨ l'.val < hi_other) :
            ¬ ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi_other g.val = L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val) := by
          rintro ⟨g, _, heq⟩
          have hrem : g.val % L.twoS < L.twoS := Nat.mod_lt g.val h2s_pos
          have hb : g.val % L.twoS / L.s < 2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by dsimp [twoS] at hrem; omega)
          have ha' : g.val % L.twoS % L.s < L.s := Nat.mod_lt _ hs_pos
          have hsum : (g.val / L.twoS * 4 + (hi_other + g.val % L.twoS / L.s)) * L.s + g.val % L.twoS % L.s =
              (j.val * 4 + l'.val) * L.s + a.val := Nat.add_left_cancel heq
          have hd : g.val / L.twoS * 4 + (hi_other + g.val % L.twoS / L.s) = j.val * 4 + l'.val := by
            have h1 := congrArg (· / L.s) hsum
            rw [Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt ha', Nat.add_zero,
                Nat.mul_comm _ L.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero] at h1
            exact h1
          have h4 := congrArg (· % 4) hd
          rw [Nat.mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : hi_other + g.val % L.twoS / L.s < 4),
              Nat.mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt l'.isLt] at h4
          have hgb := hb
          generalize g.val % L.twoS / L.s = gb at h4 hgb
          omega
        have hx2_val : x2 ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by omega⟩ =
            if quarterBasis l' then Yj a else Xj a := by
          by_cases hl2 : l'.val < 2
          · have hno2 := hno_half 2 le_rfl (Or.inr hl2)
            have hbl : bBool.toNat = l'.val := by fin_cases l' <;> simp_all [bBool, quarterBasis]
            have hex1 : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn 0 g.val = L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val) :=
              ⟨g0, rfl, by dsimp only [copyTgtFn]; rw [hg0_div, hg0_b, hg0_a, hbl, Nat.zero_add]⟩
            have hch1 : hex1.choose = g0 := Fin.ext (L.hcopy_inj 0 (by omega) _ _ hex1.choose.isLt g0.isLt
              (hex1.choose_spec.2.trans (by dsimp only [copyTgtFn]; rw [hg0_div, hg0_b, hg0_a, hbl, Nat.zero_add])))
            change L.fCN 2 x1 ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by omega⟩ = _
            dsimp only [fCN]; rw [dite_eq_right hno2]
            change L.fCN 0 x ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by omega⟩ = _
            dsimp only [fCN]; rw [dite_eq_left hex1, hxc _ (by dsimp; omega), Bool.false_xor]
            have hv1 : hex1.choose.val = g0.val := congrArg Fin.val hch1
            have h1 : x ⟨hex1.choose.val, by have := hex1.choose.isLt; omega⟩ =
                x ⟨g0.val, by have := g0.isLt; omega⟩ := congrArg x (Fin.ext hv1)
            rw [h1]
            fin_cases l' <;> rfl
          · have hno1 := hno_half 0 (by omega) (Or.inl (by omega))
            have hbl : 2 + bBool.toNat = l'.val := by fin_cases l' <;> simp_all [bBool, quarterBasis]
            have hex2 : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn 2 g.val = L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val) :=
              ⟨g0, rfl, by dsimp only [copyTgtFn]; rw [hg0_div, hg0_b, hg0_a, hbl]⟩
            have hch2 : hex2.choose = g0 := Fin.ext (L.hcopy_inj 2 (by omega) _ _ hex2.choose.isLt g0.isLt
              (hex2.choose_spec.2.trans (by dsimp only [copyTgtFn]; rw [hg0_div, hg0_b, hg0_a, hbl])))
            change L.fCN 2 x1 ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by omega⟩ = _
            dsimp only [fCN]; rw [dite_eq_left hex2]
            have hx1_tgt : x1 ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by omega⟩ = false := by
              change L.fCN 0 x _ = false; dsimp only [fCN]; rw [dite_eq_right hno1]; exact hxc _ (by dsimp; omega)
            have hx1_src : x1 ⟨hex2.choose.val, by have := hex2.choose.isLt; omega⟩ =
                x ⟨hex2.choose.val, by have := hex2.choose.isLt; omega⟩ :=
              L.hfCN_out 0 (by omega) x _ (by have := hex2.choose.isLt; dsimp; omega)
            rw [hx1_tgt, Bool.false_xor, hx1_src]
            have hv2 : hex2.choose.val = g0.val := congrArg Fin.val hch2
            have h1 : x ⟨hex2.choose.val, by have := hex2.choose.isLt; omega⟩ =
                x ⟨g0.val, by have := g0.isLt; omega⟩ := congrArg x (Fin.ext hv2)
            rw [h1]
            fin_cases l' <;> rfl
        rw [hx2_val]
        fin_cases l' <;> cases Xj a <;> cases Yj a <;> decide
      have hx4_cnt (l' : Fin 4) (b : Fin L.K) :
          x4 ⟨L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val), by
            have hu : j.val * 4 + l'.val < L.fourM := by have := j.isLt; have := l'.isLt; dsimp [fourM]; omega
            have hmul : (j.val * 4 + l'.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K hu
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
          (quarterCounts Xj Yj l').testBit b.val := by
        have hK_pos : 0 < L.K := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
        have hu : j.val * 4 + l'.val < L.fourM := by have := j.isLt; have := l'.isLt; dsimp [fourM]; omega
        have hmul : (j.val * 4 + l'.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K hu
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [x4, fHW]
        rw [dite_eq_left (by dsimp [copyBase, cntLen]; omega)]
        have hx3_0 : x3 ⟨L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val), by omega⟩ = false := by
          dsimp only [x3, x2, x1]
          rw [L.hfTX_out _ _ (by dsimp; omega), L.hfCN_out 2 (by omega) _ _ (by dsimp; omega),
            L.hfCN_out 0 (by omega) _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hx3_0, Bool.false_xor]
        have hrel : L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val) - L.cntBase = (j.val * 4 + l'.val) * L.K + b.val := by omega
        have hdiv : ((j.val * 4 + l'.val) * L.K + b.val) / L.K = j.val * 4 + l'.val := by
          rw [Nat.mul_comm _ L.K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod : ((j.val * 4 + l'.val) * L.K + b.val) % L.K = b.val := by
          rw [Nat.mul_comm _ L.K, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hmod_full : (L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val) - L.cntBase) % L.K = b.val := by
          rw [hrel, hmod]
        rw [hmod_full]
        apply congrArg (fun k : ℕ => k.testBit b.val)
        rw [quarterCounts_sum_signed]
        unfold Exact.WeightProbe.weight
        apply Finset.sum_congr rfl; intro a _
        dsimp only
        have hfin_a : (⟨L.trialBase + ((L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val) - L.cntBase) / L.K * L.s + a.val), by
            rw [hrel, hdiv]; have hm : (j.val * 4 + l'.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ : Fin L.W_raw) =
            ⟨L.trialBase + ((j.val * 4 + l'.val) * L.s + a.val), by
              have hm : (j.val * 4 + l'.val + 1) * L.s ≤ L.fourM * L.s := Nat.mul_le_mul_right L.s hu
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ := Fin.ext (by dsimp; rw [hrel, hdiv])
        rw [hfin_a, hx3_trial l' a]
      have hx5_copy (l' : Fin 4) (b : Fin L.K) (slot : ℕ) (hslot : slot < 8) :
          x5 ⟨L.copyBase + (((j.val * 4 + l'.val) * L.K + b.val) * 8 + slot), by
            have := L.hcopy_slot_lt j.val l'.val b.val slot j.isLt l'.isLt b.isLt hslot; omega⟩ =
          (quarterCounts Xj Yj l').testBit b.val := by
        have hu : j.val * 4 + l'.val < L.fourM := by have := j.isLt; have := l'.isLt; dsimp [fourM]; omega
        have hmul : (j.val * 4 + l'.val + 1) * L.K ≤ L.fourM * L.K := Nat.mul_le_mul_right L.K hu
        rw [Nat.add_mul, Nat.one_mul] at hmul
        let c0 : Fin L.cntLen := ⟨(j.val * 4 + l'.val) * L.K + b.val, by dsimp [cntLen]; omega⟩
        have hex : ∃ c : Fin L.cntLen, L.copyBase + c.val * 8 ≤ L.copyBase + (c0.val * 8 + slot) ∧
            L.copyBase + (c0.val * 8 + slot) < L.copyBase + c.val * 8 + 8 := ⟨c0, by omega, by omega⟩
        have hch : hex.choose = c0 := Fin.ext (by have := hex.choose_spec; omega)
        dsimp only [x5, fCF]
        rw [dite_eq_left hex]
        have hx4_0 : x4 ⟨L.copyBase + (c0.val * 8 + slot), by
            have := L.hcopy_slot_lt j.val l'.val b.val slot j.isLt l'.isLt b.isLt hslot; omega⟩ = false := by
          dsimp only [x4, x3, x2, x1]
          rw [L.hfHW_out _ _ (by dsimp; omega), L.hfTX_out _ _ (by dsimp; omega),
            L.hfCN_out 2 (by omega) _ _ (by dsimp; omega), L.hfCN_out 0 (by omega) _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hx4_0, Bool.false_xor]
        have hfin_c : (⟨L.cntBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ : Fin L.W_raw) =
            ⟨L.cntBase + ((j.val * 4 + l'.val) * L.K + b.val), by omega⟩ := Fin.ext (by dsimp; rw [congrArg Fin.val hch])
        rw [hfin_c, hx4_cnt l' b]
      -- Compute word values of `x5` on the two subtractor operands for `p = (j * 4 + l) * 4 + k`!
      have hcnt_lt (l' : Fin 4) : quarterCounts Xj Yj l' < 2 ^ L.K := by
        have hle : quarterCounts Xj Yj l' ≤ L.s := by
          rw [quarterCounts_sum_signed]
          calc
            ∑ a : Fin L.s, (decide ((if quarterBasis l' then Yj a else Xj a) = quarterSign l')).toNat
                ≤ ∑ _a : Fin L.s, 1 := Finset.sum_le_sum fun a _ => Bool.toNat_le _
            _ = L.s := by simp
        exact Nat.lt_of_le_of_lt hle (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (L.s + 1)))
      have hcmp_at (k : Fin 4) :
          L.fPrep x ⟨L.cmpBase + (rel * 4 + k.val), by
            have := i.isLt; dsimp [dataW, fourM, sixteenM] at *; omega⟩ =
          decide (quarterCounts Xj Yj k + (if k < l then 1 else 0) ≤ quarterCounts Xj Yj l) := by
        let p0 : Fin L.sixteenM := ⟨rel * 4 + k.val, by have := i.isLt; dsimp [dataW, fourM, sixteenM] at *; omega⟩
        have hrel_eq : rel = j.val * 4 + l.val := by
          dsimp [j, l]; have := Nat.div_add_mod' rel 4; omega
        have hp_div : p0.val / 4 = rel := by dsimp [p0]; omega
        have hp_mod : p0.val % 4 = k.val := by dsimp [p0]; omega
        have hp_j : p0.val / 4 / 4 = j.val := by rw [hp_div]
        have hp_l : p0.val / 4 % 4 = l.val := by rw [hp_div]
        have hx5_zero (w : Fin L.W_raw) (hw : L.zeroPadBase ≤ w.val) : x5 w = false := by
          dsimp only [x5, x4, x3, x2, x1]
          rw [L.hfCF_out _ _ (by omega), L.hfHW_out _ _ (by omega), L.hfTX_out _ _ (by omega),
            L.hfCN_out 2 (by omega) _ _ (by omega), L.hfCN_out 0 (by omega) _ _ (by omega)]
          exact hxc w (by omega)
        have hwVal_from_bits (l' : Fin 4) (f : Fin L.K1 → Bool)
            (hlo : ∀ b : Fin L.K, f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ = (quarterCounts Xj Yj l').testBit b.val)
            (hhi : f ⟨L.K, Nat.lt_succ_self L.K⟩ = false) :
            wordVal f = quarterCounts Xj Yj l' := by
          have hsplit : wordVal f = wordVal (fun b : Fin L.K => f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) := by
            unfold wordVal; rw [Fin.sum_univ_castSucc]; simp [show f (Fin.last L.K) = false from hhi]
            exact Finset.sum_congr rfl fun _ _ => rfl
          rw [hsplit]
          unfold wordVal
          calc
            ∑ b : Fin L.K, (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).toNat * 2 ^ b.val
                = ∑ b : Fin L.K, 2 ^ b.val * ((quarterCounts Xj Yj l').testBit b.val).toNat :=
                  Finset.sum_congr rfl fun b _ => by rw [hlo b, Nat.mul_comm]
            _ = quarterCounts Xj Yj l' := Exact.CatalyticQFT.maskBinary_weight L.K _ (hcnt_lt l')
        have hx5_aW : wordVal (fun r : Fin L.K1 => x5 (L.eSub p0 ⟨r.val, by omega⟩)) =
            if k < l then quarterCounts Xj Yj k else quarterCounts Xj Yj l := by
          by_cases hkl : k < l
          · have hkl_v : k.val < l.val := hkl
            rw [ite_eq_left hkl]
            apply hwVal_from_bits k
            · intro b
              have he : L.eSub p0 ⟨b.val, by omega⟩ = ⟨L.copyBase + (((j.val * 4 + k.val) * L.K + b.val) * 8 + (4 + l.val)), by
                  have := L.hcopy_slot_lt j.val k.val b.val (4 + l.val) j.isLt k.isLt b.isLt (by omega); omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]; rw [ite_eq_left b.isLt, hp_mod, hp_l, hp_j, ite_eq_left hkl_v]
              rw [he, hx5_copy k b (4 + l.val) (by omega)]
            · have he : L.eSub p0 ⟨L.K, by omega⟩ = ⟨L.zeroPadBase + 2 * p0.val, by omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]; rw [ite_eq_right (by omega), ite_eq_left rfl]
              rw [he]; exact hx5_zero _ (by dsimp; omega)
          · have hkl_nv : ¬ (k.val < l.val) := hkl
            rw [ite_eq_right hkl]
            apply hwVal_from_bits l
            · intro b
              have he : L.eSub p0 ⟨b.val, by omega⟩ = ⟨L.copyBase + (((j.val * 4 + l.val) * L.K + b.val) * 8 + k.val), by
                  have := L.hcopy_slot_lt j.val l.val b.val k.val j.isLt l.isLt b.isLt (by omega); omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]; rw [ite_eq_left b.isLt, hp_mod, hp_l, hp_j, ite_eq_right hkl_nv]
              rw [he, hx5_copy l b k.val (by omega)]
            · have he : L.eSub p0 ⟨L.K, by omega⟩ = ⟨L.zeroPadBase + 2 * p0.val, by omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]; rw [ite_eq_right (by omega), ite_eq_left rfl]
              rw [he]; exact hx5_zero _ (by dsimp; omega)
        have hx5_bW : wordVal (fun r : Fin L.K1 => x5 (L.eSub p0 ⟨L.K1 + r.val, by omega⟩)) =
            if k < l then quarterCounts Xj Yj l else quarterCounts Xj Yj k := by
          by_cases hkl : k < l
          · have hkl_v : k.val < l.val := hkl
            rw [ite_eq_left hkl]
            apply hwVal_from_bits l
            · intro b
              have he : L.eSub p0 ⟨L.K1 + b.val, by omega⟩ = ⟨L.copyBase + (((j.val * 4 + l.val) * L.K + b.val) * 8 + k.val), by
                  have := L.hcopy_slot_lt j.val l.val b.val k.val j.isLt l.isLt b.isLt (by omega); omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                  hp_mod, hp_l, hp_j, ite_eq_left hkl_v, show L.K1 + b.val - L.K1 = b.val by omega]
              rw [he, hx5_copy l b k.val (by omega)]
            · have he : L.eSub p0 ⟨L.K1 + L.K, by omega⟩ = ⟨L.zeroPadBase + (2 * p0.val + 1), by omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
              rw [he]; exact hx5_zero _ (by dsimp; omega)
          · have hkl_nv : ¬ (k.val < l.val) := hkl
            rw [ite_eq_right hkl]
            apply hwVal_from_bits k
            · intro b
              have he : L.eSub p0 ⟨L.K1 + b.val, by omega⟩ = ⟨L.copyBase + (((j.val * 4 + k.val) * L.K + b.val) * 8 + (4 + l.val)), by
                  have := L.hcopy_slot_lt j.val k.val b.val (4 + l.val) j.isLt k.isLt b.isLt (by omega); omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                  hp_mod, hp_l, hp_j, ite_eq_right hkl_nv, show L.K1 + b.val - L.K1 = b.val by omega]
              rw [he, hx5_copy k b (4 + l.val) (by omega)]
            · have he : L.eSub p0 ⟨L.K1 + L.K, by omega⟩ = ⟨L.zeroPadBase + (2 * p0.val + 1), by omega⟩ := by
                apply Fin.ext; dsimp [eSub, subAddr]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
              rw [he]; exact hx5_zero _ (by dsimp; omega)
        change L.fCX x6 ⟨L.cmpBase + p0.val, by omega⟩ = _
        dsimp only [fCX, maskFlipWord, cmpMask]
        rw [ite_eq_left (by dsimp [hwScrBase]; omega),
          show L.cmpBase + p0.val - L.cmpBase = p0.val by omega, hp_mod, hp_l]
        dsimp only [x6, fSub]
        rw [dite_eq_left (by dsimp [hwScrBase]; omega), dite_eq_right (by omega),
          hx5_zero _ (by dsimp; omega), Bool.false_xor]
        have hpF_eq : (⟨L.cmpBase + p0.val - L.cmpBase, by have := p0.isLt; omega⟩ : Fin L.sixteenM) = p0 :=
          Fin.ext (by dsimp only; omega)
        simp_rw [hpF_eq, hx5_aW, hx5_bW]
        by_cases hkl : k < l
        · have hkl_v : k.val < l.val := hkl
          simp only [hkl, hkl_v, ↓reduceIte, not_true_eq_false, decide_false, Bool.xor_false]
          rw [zmod_sub_msb_eq_lt (hcnt_lt k) (hcnt_lt l)]
          exact decide_eq_decide.mpr (by omega)
        · have hkl_nv : ¬ (k.val < l.val) := hkl
          simp only [hkl, hkl_nv, ↓reduceIte, not_false_eq_true, decide_true, Bool.xor_true]
          rw [zmod_sub_msb_eq_lt (hcnt_lt l) (hcnt_lt k)]
          by_cases hle : quarterCounts Xj Yj k ≤ quarterCounts Xj Yj l
          · simp [hle, show ¬ (quarterCounts Xj Yj l < quarterCounts Xj Yj k) by omega]
          · simp [hle, show quarterCounts Xj Yj l < quarterCounts Xj Yj k by omega]
      -- Finish matching `quarterWinnersWord L.m L.s`!
      rw [quarterWinnersWord_ge L.m L.s _ i hi]
      have hfin_i : x (writePrefixLayout L.dataW L.W_raw L.fitsRaw (.inl i)) = x ⟨i.val, by omega⟩ :=
        congrArg x hfin
      change xor (x ⟨i.val, by omega⟩) _ = xor (x (writePrefixLayout L.dataW L.W_raw L.fitsRaw (.inl i))) _
      rw [hfin_i]
      apply congrArg (xor _)
      have hX_eq : (fun a : Fin L.s => ((x ∘ writePrefixLayout L.dataW L.W_raw L.fitsRaw) ∘ Sum.inl)
          ⟨transcriptIndex L.s j.val false a.val, (transcriptIndex_lt j false a).trans_le (Nat.le_add_right _ _)⟩) = Xj := by
        funext a; dsimp [Xj, Function.comp_apply]
        exact congrArg x (Fin.ext (writePrefixLayout_left_val L.dataW L.W_raw L.fitsRaw _))
      have hY_eq : (fun a : Fin L.s => ((x ∘ writePrefixLayout L.dataW L.W_raw L.fitsRaw) ∘ Sum.inl)
          ⟨transcriptIndex L.s j.val true a.val, (transcriptIndex_lt j true a).trans_le (Nat.le_add_right _ _)⟩) = Yj := by
        funext a; dsimp [Yj, Function.comp_apply]
        exact congrArg x (Fin.ext (writePrefixLayout_left_val L.dataW L.W_raw L.fitsRaw _))
      simp_rw [hcmp_at, decide_eq_true_eq]
      rw [hX_eq, hY_eq, decide_eq_decide, ← winningQuarter_iff]
    · change z ⟨i.val, by omega⟩ = _
      rw [hz_out _ (by dsimp; omega)]
      rw [quarterWinnersWord_lt L.m L.s _ i hi]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]


end QWLayout


theorem emitQuarterWinners_exact (mQ sQ : Query) (t : Input) {m s : ℕ}
    (hm : mQ.eval t 0 = m) (hs : sQ.eval t 0 = s) :
    ∃ (W : ℕ) (fits : m * (2 * s) + 4 * m ≤ W) (p : Program (Fin W)),
      read ((emitQuarterWinners mQ sQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitQuarterWinners mQ sQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m * (2 * s) + 4 * m)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ quarterWinnersWord m s) := by
  let m_Q := constQ mQ
  let s_Q := constQ sQ
  let K_Q := clog2SuccQ s_Q
  let K1_Q := addQ K_Q (smallQuery 1)
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  have hs' : s_Q.eval t 0 = s := by rw [constQ_eval, hs]
  let K := Nat.clog 2 (s + 1)
  let K1 := K + 1
  have hK' : K_Q.eval t 0 = K := by rw [clog2SuccQ_eval, hs']
  have hK1' : K1_Q.eval t 0 = K1 := by simp only [K1_Q, addQ_eval, smallQuery_eval, hK']; rfl
  obtain ⟨W_hw, fitsHW, pHW, hHW_read, hHW_dep, hHW_deg, hHW_act⟩ := emitHammingWeight_exact s_Q t hs'
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, hSub_deg, hSub_act⟩ := emitSubtractor_exact K1_Q t hK1'
  obtain ⟨W_conj, fitsConj, pConj, hConj_read, hConj_dep, hConj_deg, hConj_act⟩ :=
    emitConjunction_exact (smallQuery 4) t (smallQuery_eval 4 t 0)
  obtain ⟨clHW, hbytesHW, hclHW_ok⟩ := decodedWidthSource (emitHammingWeight s_Q) t pHW hHW_read
  have hWhw : (declaredCircuitWidth (emitHammingWeight s_Q)).eval t 0 = W_hw :=
    declaredCircuitWidth_coded _ t ⟨W_hw, clHW⟩ hbytesHW 0
  obtain ⟨clSub, hbytesSub, hclSub_ok⟩ := decodedWidthSource (emitSubtractor K1_Q) t pSub hSub_read
  have hWsub : (declaredCircuitWidth (emitSubtractor K1_Q)).eval t 0 = W_sub :=
    declaredCircuitWidth_coded _ t ⟨W_sub, clSub⟩ hbytesSub 0
  obtain ⟨clConj, hbytesConj, hclConj_ok⟩ := decodedWidthSource (emitConjunction (smallQuery 4)) t pConj hConj_read
  have hWconj : (declaredCircuitWidth (emitConjunction (smallQuery 4))).eval t 0 = W_conj :=
    declaredCircuitWidth_coded _ t ⟨W_conj, clConj⟩ hbytesConj 0
  let L : QWLayout := ⟨m, s, W_hw, W_sub, W_conj, fitsHW, fitsSub, fitsConj⟩
  have _hL := L.layout_arith
  -- Query mirrors matching `emitQuarterWinners`
  let twoS_Q := mulQ (smallQuery 2) s_Q
  let inW_Q := mulQ m_Q twoS_Q
  let fourM_Q := mulQ (smallQuery 4) m_Q
  let sixteenM_Q := mulQ (smallQuery 16) m_Q
  let dataW_Q := addQ inW_Q fourM_Q
  let hwScr_Q := subQ (constQ (declaredCircuitWidth (emitHammingWeight s_Q))) (addQ s_Q K_Q)
  let subScr_Q := subQ (constQ (declaredCircuitWidth (emitSubtractor K1_Q))) (mulQ (smallQuery 3) K1_Q)
  let conjScr_Q := subQ (constQ (declaredCircuitWidth (emitConjunction (smallQuery 4)))) (smallQuery 5)
  let trialsLen_Q := mulQ fourM_Q s_Q
  let cntLen_Q := mulQ fourM_Q K_Q
  let copyLen_Q := mulQ cntLen_Q (smallQuery 8)
  let zeroPadLen_Q := mulQ (smallQuery 2) sixteenM_Q
  let diffLowLen_Q := mulQ sixteenM_Q K_Q
  let cntBase_Q := addQ dataW_Q trialsLen_Q
  let copyBase_Q := addQ cntBase_Q cntLen_Q
  let zeroPadBase_Q := addQ copyBase_Q copyLen_Q
  let diffLowBase_Q := addQ zeroPadBase_Q zeroPadLen_Q
  let cmpBase_Q := addQ diffLowBase_Q diffLowLen_Q
  let hwScrBase_Q := addQ cmpBase_Q sixteenM_Q
  let subScrBase_Q := addQ hwScrBase_Q (mulQ fourM_Q hwScr_Q)
  let conjScrBase_Q := addQ subScrBase_Q (mulQ sixteenM_Q subScr_Q)
  let W_raw_Q := addQ conjScrBase_Q (mulQ fourM_Q conjScr_Q)
  have hQ_m (i : ℕ) : m_Q.eval t i = m := by rw [constQ_eval, hm]
  have hQ_s (i : ℕ) : s_Q.eval t i = s := by rw [constQ_eval, hs]
  have hQ_K (i : ℕ) : K_Q.eval t i = K := by rw [clog2SuccQ_eval, hs']
  have hQ_K1 (i : ℕ) : K1_Q.eval t i = K1 := by simp only [K1_Q, addQ_eval, smallQuery_eval, hQ_K]; rfl
  have hQ_2s (i : ℕ) : twoS_Q.eval t i = L.twoS := by simp only [twoS_Q, mulQ_eval, smallQuery_eval, hQ_s]; rfl
  have hQ_inW (i : ℕ) : inW_Q.eval t i = L.inW := by simp only [inW_Q, mulQ_eval, hQ_m, hQ_2s]; rfl
  have hQ_4m (i : ℕ) : fourM_Q.eval t i = L.fourM := by simp only [fourM_Q, mulQ_eval, smallQuery_eval, hQ_m]; rfl
  have hQ_16m (i : ℕ) : sixteenM_Q.eval t i = L.sixteenM := by simp only [sixteenM_Q, mulQ_eval, smallQuery_eval, hQ_m]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = L.dataW := by simp only [dataW_Q, addQ_eval, hQ_inW, hQ_4m]
  have hQ_hwScr (i : ℕ) : hwScr_Q.eval t i = L.hwScr := by
    simp only [hwScr_Q, subQ_eval, addQ_eval, constQ_eval, hWhw, hQ_s, hQ_K]; rfl
  have hQ_subScr (i : ℕ) : subScr_Q.eval t i = L.subScr := by
    simp only [subScr_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWsub, hQ_K1]; rfl
  have hQ_conjScr (i : ℕ) : conjScr_Q.eval t i = L.conjScr := by
    simp only [conjScr_Q, subQ_eval, constQ_eval, smallQuery_eval, hWconj]; rfl
  have hQ_trialsLen (i : ℕ) : trialsLen_Q.eval t i = L.trialsLen := by simp only [trialsLen_Q, mulQ_eval, hQ_4m, hQ_s]; rfl
  have hQ_cntLen (i : ℕ) : cntLen_Q.eval t i = L.cntLen := by simp only [cntLen_Q, mulQ_eval, hQ_4m, hQ_K]; rfl
  have hQ_copyLen (i : ℕ) : copyLen_Q.eval t i = L.copyLen := by
    simp only [copyLen_Q, mulQ_eval, smallQuery_eval, hQ_cntLen]
  have hQ_zeroPadLen (i : ℕ) : zeroPadLen_Q.eval t i = L.zeroPadLen := by
    simp only [zeroPadLen_Q, mulQ_eval, smallQuery_eval, hQ_16m]
  have hQ_diffLowLen (i : ℕ) : diffLowLen_Q.eval t i = L.diffLowLen := by
    simp only [diffLowLen_Q, mulQ_eval, hQ_16m, hQ_K]; rfl
  have hQ_cntBase (i : ℕ) : cntBase_Q.eval t i = L.cntBase := by
    simp only [cntBase_Q, addQ_eval, hQ_dataW, hQ_trialsLen]
  have hQ_copyBase (i : ℕ) : copyBase_Q.eval t i = L.copyBase := by
    simp only [copyBase_Q, addQ_eval, hQ_cntBase, hQ_cntLen]
  have hQ_zeroPadBase (i : ℕ) : zeroPadBase_Q.eval t i = L.zeroPadBase := by
    simp only [zeroPadBase_Q, addQ_eval, hQ_copyBase, hQ_copyLen]
  have hQ_diffLowBase (i : ℕ) : diffLowBase_Q.eval t i = L.diffLowBase := by
    simp only [diffLowBase_Q, addQ_eval, hQ_zeroPadBase, hQ_zeroPadLen]
  have hQ_cmpBase (i : ℕ) : cmpBase_Q.eval t i = L.cmpBase := by
    simp only [cmpBase_Q, addQ_eval, hQ_diffLowBase, hQ_diffLowLen]
  have hQ_hwScrBase (i : ℕ) : hwScrBase_Q.eval t i = L.hwScrBase := by
    simp only [hwScrBase_Q, addQ_eval, hQ_cmpBase, hQ_16m]
  have hQ_subScrBase (i : ℕ) : subScrBase_Q.eval t i = L.subScrBase := by
    simp only [subScrBase_Q, addQ_eval, mulQ_eval, hQ_hwScrBase, hQ_4m, hQ_hwScr]
  have hQ_conjScrBase (i : ℕ) : conjScrBase_Q.eval t i = L.conjScrBase := by
    simp only [conjScrBase_Q, addQ_eval, mulQ_eval, hQ_subScrBase, hQ_16m, hQ_subScr]
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = L.W_raw := by
    simp only [W_raw_Q, addQ_eval, mulQ_eval, hQ_conjScrBase, hQ_4m, hQ_conjScr]
  have hL_s : L.s = s := rfl
  have hL_K : L.K = K := rfl
  have hL_K1 : L.K1 = K1 := rfl
  -- Emit CNOT1 and CNOT2
  let copyTgtQ (hi : ℕ) (g : Query) : Query :=
    addQ dataW_Q (addQ (mulQ (addQ (mulQ (divQ g twoS_Q) (smallQuery 4))
      (addQ (smallQuery hi) (divQ (modQ g twoS_Q) s_Q))) s_Q) (modQ (modQ g twoS_Q) s_Q))
  let mkCNOT (hi : ℕ) :=
    emitCNOTClock W_raw_Q inW_Q id (copyTgtQ hi) (fun _ => smallQuery 1)
  have hCN (hi : ℕ) (hhi : hi ≤ 2) :
      ∃ pC : Program (Fin L.W_raw),
        read ((mkCNOT hi).output t).toList = some ⟨L.W_raw, pC⟩ ∧
        depth pC = 1 ∧
        ∀ ψ : Ket (Fin L.W_raw), run pC ψ = fun x =>
          ψ (fun q =>
            if h : ∃ g : Fin L.inW, true = true ∧ L.copyTgtFn hi g.val = q.val then
              xor (x q) (x ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
            else x q) := by
    obtain ⟨pC, hr, hd, _, ha⟩ := emitCNOTClock_action W_raw_Q inW_Q id (copyTgtQ hi) (fun _ => smallQuery 1) t
      id (L.copyTgtFn hi) (fun _ => true) (hQ_W 0) (hQ_inW 0)
      (fun _ _ _ => rfl)
      (fun gQ i _ => by
        simp only [copyTgtQ, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, smallQuery_eval,
          hQ_dataW, hQ_2s, hQ_s, QWLayout.copyTgtFn, QWLayout.trialBase, hL_s])
      (fun _ _ _ => smallQuery_eval 1 t _)
      (fun g hg => by dsimp; omega)
      (fun g hg => by have := L.hcopy_lt hi hhi g hg; omega)
      (fun g hg => by have := L.hcopy_lt hi hhi g hg; dsimp; omega)
      (fun g1 g2 h1 h2 hne =>
        ⟨hne,
         by have := L.hcopy_lt hi hhi g2 h2; dsimp; omega,
         by have := L.hcopy_lt hi hhi g1 h1; dsimp; omega,
         fun heq => hne (L.hcopy_inj hi hhi g1 g2 h1 h2 heq)⟩)
    exact ⟨pC, hr, hd, ha⟩
  obtain ⟨pCN1, hCN1_read, hCN1_dep, hCN1_act⟩ := hCN 0 (by omega)
  obtain ⟨pCN2, hCN2_read, hCN2_dep, hCN2_act⟩ := hCN 2 (by omega)
  -- Emit `trialX`
  let trialFlipActQ (g : Query) : Query :=
    chooseLtQ g dataW_Q (smallQuery 0)
      (chooseLtQ g cntBase_Q
        (chooseLtQ (modQ (divQ (subQ g dataW_Q) s_Q) (smallQuery 4)) (smallQuery 2)
          (smallQuery 0) (smallQuery 1))
        (smallQuery 0))
  obtain ⟨pTX, hTX_read, hTX_dep, hTX_deg, hTX_act⟩ := emitMaskX_read W_raw_Q trialFlipActQ t L.trialMask
    (hQ_W 0) (fun gQ i hlt => by
      simp only [trialFlipActQ, chooseLtQ_eval, modQ_eval, divQ_eval, subQ_eval, smallQuery_eval,
        hQ_dataW, hQ_cntBase, hQ_s, QWLayout.trialMask, QWLayout.trialBase, hL_s]
      by_cases h1 : gQ.eval t i < L.dataW
      · simp [h1, show ¬ (L.dataW ≤ gQ.eval t i ∧ gQ.eval t i < L.cntBase) by omega]
      · by_cases h2 : gQ.eval t i < L.cntBase
        · have hrange : L.dataW ≤ gQ.eval t i ∧ gQ.eval t i < L.cntBase := ⟨by omega, h2⟩
          simp only [h1, h2, hrange, ↓reduceIte, and_self]
          by_cases h3 : ((gQ.eval t i - L.dataW) / s) % 4 < 2
          · simp [h3, show ¬ (2 ≤ ((gQ.eval t i - L.dataW) / s) % 4) by omega]
          · simp [h3, show 2 ≤ ((gQ.eval t i - L.dataW) / s) % 4 by omega]
        · simp [h1, h2])
  let hwPortQ (u j : Query) : Query :=
    chooseLtQ j s_Q (addQ dataW_Q (addQ (mulQ u s_Q) j))
      (chooseLtQ j (addQ s_Q K_Q) (addQ cntBase_Q (addQ (mulQ u K_Q) (subQ j s_Q)))
        (addQ hwScrBase_Q (addQ (mulQ u hwScr_Q) (subQ j (addQ s_Q K_Q)))))
  obtain ⟨hRepHW_read, hRepHW_deg⟩ := replicateCircuit_read_of_read fourM_Q (emitHammingWeight s_Q) W_raw_Q
    hwPortQ t L.hwAddr pHW L.eHW L.heHW_disj hHW_read (hQ_4m 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [hwPortQ, chooseLtQ_eval, addQ_eval, mulQ_eval, subQ_eval,
        hQ_s, hQ_K, hQ_dataW, hQ_cntBase, hQ_hwScrBase, hQ_hwScr, QWLayout.hwAddr, QWLayout.trialBase,
        hL_s, hL_K])
    (fun _ _ => rfl)
  -- Emit `cntFan`
  obtain ⟨lCF, hCF_read, hCF_deg, hCF_act⟩ := emitRangeFanout_read W_raw_Q cntLen_Q
    (fun c => addQ cntBase_Q c) (fun c => addQ copyBase_Q (mulQ c (smallQuery 8))) (fun _ => smallQuery 8) t
    (fun c => L.cntBase + c) (fun c => L.copyBase + c * 8) (fun _ => 8)
    (hQ_W 0) (hQ_cntLen 0)
    (fun gQ i _ => by simp only [addQ_eval, hQ_cntBase])
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, smallQuery_eval, hQ_copyBase])
    (fun _ _ _ => smallQuery_eval 8 t _)
    (fun c hc => by omega)
    (fun c hc => by omega)
    (fun c hc => by omega)
    (fun c1 c2 h1 h2 hne => ⟨by omega, by omega, by omega, fun q hq => by omega⟩)
  let subPortQ (p j : Query) : Query :=
    let jl := divQ p (smallQuery 4)
    let k := modQ p (smallQuery 4)
    let jIdx := divQ jl (smallQuery 4)
    let l := modQ jl (smallQuery 4)
    let uL := addQ (mulQ jIdx (smallQuery 4)) l
    let uK := addQ (mulQ jIdx (smallQuery 4)) k
    let kLtL := lessQuery k l
    let twoK1 := mulQ (smallQuery 2) K1_Q
    let threeK1 := mulQ (smallQuery 3) K1_Q
    chooseLtQ j K_Q
      (chooseEqQ kLtL (smallQuery 0)
        (addQ copyBase_Q (addQ (mulQ (addQ (mulQ uL K_Q) j) (smallQuery 8)) k))
        (addQ copyBase_Q (addQ (mulQ (addQ (mulQ uK K_Q) j) (smallQuery 8)) (addQ (smallQuery 4) l))))
      (chooseEqQ j K_Q
        (addQ zeroPadBase_Q (mulQ (smallQuery 2) p))
        (chooseLtQ j (addQ K1_Q K_Q)
          (let b := subQ j K1_Q
           chooseEqQ kLtL (smallQuery 0)
             (addQ copyBase_Q (addQ (mulQ (addQ (mulQ uK K_Q) b) (smallQuery 8)) (addQ (smallQuery 4) l)))
             (addQ copyBase_Q (addQ (mulQ (addQ (mulQ uL K_Q) b) (smallQuery 8)) k)))
          (chooseEqQ j (addQ K1_Q K_Q)
            (addQ zeroPadBase_Q (addQ (mulQ (smallQuery 2) p) (smallQuery 1)))
            (chooseLtQ j (addQ twoK1 K_Q)
              (addQ diffLowBase_Q (addQ (mulQ p K_Q) (subQ j twoK1)))
              (chooseEqQ j (addQ twoK1 K_Q)
                (addQ cmpBase_Q p)
                (addQ subScrBase_Q (addQ (mulQ p subScr_Q) (subQ j threeK1))))))))
  obtain ⟨hRepSub_read, hRepSub_deg⟩ := replicateCircuit_read_of_read sixteenM_Q (emitSubtractor K1_Q) W_raw_Q
    subPortQ t L.subAddr pSub L.eSub L.heSub_disj hSub_read (hQ_16m 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [subPortQ, chooseLtQ_eval, chooseEqQ_eval, lessQuery_eval, addQ_eval, subQ_eval,
        mulQ_eval, divQ_eval, modQ_eval, smallQuery_eval, hQ_K, hQ_K1, hQ_copyBase, hQ_zeroPadBase,
        hQ_diffLowBase, hQ_cmpBase, hQ_subScrBase, hQ_subScr, QWLayout.subAddr, hL_K, hL_K1]
      by_cases hlt : sQ'.eval t i % 4 < sQ'.eval t i / 4 % 4
      · simp [hlt]
      · simp [hlt])
    (fun _ _ => rfl)
  -- Emit `cmpX`
  let cmpFlipActQ (g : Query) : Query :=
    chooseLtQ g cmpBase_Q (smallQuery 0)
      (chooseLtQ g hwScrBase_Q
        (let p := subQ g cmpBase_Q
         chooseLtQ (modQ p (smallQuery 4)) (modQ (divQ p (smallQuery 4)) (smallQuery 4))
           (smallQuery 0) (smallQuery 1))
        (smallQuery 0))
  obtain ⟨pCX, hCX_read, hCX_dep, hCX_deg, hCX_act⟩ := emitMaskX_read W_raw_Q cmpFlipActQ t L.cmpMask
    (hQ_W 0) (fun gQ i hlt => by
      simp only [cmpFlipActQ, chooseLtQ_eval, modQ_eval, divQ_eval, subQ_eval, smallQuery_eval,
        hQ_cmpBase, hQ_hwScrBase, QWLayout.cmpMask]
      by_cases h1 : gQ.eval t i < L.cmpBase
      · simp [h1, show ¬ (L.cmpBase ≤ gQ.eval t i ∧ gQ.eval t i < L.hwScrBase) by omega]
      · by_cases h2 : gQ.eval t i < L.hwScrBase
        · have hrange : L.cmpBase ≤ gQ.eval t i ∧ gQ.eval t i < L.hwScrBase := ⟨by omega, h2⟩
          simp only [h1, h2, hrange, ↓reduceIte, and_self]
          by_cases h3 : (gQ.eval t i - L.cmpBase) % 4 < (gQ.eval t i - L.cmpBase) / 4 % 4 <;> simp [h3]
        · simp [h1, h2])
  let conjPortQ (u j : Query) : Query :=
    chooseLtQ j (smallQuery 4) (addQ cmpBase_Q (addQ (mulQ u (smallQuery 4)) j))
      (chooseEqQ j (smallQuery 4) (addQ inW_Q u)
        (addQ conjScrBase_Q (addQ (mulQ u conjScr_Q) (subQ j (smallQuery 5)))))
  obtain ⟨hRepConj_read, hRepConj_deg⟩ := replicateCircuit_read_of_read fourM_Q
    (emitConjunction (smallQuery 4)) W_raw_Q conjPortQ t L.conjAddr pConj L.eConj L.heConj_disj
    hConj_read (hQ_4m 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [conjPortQ, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, mulQ_eval, subQ_eval,
        smallQuery_eval, hQ_cmpBase, hQ_inW, hQ_conjScrBase, hQ_conjScr, QWLayout.conjAddr])
    (fun _ _ => rfl)
  -- Assemble full raw circuit and compile with `MainUniform.compileStep`
  let pRepHW := repProgram L.eHW L.heHW_disj pHW
  let pRepSub := repProgram L.eSub L.heSub_disj pSub
  let pRepConj := repProgram L.eConj L.heConj_disj pConj
  let pPrep := pCN1 ++ (pCN2 ++ (pTX ++ (pRepHW ++ ([lCF] ++ (pRepSub ++ pCX)))))
  let pUnprep := pCX ++ (pRepSub ++ ([lCF] ++ (pRepHW ++ (pTX ++ (pCN2 ++ pCN1)))))
  let pRaw := pPrep ++ (pRepConj ++ pUnprep)
  have hPrep_read :
      read ((serialGen (mkCNOT 0) (serialGen (mkCNOT 2) (serialGen (emitMaskX W_raw_Q trialFlipActQ)
        (serialGen (replicateCircuit fourM_Q (emitHammingWeight s_Q) W_raw_Q hwPortQ)
          (serialGen (emitRangeFanout W_raw_Q cntLen_Q (fun c => addQ cntBase_Q c)
              (fun c => addQ copyBase_Q (mulQ c (smallQuery 8))) (fun _ => smallQuery 8))
            (serialGen (replicateCircuit sixteenM_Q (emitSubtractor K1_Q) W_raw_Q subPortQ)
              (emitMaskX W_raw_Q cmpFlipActQ))))))).output t).toList = some ⟨L.W_raw, pPrep⟩ :=
    serialGen_read _ _ t L.W_raw _ _ hCN1_read
      (serialGen_read _ _ t L.W_raw _ _ hCN2_read
        (serialGen_read _ _ t L.W_raw _ _ hTX_read
          (serialGen_read _ _ t L.W_raw _ _ hRepHW_read
            (serialGen_read _ _ t L.W_raw _ _ hCF_read
              (serialGen_read _ _ t L.W_raw _ _ hRepSub_read hCX_read)))))
  have hUnprep_read :
      read ((serialGen (emitMaskX W_raw_Q cmpFlipActQ)
        (serialGen (replicateCircuit sixteenM_Q (emitSubtractor K1_Q) W_raw_Q subPortQ)
          (serialGen (emitRangeFanout W_raw_Q cntLen_Q (fun c => addQ cntBase_Q c)
              (fun c => addQ copyBase_Q (mulQ c (smallQuery 8))) (fun _ => smallQuery 8))
            (serialGen (replicateCircuit fourM_Q (emitHammingWeight s_Q) W_raw_Q hwPortQ)
              (serialGen (emitMaskX W_raw_Q trialFlipActQ)
                (serialGen (mkCNOT 2) (mkCNOT 0))))))).output t).toList = some ⟨L.W_raw, pUnprep⟩ :=
    serialGen_read _ _ t L.W_raw _ _ hCX_read
      (serialGen_read _ _ t L.W_raw _ _ hRepSub_read
        (serialGen_read _ _ t L.W_raw _ _ hCF_read
          (serialGen_read _ _ t L.W_raw _ _ hRepHW_read
            (serialGen_read _ _ t L.W_raw _ _ hTX_read
              (serialGen_read _ _ t L.W_raw _ _ hCN2_read hCN1_read)))))
  have hRaw_read : read ((serialGen _ (serialGen _ _)).output t).toList = some ⟨L.W_raw, pRaw⟩ :=
    serialGen_read _ _ t L.W_raw _ _ hPrep_read (serialGen_read _ _ t L.W_raw _ _ hRepConj_read hUnprep_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : pRepHW.length = pHW.length := repProgram_depth L.eHW L.heHW_disj pHW
    have d2 : pRepSub.length = pSub.length := repProgram_depth L.eSub L.heSub_disj pSub
    have d3 : pRepConj.length = pConj.length := repProgram_depth L.eConj L.heConj_disj pConj
    have hsum : depth pRaw = 2 * (depth pHW + depth pSub + 11) + depth pConj := by
      simp only [pRaw, pPrep, pUnprep, depth, List.length_append, List.length_singleton,
        show pCN1.length = 1 from hCN1_dep, show pCN2.length = 1 from hCN2_dep,
        show pTX.length = 4 from hTX_dep, show pCX.length = 4 from hCX_dep, d1, d2, d3]
      ring
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hq_deg, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitQuarterWinners mQ sQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitQuarterWinners, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, L.fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitQuarterWinners mQ sQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans L.fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix L.fitsRaw φ) = cleanPrefix L.fitsRaw (φ ∘ quarterWinnersWord m s) by
    rw [hRaw_act, cleanPrefix_trans]
  have hrun_repHW := L.hrun_repHW pHW hHW_act
  have hrun_repSub := L.hrun_repSub pSub hSub_act
  have hrun_repConj := L.hrun_repConj pConj hConj_act

  have hrun_prep (ξ : Ket (Fin L.W_raw))
      (hcl : ∀ y : Fin L.W_raw → Bool, (∃ q : Fin L.W_raw, L.hwScrBase ≤ q.val ∧ y q = true) → ξ y = 0) :
      run pPrep ξ = ξ ∘ L.fUnprep := by
    have h1 : run pCN1 ξ = ξ ∘ L.fCN 0 := hCN1_act ξ
    have h2 : run pCN2 (ξ ∘ L.fCN 0) = (ξ ∘ L.fCN 0) ∘ L.fCN 2 := hCN2_act _
    have h3 : run pTX ((ξ ∘ L.fCN 0) ∘ L.fCN 2) = ((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX := hTX_act _
    have h4 : run pRepHW (((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) = (((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW := by
      apply hrun_repHW; intro y ⟨u, j, hj, hyt⟩
      apply hcl _ ⟨L.eHW u j, ?_, ?_⟩
      · dsimp [QWLayout.eHW, QWLayout.hwAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · have hge : L.hwScrBase ≤ (L.eHW u j).val := by
          dsimp [QWLayout.eHW, QWLayout.hwAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [L.hfCN_out 0 (by omega) _ _ (by omega), L.hfCN_out 2 (by omega) _ _ (by omega),
          L.hfTX_out _ _ (by omega), hyt]
    have h5 : run [lCF] ((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) =
        ((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) ∘ L.fCF := hCF_act _
    have h6 : run pRepSub (((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) ∘ L.fCF) =
        (((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) ∘ L.fCF) ∘ L.fSub := by
      apply hrun_repSub; intro y ⟨p, j, hj, hyt⟩
      apply hcl _ ⟨L.eSub p j, ?_, ?_⟩
      · dsimp [QWLayout.eSub, QWLayout.subAddr]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · have hge : L.hwScrBase ≤ (L.eSub p j).val := by
          dsimp [QWLayout.eSub, QWLayout.subAddr]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [L.hfCN_out 0 (by omega) _ _ (by omega), L.hfCN_out 2 (by omega) _ _ (by omega),
          L.hfTX_out _ _ (by omega), L.hfHW_out _ _ (by omega), L.hfCF_out _ _ (by omega), hyt]
    have h7 : run pCX ((((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) ∘ L.fCF) ∘ L.fSub) =
        ((((((ξ ∘ L.fCN 0) ∘ L.fCN 2) ∘ L.fTX) ∘ L.fHW) ∘ L.fCF) ∘ L.fSub) ∘ L.fCX := hCX_act _
    simp only [pPrep, run_append]; rw [h1, h2, h3, h4, h5, h6, h7]; rfl
  have hrun_unprep (ξ : Ket (Fin L.W_raw))
      (hcl : ∀ y : Fin L.W_raw → Bool, (∃ q : Fin L.W_raw, L.hwScrBase ≤ q.val ∧ y q = true) → ξ y = 0) :
      run pUnprep ξ = ξ ∘ L.fPrep := by
    have h1 : run pCX ξ = ξ ∘ L.fCX := hCX_act ξ
    have h2 : run pRepSub (ξ ∘ L.fCX) = (ξ ∘ L.fCX) ∘ L.fSub := by
      apply hrun_repSub; intro y ⟨p, j, hj, hyt⟩
      have hge : L.hwScrBase ≤ (L.eSub p j).val := by
        dsimp [QWLayout.eSub, QWLayout.subAddr]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl _ ⟨L.eSub p j, hge, by rw [L.hfCX_out _ _ (by omega), hyt]⟩
    have h3 : run [lCF] ((ξ ∘ L.fCX) ∘ L.fSub) = ((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF := hCF_act _
    have h4 : run pRepHW (((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) = (((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW := by
      apply hrun_repHW; intro y ⟨u, j, hj, hyt⟩
      have hge : L.hwScrBase ≤ (L.eHW u j).val := by
        dsimp [QWLayout.eHW, QWLayout.hwAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl _ ⟨L.eHW u j, hge, by
        rw [L.hfCX_out _ _ (by omega), L.hfSub_out _ _ (by omega), L.hfCF_out _ _ (by omega), hyt]⟩
    have h5 : run pTX ((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) = ((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) ∘ L.fTX := hTX_act _
    have h6 : run pCN2 (((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) ∘ L.fTX) =
        (((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) ∘ L.fTX) ∘ L.fCN 2 := hCN2_act _
    have h7 : run pCN1 ((((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) ∘ L.fTX) ∘ L.fCN 2) =
        ((((((ξ ∘ L.fCX) ∘ L.fSub) ∘ L.fCF) ∘ L.fHW) ∘ L.fTX) ∘ L.fCN 2) ∘ L.fCN 0 := hCN1_act _
    simp only [pUnprep, run_append]; rw [h1, h2, h3, h4, h5, h6, h7]; rfl
  have hcl0 : ∀ y : Fin L.W_raw → Bool, (∃ q : Fin L.W_raw, L.hwScrBase ≤ q.val ∧ y q = true) →
      cleanPrefix L.fitsRaw φ y = 0 := by
    intro y ⟨q, hq, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    rw [ite_eq_right (fun h => by have := h q (by omega); rw [hyt] at this; cases this)]
  have hrun_all : run pRaw (cleanPrefix L.fitsRaw φ) = ((cleanPrefix L.fitsRaw φ ∘ L.fUnprep) ∘ L.fConj) ∘ L.fPrep := by
    simp only [pRaw, run_append]
    rw [hrun_prep _ hcl0]
    have hconj_run : run pRepConj (cleanPrefix L.fitsRaw φ ∘ L.fUnprep) = (cleanPrefix L.fitsRaw φ ∘ L.fUnprep) ∘ L.fConj := by
      apply hrun_repConj; intro y ⟨u, j, hj, hyt⟩
      have hge : L.hwScrBase ≤ (L.eConj u j).val := by
        dsimp [QWLayout.eConj, QWLayout.conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl0 _ ⟨L.eConj u j, hge, ?_⟩
      have hun_out : L.fUnprep y (L.eConj u j) = y (L.eConj u j) := by
        dsimp only [QWLayout.fUnprep]
        rw [L.hfCN_out 0 (by omega) _ _ (by omega), L.hfCN_out 2 (by omega) _ _ (by omega),
          L.hfTX_out _ _ (by omega), L.hfHW_out _ _ (by omega), L.hfCF_out _ _ (by omega),
          L.hfSub_out _ _ (by omega), L.hfCX_out _ _ (by omega)]
      rw [hun_out, hyt]
    rw [hconj_run]
    apply hrun_unprep; intro y ⟨q, hq, hyt⟩
    apply hcl0 _ ⟨q, hq, ?_⟩
    have hun_out : L.fUnprep (L.fConj y) q = L.fConj y q := by
      dsimp only [QWLayout.fUnprep]
      rw [L.hfCN_out 0 (by omega) _ _ (by omega), L.hfCN_out 2 (by omega) _ _ (by omega),
        L.hfTX_out _ _ (by omega), L.hfHW_out _ _ (by omega), L.hfCF_out _ _ (by omega),
        L.hfSub_out _ _ (by omega), L.hfCX_out _ _ (by omega)]
    rw [hun_out, L.hfConj_out y q (by omega), hyt]
  rw [hrun_all]
  exact L.pointwise_exact φ

end DepthReduction.Uniform.CatalyticQFTUniform
