module

public import DepthReduction.Uniform.ArithmeticUniformWeightProbe
public import DepthReduction.Uniform.ShorCountDecodeEmit

/-! # Fixed-Depth Online Base-`B` Radix Sum Tree & Coset-Bank Completion

Builds the self-contained online catalytic arithmetic tower parameterized by child
transducers `(add2b, zt2b, addK)` and a fixed integer tree height `R_FIXED : ℕ`:

1. `clog2Q` and `emitCountDecode` (5 clocks): canonical clean-prefix one-hot flag decoder
   wrapping `ShorCountDecode.emitDecode`.
2. `catalyticInputKet`, `placed_catalytic_perm`, `run_repProgram_catalytic_perm`:
   reusable catalytic parallel-replication lemmas preserving supplied `cosetBankKet` copies.
3. `emitRadixColumnOnline`: given `B = 2^b` `b`-bit digits and `B^2` supplied copies of
   `cosetBankKet (B^2 - 1)`, XORs their `2*b`-bit sum into the output register in
   `16 * depth(add2b) + 2 * depth(zt2b) + 227` clocks, restoring all banks and scratch.
4. `emitRadixNodeOnline R_FIXED`: given `B` `K`-bit numbers (`K ≤ R_FIXED * b`) and
   `R_FIXED * B^2` supplied copies of `cosetBankKet (B^2 - 1)`, XORs their `K`-bit modular
   sum into the output in `32 * depth(add2b) + 4 * depth(zt2b) + depth(addK) + 454` clocks
   (independent of `R_FIXED`!).
5. `emitSumTreeOnline R_FIXED`: sums `u ≤ B ^ R_FIXED` `K`-bit numbers mod `2^K` in
   `2 * R_FIXED * (32 * depth(add2b) + 4 * depth(zt2b) + depth(addK) + 454) + 1` clocks
   using `B ^ (R_FIXED - 1) * (R_FIXED * B^2)` supplied copies of `cosetBankKet (B^2 - 1)`.
6. `emitCosetBankOnline R_FIXED`: prepares `cosetBankKet u` on `[0, cosetBankWidth u)`
   using `K * B ^ (R_FIXED - 1) * (R_FIXED * B^2)` supplied copies of `cosetBankKet (B^2 - 1)`
   in fixed depth depending only on `R_FIXED` and `depth(add2b), depth(zt2b), depth(addK)`.
-/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode
open NativeBank (basis)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize (smallQuery smallQuery_eval)
open SerializedCircuitRoute (routeCircuit)
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans declaredCircuitWidth declaredCircuitWidth_coded
  decodedWidthSource writePrefixLayout writePrefixClean_iff writePrefixLayout_left_val)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: `clog2Q` and canonical clean-prefix `emitCountDecode` -/

/-- Exact `Nat.clog 2 (q.eval t i)` for all natural numbers (including `0`, where `Nat.clog 2 0 = 0`). -/
def clog2Q (q : Query) : Query :=
  chooseEqQ (constQ q) (smallQuery 0) (smallQuery 0) (clog2SuccQ (subQ (constQ q) (smallQuery 1)))

theorem clog2Q_eval (q : Query) (t : Input) (i : ℕ) :
    (clog2Q q).eval t i = Nat.clog 2 (q.eval t 0) := by
  simp only [clog2Q, chooseEqQ_eval, smallQuery_eval, clog2SuccQ_eval, subQ_eval, constQ_eval]
  by_cases h : q.eval t 0 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

/-- Total wire width of `emitCountDecode r`: `r` flags + `Nat.clog 2 r` output + `r * Nat.clog 2 r` scratch. -/
def countDecodeWidth (r : ℕ) : ℕ :=
  r + Nat.clog 2 r + r * Nat.clog 2 r

/-- Logical XOR action of `emitCountDecode r` on `Fin (r + Nat.clog 2 r)`. -/
def countDecodeWord (r : ℕ) (x : Fin (r + Nat.clog 2 r) → Bool) : Fin (r + Nat.clog 2 r) → Bool :=
  fun q =>
    if h : r ≤ q.val then
      xor (x q) (ShorCountDecode.column (fun i : Fin r => x ⟨i.val, by omega⟩) (⟨q.val - r, by omega⟩ : Fin (Nat.clog 2 r)))
    else x q

/-- Transducer producing `ShorCountDecode.decodeTape (rQ.eval t 0)`. -/
@[no_expose] def decodeTapeTransducer (rQ : Query) : Transducer :=
  (emitUnary (smallQuery 0)).append ((emitUnary (constQ rQ)).append (emitUnary (clog2Q (constQ rQ))))

theorem decodeTapeTransducer_output (rQ : Query) (t : Input) {r : ℕ} (hr : rQ.eval t 0 = r) :
    (decodeTapeTransducer rQ).output t = ShorCountDecode.decodeTape r := by
  simp only [decodeTapeTransducer, Transducer.append_output, emitUnary_output,
    smallQuery_eval, constQ_eval, clog2Q_eval, hr, Input.append_ofList]
  rfl

/-- Canonical 5-clock clean-prefix one-hot flag decoder:
wires `[0, r)` = flags, `[r, r + c)` = binary XOR targets, `[r + c, r + c + r * c)` = clean scratch. -/
@[no_expose] def emitCountDecode (rQ : Query) : Transducer :=
  let r := constQ rQ
  let c := clog2Q r
  let rc := mulQ r c
  let W := addQ (addQ r c) rc
  let perm (j : Query) : Query :=
    chooseLtQ j r j
      (chooseLtQ j (addQ r rc) (addQ (addQ r c) (subQ j r)) (addQ r (subQ j (addQ r rc))))
  routeCircuit (ShorCountDecode.emitDecode.comp (decodeTapeTransducer rQ)) W (clampWireQ W perm)

theorem emitCountDecode_read (rQ : Query) (t : Input) {r : ℕ} (hr : rQ.eval t 0 = r) :
    let c := Nat.clog 2 r
    let W := countDecodeWidth r
    let fits : r + c ≤ W := by dsimp [W, countDecodeWidth]; omega
    ∃ p : Program (Fin W),
      read ((emitCountDecode rQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 5 ∧
      ∀ φ : Ket (Fin (r + c)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ countDecodeWord r) := by
  intro c W fits
  let r_Q := constQ rQ
  let c_Q := clog2Q r_Q
  let rc_Q := mulQ r_Q c_Q
  let W_Q := addQ (addQ r_Q c_Q) rc_Q
  let permQ (j : Query) : Query :=
    chooseLtQ j r_Q j
      (chooseLtQ j (addQ r_Q rc_Q) (addQ (addQ r_Q c_Q) (subQ j r_Q)) (addQ r_Q (subQ j (addQ r_Q rc_Q))))
  have hDec_read : read ((ShorCountDecode.emitDecode.comp (decodeTapeTransducer rQ)).output t).toList =
      some ⟨r + r * c + c, ShorCountDecode.program r c⟩ := by
    rw [Transducer.comp_output, decodeTapeTransducer_output rQ t hr]
    exact ShorCountDecode.emitDecode_read r
  let rawAddr (j : ℕ) : ℕ :=
    if j < r then j
    else if j < r + r * c then r + c + (j - r)
    else r + (j - (r + r * c))
  have hraw_lt (j : Fin (r + r * c + c)) : rawAddr j.val < W := by
    have hj_lt : j.val < r + r * c + c := j.isLt
    dsimp only [rawAddr, W, countDecodeWidth, c] at hj_lt ⊢
    by_cases h1 : j.val < r <;> by_cases h2 : j.val < r + r * Nat.clog 2 r <;>
      simp only [h1, h2, ite_true, ite_false] <;> omega
  let e : Fin (r + r * c + c) ≃ Fin W :=
    { toFun := fun j => ⟨rawAddr j.val, hraw_lt j⟩
      invFun := fun q =>
        if h1 : q.val < r then ⟨q.val, by omega⟩
        else if h2 : q.val < r + c then ⟨r + r * c + (q.val - r), by omega⟩
        else ⟨r + (q.val - (r + c)), by have hq_lt : q.val < r + c + r * c := q.isLt; omega⟩
      left_inv := fun j => by
        apply Fin.ext
        unfold rawAddr
        by_cases h1 : j.val < r
        · simp [h1]
        · by_cases h2 : j.val < r + r * c
          · simp only [h1, h2, ite_false, ite_true]
            rw [dite_eq_right (by omega : ¬ r + c + (j.val - r) < r),
                dite_eq_right (by omega : ¬ r + c + (j.val - r) < r + c)]
            dsimp; omega
          · simp only [h1, h2, ite_false]
            rw [dite_eq_right (by omega : ¬ r + (j.val - (r + r * c)) < r),
                dite_eq_left (by omega : r + (j.val - (r + r * c)) < r + c)]
            dsimp; omega
      right_inv := fun q => by
        apply Fin.ext
        unfold rawAddr
        dsimp only
        by_cases h1 : q.val < r
        · simp [h1]
        · by_cases h2 : q.val < r + c
          · rw [dite_eq_right h1, dite_eq_left h2]
            dsimp only
            rw [ite_eq_right (by omega : ¬ r + r * c + (q.val - r) < r),
                ite_eq_right (by omega : ¬ r + r * c + (q.val - r) < r + r * c)]
            omega
          · rw [dite_eq_right h1, dite_eq_right h2]
            dsimp only
            have hq_lt : q.val < r + c + r * c := q.isLt
            rw [ite_eq_right (by omega : ¬ r + (q.val - (r + c)) < r),
                ite_eq_left (by omega : r + (q.val - (r + c)) < r + r * c)]
            omega }
  let clampedRaw (j : ℕ) : ℕ := if rawAddr j < W then rawAddr j else 0
  obtain ⟨hRead, _⟩ := routeCircuit_read_of_read
    (ShorCountDecode.emitDecode.comp (decodeTapeTransducer rQ)) W_Q (clampWireQ W_Q permQ) t clampedRaw
    (ShorCountDecode.program r c) e.toEmbedding hDec_read
    (fun i => by simp [W_Q, rc_Q, c_Q, r_Q, addQ_eval, mulQ_eval, clog2Q_eval, constQ_eval, hr, W, countDecodeWidth])
    (fun q i => by
      simp [clampWireQ, permQ, W_Q, rc_Q, c_Q, r_Q, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, clog2Q_eval,
        constQ_eval, smallQuery_eval, hr, clampedRaw, rawAddr, W, countDecodeWidth, c])
    (fun j => by dsimp [clampedRaw, e]; rw [ite_eq_left (hraw_lt j)])
    (fun j => by dsimp [clampedRaw]; split_ifs <;> omega)
  refine ⟨(ShorCountDecode.program r c).map (Layer.rename e.toEmbedding), hRead, ?_, fun φ => ?_⟩
  · change ((ShorCountDecode.program r c).map (Layer.rename e.toEmbedding)).length = 5
    rw [List.length_map]
    exact ShorCountDecode.program_depth r c
  · let ψL : Ket (ShorCountDecode.Logical r c) := fun u => φ (u ∘ finSumFinEquiv.symm)
    have hclean_eq (ξ : Ket (Fin (r + c))) :
        cleanPrefix fits ξ =
          relabel e (relabel (ShorParityEmit.layout r r c)
            (ShorCountDecode.cleanFlags (fun u => ξ (u ∘ finSumFinEquiv.symm)))) := by
      funext x
      simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, ShorCountDecode.cleanFlags_coord]
      have hsc_iff :
          (∀ j : Fin (W - (r + c)), x (writePrefixLayout (r + c) W fits (.inr j)) = false) ↔
          (∀ i : Fin (r * c), x (e (ShorParityEmit.layout r r c (.inr (.inr i)))) = false) := by
        rw [writePrefixClean_iff]
        constructor
        · intro h i
          have hval : (e (ShorParityEmit.layout r r c (.inr (.inr i)))).val = r + c + i.val := by
            change rawAddr (ShorParityEmit.layout r r c (.inr (.inr i))).val = r + c + i.val
            rw [ShorParityEmit.layout_occurrence]
            unfold rawAddr
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            omega
          exact h _ (by omega)
        · intro h q hq
          have hi : q.val - (r + c) < r * c := by have hq_lt : q.val < r + c + r * c := q.isLt; omega
          have hq_eq : q = e (ShorParityEmit.layout r r c (.inr (.inr ⟨q.val - (r + c), hi⟩))) := by
            apply Fin.ext
            change q.val = rawAddr (ShorParityEmit.layout r r c (.inr (.inr ⟨q.val - (r + c), hi⟩))).val
            rw [ShorParityEmit.layout_occurrence]
            unfold rawAddr
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            dsimp; omega
          rw [hq_eq]
          exact h ⟨q.val - (r + c), hi⟩
      by_cases hc : ∀ j : Fin (W - (r + c)), x (writePrefixLayout (r + c) W fits (.inr j)) = false
      · rw [ite_eq_left hc, ite_eq_left (hsc_iff.mp hc)]
        apply congrArg ξ
        funext q
        dsimp only [Function.comp_apply]
        have hq_l : writePrefixLayout (r + c) W fits (.inl q) = ⟨q.val, q.isLt.trans_le fits⟩ :=
          Fin.ext (writePrefixLayout_left_val (r + c) W fits q)
        rw [hq_l]
        by_cases hqr : q.val < r
        · have hsym : finSumFinEquiv.symm q = Sum.inl ⟨q.val, hqr⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
          simp only [Function.comp_apply, hsym, Sum.elim_inl]
          apply congrArg x; apply Fin.ext
          change q.val = rawAddr (ShorParityEmit.layout r r c (.inl ⟨q.val, hqr⟩)).val
          rw [ShorParityEmit.layout_spectator]
          simp [rawAddr, hqr]
        · have hqc : q.val - r < c := by omega
          have hsym : finSumFinEquiv.symm q = Sum.inr ⟨q.val - r, hqc⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
            apply Fin.ext; simp [finSumFinEquiv]; omega
          simp only [Function.comp_apply, hsym, Sum.elim_inr]
          apply congrArg x; apply Fin.ext
          change q.val = rawAddr (ShorParityEmit.layout r r c (.inr (.inl ⟨q.val - r, hqc⟩))).val
          have htgt : (ShorParityEmit.layout r r c (.inr (.inl ⟨q.val - r, hqc⟩))).val = r + r * c + (q.val - r) := rfl
          rw [htgt]
          unfold rawAddr
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          omega
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hsc_iff.mpr h))]
    rw [hclean_eq φ, hclean_eq (φ ∘ countDecodeWord r)]
    have hren : run ((ShorCountDecode.program r c).map (Layer.rename e.toEmbedding))
        (relabel e (relabel (ShorParityEmit.layout r r c) (ShorCountDecode.cleanFlags ψL))) =
        relabel e (run (ShorCountDecode.program r c)
          (relabel (ShorParityEmit.layout r r c) (ShorCountDecode.cleanFlags ψL))) :=
      rename_run e (ShorCountDecode.program r c) _
    rw [hren, ShorCountDecode.program_clean r c ψL]
    apply congrArg (relabel e)
    apply congrArg (relabel (ShorParityEmit.layout r r c))
    apply congrArg ShorCountDecode.cleanFlags
    funext u
    simp only [ψL, Function.comp_apply, ShorCountDecode.writeDigits]
    apply congrArg φ
    funext q
    by_cases hqr : q.val < r
    · have hsym : finSumFinEquiv.symm q = Sum.inl ⟨q.val, hqr⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      simp only [countDecodeWord, show ¬ (r ≤ q.val) by omega, ↓reduceDIte, Function.comp_apply,
        hsym, Sum.elim_inl]
    · have hqc : q.val - r < c := by omega
      have hsym : finSumFinEquiv.symm q = Sum.inr ⟨q.val - r, hqc⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [finSumFinEquiv]; omega
      simp only [countDecodeWord, show r ≤ q.val by omega, ↓reduceDIte, Function.comp_apply,
        hsym, Sum.elim_inr]
      apply congrArg (xor (u (Sum.inr ⟨q.val - r, hqc⟩)))
      apply congrArg (fun f => ShorCountDecode.column f ⟨q.val - r, hqc⟩)
      funext i
      have hfi : finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin c) = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [← hfi, Equiv.symm_apply_apply]; rfl

/-! ## Section 2: General Catalytic Input Ket & Parallel Replication Lemmas -/

/-- Uniform catalytic input state on `Fin W` (`dataW + S * cosetBankWidth u_c ≤ W`):
logical ket `ψ : Ket (Fin dataW)` on `[0, dataW)`, `S` independent copies of `cosetBankKet u_c`
on `[dataW, dataW + S * cosetBankWidth u_c)`, and `|0⟩` on all scratch wires `≥ dataW + S * cosetBankWidth u_c`. -/
noncomputable def catalyticInputKet (u_c S dataW W : ℕ)
    (hfit : dataW + S * cosetBankWidth u_c ≤ W) (ψ : Ket (Fin dataW)) : Ket (Fin W) :=
  fun x =>
    if ∀ q : Fin W, dataW + S * cosetBankWidth u_c ≤ q.val → x q = false then
      ψ (fun i : Fin dataW => x ⟨i.val, i.isLt.trans_le (by omega)⟩) *
      ∏ s : Fin S,
        cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
          x ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
            have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c :=
              Nat.mul_le_mul_right _ s.isLt
            have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩)
    else 0

theorem catalyticInputKet_eq_zero_of_scratch {u_c S dataW W : ℕ}
    (hfit : dataW + S * cosetBankWidth u_c ≤ W) (ψ : Ket (Fin dataW))
    (x : Fin W → Bool) (q : Fin W) (hq : dataW + S * cosetBankWidth u_c ≤ q.val) (hxt : x q = true) :
    catalyticInputKet u_c S dataW W hfit ψ x = 0 := by
  unfold catalyticInputKet
  have hno : ¬ ∀ q' : Fin W, dataW + S * cosetBankWidth u_c ≤ q'.val → x q' = false := by
    intro h; have := h q hq; rw [hxt] at this; cases this
  rw [ite_eq_right hno]

/-- Placing a catalytic circuit `p : Program (Fin w)` inside `Fin W` via `e : Fin w ↪ Fin W`:
if `ψ` factors into the `S` copies of `cosetBankKet u_c` on `e`'s bank wires times an outer ket
`ψRest` independent of `e`'s bank/scratch wires and vanishing on dirty `e`-scratch wires, then
`p.map (Layer.rename e)` preserves the banks and applies `placedInvolutive` on `e`'s `dataW` wires. -/
theorem placed_catalytic_perm {u_c S dataW w W : ℕ}
    (hfit : dataW + S * cosetBankWidth u_c ≤ w) (e : Fin w ↪ Fin W)
    (p : Program (Fin w)) (f : (Fin dataW → Bool) → (Fin dataW → Bool))
    (hp : ∀ φ : Ket (Fin dataW),
      run p (catalyticInputKet u_c S dataW w hfit φ) =
        catalyticInputKet u_c S dataW w hfit (φ ∘ f))
    (ψ ψRest : Ket (Fin W))
    (hfactor : ∀ x : Fin W → Bool,
      ψ x =
        (∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
          x (e ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
            have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c :=
              Nat.mul_le_mul_right _ s.isLt
            have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩))) * ψRest x)
    (hindep : ∀ x y : Fin W → Bool,
      (∀ q : Fin W, (∀ j : Fin w, dataW ≤ j.val → e j ≠ q) → x q = y q) →
      (∀ j : Fin w, dataW + S * cosetBankWidth u_c ≤ j.val → x (e j) = y (e j)) →
      ψRest x = ψRest y)
    (hclean : ∀ x : Fin W → Bool,
      (∃ j : Fin w, dataW + S * cosetBankWidth u_c ≤ j.val ∧ x (e j) = true) → ψRest x = 0) :
    run (p.map (Layer.rename e)) ψ = ψ ∘ placedInvolutive (by omega : dataW ≤ w) e f := by
  classical
  let fitsD : dataW ≤ w := by omega
  let pe := Manuscript.Pair.placeEquiv e
  have hback : relabel pe (relabel pe.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  conv_lhs => rw [← hback, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg, rename_run]
  funext x
  change run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e))) (relabel pe.symm ψ) (x ∘ pe) = _
  have hsplit : Sum.elim (x ∘ pe ∘ Sum.inl) (x ∘ pe ∘ Sum.inr) = x ∘ pe := by
    funext u; cases u <;> rfl
  rw [← hsplit]
  change Spectator.slice (run (parallel p ([] : Program (Manuscript.Pair.PlaceOut e)))
      (relabel pe.symm ψ)) (x ∘ pe ∘ Sum.inr) (x ∘ pe ∘ Sum.inl) = _
  rw [Spectator.parallel_slice p (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr)]
  let outerWord (u : Fin dataW → Bool) : Fin W → Bool :=
    fun q =>
      if h : ∃ i : Fin w, e i = q then
        if hi : h.choose.val < dataW then u ⟨h.choose.val, hi⟩ else false
      else x q
  let φ : Ket (Fin dataW) := fun u => ψRest (outerWord u)
  have hev (v : Fin w → Bool) (j : Fin w) : (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) (e j) = v j := by
    have : pe (.inl j) = e j := Manuscript.Pair.placeEquiv_inl e j
    rw [← this]; simp [Function.comp_def]
  have hleft : Spectator.slice (relabel pe.symm ψ) (x ∘ pe ∘ Sum.inr) =
      catalyticInputKet u_c S dataW w hfit φ := by
    funext v
    change ψ (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = catalyticInputKet u_c S dataW w hfit φ v
    rw [hfactor]
    unfold catalyticInputKet
    by_cases hsc : ∀ q : Fin w, dataW + S * cosetBankWidth u_c ≤ q.val → v q = false
    · rw [ite_eq_left hsc]
      have hprod :
          (∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
            (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) (e ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
              have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
              have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
              omega⟩))) =
          ∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
            v ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
              have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
              have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
              omega⟩) := by
        apply Finset.prod_congr rfl; intro s _
        congr 1; funext j; exact hev v _
      have hrest : ψRest (Sum.elim v (x ∘ pe ∘ Sum.inr) ∘ pe.symm) =
          φ (fun i : Fin dataW => v ⟨i.val, i.isLt.trans_le fitsD⟩) := by
        apply hindep
        · intro q hq
          by_cases hin : q ∈ Set.range e
          · obtain ⟨j, rfl⟩ := hin
            have hjlt : j.val < dataW := by
              by_contra hge; exact hq j (by omega) rfl
            rw [hev v j]
            unfold outerWord
            have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
            rw [dite_eq_left hex]
            have hch : hex.choose = j := e.injective hex.choose_spec
            rw [hch, dite_eq_left hjlt]
          · have hpe : pe (.inr ⟨q, hin⟩) = q := Manuscript.Pair.placeEquiv_inr e ⟨q, hin⟩
            have hsym : pe.symm q = .inr ⟨q, hin⟩ := (Equiv.symm_apply_eq pe).mpr hpe.symm
            simp only [Function.comp_apply, hsym, Sum.elim_inr, hpe]
            unfold outerWord
            have hno : ¬ ∃ i : Fin w, e i = q := fun ⟨i, hi⟩ => hin ⟨i, hi⟩
            rw [dite_eq_right hno]
        · intro j hj
          rw [hev v j, hsc j hj]
          unfold outerWord
          have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = j := e.injective hex.choose_spec
          rw [hch, dite_eq_right (by omega : ¬ j.val < dataW)]
      rw [hprod, hrest, mul_comm]
    · rw [ite_eq_right hsc]
      have hex : ∃ j : Fin w, dataW + S * cosetBankWidth u_c ≤ j.val ∧ v j ≠ false := by
        by_contra hall
        exact hsc (fun j hj => by by_contra hne; exact hall ⟨j, hj, hne⟩)
      obtain ⟨j, hj, hne⟩ := hex
      have hvt : v j = true := by cases hv : v j <;> simp_all
      rw [hclean _ ⟨j, hj, by rw [hev v j]; exact hvt⟩, mul_zero]
  rw [hleft, hp φ]
  have hx_inl (j : Fin w) : x (pe (Sum.inl j)) = x (e j) := by
    dsimp only [pe]; rw [Manuscript.Pair.placeEquiv_inl]
  unfold catalyticInputKet
  simp only [Function.comp_apply, hx_inl]
  rw [hfactor (placedInvolutive fitsD e f x)]
  by_cases hsc : ∀ q : Fin w, dataW + S * cosetBankWidth u_c ≤ q.val → x (e q) = false
  · rw [ite_eq_left hsc]
    have hprod_same :
        (∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
          placedInvolutive fitsD e f x (e ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
            have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
            have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩))) =
        ∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
          x (e ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
            have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
            have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩)) := by
      apply Finset.prod_congr rfl; intro s _
      congr 1; funext j
      exact placedInvolutive_at_scratch fitsD e f x _ (by dsimp; omega)
    have hrest_eq : φ (f (fun i : Fin dataW => x (e ⟨i.val, i.isLt.trans_le fitsD⟩))) =
        ψRest (placedInvolutive fitsD e f x) := by
      apply hindep
      · intro q hq
        by_cases hin : q ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hin
          have hjlt : j.val < dataW := by by_contra hge; exact hq j (by omega) rfl
          unfold outerWord
          have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = j := e.injective hex.choose_spec
          rw [hch, dite_eq_left hjlt]
          have hpi := placedInvolutive_at_data fitsD e f x ⟨j.val, hjlt⟩
          have hj_eq : (⟨j.val, (⟨j.val, hjlt⟩ : Fin dataW).isLt.trans_le fitsD⟩ : Fin w) = j := Fin.ext rfl
          rw [hj_eq] at hpi
          exact hpi.symm
        · unfold outerWord
          have hno : ¬ ∃ i : Fin w, e i = q := fun ⟨i, hi⟩ => hin ⟨i, hi⟩
          rw [dite_eq_right hno, placedInvolutive_outside fitsD e f x q hin]
      · intro j hj
        unfold outerWord
        have hex : ∃ i : Fin w, e i = e j := ⟨j, rfl⟩
        rw [dite_eq_left hex]
        have hch : hex.choose = j := e.injective hex.choose_spec
        rw [hch, dite_eq_right (by omega : ¬ j.val < dataW),
          placedInvolutive_at_scratch fitsD e f x j (by omega), hsc j hj]
    rw [hprod_same, hrest_eq, mul_comm]
  · rw [ite_eq_right hsc]
    have hex : ∃ j : Fin w, dataW + S * cosetBankWidth u_c ≤ j.val ∧ x (e j) ≠ false := by
      by_contra hall
      exact hsc (fun j hj => by by_contra hne; exact hall ⟨j, hj, hne⟩)
    obtain ⟨j, hj, hne⟩ := hex
    have hxt : x (e j) = true := by cases hx : x (e j) <;> simp_all
    have hpi : placedInvolutive fitsD e f x (e j) = true := by
      rw [placedInvolutive_at_scratch fitsD e f x j (by omega)]; exact hxt
    rw [hclean _ ⟨j, hj, hpi⟩, mul_zero]

/-- Parallel `R`-copy catalytic replication lemma: if `R` disjoint embeddings `e : Fin R → (Fin w ↪ Fin W)`
each place `p` onto a slice of `S` disjoint supplied `cosetBankKet u_c` banks from a pool of `S_tot`
banks (via `bankSlot : Fin R → Fin S → Fin S_tot`) and clean scratch, then `repProgram e hdisj p`
applies `repPlacedInvolutive` simultaneously to all `R` data blocks while preserving all `S_tot` banks! -/
theorem run_repProgram_catalytic_perm {u_c S S_tot dataW w W R : ℕ}
    (hfit : dataW + S * cosetBankWidth u_c ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → ∀ a b, e r₁ a ≠ e r₂ b)
    (p : Program (Fin w)) (f : (Fin dataW → Bool) → (Fin dataW → Bool))
    (hp : ∀ φ : Ket (Fin dataW),
      run p (catalyticInputKet u_c S dataW w hfit φ) =
        catalyticInputKet u_c S dataW w hfit (φ ∘ f))
    (bankWire : Fin S_tot → Fin (cosetBankWidth u_c) → Fin W)
    (bankSlot : Fin R → Fin S → Fin S_tot)
    (hbank_inj : ∀ r : Fin R, Function.Injective (bankSlot r))
    (hbank_match : ∀ (r : Fin R) (s : Fin S) (j : Fin (cosetBankWidth u_c)),
      e r ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
        have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
        have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        omega⟩ = bankWire (bankSlot r s) j)
    (hbank_disj_data : ∀ (r : Fin R) (i : Fin dataW) (s : Fin S_tot) (j : Fin (cosetBankWidth u_c)),
      e r ⟨i.val, i.isLt.trans_le (by omega)⟩ ≠ bankWire s j)
    (hbank_disj_other : ∀ (r : Fin R) (s : Fin S_tot) (j : Fin (cosetBankWidth u_c)),
      (∀ s' : Fin S, bankSlot r s' ≠ s) →
      ∀ k : Fin w, dataW ≤ k.val → e r k ≠ bankWire s j)
    (ψ ψCore : Ket (Fin W))
    (hfactor : ∀ x : Fin W → Bool,
      ψ x = (∏ s : Fin S_tot, cosetBankKet u_c (fun j => x (bankWire s j))) * ψCore x)
    (hcore_indep : ∀ x y : Fin W → Bool,
      (∀ q : Fin W, (∀ (r : Fin R) (k : Fin w), dataW ≤ k.val → e r k ≠ q) → x q = y q) →
      (∀ (r : Fin R) (k : Fin w), dataW + S * cosetBankWidth u_c ≤ k.val → x (e r k) = y (e r k)) →
      ψCore x = ψCore y)
    (hclean : ∀ x : Fin W → Bool,
      (∃ (r : Fin R) (k : Fin w), dataW + S * cosetBankWidth u_c ≤ k.val ∧ x (e r k) = true) →
      ψCore x = 0) :
    run (repProgram e hdisj p) ψ = ψ ∘ repPlacedInvolutive (by omega : dataW ≤ w) e f := by
  classical
  let fitsD : dataW ≤ w := by omega
  rw [run_repProgram_eq_seq]
  have hsingle (r₀ : Fin R) (ξ ξCore : Ket (Fin W))
      (hfac : ∀ x : Fin W → Bool,
        ξ x = (∏ s : Fin S_tot, cosetBankKet u_c (fun j => x (bankWire s j))) * ξCore x)
      (hind : ∀ x y : Fin W → Bool,
        (∀ q : Fin W, (∀ k : Fin w, dataW ≤ k.val → e r₀ k ≠ q) → x q = y q) →
        (∀ k : Fin w, dataW + S * cosetBankWidth u_c ≤ k.val → x (e r₀ k) = y (e r₀ k)) →
        ξCore x = ξCore y)
      (hcl : ∀ x : Fin W → Bool,
        (∃ k : Fin w, dataW + S * cosetBankWidth u_c ≤ k.val ∧ x (e r₀ k) = true) → ξCore x = 0) :
      run (p.map (Layer.rename (e r₀))) ξ = ξ ∘ placedInvolutive fitsD (e r₀) f := by
    let usedSet : Finset (Fin S_tot) := Finset.univ.image (bankSlot r₀)
    let restKet (x : Fin W → Bool) : ℂ :=
      (∏ s ∈ Finset.univ.filter (fun s => s ∉ usedSet),
        cosetBankKet u_c (fun j => x (bankWire s j))) * ξCore x
    refine placed_catalytic_perm hfit (e r₀) p f hp ξ restKet ?_ ?_ ?_
    · intro x
      rw [hfac x]
      have hsplit : (∏ s : Fin S_tot, cosetBankKet u_c (fun j => x (bankWire s j))) =
          (∏ s ∈ usedSet, cosetBankKet u_c (fun j => x (bankWire s j))) *
          (∏ s ∈ Finset.univ.filter (fun s => s ∉ usedSet),
            cosetBankKet u_c (fun j => x (bankWire s j))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => s ∈ usedSet)]
        congr 1; apply Finset.prod_congr (by ext s; simp) (fun _ _ => rfl)
      have hused : (∏ s ∈ usedSet, cosetBankKet u_c (fun j => x (bankWire s j))) =
          ∏ s : Fin S, cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
            x (e r₀ ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
              have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c := Nat.mul_le_mul_right _ s.isLt
              have hj : s.val * cosetBankWidth u_c + j.val < (s.val + 1) * cosetBankWidth u_c := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
              omega⟩)) := by
        rw [Finset.prod_image (fun a _ b _ h => hbank_inj r₀ h)]
        apply Finset.prod_congr rfl; intro s _
        congr 1; funext j; rw [hbank_match r₀ s j]
      rw [hsplit, hused, mul_assoc]
    · intro x y hxy hsc
      dsimp only [restKet]
      rw [hind x y hxy hsc]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      have hnot : ∀ s' : Fin S, bankSlot r₀ s' ≠ s := by
        intro s' heq
        have hmem : s ∈ usedSet := Finset.mem_image.mpr ⟨s', Finset.mem_univ _, heq⟩
        exact (Finset.mem_filter.mp hs).2 hmem
      congr 1; funext j
      exact hxy (bankWire s j) (hbank_disj_other r₀ s j hnot)
    · intro x hx
      dsimp only [restKet]
      rw [hcl x hx, mul_zero]
  have hrec : ∀ (ss : List (Fin R)), ss.Nodup →
      ∀ (ξ ξCore : Ket (Fin W)),
        (∀ x : Fin W → Bool,
          ξ x = (∏ s : Fin S_tot, cosetBankKet u_c (fun j => x (bankWire s j))) * ξCore x) →
        (∀ x y : Fin W → Bool,
          (∀ q : Fin W, (∀ r ∈ ss, ∀ k : Fin w, dataW ≤ k.val → e r k ≠ q) → x q = y q) →
          (∀ r ∈ ss, ∀ k : Fin w, dataW + S * cosetBankWidth u_c ≤ k.val → x (e r k) = y (e r k)) →
          ξCore x = ξCore y) →
        (∀ x : Fin W → Bool,
          (∃ r ∈ ss, ∃ k : Fin w, dataW + S * cosetBankWidth u_c ≤ k.val ∧ x (e r k) = true) →
          ξCore x = 0) →
        run (ss.flatMap fun r => p.map (Layer.rename (e r))) ξ =
          fun x => ξ (fun q =>
            if h : ∃ r ∈ ss, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q then
              f (fun j => x (e h.choose ⟨j.val, j.isLt.trans_le fitsD⟩)) h.choose_spec.2.choose
            else x q) := by
    intro ss hnd
    induction ss with
    | nil =>
      intro ξ _ _ _ _; funext x; simp [run_nil]
    | cons r₀ rest ih =>
      obtain ⟨hr₀_not, hrest⟩ := List.nodup_cons.mp hnd
      intro ξ ξCore hfac hind hcl
      rw [List.flatMap_cons, run_append]
      rw [hsingle r₀ ξ ξCore hfac
        (fun x y hxy hsc => by
          apply hind x y
          · intro q hq; exact hxy q (hq r₀ List.mem_cons_self)
          · intro r hr k hk
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hsc k hk
            · exact hxy (e r k) (fun k' _ heq => hdisj r₀ r (fun h => hr₀_not (h ▸ hr')) k' k heq))
        (fun x ⟨k, hk, hxt⟩ => hcl x ⟨r₀, List.mem_cons_self, k, hk, hxt⟩)]
      let g₀ := placedInvolutive fitsD (e r₀) f
      have hg₀_bank (x : Fin W → Bool) (s : Fin S_tot) (j : Fin (cosetBankWidth u_c)) :
          g₀ x (bankWire s j) = x (bankWire s j) := by
        unfold g₀ placedInvolutive
        have hno : ¬ ∃ i : Fin dataW, e r₀ ⟨i.val, i.isLt.trans_le fitsD⟩ = bankWire s j := by
          rintro ⟨i, hi⟩; exact hbank_disj_data r₀ i s j hi
        exact dite_eq_right hno
      have hg₀_other (x : Fin W → Bool) (r : Fin R) (hr : r ∈ rest) (k : Fin w) :
          g₀ x (e r k) = x (e r k) := by
        have hne : r₀ ≠ r := fun h => hr₀_not (h ▸ hr)
        exact placedInvolutive_outside fitsD (e r₀) f x (e r k) (fun ⟨a, ha⟩ => hdisj r₀ r hne a k ha)
      rw [ih hrest (ξ ∘ g₀) (ξCore ∘ g₀)
        (fun x => by
          simp only [Function.comp_apply, hfac (g₀ x)]
          congr 1; apply Finset.prod_congr rfl; intro s _
          congr 1; funext j; exact hg₀_bank x s j)
        (fun x y hxy hsc => by
          apply hind (g₀ x) (g₀ y)
          · intro q hq
            by_cases hin : ∃ i : Fin dataW, e r₀ ⟨i.val, i.isLt.trans_le fitsD⟩ = q
            · obtain ⟨i, rfl⟩ := hin
              dsimp only [g₀]
              rw [placedInvolutive_at_data, placedInvolutive_at_data]
              congr 1; funext j
              exact hxy _ (fun r hr k _ heq => hdisj r r₀ (fun h => hr₀_not (h ▸ hr)) k _ heq)
            · have h1 : g₀ x q = x q := by unfold g₀ placedInvolutive; exact dite_eq_right hin
              have h2 : g₀ y q = y q := by unfold g₀ placedInvolutive; exact dite_eq_right hin
              rw [h1, h2]
              exact hxy q (fun r hr k hk heq => hq r (List.mem_cons_of_mem _ hr) k hk heq)
          · intro r hr k hk
            rcases List.mem_cons.mp hr with hr_eq | hr'
            · rw [hr_eq]; dsimp only [g₀]
              rw [placedInvolutive_at_scratch fitsD (e r₀) f x k (by omega),
                  placedInvolutive_at_scratch fitsD (e r₀) f y k (by omega)]
              exact hxy (e r₀ k) (fun r' hr' k' _ heq => hdisj r' r₀ (fun h => hr₀_not (h ▸ hr')) k' k heq)
            · rw [hg₀_other x r hr' k, hg₀_other y r hr' k]
              exact hsc r hr' k hk)
        (fun x ⟨r, hr, k, hk, hxt⟩ => by
          exact hcl (g₀ x) ⟨r, List.mem_cons_of_mem _ hr, k, hk, by rw [hg₀_other x r hr k]; exact hxt⟩)]
      funext x
      exact congrArg ξ (funext fun q => by
        let inner (q' : Fin W) : Bool :=
          if h : ∃ r ∈ rest, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q' then
            f (fun j => x (e h.choose ⟨j.val, j.isLt.trans_le fitsD⟩)) h.choose_spec.2.choose
          else x q'
        have hr₀_unch (j : Fin dataW) :
            inner (e r₀ ⟨j.val, j.isLt.trans_le fitsD⟩) = x (e r₀ ⟨j.val, j.isLt.trans_le fitsD⟩) := by
          have hno : ¬ ∃ r ∈ rest, ∃ i : Fin dataW,
              e r ⟨i.val, i.isLt.trans_le fitsD⟩ = e r₀ ⟨j.val, j.isLt.trans_le fitsD⟩ := by
            rintro ⟨r, hr, i, hi⟩
            exact hdisj r r₀ (fun h => hr₀_not (h ▸ hr)) _ _ hi
          exact dite_eq_right hno
        change placedInvolutive fitsD (e r₀) f inner q = _
        by_cases hq0 : ∃ i : Fin dataW, e r₀ ⟨i.val, i.isLt.trans_le fitsD⟩ = q
        · obtain ⟨i, rfl⟩ := hq0
          rw [placedInvolutive_at_data]
          have harg : (fun j : Fin dataW => inner (e r₀ ⟨j.val, j.isLt.trans_le fitsD⟩)) =
              (fun j : Fin dataW => x (e r₀ ⟨j.val, j.isLt.trans_le fitsD⟩)) := funext hr₀_unch
          rw [harg]
          have hex : ∃ r ∈ r₀ :: rest, ∃ i' : Fin dataW,
              e r ⟨i'.val, i'.isLt.trans_le fitsD⟩ = e r₀ ⟨i.val, i.isLt.trans_le fitsD⟩ :=
            ⟨r₀, List.mem_cons_self, i, rfl⟩
          rw [dite_eq_left hex]
          have hs : hex.choose = r₀ := by
            by_contra hne
            exact hdisj hex.choose r₀ hne _ _ hex.choose_spec.2.choose_spec
          have hi : hex.choose_spec.2.choose = i := by
            let a : Fin dataW := hex.choose_spec.2.choose
            have heq : e hex.choose ⟨a.val, a.isLt.trans_le fitsD⟩ = e r₀ ⟨i.val, i.isLt.trans_le fitsD⟩ :=
              hex.choose_spec.2.choose_spec
            rw [hs] at heq
            exact Fin.ext (by have h := congrArg Fin.val ((e r₀).injective heq); exact h)
          rw [hi, hs]
        · have hno_r₀ : placedInvolutive fitsD (e r₀) f inner q = inner q := by
            unfold placedInvolutive; exact dite_eq_right hq0
          rw [hno_r₀]
          by_cases hrest_ex : ∃ r ∈ rest, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q
          · have hex : ∃ r ∈ r₀ :: rest, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q :=
              let ⟨r, hr, h⟩ := hrest_ex; ⟨r, List.mem_cons_of_mem _ hr, h⟩
            rw [dite_eq_left hex]
            have hs : hex.choose = hrest_ex.choose := by
              by_contra hne
              exact hdisj hex.choose hrest_ex.choose hne _ _
                (hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm)
            have hi : hex.choose_spec.2.choose = hrest_ex.choose_spec.2.choose := by
              let a : Fin dataW := hex.choose_spec.2.choose
              let b : Fin dataW := hrest_ex.choose_spec.2.choose
              have heq : e hex.choose ⟨a.val, a.isLt.trans_le fitsD⟩ = e hrest_ex.choose ⟨b.val, b.isLt.trans_le fitsD⟩ :=
                hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm
              rw [hs] at heq
              exact Fin.ext (by have h := congrArg Fin.val ((e hrest_ex.choose).injective heq); exact h)
            rw [hi, hs]
            exact dite_eq_left hrest_ex
          · have hno : ¬ ∃ r ∈ r₀ :: rest, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q := by
              rintro ⟨r, hr, i, hi⟩
              rcases List.mem_cons.mp hr with rfl | hr
              · exact hq0 ⟨i, hi⟩
              · exact hrest_ex ⟨r, hr, i, hi⟩
            rw [dite_eq_right hno]
            exact dite_eq_right hrest_ex)
  rw [hrec (List.finRange R) (List.nodup_finRange R) ψ ψCore hfactor
    (fun x y hxy hsc => hcore_indep x y (fun q hq => hxy q (fun r _ => hq r)) (fun r k hk => hsc r (List.mem_finRange r) k hk))
    (fun x ⟨r, _, k, hk, hxt⟩ => hclean x ⟨r, k, hk, hxt⟩)]
  funext x
  exact congrArg ψ (funext fun q => by
    unfold repPlacedInvolutive
    by_cases h : ∃ (r : Fin R) (i : Fin dataW), e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q
    · have h' : ∃ r ∈ List.finRange R, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q :=
        let ⟨r, i, hi⟩ := h; ⟨r, List.mem_finRange r, i, hi⟩
      rw [dite_eq_left h, dite_eq_left h']
      have hs : h'.choose = h.choose := by
        by_contra hne
        exact hdisj h'.choose h.choose hne _ _
          (h'.choose_spec.2.choose_spec.trans h.choose_spec.choose_spec.symm)
      have hi : h'.choose_spec.2.choose = h.choose_spec.choose := by
        let a : Fin dataW := h'.choose_spec.2.choose
        let b : Fin dataW := h.choose_spec.choose
        have heq : e h'.choose ⟨a.val, a.isLt.trans_le fitsD⟩ = e h.choose ⟨b.val, b.isLt.trans_le fitsD⟩ :=
          h'.choose_spec.2.choose_spec.trans h.choose_spec.choose_spec.symm
        rw [hs] at heq
        exact Fin.ext (by simpa using congrArg Fin.val ((e h.choose).injective heq))
      rw [hi, hs]
    · have h' : ¬ ∃ r ∈ List.finRange R, ∃ i : Fin dataW, e r ⟨i.val, i.isLt.trans_le fitsD⟩ = q :=
        fun ⟨r, _, i, hi⟩ => h ⟨r, i, hi⟩
      rw [dite_eq_right h, dite_eq_right h'])

/-! ## Section 3: Online Base-`B` Radix Column (`emitRadixColumnOnline`) -/

/-- Logical data width of `emitRadixColumnOnline`: `B` `b`-bit digits plus `2*b`-bit output. -/
def radixColDataWidth (b B : ℕ) : ℕ := B * b + 2 * b

/-- Logical prefix width of `emitRadixColumnOnline` including `B^2` supplied `cosetBankKet (B^2 - 1)` banks. -/
def radixColLogical (b B : ℕ) : ℕ :=
  radixColDataWidth b B + (B * B) * cosetBankWidth (B * B - 1)

/-- Total wire width of `emitRadixColumnOnline`. -/
def radixColWidth (b B W_add2b W_zt2b : ℕ) : ℕ :=
  let u_c := B * B - 1
  let M := B * B
  let wbScr := weightBatchWidth u_c M W_add2b W_zt2b - weightBatchLogical u_c M
  radixColLogical b B + u_c + M + wbScr + M * (2 * b)

theorem radixColLogical_le_width (b B W_add2b W_zt2b : ℕ) :
    radixColLogical b B ≤ radixColWidth b B W_add2b W_zt2b := by
  dsimp only [radixColWidth]; omega

/-- Logical XOR action of `emitRadixColumnOnline`: sums `B` `b`-bit digits into the `2*b`-bit output. -/
def radixColWord (b B : ℕ) (x : Fin (B * b + 2 * b) → Bool) : Fin (B * b + 2 * b) → Bool :=
  fun q =>
    if h : B * b ≤ q.val then
      let digitSum := ∑ d : Fin B,
        wordVal (fun i : Fin b => x ⟨d.val * b + i.val, by
          have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
          have hi : d.val * b + i.val < (d.val + 1) * b := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
          omega⟩)
      xor (x q) (digitSum.testBit (q.val - B * b))
    else x q

/-- Online radix-`B` column sum circuit (`16 * depth(add2b) + 2 * depth(zt2b) + 227` clocks):
computes the `2*b`-bit sum of `B = 2^b` `b`-bit digits using `B^2` supplied copies of
`cosetBankKet (B^2 - 1)` and restores all banks and scratch wires identically. -/
@[no_expose] def emitRadixColumnOnline (bQ B_Q : Query) (add2b zt2b : Transducer) : Transducer :=
  let b := constQ bQ
  let B := constQ B_Q
  let B2 := mulQ B B
  let uc := subQ B2 (smallQuery 1)
  let twoB := mulQ (smallQuery 2) b
  let dataW := addQ (mulQ B b) twoB
  let bankW := mulQ (mulQ twoB B2) twoB
  let banksBase := dataW
  let logW := addQ dataW (mulQ B2 bankW)
  let unaryBase := logW
  let flagsBase := addQ unaryBase uc
  let wbScrBase := addQ flagsBase B2
  let wbTrans := emitWeightTestBatchOnline uc B2 id add2b zt2b
  let wbLog := addQ (addQ uc B2) (mulQ B2 bankW)
  let wbW := constQ (declaredCircuitWidth wbTrans)
  let wbScr := subQ wbW wbLog
  let decScrBase := addQ wbScrBase wbScr
  let W := addQ decScrBase (mulQ B2 twoB)
  let expand := emitRangeFanout W (mulQ B b) id
    (fun g =>
      let d := divQ g b
      let i := modQ g b
      let p2i := twoPowBoundedQ B i
      addQ (addQ unaryBase (mulQ d (subQ B (smallQuery 1)))) (subQ p2i (smallQuery 1)))
    (fun g => twoPowBoundedQ B (modQ g b))
  let permWT (j : Query) : Query :=
    chooseLtQ j uc (addQ unaryBase j)
      (chooseLtQ j (addQ uc B2) (addQ flagsBase (subQ j uc))
        (chooseLtQ j wbLog (addQ banksBase (subQ j (addQ uc B2)))
          (addQ wbScrBase (subQ j wbLog))))
  let wtest := routeCircuit wbTrans W (clampWireQ W permWT)
  let decTrans := emitCountDecode B2
  let permDec (j : Query) : Query :=
    chooseLtQ j B2 (addQ flagsBase j)
      (chooseLtQ j (addQ B2 twoB) (addQ (mulQ B b) (subQ j B2))
        (addQ decScrBase (subQ j (addQ B2 twoB))))
  let decode := routeCircuit decTrans W (clampWireQ W permDec)
  serialGen expand (serialGen wtest (serialGen decode (serialGen wtest expand)))

theorem clog2_pow2_sq (b : ℕ) (hb : 1 ≤ b) :
    Nat.clog 2 ((2 ^ b * 2 ^ b - 1) + 1) = 2 * b := by
  have hpos : 1 ≤ 2 ^ b * 2 ^ b := Nat.mul_pos (Nat.one_le_pow b 2 (by decide)) (Nat.one_le_pow b 2 (by decide))
  rw [Nat.sub_add_cancel hpos, ← pow_add, show b + b = 2 * b by omega, Nat.clog_pow 2 (2 * b) (by decide)]

theorem clog2_pow2_sq' (b : ℕ) : Nat.clog 2 (2 ^ b * 2 ^ b) = 2 * b := by
  rw [← pow_add, show b + b = 2 * b by omega, Nat.clog_pow 2 (2 * b) (by decide)]

theorem emitRadixColumnOnline_read (bQ B_Q : Query) (add2b zt2b : Transducer) (t : Input)
    {b B W_add2b W_zt2b : ℕ}
    (hb : 1 ≤ b) (hB_pow : B = 2 ^ b)
    (fitsAdd : 3 * (2 * b) ≤ W_add2b) (fitsZT : 2 * b + 1 ≤ W_zt2b)
    (pAdd : Program (Fin W_add2b)) (pZT : Program (Fin W_zt2b))
    (hbQ : bQ.eval t 0 = b) (hBQ : B_Q.eval t 0 = B)
    (hAdd_read : read (add2b.output t).toList = some ⟨W_add2b, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * (2 * b))),
      run pAdd (cleanPrefix fitsAdd φ) = cleanPrefix fitsAdd (φ ∘ adderWord (2 * b)))
    (hZT_read : read (zt2b.output t).toList = some ⟨W_zt2b, pZT⟩)
    (hZT_act : ∀ φ : Ket (Fin (2 * b + 1)),
      run pZT (cleanPrefix fitsZT φ) = cleanPrefix fitsZT (φ ∘ zeroTestWord (2 * b))) :
    let W := radixColWidth b B W_add2b W_zt2b
    ∃ p : Program (Fin W),
      read ((emitRadixColumnOnline bQ B_Q add2b zt2b).output t).toList = some ⟨W, p⟩ ∧
      depth p = 16 * depth pAdd + 2 * depth pZT + 227 ∧
      ∀ ψ : Ket (Fin (radixColDataWidth b B)),
        run p (catalyticInputKet (B * B - 1) (B * B) (radixColDataWidth b B) W
            (radixColLogical_le_width b B W_add2b W_zt2b) ψ) =
          catalyticInputKet (B * B - 1) (B * B) (radixColDataWidth b B) W
            (radixColLogical_le_width b B W_add2b W_zt2b) (ψ ∘ radixColWord b B) := by
  intro W
  have hB2_pos : 1 ≤ B * B := by
    subst hB_pow
    exact Nat.mul_pos (Nat.one_le_pow b 2 (by decide)) (Nat.one_le_pow b 2 (by decide))
  have hB_ge2 : 2 ≤ B := by
    subst hB_pow
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hKc : Nat.clog 2 ((B * B - 1) + 1) = 2 * b := by
    subst hB_pow; exact clog2_pow2_sq b hb
  have hclog_B2 : Nat.clog 2 (B * B) = 2 * b := by
    subst hB_pow; exact clog2_pow2_sq' b
  have hbankW : cosetBankWidth (B * B - 1) = (2 * b) * (B * B) * (2 * b) := by
    unfold cosetBankWidth; rw [hKc, Nat.sub_add_cancel hB2_pos]
  let uc := B * B - 1
  let M := B * B
  let dataW := radixColDataWidth b B
  let bankW := cosetBankWidth uc
  let logW := radixColLogical b B
  let unaryBase := logW
  let flagsBase := unaryBase + uc
  let wbScrBase := flagsBase + M
  let wbLog := weightBatchLogical uc M
  let wbW := weightBatchWidth uc M W_add2b W_zt2b
  let wbScr := wbW - wbLog
  let decScrBase := wbScrBase + wbScr
  have hwbLog_le : wbLog ≤ wbW := weightBatchLogical_le_width uc M W_add2b W_zt2b
  have hW_eq : W = decScrBase + M * (2 * b) := by
    unfold W radixColWidth
    rfl
  have hIn_lt (k : ℕ) (hk : k < B * b) : k < W := by
    have := radixColLogical_le_width b B W_add2b W_zt2b
    dsimp only [W, radixColLogical, radixColDataWidth] at this ⊢; omega
  have hOut_lt (k : ℕ) (hk : k < 2 * b) : B * b + k < W := by
    have := radixColLogical_le_width b B W_add2b W_zt2b
    dsimp only [W, radixColLogical, radixColDataWidth] at this ⊢; omega
  have hUnary_lt (i : ℕ) (hi : i < uc) : unaryBase + i < W := by
    rw [hW_eq]; dsimp only [decScrBase, wbScrBase, flagsBase]; omega
  have hFlag_lt (m : ℕ) (hm : m < M) : flagsBase + m < W := by
    rw [hW_eq]; dsimp only [decScrBase, wbScrBase]; omega
  -- Named queries matching `emitRadixColumnOnline`
  let b_c := constQ bQ
  let B_c := constQ B_Q
  let B2_c := mulQ B_c B_c
  let uc_c := subQ B2_c (smallQuery 1)
  let twoB_c := mulQ (smallQuery 2) b_c
  let dataW_c := addQ (mulQ B_c b_c) twoB_c
  let bankW_c := mulQ (mulQ twoB_c B2_c) twoB_c
  let logW_c := addQ dataW_c (mulQ B2_c bankW_c)
  let unaryBase_c := logW_c
  let flagsBase_c := addQ unaryBase_c uc_c
  let wbScrBase_c := addQ flagsBase_c B2_c
  let wbTrans := emitWeightTestBatchOnline uc_c B2_c id add2b zt2b
  let wbLog_c := addQ (addQ uc_c B2_c) (mulQ B2_c bankW_c)
  let wbW_c := constQ (declaredCircuitWidth wbTrans)
  let wbScr_c := subQ wbW_c wbLog_c
  let decScrBase_c := addQ wbScrBase_c wbScr_c
  let W_c := addQ decScrBase_c (mulQ B2_c twoB_c)
  -- Read `wbTrans`
  have hAdd_cast : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (f₁ : 3 * k₁ ≤ W_add2b) (f₂ : 3 * k₂ ≤ W_add2b),
      (∀ φ : Ket (Fin (3 * k₂)), run pAdd (cleanPrefix f₂ φ) = cleanPrefix f₂ (φ ∘ adderWord k₂)) →
      ∀ φ : Ket (Fin (3 * k₁)), run pAdd (cleanPrefix f₁ φ) = cleanPrefix f₁ (φ ∘ adderWord k₁) := by
    rintro k₁ k₂ rfl f₁ f₂ h; exact h
  have hZT_cast : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (f₁ : k₁ + 1 ≤ W_zt2b) (f₂ : k₂ + 1 ≤ W_zt2b),
      (∀ φ : Ket (Fin (k₂ + 1)), run pZT (cleanPrefix f₂ φ) = cleanPrefix f₂ (φ ∘ zeroTestWord k₂)) →
      ∀ φ : Ket (Fin (k₁ + 1)), run pZT (cleanPrefix f₁ φ) = cleanPrefix f₁ (φ ∘ zeroTestWord k₁) := by
    rintro k₁ k₂ rfl f₁ f₂ h; exact h
  obtain ⟨pWB, hpWB_read, hpWB_dep, _, hpWB_act⟩ :=
    emitWeightTestBatchOnline_read uc_c B2_c id add2b zt2b t
      (u := uc) (M := M) (W_add := W_add2b) (W_zt := W_zt2b)
      (by rw [hKc]; exact fitsAdd) (by rw [hKc]; exact fitsZT)
      pAdd pZT id
      (by simp [uc_c, B2_c, B_c, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hBQ, uc])
      (by simp [B2_c, B_c, mulQ_eval, constQ_eval, hBQ, M])
      (fun _ _ _ => rfl) (fun m hm => by dsimp only [id, uc, M] at *; omega)
      hAdd_read (hAdd_cast hKc _ fitsAdd hAdd_act) hZT_read (hZT_cast hKc _ fitsZT hZT_act)
  obtain ⟨clWB, hbytesWB, _⟩ := decodedWidthSource wbTrans t pWB hpWB_read
  have hWwb_eval (i : ℕ) : wbW_c.eval t i = wbW := by
    rw [show wbW_c = constQ (declaredCircuitWidth wbTrans) from rfl, constQ_eval]
    exact declaredCircuitWidth_coded wbTrans t ⟨wbW, clWB⟩ hbytesWB 0
  have hW_eval (i : ℕ) : W_c.eval t i = W := by
    simp [W_c, decScrBase_c, wbScr_c, wbScrBase_c, flagsBase_c, unaryBase_c, logW_c,
      bankW_c, dataW_c, twoB_c, uc_c, B2_c, B_c, b_c, wbLog_c,
      addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hbQ, hBQ, hWwb_eval,
      hW_eq, decScrBase, wbScr, wbScrBase, flagsBase, unaryBase, logW, radixColLogical,
      dataW, radixColDataWidth, bankW, hbankW, wbLog, weightBatchLogical, uc, M]
  -- 1. Emit `expand` (`emitRangeFanout`)
  let expBaseQ (g : Query) : Query :=
    addQ (addQ unaryBase_c (mulQ (divQ g b_c) (subQ B_c (smallQuery 1))))
      (subQ (twoPowBoundedQ B_c (modQ g b_c)) (smallQuery 1))
  let expWtQ (g : Query) : Query := twoPowBoundedQ B_c (modQ g b_c)
  let expBaseFn (g : ℕ) : ℕ := unaryBase + (g / b) * (B - 1) + (2 ^ (g % b) - 1)
  let expWtFn (g : ℕ) : ℕ := 2 ^ (g % b)
  have hdiv_Bb {g : ℕ} (hg : g < B * b) : g / b < B ∧ g % b < b :=
    ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr hg, Nat.mod_lt _ (by omega)⟩
  have hpow_le_B {i : ℕ} (hi : i < b) : 2 ^ (i + 1) ≤ B := by
    subst hB_pow; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_pos (i : ℕ) : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have hexp_range {g : ℕ} (hg : g < B * b) :
      expBaseFn g + expWtFn g = unaryBase + (g / b) * (B - 1) + (2 ^ (g % b + 1) - 1) := by
    unfold expBaseFn expWtFn
    have h1 := hpow_pos (g % b)
    rw [pow_succ]; omega
  obtain ⟨lExp, hlExp_read, _, hlExp_act⟩ :=
    emitRangeFanout_read W_c (mulQ B_c b_c) id expBaseQ expWtQ t (m := B * b)
      id expBaseFn expWtFn (hW_eval 0)
      (by simp [B_c, b_c, mulQ_eval, constQ_eval, hbQ, hBQ])
      (fun _ _ _ => rfl)
      (fun gQ i hlt => by
        have hdm := hdiv_Bb hlt
        have hp2 : 2 ^ ((modQ gQ b_c).eval t i) ≤ B_c.eval t 0 + 2 := by
          simp only [modQ_eval, b_c, B_c, constQ_eval, hbQ, hBQ]
          have := hpow_le_B hdm.2; rw [pow_succ] at this; omega
        simp [expBaseQ, unaryBase_c, logW_c, dataW_c, bankW_c, twoB_c, uc_c, B2_c, B_c, b_c,
          addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval,
          twoPowBoundedQ_eval _ _ _ _ hp2, hbQ, hBQ, expBaseFn, unaryBase, logW, radixColLogical,
          dataW, radixColDataWidth, bankW, hbankW, uc, M])
      (fun gQ i hlt => by
        have hdm := hdiv_Bb hlt
        have hp2 : 2 ^ ((modQ gQ b_c).eval t i) ≤ B_c.eval t 0 + 2 := by
          simp only [modQ_eval, b_c, B_c, constQ_eval, hbQ, hBQ]
          have := hpow_le_B hdm.2; rw [pow_succ] at this; omega
        simp [expWtQ, b_c, B_c, modQ_eval, constQ_eval, hbQ, hBQ, twoPowBoundedQ_eval _ _ _ _ hp2, expWtFn])
      (fun g hg => hIn_lt g hg)
      (fun g hg => by
        have hdm := hdiv_Bb hg
        have hp1 := hpow_le_B hdm.2
        have hd : (g / b + 1) * (B - 1) ≤ B * (B - 1) := Nat.mul_le_mul_right (B - 1) hdm.1
        have hBB : B * (B - 1) ≤ B * B - 1 := by
          have : B * (B - 1) + B = B * B := by
            have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
          omega
        rw [hexp_range hg]
        have hstep : (g / b) * (B - 1) + (2 ^ (g % b + 1) - 1) ≤ (g / b + 1) * (B - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hle : unaryBase + (g / b) * (B - 1) + (2 ^ (g % b + 1) - 1) ≤ unaryBase + uc := by
          dsimp only [uc]; omega
        rw [hW_eq]; dsimp only [decScrBase, wbScrBase, flagsBase]; omega)
      (fun g hg => by dsimp only [id, expBaseFn, unaryBase, logW, radixColLogical, radixColDataWidth]; omega)
      (fun j₁ j₂ h1 h2 hne => by
        have d1 := hdiv_Bb h1; have d2 := hdiv_Bb h2
        refine ⟨hne, ?_, ?_, ?_⟩
        · dsimp only [id, expBaseFn, unaryBase, logW, radixColLogical, radixColDataWidth]; omega
        · dsimp only [id, expBaseFn, unaryBase, logW, radixColLogical, radixColDataWidth]; omega
        · intro q ⟨ha, hb1, hc, hd⟩
          rw [hexp_range h1] at hb1; rw [hexp_range h2] at hd
          unfold expBaseFn at ha hc
          have hq1 : (j₁ / b) * (B - 1) + (2 ^ (j₁ % b) - 1) ≤ q - unaryBase := by omega
          have hq2 : q - unaryBase < (j₁ / b) * (B - 1) + (2 ^ (j₁ % b + 1) - 1) := by omega
          have hq3 : (j₂ / b) * (B - 1) + (2 ^ (j₂ % b) - 1) ≤ q - unaryBase := by omega
          have hq4 : q - unaryBase < (j₂ / b) * (B - 1) + (2 ^ (j₂ % b + 1) - 1) := by omega
          have hp1 := hpow_le_B d1.2; have hp2 := hpow_le_B d2.2
          by_cases hdiv : j₁ / b = j₂ / b
          · have hmod_ne : j₁ % b ≠ j₂ % b := fun hm =>
              hne (by rw [← Nat.div_add_mod j₁ b, ← Nat.div_add_mod j₂ b, hdiv, hm])
            rw [hdiv] at hq1 hq2
            rcases lt_or_gt_of_ne hmod_ne with hlt | hgt
            · have : 2 ^ (j₁ % b + 1) ≤ 2 ^ (j₂ % b) := Nat.pow_le_pow_right (by decide) hlt
              omega
            · have : 2 ^ (j₂ % b + 1) ≤ 2 ^ (j₁ % b) := Nat.pow_le_pow_right (by decide) hgt
              omega
          · rcases lt_or_gt_of_ne hdiv with hlt | hgt
            · have : (j₁ / b + 1) * (B - 1) ≤ (j₂ / b) * (B - 1) := Nat.mul_le_mul_right (B - 1) hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have : (j₂ / b + 1) * (B - 1) ≤ (j₁ / b) * (B - 1) := Nat.mul_le_mul_right (B - 1) hgt
              rw [Nat.add_mul, Nat.one_mul] at this; omega)
  -- 2. Route `wbTrans` (`wtest`)
  let permWTQ (j : Query) : Query :=
    chooseLtQ j uc_c (addQ unaryBase_c j)
      (chooseLtQ j (addQ uc_c B2_c) (addQ flagsBase_c (subQ j uc_c))
        (chooseLtQ j wbLog_c (addQ dataW_c (subQ j (addQ uc_c B2_c)))
          (addQ wbScrBase_c (subQ j wbLog_c))))
  let addrWT (j : ℕ) : ℕ :=
    if j < uc then unaryBase + j
    else if j < uc + M then flagsBase + (j - uc)
    else if j < wbLog then dataW + (j - (uc + M))
    else wbScrBase + (j - wbLog)
  have haddrWT_lt (j : Fin wbW) : addrWT j.val < W := by
    have := j.isLt
    have hD : dataW ≤ logW := by dsimp [logW, radixColLogical]; omega
    have hL : logW ≤ unaryBase := by dsimp [unaryBase]; omega
    have hU : unaryBase + uc = flagsBase := rfl
    have hF : flagsBase + M = wbScrBase := rfl
    have hS : wbScrBase + wbScr ≤ W := by
      dsimp only [W, radixColWidth, decScrBase, wbScrBase, flagsBase, unaryBase, logW, wbScr, wbW, wbLog, uc, M]; omega
    have hwbLog : wbLog = uc + M + M * bankW := rfl
    have hlogW : logW = dataW + M * bankW := rfl
    have hwbScr : wbScr = wbW - wbLog := rfl
    unfold addrWT
    by_cases h1 : j.val < uc
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : j.val < uc + M
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : j.val < wbLog
        · rw [ite_eq_left h3]; omega
        · rw [ite_eq_right h3]; omega
  let eWT : Fin wbW ↪ Fin W :=
    ⟨fun j => ⟨addrWT j.val, haddrWT_lt j⟩, by
      intro a b hab
      have h := congrArg Fin.val hab
      have hD : dataW ≤ logW := by dsimp [logW, radixColLogical]; omega
      have hL : logW ≤ unaryBase := by dsimp [unaryBase]; omega
      have hU : unaryBase + uc = flagsBase := rfl
      have hF : flagsBase + M = wbScrBase := rfl
      have hwbLog : wbLog = uc + M + M * bankW := rfl
      have hlogW : logW = dataW + M * bankW := rfl
      dsimp only [addrWT] at h
      by_cases ha1 : a.val < uc
      · rw [ite_eq_left ha1] at h
        by_cases hb1 : b.val < uc
        · rw [ite_eq_left hb1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val < uc + M
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h
            by_cases hb3 : b.val < wbLog
            · rw [ite_eq_left hb3] at h; omega
            · rw [ite_eq_right hb3] at h; omega
      · rw [ite_eq_right ha1] at h
        by_cases ha2 : a.val < uc + M
        · rw [ite_eq_left ha2] at h
          by_cases hb1 : b.val < uc
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b.val < uc + M
            · rw [ite_eq_left hb2] at h; exact Fin.ext (by omega)
            · rw [ite_eq_right hb2] at h
              by_cases hb3 : b.val < wbLog
              · rw [ite_eq_left hb3] at h; omega
              · rw [ite_eq_right hb3] at h; omega
        · rw [ite_eq_right ha2] at h
          by_cases ha3 : a.val < wbLog
          · rw [ite_eq_left ha3] at h
            by_cases hb1 : b.val < uc
            · rw [ite_eq_left hb1] at h; omega
            · rw [ite_eq_right hb1] at h
              by_cases hb2 : b.val < uc + M
              · rw [ite_eq_left hb2] at h; omega
              · rw [ite_eq_right hb2] at h
                by_cases hb3 : b.val < wbLog
                · rw [ite_eq_left hb3] at h; exact Fin.ext (by omega)
                · rw [ite_eq_right hb3] at h; omega
          · rw [ite_eq_right ha3] at h
            by_cases hb1 : b.val < uc
            · rw [ite_eq_left hb1] at h; omega
            · rw [ite_eq_right hb1] at h
              by_cases hb2 : b.val < uc + M
              · rw [ite_eq_left hb2] at h; omega
              · rw [ite_eq_right hb2] at h
                by_cases hb3 : b.val < wbLog
                · rw [ite_eq_left hb3] at h; omega
                · rw [ite_eq_right hb3] at h; exact Fin.ext (by omega)⟩
  have heWT_val (j : Fin wbW) : (eWT j).val = addrWT j.val := rfl
  let clampedWT (j : ℕ) : ℕ := if addrWT j < W then addrWT j else 0
  obtain ⟨hWT_read, _⟩ := routeCircuit_read_of_read wbTrans W_c (clampWireQ W_c permWTQ) t clampedWT pWB eWT hpWB_read
    hW_eval
    (fun q i => by
      simp [clampWireQ, permWTQ, W_c, decScrBase_c, wbScr_c, wbScrBase_c, flagsBase_c, unaryBase_c, logW_c,
        wbLog_c, bankW_c, dataW_c, twoB_c, uc_c, B2_c, B_c, b_c, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        constQ_eval, smallQuery_eval, hbQ, hBQ, hWwb_eval, clampedWT, addrWT, W, radixColWidth, decScrBase,
        wbScr, wbW, wbScrBase, flagsBase, unaryBase, logW, radixColLogical, wbLog, weightBatchLogical, dataW,
        radixColDataWidth, bankW, hbankW, uc, M])
    (fun j => by dsimp [clampedWT]; rw [ite_eq_left (haddrWT_lt j), heWT_val])
    (fun j => by dsimp [clampedWT]; split_ifs <;> omega)
  -- 3. Route `emitCountDecode B2_c` (`decode`)
  let decTrans := emitCountDecode B2_c
  let decW := countDecodeWidth M
  obtain ⟨pDec, hpDec_read, hpDec_dep, hpDec_act⟩ :=
    emitCountDecode_read B2_c t (r := M) (by simp [B2_c, B_c, mulQ_eval, constQ_eval, hBQ, M])
  let permDecQ (j : Query) : Query :=
    chooseLtQ j B2_c (addQ flagsBase_c j)
      (chooseLtQ j (addQ B2_c twoB_c) (addQ (mulQ B_c b_c) (subQ j B2_c))
        (addQ decScrBase_c (subQ j (addQ B2_c twoB_c))))
  let addrDec (j : ℕ) : ℕ :=
    if j < M then flagsBase + j
    else if j < M + 2 * b then B * b + (j - M)
    else decScrBase + (j - (M + 2 * b))
  have hdecW_eq : decW = M + 2 * b + M * (2 * b) := by
    unfold decW countDecodeWidth; rw [hclog_B2]
  have haddrDec_lt (j : Fin decW) : addrDec j.val < W := by
    have hj : j.val < M + 2 * b + M * (2 * b) := hdecW_eq ▸ j.isLt
    have hB : B * b + 2 * b ≤ flagsBase := by
      dsimp [flagsBase, unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega
    have hF : flagsBase + M ≤ decScrBase := by dsimp [decScrBase, wbScrBase]; omega
    have hW : decScrBase + M * (2 * b) = W := rfl
    unfold addrDec
    by_cases h1 : j.val < M
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : j.val < M + 2 * b
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]; omega
  let eDec : Fin decW ↪ Fin W :=
    ⟨fun j => ⟨addrDec j.val, haddrDec_lt j⟩, by
      intro a b' hab
      have h := congrArg Fin.val hab
      have hB : B * b + 2 * b ≤ flagsBase := by
        dsimp [flagsBase, unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega
      have hF : flagsBase + M ≤ decScrBase := by dsimp [decScrBase, wbScrBase]; omega
      dsimp only [addrDec] at h
      by_cases ha1 : a.val < M
      · rw [ite_eq_left ha1] at h
        by_cases hb1 : b'.val < M
        · rw [ite_eq_left hb1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b'.val < M + 2 * b
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h; omega
      · rw [ite_eq_right ha1] at h
        by_cases ha2 : a.val < M + 2 * b
        · rw [ite_eq_left ha2] at h
          by_cases hb1 : b'.val < M
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b'.val < M + 2 * b
            · rw [ite_eq_left hb2] at h; exact Fin.ext (by omega)
            · rw [ite_eq_right hb2] at h; omega
        · rw [ite_eq_right ha2] at h
          by_cases hb1 : b'.val < M
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b'.val < M + 2 * b
            · rw [ite_eq_left hb2] at h; omega
            · rw [ite_eq_right hb2] at h; exact Fin.ext (by omega)⟩
  have heDec_val (j : Fin decW) : (eDec j).val = addrDec j.val := rfl
  let clampedDec (j : ℕ) : ℕ := if addrDec j < W then addrDec j else 0
  obtain ⟨hDec_read, _⟩ := routeCircuit_read_of_read decTrans W_c (clampWireQ W_c permDecQ) t clampedDec pDec eDec hpDec_read
    hW_eval
    (fun q i => by
      simp [clampWireQ, permDecQ, W_c, decScrBase_c, wbScr_c, wbScrBase_c, flagsBase_c, unaryBase_c, logW_c,
        wbLog_c, bankW_c, dataW_c, twoB_c, uc_c, B2_c, B_c, b_c, chooseLtQ_eval, addQ_eval,
        subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hbQ, hBQ, hWwb_eval,
        clampedDec, addrDec, W, radixColWidth, decScrBase, wbScr, wbW, wbScrBase, flagsBase, unaryBase, logW,
        radixColLogical, wbLog, weightBatchLogical, dataW, radixColDataWidth, bankW, hbankW, uc, M])
    (fun j => by dsimp [clampedDec]; rw [ite_eq_left (haddrDec_lt j), heDec_val])
    (fun j => by dsimp [clampedDec]; split_ifs <;> omega)
  -- Assemble full program
  let pExp : Program (Fin W) := [lExp]
  let pWT : Program (Fin W) := pWB.map (Layer.rename eWT)
  let pDecR : Program (Fin W) := pDec.map (Layer.rename eDec)
  let p : Program (Fin W) := pExp ++ (pWT ++ (pDecR ++ (pWT ++ pExp)))
  have hp_read : read ((emitRadixColumnOnline bQ B_Q add2b zt2b).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hlExp_read
      (serialGen_read _ _ t W _ _ hWT_read
        (serialGen_read _ _ t W _ _ hDec_read
          (serialGen_read _ _ t W _ _ hWT_read hlExp_read)))
  have hp_dep : depth p = 16 * depth pAdd + 2 * depth pZT + 227 := by
    simp only [p, pExp, pWT, pDecR, depth, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have d1 : pWB.length = 8 * pAdd.length + pZT.length + 110 := hpWB_dep
    have d2 : pDec.length = 5 := hpDec_dep
    omega
  refine ⟨p, hp_read, hp_dep, fun ψ => ?_⟩
  -- Semantic composition on `catalyticInputKet`!
  let fExp (x : Fin W → Bool) : Fin W → Bool := fun q =>
    if h : ∃ j : Fin (B * b), expBaseFn j.val ≤ q.val ∧ q.val < expBaseFn j.val + expWtFn j.val then
      xor (x q) (x ⟨h.choose.val, hIn_lt h.choose.val h.choose.isLt⟩)
    else x q
  have hExp_eq (ξ : Ket (Fin W)) : run pExp ξ = ξ ∘ fExp := hlExp_act ξ
  have hExp_outside (x : Fin W → Bool) (q : Fin W) (hq : q.val < unaryBase ∨ flagsBase ≤ q.val) :
      fExp x q = x q := by
    unfold fExp
    have hno : ¬ ∃ j : Fin (B * b), expBaseFn j.val ≤ q.val ∧ q.val < expBaseFn j.val + expWtFn j.val := by
      rintro ⟨j, ha, hb'⟩
      rw [hexp_range j.isLt] at hb'
      have d := hdiv_Bb j.isLt; have hp1 := hpow_le_B d.2
      have hd : (j.val / b + 1) * (B - 1) ≤ B * (B - 1) := Nat.mul_le_mul_right (B - 1) d.1
      have hBB : B * (B - 1) ≤ B * B - 1 := by
        have : B * (B - 1) + B = B * B := by
          have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
        omega
      have hstep : (j.val / b) * (B - 1) + (2 ^ (j.val % b + 1) - 1) ≤ (j.val / b + 1) * (B - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      dsimp only [expBaseFn, flagsBase, uc] at ha hb' hq; omega
    exact dite_eq_right hno
  -- `pWB` viewed as a `catalyticInputKet` program on `Fin wbW` (`dataW = uc + M`, `S = M`)
  let wbXorFlat (x : Fin (uc + M) → Bool) : Fin (uc + M) → Bool :=
    fun q =>
      if h : uc ≤ q.val then
        xor (x q) (decide (Exact.WeightProbe.weight (fun i : Fin uc => x ⟨i.val, by omega⟩) = q.val - uc))
      else x q
  have hpWB_cat : ∀ φ : Ket (Fin (uc + M)),
      run pWB (catalyticInputKet uc M (uc + M) wbW hwbLog_le φ) =
        catalyticInputKet uc M (uc + M) wbW hwbLog_le (φ ∘ wbXorFlat) := by
    intro φ
    have hconv (ξ : Ket (Fin (uc + M))) :
        catalyticInputKet uc M (uc + M) wbW hwbLog_le ξ =
          weightBatchInputKet hwbLog_le (fun u => ξ (u ∘ finSumFinEquiv.symm)) := by
      funext x
      unfold catalyticInputKet weightBatchInputKet
      simp only [weightBatchLogical]
      by_cases hsc : ∀ q : Fin wbW, uc + M + M * cosetBankWidth uc ≤ q.val → x q = false
      · rw [ite_eq_left hsc, ite_eq_left hsc]
        apply congrArg (· * ∏ s : Fin M, cosetBankKet uc (fun j : Fin (cosetBankWidth uc) =>
          x ⟨uc + M + s.val * cosetBankWidth uc + j.val, by
            have hs : (s.val + 1) * cosetBankWidth uc ≤ M * cosetBankWidth uc := Nat.mul_le_mul_right _ s.isLt
            have hj : s.val * cosetBankWidth uc + j.val < (s.val + 1) * cosetBankWidth uc := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            have hle := hwbLog_le; dsimp only [wbLog, weightBatchLogical] at hle; omega⟩))
        apply congrArg ξ; funext q
        by_cases hq : q.val < uc
        · have hs : finSumFinEquiv.symm q = Sum.inl ⟨q.val, hq⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
          change x ⟨q.val, _⟩ = (Sum.elim _ _ ∘ finSumFinEquiv.symm) q
          simp [hs]
        · have hs : finSumFinEquiv.symm q = Sum.inr ⟨q.val - uc, by omega⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
            apply Fin.ext; simp [finSumFinEquiv]; omega
          change x ⟨q.val, _⟩ = (Sum.elim _ _ ∘ finSumFinEquiv.symm) q
          simp only [Function.comp_apply, hs, Sum.elim_inr]
          apply congrArg x; apply Fin.ext; dsimp; omega
      · rw [ite_eq_right hsc, ite_eq_right hsc]
    rw [hconv φ, hpWB_act, hconv (φ ∘ wbXorFlat)]
    apply congrArg (weightBatchInputKet hwbLog_le); funext u
    simp only [Function.comp_apply]
    apply congrArg φ
    funext q
    by_cases hq : q.val < uc
    · have hs : finSumFinEquiv.symm q = Sum.inl ⟨q.val, hq⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      simp [wbXorFlat, show ¬ (uc ≤ q.val) by omega, hs, weightBatchXor]
    · have hs : finSumFinEquiv.symm q = Sum.inr ⟨q.val - uc, by omega⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [finSumFinEquiv]; omega
      simp only [wbXorFlat, show uc ≤ q.val by omega, ↓reduceDIte, Function.comp_apply, hs,
        weightBatchXor, Sum.elim_inr, id]
      have hfn : (fun i : Fin uc => (fun v => u (finSumFinEquiv.symm v)) ⟨i.val, by omega⟩) = (u ∘ Sum.inl) := by
        funext i
        have hi : finSumFinEquiv.symm (⟨i.val, by omega⟩ : Fin (uc + M)) = Sum.inl i := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
        simp [hi]
      simp only [hfn]
  -- Helper: `pWT` acts as `ξ ∘ placedInvolutive _ eWT wbXorFlat` on any ket factoring out the `M` banks with clean `wbScr`!
  have heWT_val (j : Fin wbW) : (eWT j).val = addrWT j.val := rfl
  have heDec_val (j : Fin decW) : (eDec j).val = addrDec j.val := rfl
  have hwbData_le : uc + M ≤ wbW := by
    have := hwbLog_le; dsimp only [wbLog, weightBatchLogical] at this; omega
  have hdecData_le : M + Nat.clog 2 M ≤ decW := by
    dsimp only [decW, countDecodeWidth]; omega
  let bankWire (m : Fin M) (j : Fin bankW) : Fin W :=
    ⟨dataW + m.val * bankW + j.val, by
      have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right bankW m.isLt
      have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      have hlw := radixColLogical_le_width b B W_add2b W_zt2b
      dsimp only [W, radixColLogical, dataW, M, bankW, uc] at hlw hm hj ⊢; omega⟩
  have hlog_def : dataW + M * cosetBankWidth uc = logW := rfl
  have hlog_def2 : radixColDataWidth b B + (B * B) * cosetBankWidth (B * B - 1) = logW := rfl
  let fWT : (Fin W → Bool) → (Fin W → Bool) := placedInvolutive hwbData_le eWT wbXorFlat
  let fDec : (Fin W → Bool) → (Fin W → Bool) := placedInvolutive hdecData_le eDec (countDecodeWord M)
  have hpWT_step (ξ ξRest : Ket (Fin W))
      (hfac : ∀ x, ξ x = (∏ m : Fin M, cosetBankKet uc (fun j => x (bankWire m j))) * ξRest x)
      (hind : ∀ x y, (∀ q : Fin W, (q.val < dataW ∨ unaryBase ≤ q.val) → x q = y q) → ξRest x = ξRest y)
      (hcl : ∀ x, (∃ q : Fin W, wbScrBase ≤ q.val ∧ q.val < decScrBase ∧ x q = true) → ξRest x = 0) :
      run pWT ξ = ξ ∘ fWT := by
    refine placed_catalytic_perm hwbLog_le eWT pWB wbXorFlat hpWB_cat ξ ξRest ?_ ?_ ?_
    · intro x; rw [hfac x]
      apply congrArg (· * ξRest x)
      apply Finset.prod_congr rfl; intro m _; apply congrArg (cosetBankKet uc); funext j
      apply congrArg x; apply Fin.ext
      rw [heWT_val]; dsimp only [addrWT, bankWire]
      have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right bankW m.isLt
      have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by dsimp only [wbLog, weightBatchLogical, bankW, uc] at hm hj ⊢; omega)]
      dsimp only [bankW, uc]; omega
    · intro x y hxy hsc
      apply hind x y; intro q hq
      by_cases hws : wbScrBase ≤ q.val ∧ q.val < decScrBase
      · let j : Fin wbW := ⟨wbLog + (q.val - wbScrBase), by
          have := hwbLog_le; dsimp only [decScrBase, wbScr] at hws; omega⟩
        have heq : eWT j = q := by
          apply Fin.ext; rw [heWT_val]; dsimp only [addrWT, j]
          rw [ite_eq_right (by dsimp only [wbLog, weightBatchLogical]; omega),
              ite_eq_right (by dsimp only [wbLog, weightBatchLogical]; omega),
              ite_eq_right (by omega), Nat.add_sub_cancel_left]; omega
        rw [← heq]; exact hsc j (by dsimp only [j, wbLog, weightBatchLogical]; omega)
      · apply hxy q; intro j hj heq
        have hv := congrArg Fin.val heq; rw [heWT_val] at hv; dsimp only [addrWT] at hv
        have h1 : ¬ j.val < uc := by omega
        have h2 : ¬ j.val < uc + M := by omega
        by_cases h3 : j.val < wbLog
        · simp only [h1, h2, h3, ite_false, ite_true] at hv
          dsimp only [unaryBase, logW, radixColLogical, wbLog, weightBatchLogical, dataW, M, bankW, uc] at hq h3 hv; omega
        · simp only [h1, h2, h3, ite_false] at hv
          have := j.isLt; dsimp only [decScrBase, wbScr] at hws; omega
    · intro x ⟨j, hj, hxt⟩
      apply hcl x
      refine ⟨eWT j, ?_, ?_, hxt⟩
      · rw [heWT_val]; dsimp only [addrWT]
        have hcl' : wbLog ≤ j.val := hj
        rw [ite_eq_right (by dsimp only [wbLog, weightBatchLogical] at hcl'; omega),
            ite_eq_right (by dsimp only [wbLog, weightBatchLogical] at hcl'; omega),
            ite_eq_right (by omega)]
        omega
      · rw [heWT_val]; dsimp only [addrWT]
        have hcl' : wbLog ≤ j.val := hj
        rw [ite_eq_right (by dsimp only [wbLog, weightBatchLogical] at hcl'; omega),
            ite_eq_right (by dsimp only [wbLog, weightBatchLogical] at hcl'; omega),
            ite_eq_right (by omega)]
        have := j.isLt; dsimp only [decScrBase, wbScr]; omega
  -- Helper: `fWT` leaves everything outside `flagsBase .. flagsBase + M` unchanged, and XORs weight check into `flags`!
  have hfWT_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < flagsBase ∨ wbScrBase ≤ q.val) :
      fWT x q = x q := by
    dsimp only [fWT]
    by_cases hqU : unaryBase ≤ q.val ∧ q.val < flagsBase
    · have he : eWT ⟨q.val - unaryBase, by have := hwbData_le; dsimp only [flagsBase] at hqU; omega⟩ = q := by
        apply Fin.ext; rw [heWT_val]; dsimp only [addrWT]; rw [ite_eq_left (by dsimp only [flagsBase] at hqU; omega)]; omega
      rw [← he, placedInvolutive_at_data hwbData_le eWT wbXorFlat x ⟨q.val - unaryBase, by dsimp only [flagsBase] at hqU; omega⟩]
      simp [wbXorFlat, show ¬ (uc ≤ q.val - unaryBase) by dsimp only [flagsBase] at hqU; omega, he]
    · have hno : q ∉ Set.range eWT ∨ ∃ j : Fin wbW, uc + M ≤ j.val ∧ eWT j = q := by
        by_cases hin : q ∈ Set.range eWT
        · obtain ⟨j, rfl⟩ := hin
          right; refine ⟨j, ?_, rfl⟩
          rw [heWT_val] at hq hqU; dsimp only [addrWT] at hq hqU
          by_cases h1 : j.val < uc
          · simp only [h1, ite_true] at hq hqU; dsimp only [flagsBase] at hqU; omega
          · by_cases h2 : j.val < uc + M
            · simp only [h1, h2, ite_false, ite_true] at hq hqU; dsimp only [wbScrBase] at hq; omega
            · omega
        · exact Or.inl hin
      rcases hno with hout | ⟨j, hj, rfl⟩
      · exact placedInvolutive_outside hwbData_le eWT wbXorFlat x q hout
      · exact placedInvolutive_at_scratch hwbData_le eWT wbXorFlat x j hj
  have hfWT_flag (x : Fin W → Bool) (m : Fin M) :
      fWT x ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩ =
        xor (x ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩)
          (decide (Exact.WeightProbe.weight
            (fun i : Fin uc => x ⟨unaryBase + i.val, hUnary_lt i.val i.isLt⟩) = m.val)) := by
    have he : eWT ⟨uc + m.val, by have := hwbData_le; omega⟩ =
        ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩ := by
      apply Fin.ext; rw [heWT_val]; dsimp only [addrWT]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only [flagsBase]; omega
    dsimp only [fWT]
    rw [← he, placedInvolutive_at_data hwbData_le eWT wbXorFlat x ⟨uc + m.val, by omega⟩]
    simp only [wbXorFlat, show uc ≤ uc + m.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left, he]
    apply congrArg (xor _); apply congrArg (fun n : ℕ => decide (n = m.val))
    apply congrArg Exact.WeightProbe.weight; funext i
    apply congrArg x; apply Fin.ext; rw [heWT_val]; dsimp only [addrWT]; rw [ite_eq_left i.isLt]
  -- Helper: `fDec` leaves everything outside `[B * b, B * b + 2 * b)` unchanged!
  have hfDec_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < B * b ∨ dataW ≤ q.val) :
      fDec x q = x q := by
    dsimp only [fDec]
    by_cases hqF : flagsBase ≤ q.val ∧ q.val < wbScrBase
    · have he : eDec ⟨q.val - flagsBase, by have := hdecData_le; dsimp only [wbScrBase] at hqF; omega⟩ = q := by
        apply Fin.ext; rw [heDec_val]; dsimp only [addrDec]; rw [ite_eq_left (by dsimp only [wbScrBase] at hqF; omega)]; omega
      rw [← he, placedInvolutive_at_data hdecData_le eDec (countDecodeWord M) x
        ⟨q.val - flagsBase, by dsimp only [wbScrBase] at hqF; omega⟩]
      simp [countDecodeWord, show ¬ (M ≤ q.val - flagsBase) by dsimp only [wbScrBase] at hqF; omega, he]
    · by_cases hin : q ∈ Set.range eDec
      · obtain ⟨j, rfl⟩ := hin
        have hj : M + Nat.clog 2 M ≤ j.val := by
          rw [hclog_B2]
          rw [heDec_val] at hq hqF; dsimp only [addrDec] at hq hqF
          by_cases h1 : j.val < M
          · simp only [h1, ite_true] at hq hqF; dsimp only [wbScrBase] at hqF; omega
          · by_cases h2 : j.val < M + 2 * b
            · simp only [h1, h2, ite_false, ite_true] at hq hqF; dsimp only [dataW, radixColDataWidth] at hq; omega
            · omega
        exact placedInvolutive_at_scratch hdecData_le eDec (countDecodeWord M) x j hj
      · exact placedInvolutive_outside hdecData_le eDec (countDecodeWord M) x q hin
  have hfDec_out (x : Fin W → Bool) (j : Fin (2 * b)) :
      fDec x ⟨B * b + j.val, hOut_lt j.val j.isLt⟩ =
        xor (x ⟨B * b + j.val, hOut_lt j.val j.isLt⟩)
          (ShorCountDecode.column (c := Nat.clog 2 M)
            (fun m : Fin M => x ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩)
            ⟨j.val, by change j.val < Nat.clog 2 (B * B); rw [hclog_B2]; exact j.isLt⟩) := by
    have hMj_lt : M + j.val < M + Nat.clog 2 M := by
      change M + j.val < M + Nat.clog 2 (B * B); rw [hclog_B2]; omega
    have he : eDec ⟨M + j.val, hMj_lt.trans_le hdecData_le⟩ =
        ⟨B * b + j.val, hOut_lt j.val j.isLt⟩ := by
      apply Fin.ext; rw [heDec_val]; dsimp only [addrDec]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fDec]
    rw [← he, placedInvolutive_at_data hdecData_le eDec (countDecodeWord M) x ⟨M + j.val, hMj_lt⟩]
    simp only [countDecodeWord, show M ≤ M + j.val by omega, ↓reduceDIte, he]
    apply congrArg (xor _)
    have hj_fin : (⟨M + j.val - M, by change M + j.val - M < Nat.clog 2 (B * B); rw [hclog_B2]; omega⟩ : Fin (Nat.clog 2 M)) =
        ⟨j.val, by change j.val < Nat.clog 2 (B * B); rw [hclog_B2]; exact j.isLt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj_fin]
    apply congrArg (fun f => ShorCountDecode.column (c := Nat.clog 2 M) f _)
    funext m; apply congrArg x; apply Fin.ext; rw [heDec_val]; dsimp only [addrDec]; rw [ite_eq_left m.isLt]
  -- Now chain the 5 steps!
  let ψ0 := catalyticInputKet uc M dataW W (radixColLogical_le_width b B W_add2b W_zt2b) ψ
  let ψ0Rest (x : Fin W → Bool) : ℂ :=
    if ∀ q : Fin W, logW ≤ q.val → x q = false then
      ψ (fun i : Fin dataW => x ⟨i.val, i.isLt.trans_le (by have := radixColLogical_le_width b B W_add2b W_zt2b; dsimp only [W, radixColLogical, dataW] at this ⊢; omega)⟩)
    else 0
  have hψ0_fac (x : Fin W → Bool) :
      ψ0 x = (∏ m : Fin M, cosetBankKet uc (fun j => x (bankWire m j))) * ψ0Rest x := by
    unfold ψ0 catalyticInputKet ψ0Rest
    simp only [hlog_def]
    by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
    · rw [ite_eq_left hsc, ite_eq_left hsc, mul_comm]
    · rw [ite_eq_right hsc, ite_eq_right hsc, mul_zero]
  have hS1 : run pExp ψ0 = ψ0 ∘ fExp := hExp_eq ψ0
  have hS2 : run pWT (ψ0 ∘ fExp) = (ψ0 ∘ fExp) ∘ fWT := by
    refine hpWT_step (ψ0 ∘ fExp) (ψ0Rest ∘ fExp)
      (fun x => by
        simp only [Function.comp_apply, hψ0_fac (fExp x)]
        apply congrArg (· * ψ0Rest (fExp x))
        apply Finset.prod_congr rfl; intro m _; apply congrArg (cosetBankKet uc); funext j
        rw [hExp_outside x (bankWire m j) (Or.inl (by
          have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right bankW m.isLt
          have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          dsimp only [bankWire, unaryBase, logW, radixColLogical, dataW, M, bankW, uc] at hm hj ⊢; omega))])
      (fun x y hxy => by
        simp only [Function.comp_apply, ψ0Rest]
        have hf_eq (q : Fin W) (hq : q.val < dataW ∨ unaryBase ≤ q.val) : fExp x q = fExp y q := by
          unfold fExp
          split
          · rename_i hex
            rw [hxy q hq, hxy ⟨hex.choose.val, _⟩ (Or.inl (by dsimp only [dataW, radixColDataWidth]; omega))]
          · exact hxy q hq
        have hiff : (∀ q : Fin W, logW ≤ q.val → fExp x q = false) ↔ (∀ q : Fin W, logW ≤ q.val → fExp y q = false) := by
          constructor <;> intro h q hq <;> [rw [← hf_eq q (Or.inr hq)]; rw [hf_eq q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → fExp x q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
          apply congrArg ψ; funext i; exact hf_eq _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq1, hq2, hxt⟩ => by
        simp only [Function.comp_apply, ψ0Rest]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → fExp x q' = false := by
          intro h
          have := h q (by dsimp only [wbScrBase, flagsBase, unaryBase] at hq1; omega)
          rw [hExp_outside x q (Or.inr (by dsimp only [wbScrBase] at hq1; omega)), hxt] at this
          cases this
        rw [ite_eq_right hno])
  have hS3 : run pDecR ((ψ0 ∘ fExp) ∘ fWT) = ((ψ0 ∘ fExp) ∘ fWT) ∘ fDec := by
    refine placed_cleanPrefix_perm hdecData_le eDec pDec (countDecodeWord M) hpDec_act _ ?_
    intro x ⟨j, hj, hxt⟩
    have hej : decScrBase ≤ (eDec j).val := by
      rw [heDec_val]; dsimp only [addrDec]; rw [hclog_B2] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    simp only [Function.comp_apply, ψ0]
    refine catalyticInputKet_eq_zero_of_scratch _ ψ _ (eDec j)
      (by rw [hlog_def]; dsimp only [decScrBase, wbScrBase, flagsBase, unaryBase] at hej; omega) ?_
    rw [hExp_outside _ (eDec j) (Or.inr (by dsimp only [decScrBase, wbScrBase] at hej; omega)),
        hfWT_other x (eDec j) (Or.inr (by dsimp only [decScrBase] at hej; omega)), hxt]
  have hS4 : run pWT (((ψ0 ∘ fExp) ∘ fWT) ∘ fDec) = (((ψ0 ∘ fExp) ∘ fWT) ∘ fDec) ∘ fWT := by
    refine hpWT_step (((ψ0 ∘ fExp) ∘ fWT) ∘ fDec) (((ψ0Rest ∘ fExp) ∘ fWT) ∘ fDec)
      (fun x => by
        simp only [Function.comp_apply, hψ0_fac (fExp (fWT (fDec x)))]
        apply congrArg (· * ψ0Rest (fExp (fWT (fDec x))))
        apply Finset.prod_congr rfl; intro m _; apply congrArg (cosetBankKet uc); funext j
        have hqB : (bankWire m j).val < unaryBase := by
          have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right bankW m.isLt
          have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          dsimp only [bankWire, unaryBase, logW, radixColLogical, dataW, M, bankW, uc] at hm hj ⊢; omega
        rw [hExp_outside _ (bankWire m j) (Or.inl hqB),
            hfWT_other _ (bankWire m j) (Or.inl (by dsimp only [flagsBase]; omega)),
            hfDec_other _ (bankWire m j) (Or.inr (by dsimp only [bankWire]; omega))])
      (fun x y hxy => by
        simp only [Function.comp_apply, ψ0Rest]
        have hD (q : Fin W) (hq : q.val < dataW ∨ unaryBase ≤ q.val) : fDec x q = fDec y q := by
          by_cases hqO : B * b ≤ q.val ∧ q.val < dataW
          · have hq_eq : q = ⟨B * b + (q.val - B * b), hOut_lt (q.val - B * b) (by dsimp only [dataW, radixColDataWidth] at hqO; omega)⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hq_eq, hfDec_out x ⟨q.val - B * b, by dsimp only [dataW, radixColDataWidth] at hqO; omega⟩,
                hfDec_out y ⟨q.val - B * b, by dsimp only [dataW, radixColDataWidth] at hqO; omega⟩]
            rw [hxy _ (Or.inl (by dsimp only [dataW, radixColDataWidth] at hqO ⊢; omega))]
            apply congrArg (xor _); apply congrArg (fun f => ShorCountDecode.column (c := Nat.clog 2 M) f _)
            funext m; exact hxy _ (Or.inr (by dsimp only [flagsBase]; omega))
          · rw [hfDec_other x q (by omega), hfDec_other y q (by omega)]; exact hxy q hq
        have hW' (q : Fin W) (hq : q.val < dataW ∨ unaryBase ≤ q.val) : fWT (fDec x) q = fWT (fDec y) q := by
          by_cases hqF : flagsBase ≤ q.val ∧ q.val < wbScrBase
          · have hq_eq : q = ⟨flagsBase + (q.val - flagsBase), hFlag_lt (q.val - flagsBase) (by dsimp only [wbScrBase] at hqF; omega)⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hq_eq, hfWT_flag (fDec x) ⟨q.val - flagsBase, by dsimp only [wbScrBase] at hqF; omega⟩,
                hfWT_flag (fDec y) ⟨q.val - flagsBase, by dsimp only [wbScrBase] at hqF; omega⟩]
            rw [hD _ (Or.inr (by dsimp only [flagsBase]; omega))]
            apply congrArg (xor _); apply congrArg (fun f => decide (Exact.WeightProbe.weight f = _))
            funext i; exact hD _ (Or.inr (by dsimp only; omega))
          · rw [hfWT_other (fDec x) q (by omega), hfWT_other (fDec y) q (by omega)]; exact hD q hq
        have hE (q : Fin W) (hq : q.val < dataW ∨ unaryBase ≤ q.val) :
            fExp (fWT (fDec x)) q = fExp (fWT (fDec y)) q := by
          unfold fExp
          split
          · rename_i hex
            rw [hW' q hq, hW' ⟨hex.choose.val, _⟩ (Or.inl (by dsimp only [dataW, radixColDataWidth]; omega))]
          · exact hW' q hq
        have hiff : (∀ q : Fin W, logW ≤ q.val → fExp (fWT (fDec x)) q = false) ↔
            (∀ q : Fin W, logW ≤ q.val → fExp (fWT (fDec y)) q = false) := by
          constructor <;> intro h q hq <;> [rw [← hE q (Or.inr hq)]; rw [hE q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → fExp (fWT (fDec x)) q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
          apply congrArg ψ; funext i; exact hE _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨q, hq1, hq2, hxt⟩ => by
        simp only [Function.comp_apply, ψ0Rest]
        have hno : ¬ ∀ q' : Fin W, logW ≤ q'.val → fExp (fWT (fDec x)) q' = false := by
          intro h
          have := h q (by dsimp only [wbScrBase, flagsBase, unaryBase] at hq1; omega)
          rw [hExp_outside _ q (Or.inr (by dsimp only [wbScrBase] at hq1; omega)),
              hfWT_other _ q (Or.inr hq1),
              hfDec_other x q (Or.inr (by dsimp only [wbScrBase, flagsBase, unaryBase, logW, radixColLogical] at hq1; omega)),
              hxt] at this
          cases this
        rw [ite_eq_right hno])
  have hS5 : run pExp ((((ψ0 ∘ fExp) ∘ fWT) ∘ fDec) ∘ fWT) =
      ((((ψ0 ∘ fExp) ∘ fWT) ∘ fDec) ∘ fWT) ∘ fExp := hExp_eq _
  change run p ψ0 = _
  simp only [p, run_append, hS1, hS2, hS3, hS4, hS5]
  -- Evaluate the 5-step composite `x5 = fExp (fWT (fDec (fWT (fExp x))))`!
  funext x
  simp only [Function.comp_apply]
  let x1 := fExp x
  let x2 := fWT x1
  let x3 := fDec x2
  let x4 := fWT x3
  let x5 := fExp x4
  -- Show `x5` leaves all wires outside `[B*b, dataW)` unchanged (in particular all scratch & banks!),
  -- and on clean scratch computes `radixColWord b B` on `[0, dataW)`!
  have hx1_nonU (q : Fin W) (hq : q.val < unaryBase ∨ flagsBase ≤ q.val) : x1 q = x q :=
    hExp_outside x q hq
  have hx2_nonF (q : Fin W) (hq : q.val < flagsBase ∨ wbScrBase ≤ q.val) : x2 q = x1 q :=
    hfWT_other x1 q hq
  have hx3_nonO (q : Fin W) (hq : q.val < B * b ∨ dataW ≤ q.val) : x3 q = x2 q :=
    hfDec_other x2 q hq
  have hx4_nonF (q : Fin W) (hq : q.val < flagsBase ∨ wbScrBase ≤ q.val) : x4 q = x3 q :=
    hfWT_other x3 q hq
  have hx5_nonU (q : Fin W) (hq : q.val < unaryBase ∨ flagsBase ≤ q.val) : x5 q = x4 q :=
    hExp_outside x4 q hq
  -- In particular `x4` equals `x1` everywhere outside `[B*b, dataW)`:
  have hx4_eq_x1 (q : Fin W) (hq : q.val < B * b ∨ dataW ≤ q.val) : x4 q = x1 q := by
    by_cases hqF : flagsBase ≤ q.val ∧ q.val < wbScrBase
    · have hq_eq : q = ⟨flagsBase + (q.val - flagsBase), hFlag_lt (q.val - flagsBase) (by dsimp only [wbScrBase] at hqF; omega)⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hq_eq]
      have hx3U (i : Fin uc) : x3 ⟨unaryBase + i.val, hUnary_lt i.val i.isLt⟩ =
          x1 ⟨unaryBase + i.val, hUnary_lt i.val i.isLt⟩ := by
        rw [hx3_nonO _ (Or.inr (by dsimp only [unaryBase, logW, radixColLogical]; omega)),
            hx2_nonF _ (Or.inl (by dsimp only [flagsBase]; omega))]
      have hx3F : x3 ⟨flagsBase + (q.val - flagsBase), hFlag_lt (q.val - flagsBase) (by dsimp only [wbScrBase] at hqF; omega)⟩ =
          x2 ⟨flagsBase + (q.val - flagsBase), hFlag_lt (q.val - flagsBase) (by dsimp only [wbScrBase] at hqF; omega)⟩ :=
        hx3_nonO _ (Or.inr (by dsimp only [flagsBase, unaryBase, logW, radixColLogical]; omega))
      dsimp only [x4]
      rw [hfWT_flag x3 ⟨q.val - flagsBase, by dsimp only [wbScrBase] at hqF; omega⟩, hx3F]
      dsimp only [x2]
      rw [hfWT_flag x1 ⟨q.val - flagsBase, by dsimp only [wbScrBase] at hqF; omega⟩]
      simp_rw [hx3U]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hx4_nonF q (by omega), hx3_nonO q hq, hx2_nonF q (by omega)]
  -- And `x5` equals `x` everywhere outside `[B*b, dataW)`!
  have hx5_eq_x (q : Fin W) (hq : q.val < B * b ∨ dataW ≤ q.val) : x5 q = x q := by
    by_cases hqU : unaryBase ≤ q.val ∧ q.val < flagsBase
    · dsimp only [x5, fExp]
      by_cases hex : ∃ j : Fin (B * b), expBaseFn j.val ≤ q.val ∧ q.val < expBaseFn j.val + expWtFn j.val
      · rw [dite_eq_left hex, hx4_eq_x1 q hq,
            hx4_eq_x1 ⟨hex.choose.val, _⟩ (Or.inl (by dsimp only; exact hex.choose.isLt)),
            hx1_nonU ⟨hex.choose.val, _⟩ (Or.inl (by dsimp only [unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; have := hex.choose.isLt; omega))]
        dsimp only [x1, fExp]
        rw [dite_eq_left hex, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right hex, hx4_eq_x1 q hq]
        dsimp only [x1, fExp]; rw [dite_eq_right hex]
    · rw [hx5_nonU q (by omega), hx4_eq_x1 q hq, hx1_nonU q (by omega)]
  unfold ψ0 catalyticInputKet
  simp only [hlog_def, hlog_def2]
  have hsc_iff : (∀ q : Fin W, logW ≤ q.val → x5 q = false) ↔ (∀ q : Fin W, logW ≤ q.val → x q = false) := by
    constructor <;> intro h q hq <;>
      [rw [← hx5_eq_x q (Or.inr (by dsimp only [logW, radixColLogical] at hq; omega))];
       rw [hx5_eq_x q (Or.inr (by dsimp only [logW, radixColLogical] at hq; omega))]] <;> exact h q hq
  by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
  · rw [ite_eq_left (hsc_iff.mpr hsc), ite_eq_left hsc]
    -- Banks are untouched
    have hbanks :
        (∏ m : Fin M, cosetBankKet uc (fun j => x5 (bankWire m j))) =
        ∏ m : Fin M, cosetBankKet uc (fun j => x (bankWire m j)) := by
      apply Finset.prod_congr rfl; intro m _; apply congrArg (cosetBankKet uc); funext j
      exact hx5_eq_x (bankWire m j) (Or.inr (by dsimp only [bankWire]; omega))
    change _ * (∏ m : Fin M, cosetBankKet uc (fun j => x5 (bankWire m j))) =
        _ * (∏ m : Fin M, cosetBankKet uc (fun j => x (bankWire m j)))
    rw [hbanks]
    apply congrArg (· * _); apply congrArg ψ; funext q
    by_cases hqO : B * b ≤ q.val
    · -- Output bit `j = q.val - B * b < 2 * b`!
      have hj_lt : q.val - B * b < 2 * b := by have := q.isLt; dsimp only [dataW, radixColDataWidth] at this; omega
      have hq_fin : (⟨q.val, q.isLt.trans_le (by have := radixColLogical_le_width b B W_add2b W_zt2b; dsimp only [W, radixColLogical, dataW] at this ⊢; omega)⟩ : Fin W) =
          ⟨B * b + (q.val - B * b), hOut_lt (q.val - B * b) hj_lt⟩ :=
        Fin.ext (by dsimp; omega)
      change x5 _ = _
      rw [hq_fin,
          hx5_nonU _ (Or.inl (by dsimp only [unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega)),
          hx4_nonF _ (Or.inl (by dsimp only [flagsBase, unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega))]
      dsimp [x3]
      rw [hfDec_out x2 ⟨q.val - B * b, hj_lt⟩,
          hx2_nonF _ (Or.inl (by dsimp only [flagsBase, unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega)),
          hx1_nonU _ (Or.inl (by dsimp only [unaryBase, logW, radixColLogical, dataW, radixColDataWidth]; omega))]
      -- Compute the Hamming weight of `x1` on `unaryBase .. unaryBase + uc`!
      let digitSum := ∑ d : Fin B,
        wordVal (fun i : Fin b => x ⟨d.val * b + i.val, hIn_lt _ (by
          have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
          have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
          omega)⟩)
      have hdigitSum_lt : digitSum < M := by
        have hle : digitSum ≤ ∑ _d : Fin B, (B - 1) := by
          apply Finset.sum_le_sum; intro d _
          have := wordVal_lt (fun i : Fin b => x ⟨d.val * b + i.val, hIn_lt _ (by
            have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
            have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
            omega)⟩)
          rw [← hB_pow] at this; omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        have : B * (B - 1) + B = B * B := by
          have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
        dsimp only [M]; omega
      have hwt_eq : Exact.WeightProbe.weight
          (fun i : Fin uc => x1 ⟨unaryBase + i.val, hUnary_lt i.val i.isLt⟩) =
          digitSum := by
        -- Partition `Fin uc` by the `B * b` disjoint blocks of lengths `2^i`!
        let fU (i : Fin uc) : ℕ :=
          (x1 ⟨unaryBase + i.val, hUnary_lt i.val i.isLt⟩).toNat
        change ∑ i : Fin uc, fU i = digitSum
        have hcell (d : Fin B) (i : Fin b) (o : Fin (2 ^ i.val)) :
            let pos := d.val * (B - 1) + (2 ^ i.val - 1) + o.val
            have hpos : pos < uc := by
              have hp1 := hpow_le_B i.isLt
              have h1 := hpow_pos i.val
              have h2 : 2 ^ i.val - 1 + o.val < 2 ^ (i.val + 1) - 1 := by rw [pow_succ]; have := o.isLt; omega
              have hd : (d.val + 1) * (B - 1) ≤ B * (B - 1) := Nat.mul_le_mul_right (B - 1) d.isLt
              have hBB : B * (B - 1) ≤ uc := by
                have : B * (B - 1) + B = B * B := by
                  have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
                  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
                dsimp only [uc]; omega
              have hstep : d.val * (B - 1) + (2 ^ (i.val + 1) - 1) ≤ (d.val + 1) * (B - 1) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            fU ⟨pos, hpos⟩ = (x ⟨d.val * b + i.val, hIn_lt _ (by
              have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
              have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
              omega)⟩).toNat := by
          intro pos hpos
          have hg_lt : d.val * b + i.val < B * b := by
            have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
            have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
            omega
          have hdiv_g : (d.val * b + i.val) / b = d.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
          have hmod_g : (d.val * b + i.val) % b = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          have hex : ∃ j : Fin (B * b), expBaseFn j.val ≤ unaryBase + pos ∧ unaryBase + pos < expBaseFn j.val + expWtFn j.val :=
            ⟨⟨d.val * b + i.val, hg_lt⟩,
              by unfold expBaseFn; dsimp [pos]; rw [hdiv_g, hmod_g]; omega,
              by unfold expBaseFn expWtFn; dsimp [pos]; rw [hdiv_g, hmod_g]; have := o.isLt; omega⟩
          have hch : hex.choose.val = d.val * b + i.val := by
            by_contra hne
            have hspec := hex.choose_spec
            have h1 := hdiv_Bb hex.choose.isLt
            have h2 := hdiv_Bb hg_lt
            have hqA := hspec.1; have hqB := hspec.2
            rw [hexp_range hex.choose.isLt] at hqB
            unfold expBaseFn at hqA
            have hp1 := hpow_le_B h1.2; have hp2 := hpow_le_B i.isLt
            have ho_lt := o.isLt; have h1p := hpow_pos i.val
            have hpos_lo : d.val * (B - 1) + (2 ^ i.val - 1) ≤ pos := by omega
            have hpos_hi : pos < d.val * (B - 1) + (2 ^ (i.val + 1) - 1) := by rw [pow_succ]; omega
            by_cases hd_eq : hex.choose.val / b = d.val
            · have hm_ne : hex.choose.val % b ≠ i.val := fun hm =>
                hne (by rw [← Nat.div_add_mod hex.choose.val b, hd_eq, hm, Nat.mul_comm])
              rw [hd_eq] at hqA hqB
              rcases lt_or_gt_of_ne hm_ne with hlt | hgt
              · have : 2 ^ (hex.choose.val % b + 1) ≤ 2 ^ i.val := Nat.pow_le_pow_right (by decide) hlt
                omega
              · have : 2 ^ (i.val + 1) ≤ 2 ^ (hex.choose.val % b) := Nat.pow_le_pow_right (by decide) hgt
                omega
            · rcases lt_or_gt_of_ne hd_eq with hlt | hgt
              · have : (hex.choose.val / b + 1) * (B - 1) ≤ d.val * (B - 1) := Nat.mul_le_mul_right (B - 1) hlt
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have : (d.val + 1) * (B - 1) ≤ (hex.choose.val / b) * (B - 1) := Nat.mul_le_mul_right (B - 1) hgt
                rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp [fU, x1, fExp]
          rw [dite_eq_left hex, hsc ⟨unaryBase + pos, hUnary_lt pos hpos⟩ (by dsimp only [unaryBase]; omega), Bool.false_xor]
          apply congrArg Bool.toNat; apply congrArg x; apply Fin.ext; exact hch
        -- Build explicit sum over `d : Fin B`, `i : Fin b`, `o : Fin (2 ^ i)` and show tail `≥ B * (B - 1)` is zero!
        have htail (u : Fin uc) (hu : B * (B - 1) ≤ u.val) : fU u = 0 := by
          have hno : ¬ ∃ j : Fin (B * b), expBaseFn j.val ≤ unaryBase + u.val ∧ unaryBase + u.val < expBaseFn j.val + expWtFn j.val := by
            rintro ⟨j, _, hb'⟩
            rw [hexp_range j.isLt] at hb'
            have dj := hdiv_Bb j.isLt; have hpj := hpow_le_B dj.2
            have hd : (j.val / b + 1) * (B - 1) ≤ B * (B - 1) := Nat.mul_le_mul_right (B - 1) dj.1
            have hstep : (j.val / b) * (B - 1) + (2 ^ (j.val % b + 1) - 1) ≤ (j.val / b + 1) * (B - 1) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          dsimp [fU, x1, fExp]
          rw [dite_eq_right hno, hsc ⟨unaryBase + u.val, hUnary_lt u.val u.isLt⟩ (by dsimp only [unaryBase]; omega)]
          rfl
        -- Split `∑ u : Fin uc, fU u` into `B` blocks of size `B - 1`!
        have hBB_le : B * (B - 1) ≤ uc := by
          have : B * (B - 1) + B = B * B := by
            have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
          dsimp only [uc]; omega
        have hsum_range (m : ℕ) (hm : m ≤ uc) :
            (∑ u ∈ Finset.univ.filter (fun u : Fin uc => u.val < m), fU u) =
            ∑ k ∈ Finset.range m, if hk : k < uc then fU ⟨k, hk⟩ else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun k => k < uc)]
          have h0 : (∑ k ∈ (Finset.range m).filter (fun k => ¬ k < uc), if hk : k < uc then fU ⟨k, hk⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, Nat.add_zero]
          refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hu ⊢
            exact ⟨hu, u.isLt⟩
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
          · intro u _; simp [u.isLt]
        have hfull : (∑ u : Fin uc, fU u) = ∑ k ∈ Finset.range (B * (B - 1)), if hk : k < uc then fU ⟨k, hk⟩ else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin uc => u.val < B * (B - 1))]
          have hz : (∑ u ∈ Finset.univ.filter (fun u : Fin uc => ¬ u.val < B * (B - 1)), fU u) = 0 :=
            Finset.sum_eq_zero fun u hu => htail u (by simpa using (Finset.mem_filter.mp hu).2)
          rw [hz, Nat.add_zero, hsum_range (B * (B - 1)) hBB_le]
        rw [hfull]
        have hblock_sum (d : Fin B) :
            (∑ r ∈ Finset.range (B - 1),
              if hk : d.val * (B - 1) + r < uc then fU ⟨d.val * (B - 1) + r, hk⟩ else 0) =
            wordVal (fun i : Fin b => x ⟨d.val * b + i.val, hIn_lt _ (by
              have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
              have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
              omega)⟩) := by
          have hind : ∀ t ≤ b,
              (∑ r ∈ Finset.range (2 ^ t - 1),
                if hk : d.val * (B - 1) + r < uc then fU ⟨d.val * (B - 1) + r, hk⟩ else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < t),
                (x ⟨d.val * b + i.val, hIn_lt _ (by
                  have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
                  have hi : d.val * b + i.val < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
                  omega)⟩).toNat * 2 ^ i.val := by
            intro t ht
            induction t with
            | zero => simp
            | succ t' ih =>
              have h1 := hpow_pos t'
              have hsplit : 2 ^ (t' + 1) - 1 = (2 ^ t' - 1) + 2 ^ t' := by rw [pow_succ]; omega
              rw [hsplit, Finset.sum_range_add, ih (by omega)]
              have hfilt : Finset.univ.filter (fun i : Fin b => i.val < t' + 1) =
                  insert ⟨t', by omega⟩ (Finset.univ.filter (fun i : Fin b => i.val < t')) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [hfilt, Finset.sum_insert (by simp)]
              rw [Nat.add_comm]
              apply congrArg (· + _)
              rw [← Fin.sum_univ_eq_sum_range]
              have hterm (o : Fin (2 ^ t')) :
                  (if hk : d.val * (B - 1) + ((2 ^ t' - 1) + o.val) < uc then
                    fU ⟨d.val * (B - 1) + ((2 ^ t' - 1) + o.val), hk⟩ else 0) =
                  (x ⟨d.val * b + t', hIn_lt _ (by
                    have hd : (d.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b d.isLt
                    have hi : d.val * b + t' < (d.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
                    omega)⟩).toNat := by
                have hc := hcell d ⟨t', by omega⟩ o
                have hpos_eq : d.val * (B - 1) + ((2 ^ t' - 1) + o.val) = d.val * (B - 1) + (2 ^ t' - 1) + o.val := by omega
                have hlt : d.val * (B - 1) + ((2 ^ t' - 1) + o.val) < uc := by
                  have hp1 := hpow_le_B (show t' < b by omega)
                  have h2 : 2 ^ t' - 1 + o.val < 2 ^ (t' + 1) - 1 := by rw [pow_succ]; have := o.isLt; omega
                  have hd : (d.val + 1) * (B - 1) ≤ B * (B - 1) := Nat.mul_le_mul_right (B - 1) d.isLt
                  have hstep : d.val * (B - 1) + (2 ^ (t' + 1) - 1) ≤ (d.val + 1) * (B - 1) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  omega
                rw [dite_eq_left hlt]
                exact (congrArg fU (Fin.ext hpos_eq)).trans hc
              simp_rw [hterm]
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          have htop := hind b le_rfl
          rw [← hB_pow] at htop
          have hall : Finset.univ.filter (fun i : Fin b => i.val < b) = Finset.univ := by
            ext i; simp [i.isLt]
          rw [hall] at htop
          exact htop
        -- Finally split `Finset.range (B * (B - 1))` into `∑ d : Fin B, ∑ r ∈ range (B - 1)`!
        have hmul_split : ∀ n ≤ B,
            (∑ k ∈ Finset.range (n * (B - 1)), if hk : k < uc then fU ⟨k, hk⟩ else 0) =
            ∑ d ∈ Finset.univ.filter (fun d : Fin B => d.val < n),
              (∑ r ∈ Finset.range (B - 1),
                if hk : d.val * (B - 1) + r < uc then fU ⟨d.val * (B - 1) + r, hk⟩ else 0) := by
          intro n hn
          induction n with
          | zero => simp
          | succ n' ih =>
            rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add, ih (by omega)]
            have hfilt : Finset.univ.filter (fun d : Fin B => d.val < n' + 1) =
                insert ⟨n', by omega⟩ (Finset.univ.filter (fun d : Fin B => d.val < n')) := by
              ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]
        rw [hmul_split B le_rfl]
        have hall : (Finset.univ.filter (fun d : Fin B => d.val < B)) = Finset.univ := by
          ext d; simp [d.isLt]
        rw [hall]
        exact Finset.sum_congr rfl fun d _ => hblock_sum d
      -- Show `x2` on `flagsBase .. flagsBase + M` matches `oneHot ⟨digitSum, hdigitSum_lt⟩`!
      have hflags_oh (m : Fin M) :
          x2 ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩ =
          Exact.WeightFlagDecoder.oneHot (u := M - 1) ⟨digitSum, by omega⟩ ⟨m.val, by omega⟩ := by
        dsimp only [x2]
        rw [hfWT_flag x1 m, hx1_nonU _ (Or.inr (by dsimp only [flagsBase]; omega)),
            hsc ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩ (by dsimp only [flagsBase, unaryBase]; omega),
            Bool.false_xor, hwt_eq]
        unfold Exact.WeightFlagDecoder.oneHot
        by_cases hm : m.val = digitSum
        · have : (⟨m.val, by omega⟩ : Fin (M - 1 + 1)) = ⟨digitSum, by omega⟩ := Fin.ext hm
          simp [hm]
        · have hne : (⟨m.val, by omega⟩ : Fin (M - 1 + 1)) ≠ ⟨digitSum, by omega⟩ := fun h => hm (congrArg Fin.val h)
          simp [Ne.symm hm, hne]
      -- Apply `ShorCountDecode.column_oneHot`!
      have hcol : ShorCountDecode.column (c := Nat.clog 2 M)
          (fun m : Fin M => x2 ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩)
          ⟨q.val - B * b, by change q.val - B * b < Nat.clog 2 (B * B); rw [hclog_B2]; exact hj_lt⟩ =
          digitSum.testBit (q.val - B * b) := by
        have hcol' := ShorCountDecode.column_oneHot (u := M - 1) (c := Nat.clog 2 M)
          ⟨digitSum, by omega⟩
          ⟨q.val - B * b, by change q.val - B * b < Nat.clog 2 (B * B); rw [hclog_B2]; exact hj_lt⟩
        have heq_sum : ShorCountDecode.column (c := Nat.clog 2 M)
            (fun m : Fin M => x2 ⟨flagsBase + m.val, hFlag_lt m.val m.isLt⟩)
            ⟨q.val - B * b, by change q.val - B * b < Nat.clog 2 (B * B); rw [hclog_B2]; exact hj_lt⟩ =
            ShorCountDecode.column (c := Nat.clog 2 M)
              (Exact.WeightFlagDecoder.oneHot (u := M - 1) ⟨digitSum, by omega⟩)
              ⟨q.val - B * b, by change q.val - B * b < Nat.clog 2 (B * B); rw [hclog_B2]; exact hj_lt⟩ := by
          unfold ShorCountDecode.column
          apply congrArg Nat.bodd
          refine Finset.sum_bij (fun m _ => ⟨m.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b' _ h; exact Fin.ext (congrArg (Fin.val : Fin (M - 1 + 1) → ℕ) h)
          · intro m _; exact ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro m _; dsimp only; rw [hflags_oh m]
        rw [heq_sum, hcol']
      rw [hcol, ← hq_fin]
      simp only [radixColWord, hqO, ↓reduceDIte]
      rfl
    · change x5 _ = _
      rw [hx5_eq_x _ (Or.inl (by dsimp only; omega))]
      simp only [radixColWord, hqO, ↓reduceDIte]
  · rw [ite_eq_right (fun h => hsc (hsc_iff.mp h)), ite_eq_right hsc]


end DepthReduction.Uniform.ArithmeticUniform
