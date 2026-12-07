module

public import DepthReduction.Uniform.ArithmeticUniformCombinators
public import DepthReduction.Uniform.ShorOrdinaryZeroBodyEmit
public import DepthReduction.Uniform.ShorWeightedCopy

/-! # Primitive clock emitters for `ArithmeticUniform`

Provides degree-unrestricted, explicit-bit-length-bounded strict-logspace emitters for:
- `emitSingleGateClock` (`H`, `S`, `T`, no-op per wire in 1 clock),
- `emitMaskH` (masked Hadamard in 1 clock),
- `emitMaskX` (masked `X = H S S H` in 4 clocks),
- `emitCNOTClock` (masked disjoint CNOT layer in 1 clock),
- `emitSwapBank` (masked disjoint SWAP layer in 3 clocks),
- `emitRangeFanout` (unconditional contiguous-range fanout via `ShorWeightedCopy.emitLayer` in 1 clock),
- `emitParityFanin` (3-clock parity XOR from contiguous range into target wire),
- `emitToffoliBank` (11-clock parallel Toffoli bank via `replicateCircuit` of `ShorOrdinaryZeroBodyEmit.template`). -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank
open TerminalSeedSerialize SerializedCircuitSerial TerminalMergeReceiver
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorParityEmit (serialGen)
open ShorResidueSource (emitGateRow emitGateRow_output_bounded)
open ShorProductCoefficientStream (unaryBank unaryBank_output)
open ShorWeightedCopy (WeightRecord layerRecord layerCode emitLayer emitLayer_compute)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem slots_scale_sq : (Slots.scale : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  unfold Slots.scale
  norm_cast
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ## Single-qubit clocks (`SingleGate`, `MaskH`, `MaskX`) -/

/-- Emit a single-clock circuit on width `W` with `count` gates where gate `g < count` is:
`H` if `op g = 0`, `S` if `op g = 1`, `T` if `op g = 2`, `fanout (wire g) []` (identity) if `op g ≥ 3`. -/
@[no_expose] def emitSingleGateClock (W count : Query) (op wire : Query → Query) : Transducer :=
  let lenQ (g : Query) : Query := chooseLtQ (op g) (smallQuery 3) (smallQuery 2) (smallQuery 3)
  let valQ (g f : Query) : Query :=
    chooseEqQ f (smallQuery 0) (chooseLtQ (op g) (smallQuery 3) (op g) (smallQuery 4))
      (chooseEqQ f (smallQuery 1) (minQ (wire g) (constQ W)) (smallQuery 0))
  let strideQ := addQ (constQ W) (smallQuery 6)
  (emitUnary (constQ W)).append
    ((emitUnary (smallQuery 1)).append
      (emitGateRow (constQ count) (smallQuery 4) strideQ lenQ valQ))

def singleGateCode (op wire : ℕ) : GateCode :=
  match op with
  | 0 => .H wire
  | 1 => .S wire
  | 2 => .T wire
  | _ => .fanout wire []

def singleGate {W : ℕ} (op : ℕ) (q : Fin W) : Gate (Fin W) :=
  match op with
  | 0 => .H q
  | 1 => .S q
  | 2 => .T q
  | _ => .fanout q ∅ (by simp)

theorem singleGate_support {W : ℕ} (op : ℕ) (q : Fin W) :
    (singleGate op q).support = {q} := by
  match op with
  | 0 | 1 | 2 => rfl
  | _ + 3 => simp [singleGate, Gate.support]

theorem singleGate_decode {W : ℕ} (op : ℕ) (q : Fin W) :
    (singleGateCode op q.val).decode W = some (singleGate op q) := by
  match op with
  | 0 | 1 | 2 => simp [singleGateCode, singleGate, GateCode.decode, GateCode.decodeWire, q.isLt]
  | _ + 3 => simp [singleGateCode, singleGate, GateCode.decode, GateCode.decodeWire, q.isLt]

theorem singleGate_noop_act {W : ℕ} (op : ℕ) (hop : 3 ≤ op) (q : Fin W) (ψ : Ket (Fin W)) :
    (singleGate op q).act ψ = ψ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hop
  funext x
  change ψ (flipTargets q ∅ x) = ψ x
  exact congrArg ψ (funext fun j => by simp [flipTargets])

theorem emitSingleGateClock_read (W_Q countQ : Query) (opQ wireQ : Query → Query) (t : Input)
    {W m : ℕ} (opFn wireFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hop : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (opQ gQ).eval t i = opFn (gQ.eval t i))
    (hwire : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (wireQ gQ).eval t i = wireFn (gQ.eval t i))
    (hbound : ∀ j < m, wireFn j < W)
    (hinj : ∀ j₁ j₂, j₁ < m → j₂ < m → wireFn j₁ = wireFn j₂ → j₁ = j₂) :
    let gs : List (Gate (Fin W)) :=
      (List.finRange m).map fun j => singleGate (opFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩
    let hdisj : gs.Pairwise (fun a b => Disjoint a.support b.support) :=
      List.Pairwise.map _ (fun a b hne => by
        rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
        intro heq
        exact hne (Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val heq))))
        (List.nodup_finRange m)
    read ((emitSingleGateClock W_Q countQ opQ wireQ).output t).toList =
      some ⟨W, [⟨gs, hdisj⟩]⟩ ∧
    ((emitSingleGateClock W_Q countQ opQ wireQ).output t).length ≤ W + 4 + m * (W + 8) := by
  let row : List GateCode := (List.finRange m).map fun j => singleGateCode (opFn j.val) (wireFn j.val)
  have hrow_len : row.length = m := by simp [row]
  have hWconst (i : ℕ) : (constQ W_Q).eval t i = W := by rw [constQ_eval, hW]
  have hfields_eq (op w : ℕ) :
      ShorCountTree.nativeGateFields (singleGateCode op w) =
        match op with
        | 0 => [0, w]
        | 1 => [1, w]
        | 2 => [2, w]
        | _ => [4, w, 0] := by
    match op with
    | 0 | 1 | 2 | _ + 3 => rfl
  have hgateRow :
      (emitGateRow (constQ countQ) (smallQuery 4) (addQ (constQ W_Q) (smallQuery 6))
        (fun g => chooseLtQ (opQ g) (smallQuery 3) (smallQuery 2) (smallQuery 3))
        (fun g f => chooseEqQ f (smallQuery 0) (chooseLtQ (opQ g) (smallQuery 3) (opQ g) (smallQuery 4))
          (chooseEqQ f (smallQuery 1) (minQ (wireQ g) (constQ W_Q)) (smallQuery 0)))).output t =
        Input.ofList (putList putGate row) := by
    refine emitGateRow_output_bounded _ _ _ _ _ t row 4 (by rw [constQ_eval, hm, hrow_len])
      (fun i => smallQuery_eval 4 t i) (by simp [addQ_eval, hWconst, smallQuery_eval]) ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rw [hfields_eq]
      match opFn j.val with
      | 0 | 1 | 2 | _ + 3 => simp
    · intro g hg f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      have hj := hbound j.val j.isLt
      simp only [addQ_eval, hWconst, smallQuery_eval]
      rw [hfields_eq] at hf
      generalize opFn j.val = v at hf
      match v with
      | 0 | 1 | 2 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> omega
      | _ + 3 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> omega
    · intro j gQ i hgQ
      have hj : j.val < m := by simpa [hrow_len] using j.isLt
      have hget : row[j.val] = singleGateCode (opFn j.val) (wireFn j.val) := by simp [row]
      rw [hget, hfields_eq, chooseLtQ_eval, hop gQ i (hgQ ▸ hj), hgQ]
      simp only [smallQuery_eval]
      match opFn j.val with
      | 0 | 1 | 2 => rfl
      | n + 3 =>
        simp only [show ¬ (n + 3 < 3) by omega, ↓reduceIte, List.length_cons, List.length_nil]
    · intro j k gQ fQ i _ hgQ hfQ
      have hj : j.val < m := by simpa [hrow_len] using j.isLt
      have hget : row[j.val] = singleGateCode (opFn j.val) (wireFn j.val) := by simp [row]
      have hw : wireFn j.val < W := hbound j.val hj
      have hk : k.val < (ShorCountTree.nativeGateFields (singleGateCode (opFn j.val) (wireFn j.val))).length := by
        simpa [hget] using k.isLt
      have hlhs : (chooseEqQ fQ (smallQuery 0)
            (chooseLtQ (opQ gQ) (smallQuery 3) (opQ gQ) (smallQuery 4))
            (chooseEqQ fQ (smallQuery 1) (minQ (wireQ gQ) (constQ W_Q)) (smallQuery 0))).eval t i =
          if k.val = 0 then (if opFn j.val < 3 then opFn j.val else 4)
          else if k.val = 1 then wireFn j.val else 0 := by
        simp only [chooseEqQ_eval, chooseLtQ_eval, minQ_eval, hop gQ i (hgQ ▸ hj),
          hwire gQ i (hgQ ▸ hj), hgQ, hfQ, hWconst, smallQuery_eval, Nat.min_eq_left hw.le]
      rw [hlhs]
      have hval : (ShorCountTree.nativeGateFields row[j.val])[k.val] =
          (ShorCountTree.nativeGateFields (singleGateCode (opFn j.val) (wireFn j.val)))[k.val]'hk := by
        simp only [hget]
      rw [hval]
      generalize opFn j.val = v at hk ⊢
      match v with
      | 0 =>
        have hk2 : k.val < 2 := by simpa [hfields_eq] using hk
        have : k.val = 0 ∨ k.val = 1 := by omega
        rcases this with h | h <;> simp [h, hfields_eq]
      | 1 =>
        have hk2 : k.val < 2 := by simpa [hfields_eq] using hk
        have : k.val = 0 ∨ k.val = 1 := by omega
        rcases this with h | h <;> simp [h, hfields_eq]
      | 2 =>
        have hk2 : k.val < 2 := by simpa [hfields_eq] using hk
        have : k.val = 0 ∨ k.val = 1 := by omega
        rcases this with h | h <;> simp [h, hfields_eq]
      | n + 3 =>
        have hk3 : k.val < 3 := by simpa [hfields_eq] using hk
        have hge : ¬ (n + 3 < 3) := by omega
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, hge, hfields_eq]
  have hout : (emitSingleGateClock W_Q countQ opQ wireQ).output t =
      Input.ofList (⟨W, [row]⟩ : CircuitCode).bits := by
    rw [emitSingleGateClock, Transducer.append_output, Transducer.append_output,
      emitUnary_output, emitUnary_output, hWconst, smallQuery_eval, hgateRow,
      Input.append_ofList, Input.append_ofList]
    simp [CircuitCode.bits, putList]
  refine ⟨?_, ?_⟩
  · rw [hout, Input.toList_ofList, read_bits]
    have hmap : row.mapM (GateCode.decode W) =
        some ((List.finRange m).map fun j => singleGate (opFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩) := by
      have hrec : ∀ (js : List (Fin m)),
          (js.map fun j => singleGateCode (opFn j.val) (wireFn j.val)).mapM (GateCode.decode W) =
            some (js.map fun j => singleGate (opFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩) := by
        intro js
        induction js with
        | nil => rfl
        | cons j js ih =>
          simp only [List.map_cons, List.mapM_cons,
            singleGate_decode (opFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩, ih]
          rfl
      exact hrec (List.finRange m)
    have hpw : ((List.finRange m).map fun j =>
        singleGate (opFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩).Pairwise
        (fun a b => Disjoint a.support b.support) :=
      List.Pairwise.map _ (fun a b hne => by
        rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
        intro heq
        exact hne (Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val heq))))
        (List.nodup_finRange m)
    have hdecClk : decodeClock W row = some (⟨_, hpw⟩ : Layer (Fin W)) := by
      unfold decodeClock
      rw [hmap]
      change (if h : _ then some (⟨_, h⟩ : Layer (Fin W)) else none) = some (⟨_, hpw⟩ : Layer (Fin W))
      rw [dite_eq_left hpw]
    simp only [CircuitCode.decode, List.mapM_cons, List.mapM_nil, hdecClk, Option.pure_def]
    rfl
  · have hlen : ((emitSingleGateClock W_Q countQ opQ wireQ).output t).length =
        (⟨W, [row]⟩ : CircuitCode).bits.length := congrArg Input.length hout
    rw [hlen]
    simp only [CircuitCode.bits, putList, List.length_append, putNat_length, List.length_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hrow_len]
    have hflat : (row.flatMap putGate).length ≤ m * (W + 7) := by
      have hrec : ∀ (js : List (Fin m)),
          ((js.map fun j => singleGateCode (opFn j.val) (wireFn j.val)).flatMap putGate).length ≤
            js.length * (W + 7) := by
        intro js
        induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
          have hw := hbound j.val j.isLt
          have h1 : (putGate (singleGateCode (opFn j.val) (wireFn j.val))).length ≤ W + 7 := by
            match opFn j.val with
            | 0 | 1 | 2 => simp [singleGateCode, putGate, putNat]; omega
            | _ + 3 => simp [singleGateCode, putGate, putList, putNat]; omega
          have hstep : (js.length + 1) * (W + 7) = js.length * (W + 7) + (W + 7) := by ring
          omega
      simpa [row] using hrec (List.finRange m)
    have hexp : m * (W + 8) = m * (W + 7) + m := by ring
    omega

/-- Apply `H` (1 clock) to every wire `j < W` where `active j ≠ 0`. -/
@[no_expose] def emitMaskH (W : Query) (active : Query → Query) : Transducer :=
  emitSingleGateClock W W
    (fun g => chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 0)) id

/-- Apply `X = H S S H` (4 clocks) to every wire `j < W` where `active j ≠ 0`. -/
@[no_expose] def emitMaskX (W : Query) (active : Query → Query) : Transducer :=
  let hOp (g : Query) : Query := chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 0)
  let sOp (g : Query) : Query := chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 1)
  let hClk := emitSingleGateClock W W hOp id
  let sClk := emitSingleGateClock W W sOp id
  serialGen hClk (serialGen sClk (serialGen sClk hClk))

/-- Flip every bit `i` where `mask i = true`. -/
def maskFlipWord {W : ℕ} (mask : Fin W → Bool) (x : Fin W → Bool) : Fin W → Bool :=
  fun i => xor (x i) (mask i)

theorem maskFlipWord_involutive {W : ℕ} (mask : Fin W → Bool) :
    Function.Involutive (maskFlipWord mask) := by
  intro x; funext i; simp [maskFlipWord]

private theorem xGate_act {W : ℕ} (q : Fin W) (ψ : Ket (Fin W)) :
    (Gate.H q).act ((Gate.S q).act ((Gate.S q).act ((Gate.H q).act ψ))) =
      fun x => ψ (Function.update x q !(x q)) := by
  funext x
  simp only [Gate.act, Slots.H, Slots.phase, Function.update_self, Function.update_idem]
  cases h : x q
  · have hupd : Function.update x q false = x := h ▸ Function.update_eq_self q x
    simp only [hupd, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    ring_nf; rw [slots_scale_sq, Complex.I_sq]; ring
  · have hupd : Function.update x q true = x := h ▸ Function.update_eq_self q x
    simp only [hupd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    ring_nf; rw [slots_scale_sq, Complex.I_sq]; ring

private theorem sweep_singleGate_mask {W : ℕ} (mask : Fin W → Bool) (js : List (Fin W))
    (hnd : js.Nodup) (ψ : Ket (Fin W)) :
    let hgs := js.map fun j => singleGate (if mask j then 0 else 4) j
    let sgs := js.map fun j => singleGate (if mask j then 1 else 4) j
    sweep hgs (sweep sgs (sweep sgs (sweep hgs ψ))) =
      fun x => ψ (fun i => if i ∈ js then xor (x i) (mask i) else x i) := by
  induction js generalizing ψ with
  | nil => simp [sweep_nil]
  | cons q rest ih =>
    obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, sweep_cons]
    let gH := singleGate (if mask q then 0 else 4) q
    let gS := singleGate (if mask q then 1 else 4) q
    let restH := rest.map fun j => singleGate (if mask j then 0 else 4) j
    let restS := rest.map fun j => singleGate (if mask j then 1 else 4) j
    have hdisj (g : Gate (Fin W)) (hg : g.support = {q})
        (hs : List (Gate (Fin W))) (hsub : ∀ h ∈ hs, ∃ j ∈ rest, h.support = {j}) :
        ∀ h ∈ hs, Disjoint g.support h.support := by
      intro h hh
      obtain ⟨j, hj, hsup⟩ := hsub h hh
      rw [hg, hsup, Finset.disjoint_singleton]
      exact fun heq => hq_not (heq ▸ hj)
    have hsubH : ∀ h ∈ restH, ∃ j ∈ rest, h.support = {j} := by
      intro h hh; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh; exact ⟨j, hj, singleGate_support _ j⟩
    have hsubS : ∀ h ∈ restS, ∃ j ∈ rest, h.support = {j} := by
      intro h hh; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh; exact ⟨j, hj, singleGate_support _ j⟩
    have hcomm1 (φ : Ket (Fin W)) : sweep restH (gH.act φ) = gH.act (sweep restH φ) := by
      have := ExtractionOrdering.sweep_commute restH [gH] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gH (singleGate_support _ q) restH hsubH a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm2 (φ : Ket (Fin W)) : sweep restS (gH.act φ) = gH.act (sweep restS φ) := by
      have := ExtractionOrdering.sweep_commute restS [gH] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gH (singleGate_support _ q) restS hsubS a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm3 (φ : Ket (Fin W)) : sweep restS (gS.act φ) = gS.act (sweep restS φ) := by
      have := ExtractionOrdering.sweep_commute restS [gS] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gS (singleGate_support _ q) restS hsubS a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm4 (φ : Ket (Fin W)) : sweep restH (gS.act φ) = gS.act (sweep restH φ) := by
      have := ExtractionOrdering.sweep_commute restH [gS] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gS (singleGate_support _ q) restH hsubH a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hstep1 : sweep restH (gH.act ψ) = gH.act (sweep restH ψ) := hcomm1 ψ
    have hstep2 : sweep restS (gS.act (gH.act (sweep restH ψ))) =
        gS.act (gH.act (sweep restS (sweep restH ψ))) := by rw [hcomm3, hcomm2]
    have hstep3 : sweep restS (gS.act (gS.act (gH.act (sweep restS (sweep restH ψ))))) =
        gS.act (gS.act (gH.act (sweep restS (sweep restS (sweep restH ψ))))) := by
      rw [hcomm3, hcomm3, hcomm2]
    have hstep4 :
        sweep restH (gH.act (gS.act (gS.act (gH.act (sweep restS (sweep restS (sweep restH ψ))))))) =
          gH.act (gS.act (gS.act (gH.act (sweep restH (sweep restS (sweep restS (sweep restH ψ))))))) := by
      rw [hcomm1, hcomm4, hcomm4, hcomm1]
    have hq_act (φ : Ket (Fin W)) :
        gH.act (gS.act (gS.act (gH.act φ))) =
          fun x => φ (Function.update x q (xor (x q) (mask q))) := by
      cases hm : mask q
      · simp only [gH, gS, hm, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        rw [singleGate_noop_act 4 (by omega), singleGate_noop_act 4 (by omega),
          singleGate_noop_act 4 (by omega), singleGate_noop_act 4 (by omega)]
        funext x; rw [Function.update_eq_self]
      · simp only [gH, gS, hm, ↓reduceIte, Bool.xor_true]
        change (Gate.H q).act ((Gate.S q).act ((Gate.S q).act ((Gate.H q).act φ))) = _
        exact xGate_act q φ
    change sweep restH (gH.act (sweep restS (gS.act (sweep restS (gS.act (sweep restH (gH.act ψ))))))) = _
    rw [hstep1, hstep2, hstep3, hstep4, hq_act, ih hrest]
    funext x
    dsimp only
    congr 1
    funext i
    by_cases hi : i = q
    · subst hi
      simp [hq_not]
    · simp [hi]

/-! ## Masked CNOT and SWAP banks -/

/-- Emit a single-clock circuit on width `W` with `count` masked CNOT gates:
gate `g < count` is `cnot (ctrl g) (tgt g)` if `active g ≠ 0`, else `fanout (ctrl g) []` (no-op). -/
@[no_expose] def emitCNOTClock (W count : Query) (ctrl tgt active : Query → Query) : Transducer :=
  let valQ (g f : Query) : Query :=
    chooseEqQ f (smallQuery 0)
      (chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 3))
      (chooseEqQ f (smallQuery 1) (minQ (ctrl g) (constQ W))
        (chooseEqQ (active g) (smallQuery 0) (smallQuery 0) (minQ (tgt g) (constQ W))))
  let strideQ := addQ (constQ W) (smallQuery 6)
  (emitUnary (constQ W)).append
    ((emitUnary (smallQuery 1)).append
      (emitGateRow (constQ count) (smallQuery 4) strideQ (fun _ => smallQuery 3) valQ))

def maskedCNOTCode (c t : ℕ) (act : Bool) : GateCode :=
  if act then .cnot c t else .fanout c []

def maskedCNOTGate {W : ℕ} (c t : Fin W) (hne : c ≠ t) (act : Bool) : Gate (Fin W) :=
  if act then .cnot c t hne else .fanout c ∅ (by simp)

theorem maskedCNOTGate_decode {W : ℕ} (c t : Fin W) (hne : c ≠ t) (act : Bool) :
    (maskedCNOTCode c.val t.val act).decode W = some (maskedCNOTGate c t hne act) := by
  cases act
  · simp [maskedCNOTCode, maskedCNOTGate, GateCode.decode, GateCode.decodeWire, c.isLt]
  · simp [maskedCNOTCode, maskedCNOTGate, GateCode.decode, GateCode.decodeWire, c.isLt, t.isLt, hne]

theorem maskedCNOTGate_support_sub {W : ℕ} (c t : Fin W) (hne : c ≠ t) (act : Bool) :
    (maskedCNOTGate c t hne act).support ⊆ {c, t} := by
  cases act <;> simp [maskedCNOTGate, Gate.support]

theorem maskedCNOTGate_act {W : ℕ} (c t : Fin W) (hne : c ≠ t) (act : Bool) (ψ : Ket (Fin W)) :
    (maskedCNOTGate c t hne act).act ψ =
      fun x => ψ (if act then Function.update x t (xor (x t) (x c)) else x) := by
  cases act
  · funext x
    change ψ (flipTargets c ∅ x) = ψ x
    exact congrArg ψ (funext fun j => by simp [flipTargets])
  · funext x
    change ψ (flipTargets c {t} x) = ψ (Function.update x t (xor (x t) (x c)))
    exact congrArg ψ (funext fun j => by
      by_cases h : j = t
      · subst h; simp [flipTargets]
      · simp [flipTargets, h])

theorem emitCNOTClock_read (W_Q countQ : Query) (ctrlQ tgtQ activeQ : Query → Query) (t : Input)
    {W m : ℕ} (cFn tFn : ℕ → ℕ) (actFn : ℕ → Bool)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hctrl : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (ctrlQ gQ).eval t i = cFn (gQ.eval t i))
    (htgt : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (tgtQ gQ).eval t i = tFn (gQ.eval t i))
    (hact : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (activeQ gQ).eval t i = (actFn (gQ.eval t i)).toNat)
    (hcB : ∀ j < m, cFn j < W) (htB : ∀ j < m, tFn j < W)
    (hne : ∀ j < m, cFn j ≠ tFn j)
    (hdisjPair : ∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ →
      cFn j₁ ≠ cFn j₂ ∧ cFn j₁ ≠ tFn j₂ ∧ tFn j₁ ≠ cFn j₂ ∧ tFn j₁ ≠ tFn j₂) :
    let gs : List (Gate (Fin W)) :=
      (List.finRange m).map fun j =>
        maskedCNOTGate ⟨cFn j.val, hcB j.val j.isLt⟩ ⟨tFn j.val, htB j.val j.isLt⟩
          (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)
    let hdisj : gs.Pairwise (fun a b => Disjoint a.support b.support) :=
      List.Pairwise.map _ (fun a b hab => by
        have hd := hdisjPair a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
        refine Disjoint.mono (maskedCNOTGate_support_sub ..) (maskedCNOTGate_support_sub ..) ?_
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hq1 hq2
        rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
        · exact hd.1 (h1.symm.trans h2)
        · exact hd.2.1 (h1.symm.trans h2)
        · exact hd.2.2.1 (h1.symm.trans h2)
        · exact hd.2.2.2 (h1.symm.trans h2))
        (List.nodup_finRange m)
    read ((emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t).toList =
      some ⟨W, [⟨gs, hdisj⟩]⟩ ∧
    ((emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t).length ≤ W + 4 + m * (2 * W + 8) := by
  let row : List GateCode :=
    (List.finRange m).map fun j => maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val)
  have hrow_len : row.length = m := by simp [row]
  have hWconst (i : ℕ) : (constQ W_Q).eval t i = W := by rw [constQ_eval, hW]
  have hfields_eq (c u : ℕ) (a : Bool) :
      ShorCountTree.nativeGateFields (maskedCNOTCode c u a) =
        if a then [3, c, u] else [4, c, 0] := by
    cases a <;> rfl
  have hgateRow :
      (emitGateRow (constQ countQ) (smallQuery 4) (addQ (constQ W_Q) (smallQuery 6))
        (fun _ => smallQuery 3)
        (fun g f => chooseEqQ f (smallQuery 0)
          (chooseEqQ (activeQ g) (smallQuery 0) (smallQuery 4) (smallQuery 3))
          (chooseEqQ f (smallQuery 1) (minQ (ctrlQ g) (constQ W_Q))
            (chooseEqQ (activeQ g) (smallQuery 0) (smallQuery 0) (minQ (tgtQ g) (constQ W_Q)))))).output t =
        Input.ofList (putList putGate row) := by
    refine emitGateRow_output_bounded _ _ _ _ _ t row 4 (by rw [constQ_eval, hm, hrow_len])
      (fun i => smallQuery_eval 4 t i) (by simp [addQ_eval, hWconst, smallQuery_eval]) ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rw [hfields_eq]
      cases actFn j.val <;> simp
    · intro g hg f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      have hc := hcB j.val j.isLt
      have ht := htB j.val j.isLt
      simp only [addQ_eval, hWconst, smallQuery_eval]
      rw [hfields_eq] at hf
      cases h : actFn j.val <;> (rw [h] at hf; simp at hf; rcases hf with rfl | rfl | rfl <;> omega)
    · intro j gQ i _
      have hget : row[j.val] = maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val) := by simp [row]
      rw [hget, hfields_eq, smallQuery_eval]
      cases actFn j.val <;> rfl
    · intro j k gQ fQ i _ hgQ hfQ
      have hj : j.val < m := by simpa [hrow_len] using j.isLt
      have hget : row[j.val] = maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val) := by simp [row]
      have hc := hcB j.val hj
      have ht := htB j.val hj
      have hk : k.val < (ShorCountTree.nativeGateFields
          (maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val))).length := by
        simpa [hget] using k.isLt
      have hval : (ShorCountTree.nativeGateFields row[j.val])[k.val] =
          (ShorCountTree.nativeGateFields (maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val)))[k.val]'hk := by
        simp only [hget]
      rw [hval]
      simp only [chooseEqQ_eval, minQ_eval, hact gQ i (hgQ ▸ hj), hctrl gQ i (hgQ ▸ hj),
        htgt gQ i (hgQ ▸ hj), hgQ, hfQ, hWconst, smallQuery_eval,
        Nat.min_eq_left hc.le, Nat.min_eq_left ht.le]
      generalize actFn j.val = a at hk ⊢
      cases a
      · have hk3 : k.val < 3 := by simpa [hfields_eq] using hk
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, hfields_eq]
      · have hk3 : k.val < 3 := by simpa [hfields_eq] using hk
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, hfields_eq]
  have hout : (emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t =
      Input.ofList (⟨W, [row]⟩ : CircuitCode).bits := by
    rw [emitCNOTClock, Transducer.append_output, Transducer.append_output,
      emitUnary_output, emitUnary_output, hWconst, smallQuery_eval, hgateRow,
      Input.append_ofList, Input.append_ofList]
    simp [CircuitCode.bits, putList]
  refine ⟨?_, ?_⟩
  · rw [hout, Input.toList_ofList, read_bits]
    have hmap : row.mapM (GateCode.decode W) =
        some ((List.finRange m).map fun j =>
          maskedCNOTGate ⟨cFn j.val, hcB j.val j.isLt⟩ ⟨tFn j.val, htB j.val j.isLt⟩
            (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)) := by
      have hrec : ∀ (js : List (Fin m)),
          (js.map fun j => maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val)).mapM (GateCode.decode W) =
            some (js.map fun j =>
              maskedCNOTGate ⟨cFn j.val, hcB j.val j.isLt⟩ ⟨tFn j.val, htB j.val j.isLt⟩
                (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)) := by
        intro js
        induction js with
        | nil => rfl
        | cons j js ih =>
          have hdec := maskedCNOTGate_decode ⟨cFn j.val, hcB j.val j.isLt⟩
            ⟨tFn j.val, htB j.val j.isLt⟩ (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)
          simp only [List.map_cons, List.mapM_cons, hdec, ih]
          rfl
      exact hrec (List.finRange m)
    have hpw : ((List.finRange m).map fun j =>
          maskedCNOTGate ⟨cFn j.val, hcB j.val j.isLt⟩ ⟨tFn j.val, htB j.val j.isLt⟩
            (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)).Pairwise
        (fun a b => Disjoint a.support b.support) :=
      List.Pairwise.map _ (fun a b hab => by
        have hd := hdisjPair a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
        refine Disjoint.mono (maskedCNOTGate_support_sub ..) (maskedCNOTGate_support_sub ..) ?_
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hq1 hq2
        rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
        · exact hd.1 (h1.symm.trans h2)
        · exact hd.2.1 (h1.symm.trans h2)
        · exact hd.2.2.1 (h1.symm.trans h2)
        · exact hd.2.2.2 (h1.symm.trans h2))
        (List.nodup_finRange m)
    have hdecClk : decodeClock W row = some (⟨_, hpw⟩ : Layer (Fin W)) := by
      unfold decodeClock
      rw [hmap]
      change (if h : _ then some (⟨_, h⟩ : Layer (Fin W)) else none) = some (⟨_, hpw⟩ : Layer (Fin W))
      rw [dite_eq_left hpw]
    simp only [CircuitCode.decode, List.mapM_cons, List.mapM_nil, hdecClk, Option.pure_def]
    rfl
  · have hlen : ((emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t).length =
        (⟨W, [row]⟩ : CircuitCode).bits.length := congrArg Input.length hout
    rw [hlen]
    simp only [CircuitCode.bits, putList, List.length_append, putNat_length, List.length_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hrow_len]
    have hflat : (row.flatMap putGate).length ≤ m * (2 * W + 7) := by
      have hrec : ∀ (js : List (Fin m)),
          ((js.map fun j => maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val)).flatMap putGate).length ≤
            js.length * (2 * W + 7) := by
        intro js
        induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
          have hc := hcB j.val j.isLt
          have ht := htB j.val j.isLt
          have h1 : (putGate (maskedCNOTCode (cFn j.val) (tFn j.val) (actFn j.val))).length ≤ 2 * W + 7 := by
            cases actFn j.val <;> simp [maskedCNOTCode, putGate, putList, putNat] <;> omega
          have hstep : (js.length + 1) * (2 * W + 7) = js.length * (2 * W + 7) + (2 * W + 7) := by ring
          omega
      simpa [row] using hrec (List.finRange m)
    have hexp : m * (2 * W + 8) = m * (2 * W + 7) + m := by ring
    omega

/-- Masked swap of `count` pairs `(a g, b g)` in 3 CNOT clocks (`CNOT a b ; CNOT b a ; CNOT a b`). -/
@[no_expose] def emitSwapBank (W count : Query) (a b active : Query → Query) : Transducer :=
  let ab := emitCNOTClock W count a b active
  let ba := emitCNOTClock W count b a active
  serialGen ab (serialGen ba ab)

/-! ## Range fanout and 3-clock parity fanin -/

/-- Emit a single-clock fanout layer using `ShorWeightedCopy.emitLayer` from `count` records
`(src g, base g, weight g)`. Zero degree restriction! -/
@[no_expose] def emitRangeFanout (W count : Query) (src base weight : Query → Query) : Transducer :=
  let total := addQ (smallQuery 2) (mulQ (smallQuery 3) (constQ count))
  let f := positionQuery total.outputDegree
  let z := subQ f (smallQuery 2)
  let g := divQ z (smallQuery 3)
  let slot := modQ z (smallQuery 3)
  let field :=
    chooseEqQ f (smallQuery 0) (constQ W)
      (chooseEqQ f (smallQuery 1) (constQ count)
        (chooseEqQ slot (smallQuery 0) (src g)
          (chooseEqQ slot (smallQuery 1) (base g) (weight g))))
  emitLayer.comp (unaryBank total field)

private theorem rangeFanout_triples (m : ℕ) (s b w : ℕ → ℕ) :
    (List.range (3 * m)).flatMap (fun f =>
      putNat (if f % 3 = 0 then s (f / 3) else if f % 3 = 1 then b (f / 3) else w (f / 3))) =
    ((List.finRange m).map fun j => WeightRecord.mk (s j.val) (b j.val) (w j.val)).flatMap
      WeightRecord.bits := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.finRange_succ_last,
      List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton]
    have hmap : ((List.finRange m).map Fin.castSucc).map
        (fun j : Fin (m + 1) => WeightRecord.mk (s j.val) (b j.val) (w j.val)) =
        (List.finRange m).map (fun j : Fin m => WeightRecord.mk (s j.val) (b j.val) (w j.val)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    congr 1
    have h0 : (3 * m) % 3 = 0 ∧ (3 * m) / 3 = m := ⟨by omega, by omega⟩
    have h1 : (3 * m + 1) % 3 = 1 ∧ (3 * m + 1) / 3 = m := ⟨by omega, by omega⟩
    have h2 : (3 * m + 2) % 3 = 2 ∧ (3 * m + 2) / 3 = m := ⟨by omega, by omega⟩
    simp [show List.range 3 = [0, 1, 2] from rfl, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
      WeightRecord.bits, ShorWeightedCopy.record, List.append_assoc]

theorem emitRangeFanout_output (W_Q countQ : Query) (srcQ baseQ weightQ : Query → Query) (t : Input)
    {W m : ℕ} (sFn bFn wFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hs : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (srcQ gQ).eval t i = sFn (gQ.eval t i))
    (hb : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (baseQ gQ).eval t i = bFn (gQ.eval t i))
    (hw : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (weightQ gQ).eval t i = wFn (gQ.eval t i)) :
    let rs : List WeightRecord := (List.finRange m).map fun j => ⟨sFn j.val, bFn j.val, wFn j.val⟩
    (emitRangeFanout W_Q countQ srcQ baseQ weightQ).output t =
      Input.ofList (layerCode W rs).bits := by
  intro rs
  let total := addQ (smallQuery 2) (mulQ (smallQuery 3) (constQ countQ))
  let fQ := positionQuery total.outputDegree
  let zQ := subQ fQ (smallQuery 2)
  let gQ := divQ zQ (smallQuery 3)
  let slotQ := modQ zQ (smallQuery 3)
  let field :=
    chooseEqQ fQ (smallQuery 0) (constQ W_Q)
      (chooseEqQ fQ (smallQuery 1) (constQ countQ)
        (chooseEqQ slotQ (smallQuery 0) (srcQ gQ)
          (chooseEqQ slotQ (smallQuery 1) (baseQ gQ) (weightQ gQ))))
  have htot : total.eval t 0 = 2 + 3 * m := by
    simp [total, addQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hm]
  have hbank : (unaryBank total field).output t = Input.ofList (layerRecord W rs) := by
    rw [unaryBank_output, htot]
    apply congrArg Input.ofList
    rw [List.range_add, List.flatMap_append]
    have hhead : (List.range 2).flatMap (fun f => putNat (field.eval t f)) = putNat W ++ putNat m := by
      have hlt0 : 0 < (t.length + 2) ^ total.outputDegree := by
        have := total.eval_lt t 0; rw [htot] at this; omega
      have hlt1 : 1 < (t.length + 2) ^ total.outputDegree := by
        have := total.eval_lt t 0; rw [htot] at this; omega
      simp only [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, field, fQ, chooseEqQ_eval, smallQuery_eval, constQ_eval, hW, hm,
        positionQuery_eval total.outputDegree t 0 hlt0,
        positionQuery_eval total.outputDegree t 1 hlt1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have htail : ((List.range (3 * m)).map (2 + ·)).flatMap (fun f => putNat (field.eval t f)) =
        rs.flatMap WeightRecord.bits := by
      rw [List.flatMap_map, ← rangeFanout_triples m sFn bFn wFn]
      apply List.flatMap_congr
      intro f hf
      have hfm : f < 3 * m := List.mem_range.mp hf
      have hlt : 2 + f < (t.length + 2) ^ total.outputDegree := by
        have := total.eval_lt t 0; rw [htot] at this; omega
      have hg : f / 3 < m := by omega
      have hpos := positionQuery_eval total.outputDegree t (2 + f) hlt
      have hdivQ : gQ.eval t (2 + f) = f / 3 := by
        simp [gQ, zQ, fQ, divQ_eval, subQ_eval, hpos, smallQuery_eval]
      have hslotQ : slotQ.eval t (2 + f) = f % 3 := by
        simp [slotQ, zQ, fQ, modQ_eval, subQ_eval, hpos, smallQuery_eval]
      simp only [field, chooseEqQ_eval, smallQuery_eval, fQ, hpos, show 2 + f ≠ 0 by omega,
        show 2 + f ≠ 1 by omega, ↓reduceIte, hslotQ]
      rw [hs gQ (2 + f) (hdivQ ▸ hg), hb gQ (2 + f) (hdivQ ▸ hg), hw gQ (2 + f) (hdivQ ▸ hg), hdivQ]
    rw [hhead, htail]
    simp [layerRecord, putList, rs, List.append_assoc]
  rw [emitRangeFanout, Transducer.comp_output]
  change (emitLayer.output ((unaryBank total field).output t)) = _
  rw [hbank]
  have hcomp := emitLayer_compute W rs
  simpa only [Transducer.compute, Input.ofList_toList] using congrArg Input.ofList hcomp

private theorem range'_decode_fanout {W s b w : ℕ} (hs : s < W) (hbw : b + w ≤ W)
    (hdisj : ¬ (b ≤ s ∧ s < b + w)) :
    ∃ ts : Finset (Fin W),
      (∀ q : Fin W, q ∈ ts ↔ b ≤ q.val ∧ q.val < b + w) ∧
      ∃ hnot : (⟨s, hs⟩ : Fin W) ∉ ts,
      (ShorWeightedCopy.gateCode s b w).decode W = some (.fanout ⟨s, hs⟩ ts hnot) := by
  have hmapM : ∀ (k start : ℕ), start + k ≤ W →
      ∃ us : List (Fin W),
        (List.range' start k).mapM (GateCode.decodeWire W) = some us ∧
        ∀ q : Fin W, q ∈ us ↔ start ≤ q.val ∧ q.val < start + k := by
    intro k
    induction k with
    | zero =>
      intro start _
      exact ⟨[], rfl, fun q => by simp⟩
    | succ k ih =>
      intro start hle
      obtain ⟨us, hus, hmem⟩ := ih (start + 1) (by omega)
      refine ⟨⟨start, by omega⟩ :: us, ?_, fun q => ?_⟩
      · simp [List.range'_succ, List.mapM_cons, GateCode.decodeWire, show start < W by omega, hus]
      · simp only [List.mem_cons, hmem q, Fin.ext_iff]
        omega
  obtain ⟨us, hus, hmem⟩ := hmapM w b hbw
  have hnot_fin : (⟨s, hs⟩ : Fin W) ∉ us.toFinset := fun h =>
    hdisj ((hmem ⟨s, hs⟩).mp (List.mem_toFinset.mp h))
  refine ⟨us.toFinset, fun q => by simpa [List.mem_toFinset] using hmem q, hnot_fin, ?_⟩
  unfold ShorWeightedCopy.gateCode GateCode.decode
  change (do
    let c ← GateCode.decodeWire W s
    let ts ← (List.range' b w).mapM (GateCode.decodeWire W)
    if h : c ∉ ts.toFinset then some (Gate.fanout c ts.toFinset h) else none) = _
  rw [show GateCode.decodeWire W s = some ⟨s, hs⟩ by simp [GateCode.decodeWire, hs]]
  change (Option.bind ((List.range' b w).mapM (GateCode.decodeWire W))
    (fun ts => if h : (⟨s, hs⟩ : Fin W) ∉ ts.toFinset then some (Gate.fanout ⟨s, hs⟩ ts.toFinset h) else none)) = _
  rw [hus]
  change (if h : (⟨s, hs⟩ : Fin W) ∉ us.toFinset then some (Gate.fanout ⟨s, hs⟩ us.toFinset h) else none) = _
  rw [dite_eq_left hnot_fin]

theorem emitRangeFanout_read (W_Q countQ : Query) (srcQ baseQ weightQ : Query → Query) (t : Input)
    {W m : ℕ} (sFn bFn wFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hs : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (srcQ gQ).eval t i = sFn (gQ.eval t i))
    (hb : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (baseQ gQ).eval t i = bFn (gQ.eval t i))
    (hw : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (weightQ gQ).eval t i = wFn (gQ.eval t i))
    (hsB : ∀ j < m, sFn j < W) (hbwB : ∀ j < m, bFn j + wFn j ≤ W)
    (hself : ∀ j < m, ¬ (bFn j ≤ sFn j ∧ sFn j < bFn j + wFn j))
    (hdisj : ∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ →
      sFn j₁ ≠ sFn j₂ ∧
      ¬ (bFn j₂ ≤ sFn j₁ ∧ sFn j₁ < bFn j₂ + wFn j₂) ∧
      ¬ (bFn j₁ ≤ sFn j₂ ∧ sFn j₂ < bFn j₁ + wFn j₁) ∧
      (∀ q, ¬ (bFn j₁ ≤ q ∧ q < bFn j₁ + wFn j₁ ∧ bFn j₂ ≤ q ∧ q < bFn j₂ + wFn j₂))) :
    ∃ l : Layer (Fin W),
      read ((emitRangeFanout W_Q countQ srcQ baseQ weightQ).output t).toList = some ⟨W, [l]⟩ ∧
      ((emitRangeFanout W_Q countQ srcQ baseQ weightQ).output t).length ≤
        W + 4 + m * ((W + 2) * (W + 2) + 10) ∧
      ∀ ψ : Ket (Fin W), run [l] ψ = fun x =>
        ψ (fun q =>
          if h : ∃ j : Fin m, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val then
            xor (x q) (x ⟨sFn h.choose.val, hsB h.choose.val h.choose.isLt⟩)
          else x q) := by
  let rs : List WeightRecord := (List.finRange m).map fun j => ⟨sFn j.val, bFn j.val, wFn j.val⟩
  have hout := emitRangeFanout_output W_Q countQ srcQ baseQ weightQ t sFn bFn wFn hW hm hs hb hw
  have hgate (j : Fin m) := range'_decode_fanout (hsB j.val j.isLt) (hbwB j.val j.isLt) (hself j.val j.isLt)
  choose ts hts hnot hdec using hgate
  let gFun (j : Fin m) : Gate (Fin W) := .fanout ⟨sFn j.val, hsB j.val j.isLt⟩ (ts j) (hnot j)
  have hgs_disj : ((List.finRange m).map gFun).Pairwise (fun a b => Disjoint a.support b.support) := by
    refine List.Pairwise.map _ (fun j₁ j₂ hne => ?_) (List.nodup_finRange m)
    have hd := hdisj j₁.val j₂.val j₁.isLt j₂.isLt (fun h => hne (Fin.ext h))
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [gFun, Gate.support, Finset.mem_insert, hts] at hq₁ hq₂
    rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with hq₂ | hq₂
    · exact hd.1 (congrArg Fin.val hq₂)
    · exact hd.2.1 hq₂
    · subst hq₂; exact hd.2.2.1 hq₁
    · exact hd.2.2.2 q.val ⟨hq₁.1, hq₁.2, hq₂.1, hq₂.2⟩
  let l : Layer (Fin W) := ⟨(List.finRange m).map gFun, hgs_disj⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [hout, Input.toList_ofList, read_bits]
    have hmap : (rs.map WeightRecord.gate).mapM (GateCode.decode W) = some l.gates := by
      have hrec : ∀ (js : List (Fin m)),
          ((js.map fun j => ShorWeightedCopy.gateCode (sFn j.val) (bFn j.val) (wFn j.val))).mapM
            (GateCode.decode W) = some (js.map gFun) := by
        intro js
        induction js with
        | nil => rfl
        | cons j js ih =>
          simp only [List.map_cons, List.mapM_cons, hdec j, ih]
          rfl
      have hreq : rs.map WeightRecord.gate =
          (List.finRange m).map fun j => ShorWeightedCopy.gateCode (sFn j.val) (bFn j.val) (wFn j.val) := by
        simp [rs, List.map_map, Function.comp_def, WeightRecord.gate]
      rw [hreq]
      exact hrec (List.finRange m)
    have hdecClk : decodeClock W (rs.map WeightRecord.gate) = some l := by
      unfold decodeClock
      rw [hmap]
      change (if h : _ then some (⟨_, h⟩ : Layer (Fin W)) else none) = some l
      rw [dite_eq_left l.disjoint]
    change Option.map (Sigma.mk W) ((layerCode W rs).decode) =
      (some ⟨W, [l]⟩ : Option (Σ n, Program (Fin n)))
    simp only [layerCode, CircuitCode.decode, List.mapM_cons, List.mapM_nil]
    rw [hdecClk]
    rfl
  · have hlen : ((emitRangeFanout W_Q countQ srcQ baseQ weightQ).output t).length =
        (layerCode W rs).bits.length := congrArg Input.length hout
    rw [hlen]
    simp only [layerCode, CircuitCode.bits, putList, List.length_append, putNat_length,
      List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_map, List.flatMap_map, rs, List.length_finRange]
    have hflat : ((List.finRange m).flatMap fun j =>
        putGate (ShorWeightedCopy.gateCode (sFn j.val) (bFn j.val) (wFn j.val))).length ≤
        m * ((W + 2) * (W + 2) + 9) := by
      have hrec : ∀ (js : List (Fin m)),
          (js.flatMap fun j =>
            putGate (ShorWeightedCopy.gateCode (sFn j.val) (bFn j.val) (wFn j.val))).length ≤
            js.length * ((W + 2) * (W + 2) + 9) := by
        intro js
        induction js with
        | nil => simp
        | cons j js ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 : (putGate (ShorWeightedCopy.gateCode (sFn j.val) (bFn j.val) (wFn j.val))).length ≤
              (W + 2) * (W + 2) + 9 := by
            have hsj := hsB j.val j.isLt
            have hbwj := hbwB j.val j.isLt
            simp only [ShorWeightedCopy.gateCode, putGate, putList, List.length_append,
              putNat_length, List.length_range']
            have hr : ((List.range' (bFn j.val) (wFn j.val)).flatMap putNat).length ≤
                wFn j.val * (W + 1) := by
              have hgen : ∀ (k start : ℕ), start + k ≤ W →
                  ((List.range' start k).flatMap putNat).length ≤ k * (W + 1) := by
                intro k
                induction k with
                | zero => intros; simp
                | succ k ihk =>
                  intro start hle
                  simp only [List.range'_succ, List.flatMap_cons, List.length_append, putNat_length]
                  have := ihk (start + 1) (by omega)
                  have hmul : (k + 1) * (W + 1) = k * (W + 1) + (W + 1) := by ring
                  omega
              exact hgen (wFn j.val) (bFn j.val) hbwj
            have hwle : wFn j.val ≤ W := by omega
            have hsq : wFn j.val * (W + 1) + wFn j.val + sFn j.val ≤ (W + 2) * (W + 2) := by
              nlinarith
            omega
          have hmul : (js.length + 1) * ((W + 2) * (W + 2) + 9) =
              js.length * ((W + 2) * (W + 2) + 9) + ((W + 2) * (W + 2) + 9) := by ring
          omega
      simpa using hrec (List.finRange m)
    have hmap_eq : ((List.finRange m).flatMap fun j =>
        putGate (WeightRecord.gate ⟨sFn j.val, bFn j.val, wFn j.val⟩)).length ≤
        m * ((W + 2) * (W + 2) + 9) := hflat
    have hexp : m * ((W + 2) * (W + 2) + 10) = m * ((W + 2) * (W + 2) + 9) + m := by ring
    omega
  · intro ψ
    have hrec : ∀ (js : List (Fin m)), js.Nodup →
        ∀ φ : Ket (Fin W),
          sweep (js.map gFun) φ = fun x =>
            φ (fun q =>
              if h : ∃ j ∈ js, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val then
                xor (x q) (x ⟨sFn h.choose.val, hsB h.choose.val h.choose.isLt⟩)
              else x q) := by
      intro js hnd
      induction js with
      | nil =>
        intro φ; funext x; simp [sweep_nil]
      | cons j₀ rest ih =>
        obtain ⟨hj₀_not, hrest⟩ := List.nodup_cons.mp hnd
        intro φ
        rw [List.map_cons, sweep_cons, ih hrest]
        funext x
        simp only [gFun, Gate.act]
        congr 1
        funext q
        let innerWord (q' : Fin W) : Bool :=
          if h : ∃ j ∈ rest, bFn j.val ≤ q'.val ∧ q'.val < bFn j.val + wFn j.val then
            xor (x q') (x ⟨sFn h.choose.val, hsB h.choose.val h.choose.isLt⟩)
          else x q'
        have hsrc_unch : innerWord ⟨sFn j₀.val, hsB j₀.val j₀.isLt⟩ =
            x ⟨sFn j₀.val, hsB j₀.val j₀.isLt⟩ := by
          have hno : ¬ ∃ j ∈ rest, bFn j.val ≤ sFn j₀.val ∧ sFn j₀.val < bFn j.val + wFn j.val := by
            rintro ⟨j, hj, hb1, hb2⟩
            exact (hdisj j₀.val j.val j₀.isLt j.isLt (fun heq => hj₀_not ((Fin.ext heq) ▸ hj))).2.1 ⟨hb1, hb2⟩
          exact dite_eq_right hno
        change flipTargets ⟨sFn j₀.val, hsB j₀.val j₀.isLt⟩ (ts j₀) innerWord q = _
        by_cases hq0 : bFn j₀.val ≤ q.val ∧ q.val < bFn j₀.val + wFn j₀.val
        · have hmem : q ∈ ts j₀ := (hts j₀ q).mpr hq0
          have hno_rest : ¬ ∃ j ∈ rest, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val := by
            rintro ⟨j, hj, hb1, hb2⟩
            exact (hdisj j₀.val j.val j₀.isLt j.isLt (fun heq => hj₀_not ((Fin.ext heq) ▸ hj))).2.2.2 q.val
              ⟨hq0.1, hq0.2, hb1, hb2⟩
          have hex : ∃ j ∈ j₀ :: rest, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val :=
            ⟨j₀, List.mem_cons_self, hq0⟩
          have hch : hex.choose = j₀ := by
            rcases List.mem_cons.mp hex.choose_spec.1 with h | h
            · exact h
            · exfalso; exact hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩
          rw [dite_eq_left hex, hch]
          simp only [flipTargets, hmem, ite_true, hsrc_unch]
          rw [show innerWord q = x q from dite_eq_right hno_rest]
        · have hnotmem : q ∉ ts j₀ := fun h => hq0 ((hts j₀ q).mp h)
          simp only [flipTargets, hnotmem, ite_false]
          by_cases hrest_ex : ∃ j ∈ rest, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val
          · have hex : ∃ j ∈ j₀ :: rest, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val :=
              let ⟨j, hj, h⟩ := hrest_ex; ⟨j, List.mem_cons_of_mem _ hj, h⟩
            have hch : hex.choose = hrest_ex.choose := by
              by_contra hne
              have h1 := hex.choose_spec.2
              have h2 := hrest_ex.choose_spec.2
              exact (hdisj hex.choose.val hrest_ex.choose.val hex.choose.isLt hrest_ex.choose.isLt
                (fun h => hne (Fin.ext h))).2.2.2 q.val ⟨h1.1, h1.2, h2.1, h2.2⟩
            rw [dite_eq_left hex, hch]
            exact dite_eq_left hrest_ex
          · have hno : ¬ ∃ j ∈ j₀ :: rest, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val := by
              rintro ⟨j, hj, h⟩
              rcases List.mem_cons.mp hj with rfl | hj
              · exact hq0 h
              · exact hrest_ex ⟨j, hj, h⟩
            rw [dite_eq_right hno]
            exact dite_eq_right hrest_ex
    rw [run_singleton]
    change sweep ((List.finRange m).map gFun) ψ = _
    rw [hrec (List.finRange m) (List.nodup_finRange m) ψ]
    funext x
    congr 1
    funext q
    by_cases h : ∃ j : Fin m, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val
    · have h' : ∃ j ∈ List.finRange m, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val :=
        let ⟨j, hj⟩ := h; ⟨j, List.mem_finRange j, hj⟩
      rw [dite_eq_left h, dite_eq_left h']
      have hch : h'.choose = h.choose := by
        by_contra hne
        exact (hdisj h'.choose.val h.choose.val h'.choose.isLt h.choose.isLt
          (fun heq => hne (Fin.ext heq))).2.2.2 q.val
          ⟨h'.choose_spec.2.1, h'.choose_spec.2.2, h.choose_spec.1, h.choose_spec.2⟩
      rw [hch]
    · have h' : ¬ ∃ j ∈ List.finRange m, bFn j.val ≤ q.val ∧ q.val < bFn j.val + wFn j.val :=
        fun ⟨j, _, hj⟩ => h ⟨j, hj⟩
      rw [dite_eq_right h, dite_eq_right h']

/-- 3-clock parity fanin: XORs the parity of the contiguous range `[base, base + len)` into target
wire `tgt` (disjoint from `[base, base + len)`): `H({tgt} ∪ range) ; fanout tgt range ; H({tgt} ∪ range)`. -/
@[no_expose] def emitParityFanin (W tgt base len : Query) : Transducer :=
  let inRange (g : Query) : Query :=
    chooseEqQ g (constQ tgt) (smallQuery 1)
      (chooseLtQ g (constQ base) (smallQuery 0)
        (chooseLtQ g (addQ (constQ base) (constQ len)) (smallQuery 1) (smallQuery 0)))
  let hClk := emitMaskH W inRange
  let fanClk := emitRangeFanout W (smallQuery 1) (fun _ => constQ tgt) (fun _ => constQ base)
    (fun _ => constQ len)
  serialGen hClk (serialGen fanClk hClk)

private theorem flipTargets_singleton {W : ℕ} (c t : Fin W) (y : Fin W → Bool) :
    flipTargets c {t} y = Function.update y t (xor (y t) (y c)) := by
  funext j
  by_cases hj : j = t
  · subst hj; simp [flipTargets]
  · simp [flipTargets, hj]

private theorem hadamard_conj_cnot {W : ℕ} (c t : Fin W) (hne : c ≠ t) (ψ : Ket (Fin W)) :
    (Gate.H t).act ((Gate.H c).act ((Gate.cnot c t hne).act ((Gate.H t).act ((Gate.H c).act ψ)))) =
      (Gate.cnot t c hne.symm).act ψ := by
  funext x
  have hsq4 : (Slots.scale : ℂ) ^ 4 = (4 : ℂ)⁻¹ := by
    calc (Slots.scale : ℂ) ^ 4 = ((Slots.scale : ℂ) ^ 2) ^ 2 := by ring
      _ = ((2 : ℂ)⁻¹) ^ 2 := by rw [slots_scale_sq]
      _ = (4 : ℂ)⁻¹ := by norm_num
  simp only [Gate.act, Slots.H, Slots.phase, flipTargets_singleton,
    Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
    Function.update_idem]
  have hswap (y : Fin W → Bool) (a b : Bool) :
      Function.update (Function.update y t a) c b =
        Function.update (Function.update y c b) t a :=
    Function.update_comm hne.symm a b y
  cases hc : x c <;> cases ht : x t
  · have huc : Function.update x c false = x := hc ▸ Function.update_eq_self c x
    have hut : Function.update x t false = x := ht ▸ Function.update_eq_self t x
    have hut' (b : Bool) : Function.update (Function.update x c b) t false = Function.update x c b := by
      rw [← hswap, hut]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_one_mul, one_mul, hswap,
      Function.update_idem, huc, hut, hut']
    ring_nf; rw [hsq4]; ring
  · have huc : Function.update x c false = x := hc ▸ Function.update_eq_self c x
    have hut : Function.update x t true = x := ht ▸ Function.update_eq_self t x
    have hut' (b : Bool) : Function.update (Function.update x c b) t true = Function.update x c b := by
      rw [← hswap, hut]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_one_mul, one_mul, hswap,
      Function.update_idem, huc, hut, hut']
    ring_nf; rw [hsq4]; ring
  · have huc : Function.update x c true = x := hc ▸ Function.update_eq_self c x
    have hut : Function.update x t false = x := ht ▸ Function.update_eq_self t x
    have hut' (b : Bool) : Function.update (Function.update x c b) t false = Function.update x c b := by
      rw [← hswap, hut]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_one_mul, one_mul, hswap,
      Function.update_idem, huc, hut, hut']
    ring_nf; rw [hsq4]; ring
  · have huc : Function.update x c true = x := hc ▸ Function.update_eq_self c x
    have hut : Function.update x t true = x := ht ▸ Function.update_eq_self t x
    have hut' (b : Bool) : Function.update (Function.update x c b) t true = Function.update x c b := by
      rw [← hswap, hut]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_one_mul, one_mul, hswap,
      Function.update_idem, huc, hut, hut']
    ring_nf; rw [hsq4]; ring

private theorem fanout_eq_cnot_sweep {W : ℕ} (c : Fin W) (ts : List (Fin W)) (hnd : ts.Nodup)
    (hnot : c ∉ ts) (ψ : Ket (Fin W)) :
    (Gate.fanout c ts.toFinset (by simpa [List.mem_toFinset] using hnot)).act ψ =
      sweep (ts.attach.map fun t => Gate.cnot c t.val (fun h => hnot (h ▸ t.property))) ψ := by
  induction ts generalizing ψ with
  | nil =>
    funext x
    change ψ (flipTargets c ∅ x) = ψ x
    exact congrArg ψ (funext fun q => by simp [flipTargets])
  | cons t rest ih =>
    obtain ⟨ht_not, hrest⟩ := List.nodup_cons.mp hnd
    have hc_ne_t : c ≠ t := fun h => hnot (h ▸ List.mem_cons_self)
    have hc_not_rest : c ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    have hattach :
        ((t :: rest).attach.map fun u => Gate.cnot c u.val (fun h => hnot (h ▸ u.property))) =
          Gate.cnot c t hc_ne_t ::
            rest.attach.map (fun u => Gate.cnot c u.val (fun h => hc_not_rest (h ▸ u.property))) := by
      simp [List.attach_cons]
    rw [hattach, sweep_cons, ← ih hrest hc_not_rest]
    funext x
    simp only [Gate.act, flipTargets_singleton]
    exact congrArg ψ (funext fun q => by
      by_cases hq : q = t
      · subst hq
        have hnt_rest : q ∉ rest.toFinset := by simpa [List.mem_toFinset] using ht_not
        simp [flipTargets, hnt_rest, hc_not_rest]
      · simp only [flipTargets, List.toFinset_cons, Finset.mem_insert, hq, false_or,
          Function.update_of_ne hq])

private theorem parity_fanin_act {W : ℕ} (tgt : Fin W) (S : Finset (Fin W)) (hnot : tgt ∉ S)
    (ψ : Ket (Fin W)) :
    let hGates := (List.finRange W).map fun q =>
      singleGate (if q = tgt ∨ q ∈ S then 0 else 4) q
    sweep hGates ((Gate.fanout tgt S hnot).act (sweep hGates ψ)) =
      fun x => ψ (Function.update x tgt (xor (x tgt) (S.toList.foldl (fun acc q => xor acc (x q)) false))) := by
  have hH_twice : ∀ (q : Fin W) (φ : Ket (Fin W)), (Gate.H q).act ((Gate.H q).act φ) = φ := by
    intro q φ; funext x
    simp only [Gate.act, Slots.H, Slots.phase, Function.update_self, Function.update_idem]
    cases h : x q
    · have hu : Function.update x q false = x := h ▸ Function.update_eq_self q x
      simp only [hu, Bool.false_eq_true, ↓reduceIte, one_mul]
      ring_nf; rw [slots_scale_sq]; ring
    · have hu : Function.update x q true = x := h ▸ Function.update_eq_self q x
      simp only [hu, Bool.false_eq_true, ↓reduceIte, one_mul]
      ring_nf; rw [slots_scale_sq]; ring
  have hstrip : ∀ (xs : List (Fin W)) (P : Fin W → Prop) [DecidablePred P] (φ : Ket (Fin W)),
      sweep (xs.map fun q => singleGate (if P q then 0 else 4) q) φ =
        sweep ((xs.filter fun q => decide (P q)).map Gate.H) φ := by
    intro xs P _
    induction xs with
    | nil => intro φ; rfl
    | cons q rest ih =>
      intro φ
      simp only [List.map_cons, sweep_cons, List.filter_cons]
      by_cases hP : P q
      · simp only [hP, ↓reduceIte, decide_true, List.map_cons, sweep_cons]
        exact ih _
      · simp only [hP, ↓reduceIte, decide_false, Bool.false_eq_true]
        rw [singleGate_noop_act 4 (by omega)]
        exact ih _
  have hH_comm_list : ∀ (q : Fin W) (qs : List (Fin W)), q ∉ qs →
      ∀ φ : Ket (Fin W), sweep (qs.map Gate.H) ((Gate.H q).act φ) = (Gate.H q).act (sweep (qs.map Gate.H) φ) := by
    intro q qs hq φ
    have := ExtractionOrdering.sweep_commute (qs.map Gate.H) [Gate.H q] (fun a ha b hb => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb; subst hb
      have hne : j ≠ q := fun heq => hq (heq ▸ hj)
      simp [Gate.support, hne]) φ
    simpa [sweep_cons, sweep_nil] using this
  have hH_perm : ∀ (xs ys : List (Fin W)), xs.Nodup → ys.Nodup → (∀ q, q ∈ xs ↔ q ∈ ys) →
      ∀ φ : Ket (Fin W), sweep (xs.map Gate.H) φ = sweep (ys.map Gate.H) φ := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ _ hmem φ
      cases ys with
      | nil => rfl
      | cons y _ => exact ((hmem y).mpr List.mem_cons_self |> List.not_mem_nil).elim
    | cons x rest ih =>
      intro ys hndX hndY hmem φ
      obtain ⟨hx_not, hrest⟩ := List.nodup_cons.mp hndX
      have hxY : x ∈ ys := (hmem x).mp List.mem_cons_self
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hxY
      have hnd_lr : (l ++ r).Nodup := by
        rw [List.nodup_append] at hndY ⊢
        obtain ⟨hl, hr, hd⟩ := hndY
        obtain ⟨_, hr'⟩ := List.nodup_cons.mp hr
        exact ⟨hl, hr', fun a ha b hb => hd a ha b (List.mem_cons_of_mem _ hb)⟩
      have hx_not_l : x ∉ l := by
        rw [List.nodup_append] at hndY
        exact fun h => hndY.2.2 x h x List.mem_cons_self rfl
      have hmem_lr : ∀ q, q ∈ rest ↔ q ∈ l ++ r := by
        intro q
        constructor
        · intro hq
          have hne : q ≠ x := fun h => hx_not (h ▸ hq)
          have hqY := (hmem q).mp (List.mem_cons_of_mem _ hq)
          simp only [List.mem_append, List.mem_cons] at hqY ⊢
          rcases hqY with h | rfl | h
          · exact Or.inl h
          · exact (hne rfl).elim
          · exact Or.inr h
        · intro hq
          have hne : q ≠ x := by
            intro heq; subst heq
            rcases List.mem_append.mp hq with hl | hr
            · exact hx_not_l hl
            · rw [List.nodup_append] at hndY
              exact (List.nodup_cons.mp hndY.2.1).1 hr
          have hqX := (hmem q).mpr (by
            rcases List.mem_append.mp hq with h | h <;> simp [h])
          exact (List.mem_cons.mp hqX).resolve_left hne
      rw [List.map_cons, sweep_cons, ih (l ++ r) hrest hnd_lr hmem_lr,
        List.map_append, sweep_append, hH_comm_list x l hx_not_l]
      rw [← sweep_cons, ← List.map_cons, ← sweep_append, ← List.map_append]
  dsimp only
  rw [hstrip, hstrip]
  have hfilt_nd : ((List.finRange W).filter fun q => decide (q = tgt ∨ q ∈ S)).Nodup :=
    (List.nodup_finRange W).filter _
  have hts_nd : (tgt :: S.toList).Nodup :=
    List.nodup_cons.mpr ⟨by simpa [Finset.mem_toList] using hnot, S.nodup_toList⟩
  have hmem_eq : ∀ q, q ∈ (List.finRange W).filter (fun q => decide (q = tgt ∨ q ∈ S)) ↔
      q ∈ tgt :: S.toList := by
    intro q
    simp [Finset.mem_toList]
  rw [hH_perm _ (tgt :: S.toList) hfilt_nd hts_nd hmem_eq,
    hH_perm _ (tgt :: S.toList) hfilt_nd hts_nd hmem_eq]
  have hS_eq : S.toList.toFinset = S := by ext q; simp
  have hfan := fanout_eq_cnot_sweep tgt S.toList S.nodup_toList (by simpa [Finset.mem_toList] using hnot)
  have hfan' : (Gate.fanout tgt S hnot).act =
      (Gate.fanout tgt S.toList.toFinset (by simpa [List.mem_toFinset, Finset.mem_toList] using hnot)).act := by
    funext φ x
    simp only [Gate.act]
    congr 1; funext q; simp [flipTargets, hS_eq]
  rw [hfan', hfan]
  have hmain : ∀ (ts : List (Fin W)), ts.Nodup → (hnt : tgt ∉ ts) →
      ∀ φ : Ket (Fin W),
        sweep ((tgt :: ts).map Gate.H)
          (sweep (ts.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt (h ▸ t.property)))
            (sweep ((tgt :: ts).map Gate.H) φ)) =
          fun x => φ (Function.update x tgt (xor (x tgt) (ts.foldl (fun acc q => xor acc (x q)) false))) := by
    intro ts
    induction ts with
    | nil =>
      intro _ _ φ
      simp only [List.map_cons, List.map_nil, List.attach_nil, sweep_cons, sweep_nil, hH_twice,
        List.foldl_nil, Bool.xor_false]
      funext x; rw [Function.update_eq_self]
    | cons u rest ih =>
      intro hnd hnt φ
      obtain ⟨hu_not, hrest⟩ := List.nodup_cons.mp hnd
      have hne_u : tgt ≠ u := fun h => hnt (h ▸ List.mem_cons_self)
      have hnt_rest : tgt ∉ rest := fun h => hnt (List.mem_cons_of_mem _ h)
      have hattach :
          ((u :: rest).attach.map fun t => Gate.cnot tgt t.val (fun h => hnt (h ▸ t.property))) =
            Gate.cnot tgt u hne_u ::
              rest.attach.map (fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property))) := by
        simp [List.attach_cons]
      rw [hattach]
      have hcomm_Hrest_cnot (χ : Ket (Fin W)) :
          (Gate.cnot tgt u hne_u).act (sweep (rest.map Gate.H) χ) =
            sweep (rest.map Gate.H) ((Gate.cnot tgt u hne_u).act χ) := by
        have := ExtractionOrdering.sweep_commute (rest.map Gate.H) [Gate.cnot tgt u hne_u]
          (fun a ha b hb => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
            simp only [List.mem_singleton] at hb; subst hb
            have h1 : t ≠ tgt := fun h => hnt_rest (h ▸ ht)
            have h2 : t ≠ u := fun h => hu_not (h ▸ ht)
            simp [Gate.support, h1, h2]) χ
        simpa [sweep_cons, sweep_nil] using this.symm
      have hcomm_H_cnot (χ : Ket (Fin W)) :
          sweep (rest.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property)))
            ((Gate.H u).act χ) =
          (Gate.H u).act
            (sweep (rest.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property))) χ) := by
        have := ExtractionOrdering.sweep_commute
          (rest.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property))) [Gate.H u]
          (fun a ha b hb => by
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
            simp only [List.mem_singleton] at hb; subst hb
            have htu : u ≠ t.val := fun h => hu_not (h ▸ t.property)
            simp [Gate.support, hne_u.symm, htu]) χ
        simpa [sweep_cons, sweep_nil] using this
      have hHuHt (χ : Ket (Fin W)) :
          (Gate.H u).act ((Gate.H tgt).act χ) = (Gate.H tgt).act ((Gate.H u).act χ) := by
        have := ExtractionOrdering.sweep_commute [Gate.H u] [Gate.H tgt]
          (fun a ha b hb => by
            simp only [List.mem_singleton] at ha hb; subst ha hb
            simp [Gate.support, hne_u.symm]) χ
        simpa [sweep_cons, sweep_nil] using this
      have hstep :
          sweep ((tgt :: u :: rest).map Gate.H)
            (sweep (Gate.cnot tgt u hne_u ::
                rest.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property)))
              (sweep ((tgt :: u :: rest).map Gate.H) φ)) =
          sweep ((tgt :: rest).map Gate.H)
            (sweep (rest.attach.map fun t => Gate.cnot tgt t.val (fun h => hnt_rest (h ▸ t.property)))
              (sweep ((tgt :: rest).map Gate.H) ((Gate.cnot u tgt hne_u.symm).act φ))) := by
        simp only [List.map_cons, sweep_cons]
        rw [hcomm_Hrest_cnot]
        rw [← hH_twice tgt ((Gate.cnot tgt u hne_u).act _),
          ← hH_twice u ((Gate.H tgt).act ((Gate.cnot tgt u hne_u).act _)),
          hadamard_conj_cnot tgt u hne_u φ]
        rw [← hHuHt, hH_comm_list u rest hu_not, hH_comm_list u rest hu_not, hcomm_H_cnot, ← hHuHt,
          hH_comm_list u rest hu_not, hH_twice u]
      rw [hstep, ih hrest hnt_rest ((Gate.cnot u tgt hne_u.symm).act φ)]
      funext x
      simp only [Gate.act, flipTargets_singleton]
      congr 1
      have hfold (init : Bool) (xs : List (Fin W)) (f : Fin W → Bool) :
          xs.foldl (fun acc q => xor acc (f q)) init =
            xor init (xs.foldl (fun acc q => xor acc (f q)) false) := by
        induction xs generalizing init with
        | nil => simp
        | cons a as iha =>
          simp only [List.foldl_cons]
          rw [iha (xor init (f a)), iha (xor false (f a)), Bool.false_xor, Bool.xor_assoc]
      funext q
      by_cases hq : q = tgt
      · subst hq
        simp only [Function.update_self, Function.update_of_ne hne_u.symm,
          List.foldl_cons, Bool.false_xor]
        rw [hfold (x u) rest x, Bool.xor_assoc, Bool.xor_comm (x u)]
      · simp [Function.update_of_ne hq]
  exact hmain S.toList S.nodup_toList (by simpa [Finset.mem_toList] using hnot) ψ

theorem emitParityFanin_read (W_Q tgtQ baseQ lenQ : Query) (t : Input)
    {W tgt base len : ℕ}
    (hW : W_Q.eval t 0 = W) (htgt : tgtQ.eval t 0 = tgt)
    (hbase : baseQ.eval t 0 = base) (hlen : lenQ.eval t 0 = len)
    (htgtB : tgt < W) (hrangeB : base + len ≤ W)
    (hdisj : ¬ (base ≤ tgt ∧ tgt < base + len)) :
    ∃ p : Program (Fin W),
      read ((emitParityFanin W_Q tgtQ baseQ lenQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 3 ∧
      ((emitParityFanin W_Q tgtQ baseQ lenQ).output t).length ≤
        2 * (W + 4 + W * (W + 8)) + (W + 4 + ((W + 2) * (W + 2) + 10)) ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x =>
        ψ (Function.update x ⟨tgt, htgtB⟩
          (xor (x ⟨tgt, htgtB⟩)
            ((List.finRange len).foldl (fun acc j => xor acc (x ⟨base + j.val, by omega⟩)) false))) := by
  let inRangeFn (j : ℕ) : ℕ := if j = tgt ∨ (base ≤ j ∧ j < base + len) then 0 else 4
  have hH := emitSingleGateClock_read W_Q W_Q
    (fun g => chooseEqQ
      (chooseEqQ g (constQ tgtQ) (smallQuery 1)
        (chooseLtQ g (constQ baseQ) (smallQuery 0)
          (chooseLtQ g (addQ (constQ baseQ) (constQ lenQ)) (smallQuery 1) (smallQuery 0))))
      (smallQuery 0) (smallQuery 4) (smallQuery 0))
    id t inRangeFn id hW hW
    (fun gQ i _ => by
      simp only [chooseEqQ_eval, chooseLtQ_eval, addQ_eval, constQ_eval, smallQuery_eval,
        htgt, hbase, hlen, inRangeFn]
      by_cases h1 : gQ.eval t i = tgt
      · simp [h1]
      · by_cases h2 : gQ.eval t i < base
        · simp [h1, h2, show ¬ (base ≤ gQ.eval t i ∧ gQ.eval t i < base + len) by omega]
        · by_cases h3 : gQ.eval t i < base + len
          · simp [h1, h2, h3, show base ≤ gQ.eval t i by omega]
          · simp [h1, h2, h3])
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  have hFan := emitRangeFanout_read W_Q (smallQuery 1) (fun _ => constQ tgtQ)
    (fun _ => constQ baseQ) (fun _ => constQ lenQ) t (fun _ => tgt) (fun _ => base) (fun _ => len)
    hW (smallQuery_eval 1 t 0)
    (fun _ _ _ => by rw [constQ_eval, htgt])
    (fun _ _ _ => by rw [constQ_eval, hbase])
    (fun _ _ _ => by rw [constQ_eval, hlen])
    (fun _ _ => htgtB) (fun _ _ => hrangeB) (fun _ _ => hdisj)
    (fun j₁ j₂ h1 h2 hne => by omega)
  obtain ⟨hH_read, hH_len⟩ := hH
  obtain ⟨lFan, hFan_read, hFan_len, hFan_act⟩ := hFan
  have hpwH : ((List.finRange W).map fun j => singleGate (inRangeFn j.val) j).Pairwise
      (fun a b => Disjoint a.support b.support) :=
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
      exact hne) (List.nodup_finRange W)
  let lH : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (inRangeFn j.val) j, hpwH⟩
  let p : Program (Fin W) := [lH] ++ ([lFan] ++ [lH])
  have hp_read : read ((emitParityFanin W_Q tgtQ baseQ lenQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hH_read (serialGen_read _ _ t W _ _ hFan_read hH_read)
  have hp_len : ((emitParityFanin W_Q tgtQ baseQ lenQ).output t).length ≤
      2 * (W + 4 + W * (W + 8)) + (W + 4 + ((W + 2) * (W + 2) + 10)) := by
    dsimp only [emitParityFanin, emitMaskH]
    have h1 := serialGen_bits_length_le _ _ t _ _ hFan_read hH_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hH_read (serialGen_read _ _ t W _ _ hFan_read hH_read)
    omega
  refine ⟨p, hp_read, rfl, hp_len, fun ψ => ?_⟩
  let S : Finset (Fin W) := Finset.univ.filter fun q => base ≤ q.val ∧ q.val < base + len
  have hnotS : (⟨tgt, htgtB⟩ : Fin W) ∉ S := by simp [S, hdisj]
  have hlFan_eq : ∀ φ : Ket (Fin W), run [lFan] φ = (Gate.fanout ⟨tgt, htgtB⟩ S hnotS).act φ := by
    intro φ
    rw [hFan_act φ]
    funext x
    simp only [Gate.act]
    exact congrArg φ (funext fun q => by
      by_cases hq : base ≤ q.val ∧ q.val < base + len
      · have hex : ∃ j : Fin 1, base ≤ q.val ∧ q.val < base + len := ⟨0, hq⟩
        have hmem : q ∈ S := by simp [S, hq]
        rw [dite_eq_left hex]; simp [flipTargets, hmem]
      · have hno : ¬ ∃ j : Fin 1, base ≤ q.val ∧ q.val < base + len := fun ⟨_, h⟩ => hq h
        have hnotm : q ∉ S := by simp [S, hq]
        rw [dite_eq_right hno]; simp [flipTargets, hnotm])
  have hlH_eq : lH.gates =
      (List.finRange W).map fun q => singleGate (if q = ⟨tgt, htgtB⟩ ∨ q ∈ S then 0 else 4) q := by
    apply List.map_congr_left
    intro q _
    simp [inRangeFn, S, Fin.ext_iff]
  change run [lH] (run [lFan] (run [lH] ψ)) = _
  rw [hlFan_eq, run_singleton, run_singleton, hlH_eq, parity_fanin_act ⟨tgt, htgtB⟩ S hnotS ψ]
  funext x
  exact congrArg ψ (congrArg (Function.update x ⟨tgt, htgtB⟩) (congrArg (xor (x ⟨tgt, htgtB⟩)) (by
    let fL : List (Fin W) := (List.finRange len).map fun j => ⟨base + j.val, by omega⟩
    have hfold_map :
        (List.finRange len).foldl (fun acc j => xor acc (x ⟨base + j.val, by omega⟩)) false =
          fL.foldl (fun acc q => xor acc (x q)) false := by
      simp [fL, List.foldl_map]
    rw [hfold_map]
    have hnd_fL : fL.Nodup := by
      refine List.Nodup.map (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (List.nodup_finRange len)
    have hperm : S.toList.Perm fL := by
      refine (List.perm_ext_iff_of_nodup S.nodup_toList hnd_fL).mpr fun q => ?_
      simp only [Finset.mem_toList, S, Finset.mem_filter, Finset.mem_univ, true_and, fL, List.mem_map,
        List.mem_finRange, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨q.val - base, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    have hfold_perm : ∀ {l₁ l₂ : List (Fin W)}, l₁.Perm l₂ → ∀ init : Bool,
        l₁.foldl (fun acc q => xor acc (x q)) init = l₂.foldl (fun acc q => xor acc (x q)) init := by
      intro l₁ l₂ hp
      induction hp with
      | nil => intro _; rfl
      | cons a _ ih => intro init; simp only [List.foldl_cons]; exact ih _
      | swap a b l =>
        intro init
        simp only [List.foldl_cons, Bool.xor_assoc, Bool.xor_comm (x a) (x b)]
      | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)
    exact hfold_perm hperm false)))

/-! ## Exact actions of `emitMaskX`, `emitCNOTClock`, `emitSwapBank`, `emitToffoliBank` -/

theorem emitMaskX_read (W_Q : Query) (active : Query → Query) (t : Input)
    {W : ℕ} (mask : Fin W → Bool)
    (hW : W_Q.eval t 0 = W)
    (hact : ∀ (gQ : Query) (i : ℕ) (h : gQ.eval t i < W),
      (active gQ).eval t i = (mask ⟨gQ.eval t i, h⟩).toNat) :
    ∃ p : Program (Fin W),
      read ((emitMaskX W_Q active).output t).toList = some ⟨W, p⟩ ∧
      depth p = 4 ∧
      ((emitMaskX W_Q active).output t).length ≤ 4 * (W + 4 + W * (W + 8)) ∧
      ∀ ψ : Ket (Fin W), run p ψ = ψ ∘ maskFlipWord mask := by
  let hOpFn (j : ℕ) : ℕ := if h : j < W then (if mask ⟨j, h⟩ then 0 else 4) else 4
  let sOpFn (j : ℕ) : ℕ := if h : j < W then (if mask ⟨j, h⟩ then 1 else 4) else 4
  have hH := emitSingleGateClock_read W_Q W_Q
    (fun g => chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 0)) id t
    hOpFn id hW hW
    (fun gQ i hlt => by
      simp only [chooseEqQ_eval, hact gQ i hlt, smallQuery_eval, hOpFn, hlt, ↓reduceDIte]
      cases mask ⟨gQ.eval t i, hlt⟩ <;> rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  have hS := emitSingleGateClock_read W_Q W_Q
    (fun g => chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 1)) id t
    sOpFn id hW hW
    (fun gQ i hlt => by
      simp only [chooseEqQ_eval, hact gQ i hlt, smallQuery_eval, sOpFn, hlt, ↓reduceDIte]
      cases mask ⟨gQ.eval t i, hlt⟩ <;> rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  obtain ⟨hH_read, hH_len⟩ := hH
  obtain ⟨hS_read, hS_len⟩ := hS
  have hpwH : ((List.finRange W).map fun j => singleGate (hOpFn j.val) j).Pairwise
      (fun a b => Disjoint a.support b.support) :=
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)
  have hpwS : ((List.finRange W).map fun j => singleGate (sOpFn j.val) j).Pairwise
      (fun a b => Disjoint a.support b.support) :=
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)
  let lH : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (hOpFn j.val) j, hpwH⟩
  let lS : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (sOpFn j.val) j, hpwS⟩
  let p : Program (Fin W) := [lH] ++ ([lS] ++ ([lS] ++ [lH]))
  have hp_read : read ((emitMaskX W_Q active).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hH_read
      (serialGen_read _ _ t W _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read))
  have hp_len : ((emitMaskX W_Q active).output t).length ≤ 4 * (W + 4 + W * (W + 8)) := by
    dsimp only [emitMaskX]
    have h1 := serialGen_bits_length_le _ _ t _ _ hS_read hH_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read)
    have h3 := serialGen_bits_length_le _ _ t _ _ hH_read
      (serialGen_read _ _ t W _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read))
    omega
  refine ⟨p, hp_read, rfl, hp_len, fun ψ => ?_⟩
  have hH_eq : lH.gates = (List.finRange W).map fun j => singleGate (if mask j then 0 else 4) j := by
    apply List.map_congr_left
    intro j _; simp [hOpFn, j.isLt]
  have hS_eq : lS.gates = (List.finRange W).map fun j => singleGate (if mask j then 1 else 4) j := by
    apply List.map_congr_left
    intro j _; simp [sOpFn, j.isLt]
  change sweep lH.gates (sweep lS.gates (sweep lS.gates (sweep lH.gates ψ))) = _
  rw [hH_eq, hS_eq, sweep_singleGate_mask mask (List.finRange W) (List.nodup_finRange W) ψ]
  funext x; exact congrArg ψ (funext fun i => by simp [maskFlipWord])

/-- Exact action of `emitCNOTClock` on arbitrary kets (one XOR per active pair). -/
theorem emitCNOTClock_action (W_Q countQ : Query) (ctrlQ tgtQ activeQ : Query → Query) (t : Input)
    {W m : ℕ} (cFn tFn : ℕ → ℕ) (actFn : ℕ → Bool)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hctrl : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (ctrlQ gQ).eval t i = cFn (gQ.eval t i))
    (htgt : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (tgtQ gQ).eval t i = tFn (gQ.eval t i))
    (hact : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (activeQ gQ).eval t i = (actFn (gQ.eval t i)).toNat)
    (hcB : ∀ j < m, cFn j < W) (htB : ∀ j < m, tFn j < W)
    (hne : ∀ j < m, cFn j ≠ tFn j)
    (hdisjPair : ∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ →
      cFn j₁ ≠ cFn j₂ ∧ cFn j₁ ≠ tFn j₂ ∧ tFn j₁ ≠ cFn j₂ ∧ tFn j₁ ≠ tFn j₂) :
    ∃ p : Program (Fin W),
      read ((emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 1 ∧
      ((emitCNOTClock W_Q countQ ctrlQ tgtQ activeQ).output t).length ≤ W + 4 + m * (2 * W + 8) ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x =>
        ψ (fun q =>
          if h : ∃ j : Fin m, actFn j.val = true ∧ tFn j.val = q.val then
            xor (x q) (x ⟨cFn h.choose.val, hcB h.choose.val h.choose.isLt⟩)
          else x q) := by
  obtain ⟨hread, hlen⟩ := emitCNOTClock_read W_Q countQ ctrlQ tgtQ activeQ t cFn tFn actFn
    hW hm hctrl htgt hact hcB htB hne hdisjPair
  refine ⟨_, hread, rfl, hlen, fun ψ => ?_⟩
  let gFun (j : Fin m) : Gate (Fin W) :=
    maskedCNOTGate ⟨cFn j.val, hcB j.val j.isLt⟩ ⟨tFn j.val, htB j.val j.isLt⟩
      (fun h => hne j.val j.isLt (congrArg Fin.val h)) (actFn j.val)
  have hrec : ∀ (js : List (Fin m)), js.Nodup →
      ∀ φ : Ket (Fin W),
        sweep (js.map gFun) φ = fun x =>
          φ (fun q =>
            if h : ∃ j ∈ js, actFn j.val = true ∧ tFn j.val = q.val then
              xor (x q) (x ⟨cFn h.choose.val, hcB h.choose.val h.choose.isLt⟩)
            else x q) := by
    intro js hnd
    induction js with
    | nil => intro φ; funext x; simp [sweep_nil]
    | cons j₀ rest ih =>
      obtain ⟨hj₀_not, hrest⟩ := List.nodup_cons.mp hnd
      intro φ
      rw [List.map_cons, sweep_cons, ih hrest]
      funext x
      rw [maskedCNOTGate_act]
      dsimp only
      congr 1
      funext q
      let inner (q' : Fin W) : Bool :=
        if h : ∃ j ∈ rest, actFn j.val = true ∧ tFn j.val = q'.val then
          xor (x q') (x ⟨cFn h.choose.val, hcB h.choose.val h.choose.isLt⟩)
        else x q'
      have hc0_unch : inner ⟨cFn j₀.val, hcB j₀.val j₀.isLt⟩ = x ⟨cFn j₀.val, hcB j₀.val j₀.isLt⟩ := by
        have hno : ¬ ∃ j ∈ rest, actFn j.val = true ∧ tFn j.val = cFn j₀.val := by
          rintro ⟨j, hj, _, heq⟩
          exact (hdisjPair j₀.val j.val j₀.isLt j.isLt (fun h => hj₀_not ((Fin.ext h) ▸ hj))).2.1 heq.symm
        exact dite_eq_right hno
      change (if actFn j₀.val then Function.update inner ⟨tFn j₀.val, htB j₀.val j₀.isLt⟩
        (xor (inner ⟨tFn j₀.val, htB j₀.val j₀.isLt⟩) (inner ⟨cFn j₀.val, hcB j₀.val j₀.isLt⟩))
        else inner) q = _
      cases ha : actFn j₀.val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrest_ex : ∃ j ∈ rest, actFn j.val = true ∧ tFn j.val = q.val
        · have hex : ∃ j ∈ j₀ :: rest, actFn j.val = true ∧ tFn j.val = q.val :=
            let ⟨j, hj, h⟩ := hrest_ex; ⟨j, List.mem_cons_of_mem _ hj, h⟩
          have hch : hex.choose = hrest_ex.choose := by
            by_contra hne'
            have h1 := hex.choose_spec
            have h2 := hrest_ex.choose_spec
            exact (hdisjPair hex.choose.val hrest_ex.choose.val hex.choose.isLt hrest_ex.choose.isLt
              (fun h => hne' (Fin.ext h))).2.2.2 (h1.2.2.trans h2.2.2.symm)
          rw [dite_eq_left hex, hch]; exact dite_eq_left hrest_ex
        · have hno : ¬ ∃ j ∈ j₀ :: rest, actFn j.val = true ∧ tFn j.val = q.val := by
            rintro ⟨j, hj, hactj, ht⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · rw [ha] at hactj; cases hactj
            · exact hrest_ex ⟨j, hj, hactj, ht⟩
          rw [dite_eq_right hno]; exact dite_eq_right hrest_ex
      · simp only [↓reduceIte]
        by_cases hqt : q = ⟨tFn j₀.val, htB j₀.val j₀.isLt⟩
        · subst hqt
          have hex : ∃ j ∈ j₀ :: rest, actFn j.val = true ∧ tFn j.val = tFn j₀.val :=
            ⟨j₀, List.mem_cons_self, ha, rfl⟩
          have hno_rest : ¬ ∃ j ∈ rest, actFn j.val = true ∧ tFn j.val = tFn j₀.val := by
            rintro ⟨j, hj, _, heq⟩
            exact (hdisjPair j₀.val j.val j₀.isLt j.isLt (fun h => hj₀_not ((Fin.ext h) ▸ hj))).2.2.2 heq.symm
          have hch : hex.choose = j₀ := by
            rcases List.mem_cons.mp hex.choose_spec.1 with h | h
            · exact h
            · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
          rw [Function.update_self, hc0_unch, dite_eq_left hex, hch]
          rw [show inner ⟨tFn j₀.val, htB j₀.val j₀.isLt⟩ = x ⟨tFn j₀.val, htB j₀.val j₀.isLt⟩ from
            dite_eq_right hno_rest]
        · rw [Function.update_of_ne hqt]
          have hne_t : tFn j₀.val ≠ q.val := fun h => hqt (Fin.ext h.symm)
          by_cases hrest_ex : ∃ j ∈ rest, actFn j.val = true ∧ tFn j.val = q.val
          · have hex : ∃ j ∈ j₀ :: rest, actFn j.val = true ∧ tFn j.val = q.val :=
              let ⟨j, hj, h⟩ := hrest_ex; ⟨j, List.mem_cons_of_mem _ hj, h⟩
            have hch : hex.choose = hrest_ex.choose := by
              by_contra hne'
              have h1 := hex.choose_spec
              have h2 := hrest_ex.choose_spec
              exact (hdisjPair hex.choose.val hrest_ex.choose.val hex.choose.isLt hrest_ex.choose.isLt
                (fun h => hne' (Fin.ext h))).2.2.2 (h1.2.2.trans h2.2.2.symm)
            rw [dite_eq_left hex, hch]; exact dite_eq_left hrest_ex
          · have hno : ¬ ∃ j ∈ j₀ :: rest, actFn j.val = true ∧ tFn j.val = q.val := by
              rintro ⟨j, hj, hactj, ht⟩
              rcases List.mem_cons.mp hj with rfl | hj
              · exact hne_t ht
              · exact hrest_ex ⟨j, hj, hactj, ht⟩
            rw [dite_eq_right hno]; exact dite_eq_right hrest_ex
  rw [run_singleton]
  change sweep ((List.finRange m).map gFun) ψ = _
  rw [hrec (List.finRange m) (List.nodup_finRange m) ψ]
  funext x; congr 1; funext q
  by_cases h : ∃ j : Fin m, actFn j.val = true ∧ tFn j.val = q.val
  · have h' : ∃ j ∈ List.finRange m, actFn j.val = true ∧ tFn j.val = q.val :=
      let ⟨j, hj⟩ := h; ⟨j, List.mem_finRange j, hj⟩
    rw [dite_eq_left h, dite_eq_left h']
    have hch : h'.choose = h.choose := by
      by_contra hne'
      exact (hdisjPair h'.choose.val h.choose.val h'.choose.isLt h.choose.isLt
        (fun heq => hne' (Fin.ext heq))).2.2.2 (h'.choose_spec.2.2.trans h.choose_spec.2.symm)
    rw [hch]
  · have h' : ¬ ∃ j ∈ List.finRange m, actFn j.val = true ∧ tFn j.val = q.val :=
      fun ⟨j, _, hj⟩ => h ⟨j, hj⟩
    rw [dite_eq_right h, dite_eq_right h']

/-- Exact action of `emitSwapBank`: swaps `(aFn j, bFn j)` for every active `j < m` in 3 clocks. -/
theorem emitSwapBank_read (W_Q countQ : Query) (aQ bQ activeQ : Query → Query) (t : Input)
    {W m : ℕ} (aFn bFn : ℕ → ℕ) (actFn : ℕ → Bool)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (ha : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (aQ gQ).eval t i = aFn (gQ.eval t i))
    (hb : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (bQ gQ).eval t i = bFn (gQ.eval t i))
    (hact : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (activeQ gQ).eval t i = (actFn (gQ.eval t i)).toNat)
    (haB : ∀ j < m, aFn j < W) (hbB : ∀ j < m, bFn j < W)
    (hne : ∀ j < m, aFn j ≠ bFn j)
    (hdisjPair : ∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ →
      aFn j₁ ≠ aFn j₂ ∧ aFn j₁ ≠ bFn j₂ ∧ bFn j₁ ≠ aFn j₂ ∧ bFn j₁ ≠ bFn j₂) :
    ∃ p : Program (Fin W),
      read ((emitSwapBank W_Q countQ aQ bQ activeQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 3 ∧
      ((emitSwapBank W_Q countQ aQ bQ activeQ).output t).length ≤ 3 * (W + 4 + m * (2 * W + 8)) ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x =>
        ψ (fun q =>
          if h : ∃ j : Fin m, actFn j.val = true ∧ aFn j.val = q.val then
            x ⟨bFn h.choose.val, hbB h.choose.val h.choose.isLt⟩
          else if h' : ∃ j : Fin m, actFn j.val = true ∧ bFn j.val = q.val then
            x ⟨aFn h'.choose.val, haB h'.choose.val h'.choose.isLt⟩
          else x q) := by
  obtain ⟨pAB, hAB_read, hAB_dep, hAB_len, hAB_act⟩ :=
    emitCNOTClock_action W_Q countQ aQ bQ activeQ t aFn bFn actFn hW hm ha hb hact haB hbB hne hdisjPair
  obtain ⟨pBA, hBA_read, hBA_dep, hBA_len, hBA_act⟩ :=
    emitCNOTClock_action W_Q countQ bQ aQ activeQ t bFn aFn actFn hW hm hb ha hact hbB haB
      (fun j hj => (hne j hj).symm)
      (fun j₁ j₂ h1 h2 hne' =>
        let hd := hdisjPair j₁ j₂ h1 h2 hne'
        ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩)
  let p := pAB ++ (pBA ++ pAB)
  have hp_read : read ((emitSwapBank W_Q countQ aQ bQ activeQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hAB_read (serialGen_read _ _ t W _ _ hBA_read hAB_read)
  have hp_len : ((emitSwapBank W_Q countQ aQ bQ activeQ).output t).length ≤ 3 * (W + 4 + m * (2 * W + 8)) := by
    dsimp only [emitSwapBank]
    have h1 := serialGen_bits_length_le _ _ t _ _ hBA_read hAB_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hAB_read (serialGen_read _ _ t W _ _ hBA_read hAB_read)
    omega
  have hp_dep : depth p = 3 := by
    simp only [p, depth, List.length_append]
    have d1 : pAB.length = 1 := hAB_dep
    have d2 : pBA.length = 1 := hBA_dep
    omega
  refine ⟨p, hp_read, hp_dep, hp_len, fun ψ => ?_⟩
  let stepAB (y : Fin W → Bool) : Fin W → Bool := fun q =>
    if h : ∃ j : Fin m, actFn j.val = true ∧ bFn j.val = q.val then
      xor (y q) (y ⟨aFn h.choose.val, haB h.choose.val h.choose.isLt⟩)
    else y q
  let stepBA (y : Fin W → Bool) : Fin W → Bool := fun q =>
    if h : ∃ j : Fin m, actFn j.val = true ∧ aFn j.val = q.val then
      xor (y q) (y ⟨bFn h.choose.val, hbB h.choose.val h.choose.isLt⟩)
    else y q
  have huniqA : ∀ {j₁ j₂ : Fin m}, aFn j₁.val = aFn j₂.val → j₁ = j₂ := fun {j₁ j₂} heq => by
    by_contra h; exact (hdisjPair j₁.val j₂.val j₁.isLt j₂.isLt (fun e => h (Fin.ext e))).1 heq
  have huniqB : ∀ {j₁ j₂ : Fin m}, bFn j₁.val = bFn j₂.val → j₁ = j₂ := fun {j₁ j₂} heq => by
    by_contra h; exact (hdisjPair j₁.val j₂.val j₁.isLt j₂.isLt (fun e => h (Fin.ext e))).2.2.2 heq
  have hAB_disj : ∀ (j₁ j₂ : Fin m), aFn j₁.val ≠ bFn j₂.val := fun j₁ j₂ => by
    by_cases h : j₁ = j₂
    · subst h; exact hne j₁.val j₁.isLt
    · exact (hdisjPair j₁.val j₂.val j₁.isLt j₂.isLt (fun e => h (Fin.ext e))).2.1
  have hAB_at_a (y : Fin W → Bool) (j : Fin m) :
      stepAB y ⟨aFn j.val, haB j.val j.isLt⟩ = y ⟨aFn j.val, haB j.val j.isLt⟩ := by
    have hno : ¬ ∃ j' : Fin m, actFn j'.val = true ∧ bFn j'.val = aFn j.val := by
      rintro ⟨j', _, heq⟩; exact hAB_disj j j' heq.symm
    exact dite_eq_right hno
  have hAB_at_b (y : Fin W → Bool) (j : Fin m) (hj : actFn j.val = true) :
      stepAB y ⟨bFn j.val, hbB j.val j.isLt⟩ =
        xor (y ⟨bFn j.val, hbB j.val j.isLt⟩) (y ⟨aFn j.val, haB j.val j.isLt⟩) := by
    have hex : ∃ j' : Fin m, actFn j'.val = true ∧ bFn j'.val = bFn j.val := ⟨j, hj, rfl⟩
    have hch : hex.choose = j := huniqB hex.choose_spec.2
    unfold stepAB
    rw [dite_eq_left hex, hch]
  have hBA_at_b (y : Fin W → Bool) (j : Fin m) :
      stepBA y ⟨bFn j.val, hbB j.val j.isLt⟩ = y ⟨bFn j.val, hbB j.val j.isLt⟩ := by
    have hno : ¬ ∃ j' : Fin m, actFn j'.val = true ∧ aFn j'.val = bFn j.val := by
      rintro ⟨j', _, heq⟩; exact hAB_disj j' j heq
    exact dite_eq_right hno
  have hBA_at_a (y : Fin W → Bool) (j : Fin m) (hj : actFn j.val = true) :
      stepBA y ⟨aFn j.val, haB j.val j.isLt⟩ =
        xor (y ⟨aFn j.val, haB j.val j.isLt⟩) (y ⟨bFn j.val, hbB j.val j.isLt⟩) := by
    have hex : ∃ j' : Fin m, actFn j'.val = true ∧ aFn j'.val = aFn j.val := ⟨j, hj, rfl⟩
    have hch : hex.choose = j := huniqA hex.choose_spec.2
    unfold stepBA
    rw [dite_eq_left hex, hch]
  have hp_run : run p ψ = fun x => ψ (stepAB (stepBA (stepAB x))) := by
    change run (pAB ++ (pBA ++ pAB)) ψ = _
    rw [run_append, run_append, hAB_act, hBA_act, hAB_act]
  rw [hp_run]
  funext x
  exact congrArg ψ (funext fun q => by
    by_cases hA : ∃ j : Fin m, actFn j.val = true ∧ aFn j.val = q.val
    · obtain ⟨j, hj_act, hj_eq⟩ := hA
      have hq_fin : q = ⟨aFn j.val, haB j.val j.isLt⟩ := Fin.ext hj_eq.symm
      have hA_q : ∃ j' : Fin m, actFn j'.val = true ∧ aFn j'.val = q.val := ⟨j, hj_act, hj_eq⟩
      have hch : hA_q.choose = j := huniqA (hA_q.choose_spec.2.trans hj_eq.symm)
      rw [dite_eq_left hA_q, hch, hq_fin, hAB_at_a, hBA_at_a _ j hj_act, hAB_at_a, hAB_at_b _ j hj_act]
      cases x ⟨aFn j.val, haB j.val j.isLt⟩ <;> cases x ⟨bFn j.val, hbB j.val j.isLt⟩ <;> rfl
    · by_cases hB : ∃ j : Fin m, actFn j.val = true ∧ bFn j.val = q.val
      · obtain ⟨j, hj_act, hj_eq⟩ := hB
        have hq_fin : q = ⟨bFn j.val, hbB j.val j.isLt⟩ := Fin.ext hj_eq.symm
        have hB_q : ∃ j' : Fin m, actFn j'.val = true ∧ bFn j'.val = q.val := ⟨j, hj_act, hj_eq⟩
        have hch : hB_q.choose = j := huniqB (hB_q.choose_spec.2.trans hj_eq.symm)
        rw [dite_eq_right hA, dite_eq_left hB_q, hch, hq_fin,
          hAB_at_b _ j hj_act, hBA_at_b, hBA_at_a _ j hj_act, hAB_at_b _ j hj_act, hAB_at_a]
        cases x ⟨aFn j.val, haB j.val j.isLt⟩ <;> cases x ⟨bFn j.val, hbB j.val j.isLt⟩ <;> rfl
      · rw [dite_eq_right hA, dite_eq_right hB]
        have h1 : stepAB (stepBA (stepAB x)) q = stepBA (stepAB x) q := dite_eq_right hB
        have h2 : stepBA (stepAB x) q = stepAB x q := dite_eq_right hA
        have h3 : stepAB x q = x q := dite_eq_right hB
        rw [h1, h2, h3])

/-- Fixed 11-clock, 3-wire Toffoli transducer (reusing `ShorOrdinaryZeroBodyEmit.template`). -/
def toffoliTemplateTransducer : Transducer :=
  literalTape ShorOrdinaryZeroBodyEmit.template.bits

def toffoliProg3 : Program (Fin 3) :=
  ShorOrdinaryZeroBody.ordinaryToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)

theorem toffoliTemplateTransducer_read (t : Input) :
    read (toffoliTemplateTransducer.output t).toList = some ⟨3, toffoliProg3⟩ ∧
    depth toffoliProg3 = 11 ∧
    (toffoliTemplateTransducer.output t).length = ShorOrdinaryZeroBodyEmit.template.bits.length ∧
    ∀ ψ : Ket (Fin 3), run toffoliProg3 ψ =
      fun x => ψ (Function.update x 2 (xor (x 2) (x 0 && x 1))) := by
  have hout : toffoliTemplateTransducer.output t = Input.ofList ShorOrdinaryZeroBodyEmit.template.bits :=
    literalTape_output _ t
  have hdec : ShorOrdinaryZeroBodyEmit.template.decode = some toffoliProg3 :=
    CircuitCode.decode_encode toffoliProg3
  refine ⟨?_, ShorOrdinaryZeroBody.ordinaryToffoli_depth .., congrArg Input.length hout, fun ψ => ?_⟩
  · rw [hout, Input.toList_ofList, read_bits, hdec]; rfl
  · rw [toffoliProg3, ShorOrdinaryZeroBody.ordinaryToffoli_exact]
    classical
    have hsum : ψ = ∑ x : Fin 3 → Bool, ψ x • basis x := by
      funext y; simp [basis, Finset.sum_apply, mul_ite]
    let f (x : Fin 3 → Bool) : Fin 3 → Bool := Function.update x 2 (xor (x 2) (x 0 && x 1))
    have hfinv : Function.Involutive f := by
      intro x; funext i; fin_cases i <;> simp [f]
    funext y
    rw [← linearRun_apply]
    conv_lhs => rw [hsum, map_sum]
    simp only [Finset.sum_apply, map_smul, linearRun_apply, toffoliLayers_basis, Pi.smul_apply, smul_eq_mul]
    have hiff (x : Fin 3 → Bool) : y = f x ↔ f y = x :=
      ⟨fun h => by rw [h, hfinv], fun h => by rw [← h, hfinv]⟩
    simp [basis, f, hiff, mul_ite]

/-- Parallel bank of `count` Toffoli gates on `(a g, b g, tgt g)` in 11 clocks via `replicateCircuit`. -/
@[no_expose] def emitToffoliBank (W count : Query) (a b tgt : Query → Query) : Transducer :=
  replicateCircuit count toffoliTemplateTransducer W
    (fun s j => chooseEqQ j (smallQuery 0) (a s) (chooseEqQ j (smallQuery 1) (b s) (tgt s)))

theorem emitToffoliBank_read (W_Q countQ : Query) (aQ bQ tgtQ : Query → Query) (t : Input)
    {W m : ℕ} (aFn bFn tFn : ℕ → ℕ)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (ha : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < m → (aQ sQ).eval t i = aFn (sQ.eval t i))
    (hb : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < m → (bQ sQ).eval t i = bFn (sQ.eval t i))
    (ht : ∀ (sQ : Query) (i : ℕ), sQ.eval t i < m → (tgtQ sQ).eval t i = tFn (sQ.eval t i))
    (haB : ∀ j < m, aFn j < W) (hbB : ∀ j < m, bFn j < W) (htB : ∀ j < m, tFn j < W)
    (hdist : ∀ j < m, aFn j ≠ bFn j ∧ aFn j ≠ tFn j ∧ bFn j ≠ tFn j)
    (hdisj : ∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ →
      ∀ x ∈ ({aFn j₁, bFn j₁, tFn j₁} : Finset ℕ), x ∉ ({aFn j₂, bFn j₂, tFn j₂} : Finset ℕ)) :
    ∃ p : Program (Fin W),
      read ((emitToffoliBank W_Q countQ aQ bQ tgtQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 11 ∧
      ((emitToffoliBank W_Q countQ aQ bQ tgtQ).output t).length ≤
        W + 2 + (m + 1) * (ShorOrdinaryZeroBodyEmit.template.bits.length + 1) *
          (W + ShorOrdinaryZeroBodyEmit.template.bits.length + 1) ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x =>
        ψ (fun q =>
          if h : ∃ j : Fin m, tFn j.val = q.val then
            xor (x q)
              (x ⟨aFn h.choose.val, haB h.choose.val h.choose.isLt⟩ &&
               x ⟨bFn h.choose.val, hbB h.choose.val h.choose.isLt⟩)
          else x q) := by
  let e (s : Fin m) : Fin 3 ↪ Fin W :=
    ⟨fun k =>
        if k.val = 0 then ⟨aFn s.val, haB s.val s.isLt⟩
        else if k.val = 1 then ⟨bFn s.val, hbB s.val s.isLt⟩
        else ⟨tFn s.val, htB s.val s.isLt⟩,
      by
        intro k₁ k₂ heq
        have hd := hdist s.val s.isLt
        have hv := congrArg Fin.val heq
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hv ⊢
        all_goals first
          | exact (hd.1 hv).elim | exact (hd.1 hv.symm).elim
          | exact (hd.2.1 hv).elim | exact (hd.2.1 hv.symm).elim
          | exact (hd.2.2 hv).elim | exact (hd.2.2 hv.symm).elim⟩
  have he_disj : ∀ s₁ s₂ : Fin m, s₁ ≠ s₂ → ∀ k₁ k₂, e s₁ k₁ ≠ e s₂ k₂ := by
    intro s₁ s₂ hne k₁ k₂ heq
    have hd := hdisj s₁.val s₂.val s₁.isLt s₂.isLt (fun h => hne (Fin.ext h))
    have hv := congrArg Fin.val heq
    fin_cases k₁ <;> fin_cases k₂ <;> simp [e] at hv
    all_goals first
      | exact hd (aFn s₁.val) (by simp) (by rw [hv]; simp)
      | exact hd (bFn s₁.val) (by simp) (by rw [hv]; simp)
      | exact hd (tFn s₁.val) (by simp) (by rw [hv]; simp)
  obtain ⟨ht_read, ht_dep, ht_len, ht_act⟩ := toffoliTemplateTransducer_read t
  let addr (s j : ℕ) : ℕ := if j = 0 then aFn s else if j = 1 then bFn s else tFn s
  obtain ⟨hrep_read, hrep_len⟩ := replicateCircuit_read_of_read countQ toffoliTemplateTransducer W_Q
    (fun s j => chooseEqQ j (smallQuery 0) (aQ s) (chooseEqQ j (smallQuery 1) (bQ s) (tgtQ s)))
    t addr toffoliProg3 e he_disj ht_read hm hW
    (fun sQ jQ i hs => by
      simp only [chooseEqQ_eval, smallQuery_eval, ha sQ i hs, hb sQ i hs, ht sQ i hs, addr])
    (fun s k => by fin_cases k <;> rfl)
  rw [ht_len] at hrep_len
  refine ⟨repProgram e he_disj toffoliProg3, hrep_read,
    (repProgram_depth e he_disj toffoliProg3).trans ht_dep, hrep_len, fun ψ => ?_⟩
  rw [run_repProgram_eq_seq]
  let f3 (x : Fin 3 → Bool) : Fin 3 → Bool := Function.update x 2 (xor (x 2) (x 0 && x 1))
  have hsingle (s : Fin m) (φ : Ket (Fin W)) :
      run (toffoliProg3.map (Layer.rename (e s))) φ =
        fun x => φ (Function.update x ⟨tFn s.val, htB s.val s.isLt⟩
          (xor (x ⟨tFn s.val, htB s.val s.isLt⟩)
            (x ⟨aFn s.val, haB s.val s.isLt⟩ && x ⟨bFn s.val, hbB s.val s.isLt⟩))) := by
    have hclean_triv : ∀ φ₃ : Ket (Fin 3),
        run toffoliProg3 (cleanPrefix (le_refl 3) φ₃) = cleanPrefix (le_refl 3) (φ₃ ∘ f3) := by
      intro φ₃
      have hcp (ξ : Ket (Fin 3)) : cleanPrefix (le_refl 3) ξ = ξ := by
        funext y
        simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
        have hnil : ∀ j : Fin (3 - 3), y (writePrefixLayout 3 3 (le_refl 3) (.inr j)) = false :=
          fun j => Fin.elim0 j
        rw [ite_eq_left hnil]
        exact congrArg ξ (funext fun j => congrArg y (Fin.ext rfl))
      rw [hcp, hcp]
      exact ht_act φ₃
    rw [placed_cleanPrefix_perm (le_refl 3) (e s) toffoliProg3 f3 hclean_triv φ
      (fun _ ⟨j, hj, _⟩ => by omega)]
    funext x
    change φ (placedInvolutive (le_refl 3) (e s) f3 x) = _
    congr 1; funext q
    by_cases hq : q = ⟨tFn s.val, htB s.val s.isLt⟩
    · subst hq
      have he2 : e s 2 = ⟨tFn s.val, htB s.val s.isLt⟩ := rfl
      rw [Function.update_self, ← he2, placedInvolutive_at_data (le_refl 3) (e s) f3 x 2]
      rfl
    · rw [Function.update_of_ne hq]
      by_cases h0 : q = e s 0
      · subst h0
        rw [placedInvolutive_at_data (le_refl 3) (e s) f3 x 0]
        simp [f3]
      · by_cases h1 : q = e s 1
        · subst h1
          rw [placedInvolutive_at_data (le_refl 3) (e s) f3 x 1]
          simp [f3]
        · have hout : q ∉ Set.range (e s) := by
            rintro ⟨k, rfl⟩
            fin_cases k
            · exact h0 rfl
            · exact h1 rfl
            · exact hq rfl
          exact placedInvolutive_outside (le_refl 3) (e s) f3 x q hout
  have hrec : ∀ (ss : List (Fin m)), ss.Nodup →
      ∀ φ : Ket (Fin W),
        run (ss.flatMap fun s => toffoliProg3.map (Layer.rename (e s))) φ =
          fun x => φ (fun q =>
            if h : ∃ j ∈ ss, tFn j.val = q.val then
              xor (x q)
                (x ⟨aFn h.choose.val, haB h.choose.val h.choose.isLt⟩ &&
                 x ⟨bFn h.choose.val, hbB h.choose.val h.choose.isLt⟩)
            else x q) := by
    intro ss hnd
    induction ss with
    | nil => intro φ; funext x; simp [run_nil]
    | cons s rest ih =>
      obtain ⟨hs_not, hrest⟩ := List.nodup_cons.mp hnd
      intro φ
      rw [List.flatMap_cons, run_append, hsingle s, ih hrest]
      funext x; dsimp only; congr 1; funext q
      let inner (q' : Fin W) : Bool :=
        if h : ∃ j ∈ rest, tFn j.val = q'.val then
          xor (x q')
            (x ⟨aFn h.choose.val, haB h.choose.val h.choose.isLt⟩ &&
             x ⟨bFn h.choose.val, hbB h.choose.val h.choose.isLt⟩)
        else x q'
      have ha_unch : inner ⟨aFn s.val, haB s.val s.isLt⟩ = x ⟨aFn s.val, haB s.val s.isLt⟩ := by
        have hno : ¬ ∃ j ∈ rest, tFn j.val = aFn s.val := by
          rintro ⟨j, hj, heq⟩
          exact hdisj s.val j.val s.isLt j.isLt (fun h => hs_not ((Fin.ext h) ▸ hj))
            (aFn s.val) (by simp) (by rw [← heq]; simp)
        exact dite_eq_right hno
      have hb_unch : inner ⟨bFn s.val, hbB s.val s.isLt⟩ = x ⟨bFn s.val, hbB s.val s.isLt⟩ := by
        have hno : ¬ ∃ j ∈ rest, tFn j.val = bFn s.val := by
          rintro ⟨j, hj, heq⟩
          exact hdisj s.val j.val s.isLt j.isLt (fun h => hs_not ((Fin.ext h) ▸ hj))
            (bFn s.val) (by simp) (by rw [← heq]; simp)
        exact dite_eq_right hno
      change Function.update inner ⟨tFn s.val, htB s.val s.isLt⟩
        (xor (inner ⟨tFn s.val, htB s.val s.isLt⟩)
          (inner ⟨aFn s.val, haB s.val s.isLt⟩ && inner ⟨bFn s.val, hbB s.val s.isLt⟩)) q = _
      by_cases hqt : q = ⟨tFn s.val, htB s.val s.isLt⟩
      · subst hqt
        have hno_rest : ¬ ∃ j ∈ rest, tFn j.val = tFn s.val := by
          rintro ⟨j, hj, heq⟩
          exact hdisj s.val j.val s.isLt j.isLt (fun h => hs_not ((Fin.ext h) ▸ hj))
            (tFn s.val) (by simp) (by rw [← heq]; simp)
        have hex : ∃ j ∈ s :: rest, tFn j.val = tFn s.val := ⟨s, List.mem_cons_self, rfl⟩
        have hch : hex.choose = s := by
          rcases List.mem_cons.mp hex.choose_spec.1 with h | h
          · exact h
          · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
        rw [Function.update_self, ha_unch, hb_unch, dite_eq_left hex, hch]
        rw [show inner ⟨tFn s.val, htB s.val s.isLt⟩ = x ⟨tFn s.val, htB s.val s.isLt⟩ from
          dite_eq_right hno_rest]
      · rw [Function.update_of_ne hqt]
        have hne_t : tFn s.val ≠ q.val := fun h => hqt (Fin.ext h.symm)
        by_cases hrest_ex : ∃ j ∈ rest, tFn j.val = q.val
        · have hex : ∃ j ∈ s :: rest, tFn j.val = q.val :=
            let ⟨j, hj, h⟩ := hrest_ex; ⟨j, List.mem_cons_of_mem _ hj, h⟩
          have hch : hex.choose = hrest_ex.choose := by
            by_contra hne'
            have heq := hex.choose_spec.2.trans hrest_ex.choose_spec.2.symm
            exact hdisj hex.choose.val hrest_ex.choose.val hex.choose.isLt hrest_ex.choose.isLt
              (fun h => hne' (Fin.ext h)) (tFn hex.choose.val) (by simp) (by rw [heq]; simp)
          rw [dite_eq_left hex, hch]; exact dite_eq_left hrest_ex
        · have hno : ¬ ∃ j ∈ s :: rest, tFn j.val = q.val := by
            rintro ⟨j, hj, heq⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hne_t heq
            · exact hrest_ex ⟨j, hj, heq⟩
          rw [dite_eq_right hno]; exact dite_eq_right hrest_ex
  rw [hrec (List.finRange m) (List.nodup_finRange m) ψ]
  funext x; congr 1; funext q
  by_cases h : ∃ j : Fin m, tFn j.val = q.val
  · have h' : ∃ j ∈ List.finRange m, tFn j.val = q.val :=
      let ⟨j, hj⟩ := h; ⟨j, List.mem_finRange j, hj⟩
    rw [dite_eq_left h, dite_eq_left h']
    have hch : h'.choose = h.choose := by
      by_contra hne'
      have heq := h'.choose_spec.2.trans h.choose_spec.symm
      exact hdisj h'.choose.val h.choose.val h'.choose.isLt h.choose.isLt
        (fun e => hne' (Fin.ext e)) (tFn h'.choose.val) (by simp) (by rw [heq]; simp)
    rw [hch]
  · have h' : ¬ ∃ j ∈ List.finRange m, tFn j.val = q.val :=
      fun ⟨j, _, hj⟩ => h ⟨j, hj⟩
    rw [dite_eq_right h, dite_eq_right h']

end DepthReduction.Uniform.ArithmeticUniform
