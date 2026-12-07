module

public import DepthReduction.Uniform.CliffordFixedCircuit
public import DepthReduction.Uniform.NativeTransferScan

/-! # Strict-logspace queries for fixed-depth Clifford Pauli frames

For any fixed depth bound `D : ℕ`, constructs bounded `Logspace.Query` trees
that evaluate:

* `layerHasHQuery s`, `layerHasSQuery s`, `layerHasEdgeQuery s` directly on
  the encoded source circuit tape (handling unbounded `fanout` via
  `NativeTransferScan.fanoutTargets`),
* `oneLayerSympQuery s` and statically composed `sympQuery t s` (`t ≤ s ≤ D`)
  for the `2n × 2n` symplectic transfer matrix `M_{L_{s-1}} ⋯ M_{L_t}`,
* `progPhaseQuery t s` for the mod-4 Clifford phase `c_k`,
* `frameUQuery D`, `frameVQuery D`, `framePhaseQuery D`, `frameCommQuery D`,
* `graphUQuery D`, `graphVQuery D` (bounded endpoints for Stage B `GraphPhaseEmit`),
* `linearMatQuery D` (incidence matrix for Stage C `LinearExitEmit.emitWrite`).
-/

@[expose] public section

namespace DepthReduction.Uniform.CliffordFixedQueries

open Circuit CircuitCode Paper.Composition
open CliffordFixedPauli CliffordFixedCircuit
open TerminalSeedSerialize SerializedScan SerializedNativeGateRows NativeTransferScan

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Arithmetic and dimension query abbreviations -/

private def k := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def ltQ := lessQuery
private def eqQ := eqQuery
private def choose := chooseQuery

@[no_expose] def nQuery : Query := sourceWidthQuery
@[no_expose] def depthQuery : Query := sourceDepthQuery
@[no_expose] def twoNQuery : Query := mul (k 2) nQuery
@[no_expose] def bellWidthQuery (D : ℕ) : Query := mul (k (2 * D)) nQuery
@[no_expose] def baseWidthQuery (D : ℕ) : Query := mul (k (2 * D + 1)) nQuery
@[no_expose] def graphWidthQuery (D : ℕ) : Query :=
  add (add (baseWidthQuery D) (k 1)) (mul (bellWidthQuery D) (baseWidthQuery D))
@[no_expose] def writeWidthQuery (D : ℕ) : Query :=
  add (add (bellWidthQuery D) (bellWidthQuery D)) (mul (bellWidthQuery D) (bellWidthQuery D))
@[no_expose] def finalWidthQuery (D : ℕ) : Query :=
  let g := graphWidthQuery D
  let w := writeWidthQuery D
  choose (ltQ g w) w g

theorem nQuery_eval {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    nQuery.eval (Input.ofList (encode p).bits) i = n :=
  (sourceHeader_eval (encode p) i).1

theorem depthQuery_eval {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    depthQuery.eval (Input.ofList (encode p).bits) i = p.length := by
  rw [depthQuery]
  simpa [encode] using (sourceHeader_eval (encode p) i).2

theorem twoNQuery_eval {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    twoNQuery.eval (Input.ofList (encode p).bits) i = 2 * n := by
  simp [twoNQuery, mul, k, Query.eval, Arith.eval, smallQuery_eval, nQuery_eval]

theorem bellWidthQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (bellWidthQuery D).eval (Input.ofList (encode p).bits) i = bellWidth D n := by
  simp [bellWidthQuery, bellWidth, mul, k, Query.eval, Arith.eval, smallQuery_eval, nQuery_eval]

theorem baseWidthQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (baseWidthQuery D).eval (Input.ofList (encode p).bits) i = baseWidth D n := by
  simp [baseWidthQuery, baseWidth, mul, k, Query.eval, Arith.eval, smallQuery_eval, nQuery_eval]

theorem graphWidthQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (graphWidthQuery D).eval (Input.ofList (encode p).bits) i = graphWidth D n := by
  simp [graphWidthQuery, graphWidth, add, mul, k, Query.eval, Arith.eval, smallQuery_eval,
    bellWidthQuery_eval, baseWidthQuery_eval]

theorem writeWidthQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (writeWidthQuery D).eval (Input.ofList (encode p).bits) i = writeWidth D n := by
  simp [writeWidthQuery, writeWidth, LinearExitCircuit.width, add, mul, Query.eval, Arith.eval,
    bellWidthQuery_eval]

theorem finalWidthQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (finalWidthQuery D).eval (Input.ofList (encode p).bits) i = finalWidth D n := by
  unfold finalWidthQuery finalWidth
  have hbit : (ltQ (graphWidthQuery D) (writeWidthQuery D)).eval (Input.ofList (encode p).bits) i ≤ 1 := by
    rw [ltQ, lessQuery_eval]; exact Bool.toNat_le _
  rw [choose, chooseQuery_eval _ _ _ _ _ hbit, ltQ, lessQuery_eval,
    graphWidthQuery_eval, writeWidthQuery_eval]
  by_cases h : graphWidth D n < writeWidth D n
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (Nat.le_of_not_gt h)]

/-! ## Tape-length bounds for encoded programs -/

theorem width_lt_bits_length {n : ℕ} (p : Program (Fin n)) :
    n < (encode p).bits.length := by
  simp only [encode, CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

theorem twoN_lt_pow2 {n : ℕ} (p : Program (Fin n)) :
    2 * n < ((encode p).bits.length + 2) ^ 2 := by
  have h := width_lt_bits_length p
  nlinarith

theorem sq_width_lt_pow3 {n : ℕ} (p : Program (Fin n)) :
    n * n < ((encode p).bits.length + 2) ^ 3 := by
  have h := width_lt_bits_length p
  have h2 : n * n < ((encode p).bits.length + 2) ^ 2 := by nlinarith
  exact h2.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

theorem twoN_sq_lt_pow3 {n : ℕ} (p : Program (Fin n)) :
    (2 * n) * (2 * n) < ((encode p).bits.length + 2) ^ 3 := by
  have h := width_lt_bits_length p
  set L := (encode p).bits.length
  have h1 : (2 * n) * (2 * n) ≤ 4 * (L * L) := by nlinarith
  have h2 : 4 * (L * L) < (L + 2) * ((L + 2) * (L + 2)) := by nlinarith
  rw [pow_three]
  exact lt_of_le_of_lt h1 h2

private theorem choose_eval_bool (cond yes no : Query) (t : Input) (i : ℕ) (b : Bool)
    (hc : cond.eval t i = b.toNat) :
    (choose cond yes no).eval t i = if b then yes.eval t i else no.eval t i := by
  rw [choose, chooseQuery_eval t i cond yes no (hc ▸ Bool.toNat_le b), hc]
  cases b <;> simp

private theorem choose_lt_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose (ltQ a b) yes no).eval t i = if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  rw [ltQ, choose_eval_bool _ _ _ _ _ (decide (a.eval t i < b.eval t i)) (lessQuery_eval a b t i)]
  simp

private theorem choose_eq_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose (eqQ a b) yes no).eval t i = if a.eval t i = b.eval t i then yes.eval t i else no.eval t i := by
  rw [eqQ, choose_eval_bool _ _ _ _ _ (decide (a.eval t i = b.eval t i)) (eqQuery_eval a b t i)]
  simp

/-! ## Layer predicate queries (`H`, `S`, and CNOT/fanout edges) -/

/-- Returns `1` iff layer `s` contains `Gate.H q`, for `q < n`. -/
@[no_expose] def layerHasHQuery (s : ℕ) : Query :=
  choose (ltQ (k s) depthQuery)
    (scanAny 2 (gateCountAt (k s)) fun req slot =>
      mul (eqQ (gateAt 1 (k s) slot) (k 0)) (eqQ (gateAt 2 (k s) slot) req))
    (k 0)

/-- Returns `1` iff layer `s` contains `Gate.S q`, for `q < n`. -/
@[no_expose] def layerHasSQuery (s : ℕ) : Query :=
  choose (ltQ (k s) depthQuery)
    (scanAny 2 (gateCountAt (k s)) fun req slot =>
      mul (eqQ (gateAt 1 (k s) slot) (k 1)) (eqQ (gateAt 2 (k s) slot) req))
    (k 0)

/-- Returns `1` iff layer `s` contains `cnot c tgt` or `fanout c ts` with `tgt ∈ ts`,
evaluated at `pos = c * n + tgt`. -/
@[no_expose] def layerHasEdgeQuery (s : ℕ) : Query :=
  let len := gateCountAt (k s)
  let innerDeg := 3 + len.outputDegree
  choose (ltQ (k s) depthQuery)
    (scanAny 3 len fun req slot =>
      let ctrl := div req nQuery
      let tgt := mod req nQuery
      let tag := gateAt 1 (k s) slot
      let pri := gateAt 2 (k s) slot
      let isCnot := mul (eqQ tag (k 3)) (mul (eqQ pri ctrl)
        (eqQ (extraFieldQuery (k s) slot (k 0)) tgt))
      let isFan := mul (eqQ tag (k 4)) (mul (eqQ pri ctrl)
        (fanoutTargets innerDeg (k s) slot tgt))
      ltQ (k 0) (add isCnot isFan))
    (k 0)

theorem layerHasHQuery_eval (s : ℕ) {n : ℕ} (p : Program (Fin n)) (q : Fin n) :
    (layerHasHQuery s).eval (Input.ofList (encode p).bits) q.val =
      (layerHasH (paddedLayer p s) q).toNat := by
  classical
  let t := Input.ofList (encode p).bits
  change (layerHasHQuery s).eval t q.val = _
  rw [layerHasHQuery, choose_lt_eval, k, smallQuery_eval, depthQuery_eval]
  by_cases hs : s < p.length
  · simp only [hs, ite_true]
    have hcl_len : (encode p).clocks.length = p.length := by simp [encode]
    have hcl_get : (encode p).clocks[s]'(by rw [hcl_len]; exact hs) =
        p[s].gates.map GateCode.encode := by simp [encode]
    have hlen : (gateCountAt (k s)).eval t q.val = p[s].gates.length := by
      have h := gateCountAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ (k s) q.val (smallQuery_eval ..)
      simpa [hcl_get] using h
    have hq_fit : q.val < (t.length + 2) ^ 2 :=
      q.isLt.trans ((width_lt_bits_length p).trans (by
        change (encode p).bits.length < ((encode p).bits.length + 2) ^ 2; nlinarith))
    let P (i : ℕ) : Prop := ∃ hi : i < p[s].gates.length, p[s].gates[i] = Gate.H q
    have hscan := scanAny_eval 2 (gateCountAt (k s))
      (fun req slot => mul (eqQ (gateAt 1 (k s) slot) (k 0)) (eqQ (gateAt 2 (k s) slot) req))
      t q.val p[s].gates.length hq_fit hlen P (fun i hi req slot r _ hr hslot => by
        have hi' : i < ((encode p).clocks[s]'(by rw [hcl_len]; exact hs)).length := by
          simpa [hcl_get] using hi
        have hgate := gateAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ ⟨i, hi'⟩
          (k s) slot r (smallQuery_eval ..) hslot
        simp only [hcl_get, List.getElem_map] at hgate
        change (eqQ (gateAt 1 (k s) slot) (k 0)).eval t r * (eqQ (gateAt 2 (k s) slot) req).eval t r = _
        rw [eqQ, eqQuery_eval, eqQuery_eval, hgate.1, hgate.2, hr, k, smallQuery_eval]
        cases hg : p[s].gates[i] with
        | H w =>
          by_cases hw : w = q
          · subst hw; simp [P, hi, hg, GateCode.encode, opcode, primary]
          · simp [P, hi, hg, GateCode.encode, opcode, primary, hw, Fin.val_ne_of_ne hw]
        | S _ | T _ | cnot _ _ _ | fanout _ _ _ =>
          simp [P, hi, hg, GateCode.encode, opcode])
    dsimp only [k] at hscan
    rw [hscan]
    have hiff : (∃ i < p[s].gates.length, P i) ↔ layerHasH (paddedLayer p s) q = true := by
      rw [paddedLayer, dite_eq_left hs, layerHasH_iff]
      constructor
      · rintro ⟨i, hi, _, heq⟩; rw [← heq]; exact List.getElem_mem hi
      · intro hmem
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, hi, heq⟩
    by_cases h : layerHasH (paddedLayer p s) q = true
    · simp [h, hiff.mpr h]
    · simp only [Bool.not_eq_true] at h
      have hn : ¬ ∃ i < p[s].gates.length, P i := fun hex => by
        have := hiff.mp hex; simp [h] at this
      simp [h, hn]
  · simp only [hs, ite_false, smallQuery_eval, paddedLayer, dite_false, layerHasH,
      List.any_nil, Bool.toNat_false]

theorem layerHasSQuery_eval (s : ℕ) {n : ℕ} (p : Program (Fin n)) (q : Fin n) :
    (layerHasSQuery s).eval (Input.ofList (encode p).bits) q.val =
      (layerHasS (paddedLayer p s) q).toNat := by
  classical
  let t := Input.ofList (encode p).bits
  change (layerHasSQuery s).eval t q.val = _
  rw [layerHasSQuery, choose_lt_eval, k, smallQuery_eval, depthQuery_eval]
  by_cases hs : s < p.length
  · simp only [hs, ite_true]
    have hcl_len : (encode p).clocks.length = p.length := by simp [encode]
    have hcl_get : (encode p).clocks[s]'(by rw [hcl_len]; exact hs) =
        p[s].gates.map GateCode.encode := by simp [encode]
    have hlen : (gateCountAt (k s)).eval t q.val = p[s].gates.length := by
      have h := gateCountAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ (k s) q.val (smallQuery_eval ..)
      simpa [hcl_get] using h
    have hq_fit : q.val < (t.length + 2) ^ 2 :=
      q.isLt.trans ((width_lt_bits_length p).trans (by
        change (encode p).bits.length < ((encode p).bits.length + 2) ^ 2; nlinarith))
    let P (i : ℕ) : Prop := ∃ hi : i < p[s].gates.length, p[s].gates[i] = Gate.S q
    have hscan := scanAny_eval 2 (gateCountAt (k s))
      (fun req slot => mul (eqQ (gateAt 1 (k s) slot) (k 1)) (eqQ (gateAt 2 (k s) slot) req))
      t q.val p[s].gates.length hq_fit hlen P (fun i hi req slot r _ hr hslot => by
        have hi' : i < ((encode p).clocks[s]'(by rw [hcl_len]; exact hs)).length := by
          simpa [hcl_get] using hi
        have hgate := gateAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ ⟨i, hi'⟩
          (k s) slot r (smallQuery_eval ..) hslot
        simp only [hcl_get, List.getElem_map] at hgate
        change (eqQ (gateAt 1 (k s) slot) (k 1)).eval t r * (eqQ (gateAt 2 (k s) slot) req).eval t r = _
        rw [eqQ, eqQuery_eval, eqQuery_eval, hgate.1, hgate.2, hr, k, smallQuery_eval]
        cases hg : p[s].gates[i] with
        | S w =>
          by_cases hw : w = q
          · subst hw; simp [P, hi, hg, GateCode.encode, opcode, primary]
          · simp [P, hi, hg, GateCode.encode, opcode, primary, hw, Fin.val_ne_of_ne hw]
        | H _ | T _ | cnot _ _ _ | fanout _ _ _ =>
          simp [P, hi, hg, GateCode.encode, opcode])
    dsimp only [k] at hscan
    rw [hscan]
    have hiff : (∃ i < p[s].gates.length, P i) ↔ layerHasS (paddedLayer p s) q = true := by
      rw [paddedLayer, dite_eq_left hs, layerHasS_iff]
      constructor
      · rintro ⟨i, hi, _, heq⟩; rw [← heq]; exact List.getElem_mem hi
      · intro hmem
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, hi, heq⟩
    by_cases h : layerHasS (paddedLayer p s) q = true
    · simp [h, hiff.mpr h]
    · simp only [Bool.not_eq_true] at h
      have hn : ¬ ∃ i < p[s].gates.length, P i := fun hex => by
        have := hiff.mp hex; simp [h] at this
      simp [h, hn]
  · simp only [hs, ite_false, smallQuery_eval, paddedLayer, dite_false, layerHasS,
      List.any_nil, Bool.toNat_false]

theorem layerHasEdgeQuery_eval (s : ℕ) {n : ℕ} (p : Program (Fin n)) (c tgt : Fin n) :
    (layerHasEdgeQuery s).eval (Input.ofList (encode p).bits) (c.val * n + tgt.val) =
      (layerHasEdge (paddedLayer p s) c tgt).toNat := by
  classical
  let t := Input.ofList (encode p).bits
  let pos := c.val * n + tgt.val
  change (layerHasEdgeQuery s).eval t pos = _
  have hc := c.isLt; have htgt := tgt.isLt
  have hn : 0 < n := by omega
  have hpos_lt : pos < n * n := by dsimp only [pos]; nlinarith
  have hpos_fit : pos < (t.length + 2) ^ 3 :=
    hpos_lt.trans (sq_width_lt_pow3 p)
  have hdiv : pos / n = c.val := by
    change (c.val * n + tgt.val) / n = c.val
    rw [Nat.mul_comm c.val n, Nat.add_comm, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt htgt, Nat.zero_add]
  have hmod : pos % n = tgt.val := by
    change (c.val * n + tgt.val) % n = tgt.val
    rw [Nat.mul_comm c.val n, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htgt]
  rw [layerHasEdgeQuery, choose_lt_eval, k, smallQuery_eval, depthQuery_eval]
  by_cases hs : s < p.length
  · simp only [hs, ite_true]
    have hcl_len : (encode p).clocks.length = p.length := by simp [encode]
    have hcl_get : (encode p).clocks[s]'(by rw [hcl_len]; exact hs) =
        p[s].gates.map GateCode.encode := by simp [encode]
    have hlen : (gateCountAt (k s)).eval t pos = p[s].gates.length := by
      have h := gateCountAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ (k s) pos (smallQuery_eval ..)
      simpa [hcl_get] using h
    let P (i : ℕ) : Prop := ∃ hi : i < p[s].gates.length,
      (∃ hne : c ≠ tgt, p[s].gates[i] = Gate.cnot c tgt hne) ∨
      (∃ ts hsep, p[s].gates[i] = Gate.fanout c ts hsep ∧ tgt ∈ ts)
    have hscan := scanAny_eval 3 (gateCountAt (k s)) _ t pos p[s].gates.length hpos_fit hlen P
      (fun i hi req slot r hr_fit hreq hslot => by
        have hi' : i < ((encode p).clocks[s]'(by rw [hcl_len]; exact hs)).length := by
          simpa [hcl_get] using hi
        have hgate := gateAt_eval (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ ⟨i, hi'⟩
          (k s) slot r (smallQuery_eval ..) hslot
        simp only [hcl_get, List.getElem_map] at hgate
        have hctrl : (div req nQuery).eval t r = c.val := by
          change req.eval t r / nQuery.eval t r = c.val
          rw [hreq, nQuery_eval, hdiv]
        have htgt_q : (mod req nQuery).eval t r = tgt.val := by
          change req.eval t r % nQuery.eval t r = tgt.val
          rw [hreq, nQuery_eval, hmod]
        change (ltQ (k 0) (add
          (mul (eqQ (gateAt 1 (k s) slot) (k 3)) (mul (eqQ (gateAt 2 (k s) slot) (div req nQuery))
            (eqQ (extraFieldQuery (k s) slot (k 0)) (mod req nQuery))))
          (mul (eqQ (gateAt 1 (k s) slot) (k 4)) (mul (eqQ (gateAt 2 (k s) slot) (div req nQuery))
            (fanoutTargets (3 + (gateCountAt (k s)).outputDegree) (k s) slot (mod req nQuery)))))).eval t r =
          (decide (P i)).toNat
        rw [ltQ, lessQuery_eval]
        change (decide ((k 0).eval t r <
          (eqQ (gateAt 1 (k s) slot) (k 3)).eval t r *
            ((eqQ (gateAt 2 (k s) slot) (div req nQuery)).eval t r *
              (eqQ (extraFieldQuery (k s) slot (k 0)) (mod req nQuery)).eval t r) +
          (eqQ (gateAt 1 (k s) slot) (k 4)).eval t r *
            ((eqQ (gateAt 2 (k s) slot) (div req nQuery)).eval t r *
              (fanoutTargets (3 + (gateCountAt (k s)).outputDegree) (k s) slot (mod req nQuery)).eval t r))).toNat = _
        simp only [eqQ, eqQuery_eval]
        rw [hgate.1, hgate.2, hctrl, htgt_q, k, smallQuery_eval, smallQuery_eval, smallQuery_eval]
        cases hg : p[s].gates[i] with
        | H _ | S _ | T _ =>
          simp [P, hi, hg, GateCode.encode, opcode]
        | cnot c' t' hne =>
          have hshape : ((encode p).clocks[s]'(by rw [hcl_len]; exact hs))[i]'hi' =
              GateCode.cnot c'.val t'.val := by
            simp [hcl_get, hg, GateCode.encode]
          have hextra := extraFieldQuery_eval (c := encode p) ⟨s, by rw [hcl_len]; exact hs⟩ ⟨i, hi'⟩
            ⟨0, by simp [hshape, extraFields]⟩ (smallQuery s) slot (smallQuery 0) r
            (smallQuery_eval ..) hslot (smallQuery_eval ..)
          simp only [hshape, extraFields, List.getElem_cons_zero] at hextra
          rw [hextra]
          by_cases hc_eq : c' = c
          · subst hc_eq
            by_cases ht_eq : t' = tgt
            · subst ht_eq; simp [P, hi, hg, GateCode.encode, opcode, primary, hne]
            · simp [P, hi, hg, GateCode.encode, opcode, primary, ht_eq, Fin.val_ne_of_ne ht_eq]
          · simp [P, hi, hg, GateCode.encode, opcode, primary, hc_eq, Fin.val_ne_of_ne hc_eq]
        | fanout c' ts hsep =>
          let xs := ((List.finRange n).filter (· ∈ ts)).map Fin.val
          have hshape : ((encode p).clocks[s]'(by rw [hcl_len]; exact hs))[i]'hi' =
              GateCode.fanout c'.val xs := by
            simp [hcl_get, hg, GateCode.encode, xs]
          have hfan := fanoutTargets_eval (3 + (gateCountAt (smallQuery s)).outputDegree)
            (encode p) ⟨s, by rw [hcl_len]; exact hs⟩ ⟨i, hi'⟩ (smallQuery s) slot
            (mod req nQuery) r c'.val tgt.val xs hr_fit hshape
            (smallQuery_eval ..) hslot htgt_q
          rw [hfan]
          have hmem_xs : tgt.val ∈ xs ↔ tgt ∈ ts := by
            simp only [xs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            exact ⟨fun ⟨w, hw, he⟩ => (Fin.ext he) ▸ hw, fun h => ⟨tgt, h, rfl⟩⟩
          by_cases hc_eq : c' = c
          · subst hc_eq
            by_cases hm : tgt ∈ ts
            · simp [P, hi, hg, GateCode.encode, opcode, primary, hmem_xs.mpr hm, hm, hsep]
            · simp [P, hi, hg, GateCode.encode, opcode, primary, show ¬ tgt.val ∈ xs from mt hmem_xs.mp hm, hm]
          · simp [P, hi, hg, GateCode.encode, opcode, primary, hc_eq, Fin.val_ne_of_ne hc_eq])
    dsimp only [k] at hscan
    rw [hscan]
    have hiff : (∃ i < p[s].gates.length, P i) ↔ layerHasEdge (paddedLayer p s) c tgt = true := by
      rw [paddedLayer, dite_eq_left hs, layerHasEdge_iff]
      constructor
      · rintro ⟨i, hi, _, (⟨hne, heq⟩ | ⟨ts, hsep, heq, hm⟩)⟩
        · exact Or.inl ⟨hne, heq ▸ List.getElem_mem hi⟩
        · exact Or.inr ⟨ts, hsep, heq ▸ List.getElem_mem hi, hm⟩
      · rintro (⟨hne, hmem⟩ | ⟨ts, hsep, hmem, hm⟩)
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          exact ⟨i, hi, hi, Or.inl ⟨hne, heq⟩⟩
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          exact ⟨i, hi, hi, Or.inr ⟨ts, hsep, heq, hm⟩⟩
    by_cases h : layerHasEdge (paddedLayer p s) c tgt = true
    · simp [h, hiff.mpr h]
    · simp only [Bool.not_eq_true] at h
      have hn : ¬ ∃ i < p[s].gates.length, P i := fun hex => by
        have := hiff.mp hex; simp [h] at this
      simp [h, hn]
  · simp only [hs, ite_false, smallQuery_eval, paddedLayer, dite_false, layerHasEdge,
      List.any_nil, Bool.toNat_false]

/-! ## Single-layer and multi-layer symplectic matrix queries -/

/-- Entry `(outC, inC)` of `layerSympMat (paddedLayer p s)` at `pos = outC * (2*n) + inC`. -/
@[no_expose] def oneLayerSympQuery (s : ℕ) : Query :=
  let p3 := positionQuery 3
  let outC := div p3 twoNQuery
  let inC := mod p3 twoNQuery
  let ao := div outC nQuery
  let qo := mod outC nQuery
  let ai := div inC nQuery
  let qi := mod inC nQuery
  let hH := Query.reindex (layerHasHQuery s) qo
  let hS := Query.reindex (layerHasSQuery s) qo
  let hE_oi := Query.reindex (layerHasEdgeQuery s) (add (mul qo nQuery) qi)
  let hE_io := Query.reindex (layerHasEdgeQuery s) (add (mul qi nQuery) qo)
  let diagVal :=
    choose (eqQ ao (k 0))
      (choose (eqQ ai (k 0)) (sub (k 1) hH) (ltQ (k 0) (add hH hS)))
      (choose (eqQ ai (k 0)) hH (sub (k 1) hH))
  let offVal :=
    choose (eqQ ao (k 0))
      (choose (eqQ ai (k 0)) hE_oi (k 0))
      (choose (eqQ ai (k 0)) (k 0) hE_io)
  choose (eqQ qo qi) diagVal offVal

private theorem coord_div_mod {n : ℕ} (c : Fin (2 * n)) :
    c.val / n = (coordAxis c).toNat ∧ c.val % n = (coordWire c).val := by
  have hc := c.isLt
  have hn : 0 < n := by omega
  refine ⟨?_, rfl⟩
  by_cases h : n ≤ c.val
  · have hdiv : c.val / n = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using h
      · simpa [two_mul] using hc
    simp [coordAxis, h, hdiv]
  · simp [coordAxis, h, Nat.div_eq_of_lt (by omega : c.val < n)]

theorem oneLayerSympQuery_eval (s : ℕ) {n : ℕ} (p : Program (Fin n))
    (outC inC : Fin (2 * n)) :
    (oneLayerSympQuery s).eval (Input.ofList (encode p).bits) (outC.val * (2 * n) + inC.val) =
      (layerSympMat (paddedLayer p s) outC inC).toNat := by
  let t := Input.ofList (encode p).bits
  let pos := outC.val * (2 * n) + inC.val
  change (oneLayerSympQuery s).eval t pos = _
  have h2n : 0 < 2 * n := Nat.pos_of_ne_zero fun hz => by have := outC.isLt; omega
  have hpos_lt : pos < (2 * n) * (2 * n) := by dsimp only [pos]; nlinarith [outC.isLt, inC.isLt]
  have hpos_fit : pos < (t.length + 2) ^ 3 := hpos_lt.trans (twoN_sq_lt_pow3 p)
  have hp3 : (positionQuery 3).eval t pos = pos := positionQuery_eval 3 t pos hpos_fit
  have hout : (div (positionQuery 3) twoNQuery).eval t pos = outC.val := by
    change (positionQuery 3).eval t pos / twoNQuery.eval t pos = outC.val
    rw [hp3, twoNQuery_eval]
    change (outC.val * (2 * n) + inC.val) / (2 * n) = outC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_div_left _ _ h2n,
      Nat.div_eq_of_lt inC.isLt, Nat.zero_add]
  have hin : (mod (positionQuery 3) twoNQuery).eval t pos = inC.val := by
    change (positionQuery 3).eval t pos % twoNQuery.eval t pos = inC.val
    rw [hp3, twoNQuery_eval]
    change (outC.val * (2 * n) + inC.val) % (2 * n) = inC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt inC.isLt]
  have hao : (div (div (positionQuery 3) twoNQuery) nQuery).eval t pos = (coordAxis outC).toNat := by
    change (div (positionQuery 3) twoNQuery).eval t pos / nQuery.eval t pos = _
    rw [hout, nQuery_eval]; exact (coord_div_mod outC).1
  have hqo : (mod (div (positionQuery 3) twoNQuery) nQuery).eval t pos = (coordWire outC).val := by
    change (div (positionQuery 3) twoNQuery).eval t pos % nQuery.eval t pos = _
    rw [hout, nQuery_eval]; exact (coord_div_mod outC).2
  have hai : (div (mod (positionQuery 3) twoNQuery) nQuery).eval t pos = (coordAxis inC).toNat := by
    change (mod (positionQuery 3) twoNQuery).eval t pos / nQuery.eval t pos = _
    rw [hin, nQuery_eval]; exact (coord_div_mod inC).1
  have hqi : (mod (mod (positionQuery 3) twoNQuery) nQuery).eval t pos = (coordWire inC).val := by
    change (mod (positionQuery 3) twoNQuery).eval t pos % nQuery.eval t pos = _
    rw [hin, nQuery_eval]; exact (coord_div_mod inC).2
  have hH_ev : (Query.reindex (layerHasHQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos =
      (layerHasH (paddedLayer p s) (coordWire outC)).toNat := by
    change (layerHasHQuery s).eval t _ = _
    rw [hqo]; exact layerHasHQuery_eval s p (coordWire outC)
  have hS_ev : (Query.reindex (layerHasSQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos =
      (layerHasS (paddedLayer p s) (coordWire outC)).toNat := by
    change (layerHasSQuery s).eval t _ = _
    rw [hqo]; exact layerHasSQuery_eval s p (coordWire outC)
  have hEoi_ev : (Query.reindex (layerHasEdgeQuery s)
      (add (mul (mod (div (positionQuery 3) twoNQuery) nQuery) nQuery)
           (mod (mod (positionQuery 3) twoNQuery) nQuery))).eval t pos =
      (layerHasEdge (paddedLayer p s) (coordWire outC) (coordWire inC)).toNat := by
    change (layerHasEdgeQuery s).eval t _ = _
    have harg : (add (mul (mod (div (positionQuery 3) twoNQuery) nQuery) nQuery)
        (mod (mod (positionQuery 3) twoNQuery) nQuery)).eval t pos =
        (coordWire outC).val * n + (coordWire inC).val := by
      change (mod (div (positionQuery 3) twoNQuery) nQuery).eval t pos * nQuery.eval t pos +
        (mod (mod (positionQuery 3) twoNQuery) nQuery).eval t pos = _
      rw [hqo, hqi, nQuery_eval]
    rw [harg]; exact layerHasEdgeQuery_eval s p (coordWire outC) (coordWire inC)
  have hEio_ev : (Query.reindex (layerHasEdgeQuery s)
      (add (mul (mod (mod (positionQuery 3) twoNQuery) nQuery) nQuery)
           (mod (div (positionQuery 3) twoNQuery) nQuery))).eval t pos =
      (layerHasEdge (paddedLayer p s) (coordWire inC) (coordWire outC)).toNat := by
    change (layerHasEdgeQuery s).eval t _ = _
    have harg : (add (mul (mod (mod (positionQuery 3) twoNQuery) nQuery) nQuery)
        (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos =
        (coordWire inC).val * n + (coordWire outC).val := by
      change (mod (mod (positionQuery 3) twoNQuery) nQuery).eval t pos * nQuery.eval t pos +
        (mod (div (positionQuery 3) twoNQuery) nQuery).eval t pos = _
      rw [hqo, hqi, nQuery_eval]
    rw [harg]; exact layerHasEdgeQuery_eval s p (coordWire inC) (coordWire outC)
  unfold oneLayerSympQuery
  rw [choose_eq_eval, hqo, hqi]
  unfold layerSympMat
  by_cases hq : coordWire outC = coordWire inC
  · have hq_val : (coordWire outC).val = (coordWire inC).val := congrArg Fin.val hq
    rw [ite_eq_left hq_val, ite_eq_left hq]
    rw [choose_eq_eval, hao, k, smallQuery_eval]
    cases coordAxis outC <;> cases hci : coordAxis inC
    · simp only [hci, Bool.toNat_false, ite_true, choose_eq_eval, hai, smallQuery_eval]
      change 1 - (Query.reindex (layerHasHQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos = _
      rw [hH_ev, hq]
      cases layerHasH (paddedLayer p s) (coordWire inC) <;> rfl
    · simp only [hci, Bool.toNat_false, Bool.toNat_true, ite_true, choose_eq_eval, hai, smallQuery_eval,
        Nat.one_ne_zero, ite_false]
      rw [ltQ, lessQuery_eval]
      change (decide ((k 0).eval t pos <
        (Query.reindex (layerHasHQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos +
        (Query.reindex (layerHasSQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos)).toNat = _
      rw [k, smallQuery_eval, hH_ev, hS_ev, hq]
      cases layerHasH (paddedLayer p s) (coordWire inC) <;>
        cases layerHasS (paddedLayer p s) (coordWire inC) <;> rfl
    · simp only [hci, Bool.toNat_true, Bool.toNat_false, Nat.one_ne_zero, ite_false,
        choose_eq_eval, hai, smallQuery_eval, ite_true]
      rw [hH_ev, hq]
    · simp only [hci, Bool.toNat_true, Nat.one_ne_zero, ite_false, choose_eq_eval, hai, smallQuery_eval]
      change 1 - (Query.reindex (layerHasHQuery s) (mod (div (positionQuery 3) twoNQuery) nQuery)).eval t pos = _
      rw [hH_ev, hq]
      cases layerHasH (paddedLayer p s) (coordWire inC) <;> rfl
  · have hq_val : (coordWire outC).val ≠ (coordWire inC).val := Fin.val_ne_of_ne hq
    rw [ite_eq_right hq_val, ite_eq_right hq]
    rw [choose_eq_eval, hao, k, smallQuery_eval]
    cases coordAxis outC <;> cases hci : coordAxis inC
    · simp only [hci, Bool.toNat_false, ite_true, choose_eq_eval, hai, smallQuery_eval]
      exact hEoi_ev
    · simp [hci, choose_eq_eval, hai, smallQuery_eval]
    · simp [hci, choose_eq_eval, hai, smallQuery_eval]
    · simp only [hci, Bool.toNat_true, Nat.one_ne_zero, ite_false, choose_eq_eval, hai, smallQuery_eval]
      exact hEio_ev

/-- Identity `2n × 2n` matrix query at `pos = outC * (2*n) + inC`. -/
@[no_expose] def idMatQuery : Query :=
  let p3 := positionQuery 3
  eqQ (div p3 twoNQuery) (mod p3 twoNQuery)

theorem idMatQuery_eval {n : ℕ} (p : Program (Fin n)) (outC inC : Fin (2 * n)) :
    idMatQuery.eval (Input.ofList (encode p).bits) (outC.val * (2 * n) + inC.val) =
      (idMat outC inC).toNat := by
  let t := Input.ofList (encode p).bits
  let pos := outC.val * (2 * n) + inC.val
  have h2n : 0 < 2 * n := Nat.pos_of_ne_zero fun hz => by have := outC.isLt; omega
  have hpos_fit : pos < (t.length + 2) ^ 3 :=
    (show pos < (2 * n) * (2 * n) by dsimp only [pos]; nlinarith [outC.isLt, inC.isLt]).trans
      (twoN_sq_lt_pow3 p)
  have hp3 : (positionQuery 3).eval t pos = pos := positionQuery_eval 3 t pos hpos_fit
  rw [idMatQuery, eqQ, eqQuery_eval]
  change (decide ((positionQuery 3).eval t pos / twoNQuery.eval t pos =
    (positionQuery 3).eval t pos % twoNQuery.eval t pos)).toNat = _
  rw [hp3, twoNQuery_eval]
  have hdiv : pos / (2 * n) = outC.val := by
    change (outC.val * (2 * n) + inC.val) / (2 * n) = outC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_div_left _ _ h2n,
      Nat.div_eq_of_lt inC.isLt, Nat.zero_add]
  have hmod : pos % (2 * n) = inC.val := by
    change (outC.val * (2 * n) + inC.val) % (2 * n) = inC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt inC.isLt]
  rw [hdiv, hmod, idMat]
  by_cases h : outC = inC
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

/-- `GF(2)` matrix multiplication of two `2n × 2n` Boolean matrix queries. -/
@[no_expose] def matMulMod2 (A B : Query) : Query :=
  mod (scanCount 3 twoNQuery fun req m =>
    let outC := div req twoNQuery
    let inC := mod req twoNQuery
    mul (Query.reindex A (add (mul outC twoNQuery) m))
        (Query.reindex B (add (mul m twoNQuery) inC))) (k 2)

theorem matMulMod2_eval (A B : Query) {n : ℕ} (p : Program (Fin n))
    (matA matB : Fin (2 * n) → Fin (2 * n) → Bool)
    (hA : ∀ o i : Fin (2 * n), A.eval (Input.ofList (encode p).bits) (o.val * (2 * n) + i.val) = (matA o i).toNat)
    (hB : ∀ o i : Fin (2 * n), B.eval (Input.ofList (encode p).bits) (o.val * (2 * n) + i.val) = (matB o i).toNat)
    (outC inC : Fin (2 * n)) :
    (matMulMod2 A B).eval (Input.ofList (encode p).bits) (outC.val * (2 * n) + inC.val) =
      (matMul matA matB outC inC).toNat := by
  classical
  let t := Input.ofList (encode p).bits
  let pos := outC.val * (2 * n) + inC.val
  have h2n : 0 < 2 * n := Nat.pos_of_ne_zero fun hz => by have := outC.isLt; omega
  have hpos_fit : pos < (t.length + 2) ^ 3 :=
    (show pos < (2 * n) * (2 * n) by dsimp only [pos]; nlinarith [outC.isLt, inC.isLt]).trans
      (twoN_sq_lt_pow3 p)
  have hdiv : pos / (2 * n) = outC.val := by
    change (outC.val * (2 * n) + inC.val) / (2 * n) = outC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_div_left _ _ h2n,
      Nat.div_eq_of_lt inC.isLt, Nat.zero_add]
  have hmod : pos % (2 * n) = inC.val := by
    change (outC.val * (2 * n) + inC.val) % (2 * n) = inC.val
    rw [Nat.mul_comm outC.val _, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt inC.isLt]
  let P (m : ℕ) : Prop := ∃ hm : m < 2 * n, (matA outC ⟨m, hm⟩ && matB ⟨m, hm⟩ inC) = true
  let test := fun req m =>
    mul (Query.reindex A (add (mul (div req twoNQuery) twoNQuery) m))
        (Query.reindex B (add (mul m twoNQuery) (mod req twoNQuery)))
  have hsc := scanCount_eval 3 twoNQuery test t pos (2 * n) hpos_fit (twoNQuery_eval p pos) P
    (fun m hm req mQ s _ hreq hmQ => by
      have ho : (div req twoNQuery).eval t s = outC.val := by
        change req.eval t s / twoNQuery.eval t s = _; rw [hreq, twoNQuery_eval, hdiv]
      have hi : (mod req twoNQuery).eval t s = inC.val := by
        change req.eval t s % twoNQuery.eval t s = _; rw [hreq, twoNQuery_eval, hmod]
      have haIdx : (add (mul (div req twoNQuery) twoNQuery) mQ).eval t s = outC.val * (2 * n) + m := by
        change (div req twoNQuery).eval t s * twoNQuery.eval t s + mQ.eval t s = _
        rw [ho, twoNQuery_eval, hmQ]
      have hbIdx : (add (mul mQ twoNQuery) (mod req twoNQuery)).eval t s = m * (2 * n) + inC.val := by
        change mQ.eval t s * twoNQuery.eval t s + (mod req twoNQuery).eval t s = _
        rw [hmQ, twoNQuery_eval, hi]
      change A.eval t ((add (mul (div req twoNQuery) twoNQuery) mQ).eval t s) *
        B.eval t ((add (mul mQ twoNQuery) (mod req twoNQuery)).eval t s) = _
      rw [haIdx, hbIdx, hA outC ⟨m, hm⟩, hB ⟨m, hm⟩ inC]
      cases h1 : matA outC ⟨m, hm⟩ <;> cases h2 : matB ⟨m, hm⟩ inC <;> simp [P, hm, h1, h2])
  change (scanCount 3 twoNQuery test).eval t pos % (k 2).eval t pos = _
  rw [hsc, k, smallQuery_eval]
  have hcard : ((Finset.range (2 * n)).filter P).card =
      ∑ m : Fin (2 * n), (matA outC m && matB m inC).toNat := by
    rw [Finset.card_eq_sum_ones, Finset.sum_fin_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < 2 * n := Finset.mem_range.mp hm
    cases h : matA outC ⟨m, hlt⟩ && matB ⟨m, hlt⟩ inC <;> simp [hlt, h]
  rw [hcard]
  unfold matMul boolDot
  rw [Nat.mod_two_of_bodd]

/-- Statically composed `sympMat p t s` query for fixed `t, s : ℕ`. -/
@[no_expose] def sympQuery (t : ℕ) : ℕ → Query
  | 0 => idMatQuery
  | s + 1 => if t ≤ s then matMulMod2 (oneLayerSympQuery s) (sympQuery t s) else idMatQuery

theorem sympQuery_eval (t s : ℕ) {n : ℕ} (p : Program (Fin n)) (outC inC : Fin (2 * n)) :
    (sympQuery t s).eval (Input.ofList (encode p).bits) (outC.val * (2 * n) + inC.val) =
      (sympMat p t s outC inC).toNat := by
  induction s generalizing outC inC with
  | zero => exact idMatQuery_eval p outC inC
  | succ s ih =>
    unfold sympQuery sympMat
    split_ifs with h
    · exact matMulMod2_eval _ _ p _ _ (oneLayerSympQuery_eval s p) ih outC inC
    · exact idMatQuery_eval p outC inC

/-! ## Mod-4 phase queries `progPhaseQuery` -/

/-- Layer phase contribution `layerPhase (paddedLayer p s) u^{(s)} v^{(s)}` at `cIn < 2*n`. -/
@[no_expose] def stageLayerPhaseQuery (t s : ℕ) : Query :=
  let cntH := scanCount 2 nQuery fun req q =>
    let uq := Query.reindex (sympQuery t s) (add (mul q twoNQuery) req)
    let vq := Query.reindex (sympQuery t s) (add (mul (add nQuery q) twoNQuery) req)
    mul (Query.reindex (layerHasHQuery s) q) (mul uq vq)
  let cntS := scanCount 2 nQuery fun req q =>
    let vq := Query.reindex (sympQuery t s) (add (mul (add nQuery q) twoNQuery) req)
    mul (Query.reindex (layerHasSQuery s) q) vq
  mod (add (mul (k 2) cntH) (mul (k 3) cntS)) (k 4)

theorem stageLayerPhaseQuery_eval (t s : ℕ) {n : ℕ} (p : Program (Fin n)) (cIn : Fin (2 * n)) :
    (stageLayerPhaseQuery t s).eval (Input.ofList (encode p).bits) cIn.val =
      layerPhase (paddedLayer p s)
        (uOfVec (fun out => sympMat p t s out cIn))
        (vOfVec (fun out => sympMat p t s out cIn)) := by
  classical
  let tap := Input.ofList (encode p).bits
  have hfit : cIn.val < (tap.length + 2) ^ 2 := cIn.isLt.trans (twoN_lt_pow2 p)
  let PH (q : ℕ) : Prop := ∃ hq : q < n,
    (layerHasH (paddedLayer p s) ⟨q, hq⟩ &&
      uOfVec (fun out => sympMat p t s out cIn) ⟨q, hq⟩ &&
      vOfVec (fun out => sympMat p t s out cIn) ⟨q, hq⟩) = true
  let PS (q : ℕ) : Prop := ∃ hq : q < n,
    (layerHasS (paddedLayer p s) ⟨q, hq⟩ &&
      vOfVec (fun out => sympMat p t s out cIn) ⟨q, hq⟩) = true
  let testH := fun req q =>
    mul (Query.reindex (layerHasHQuery s) q)
      (mul (Query.reindex (sympQuery t s) (add (mul q twoNQuery) req))
           (Query.reindex (sympQuery t s) (add (mul (add nQuery q) twoNQuery) req)))
  let testS := fun req q =>
    mul (Query.reindex (layerHasSQuery s) q)
      (Query.reindex (sympQuery t s) (add (mul (add nQuery q) twoNQuery) req))
  have hH := scanCount_eval 2 nQuery testH tap cIn.val n hfit (nQuery_eval p cIn.val) PH
    (fun q hq req qQ r _ hreq hqQ => by
      have huIdx : (add (mul qQ twoNQuery) req).eval tap r =
          (mkCoord false ⟨q, hq⟩).val * (2 * n) + cIn.val := by
        change qQ.eval tap r * twoNQuery.eval tap r + req.eval tap r = _
        rw [hqQ, twoNQuery_eval, hreq]; simp [mkCoord]
      have hvIdx : (add (mul (add nQuery qQ) twoNQuery) req).eval tap r =
          (mkCoord true ⟨q, hq⟩).val * (2 * n) + cIn.val := by
        change (nQuery.eval tap r + qQ.eval tap r) * twoNQuery.eval tap r + req.eval tap r = _
        rw [nQuery_eval, hqQ, twoNQuery_eval, hreq]; simp [mkCoord]
      change (layerHasHQuery s).eval tap (qQ.eval tap r) *
        ((sympQuery t s).eval tap ((add (mul qQ twoNQuery) req).eval tap r) *
         (sympQuery t s).eval tap ((add (mul (add nQuery qQ) twoNQuery) req).eval tap r)) = _
      rw [hqQ, huIdx, hvIdx, layerHasHQuery_eval s p ⟨q, hq⟩,
        sympQuery_eval t s p (mkCoord false ⟨q, hq⟩) cIn,
        sympQuery_eval t s p (mkCoord true ⟨q, hq⟩) cIn]
      cases h1 : layerHasH (paddedLayer p s) ⟨q, hq⟩ <;>
        cases h2 : sympMat p t s (mkCoord false ⟨q, hq⟩) cIn <;>
        cases h3 : sympMat p t s (mkCoord true ⟨q, hq⟩) cIn <;>
        simp [PH, hq, uOfVec, vOfVec, h1, h2, h3])
  have hS := scanCount_eval 2 nQuery testS tap cIn.val n hfit (nQuery_eval p cIn.val) PS
    (fun q hq req qQ r _ hreq hqQ => by
      have hvIdx : (add (mul (add nQuery qQ) twoNQuery) req).eval tap r =
          (mkCoord true ⟨q, hq⟩).val * (2 * n) + cIn.val := by
        change (nQuery.eval tap r + qQ.eval tap r) * twoNQuery.eval tap r + req.eval tap r = _
        rw [nQuery_eval, hqQ, twoNQuery_eval, hreq]; simp [mkCoord]
      change (layerHasSQuery s).eval tap (qQ.eval tap r) *
        (sympQuery t s).eval tap ((add (mul (add nQuery qQ) twoNQuery) req).eval tap r) = _
      rw [hqQ, hvIdx, layerHasSQuery_eval s p ⟨q, hq⟩,
        sympQuery_eval t s p (mkCoord true ⟨q, hq⟩) cIn]
      cases h1 : layerHasS (paddedLayer p s) ⟨q, hq⟩ <;>
        cases h2 : sympMat p t s (mkCoord true ⟨q, hq⟩) cIn <;>
        simp [PS, hq, vOfVec, h1, h2])
  have hcardH : ((Finset.range n).filter PH).card =
      ∑ q : Fin n, (layerHasH (paddedLayer p s) q &&
        uOfVec (fun out => sympMat p t s out cIn) q &&
        vOfVec (fun out => sympMat p t s out cIn) q).toNat := by
    rw [Finset.card_eq_sum_ones, Finset.sum_fin_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hlt := Finset.mem_range.mp hq
    cases h : layerHasH (paddedLayer p s) ⟨q, hlt⟩ &&
        uOfVec (fun out => sympMat p t s out cIn) ⟨q, hlt⟩ &&
        vOfVec (fun out => sympMat p t s out cIn) ⟨q, hlt⟩ <;> simp [hlt, h]
  have hcardS : ((Finset.range n).filter PS).card =
      ∑ q : Fin n, (layerHasS (paddedLayer p s) q &&
        vOfVec (fun out => sympMat p t s out cIn) q).toNat := by
    rw [Finset.card_eq_sum_ones, Finset.sum_fin_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hlt := Finset.mem_range.mp hq
    cases h : layerHasS (paddedLayer p s) ⟨q, hlt⟩ &&
        vOfVec (fun out => sympMat p t s out cIn) ⟨q, hlt⟩ <;> simp [hlt, h]
  change ((k 2).eval tap cIn.val * (scanCount 2 nQuery testH).eval tap cIn.val +
    (k 3).eval tap cIn.val * (scanCount 2 nQuery testS).eval tap cIn.val) %
    (k 4).eval tap cIn.val = _
  rw [k, smallQuery_eval, smallQuery_eval, smallQuery_eval, hH, hS, hcardH, hcardS]
  rfl

/-- Statically composed `progPhase p t s cIn` query. -/
@[no_expose] def progPhaseQuery (t : ℕ) : ℕ → Query
  | 0 => k 0
  | s + 1 => if t ≤ s then mod (add (progPhaseQuery t s) (stageLayerPhaseQuery t s)) (k 4) else k 0

theorem progPhaseQuery_eval (t s : ℕ) {n : ℕ} (p : Program (Fin n)) (cIn : Fin (2 * n)) :
    (progPhaseQuery t s).eval (Input.ofList (encode p).bits) cIn.val =
      progPhase p t s cIn := by
  induction s with
  | zero => simp [progPhaseQuery, progPhase, k, smallQuery_eval]
  | succ s ih =>
    unfold progPhaseQuery progPhase
    split_ifs with h
    · simp only [mod, add, k, Query.eval, Arith.eval, smallQuery_eval, ih,
        stageLayerPhaseQuery_eval t s p cIn]
    · simp [k, smallQuery_eval]

/-! ## Stage-dispatched frame queries for fixed `D` -/

/-- Static dispatch over `tQ ∈ {0, ..., D - 1}`. -/
@[no_expose] def dispatchStage (D : ℕ) (tQ : Query) (branch : ℕ → Query) : Query :=
  match D with
  | 0 => k 0
  | d + 1 => choose (eqQ tQ (k d)) (branch d) (dispatchStage d tQ branch)

theorem dispatchStage_eval (D : ℕ) (tQ : Query) (branch : ℕ → Query) (t : Input) (i : ℕ)
    (hlt : tQ.eval t i < D) :
    (dispatchStage D tQ branch).eval t i = (branch (tQ.eval t i)).eval t i := by
  induction D with
  | zero => omega
  | succ d ih =>
    unfold dispatchStage
    rw [choose_eq_eval, k, smallQuery_eval]
    by_cases he : tQ.eval t i = d
    · simp [he]
    · simp [he, ih (by omega)]

/-- Evaluates `(frameU D p k r).toNat` given queries `kQ` (`k < M`) and `rQ` (`r < n`). -/
@[no_expose] def frameUQuery (D : ℕ) (kQ rQ : Query) : Query :=
  let tQ := div kQ twoNQuery
  let cIn := mod kQ twoNQuery
  let idx := add (mul rQ twoNQuery) cIn
  dispatchStage D tQ fun t => Query.reindex (sympQuery t D) idx

/-- Evaluates `(frameV D p k r).toNat` given queries `kQ` (`k < M`) and `rQ` (`r < n`). -/
@[no_expose] def frameVQuery (D : ℕ) (kQ rQ : Query) : Query :=
  let tQ := div kQ twoNQuery
  let cIn := mod kQ twoNQuery
  let idx := add (mul (add nQuery rQ) twoNQuery) cIn
  dispatchStage D tQ fun t => Query.reindex (sympQuery t D) idx

/-- Evaluates `framePhase D p k` given query `kQ` (`k < M`). -/
@[no_expose] def framePhaseQuery (D : ℕ) (kQ : Query) : Query :=
  let tQ := div kQ twoNQuery
  let cIn := mod kQ twoNQuery
  dispatchStage D tQ fun t => Query.reindex (progPhaseQuery t D) cIn

theorem frameUQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (kQ rQ : Query) (pos : ℕ)
    (kk : Fin (bellWidth D n)) (r : Fin n)
    (hk : kQ.eval (Input.ofList (encode p).bits) pos = kk.val)
    (hr : rQ.eval (Input.ofList (encode p).bits) pos = r.val) :
    (frameUQuery D kQ rQ).eval (Input.ofList (encode p).bits) pos = (frameU D p kk r).toNat := by
  let tap := Input.ofList (encode p).bits
  have ht : (div kQ twoNQuery).eval tap pos = wireStage kk := by
    change kQ.eval tap pos / twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  have hc : (mod kQ twoNQuery).eval tap pos = (wireCoord kk).val := by
    change kQ.eval tap pos % twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  rw [frameUQuery, dispatchStage_eval D _ _ tap pos (ht ▸ wireStage_lt kk), ht]
  change (sympQuery (wireStage kk) D).eval tap
    (rQ.eval tap pos * twoNQuery.eval tap pos + (mod kQ twoNQuery).eval tap pos) = _
  rw [hr, twoNQuery_eval, hc]
  have hmk : (mkCoord false r).val = r.val := by simp [mkCoord]
  rw [← hmk, sympQuery_eval (wireStage kk) D p (mkCoord false r) (wireCoord kk)]
  rfl

theorem frameVQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (kQ rQ : Query) (pos : ℕ)
    (kk : Fin (bellWidth D n)) (r : Fin n)
    (hk : kQ.eval (Input.ofList (encode p).bits) pos = kk.val)
    (hr : rQ.eval (Input.ofList (encode p).bits) pos = r.val) :
    (frameVQuery D kQ rQ).eval (Input.ofList (encode p).bits) pos = (frameV D p kk r).toNat := by
  let tap := Input.ofList (encode p).bits
  have ht : (div kQ twoNQuery).eval tap pos = wireStage kk := by
    change kQ.eval tap pos / twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  have hc : (mod kQ twoNQuery).eval tap pos = (wireCoord kk).val := by
    change kQ.eval tap pos % twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  rw [frameVQuery, dispatchStage_eval D _ _ tap pos (ht ▸ wireStage_lt kk), ht]
  change (sympQuery (wireStage kk) D).eval tap
    ((nQuery.eval tap pos + rQ.eval tap pos) * twoNQuery.eval tap pos +
      (mod kQ twoNQuery).eval tap pos) = _
  rw [nQuery_eval, hr, twoNQuery_eval, hc]
  have hmk : (mkCoord true r).val = n + r.val := by simp [mkCoord]
  rw [← hmk, sympQuery_eval (wireStage kk) D p (mkCoord true r) (wireCoord kk)]
  rfl

theorem framePhaseQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (kQ : Query) (pos : ℕ)
    (kk : Fin (bellWidth D n))
    (hk : kQ.eval (Input.ofList (encode p).bits) pos = kk.val) :
    (framePhaseQuery D kQ).eval (Input.ofList (encode p).bits) pos = framePhase D p kk := by
  let tap := Input.ofList (encode p).bits
  have ht : (div kQ twoNQuery).eval tap pos = wireStage kk := by
    change kQ.eval tap pos / twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  have hc : (mod kQ twoNQuery).eval tap pos = (wireCoord kk).val := by
    change kQ.eval tap pos % twoNQuery.eval tap pos = _
    rw [hk, twoNQuery_eval]; rfl
  rw [framePhaseQuery, dispatchStage_eval D _ _ tap pos (ht ▸ wireStage_lt kk), ht]
  change (progPhaseQuery (wireStage kk) D).eval tap ((mod kQ twoNQuery).eval tap pos) = _
  rw [hc, progPhaseQuery_eval (wireStage kk) D p (wireCoord kk)]
  rfl

/-! ## Stage B (`GraphPhaseEmit`) and Stage C (`LinearExitEmit.emitWrite`) queries -/

@[no_expose] def graphCountQuery (D : ℕ) : Query := mul (bellWidthQuery D) (baseWidthQuery D)

theorem graphCountQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (graphCountQuery D).eval (Input.ofList (encode p).bits) i = bellWidth D n * baseWidth D n := by
  simp [graphCountQuery, mul, Query.eval, Arith.eval, bellWidthQuery_eval, baseWidthQuery_eval]

/-- Evaluates `(frameComm D p j ⟨r, hM⟩).toNat` at `idx = j * W + r < M * W`. -/
@[no_expose] def frameCommQuery (D : ℕ) : Query :=
  let deg := (graphCountQuery D).outputDegree
  mod (scanCount deg nQuery fun req q =>
    let jQ := div req (baseWidthQuery D)
    let rQ := mod req (baseWidthQuery D)
    mul (frameVQuery D rQ q) (frameUQuery D jQ q)) (k 2)

theorem frameCommQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n))
    (hW : 0 < baseWidth D n)
    (hM : idx.val % baseWidth D n < bellWidth D n) :
    (frameCommQuery D).eval (Input.ofList (encode p).bits) idx.val =
      (frameComm D p
        ⟨idx.val / baseWidth D n, (Nat.div_lt_iff_lt_mul hW).mpr idx.isLt⟩
        ⟨idx.val % baseWidth D n, hM⟩).toNat := by
  classical
  let tap := Input.ofList (encode p).bits
  let deg := (graphCountQuery D).outputDegree
  let jFin : Fin (bellWidth D n) := ⟨idx.val / baseWidth D n, (Nat.div_lt_iff_lt_mul hW).mpr idx.isLt⟩
  let rFin : Fin (bellWidth D n) := ⟨idx.val % baseWidth D n, hM⟩
  have hcount : (graphCountQuery D).eval tap 0 = bellWidth D n * baseWidth D n := by
    simp [graphCountQuery, mul, Query.eval, Arith.eval, bellWidthQuery_eval, baseWidthQuery_eval, tap]
  have hfit : idx.val < (tap.length + 2) ^ deg :=
    idx.isLt.trans (hcount ▸ (graphCountQuery D).eval_lt tap 0)
  let P (q : ℕ) : Prop := ∃ hq : q < n, (frameV D p rFin ⟨q, hq⟩ && frameU D p jFin ⟨q, hq⟩) = true
  let test := fun req q =>
    mul (frameVQuery D (mod req (baseWidthQuery D)) q)
        (frameUQuery D (div req (baseWidthQuery D)) q)
  have hsc := scanCount_eval deg nQuery test tap idx.val n hfit (nQuery_eval p idx.val) P
    (fun q hq req qQ s _ hreq hqQ => by
      have hj : (div req (baseWidthQuery D)).eval tap s = jFin.val := by
        change req.eval tap s / (baseWidthQuery D).eval tap s = _
        rw [hreq, baseWidthQuery_eval]
      have hr : (mod req (baseWidthQuery D)).eval tap s = rFin.val := by
        change req.eval tap s % (baseWidthQuery D).eval tap s = _
        rw [hreq, baseWidthQuery_eval]
      change (frameVQuery D (mod req (baseWidthQuery D)) qQ).eval tap s *
        (frameUQuery D (div req (baseWidthQuery D)) qQ).eval tap s = _
      rw [frameVQuery_eval D p _ _ s rFin ⟨q, hq⟩ hr hqQ,
        frameUQuery_eval D p _ _ s jFin ⟨q, hq⟩ hj hqQ]
      cases h1 : frameV D p rFin ⟨q, hq⟩ <;> cases h2 : frameU D p jFin ⟨q, hq⟩ <;> simp [P, hq, h1, h2])
  change (scanCount deg nQuery test).eval tap idx.val % (k 2).eval tap idx.val = _
  rw [hsc, k, smallQuery_eval]
  have hcard : ((Finset.range n).filter P).card =
      ∑ q : Fin n, (frameV D p rFin q && frameU D p jFin q).toNat := by
    rw [Finset.card_eq_sum_ones, Finset.sum_fin_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hlt := Finset.mem_range.mp hq
    cases h : frameV D p rFin ⟨q, hlt⟩ && frameU D p jFin ⟨q, hlt⟩ <;> simp [hlt, h]
  rw [hcard]
  unfold frameComm boolDot
  rw [Nat.mod_two_of_bodd]

@[no_expose] def graphActiveQuery (D : ℕ) : Query :=
  let pos := positionQuery (graphCountQuery D).outputDegree
  let jQ := div pos (baseWidthQuery D)
  let rQ := mod pos (baseWidthQuery D)
  let selfActive := ltQ (k 1) (mod (sub (k 4) (framePhaseQuery D jQ)) (k 4))
  let uActive := frameUQuery D jQ (sub rQ (bellWidthQuery D))
  choose (ltQ rQ jQ) (k 0)
    (choose (eqQ rQ jQ) selfActive
      (choose (ltQ rQ (bellWidthQuery D)) (frameCommQuery D) uActive))

@[no_expose] def graphUQuery (D : ℕ) : Query :=
  let pos := positionQuery (graphCountQuery D).outputDegree
  let jQ := div pos (baseWidthQuery D)
  choose (graphActiveQuery D) jQ (baseWidthQuery D)

@[no_expose] def graphVQuery (D : ℕ) : Query :=
  let pos := positionQuery (graphCountQuery D).outputDegree
  let rQ := mod pos (baseWidthQuery D)
  choose (graphActiveQuery D) rQ (baseWidthQuery D)

theorem graphActiveQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n)) :
    (graphActiveQuery D).eval (Input.ofList (encode p).bits) idx.val =
      (graphActive D p idx).toNat := by
  let tap := Input.ofList (encode p).bits
  change (graphActiveQuery D).eval tap idx.val = _
  have hW : 0 < baseWidth D n := by
    have hi := idx.isLt
    by_contra h
    have hz : baseWidth D n = 0 := by omega
    have h0 : bellWidth D n * baseWidth D n = 0 := by rw [hz, Nat.mul_zero]
    omega
  have hcount : (graphCountQuery D).eval tap 0 = bellWidth D n * baseWidth D n := by
    simp [graphCountQuery, mul, Query.eval, Arith.eval, bellWidthQuery_eval, baseWidthQuery_eval, tap]
  have hfit : idx.val < (tap.length + 2) ^ (graphCountQuery D).outputDegree :=
    idx.isLt.trans (hcount ▸ (graphCountQuery D).eval_lt tap 0)
  have hpos : (positionQuery (graphCountQuery D).outputDegree).eval tap idx.val = idx.val :=
    positionQuery_eval _ tap idx.val hfit
  let jFin : Fin (bellWidth D n) := ⟨idx.val / baseWidth D n, (Nat.div_lt_iff_lt_mul hW).mpr idx.isLt⟩
  let rFin : Fin (baseWidth D n) := ⟨idx.val % baseWidth D n, Nat.mod_lt _ hW⟩
  have hj : (div (positionQuery (graphCountQuery D).outputDegree) (baseWidthQuery D)).eval tap idx.val =
      idx.val / baseWidth D n := by
    change (positionQuery _).eval tap idx.val / (baseWidthQuery D).eval tap idx.val = _
    rw [hpos, baseWidthQuery_eval]
  have hr : (mod (positionQuery (graphCountQuery D).outputDegree) (baseWidthQuery D)).eval tap idx.val =
      idx.val % baseWidth D n := by
    change (positionQuery _).eval tap idx.val % (baseWidthQuery D).eval tap idx.val = _
    rw [hpos, baseWidthQuery_eval]
  unfold graphActiveQuery graphActive
  rw [choose_lt_eval, hr, hj]
  by_cases hlt : idx.val % baseWidth D n < idx.val / baseWidth D n
  · rw [ite_eq_left hlt, ite_eq_left hlt, k, smallQuery_eval]; rfl
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    rw [choose_eq_eval, hr, hj]
    by_cases heq : idx.val % baseWidth D n = idx.val / baseWidth D n
    · rw [ite_eq_left heq, ite_eq_left heq]
      rw [ltQ, lessQuery_eval]
      change (decide ((k 1).eval tap idx.val <
        ((k 4).eval tap idx.val -
          (framePhaseQuery D (div (positionQuery (graphCountQuery D).outputDegree)
            (baseWidthQuery D))).eval tap idx.val) %
        (k 4).eval tap idx.val)).toNat = _
      rw [k, smallQuery_eval, smallQuery_eval, framePhaseQuery_eval D p _ idx.val jFin hj]
      have hiff : (1 < (4 - framePhase D p jFin) % 4) ↔ (2 ≤ (4 - framePhase D p jFin) % 4) := by omega
      simp [hiff, jFin]
    · rw [ite_eq_right heq, ite_eq_right heq]
      rw [choose_lt_eval, hr, bellWidthQuery_eval]
      by_cases hM : idx.val % baseWidth D n < bellWidth D n
      · rw [ite_eq_left hM, dite_eq_left hM]
        exact frameCommQuery_eval D p idx hW hM
      · rw [ite_eq_right hM, dite_eq_right hM]
        let qFin : Fin n := ⟨idx.val % baseWidth D n - bellWidth D n, by
          have hrlt : idx.val % baseWidth D n < baseWidth D n := Nat.mod_lt _ hW
          have hbe := base_eq_bell_add D n
          omega⟩
        have hsub : (sub (mod (positionQuery (graphCountQuery D).outputDegree) (baseWidthQuery D))
            (bellWidthQuery D)).eval tap idx.val = qFin.val := by
          change (mod _ _).eval tap idx.val - (bellWidthQuery D).eval tap idx.val = _
          rw [hr, bellWidthQuery_eval]
        exact frameUQuery_eval D p _ _ idx.val jFin qFin hj hsub

theorem graphUV_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : Fin (bellWidth D n * baseWidth D n)) :
    (graphUQuery D).eval (Input.ofList (encode p).bits) idx.val = (graphU D p idx).val ∧
    (graphVQuery D).eval (Input.ofList (encode p).bits) idx.val = (graphV D p idx).val := by
  let tap := Input.ofList (encode p).bits
  have hW : 0 < baseWidth D n := by
    have hi := idx.isLt
    by_contra h
    have hz : baseWidth D n = 0 := by omega
    have h0 : bellWidth D n * baseWidth D n = 0 := by rw [hz, Nat.mul_zero]
    omega
  have hcount : (graphCountQuery D).eval tap 0 = bellWidth D n * baseWidth D n := by
    simp [graphCountQuery, mul, Query.eval, Arith.eval, bellWidthQuery_eval, baseWidthQuery_eval, tap]
  have hfit : idx.val < (tap.length + 2) ^ (graphCountQuery D).outputDegree :=
    idx.isLt.trans (hcount ▸ (graphCountQuery D).eval_lt tap 0)
  have hpos : (positionQuery (graphCountQuery D).outputDegree).eval tap idx.val = idx.val :=
    positionQuery_eval _ tap idx.val hfit
  have hj : (div (positionQuery (graphCountQuery D).outputDegree) (baseWidthQuery D)).eval tap idx.val =
      idx.val / baseWidth D n := by
    change (positionQuery _).eval tap idx.val / (baseWidthQuery D).eval tap idx.val = _
    rw [hpos, baseWidthQuery_eval]
  have hr : (mod (positionQuery (graphCountQuery D).outputDegree) (baseWidthQuery D)).eval tap idx.val =
      idx.val % baseWidth D n := by
    change (positionQuery _).eval tap idx.val % (baseWidthQuery D).eval tap idx.val = _
    rw [hpos, baseWidthQuery_eval]
  constructor
  · rw [graphUQuery, choose_eval_bool _ _ _ _ _ (graphActive D p idx) (graphActiveQuery_eval D p idx),
      hj, baseWidthQuery_eval]
    unfold graphU
    cases graphActive D p idx <;> rfl
  · rw [graphVQuery, choose_eval_bool _ _ _ _ _ (graphActive D p idx) (graphActiveQuery_eval D p idx),
      hr, baseWidthQuery_eval]
    unfold graphV
    cases graphActive D p idx <;> rfl

/-- Incidence matrix query for Stage C (`LinearExitEmit.emitWrite`). -/
@[no_expose] def linearMatQuery (D : ℕ) : Query :=
  let edgeCount := mul (bellWidthQuery D) (bellWidthQuery D)
  let pos := positionQuery edgeCount.outputDegree
  let kQ := div pos (bellWidthQuery D)
  let jQ := mod pos (bellWidthQuery D)
  choose (ltQ jQ nQuery) (frameVQuery D kQ jQ) (k 0)

theorem linearMatQuery_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (idx : LinearExitCircuit.Incidence (bellWidth D n)) :
    (linearMatQuery D).eval (Input.ofList (encode p).bits) idx.val =
      (linearMat D p idx).toNat := by
  let tap := Input.ofList (encode p).bits
  let M := bellWidth D n
  change (linearMatQuery D).eval tap idx.val = _
  have hM : 0 < M := by
    have hi := idx.isLt
    by_contra h
    have hz : M = 0 := by omega
    have h0 : bellWidth D n * bellWidth D n = 0 := by change M * M = 0; rw [hz, Nat.mul_zero]
    omega
  let edgeCount := mul (bellWidthQuery D) (bellWidthQuery D)
  have hcount : edgeCount.eval tap 0 = M * M := by
    simp [edgeCount, mul, Query.eval, Arith.eval, bellWidthQuery_eval, M, tap]
  have hfit : idx.val < (tap.length + 2) ^ edgeCount.outputDegree :=
    idx.isLt.trans (hcount ▸ edgeCount.eval_lt tap 0)
  have hpos : (positionQuery edgeCount.outputDegree).eval tap idx.val = idx.val :=
    positionQuery_eval _ tap idx.val hfit
  let pair := (finProdFinEquiv : Fin M × Fin M ≃ Fin (M * M)).symm idx
  have hpair_eq : pair.1.val * M + pair.2.val = idx.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply idx)
    change (finProdFinEquiv pair).val = idx.val at h
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    have hcomm : M * pair.1.val = pair.1.val * M := Nat.mul_comm M pair.1.val
    omega
  have hk_val : idx.val / M = pair.1.val := by
    rw [← hpair_eq, Nat.mul_comm pair.1.val M, Nat.add_comm, Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt pair.2.isLt, Nat.zero_add]
  have hj_val : idx.val % M = pair.2.val := by
    rw [← hpair_eq, Nat.mul_comm pair.1.val M, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt pair.2.isLt]
  have hk : (div (positionQuery edgeCount.outputDegree) (bellWidthQuery D)).eval tap idx.val = pair.1.val := by
    change (positionQuery _).eval tap idx.val / (bellWidthQuery D).eval tap idx.val = _
    rw [hpos, bellWidthQuery_eval]; exact hk_val
  have hj : (mod (positionQuery edgeCount.outputDegree) (bellWidthQuery D)).eval tap idx.val = pair.2.val := by
    change (positionQuery _).eval tap idx.val % (bellWidthQuery D).eval tap idx.val = _
    rw [hpos, bellWidthQuery_eval]; exact hj_val
  rw [linearMatQuery, choose_lt_eval, hj, nQuery_eval]
  unfold linearMat
  change _ = (if h : pair.2.val < n then frameV D p pair.1 ⟨pair.2.val, h⟩ else false).toNat
  by_cases hlt : pair.2.val < n
  · rw [ite_eq_left hlt, dite_eq_left hlt]
    exact frameVQuery_eval D p _ _ idx.val pair.1 ⟨pair.2.val, hlt⟩ hk hj
  · rw [ite_eq_right hlt, dite_eq_right hlt, k, smallQuery_eval]; rfl

end

end DepthReduction.Uniform.CliffordFixedQueries
