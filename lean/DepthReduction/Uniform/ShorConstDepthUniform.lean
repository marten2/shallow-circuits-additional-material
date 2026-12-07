module

public import DepthReduction.Uniform.ShorConstDepthSubtotal
public import DepthReduction.Uniform.ShorConstDepthRemainder

/-! # Stage 4: Constant-Depth Uniform Supplied-Squares Shor Modular Exponentiation (`ShorConstDepthUniform`)

Composes the three verified constant-depth uniform stages:
1. Stage 1 (`emitResidueBank`): `x ↦ (x, res)` computing all sorted odd CRT prime-power residues
   `selectedProduct src.factor x % q_i` in parallel (`depth ≤ H₀`).
2. Stage 2 (`emitCRTSubtotal`): `res ↦ (res, sub)` computing the `w = n + c`-bit CRT subtotal
   `< (s + 1) * N ≤ 2 ^ w` in constant depth (`depth ≤ H₀`).
3. Stage 3 (`emitBoundedRemainder`): `sub ↦ (sub, y ⊕ sub % N)` performing bounded remainder
   reduction modulo `N` directly into the `n`-bit output register (`depth ≤ H₀`).

Wrapped in compute-copy-uncompute (`Stage1 ; Stage2 ; Stage3 ; Stage2 ; Stage1`, raw depth
`≤ 5 * H₀ ≤ MainUniform.stepDepthCap`) and compressed by ONE `MainUniform.compileStep` to
`depth ≤ MainUniform.uniformDepthBound`, this yields the exact untouched target theorems from
`DepthReduction.Uniform.ShorUniform`:

* `emits_supplied_squares : ShorUniform.EmitsSuppliedSquares MainUniform.uniformDepthBound`
* `exists_emits_supplied_squares : ∃ D : ℕ, ShorUniform.EmitsSuppliedSquares D` -/

@[expose] public section

namespace DepthReduction.Uniform.ShorConstDepthUniform

open Circuit CircuitCode NativeBank
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ArithmeticUniform ShorConstDepth
open ShorUniform ShorCRTBankRank ShorManySum ShorRawCRTArm ShorSubtotalReconstruction
open ShorParityEmit (serialGen)
open Exact.ShorModExp
open Exact.ThresholdLayer (writeMove)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Logical Action & Named Stage-4 Transducer Constants -/

/-- Exact logical XOR action of modular exponentiation on `Fin (r + n)`:
preserves `x : Fin r` and XORs `modExpBits n N a x j` into `y[j]` (`j : Fin n`). -/
noncomputable def shorModExpWord (src : Source) (a : ℕ)
    (v : Fin (src.exponentWidth + src.residueWidth) → Bool) :
    Fin (src.exponentWidth + src.residueWidth) → Bool :=
  fun q =>
    let r := src.exponentWidth
    let n := src.residueWidth
    if h : r ≤ q.val then
      let xIn : Fin r → Bool := fun j => v ⟨j.val, by omega⟩
      xor (v q) (modExpBits n src.modulus.toNat a xIn ⟨q.val - r, by have := q.isLt; omega⟩)
    else v q

private def sh_sbQ : Query := mulQ srcArmsQ srcAddrWidthQ
private noncomputable def sh_W1_Q : Query := constQ (declaredCircuitWidth emitResidueBank)
private noncomputable def sh_W2_Q : Query := constQ (declaredCircuitWidth emitCRTSubtotal)
private noncomputable def sh_W3_Q : Query := constQ (declaredCircuitWidth emitBoundedRemainder)
private def sh_d1_Q : Query := addQ srcExpWidthQ sh_sbQ
private def sh_d2_Q : Query := addQ sh_sbQ srcSubtotalWidthQ
private def sh_d3_Q : Query := addQ srcSubtotalWidthQ srcResWidthQ
private noncomputable def sh_scr1_Q : Query := subQ sh_W1_Q sh_d1_Q
private noncomputable def sh_scr2_Q : Query := subQ sh_W2_Q sh_d2_Q
private noncomputable def sh_scr3_Q : Query := subQ sh_W3_Q sh_d3_Q
private def sh_dataW_Q : Query := addQ srcExpWidthQ srcResWidthQ
private def sh_resBase_Q : Query := sh_dataW_Q
private def sh_subBase_Q : Query := addQ sh_resBase_Q sh_sbQ
private def sh_scr1Base_Q : Query := addQ sh_subBase_Q srcSubtotalWidthQ
private noncomputable def sh_scr2Base_Q : Query := addQ sh_scr1Base_Q sh_scr1_Q
private noncomputable def sh_scr3Base_Q : Query := addQ sh_scr2Base_Q sh_scr2_Q
private noncomputable def sh_W_raw_Q : Query := addQ sh_scr3Base_Q sh_scr3_Q

private noncomputable def sh_port1 (j : Query) : Query :=
  chooseLtQ j srcExpWidthQ j
    (chooseLtQ j sh_d1_Q (addQ sh_resBase_Q (subQ j srcExpWidthQ))
      (chooseLtQ j sh_W1_Q (addQ sh_scr1Base_Q (subQ j sh_d1_Q)) (smallQuery 0)))

private noncomputable def sh_port2 (j : Query) : Query :=
  chooseLtQ j sh_sbQ (addQ sh_resBase_Q j)
    (chooseLtQ j sh_d2_Q (addQ sh_subBase_Q (subQ j sh_sbQ))
      (chooseLtQ j sh_W2_Q (addQ sh_scr2Base_Q (subQ j sh_d2_Q)) (smallQuery 0)))

private noncomputable def sh_port3 (j : Query) : Query :=
  chooseLtQ j srcSubtotalWidthQ (addQ sh_subBase_Q j)
    (chooseLtQ j sh_d3_Q (addQ srcExpWidthQ (subQ j srcSubtotalWidthQ))
      (chooseLtQ j sh_W3_Q (addQ sh_scr3Base_Q (subQ j sh_d3_Q)) (smallQuery 0)))

private noncomputable def sh_t1 : Transducer := routeCircuit emitResidueBank sh_W_raw_Q sh_port1
private noncomputable def sh_t2 : Transducer := routeCircuit emitCRTSubtotal sh_W_raw_Q sh_port2
private noncomputable def sh_t3 : Transducer := routeCircuit emitBoundedRemainder sh_W_raw_Q sh_port3

private noncomputable def sh_raw : Transducer :=
  serialGen sh_t1 <|
  serialGen sh_t2 <|
  serialGen sh_t3 <|
  serialGen sh_t2 sh_t1

/-- Constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width, strict-logspace
uniform supplied-squares Shor modular exponentiation transducer. -/
@[no_expose] noncomputable def emitShorModExp : Transducer :=
  MainUniform.compileStep.comp sh_raw

/-! ## Section 2: Exact Constant-Depth Circuit Semantics of `emitShorModExp` -/

private theorem read_width_lt_transducer_bound (m : Transducer) {t : Input} {w : ℕ}
    (q : Program (Fin w)) (h : CircuitCode.read (m.output t).toList = some ⟨w, q⟩) :
    w < (t.length + 2) ^ m.lengthQuery.outputDegree := by
  obtain ⟨clocks, hbytes, _⟩ := decodedWidthSource m t q h
  have hlen : (m.output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length :=
    congrArg Input.length hbytes
  have hw_lt : w < (⟨w, clocks⟩ : CircuitCode).bits.length := by
    simp only [CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  exact hw_lt.trans (hlen ▸ m.lengthQuery.eval_lt t 0)

theorem emitShorModExp_exact (src : Source) (a : ℕ) (valid : src.ValidFor a) :
    ∃ (W : ℕ) (fits : src.exponentWidth + src.residueWidth ≤ W) (q : Program (Fin W)),
      read (emitShorModExp.output src.tape).toList = some ⟨W, q⟩ ∧
      depth q ≤ MainUniform.uniformDepthBound ∧
      W < (src.tape.length + 2) ^ emitShorModExp.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (src.exponentWidth + src.residueWidth)),
        run q (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ shorModExpWord src a) := by
  let t := src.tape
  let r := src.exponentWidth
  let n := src.residueWidth
  let s := sourceArms src
  let b := addressWidth src
  let sb := s * b
  let w := subtotalWordWidth src
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by unfold Source.crtBound; omega)
  have hn_le_w : n ≤ w := by dsimp only [w, subtotalWordWidth]; omega
  -- Decode the 3 constant-depth stages
  obtain ⟨W1, fits1, p1_sub, h1_read, h1_dep, hdrop1a, h1_act⟩ := emitResidueBank_exact src
  obtain ⟨cl1, hbytes1, hdrop1b⟩ := decodedWidthSource emitResidueBank t p1_sub h1_read
  have hW1 : (declaredCircuitWidth emitResidueBank).eval t 0 = W1 :=
    declaredCircuitWidth_coded emitResidueBank t ⟨W1, cl1⟩ hbytes1 0
  obtain ⟨W2, fits2, p2_sub, h2_read, h2_dep, hdrop2a, h2_act⟩ := emitCRTSubtotal_exact src
  obtain ⟨cl2, hbytes2, hdrop2b⟩ := decodedWidthSource emitCRTSubtotal t p2_sub h2_read
  have hW2 : (declaredCircuitWidth emitCRTSubtotal).eval t 0 = W2 :=
    declaredCircuitWidth_coded emitCRTSubtotal t ⟨W2, cl2⟩ hbytes2 0
  obtain ⟨W3, fits3, p3_sub, h3_read, h3_dep, hdrop3a, h3_act⟩ := emitBoundedRemainder_exact src
  obtain ⟨cl3, hbytes3, hdrop3b⟩ := decodedWidthSource emitBoundedRemainder t p3_sub h3_read
  have hW3 : (declaredCircuitWidth emitBoundedRemainder).eval t 0 = W3 :=
    declaredCircuitWidth_coded emitBoundedRemainder t ⟨W3, cl3⟩ hbytes3 0
  clear hdrop1a hdrop1b hbytes1 cl1 hdrop2a hdrop2b hbytes2 cl2 hdrop3a hdrop3b hbytes3 cl3
  -- Wire layout constants
  let d1 := r + sb
  let d2 := sb + w
  let d3 := w + n
  let scr1 := W1 - d1
  let scr2 := W2 - d2
  let scr3 := W3 - d3
  let dataW := r + n
  let resBase := dataW
  let subBase := resBase + sb
  let scr1Base := subBase + w
  let scr2Base := scr1Base + scr1
  let scr3Base := scr2Base + scr2
  let W_raw := scr3Base + scr3
  change d1 ≤ W1 at fits1
  change d2 ≤ W2 at fits2
  change d3 ≤ W3 at fits3
  -- Incremental query eval lemmas for `sh_*`
  have hrQ (i : ℕ) : srcExpWidthQ.eval t i = r := srcExpWidthQ_eval src i
  have hnQ (i : ℕ) : srcResWidthQ.eval t i = n := srcResWidthQ_eval src i
  have hsQ (i : ℕ) : srcArmsQ.eval t i = s := srcArmsQ_eval src i
  have hbQ (i : ℕ) : srcAddrWidthQ.eval t i = b := srcAddrWidthQ_eval src i
  have hwQ (i : ℕ) : srcSubtotalWidthQ.eval t i = w := srcSubtotalWidthQ_eval src i
  have hsbQ (i : ℕ) : sh_sbQ.eval t i = sb := by rw [sh_sbQ, mulQ_eval, hsQ, hbQ]
  have hW1_Q (i : ℕ) : sh_W1_Q.eval t i = W1 := (constQ_eval _ t i).trans hW1
  have hW2_Q (i : ℕ) : sh_W2_Q.eval t i = W2 := (constQ_eval _ t i).trans hW2
  have hW3_Q (i : ℕ) : sh_W3_Q.eval t i = W3 := (constQ_eval _ t i).trans hW3
  have hd1_Q (i : ℕ) : sh_d1_Q.eval t i = d1 := by rw [sh_d1_Q, addQ_eval, hrQ, hsbQ]
  have hd2_Q (i : ℕ) : sh_d2_Q.eval t i = d2 := by rw [sh_d2_Q, addQ_eval, hsbQ, hwQ]
  have hd3_Q (i : ℕ) : sh_d3_Q.eval t i = d3 := by rw [sh_d3_Q, addQ_eval, hwQ, hnQ]
  have hscr1_Q (i : ℕ) : sh_scr1_Q.eval t i = scr1 := by rw [sh_scr1_Q, subQ_eval, hW1_Q, hd1_Q]
  have hscr2_Q (i : ℕ) : sh_scr2_Q.eval t i = scr2 := by rw [sh_scr2_Q, subQ_eval, hW2_Q, hd2_Q]
  have hscr3_Q (i : ℕ) : sh_scr3_Q.eval t i = scr3 := by rw [sh_scr3_Q, subQ_eval, hW3_Q, hd3_Q]
  have hresBase_Q (i : ℕ) : sh_resBase_Q.eval t i = resBase := by rw [sh_resBase_Q, sh_dataW_Q, addQ_eval, hrQ, hnQ]
  have hsubBase_Q (i : ℕ) : sh_subBase_Q.eval t i = subBase := by rw [sh_subBase_Q, addQ_eval, hresBase_Q, hsbQ]
  have hscr1Base_Q (i : ℕ) : sh_scr1Base_Q.eval t i = scr1Base := by rw [sh_scr1Base_Q, addQ_eval, hsubBase_Q, hwQ]
  have hscr2Base_Q (i : ℕ) : sh_scr2Base_Q.eval t i = scr2Base := by rw [sh_scr2Base_Q, addQ_eval, hscr1Base_Q, hscr1_Q]
  have hscr3Base_Q (i : ℕ) : sh_scr3Base_Q.eval t i = scr3Base := by rw [sh_scr3Base_Q, addQ_eval, hscr2Base_Q, hscr2_Q]
  have hW_eval (i : ℕ) : sh_W_raw_Q.eval t i = W_raw := by rw [sh_W_raw_Q, addQ_eval, hscr3Base_Q, hscr3_Q]
  -- Decode the 3 routed stages
  let addr1 (j : ℕ) : ℕ :=
    if j < r then j
    else if j < d1 then resBase + (j - r)
    else if j < W1 then scr1Base + (j - d1)
    else 0
  let e1 : Fin W1 ↪ Fin W_raw :=
    ⟨fun j => ⟨addr1 j.val, by dsimp only [addr1]; have := j.isLt; split_ifs <;> omega⟩, by
      intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [addr1] at hv
      have hx := x.isLt; have hy := y.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨ht1_read, hdropt1⟩ := routeCircuit_read_of_read emitResidueBank sh_W_raw_Q sh_port1 t
    addr1 p1_sub e1 h1_read hW_eval
    (fun jQ i => by
      simp only [sh_port1, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hrQ, hW1_Q, hd1_Q, hresBase_Q, hscr1Base_Q, addr1])
    (fun _ => rfl) (fun j => by dsimp only [addr1]; split_ifs <;> omega)
  clear hdropt1
  let addr2 (j : ℕ) : ℕ :=
    if j < sb then resBase + j
    else if j < d2 then subBase + (j - sb)
    else if j < W2 then scr2Base + (j - d2)
    else 0
  let e2 : Fin W2 ↪ Fin W_raw :=
    ⟨fun j => ⟨addr2 j.val, by dsimp only [addr2]; have := j.isLt; split_ifs <;> omega⟩, by
      intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [addr2] at hv
      have hx := x.isLt; have hy := y.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨ht2_read, hdropt2⟩ := routeCircuit_read_of_read emitCRTSubtotal sh_W_raw_Q sh_port2 t
    addr2 p2_sub e2 h2_read hW_eval
    (fun jQ i => by
      simp only [sh_port2, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hsbQ, hW2_Q, hd2_Q, hresBase_Q, hsubBase_Q, hscr2Base_Q, addr2])
    (fun _ => rfl) (fun j => by dsimp only [addr2]; split_ifs <;> omega)
  clear hdropt2
  let addr3 (j : ℕ) : ℕ :=
    if j < w then subBase + j
    else if j < d3 then r + (j - w)
    else if j < W3 then scr3Base + (j - d3)
    else 0
  let e3 : Fin W3 ↪ Fin W_raw :=
    ⟨fun j => ⟨addr3 j.val, by dsimp only [addr3]; have := j.isLt; split_ifs <;> omega⟩, by
      intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [addr3] at hv
      have hx := x.isLt; have hy := y.isLt; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨ht3_read, hdropt3⟩ := routeCircuit_read_of_read emitBoundedRemainder sh_W_raw_Q sh_port3 t
    addr3 p3_sub e3 h3_read hW_eval
    (fun jQ i => by
      simp only [sh_port3, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hrQ, hwQ, hW3_Q, hd3_Q, hsubBase_Q, hscr3Base_Q, addr3])
    (fun _ => rfl) (fun j => by dsimp only [addr3]; split_ifs <;> omega)
  clear hdropt3
  -- Assemble `pRaw`
  let p1 := p1_sub.map (Layer.rename e1)
  let p2 := p2_sub.map (Layer.rename e2)
  let p3 := p3_sub.map (Layer.rename e3)
  let pRaw := p1 ++ (p2 ++ (p3 ++ (p2 ++ p1)))
  have h1_read' : read (sh_t1.output t).toList = some ⟨W_raw, p1⟩ := by
    rw [show sh_t1 = routeCircuit emitResidueBank sh_W_raw_Q sh_port1 from rfl]; exact ht1_read
  have h2_read' : read (sh_t2.output t).toList = some ⟨W_raw, p2⟩ := by
    rw [show sh_t2 = routeCircuit emitCRTSubtotal sh_W_raw_Q sh_port2 from rfl]; exact ht2_read
  have h3_read' : read (sh_t3.output t).toList = some ⟨W_raw, p3⟩ := by
    rw [show sh_t3 = routeCircuit emitBoundedRemainder sh_W_raw_Q sh_port3 from rfl]; exact ht3_read
  have hRaw_read : read (sh_raw.output t).toList = some ⟨W_raw, pRaw⟩ := by
    dsimp only [sh_raw, pRaw]
    refine serialGen_read _ _ t W_raw _ _ h1_read' ?_
    refine serialGen_read _ _ t W_raw _ _ h2_read' ?_
    refine serialGen_read _ _ t W_raw _ _ h3_read' ?_
    exact serialGen_read _ _ t W_raw _ _ h2_read' h1_read'
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd : depth pRaw = 2 * depth p1_sub + 2 * depth p2_sub + depth p3_sub := by
      simp only [pRaw, p1, p2, p3, depth, List.length_append, List.length_map]; ring
    exact le_stepDepthCap_of_linear (h := MainUniform.uniformDepthBound) (by
      have a1 : 2 * depth p1_sub ≤ 2 * MainUniform.uniformDepthBound := Nat.mul_le_mul_left 2 h1_dep
      have a2 : 2 * depth p2_sub ≤ 2 * MainUniform.uniformDepthBound := Nat.mul_le_mul_left 2 h2_dep
      have a3 : depth pRaw ≤ 5 * MainUniform.uniformDepthBound := by
        rw [hd]; calc
          2 * depth p1_sub + 2 * depth p2_sub + depth p3_sub
            ≤ (2 * MainUniform.uniformDepthBound + 2 * MainUniform.uniformDepthBound) + MainUniform.uniformDepthBound :=
              Nat.add_le_add (Nat.add_le_add a1 a2) h3_dep
          _ = 5 * MainUniform.uniformDepthBound := by ring
      have a4 : 5 * MainUniform.uniformDepthBound ≤ 100 * MainUniform.uniformDepthBound + 500 :=
        (Nat.mul_le_mul_right _ (by decide)).trans (Nat.le_add_right _ 500)
      exact a3.trans a4) rfl
  clear h1_dep h2_dep h3_dep
  -- Compress with ONE `MainUniform.compileStep`
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hdropW, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  clear hRaw_dep hRaw_read hdropW
  have hq_read' : read (emitShorModExp.output t).toList = some ⟨W, q⟩ := by
    rw [emitShorModExp, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by clear hq_dep hq_read hq_read' hq_act; omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_bound emitShorModExp q hq_read', fun φ => ?_⟩
  clear hq_dep hq_read' hq_read
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw (φ ∘ shorModExpWord src a) by
    rw [hRaw_act, cleanPrefix_trans]
  clear hq_act fitsFin q W
    h1_read' h2_read' h3_read' ht1_read ht2_read ht3_read h1_read h2_read h3_read
  clear hscr1_Q hscr2_Q hscr3_Q hresBase_Q hsubBase_Q hscr1Base_Q hscr2Base_Q hscr3Base_Q hW_eval
  clear hrQ hnQ hsQ hbQ hwQ hsbQ hW1_Q hW2_Q hW3_Q hd1_Q hd2_Q hd3_Q
  -- Exact step involutions
  let f1 := placedInvolutive fits1 e1 (residueBankWord src)
  let f2 := placedInvolutive fits2 e2 (crtSubtotalWord src)
  let f3 := placedInvolutive fits3 e3 (boundedRemainderWord src)
  have hf1_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (resBase ≤ q.val ∧ q.val < subBase)) :
      f1 x q = x q := by
    by_cases hmem : ∃ i : Fin d1, e1 ⟨i.val, i.isLt.trans_le fits1⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < r
      · dsimp only [f1]; rw [placedInvolutive_at_data fits1 e1 _ x i]
        dsimp only [residueBankWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; dsimp only [Function.Embedding.coeFn_mk, e1, addr1]
        rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f1, placedInvolutive]; rw [dite_eq_right hmem]
  have hf2_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (subBase ≤ q.val ∧ q.val < scr1Base)) :
      f2 x q = x q := by
    by_cases hmem : ∃ i : Fin d2, e2 ⟨i.val, i.isLt.trans_le fits2⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < sb
      · dsimp only [f2]; rw [placedInvolutive_at_data fits2 e2 _ x i]
        dsimp only [crtSubtotalWord]; rw [dite_eq_right (by dsimp only [sb, s, b] at hi; omega)]
      · exfalso; apply hq; dsimp only [Function.Embedding.coeFn_mk, e2, addr2]
        rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f2, placedInvolutive]; rw [dite_eq_right hmem]
  have hf3_only_out (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (r ≤ q.val ∧ q.val < dataW)) :
      f3 x q = x q := by
    by_cases hmem : ∃ i : Fin d3, e3 ⟨i.val, i.isLt.trans_le fits3⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < w
      · dsimp only [f3]; rw [placedInvolutive_at_data fits3 e3 _ x i]
        dsimp only [boundedRemainderWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; dsimp only [Function.Embedding.coeFn_mk, e3, addr3]
        rw [ite_eq_right hi, ite_eq_left i.isLt]; omega
    · dsimp only [f3, placedInvolutive]; rw [dite_eq_right hmem]
  have hscr1_ge (j : Fin W1) (hj : d1 ≤ j.val) : scr1Base ≤ (e1 j).val := by
    dsimp only [Function.Embedding.coeFn_mk, e1, addr1]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left j.isLt]; omega
  have hscr2_ge (j : Fin W2) (hj : d2 ≤ j.val) : scr1Base ≤ (e2 j).val := by
    dsimp only [Function.Embedding.coeFn_mk, e2, addr2]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left j.isLt]; omega
  have hscr3_ge (j : Fin W3) (hj : d3 ≤ j.val) : scr1Base ≤ (e3 j).val := by
    dsimp only [Function.Embedding.coeFn_mk, e3, addr3]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left j.isLt]; omega
  -- Evaluate the 5-step sequence (kept right-associated to avoid WHNF unfolding)
  have hf1_def : f1 = placedInvolutive fits1 e1 (residueBankWord src) := rfl
  have hf2_def : f2 = placedInvolutive fits2 e2 (crtSubtotalWord src) := rfl
  have hf3_def : f3 = placedInvolutive fits3 e3 (boundedRemainderWord src) := rfl
  let gFwd := f1 ∘ f2
  let gRev := f2 ∘ f1
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3 ∘ gRev) := by
    have s1 : run p1 (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ f1 := by
      have h := placed_cleanPrefix_perm fits1 e1 p1_sub (residueBankWord src) h1_act (cleanPrefix fitsRaw φ) (by
        intro x ⟨j, hj, hxt⟩; have hge := hscr1_ge j hj
        have h0 := cleanPrefix_zero_of_step_fix fitsRaw φ id x (e1 j) (by omega) rfl hxt
        simpa only [Function.comp_apply, id_eq] using h0)
      rw [h, ← hf1_def]
    have s2 : run p2 (cleanPrefix fitsRaw φ ∘ f1) = cleanPrefix fitsRaw φ ∘ gFwd := by
      have h := placed_cleanPrefix_perm fits2 e2 p2_sub (crtSubtotalWord src) h2_act (cleanPrefix fitsRaw φ ∘ f1) (by
        intro x ⟨j, hj, hxt⟩; have hge := hscr2_ge j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ f1 x (e2 j) (by omega) (hf1_out _ _ (by omega)) hxt)
      rw [h, ← hf2_def]; simp only [gFwd, Function.comp_assoc]
    have s3 : run p3 (cleanPrefix fitsRaw φ ∘ gFwd) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3) := by
      have h := placed_cleanPrefix_perm fits3 e3 p3_sub (boundedRemainderWord src) h3_act (cleanPrefix fitsRaw φ ∘ gFwd) (by
        intro x ⟨j, hj, hxt⟩; have hge := hscr3_ge j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ gFwd x (e3 j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]; rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega)]) hxt)
      rw [h, ← hf3_def]; simp only [Function.comp_assoc]
    have s4 : run p2 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3 ∘ f2) := by
      have h := placed_cleanPrefix_perm fits2 e2 p2_sub (crtSubtotalWord src) h2_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3)) (by
        intro x ⟨j, hj, hxt⟩; have hge := hscr2_ge j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f3) x (e2 j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]; rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega), hf3_only_out _ _ (by omega)]) hxt)
      rw [h, ← hf2_def]; simp only [Function.comp_assoc]
    have s5 : run p1 (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3 ∘ f2)) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3 ∘ gRev) := by
      have h := placed_cleanPrefix_perm fits1 e1 p1_sub (residueBankWord src) h1_act (cleanPrefix fitsRaw φ ∘ (gFwd ∘ f3 ∘ f2)) (by
        intro x ⟨j, hj, hxt⟩; have hge := hscr1_ge j hj
        exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ f3 ∘ f2) x (e1 j) (by omega)
          (by dsimp only [gFwd, Function.comp_apply]; rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega), hf3_only_out _ _ (by omega), hf2_out _ _ (by omega)]) hxt)
      rw [h, ← hf1_def]; simp only [gRev, Function.comp_assoc]
    simp only [pRaw, run_append]; rw [s1, s2, s3, s4, s5]
  rw [hrun_all, ← Function.comp_assoc, ← Function.comp_assoc]
  -- Apply `conjugate_cleanPrefix`
  have hf1_inv : Function.Involutive f1 := placedInvolutive_involutive fits1 e1 (residueBankWord_involutive src)
  have hf2_inv : Function.Involutive f2 := placedInvolutive_involutive fits2 e2 (crtSubtotalWord_involutive src)
  have hInv (x : Fin W_raw → Bool) : gFwd (gRev x) = x := by
    dsimp only [gFwd, gRev, Function.comp_apply]; rw [hf2_inv, hf1_inv]
  have hgFwd_fix_out (x : Fin W_raw → Bool) (q : Fin W_raw) (h1 : r ≤ q.val) (h2 : q.val < dataW) :
      gFwd x q = x q := by
    dsimp only [gFwd, Function.comp_apply]; rw [hf1_out _ _ (by omega), hf2_out _ _ (by omega)]
  have hgFwd_indep_out : ∀ x₁ x₂ : Fin W_raw → Bool,
      (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → x₁ q = x₂ q) →
      ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → gFwd x₁ q = gFwd x₂ q := by
    have hi1 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (r ≤ q.val ∧ q.val < dataW) → f1 a q = f1 b q := by
      intro a b hab q hq; dsimp only [f1, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin d1 => a (e1 ⟨j.val, j.isLt.trans_le fits1⟩)) =
            (fun j : Fin d1 => b (e1 ⟨j.val, j.isLt.trans_le fits1⟩)) := by
          funext j; apply hab; dsimp only [Function.Embedding.coeFn_mk, e1, addr1]; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    have hi2 : ∀ a b : Fin W_raw → Bool, (∀ q, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q, ¬ (r ≤ q.val ∧ q.val < dataW) → f2 a q = f2 b q := by
      intro a b hab q hq; dsimp only [f2, placedInvolutive]; split_ifs with h
      · have : (fun j : Fin d2 => a (e2 ⟨j.val, j.isLt.trans_le fits2⟩)) =
            (fun j : Fin d2 => b (e2 ⟨j.val, j.isLt.trans_le fits2⟩)) := by
          funext j; apply hab; dsimp only [Function.Embedding.coeFn_mk, e2, addr2]; split_ifs <;> omega
        rw [this]
      · exact hab q hq
    intro x₁ x₂ h12 q hq
    dsimp only [gFwd, Function.comp_apply]
    have h2 := hi2 x₁ x₂ h12
    exact hi1 (f2 x₁) (f2 x₂) h2 q hq
  refine conjugate_cleanPrefix (inW := r) fitsRaw φ gFwd gRev f3 hInv
    hgFwd_fix_out hgFwd_indep_out hf3_only_out (shorModExpWord src a)
    (fun v i hi => by dsimp only [shorModExpWord]; rw [dite_eq_right (by omega)]) ?_
  -- Forward algebraic trace on clean scratch `x`!
  intro x hxc outIdx hout_ge
  let z1 := f1 x
  let z2 := f2 z1
  let xIn : Fin r → Bool := fun j => x ⟨j.val, by omega⟩
  -- Residue bank word produced by Stage 1
  let resWord : Fin sb → Bool := fun p =>
    let i : Fin s := ⟨p.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr p.isLt⟩
    (selectedProduct src.factor xIn % oddBankModulus src.crtBound (sortedPermutation src.crtBound i)).testBit (p.val % b)
  have hz1_res (p : Fin sb) : z1 ⟨resBase + p.val, by have := p.isLt; omega⟩ = resWord p := by
    have he : e1 ⟨r + p.val, by have := p.isLt; omega⟩ = ⟨resBase + p.val, by have := p.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e1, addr1]
      rw [ite_eq_right (by omega), ite_eq_left (by have := p.isLt; omega)]; omega
    dsimp only [z1, f1]; conv_lhs => rw [← he]
    rw [placedInvolutive_at_data fits1 e1 _ x ⟨r + p.val, by have := p.isLt; omega⟩]
    dsimp only [residueBankWord]; rw [dite_eq_left (by omega), he]
    rw [hxc _ (by dsimp only; omega), Bool.false_xor]
    have hsub : r + p.val - src.exponentWidth = p.val := by dsimp only [r]; omega
    have hx_arg : (fun j : Fin r => x (e1 ⟨j.val, by have := j.isLt; omega⟩)) = xIn := by
      funext j; apply congrArg x; apply Fin.ext
      dsimp only [Function.Embedding.coeFn_mk, e1, addr1]; rw [ite_eq_left j.isLt]
    rw [hx_arg]; dsimp only [resWord]; simp only [hsub]; rfl
  -- Subtotal word produced by Stage 2
  have hcrt := crtSubtotalVal_on_residues src a valid xIn
  have hsub_lt_bound : crtSubtotalVal src resWord < (s + 1) * src.modulus.toNat := hcrt.2.1
  have hsub_lt_2w : crtSubtotalVal src resWord < 2 ^ w := hcrt.2.2.1
  have hmod_eq_exp : (fun j : Fin n => (crtSubtotalVal src resWord % src.modulus.toNat).testBit j.val) =
      modExpBits n src.modulus.toNat a xIn := hcrt.2.2.2
  let subWord : Fin w → Bool := fun u => (crtSubtotalVal src resWord).testBit u.val
  have hsubWord_val : wordVal subWord = crtSubtotalVal src resWord := by
    dsimp only [subWord]; rw [wordVal_of_testBit, Nat.mod_eq_of_lt hsub_lt_2w]
  have hz2_sub (u : Fin w) : z2 ⟨subBase + u.val, by have := u.isLt; omega⟩ = subWord u := by
    have he : e2 ⟨sb + u.val, by have := u.isLt; omega⟩ = ⟨subBase + u.val, by have := u.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e2, addr2]
      rw [ite_eq_right (by omega), ite_eq_left (by have := u.isLt; omega)]; omega
    dsimp only [z2, f2]; conv_lhs => rw [← he]
    rw [placedInvolutive_at_data fits2 e2 _ z1 ⟨sb + u.val, by have := u.isLt; omega⟩]
    dsimp only [crtSubtotalWord]; rw [dite_eq_left (by dsimp only [sb, s, b]; omega), he]
    have h0 : z1 ⟨subBase + u.val, by have := u.isLt; omega⟩ = false := by
      dsimp only [z1]; rw [hf1_out _ _ (by dsimp only; omega)]; exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    have hres_arg : (fun p : Fin sb => z1 (e2 ⟨p.val, by have := p.isLt; omega⟩)) = resWord := by
      funext p
      have hep : e2 ⟨p.val, by have := p.isLt; omega⟩ = ⟨resBase + p.val, by have := p.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e2, addr2]; rw [ite_eq_left p.isLt]
      rw [hep, hz1_res p]
    rw [hres_arg, show sb + u.val - sb = u.val by omega]
  -- Output bit produced by Stage 3 at `outIdx` (`r ≤ outIdx.val < r + n`)
  let jOut : Fin n := ⟨outIdx.val - r, by have := outIdx.isLt; dsimp only [dataW] at *; omega⟩
  have he_out : e3 ⟨w + jOut.val, by have := jOut.isLt; omega⟩ = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e3, addr3]
    rw [ite_eq_right (by omega), ite_eq_left (by have := jOut.isLt; omega)]; dsimp only [jOut]; omega
  have hz2_eq : gRev x = z2 := rfl
  rw [hz2_eq]
  dsimp only [f3]; conv_lhs => rw [← he_out]
  rw [placedInvolutive_at_data fits3 e3 _ z2 ⟨w + jOut.val, by have := jOut.isLt; omega⟩]
  dsimp only [boundedRemainderWord]; rw [dite_eq_left (by omega), he_out]
  have hz2_out : z2 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ = x ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    dsimp only [z2, z1]; rw [hf2_out _ _ (by dsimp only; omega), hf1_out _ _ (by dsimp only; omega)]
  rw [hz2_out]
  have hfin_out : writePrefixLayout dataW W_raw fitsRaw (.inl outIdx) = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ :=
    Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw outIdx)
  dsimp only [shorModExpWord]; rw [dite_eq_left hout_ge]
  dsimp only [Function.comp_apply]; rw [hfin_out]
  have hxIn_eq : (fun j : Fin r => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) = xIn := by
    funext j; apply congrArg x; apply Fin.ext
    exact writePrefixLayout_left_val dataW W_raw fitsRaw ⟨j.val, by omega⟩
  rw [hxIn_eq]
  apply congrArg (xor _)
  have hsub_arg : (fun u : Fin w => z2 (e3 ⟨u.val, by have := u.isLt; omega⟩)) = subWord := by
    funext u
    have heu : e3 ⟨u.val, by have := u.isLt; omega⟩ = ⟨subBase + u.val, by have := u.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e3, addr3]; rw [ite_eq_left u.isLt]
    rw [heu, hz2_sub u]
  have hlow_arg : (fun u : Fin n => z2 (e3 ⟨u.val, by have := u.isLt; omega⟩)) =
      (fun u : Fin n => subWord ⟨u.val, by have := u.isLt; omega⟩) := by
    funext u
    have heu : e3 ⟨u.val, by have := u.isLt; omega⟩ = ⟨subBase + u.val, by have := u.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [Function.Embedding.coeFn_mk, e3, addr3]; rw [ite_eq_left (u.isLt.trans_le hn_le_w)]
    rw [heu, hz2_sub ⟨u.val, by have := u.isLt; omega⟩]
  rw [hsub_arg, hlow_arg, show w + jOut.val - w = jOut.val by omega]
  have hrem := boundedRemainder_on_bounded src a valid subWord (hsubWord_val ▸ hsub_lt_bound) jOut
  rw [hrem, hsubWord_val]
  exact congrFun hmod_eq_exp jOut

/-! ## Section 3: Bridge to Untouched `ShorUniform.EmitsSuppliedSquares` -/

private theorem gate_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (a : Gate A) :
    (a.rename f).rename g = a.rename (f.trans g) := by
  cases a <;> simp [Gate.rename, Finset.map_map]

private theorem layer_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (l : Layer A) :
    (l.rename f).rename g = l.rename (f.trans g) := by
  cases l with
  | mk gs _ =>
    simp [Layer.rename, List.map_map, Function.comp_def, gate_rename_comp]

private theorem gate_rename_id {A : Type} [DecidableEq A] (a : Gate A) :
    a.rename (Function.Embedding.refl A) = a := by
  cases a <;> simp [Gate.rename]

private theorem layer_rename_id {A : Type} [DecidableEq A] (l : Layer A) :
    l.rename (Function.Embedding.refl A) = l := by
  cases l with
  | mk gs _ =>
    simp [Layer.rename, show Gate.rename (Function.Embedding.refl A) = id from funext gate_rename_id]

private theorem program_rename_cancel {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (q : Program B) :
    (q.map (Layer.rename e.symm.toEmbedding)).map (Layer.rename e.toEmbedding) = q := by
  rw [List.map_map]
  have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl B := by
    ext x; exact e.apply_symm_apply x
  have hfn : Layer.rename e.toEmbedding ∘ Layer.rename e.symm.toEmbedding = id := by
    funext l; dsimp only [Function.comp_apply, id]
    rw [layer_rename_comp, hid, layer_rename_id]
  rw [hfn, List.map_id]

private theorem relabel_cancel_left {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x; apply congrArg ψ; funext j; exact congrArg x (e.symm_apply_apply j)

private theorem relabel_cleanInput_eq_cleanPrefix (r n work : ℕ)
    (ψ : Ket (Fin r ⊕ Fin n)) :
    let e : (Fin r ⊕ Fin n) ⊕ Fin work ≃ Fin (r + n + work) :=
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin work))).trans finSumFinEquiv
    relabel e (cleanInput ψ) =
      cleanPrefix (Nat.le_add_right (r + n) work) (relabel finSumFinEquiv ψ) := by
  intro e
  funext y
  dsimp only [relabel, cleanInput, cleanPrefix, Function.comp_apply]
  have hiff : (∀ a : Fin work, y (e (.inr a)) = false) ↔
      (∀ k : Fin ((r + n + work) - (r + n)), y (writePrefixLayout (r + n) (r + n + work) (Nat.le_add_right (r + n) work) (.inr k)) = false) := by
    rw [writePrefixClean_iff]
    constructor
    · intro h k hk
      let a : Fin work := ⟨k.val - (r + n), by omega⟩
      have hea : e (.inr a) = k := by
        apply Fin.ext
        dsimp only [e, Equiv.trans_apply, a]
        rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
        dsimp only; omega
      rw [← hea]; exact h a
    · intro h a
      apply h (e (.inr a))
      dsimp only [e, Equiv.trans_apply]
      rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
  by_cases hclean : ∀ a : Fin work, y (e (.inr a)) = false
  · rw [ite_eq_left hclean, ite_eq_left (hiff.mp hclean)]
    apply congrArg ψ; funext j
    apply congrArg y; apply Fin.ext
    dsimp only [e, Function.comp_apply, Equiv.trans_apply]
    rw [Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, writePrefixLayout_left_val]
    rfl
  · rw [ite_eq_right hclean, ite_eq_right (fun hc => hclean (hiff.mpr hc))]

private theorem relabel_writeMove_eq_shorModExpWord (src : Source) (a : ℕ)
    (ψ : Ket (Fin src.exponentWidth ⊕ Fin src.residueWidth)) :
    relabel finSumFinEquiv ψ ∘ shorModExpWord src a =
      relabel finSumFinEquiv (ψ ∘ writeMove (modExpBits src.residueWidth src.modulus.toNat a)) := by
  let r := src.exponentWidth
  let n := src.residueWidth
  funext v
  dsimp only [Function.comp_apply, relabel]
  apply congrArg ψ
  funext u
  cases u with
  | inl i =>
    dsimp only [Function.comp_apply, writeMove, Sum.elim_inl, shorModExpWord]
    have hlt : ¬ r ≤ (finSumFinEquiv (.inl i : Fin r ⊕ Fin n)).val := by
      rw [finSumFinEquiv_apply_left]; exact Nat.not_le_of_gt i.isLt
    rw [dite_eq_right hlt]
  | inr j =>
    dsimp only [Function.comp_apply, writeMove, Sum.elim_inr, shorModExpWord]
    have hge : r ≤ (finSumFinEquiv (.inr j : Fin r ⊕ Fin n)).val := by
      rw [finSumFinEquiv_apply_right]; exact Nat.le_add_right r j.val
    rw [dite_eq_left hge]
    apply congrArg (xor _)
    have hx : (fun k : Fin r => v ⟨k.val, by omega⟩) = (fun k : Fin r => v (finSumFinEquiv (.inl k))) := by
      funext k; apply congrArg v; apply Fin.ext; rw [finSumFinEquiv_apply_left]; rfl
    have hj : (⟨(finSumFinEquiv (.inr j : Fin r ⊕ Fin n)).val - r, by omega⟩ : Fin n) = j := by
      apply Fin.ext; dsimp only; rw [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
    rw [hx, hj]; rfl

/-- **Headline Theorem (Wave 4A — Phase 6B.3b)**:
There is a single strict-logspace transducer `emitShorModExp` that, for every valid supplied-squares
input source `src`, emits a native quantum circuit of constant depth `≤ MainUniform.uniformDepthBound`
and polynomial ancilla width computing modular exponentiation cleanly with phase 1. -/
theorem emits_supplied_squares :
    ShorUniform.EmitsSuppliedSquares MainUniform.uniformDepthBound := by
  let deg := emitShorModExp.lengthQuery.outputDegree
  refine ⟨emitShorModExp, 3 ^ deg, 2 * deg, fun src a valid => ?_⟩
  let r := src.exponentWidth
  let n := src.residueWidth
  obtain ⟨W, fits, q, hq_read, hq_dep, hW_lt, hq_act⟩ := emitShorModExp_exact src a valid
  obtain ⟨work, hW_eq⟩ : ∃ work, W = r + n + work := ⟨W - (r + n), (Nat.add_sub_of_le fits).symm⟩
  subst hW_eq
  let e : (Fin r ⊕ Fin n) ⊕ Fin work ≃ Fin (r + n + work) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin work))).trans finSumFinEquiv
  let p : Program ((Fin r ⊕ Fin n) ⊕ Fin work) := q.map (Layer.rename e.symm.toEmbedding)
  refine ⟨work, p, ?_, ?_, ?_, ?_⟩
  · -- `read (emitShorModExp.compute src.tape.toList) = some ⟨_, numbered⟩`
    dsimp only [p]
    rw [program_rename_cancel e q]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  · -- `depth p ≤ MainUniform.uniformDepthBound`
    simpa only [p, depth, List.length_map] using hq_dep
  · -- `work ≤ 3 ^ deg * (r + n + 4) ^ (2 * deg)`
    have ht_le : src.tape.length + 2 ≤ 3 * (r + n + 4) ^ 2 := by
      rw [src.tape_length]
      have hsq : (r + n + 4) ^ 2 = r * r + n * n + 2 * (r * n) + 8 * r + 8 * n + 16 := by ring
      dsimp only [r, n] at hsq ⊢
      omega
    have hpow_le : (src.tape.length + 2) ^ deg ≤ 3 ^ deg * (r + n + 4) ^ (2 * deg) := by
      calc
        (src.tape.length + 2) ^ deg ≤ (3 * (r + n + 4) ^ 2) ^ deg := Nat.pow_le_pow_left ht_le deg
        _ = 3 ^ deg * ((r + n + 4) ^ 2) ^ deg := Nat.mul_pow 3 _ deg
        _ = 3 ^ deg * (r + n + 4) ^ (2 * deg) := by rw [← pow_mul]
    have hwork_le : work ≤ r + n + work := Nat.le_add_left work (r + n)
    exact hwork_le.trans (hW_lt.le.trans hpow_le)
  · -- `Clean p (· ∘ writeMove (modExpBits n src.modulus.toNat a))` with phase 1
    refine ⟨1, norm_one, fun ψ => ?_⟩
    rw [one_smul]
    have hre : relabel e.symm (relabel e (cleanInput ψ)) = cleanInput ψ := relabel_cancel_left e _
    dsimp only [p]
    rw [← hre, rename_run]
    have hcle := relabel_cleanInput_eq_cleanPrefix r n work ψ
    dsimp only at hcle
    rw [hcle, hq_act (relabel finSumFinEquiv ψ), relabel_writeMove_eq_shorModExpWord src a ψ]
    have hcle2 := relabel_cleanInput_eq_cleanPrefix r n work
      (ψ ∘ writeMove (modExpBits n src.modulus.toNat a))
    dsimp only at hcle2
    rw [← hcle2, relabel_cancel_left]

/-- Existential form of `emits_supplied_squares`. -/
theorem exists_emits_supplied_squares :
    ∃ D : ℕ, ShorUniform.EmitsSuppliedSquares D :=
  ⟨MainUniform.uniformDepthBound, emits_supplied_squares⟩

theorem emitShorModExp_workspace :
    ∃ C, ∀ N, emitShorModExp.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, emitShorModExp.workspaceBits_le⟩

end DepthReduction.Uniform.ShorConstDepthUniform
