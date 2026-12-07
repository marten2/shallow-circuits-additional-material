module

public import DepthReduction.Uniform.CatalyticQFTUniformCRTQueries

/-! # Constant-Depth Parallel Small-Table Lookup (`emitParallelTableLookup`)

Implements a reusable strict-logspace, constant-depth (`≤ H₀`), polynomial-width
parallel table-lookup oracle:

Given `S` sites, each with an `inW`-bit input word `x_i` (`wordVal x_i < M ≤ 2 ^ inW`)
and an `outW`-bit output word `y_i`, and any strict-logspace `tableBitQ iQ vQ jQ` evaluating
to `(tbl i v j).toNat`, `emitParallelTableLookup` XORs `tbl i (wordVal x_i) j` into `y_i[j]`
for all `i < S, j < outW` simultaneously, uncomputing all scratch cleanly. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem serialGen_read_of_read (l r : Transducer) (t : Input) {w : ℕ} {p q : Program (Fin w)}
    (hl : read (l.output t).toList = some ⟨w, p⟩) (hr : read (r.output t).toList = some ⟨w, q⟩) :
    read ((serialGen l r).output t).toList = some ⟨w, p ++ q⟩ :=
  serialGen_read l r t w p q hl hr

theorem cleanPrefix_refl {n : ℕ} (ψ : Ket (Fin n)) :
    cleanPrefix (le_refl n) ψ = ψ := by
  funext x
  have empty (q : Fin (n - n)) : False := by have := q.isLt; omega
  have clear (q : Fin (n - n)) : (x ∘ writePrefixLayout n n (le_refl n)) (.inr q) = false :=
    (empty q).elim
  simp only [cleanPrefix, relabel, Circuit.cleanInput, clear]
  rw [ite_eq_left (fun _ => trivial)]
  rfl

theorem repProgram_run_eq_foldl {w W R : ℕ} (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b) (p : Program (Fin w))
    (ψ : Ket (Fin W)) :
    run (repProgram e hdisj p) ψ =
      (List.finRange R).foldl (fun acc s => run (p.map (Layer.rename (e s))) acc) ψ := by
  rw [run_repProgram_eq_seq]
  have hgen : ∀ (ss : List (Fin R)) (φ : Ket (Fin W)),
      run (ss.flatMap (fun s => p.map (Layer.rename (e s)))) φ =
        ss.foldl (fun acc s => run (p.map (Layer.rename (e s))) acc) φ := by
    intro ss
    induction ss with
    | nil => intro φ; simp [run]
    | cons s rest ih =>
      intro φ
      simp only [List.flatMap_cons, List.foldl_cons, run_append]
      exact ih _
  exact hgen (List.finRange R) ψ

/-- XOR bijection on `Fin (S * inW + S * outW)` performing `S` parallel table lookups
on `inW`-bit words against entries `v < M`. -/
def tableLookupWord (S inW M outW : ℕ) (tbl : Fin S → Fin M → Fin outW → Bool)
    (x : Fin (S * inW + S * outW) → Bool) : Fin (S * inW + S * outW) → Bool :=
  fun q =>
    if h : S * inW ≤ q.val then
      if hout : 0 < outW then
        let rel := q.val - S * inW
        let i : Fin S := ⟨rel / outW, (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)⟩
        let j : Fin outW := ⟨rel % outW, Nat.mod_lt rel hout⟩
        let xVal := wordVal (fun b : Fin inW => x ⟨i.val * inW + b.val, by
          have hm : (i.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)
        if hv : xVal < M then xor (x q) (tbl i ⟨xVal, hv⟩ j) else x q
      else x q
    else x q

theorem foldl_xor_unique {M : ℕ} (f : Fin M → Bool) (v0 : Fin M)
    (hzero : ∀ v : Fin M, v ≠ v0 → f v = false) :
    (List.finRange M).foldl (fun acc v => xor acc (f v)) false = f v0 := by
  have hgen : ∀ (vs : List (Fin M)) (init : Bool), vs.Nodup →
      vs.foldl (fun acc v => xor acc (f v)) init =
        if v0 ∈ vs then xor init (f v0) else init := by
    intro vs
    induction vs with
    | nil => intro init _; simp
    | cons a rest ih =>
      intro init hnd
      obtain ⟨ha_not, hnd_r⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih (xor init (f a)) hnd_r]
      by_cases hav : a = v0
      · subst hav
        have h1 : a ∈ a :: rest := List.mem_cons_self
        rw [ite_eq_right ha_not, ite_eq_left h1]
      · have hfa : f a = false := hzero a hav
        rw [hfa, Bool.xor_false]
        have hmem : v0 ∈ a :: rest ↔ v0 ∈ rest := by
          simp [List.mem_cons, Ne.symm hav]
        by_cases hr : v0 ∈ rest <;> simp [hmem, hr]
  rw [hgen (List.finRange M) false (List.nodup_finRange M),
    ite_eq_left (List.mem_finRange v0), Bool.false_xor]

theorem foldl_xor_all_false {M : ℕ} (f : Fin M → Bool) (hzero : ∀ v : Fin M, f v = false) :
    (List.finRange M).foldl (fun acc v => xor acc (f v)) false = false := by
  have hgen : ∀ (vs : List (Fin M)) (init : Bool),
      vs.foldl (fun acc v => xor acc (f v)) init = init := by
    intro vs
    induction vs with
    | nil => intro init; rfl
    | cons a rest ih => intro init; rw [List.foldl_cons, hzero a, Bool.xor_false, ih]
  exact hgen (List.finRange M) false

theorem wordVal_eq_iff_forall_testBit {inW v : ℕ} (hv : v < 2 ^ inW) (a : Fin inW → Bool) :
    (∀ b : Fin inW, a b = v.testBit b.val) ↔ wordVal a = v := by
  constructor
  · intro hall
    have h1 : wordVal a = ∑ b : Fin inW, 2 ^ b.val * (v.testBit b.val).toNat := by
      unfold wordVal
      apply Finset.sum_congr rfl
      intro b _
      rw [hall b, Nat.mul_comm]
    rw [h1]
    exact Exact.CatalyticQFT.maskBinary_weight inW v hv
  · intro heq b
    rw [← heq]
    exact (wordVal_testBit a b).symm

/-- Constant-depth (`≤ H₀`), strict-logspace parallel table-lookup circuit emitter on
`Fin (S * inW + S * outW)`. `tableBitQ iQ vQ jQ` must evaluate to `(tbl i v j).toNat`
whenever `i < S`, `v < M`, `j < outW`. -/
noncomputable def emitParallelTableLookup (SQ inWQ MQ outWQ : Query)
    (tableBitQ : Query → Query → Query → Query) : Transducer :=
  let S := constQ SQ
  let inW := constQ inWQ
  let M := constQ MQ
  let outW := constQ outWQ
  let Sin := mulQ S inW
  let Sout := mulQ S outW
  let dataW := addQ Sin Sout
  let SM := mulQ S M
  let xCopyLen := mulQ Sin M
  let eqCopyLen := mulQ SM outW
  let hitLen := mulQ Sout M
  let conjM := emitConjunction inW
  let conjScr := subQ (constQ (declaredCircuitWidth conjM)) (addQ inW (smallQuery 1))
  let M1 := addQ M (smallQuery 1)
  let parM := emitParityFanin M1 M (smallQuery 0) M
  let xCopyBase := dataW
  let eqBase := addQ xCopyBase xCopyLen
  let eqCopyBase := addQ eqBase SM
  let tblBase := addQ eqCopyBase eqCopyLen
  let hitBase := addQ tblBase eqCopyLen
  let conjScrBase := addQ hitBase hitLen
  let W := addQ conjScrBase (mulQ SM conjScr)
  -- Step 1: fan out each `x[k]` (`k < Sin`) to `M` copies at `xCopyBase + k * M + v`
  let xFan := emitRangeFanout W Sin id (fun k => addQ xCopyBase (mulQ k M)) (fun _ => M)
  -- Step 2: `emitMaskX` flips `xCopy[(i * inW + b) * M + v]` iff `!v.testBit b`,
  --         and sets `tbl[(i * M + v) * outW + j]` to `tableBitQ i v j`.
  let kM := clog2SuccQ M
  let boundM := mulQ (smallQuery 2) (addQ M (smallQuery 2))
  let maskAct (g : Query) : Query :=
    chooseLtQ g xCopyBase (smallQuery 0)
      (chooseLtQ g eqBase
        (let rel := subQ g xCopyBase
         let k := divQ rel M
         let v := modQ rel M
         let b := modQ k inW
         let vbit := chooseLtQ b kM (bitAtBoundedQ boundM v b) (smallQuery 0)
         chooseEqQ vbit (smallQuery 0) (smallQuery 1) (smallQuery 0))
        (chooseLtQ g tblBase (smallQuery 0)
          (chooseLtQ g hitBase
            (let rel := subQ g tblBase
             let iv := divQ rel outW
             let j := modQ rel outW
             let i := divQ iv M
             let v := modQ iv M
             tableBitQ i v j)
            (smallQuery 0))))
  let maskX := emitMaskX W maskAct
  -- Step 3: `SM` parallel conjunctions of arity `inW` into `eqBase + iv`
  let conjPort (iv r : Query) : Query :=
    let i := divQ iv M
    let v := modQ iv M
    chooseLtQ r inW
      (addQ xCopyBase (addQ (mulQ (addQ (mulQ i inW) r) M) v))
      (chooseEqQ r inW
        (addQ eqBase iv)
        (addQ conjScrBase (addQ (mulQ iv conjScr) (subQ r (addQ inW (smallQuery 1))))))
  let repConj := replicateCircuit SM conjM W conjPort
  -- Step 4: fan out each `eq[iv]` (`iv < SM`) to `outW` copies at `eqCopyBase + iv * outW + j`
  let eqFan := emitRangeFanout W SM (fun iv => addQ eqBase iv)
    (fun iv => addQ eqCopyBase (mulQ iv outW)) (fun _ => outW)
  -- Step 5: `SM * outW` parallel Toffolis: `eqCopy[p] && tbl[p] -> hit[(i * outW + j) * M + v]`
  let hitTgt (p : Query) : Query :=
    let iv := divQ p outW
    let j := modQ p outW
    let i := divQ iv M
    let v := modQ iv M
    addQ hitBase (addQ (mulQ (addQ (mulQ i outW) j) M) v)
  let toff := emitToffoliBank W eqCopyLen
    (fun p => addQ eqCopyBase p) (fun p => addQ tblBase p) hitTgt
  -- Step 6: `Sout` parallel parity fan-ins (3 clocks!): `hit[ij * M .. ij * M + M - 1]` -> `out[ij]`
  let parPort (ij r : Query) : Query :=
    chooseLtQ r M (addQ hitBase (addQ (mulQ ij M) r)) (addQ Sin ij)
  let repPar := replicateCircuit Sout parM W parPort
  let prep := serialGen xFan (serialGen maskX (serialGen repConj (serialGen eqFan toff)))
  let unprep := serialGen toff (serialGen eqFan (serialGen repConj (serialGen maskX xFan)))
  MainUniform.compileStep.comp (serialGen prep (serialGen repPar unprep))

theorem emitParallelTableLookup_exact (SQ inWQ MQ outWQ : Query)
    (tableBitQ : Query → Query → Query → Query) (t : Input)
    {S inW M outW : ℕ} (tbl : Fin S → Fin M → Fin outW → Bool)
    (hS : SQ.eval t 0 = S) (hinW : inWQ.eval t 0 = inW)
    (hM : MQ.eval t 0 = M) (houtW : outWQ.eval t 0 = outW)
    (hM_le : M ≤ 2 ^ inW)
    (htbl : ∀ (iQ vQ jQ : Query) (idx : ℕ) (i : Fin S) (v : Fin M) (j : Fin outW),
      iQ.eval t idx = i.val → vQ.eval t idx = v.val → jQ.eval t idx = j.val →
      (tableBitQ iQ vQ jQ).eval t idx = (tbl i v j).toNat) :
    ∃ (W : ℕ) (fits : S * inW + S * outW ≤ W) (p : Program (Fin W)),
      read ((emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (S * inW + S * outW)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ tableLookupWord S inW M outW tbl) := by
  let S_Q := constQ SQ
  let inW_Q := constQ inWQ
  let M_Q := constQ MQ
  let outW_Q := constQ outWQ
  have hS' : S_Q.eval t 0 = S := by rw [constQ_eval, hS]
  have hinW' : inW_Q.eval t 0 = inW := by rw [constQ_eval, hinW]
  have hM' : M_Q.eval t 0 = M := by rw [constQ_eval, hM]
  have houtW' : outW_Q.eval t 0 = outW := by rw [constQ_eval, houtW]
  obtain ⟨W_conj, fitsConj, pConj, hConj_read, hConj_dep, _, hConj_act⟩ :=
    emitConjunction_exact inW_Q t hinW'
  obtain ⟨clConj, hbytesConj, _⟩ := decodedWidthSource (emitConjunction inW_Q) t pConj hConj_read
  have hWconj : (declaredCircuitWidth (emitConjunction inW_Q)).eval t 0 = W_conj :=
    declaredCircuitWidth_coded _ t ⟨W_conj, clConj⟩ hbytesConj 0
  let M1_Q := addQ M_Q (smallQuery 1)
  let M1 := M + 1
  have hM1' : M1_Q.eval t 0 = M1 := by simp only [M1_Q, addQ_eval, smallQuery_eval, hM']; rfl
  obtain ⟨pPar, hPar_read, hPar_dep, _, hPar_act⟩ :=
    emitParityFanin_read M1_Q M_Q (smallQuery 0) M_Q t hM1' hM'
      (smallQuery_eval 0 t 0) hM' (Nat.lt_succ_self M) (by omega) (by omega)
  let Sin := S * inW
  let Sout := S * outW
  let dataW := Sin + Sout
  let SM := S * M
  let xCopyLen := Sin * M
  let eqCopyLen := SM * outW
  let hitLen := Sout * M
  let conjScr := W_conj - (inW + 1)
  let xCopyBase := dataW
  let eqBase := xCopyBase + xCopyLen
  let eqCopyBase := eqBase + SM
  let tblBase := eqCopyBase + eqCopyLen
  let hitBase := tblBase + eqCopyLen
  let conjScrBase := hitBase + hitLen
  let W_raw := conjScrBase + SM * conjScr
  have hhitLen_eq : hitLen = eqCopyLen := by dsimp [hitLen, eqCopyLen, Sout, SM]; ring
  let Sin_Q := mulQ S_Q inW_Q
  let Sout_Q := mulQ S_Q outW_Q
  let dataW_Q := addQ Sin_Q Sout_Q
  let SM_Q := mulQ S_Q M_Q
  let xCopyLen_Q := mulQ Sin_Q M_Q
  let eqCopyLen_Q := mulQ SM_Q outW_Q
  let hitLen_Q := mulQ Sout_Q M_Q
  let conjScr_Q := subQ (constQ (declaredCircuitWidth (emitConjunction inW_Q))) (addQ inW_Q (smallQuery 1))
  let eqBase_Q := addQ dataW_Q xCopyLen_Q
  let eqCopyBase_Q := addQ eqBase_Q SM_Q
  let tblBase_Q := addQ eqCopyBase_Q eqCopyLen_Q
  let hitBase_Q := addQ tblBase_Q eqCopyLen_Q
  let conjScrBase_Q := addQ hitBase_Q hitLen_Q
  let W_raw_Q := addQ conjScrBase_Q (mulQ SM_Q conjScr_Q)
  have hQ_S (i : ℕ) : S_Q.eval t i = S := by rw [constQ_eval, hS]
  have hQ_inW (i : ℕ) : inW_Q.eval t i = inW := by rw [constQ_eval, hinW]
  have hQ_M (i : ℕ) : M_Q.eval t i = M := by rw [constQ_eval, hM]
  have hQ_outW (i : ℕ) : outW_Q.eval t i = outW := by rw [constQ_eval, houtW]
  have hQ_Sin (i : ℕ) : Sin_Q.eval t i = Sin := by simp only [Sin_Q, mulQ_eval, hQ_S, hQ_inW]; rfl
  have hQ_Sout (i : ℕ) : Sout_Q.eval t i = Sout := by simp only [Sout_Q, mulQ_eval, hQ_S, hQ_outW]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = dataW := by simp only [dataW_Q, addQ_eval, hQ_Sin, hQ_Sout]; rfl
  have hQ_SM (i : ℕ) : SM_Q.eval t i = SM := by simp only [SM_Q, mulQ_eval, hQ_S, hQ_M]; rfl
  have hQ_xCopyLen (i : ℕ) : xCopyLen_Q.eval t i = xCopyLen := by simp only [xCopyLen_Q, mulQ_eval, hQ_Sin, hQ_M]; rfl
  have hQ_eqCopyLen (i : ℕ) : eqCopyLen_Q.eval t i = eqCopyLen := by simp only [eqCopyLen_Q, mulQ_eval, hQ_SM, hQ_outW]; rfl
  have hQ_hitLen (i : ℕ) : hitLen_Q.eval t i = hitLen := by simp only [hitLen_Q, mulQ_eval, hQ_Sout, hQ_M]; rfl
  have hQ_conjScr (i : ℕ) : conjScr_Q.eval t i = conjScr := by
    simp only [conjScr_Q, subQ_eval, addQ_eval, constQ_eval, smallQuery_eval, hWconj, hQ_inW]; rfl
  have hQ_eqBase (i : ℕ) : eqBase_Q.eval t i = eqBase := by simp only [eqBase_Q, addQ_eval, hQ_dataW, hQ_xCopyLen]; rfl
  have hQ_eqCopyBase (i : ℕ) : eqCopyBase_Q.eval t i = eqCopyBase := by simp only [eqCopyBase_Q, addQ_eval, hQ_eqBase, hQ_SM]; rfl
  have hQ_tblBase (i : ℕ) : tblBase_Q.eval t i = tblBase := by simp only [tblBase_Q, addQ_eval, hQ_eqCopyBase, hQ_eqCopyLen]; rfl
  have hQ_hitBase (i : ℕ) : hitBase_Q.eval t i = hitBase := by simp only [hitBase_Q, addQ_eval, hQ_tblBase, hQ_eqCopyLen]; rfl
  have hQ_conjScrBase (i : ℕ) : conjScrBase_Q.eval t i = conjScrBase := by simp only [conjScrBase_Q, addQ_eval, hQ_hitBase, hQ_hitLen]; rfl
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = W_raw := by
    simp only [W_raw_Q, addQ_eval, mulQ_eval, hQ_conjScrBase, hQ_SM, hQ_conjScr]; rfl
  -- Step 1: `xFan`
  have hxFan_lt (k : ℕ) (hk : k < Sin) : xCopyBase + k * M + M ≤ eqBase := by
    have hm : (k + 1) * M ≤ Sin * M := Nat.mul_le_mul_right M hk
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  obtain ⟨lXF, hXF_read, _, hXF_act⟩ := emitRangeFanout_read W_raw_Q Sin_Q id
    (fun k => addQ dataW_Q (mulQ k M_Q)) (fun _ => M_Q) t
    id (fun k => xCopyBase + k * M) (fun _ => M)
    (hQ_W 0) (hQ_Sin 0) (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hQ_dataW, hQ_M, xCopyBase])
    (fun _ i _ => hQ_M i)
    (fun k hk => by dsimp; omega) (fun k hk => by have := hxFan_lt k hk; omega) (fun _ _ => by dsimp; omega)
    (fun k1 k2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, fun q _ => by
      by_cases hlt : k1 < k2
      · have := Nat.mul_le_mul_right M (show k1 + 1 ≤ k2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right M (show k2 + 1 ≤ k1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
  -- Step 2: `maskX`
  let flipMask : Fin W_raw → Bool := fun q =>
    if h1 : xCopyBase ≤ q.val ∧ q.val < eqBase then
      have hM_pos : 0 < M := by by_contra h0; simp [eqBase, xCopyLen, show M = 0 by omega] at h1; omega
      have hinW_pos : 0 < inW := by by_contra h0; simp [eqBase, xCopyLen, Sin, show inW = 0 by omega] at h1; omega
      let rel := q.val - xCopyBase
      !((rel % M).testBit ((rel / M) % inW))
    else if h2 : tblBase ≤ q.val ∧ q.val < hitBase then
      have hout_pos : 0 < outW := by by_contra h0; simp [hitBase, eqCopyLen, show outW = 0 by omega] at h2; omega
      have hM_pos : 0 < M := by by_contra h0; simp [hitBase, eqCopyLen, SM, show M = 0 by omega] at h2; omega
      let rel := q.val - tblBase
      let iv := rel / outW
      let j : Fin outW := ⟨rel % outW, Nat.mod_lt _ hout_pos⟩
      have hiv : iv < SM := (Nat.div_lt_iff_lt_mul hout_pos).mpr (by dsimp [hitBase, eqCopyLen] at h2; omega)
      let i : Fin S := ⟨iv / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr hiv⟩
      let v : Fin M := ⟨iv % M, Nat.mod_lt _ hM_pos⟩
      tbl i v j
    else false
  let kM_Q := clog2SuccQ M_Q
  let boundM_Q := mulQ (smallQuery 2) (addQ M_Q (smallQuery 2))
  let maskActQ (g : Query) : Query :=
    chooseLtQ g dataW_Q (smallQuery 0)
      (chooseLtQ g eqBase_Q
        (let rel := subQ g dataW_Q
         let k := divQ rel M_Q
         let v := modQ rel M_Q
         let b := modQ k inW_Q
         let vbit := chooseLtQ b kM_Q (bitAtBoundedQ boundM_Q v b) (smallQuery 0)
         chooseEqQ vbit (smallQuery 0) (smallQuery 1) (smallQuery 0))
        (chooseLtQ g tblBase_Q (smallQuery 0)
          (chooseLtQ g hitBase_Q
            (let rel := subQ g tblBase_Q
             let iv := divQ rel outW_Q
             let j := modQ rel outW_Q
             let i := divQ iv M_Q
             let v := modQ iv M_Q
             tableBitQ i v j)
            (smallQuery 0))))
  obtain ⟨pMX, hMX_read, hMX_dep, _, hMX_act⟩ := emitMaskX_read W_raw_Q maskActQ t flipMask
    (hQ_W 0) (fun gQ idx hlt => by
      simp only [maskActQ, chooseLtQ_eval, chooseEqQ_eval, subQ_eval, divQ_eval, modQ_eval,
        smallQuery_eval, hQ_dataW, hQ_eqBase, hQ_tblBase, hQ_hitBase, hQ_M, hQ_inW,
        flipMask, xCopyBase]
      by_cases h1 : gQ.eval t idx < dataW
      · simp [h1, show ¬ (dataW ≤ gQ.eval t idx ∧ gQ.eval t idx < eqBase) by omega,
          show ¬ (tblBase ≤ gQ.eval t idx ∧ gQ.eval t idx < hitBase) by omega]
      · by_cases h2 : gQ.eval t idx < eqBase
        · have hr : dataW ≤ gQ.eval t idx ∧ gQ.eval t idx < eqBase := ⟨by omega, h2⟩
          have hM_pos : 0 < M := by by_contra h0; simp [eqBase, xCopyLen, show M = 0 by omega] at hr; omega
          simp only [h1, h2, hr, ↓reduceIte, and_self]
          have hkM_eval : kM_Q.eval t idx = Nat.clog 2 (M + 1) := by
            dsimp only [kM_Q]; rw [clog2SuccQ_eval, hQ_M]
          rw [hkM_eval]
          let v0 := (gQ.eval t idx - dataW) % M
          let b0 := (gQ.eval t idx - dataW) / M % inW
          have hv0_lt : v0 < M := Nat.mod_lt _ hM_pos
          by_cases hbk : b0 < Nat.clog 2 (M + 1)
          · have hpow_fit : 2 ^ b0 ≤ 2 * (M + 2) + 2 := by
              have h1' : 2 ^ b0 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.pow_le_pow_right (by decide) hbk.le
              have h2' : 2 ^ Nat.clog 2 (M + 1) ≤ 2 * (M + 1) := two_pow_clog_le_two_mul (by omega)
              omega
            have hbt := bitAtBoundedQ_eval boundM_Q
              (modQ (subQ gQ dataW_Q) M_Q) (modQ (divQ (subQ gQ dataW_Q) M_Q) inW_Q) t idx (by
                simp only [boundM_Q, mulQ_eval, addQ_eval, smallQuery_eval, modQ_eval, divQ_eval,
                  subQ_eval, hQ_M, hQ_dataW, hQ_inW]; exact hpow_fit)
            simp only [modQ_eval, divQ_eval, subQ_eval, hQ_dataW, hQ_M, hQ_inW] at hbt
            rw [ite_eq_left hbk, hbt]
            cases htb : v0.testBit b0 <;> simp
          · have hlt_pow : v0 < 2 ^ b0 := by
              have h1' : M + 1 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.le_pow_clog (by decide) _
              have h2' : 2 ^ Nat.clog 2 (M + 1) ≤ 2 ^ b0 := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have htb : v0.testBit b0 = false := Nat.testBit_lt_two_pow hlt_pow
            rw [ite_eq_right hbk, htb]; simp
        · by_cases h3 : gQ.eval t idx < tblBase
          · simp [h1, h2, h3, show ¬ (tblBase ≤ gQ.eval t idx ∧ gQ.eval t idx < hitBase) by omega]
          · by_cases h4 : gQ.eval t idx < hitBase
            · have hr : tblBase ≤ gQ.eval t idx ∧ gQ.eval t idx < hitBase := ⟨by omega, h4⟩
              have hout_pos : 0 < outW := by by_contra h0; simp [hitBase, eqCopyLen, show outW = 0 by omega] at hr; omega
              have hM_pos : 0 < M := by by_contra h0; simp [hitBase, eqCopyLen, SM, show M = 0 by omega] at hr; omega
              let rel := gQ.eval t idx - tblBase
              let iv := rel / outW
              have hiv : iv < SM := (Nat.div_lt_iff_lt_mul hout_pos).mpr (by dsimp [hitBase, eqCopyLen] at hr; omega)
              let i0 : Fin S := ⟨iv / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr hiv⟩
              let v0 : Fin M := ⟨iv % M, Nat.mod_lt _ hM_pos⟩
              let j0 : Fin outW := ⟨rel % outW, Nat.mod_lt _ hout_pos⟩
              simp only [h1, h2, h3, h4, show tblBase ≤ gQ.eval t idx by omega,
                and_false, and_true, ↓reduceIte, ↓reduceDIte]
              refine htbl _ _ _ idx i0 v0 j0 ?_ ?_ ?_
              · simp only [divQ_eval, subQ_eval, hQ_tblBase, hQ_outW, hQ_M]; rfl
              · simp only [modQ_eval, divQ_eval, subQ_eval, hQ_tblBase, hQ_outW, hQ_M]; rfl
              · simp only [modQ_eval, subQ_eval, hQ_tblBase, hQ_outW]; rfl
            · simp [h1, h2, h3, h4])
  -- Step 3: `repConj`
  let conjAddr (iv r : ℕ) : ℕ :=
    let i := iv / M; let v := iv % M
    if r < inW then xCopyBase + ((i * inW + r) * M + v)
    else if r = inW then eqBase + iv
    else conjScrBase + (iv * conjScr + (r - (inW + 1)))
  have hconj_lt (iv : Fin SM) (r : Fin W_conj) : conjAddr iv.val r.val < W_raw := by
    have hiv := iv.isLt; have hr := r.isLt
    have hM_pos : 0 < M := by by_contra h0; simp [SM, show M = 0 by omega] at hiv
    dsimp only [conjAddr]; split_ifs with h1 h2
    · have hi : iv.val / M < S := (Nat.div_lt_iff_lt_mul hM_pos).mpr hiv
      have hv : iv.val % M < M := Nat.mod_lt _ hM_pos
      have hk : iv.val / M * inW + r.val < Sin := by
        have hm : (iv.val / M + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
        rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [Sin]; omega
      have := hxFan_lt (iv.val / M * inW + r.val) hk; omega
    · omega
    · have hm : (iv.val + 1) * conjScr ≤ SM * conjScr := Nat.mul_le_mul_right conjScr hiv
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hconj_inj_all : ∀ (iv1 iv2 : Fin SM) (r1 r2 : Fin W_conj),
      conjAddr iv1.val r1.val = conjAddr iv2.val r2.val → iv1 = iv2 ∧ r1 = r2 := by
    intro iv1 iv2 r1 r2 heq
    have hiv1 := iv1.isLt; have hiv2 := iv2.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
    have hM_pos : 0 < M := by by_contra h0; simp [SM, show M = 0 by omega] at hiv1
    have hxc_bd (iv : Fin SM) (r : Fin W_conj) (hr : r.val < inW) :
        xCopyBase + ((iv.val / M * inW + r.val) * M + iv.val % M) < eqBase := by
      have hi : iv.val / M < S := (Nat.div_lt_iff_lt_mul hM_pos).mpr iv.isLt
      have hv : iv.val % M < M := Nat.mod_lt _ hM_pos
      have hk : iv.val / M * inW + r.val < Sin := by
        have hm : (iv.val / M + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
        rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [Sin]; omega
      have := hxFan_lt _ hk; omega
    dsimp only [conjAddr] at heq
    by_cases a1 : r1.val < inW
    · rw [ite_eq_left a1] at heq
      by_cases b1 : r2.val < inW
      · rw [ite_eq_left b1] at heq
        have hinW_pos : 0 < inW := Nat.lt_of_le_of_lt (Nat.zero_le _) a1
        have hsub : (iv1.val / M * inW + r1.val) * M + iv1.val % M =
            (iv2.val / M * inW + r2.val) * M + iv2.val % M := by omega
        have hv1 : iv1.val % M < M := Nat.mod_lt _ hM_pos
        have hv2 : iv2.val % M < M := Nat.mod_lt _ hM_pos
        have hdM := congrArg (· / M) hsub; have hmM := congrArg (· % M) hsub
        rw [Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hv1, Nat.add_zero,
            Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdM
        rw [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv1,
            Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2] at hmM
        have hdi := congrArg (· / inW) hdM; have hmi := congrArg (· % inW) hdM
        rw [Nat.mul_comm _ inW, Nat.mul_add_div hinW_pos, Nat.div_eq_of_lt a1, Nat.add_zero,
            Nat.mul_comm _ inW, Nat.mul_add_div hinW_pos, Nat.div_eq_of_lt b1, Nat.add_zero] at hdi
        rw [Nat.mul_comm _ inW, Nat.mul_add_mod, Nat.mod_eq_of_lt a1,
            Nat.mul_comm _ inW, Nat.mul_add_mod, Nat.mod_eq_of_lt b1] at hmi
        have h1 := Nat.div_add_mod' iv1.val M; have h2 := Nat.div_add_mod' iv2.val M
        exact ⟨Fin.ext (by rw [← h1, ← h2, hdi, hmM]), Fin.ext hmi⟩
      · rw [ite_eq_right b1] at heq
        split_ifs at heq <;> (have := hxc_bd iv1 r1 a1; omega)
    · rw [ite_eq_right a1] at heq
      by_cases b1 : r2.val < inW
      · rw [ite_eq_left b1] at heq
        split_ifs at heq <;> (have := hxc_bd iv2 r2 b1; omega)
      · rw [ite_eq_right b1] at heq
        split_ifs at heq
        · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · omega
        · omega
        · have hiv_eq : iv1.val = iv2.val := by
            by_contra hne
            by_cases hlt : iv1.val < iv2.val
            · have := Nat.mul_le_mul_right conjScr (show iv1.val + 1 ≤ iv2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have := Nat.mul_le_mul_right conjScr (show iv2.val + 1 ≤ iv1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [hiv_eq] at heq; exact ⟨Fin.ext hiv_eq, Fin.ext (by omega)⟩
  let eConj (iv : Fin SM) : Fin W_conj ↪ Fin W_raw :=
    ⟨fun r => ⟨conjAddr iv.val r.val, hconj_lt iv r⟩,
      fun a b h => (hconj_inj_all iv iv a b (congrArg Fin.val h)).2⟩
  have heConj_disj : ∀ iv1 iv2 : Fin SM, iv1 ≠ iv2 → ∀ a b, eConj iv1 a ≠ eConj iv2 b :=
    fun iv1 iv2 hne a b h => hne (hconj_inj_all iv1 iv2 a b (congrArg Fin.val h)).1
  let conjPortQ (iv r : Query) : Query :=
    let i := divQ iv M_Q; let v := modQ iv M_Q
    chooseLtQ r inW_Q
      (addQ dataW_Q (addQ (mulQ (addQ (mulQ i inW_Q) r) M_Q) v))
      (chooseEqQ r inW_Q (addQ eqBase_Q iv)
        (addQ conjScrBase_Q (addQ (mulQ iv conjScr_Q) (subQ r (addQ inW_Q (smallQuery 1))))))
  obtain ⟨hRepConj_read, _⟩ := replicateCircuit_read_of_read SM_Q (emitConjunction inW_Q) W_raw_Q
    conjPortQ t conjAddr pConj eConj heConj_disj hConj_read (hQ_SM 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [conjPortQ, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        divQ_eval, modQ_eval, smallQuery_eval, hQ_M, hQ_inW, hQ_dataW, hQ_eqBase,
        hQ_conjScrBase, hQ_conjScr, conjAddr, xCopyBase])
    (fun _ _ => rfl)
  -- Step 4: `eqFan`
  have heqFan_lt (iv : ℕ) (hiv : iv < SM) : eqCopyBase + iv * outW + outW ≤ tblBase := by
    have hm : (iv + 1) * outW ≤ SM * outW := Nat.mul_le_mul_right outW hiv
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  obtain ⟨lEF, hEF_read, _, hEF_act⟩ := emitRangeFanout_read W_raw_Q SM_Q
    (fun iv => addQ eqBase_Q iv) (fun iv => addQ eqCopyBase_Q (mulQ iv outW_Q)) (fun _ => outW_Q) t
    (fun iv => eqBase + iv) (fun iv => eqCopyBase + iv * outW) (fun _ => outW)
    (hQ_W 0) (hQ_SM 0)
    (fun gQ i _ => by simp only [addQ_eval, hQ_eqBase])
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hQ_eqCopyBase, hQ_outW])
    (fun _ i _ => hQ_outW i)
    (fun iv hiv => by omega) (fun iv hiv => by have := heqFan_lt iv hiv; omega) (fun _ _ => by omega)
    (fun u1 u2 h1 h2 hne => ⟨by omega, by omega, by omega, fun q _ => by
      by_cases hlt : u1 < u2
      · have := Nat.mul_le_mul_right outW (show u1 + 1 ≤ u2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right outW (show u2 + 1 ≤ u1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
  -- Step 5: `toff`
  let hitTgtFn (p : ℕ) : ℕ :=
    let iv := p / outW; let j := p % outW; let i := iv / M; let v := iv % M
    hitBase + ((i * outW + j) * M + v)
  have hhitTgt_lt (p : ℕ) (hp : p < eqCopyLen) : hitTgtFn p < conjScrBase := by
    have hout_pos : 0 < outW := by by_contra h0; simp [eqCopyLen, show outW = 0 by omega] at hp
    have hM_pos : 0 < M := by by_contra h0; simp [eqCopyLen, SM, show M = 0 by omega] at hp
    have hiv : p / outW < SM := (Nat.div_lt_iff_lt_mul hout_pos).mpr hp
    have hi : p / outW / M < S := (Nat.div_lt_iff_lt_mul hM_pos).mpr hiv
    have hj : p % outW < outW := Nat.mod_lt _ hout_pos
    have hv : p / outW % M < M := Nat.mod_lt _ hM_pos
    have hij : p / outW / M * outW + p % outW < Sout := by
      have hm : (p / outW / M + 1) * outW ≤ S * outW := Nat.mul_le_mul_right outW hi
      rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [Sout]; omega
    have hm2 : (p / outW / M * outW + p % outW + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M hij
    rw [Nat.add_mul, Nat.one_mul] at hm2
    dsimp [hitTgtFn, conjScrBase, hitLen]; omega
  have hhitTgt_inj (p1 p2 : ℕ) (hp1 : p1 < eqCopyLen) (hp2 : p2 < eqCopyLen)
      (heq : hitTgtFn p1 = hitTgtFn p2) : p1 = p2 := by
    have hout_pos : 0 < outW := by by_contra h0; simp [eqCopyLen, show outW = 0 by omega] at hp1
    have hM_pos : 0 < M := by by_contra h0; simp [eqCopyLen, SM, show M = 0 by omega] at hp1
    have hsub : (p1 / outW / M * outW + p1 % outW) * M + p1 / outW % M =
        (p2 / outW / M * outW + p2 % outW) * M + p2 / outW % M := by
      dsimp [hitTgtFn] at heq; omega
    have hv1 : p1 / outW % M < M := Nat.mod_lt _ hM_pos
    have hv2 : p2 / outW % M < M := Nat.mod_lt _ hM_pos
    have hj1 : p1 % outW < outW := Nat.mod_lt _ hout_pos
    have hj2 : p2 % outW < outW := Nat.mod_lt _ hout_pos
    have hdM := congrArg (· / M) hsub; have hmM := congrArg (· % M) hsub
    rw [Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hv1, Nat.add_zero,
        Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdM
    rw [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv1,
        Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2] at hmM
    have hdo := congrArg (· / outW) hdM; have hmo := congrArg (· % outW) hdM
    rw [Nat.mul_comm _ outW, Nat.mul_add_div hout_pos, Nat.div_eq_of_lt hj1, Nat.add_zero,
        Nat.mul_comm _ outW, Nat.mul_add_div hout_pos, Nat.div_eq_of_lt hj2, Nat.add_zero] at hdo
    rw [Nat.mul_comm _ outW, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1,
        Nat.mul_comm _ outW, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at hmo
    have hdiv1 := Nat.div_add_mod' (p1 / outW) M
    have hdiv2 := Nat.div_add_mod' (p2 / outW) M
    have hiv_eq : p1 / outW = p2 / outW := by rw [← hdiv1, ← hdiv2, hdo, hmM]
    have hp1_d := Nat.div_add_mod' p1 outW
    have hp2_d := Nat.div_add_mod' p2 outW
    rw [← hp1_d, ← hp2_d, hiv_eq, hmo]
  let hitTgtQ (p : Query) : Query :=
    let iv := divQ p outW_Q; let j := modQ p outW_Q; let i := divQ iv M_Q; let v := modQ iv M_Q
    addQ hitBase_Q (addQ (mulQ (addQ (mulQ i outW_Q) j) M_Q) v)
  obtain ⟨pToff, hToff_read, hToff_dep, _, hToff_act⟩ := emitToffoliBank_read W_raw_Q eqCopyLen_Q
    (fun p => addQ eqCopyBase_Q p) (fun p => addQ tblBase_Q p) hitTgtQ t
    (fun p => eqCopyBase + p) (fun p => tblBase + p) hitTgtFn
    (hQ_W 0) (hQ_eqCopyLen 0)
    (fun _ i _ => by simp only [addQ_eval, hQ_eqCopyBase])
    (fun _ i _ => by simp only [addQ_eval, hQ_tblBase])
    (fun _ i _ => by simp only [hitTgtQ, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, hQ_hitBase, hQ_outW, hQ_M, hitTgtFn])
    (fun p hp => by omega) (fun p hp => by omega) (fun p hp => by have := hhitTgt_lt p hp; omega)
    (fun p hp => ⟨by omega, by have := hhitTgt_lt p hp; dsimp [hitTgtFn]; omega, by have := hhitTgt_lt p hp; dsimp [hitTgtFn]; omega⟩)
    (fun p1 p2 h1 h2 hne x hx1 hx2 => by
      have ha1 := hhitTgt_lt p1 h1; have ha2 := hhitTgt_lt p2 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · omega
      · omega
      · dsimp [hitTgtFn] at h; omega
      · omega
      · omega
      · dsimp [hitTgtFn] at h; omega
      · dsimp [hitTgtFn] at h; omega
      · dsimp [hitTgtFn] at h; omega
      · exact hne (hhitTgt_inj p1 p2 h1 h2 h))
  -- Step 6: `repPar`
  let parAddr (ij r : ℕ) : ℕ := if r < M then hitBase + (ij * M + r) else Sin + ij
  have hpar_lt (ij : Fin Sout) (r : Fin M1) : parAddr ij.val r.val < W_raw := by
    dsimp [parAddr]; split_ifs with h1
    · have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · omega
  let ePar (ij : Fin Sout) : Fin M1 ↪ Fin W_raw :=
    ⟨fun r => ⟨parAddr ij.val r.val, hpar_lt ij r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp [parAddr] at h
      have ha := a.isLt; have hb := b.isLt
      have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
      rw [Nat.add_mul, Nat.one_mul] at hm
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have hePar_disj : ∀ ij1 ij2 : Fin Sout, ij1 ≠ ij2 → ∀ a b, ePar ij1 a ≠ ePar ij2 b := by
    intro ij1 ij2 hne a b hab
    have h := congrArg Fin.val hab; dsimp [ePar, parAddr] at h
    have hij_ne : ij1.val ≠ ij2.val := fun e => hne (Fin.ext e)
    have h1 := ij1.isLt; have h2 := ij2.isLt
    split_ifs at h
    · by_cases hlt : ij1.val < ij2.val
      · have := Nat.mul_le_mul_right M (show ij1.val + 1 ≤ ij2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right M (show ij2.val + 1 ≤ ij1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right M (show ij1.val + 1 ≤ Sout by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right M (show ij2.val + 1 ≤ Sout by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
  let parPortQ (ij r : Query) : Query :=
    chooseLtQ r M_Q (addQ hitBase_Q (addQ (mulQ ij M_Q) r)) (addQ Sin_Q ij)
  obtain ⟨hRepPar_read, _⟩ := replicateCircuit_read_of_read Sout_Q
    (emitParityFanin M1_Q M_Q (smallQuery 0) M_Q) W_raw_Q parPortQ t parAddr pPar ePar hePar_disj
    hPar_read (hQ_Sout 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by simp only [parPortQ, chooseLtQ_eval, addQ_eval, mulQ_eval, hQ_M, hQ_hitBase, hQ_Sin, parAddr])
    (fun _ _ => rfl)
  -- Compose raw circuit and compile via `MainUniform.compileStep`
  let pRepConj := repProgram eConj heConj_disj pConj
  let pRepPar := repProgram ePar hePar_disj pPar
  let pPrep := [lXF] ++ (pMX ++ (pRepConj ++ ([lEF] ++ pToff)))
  let pUnprep := pToff ++ ([lEF] ++ (pRepConj ++ (pMX ++ [lXF])))
  let pRaw := pPrep ++ (pRepPar ++ pUnprep)
  have hPrep_read : read ((serialGen (emitRangeFanout W_raw_Q Sin_Q id (fun k => addQ dataW_Q (mulQ k M_Q)) (fun _ => M_Q))
      (serialGen (emitMaskX W_raw_Q maskActQ)
        (serialGen (replicateCircuit SM_Q (emitConjunction inW_Q) W_raw_Q conjPortQ)
          (serialGen (emitRangeFanout W_raw_Q SM_Q (fun iv => addQ eqBase_Q iv)
              (fun iv => addQ eqCopyBase_Q (mulQ iv outW_Q)) (fun _ => outW_Q))
            (emitToffoliBank W_raw_Q eqCopyLen_Q (fun p => addQ eqCopyBase_Q p)
              (fun p => addQ tblBase_Q p) hitTgtQ))))).output t).toList = some ⟨W_raw, pPrep⟩ :=
    serialGen_read_of_read _ _ t hXF_read (serialGen_read_of_read _ _ t hMX_read
      (serialGen_read_of_read _ _ t hRepConj_read (serialGen_read_of_read _ _ t hEF_read hToff_read)))
  have hUnprep_read : read ((serialGen (emitToffoliBank W_raw_Q eqCopyLen_Q (fun p => addQ eqCopyBase_Q p)
      (fun p => addQ tblBase_Q p) hitTgtQ)
      (serialGen (emitRangeFanout W_raw_Q SM_Q (fun iv => addQ eqBase_Q iv)
          (fun iv => addQ eqCopyBase_Q (mulQ iv outW_Q)) (fun _ => outW_Q))
        (serialGen (replicateCircuit SM_Q (emitConjunction inW_Q) W_raw_Q conjPortQ)
          (serialGen (emitMaskX W_raw_Q maskActQ)
            (emitRangeFanout W_raw_Q Sin_Q id (fun k => addQ dataW_Q (mulQ k M_Q)) (fun _ => M_Q)))))).output t).toList =
      some ⟨W_raw, pUnprep⟩ :=
    serialGen_read_of_read _ _ t hToff_read (serialGen_read_of_read _ _ t hEF_read
      (serialGen_read_of_read _ _ t hRepConj_read (serialGen_read_of_read _ _ t hMX_read hXF_read)))
  have hRaw_read := serialGen_read_of_read _ _ t hPrep_read (serialGen_read_of_read _ _ t hRepPar_read hUnprep_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : depth pRepConj = depth pConj := repProgram_depth eConj heConj_disj pConj
    have d2 : depth pRepPar = depth pPar := repProgram_depth ePar hePar_disj pPar
    have hlen_raw : depth pRaw ≤ 2 * H₀ + 37 := by
      simp only [pRaw, pPrep, pUnprep, depth, List.length_append, List.length_cons, List.length_nil]
      change 1 + (pMX.length + (pRepConj.length + (1 + pToff.length))) +
        (pRepPar.length + (pToff.length + (1 + (pRepConj.length + (pMX.length + 1))))) ≤ 2 * H₀ + 37
      have a1 : pMX.length = 4 := hMX_dep
      have a2 : pToff.length = 11 := hToff_dep
      have a3 : pRepConj.length = depth pConj := d1
      have a4 : pRepPar.length = depth pPar := d2
      omega
    have hcap : 2 * H₀ + 37 ≤ MainUniform.stepDepthCap := by
      dsimp only [MainUniform.stepDepthCap, H₀]; omega
    exact hlen_raw.trans hcap
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitParallelTableLookup, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ tableLookupWord S inW M outW tbl) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define involutive maps for all 6 sub-stages
  let fXF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ k : Fin Sin, xCopyBase + k.val * M ≤ q.val ∧ q.val < xCopyBase + k.val * M + M then
      xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fMX := maskFlipWord flipMask
  let fConj (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : eqBase ≤ q.val ∧ q.val < eqCopyBase then
      let iv : Fin SM := ⟨q.val - eqBase, by dsimp [eqCopyBase] at h; omega⟩
      xor (y q) (decide (∀ b : Fin inW, y (eConj iv ⟨b.val, by have := b.isLt; omega⟩) = true))
    else y q
  let fEF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ iv : Fin SM, eqCopyBase + iv.val * outW ≤ q.val ∧ q.val < eqCopyBase + iv.val * outW + outW then
      xor (y q) (y ⟨eqBase + h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fToff (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ p : Fin eqCopyLen, hitTgtFn p.val = q.val then
      xor (y q) (y ⟨eqCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
        y ⟨tblBase + h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fPar (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : Sin ≤ q.val ∧ q.val < dataW then
      let ij : Fin Sout := ⟨q.val - Sin, by dsimp [dataW] at h; omega⟩
      xor (y q) ((List.finRange M).foldl (fun acc v => xor acc (y ⟨hitBase + (ij.val * M + v.val), by
        have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) false)
    else y q
  -- Frame / out-of-band lemmas
  have hfXF_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (xCopyBase ≤ q.val ∧ q.val < eqBase)) :
      fXF y q = y q := by
    have hno : ¬ ∃ k : Fin Sin, xCopyBase + k.val * M ≤ q.val ∧ q.val < xCopyBase + k.val * M + M := by
      rintro ⟨k, h1, h2⟩; have := hxFan_lt k.val k.isLt; omega
    exact dite_eq_right hno
  have hfMX_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq1 : ¬ (xCopyBase ≤ q.val ∧ q.val < eqBase)) (hq2 : ¬ (tblBase ≤ q.val ∧ q.val < hitBase)) :
      fMX y q = y q := by
    dsimp [fMX, maskFlipWord, flipMask]; rw [ite_eq_right hq1, dite_eq_right hq2, Bool.xor_false]
  have hfConj_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (eqBase ≤ q.val ∧ q.val < eqCopyBase)) :
      fConj y q = y q := dite_eq_right hq
  have hfEF_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (eqCopyBase ≤ q.val ∧ q.val < tblBase)) :
      fEF y q = y q := by
    have hno : ¬ ∃ iv : Fin SM, eqCopyBase + iv.val * outW ≤ q.val ∧ q.val < eqCopyBase + iv.val * outW + outW := by
      rintro ⟨iv, h1, h2⟩; have := heqFan_lt iv.val iv.isLt; omega
    exact dite_eq_right hno
  have hfToff_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (hitBase ≤ q.val ∧ q.val < conjScrBase)) :
      fToff y q = y q := by
    have hno : ¬ ∃ p : Fin eqCopyLen, hitTgtFn p.val = q.val := by
      rintro ⟨p, heq⟩; have hlt := hhitTgt_lt p.val p.isLt; rw [heq] at hlt; dsimp [hitTgtFn] at heq; omega
    exact dite_eq_right hno
  have hfPar_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) :
      fPar y q = y q := dite_eq_right hq
  have hfConj_in_range (iv : Fin SM) (b : Fin inW) :
      xCopyBase ≤ (eConj iv ⟨b.val, by have := b.isLt; omega⟩).val ∧
      (eConj iv ⟨b.val, by have := b.isLt; omega⟩).val < eqBase := by
    have hiv := iv.isLt; have hb := b.isLt
    have hM_pos : 0 < M := by by_contra h0; simp [SM, show M = 0 by omega] at hiv
    have hi : iv.val / M < S := (Nat.div_lt_iff_lt_mul hM_pos).mpr hiv
    have hv : iv.val % M < M := Nat.mod_lt _ hM_pos
    have hk : iv.val / M * inW + b.val < Sin := by
      have hm : (iv.val / M + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
      rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [Sin]; omega
    have := hxFan_lt _ hk
    dsimp [eConj, conjAddr]; rw [ite_eq_left hb]; omega
  -- Evaluate `run pRepConj` and `run pRepPar` via `repProgram_run_eq_foldl`
  have hrun_repConj (ξ : Ket (Fin W_raw))
      (hclean : ∀ y : Fin W_raw → Bool, (∃ iv : Fin SM, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv r) = true) → ξ y = 0) :
      run pRepConj ξ = ξ ∘ fConj := by
    rw [repProgram_run_eq_foldl eConj heConj_disj pConj ξ]
    have hrec : ∀ (ivs : List (Fin SM)) (_ : ivs.Nodup) (ζ : Ket (Fin W_raw)),
        (∀ y : Fin W_raw → Bool, (∃ iv ∈ ivs, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv r) = true) → ζ y = 0) →
        ivs.foldl (fun acc iv => run (pConj.map (Layer.rename (eConj iv))) acc) ζ =
          fun y => ζ (fun q =>
            if h : ∃ iv ∈ ivs, eqBase + iv.val = q.val then
              xor (y q) (decide (∀ b : Fin inW, y (eConj h.choose ⟨b.val, by have := b.isLt; omega⟩) = true))
            else y q) := by
      intro ivs
      induction ivs with
      | nil => intro _ ζ _; funext y; simp
      | cons iv rest ih =>
        intro hnd ζ hcl
        obtain ⟨hiv_not, hnd_r⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons]
        have hstep := placed_cleanPrefix_perm fitsConj (eConj iv) pConj (conjunctionWord inW) hConj_act ζ
          (fun y ⟨r, hr, hyt⟩ => hcl y ⟨iv, List.mem_cons_self, r, hr, hyt⟩)
        rw [hstep]
        have hcl_r : ∀ y : Fin W_raw → Bool,
            (∃ iv' ∈ rest, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv' r) = true) →
            (ζ ∘ placedInvolutive fitsConj (eConj iv) (conjunctionWord inW)) y = 0 := by
          intro y ⟨iv', hiv', r, hr, hyt⟩
          apply hcl _ ⟨iv', List.mem_cons_of_mem _ hiv', r, hr, ?_⟩
          have hnot : ¬ ∃ i : Fin (inW + 1), eConj iv ⟨i.val, by omega⟩ = eConj iv' r := by
            rintro ⟨i, hi⟩; exact heConj_disj iv iv' (fun h => hiv_not (h ▸ hiv')) _ _ hi
          dsimp only [placedInvolutive]; rw [dite_eq_right hnot, hyt]
        rw [ih hnd_r _ hcl_r]
        funext y; apply congrArg ζ; funext q
        let inner : Fin W_raw → Bool := fun q' =>
          if h : ∃ iv' ∈ rest, eqBase + iv'.val = q'.val then
            xor (y q') (decide (∀ b : Fin inW, y (eConj h.choose ⟨b.val, by have := b.isLt; omega⟩) = true))
          else y q'
        have hinner_in (b : Fin inW) : inner (eConj iv ⟨b.val, by have := b.isLt; omega⟩) =
            y (eConj iv ⟨b.val, by have := b.isLt; omega⟩) := by
          have hbd := hfConj_in_range iv b
          have hno : ¬ ∃ iv' ∈ rest, eqBase + iv'.val = (eConj iv ⟨b.val, by have := b.isLt; omega⟩).val := by
            rintro ⟨iv', _, heq⟩; omega
          exact dite_eq_right hno
        by_cases hqiv : eqBase + iv.val = q.val
        · have hmem : q = eConj iv ⟨inW, by omega⟩ := by
            apply Fin.ext; dsimp [eConj, conjAddr]; rw [ite_eq_right (Nat.lt_irrefl inW), ite_eq_left rfl]; omega
          have hno_r : ¬ ∃ iv' ∈ rest, eqBase + iv'.val = q.val := by
            rintro ⟨iv', hiv', heq⟩; exact hiv_not (Fin.ext (by omega : iv.val = iv'.val) ▸ hiv')
          have hex : ∃ iv' ∈ iv :: rest, eqBase + iv'.val = q.val := ⟨iv, List.mem_cons_self, hqiv⟩
          have hch : hex.choose = iv := Fin.ext (by have := hex.choose_spec.2; omega)
          rw [dite_eq_left hex, hch]
          conv_lhs => rw [hmem]
          rw [placedInvolutive_at_data fitsConj (eConj iv) _ inner ⟨inW, by omega⟩]
          dsimp only [conjunctionWord]; rw [ite_eq_left rfl]
          have hinner_q : inner (eConj iv ⟨inW, by omega⟩) = y q := by
            rw [← hmem]; exact dite_eq_right hno_r
          rw [hinner_q]; simp_rw [hinner_in]
        · have hout : placedInvolutive fitsConj (eConj iv) (conjunctionWord inW) inner q = inner q := by
            by_cases hmem : q ∈ Set.range (eConj iv)
            · obtain ⟨r, rfl⟩ := hmem
              by_cases hr : r.val = inW
              · exfalso; apply hqiv; dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_left hr]
              · by_cases hlt : r.val < inW + 1
                · rw [placedInvolutive_at_data fitsConj (eConj iv) _ inner ⟨r.val, by omega⟩]
                  dsimp [conjunctionWord]; rw [ite_eq_right hr]
                · rw [placedInvolutive_at_scratch fitsConj (eConj iv) _ inner r (by omega)]
            · have hnot : ¬ ∃ i : Fin (inW + 1), eConj iv ⟨i.val, by omega⟩ = q := by
                rintro ⟨i, hi⟩; exact hmem ⟨⟨i.val, by omega⟩, hi⟩
              dsimp only [placedInvolutive]; rw [dite_eq_right hnot]
          rw [hout]
          by_cases hrest_ex : ∃ iv' ∈ rest, eqBase + iv'.val = q.val
          · have hex : ∃ iv' ∈ iv :: rest, eqBase + iv'.val = q.val :=
              let ⟨iv', hiv', h⟩ := hrest_ex; ⟨iv', List.mem_cons_of_mem _ hiv', h⟩
            have hch : hex.choose = hrest_ex.choose :=
              Fin.ext (by have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2; omega)
            dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex, hch]
          · have hno : ¬ ∃ iv' ∈ iv :: rest, eqBase + iv'.val = q.val := by
              rintro ⟨iv', hiv', h⟩
              rcases List.mem_cons.mp hiv' with rfl | hiv'
              · exact hqiv h
              · exact hrest_ex ⟨iv', hiv', h⟩
            dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
    rw [hrec (List.finRange SM) (List.nodup_finRange SM) ξ
      (fun y ⟨iv, _, r, hr, hyt⟩ => hclean y ⟨iv, r, hr, hyt⟩)]
    funext y; apply congrArg ξ; funext q
    by_cases hq : eqBase ≤ q.val ∧ q.val < eqCopyBase
    · let iv0 : Fin SM := ⟨q.val - eqBase, by dsimp [eqCopyBase] at hq; omega⟩
      have hex : ∃ iv ∈ List.finRange SM, eqBase + iv.val = q.val := ⟨iv0, List.mem_finRange iv0, by dsimp [iv0]; omega⟩
      have hch : hex.choose = iv0 := Fin.ext (by have := hex.choose_spec.2; dsimp [iv0]; omega)
      dsimp only [fConj]; rw [dite_eq_left hex, dite_eq_left hq, hch]
    · have hno : ¬ ∃ iv ∈ List.finRange SM, eqBase + iv.val = q.val := by
        rintro ⟨iv, _, heq⟩; have := iv.isLt; omega
      dsimp only [fConj]; rw [dite_eq_right hno, dite_eq_right hq]
  have hrun_repPar (ξ : Ket (Fin W_raw)) : run pRepPar ξ = ξ ∘ fPar := by
    rw [repProgram_run_eq_foldl ePar hePar_disj pPar ξ]
    let fParLocal (x' : Fin M1 → Bool) : Fin M1 → Bool :=
      Function.update x' ⟨M, Nat.lt_succ_self M⟩
        (xor (x' ⟨M, Nat.lt_succ_self M⟩)
          ((List.finRange M).foldl (fun acc v => xor acc (x' ⟨0 + v.val, by have := v.isLt; omega⟩)) false))
    have hrec : ∀ (ijs : List (Fin Sout)) (_ : ijs.Nodup) (ζ : Ket (Fin W_raw)),
        ijs.foldl (fun acc ij => run (pPar.map (Layer.rename (ePar ij))) acc) ζ =
          fun y => ζ (fun q =>
            if h : ∃ ij ∈ ijs, Sin + ij.val = q.val then
              xor (y q) ((List.finRange M).foldl (fun acc v => xor acc (y ⟨hitBase + (h.choose.val * M + v.val), by
                have hm : (h.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M h.choose.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) false)
            else y q) := by
      intro ijs
      induction ijs with
      | nil => intro _ ζ; funext y; simp
      | cons ij rest ih =>
        intro hnd ζ
        obtain ⟨hij_not, hnd_r⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons]
        have hstep : run (pPar.map (Layer.rename (ePar ij))) ζ =
            ζ ∘ placedInvolutive (le_refl M1) (ePar ij) fParLocal :=
          placed_cleanPrefix_perm (le_refl M1) (ePar ij) pPar fParLocal (fun φ' => by
            rw [cleanPrefix_refl, cleanPrefix_refl]; exact hPar_act φ') ζ (fun _ ⟨j, hj, _⟩ => by omega)
        rw [hstep, ih hnd_r]
        funext y; apply congrArg ζ; funext q
        let inner : Fin W_raw → Bool := fun q' =>
          if h : ∃ ij' ∈ rest, Sin + ij'.val = q'.val then
            xor (y q') ((List.finRange M).foldl (fun acc v => xor acc (y ⟨hitBase + (h.choose.val * M + v.val), by
              have hm : (h.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M h.choose.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) false)
          else y q'
        have hinner_hit (v : Fin M) : inner (ePar ij ⟨0 + v.val, by have := v.isLt; omega⟩) =
            y ⟨hitBase + (ij.val * M + v.val), by
              have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ := by
          have he : ePar ij ⟨0 + v.val, by have := v.isLt; omega⟩ =
              ⟨hitBase + (ij.val * M + v.val), by
                have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ := by
            apply Fin.ext; dsimp [ePar, parAddr]; rw [ite_eq_left (by have := v.isLt; omega)]; omega
          rw [he]
          have hno : ¬ ∃ ij' ∈ rest, Sin + ij'.val = hitBase + (ij.val * M + v.val) := by
            rintro ⟨ij', _, heq⟩; have := ij'.isLt; omega
          exact dite_eq_right hno
        by_cases hqij : Sin + ij.val = q.val
        · have heq_q : q = ePar ij ⟨M, Nat.lt_succ_self M⟩ := by
            apply Fin.ext; dsimp [ePar, parAddr]; rw [ite_eq_right (Nat.lt_irrefl M)]; omega
          have hno_r : ¬ ∃ ij' ∈ rest, Sin + ij'.val = q.val := by
            rintro ⟨ij', hij', heq⟩; exact hij_not (Fin.ext (by omega : ij.val = ij'.val) ▸ hij')
          have hex : ∃ ij' ∈ ij :: rest, Sin + ij'.val = q.val := ⟨ij, List.mem_cons_self, hqij⟩
          have hch : hex.choose = ij := Fin.ext (by have := hex.choose_spec.2; omega)
          rw [heq_q, placedInvolutive_at_data (le_refl M1) (ePar ij) fParLocal inner ⟨M, Nat.lt_succ_self M⟩]
          dsimp only [fParLocal]; rw [Function.update_self, ← heq_q, show inner q = y q from dite_eq_right hno_r,
            dite_eq_left hex]
          have hch_v : hex.choose.val = ij.val := congrArg Fin.val hch
          apply congrArg (xor (y q))
          have hfun : (fun acc (v : Fin M) => xor acc (inner (ePar ij ⟨0 + v.val, by have := v.isLt; omega⟩))) =
              (fun acc (v : Fin M) => xor acc (y ⟨hitBase + (hex.choose.val * M + v.val), by
                have hm : (hex.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M hex.choose.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) := by
            funext acc v; rw [hinner_hit v]
            exact congrArg (xor acc) (congrArg y (Fin.ext (by dsimp; rw [hch_v])))
          rw [hfun]
        · have hout : placedInvolutive (le_refl M1) (ePar ij) fParLocal inner q = inner q := by
            by_cases hmem : q ∈ Set.range (ePar ij)
            · obtain ⟨r, rfl⟩ := hmem
              have hr_ne : r ≠ ⟨M, Nat.lt_succ_self M⟩ := by
                intro he; apply hqij; rw [he]; dsimp [ePar, parAddr]; rw [ite_eq_right (Nat.lt_irrefl M)]
              rw [placedInvolutive_at_data (le_refl M1) (ePar ij) fParLocal inner r]
              dsimp only [fParLocal]; rw [Function.update_of_ne hr_ne]
            · have hnot : ¬ ∃ i : Fin M1, ePar ij ⟨i.val, by omega⟩ = q := by
                rintro ⟨i, hi⟩; exact hmem ⟨i, hi⟩
              dsimp only [placedInvolutive]; rw [dite_eq_right hnot]
          rw [hout]
          by_cases hrest_ex : ∃ ij' ∈ rest, Sin + ij'.val = q.val
          · have hex : ∃ ij' ∈ ij :: rest, Sin + ij'.val = q.val :=
              let ⟨ij', hij', h⟩ := hrest_ex; ⟨ij', List.mem_cons_of_mem _ hij', h⟩
            have hch : hex.choose = hrest_ex.choose :=
              Fin.ext (by have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2; omega)
            have hch_v : hex.choose.val = hrest_ex.choose.val := congrArg Fin.val hch
            dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
            apply congrArg (xor (y q))
            have hfun : (fun acc (v : Fin M) => xor acc (y ⟨hitBase + (hrest_ex.choose.val * M + v.val), by
                  have hm : (hrest_ex.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M hrest_ex.choose.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) =
                (fun acc (v : Fin M) => xor acc (y ⟨hitBase + (hex.choose.val * M + v.val), by
                  have hm : (hex.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M hex.choose.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) := by
              funext acc v; exact congrArg (xor acc) (congrArg y (Fin.ext (by dsimp; rw [hch_v])))
            rw [hfun]
          · have hno : ¬ ∃ ij' ∈ ij :: rest, Sin + ij'.val = q.val := by
              rintro ⟨ij', hij', h⟩
              rcases List.mem_cons.mp hij' with rfl | hij'
              · exact hqij h
              · exact hrest_ex ⟨ij', hij', h⟩
            dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
    rw [hrec (List.finRange Sout) (List.nodup_finRange Sout) ξ]
    funext y; apply congrArg ξ; funext q
    by_cases hq : Sin ≤ q.val ∧ q.val < dataW
    · let ij0 : Fin Sout := ⟨q.val - Sin, by dsimp [dataW] at hq; omega⟩
      have hex : ∃ ij ∈ List.finRange Sout, Sin + ij.val = q.val := ⟨ij0, List.mem_finRange ij0, by dsimp [ij0]; omega⟩
      have hch_v : hex.choose.val = q.val - Sin := by have := hex.choose_spec.2; omega
      dsimp only [fPar]; rw [dite_eq_left hex, dite_eq_left hq]
      apply congrArg (xor (y q))
      have hfun : (fun acc (v : Fin M) => xor acc (y ⟨hitBase + (hex.choose.val * M + v.val), by
            have hm : (hex.choose.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M hex.choose.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) =
          (fun acc (v : Fin M) => xor acc (y ⟨hitBase + ((q.val - Sin) * M + v.val), by
            have hm : (q.val - Sin + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M (by dsimp [dataW] at hq; omega)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) := by
        funext acc v; exact congrArg (xor acc) (congrArg y (Fin.ext (by dsimp; rw [hch_v])))
      rw [hfun]
    · have hno : ¬ ∃ ij ∈ List.finRange Sout, Sin + ij.val = q.val := by
        rintro ⟨ij, _, heq⟩; have := ij.isLt; omega
      dsimp only [fPar]; rw [dite_eq_right hno, dite_eq_right hq]
  -- Chain `run pRaw (cleanPrefix fitsRaw φ)` step-by-step
  have hcl0 : ∀ y : Fin W_raw → Bool, (∃ iv : Fin SM, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv r) = true) →
      cleanPrefix fitsRaw φ y = 0 := by
    intro y ⟨iv, r, hr, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : conjScrBase ≤ (eConj iv r).val := by
      dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eConj iv r) (by omega); rw [hyt] at this; cases this)]
  have hsXF (ξ : Ket (Fin W_raw)) : run [lXF] ξ = ξ ∘ fXF := hXF_act ξ
  have hsMX (ξ : Ket (Fin W_raw)) : run pMX ξ = ξ ∘ fMX := hMX_act ξ
  have hsEF (ξ : Ket (Fin W_raw)) : run [lEF] ξ = ξ ∘ fEF := hEF_act ξ
  have hsToff (ξ : Ket (Fin W_raw)) : run pToff ξ = ξ ∘ fToff := hToff_act ξ
  have hrun_all :
      run pRaw (cleanPrefix fitsRaw φ) =
        (((((((((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fConj) ∘ fEF) ∘ fToff) ∘ fPar) ∘ fToff) ∘ fEF) ∘ fConj) ∘ fMX) ∘ fXF) := by
    simp only [pRaw, pPrep, pUnprep, run_append]
    rw [hsXF (cleanPrefix fitsRaw φ), hsMX (cleanPrefix fitsRaw φ ∘ fXF)]
    have hc1 : ∀ y : Fin W_raw → Bool, (∃ iv : Fin SM, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv r) = true) →
        ((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) y = 0 := by
      intro y ⟨iv, r, hr, hyt⟩
      have hge : conjScrBase ≤ (eConj iv r).val := by
        dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl0 _ ⟨iv, r, hr, ?_⟩
      rw [hfXF_out _ _ (by omega), hfMX_out _ _ (by omega) (by omega), hyt]
    rw [hrun_repConj _ hc1, hsEF (((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fConj),
      hsToff ((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fConj) ∘ fEF),
      hrun_repPar _, hsToff, hsEF]
    have hc2 : ∀ y : Fin W_raw → Bool, (∃ iv : Fin SM, ∃ r : Fin W_conj, inW + 1 ≤ r.val ∧ y (eConj iv r) = true) →
        (((((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fConj) ∘ fEF) ∘ fToff) ∘ fPar) ∘ fToff ∘ fEF) y = 0 := by
      intro y ⟨iv, r, hr, hyt⟩
      have hge : conjScrBase ≤ (eConj iv r).val := by
        dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl0 _ ⟨iv, r, hr, ?_⟩
      dsimp only [Function.comp_apply]
      rw [hfXF_out _ _ (by omega), hfMX_out _ _ (by omega) (by omega), hfConj_out _ _ (by omega),
        hfEF_out _ _ (by omega), hfToff_out _ _ (by omega), hfPar_out _ _ (by omega),
        hfToff_out _ _ (by omega), hfEF_out _ _ (by omega), hyt]
    rw [hrun_repConj _ (by simpa only [Function.comp_assoc] using hc2), hsMX, hsXF]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fXF x
  let y2 := fMX y1
  let y3 := fConj y2
  let y4 := fEF y3
  let y5 := fToff y4
  let y6 := fPar y5
  let y7 := fToff y6
  let y8 := fEF y7
  let y9 := fConj y8
  let y10 := fMX y9
  let y11 := fXF y10
  -- Clean uncomputation of `y7..y11` outside `[Sin, dataW)`!
  have hy6_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y6 q = y5 q := hfPar_out y5 q hq
  have hy7_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y7 q = y4 q := by
    by_cases h : ∃ p : Fin eqCopyLen, hitTgtFn p.val = q.val
    · have h7 : y7 q = xor (y6 q) (y6 ⟨eqCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
          y6 ⟨tblBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      have h5 : y5 q = xor (y4 q) (y4 ⟨eqCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
          y4 ⟨tblBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      rw [h7, hy6_eq q hq, hy6_eq _ (by dsimp; omega), hy6_eq _ (by dsimp; omega), h5]
      dsimp only [y5]
      rw [hfToff_out y4 _ (by have := h.choose.isLt; dsimp only; omega),
        hfToff_out y4 _ (by have := h.choose.isLt; dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h7 : y7 q = y6 q := dite_eq_right h
      have h5 : y5 q = y4 q := dite_eq_right h
      rw [h7, hy6_eq q hq, h5]
  have hy8_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y8 q = y3 q := by
    by_cases h : ∃ iv : Fin SM, eqCopyBase + iv.val * outW ≤ q.val ∧ q.val < eqCopyBase + iv.val * outW + outW
    · have h8 : y8 q = xor (y7 q) (y7 ⟨eqBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      have h4 : y4 q = xor (y3 q) (y3 ⟨eqBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      rw [h8, hy7_eq q hq, hy7_eq _ (by dsimp; omega), h4]
      dsimp only [y4]
      rw [hfEF_out y3 _ (by have := h.choose.isLt; dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h8 : y8 q = y7 q := dite_eq_right h
      have h4 : y4 q = y3 q := dite_eq_right h
      rw [h8, hy7_eq q hq, h4]
  have hy9_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y9 q = y2 q := by
    by_cases h : eqBase ≤ q.val ∧ q.val < eqCopyBase
    · let iv0 : Fin SM := ⟨q.val - eqBase, by dsimp [eqCopyBase] at h; omega⟩
      have h9 : y9 q = xor (y8 q) (decide (∀ b : Fin inW, y8 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) = true)) :=
        dite_eq_left h
      have h3 : y3 q = xor (y2 q) (decide (∀ b : Fin inW, y2 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) = true)) :=
        dite_eq_left h
      have hin : ∀ b : Fin inW, y8 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) =
          y2 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) := fun b => by
        have hbd := hfConj_in_range iv0 b
        rw [hy8_eq _ (by omega)]; exact hfConj_out y2 _ (by omega)
      rw [h9, hy8_eq q hq, h3]; simp_rw [hin]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h9 : y9 q = y8 q := dite_eq_right h
      have h3 : y3 q = y2 q := dite_eq_right h
      rw [h9, hy8_eq q hq, h3]
  have hy10_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y10 q = y1 q := by
    dsimp only [y10, fMX, maskFlipWord]; rw [hy9_eq q hq]
    dsimp only [y2, fMX, maskFlipWord]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hy11_eq (q : Fin W_raw) (hq : ¬ (Sin ≤ q.val ∧ q.val < dataW)) : y11 q = x q := by
    by_cases h : ∃ k : Fin Sin, xCopyBase + k.val * M ≤ q.val ∧ q.val < xCopyBase + k.val * M + M
    · have h11 : y11 q = xor (y10 q) (y10 ⟨h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      have h1 : y1 q = xor (x q) (x ⟨h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      rw [h11, hy10_eq q hq, hy10_eq _ (by have := h.choose.isLt; dsimp; omega), h1]
      dsimp only [y1]
      rw [hfXF_out x _ (by have := h.choose.isLt; dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h11 : y11 q = y10 q := dite_eq_right h
      have h1 : y1 q = x q := dite_eq_right h
      rw [h11, hy10_eq q hq, h1]
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y11 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy11_eq r (by omega)]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext q
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw q
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl q) = ⟨q.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hq : Sin ≤ q.val
    · have hout_pos : 0 < outW := by
        by_contra h0; have hq' := q.isLt; dsimp [dataW, Sout] at hq'; simp [show outW = 0 by omega] at hq'; omega
      let rel := q.val - Sin
      have hrel : rel < Sout := by have := q.isLt; dsimp [dataW] at *; omega
      let ij : Fin Sout := ⟨rel, hrel⟩
      let i0 : Fin S := ⟨rel / outW, (Nat.div_lt_iff_lt_mul hout_pos).mpr hrel⟩
      let j0 : Fin outW := ⟨rel % outW, Nat.mod_lt rel hout_pos⟩
      have hq_out : y11 ⟨q.val, by omega⟩ = y6 ⟨q.val, by omega⟩ := by
        dsimp only [y11, y10, y9, y8, y7]
        rw [hfXF_out _ _ (by dsimp [xCopyBase]; omega),
          hfMX_out _ _ (by dsimp [xCopyBase]; omega) (by dsimp; omega),
          hfConj_out _ _ (by dsimp; omega), hfEF_out _ _ (by dsimp; omega),
          hfToff_out _ _ (by dsimp; omega)]
      have hy5_out : y5 ⟨q.val, by omega⟩ = x ⟨q.val, by omega⟩ := by
        dsimp only [y5, y4, y3, y2, y1]
        rw [hfToff_out _ _ (by dsimp; omega), hfEF_out _ _ (by dsimp; omega),
          hfConj_out _ _ (by dsimp; omega),
          hfMX_out _ _ (by dsimp [xCopyBase]; omega) (by dsimp; omega),
          hfXF_out _ _ (by dsimp [xCopyBase]; omega)]
      -- Evaluate `y5` on each `hitBase + (ij * M + v)` for `v : Fin M`!
      have hy5_hit (v : Fin M) :
          y5 ⟨hitBase + (ij.val * M + v.val), by
            have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ =
          (decide (wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
              have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) = v.val) && tbl i0 v j0) := by
        have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
        let iv0 : Fin SM := ⟨i0.val * M + v.val, by
          have hm : (i0.val + 1) * M ≤ S * M := Nat.mul_le_mul_right M i0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [SM]; omega⟩
        let p0 : Fin eqCopyLen := ⟨iv0.val * outW + j0.val, by
          have hm : (iv0.val + 1) * outW ≤ SM * outW := Nat.mul_le_mul_right outW iv0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [eqCopyLen]; omega⟩
        have hp0_div : p0.val / outW = iv0.val := by
          dsimp [p0]; rw [Nat.mul_comm _ outW, Nat.mul_add_div hout_pos, Nat.div_eq_of_lt j0.isLt, Nat.add_zero]
        have hp0_mod : p0.val % outW = j0.val := by
          dsimp [p0]; rw [Nat.mul_comm _ outW, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt]
        have hiv0_div : iv0.val / M = i0.val := by
          dsimp [iv0]; rw [Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have hiv0_mod : iv0.val % M = v.val := by
          dsimp [iv0]; rw [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        have hhit_p0 : hitTgtFn p0.val = hitBase + (ij.val * M + v.val) := by
          dsimp only [hitTgtFn]; rw [hp0_div, hp0_mod, hiv0_div, hiv0_mod]
          have hdm : rel / outW * outW + rel % outW = rel := Nat.div_add_mod' rel outW
          dsimp only [ij, i0, j0]; rw [hdm]
        have hex_p : ∃ p : Fin eqCopyLen, hitTgtFn p.val = hitBase + (ij.val * M + v.val) := ⟨p0, hhit_p0⟩
        have hch_p : hex_p.choose = p0 := Fin.ext (hhitTgt_inj _ _ hex_p.choose.isLt p0.isLt (hex_p.choose_spec.trans hhit_p0.symm))
        have h5 : y5 ⟨hitBase + (ij.val * M + v.val), by
              have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ =
            xor (y4 ⟨hitBase + (ij.val * M + v.val), by
                have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)
              (y4 ⟨eqCopyBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩ &&
               y4 ⟨tblBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩) := dite_eq_left hex_p
        rw [h5]
        have hy4_hit0 : y4 ⟨hitBase + (ij.val * M + v.val), by
            have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ = false := by
          dsimp only [y4, y3, y2, y1]
          rw [hfEF_out _ _ (by dsimp; omega), hfConj_out _ _ (by dsimp; omega),
            hfMX_out _ _ (by dsimp; omega) (by dsimp; omega), hfXF_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have hch_v : hex_p.choose.val = p0.val := congrArg Fin.val hch_p
        have hy4_tbl : y4 ⟨tblBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩ = tbl i0 v j0 := by
          rw [show y4 ⟨tblBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩ =
              y4 ⟨tblBase + p0.val, by have := p0.isLt; omega⟩ from
              congrArg y4 (Fin.ext (by dsimp; rw [hch_v]))]
          dsimp only [y4, y3]
          rw [hfEF_out _ _ (by dsimp; omega), hfConj_out _ _ (by dsimp; omega)]
          dsimp only [y2, fMX, maskFlipWord, flipMask]
          have htb : tblBase ≤ tblBase + p0.val ∧ tblBase + p0.val < hitBase := ⟨by omega, by have := p0.isLt; omega⟩
          rw [dite_eq_right (by omega), dite_eq_left htb]
          have hy1_0 : y1 ⟨tblBase + p0.val, by have := p0.isLt; omega⟩ = false := by
            dsimp only [y1]; rw [hfXF_out _ _ (by dsimp; omega)]; exact hxc _ (by dsimp; omega)
          rw [hy1_0, Bool.false_xor]
          have hsub_p0 : tblBase + p0.val - tblBase = p0.val := by omega
          exact congr (congr (congrArg tbl (Fin.ext (by dsimp; rw [hsub_p0, hp0_div, hiv0_div])))
            (Fin.ext (by dsimp; rw [hsub_p0, hp0_div, hiv0_mod])))
            (Fin.ext (by dsimp; rw [hsub_p0, hp0_mod]))
        have hy4_eqc : y4 ⟨eqCopyBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩ =
            decide (wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
              have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) = v.val) := by
          rw [show y4 ⟨eqCopyBase + hex_p.choose.val, by have := hex_p.choose.isLt; omega⟩ =
              y4 ⟨eqCopyBase + p0.val, by have := p0.isLt; omega⟩ from
              congrArg y4 (Fin.ext (by dsimp; rw [hch_v]))]
          have hex_ef : ∃ iv' : Fin SM, eqCopyBase + iv'.val * outW ≤ eqCopyBase + p0.val ∧
              eqCopyBase + p0.val < eqCopyBase + iv'.val * outW + outW :=
            ⟨iv0, by dsimp [p0]; omega, by dsimp [p0]; have := j0.isLt; omega⟩
          have hch_ef : hex_ef.choose = iv0 := by
            by_contra hne; have hs := hex_ef.choose_spec
            have hv_ne : hex_ef.choose.val ≠ iv0.val := fun e => hne (Fin.ext e)
            by_cases hlt : hex_ef.choose.val < iv0.val
            · have := Nat.mul_le_mul_right outW (show hex_ef.choose.val + 1 ≤ iv0.val by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; dsimp [p0] at hs; omega
            · have := Nat.mul_le_mul_right outW (show iv0.val + 1 ≤ hex_ef.choose.val by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; dsimp [p0] at hs; have := j0.isLt; omega
          have h4_ef : y4 ⟨eqCopyBase + p0.val, by have := p0.isLt; omega⟩ =
              xor (y3 ⟨eqCopyBase + p0.val, by have := p0.isLt; omega⟩)
                (y3 ⟨eqBase + hex_ef.choose.val, by have := hex_ef.choose.isLt; omega⟩) := dite_eq_left hex_ef
          have hy3_0 : y3 ⟨eqCopyBase + p0.val, by have := p0.isLt; omega⟩ = false := by
            dsimp only [y3, y2, y1]
            rw [hfConj_out _ _ (by dsimp; omega), hfMX_out _ _ (by dsimp; omega) (by dsimp; omega),
              hfXF_out _ _ (by dsimp; omega)]
            exact hxc _ (by dsimp; omega)
          rw [h4_ef, hy3_0, Bool.false_xor]
          rw [show y3 ⟨eqBase + hex_ef.choose.val, by have := hex_ef.choose.isLt; omega⟩ =
              y3 ⟨eqBase + iv0.val, by have := iv0.isLt; omega⟩ from
              congrArg y3 (Fin.ext (by dsimp; rw [congrArg Fin.val hch_ef]))]
          have h3_c : y3 ⟨eqBase + iv0.val, by have := iv0.isLt; omega⟩ =
              xor (y2 ⟨eqBase + iv0.val, by have := iv0.isLt; omega⟩)
                (decide (∀ b : Fin inW, y2 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) = true)) := by
            have hmem : eqBase ≤ eqBase + iv0.val ∧ eqBase + iv0.val < eqCopyBase := ⟨by omega, by have := iv0.isLt; omega⟩
            have heq_iv : (⟨eqBase + iv0.val - eqBase, by have := iv0.isLt; omega⟩ : Fin SM) = iv0 :=
              Fin.ext (by dsimp; omega)
            change (if h : eqBase ≤ eqBase + iv0.val ∧ eqBase + iv0.val < eqCopyBase then _ else _) = _
            rw [dite_eq_left hmem, heq_iv]
          have hy2_0 : y2 ⟨eqBase + iv0.val, by have := iv0.isLt; omega⟩ = false := by
            dsimp only [y2, y1]; rw [hfMX_out _ _ (by dsimp; omega) (by dsimp; omega),
              hfXF_out _ _ (by dsimp; omega)]; exact hxc _ (by dsimp; omega)
          rw [h3_c, hy2_0, Bool.false_xor]
          -- Evaluate `y2 (eConj iv0 ⟨b, _⟩)` for each `b : Fin inW`!
          have hy2_b (b : Fin inW) :
              y2 (eConj iv0 ⟨b.val, by have := b.isLt; omega⟩) =
              xor (x ⟨i0.val * inW + b.val, by
                have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) (!(v.val.testBit b.val)) := by
            let k0 : Fin Sin := ⟨i0.val * inW + b.val, by
              have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [Sin]; omega⟩
            have he_val : eConj iv0 ⟨b.val, by have := b.isLt; omega⟩ =
                ⟨xCopyBase + (k0.val * M + v.val), by have := hxFan_lt k0.val k0.isLt; omega⟩ := by
              apply Fin.ext; dsimp [eConj, conjAddr, k0]; rw [ite_eq_left b.isLt, hiv0_div, hiv0_mod]
            rw [he_val]
            have hxc_r : xCopyBase ≤ xCopyBase + (k0.val * M + v.val) ∧
                xCopyBase + (k0.val * M + v.val) < eqBase :=
              ⟨by omega, by have := hxFan_lt k0.val k0.isLt; omega⟩
            have hex_xf : ∃ k : Fin Sin, xCopyBase + k.val * M ≤ xCopyBase + (k0.val * M + v.val) ∧
                xCopyBase + (k0.val * M + v.val) < xCopyBase + k.val * M + M :=
              ⟨k0, by omega, by have := v.isLt; omega⟩
            have hch_xf : hex_xf.choose = k0 := by
              by_contra hne; have hs := hex_xf.choose_spec
              have hv_ne : hex_xf.choose.val ≠ k0.val := fun e => hne (Fin.ext e)
              by_cases hlt : hex_xf.choose.val < k0.val
              · have := Nat.mul_le_mul_right M (show hex_xf.choose.val + 1 ≤ k0.val by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have := Nat.mul_le_mul_right M (show k0.val + 1 ≤ hex_xf.choose.val by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; have := v.isLt; omega
            have hdiv_k0 : (k0.val * M + v.val) / M = k0.val := by
              rw [Nat.mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
            have hmod_v : (k0.val * M + v.val) % M = v.val := by
              rw [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
            have hinW_pos : 0 < inW := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
            have hk0_mod : k0.val % inW = b.val := by
              dsimp [k0]; rw [Nat.mul_comm _ inW, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
            dsimp only [y2, fMX, maskFlipWord, flipMask]
            rw [dite_eq_left hxc_r,
              show xCopyBase + (k0.val * M + v.val) - xCopyBase = k0.val * M + v.val by omega,
              hdiv_k0, hmod_v, hk0_mod]
            have h1_xf : y1 ⟨xCopyBase + (k0.val * M + v.val), by have := hxFan_lt k0.val k0.isLt; omega⟩ =
                xor (x ⟨xCopyBase + (k0.val * M + v.val), by have := hxFan_lt k0.val k0.isLt; omega⟩)
                  (x ⟨hex_xf.choose.val, by have := hex_xf.choose.isLt; omega⟩) := dite_eq_left hex_xf
            rw [h1_xf, hxc _ (by dsimp [xCopyBase]; omega), Bool.false_xor]
            exact congrArg (fun b' => xor b' _) (congrArg x (Fin.ext (by dsimp [k0]; rw [congrArg Fin.val hch_xf])))
          simp_rw [hy2_b]
          have hiff : (∀ b : Fin inW, xor (x ⟨i0.val * inW + b.val, by
                have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) (!(v.val.testBit b.val)) = true) ↔
              wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
                have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) = v.val := by
            rw [← wordVal_eq_iff_forall_testBit (v.isLt.trans_le hM_le)]
            exact forall_congr' fun b => by cases x _ <;> cases v.val.testBit b.val <;> decide
          exact decide_eq_decide.mpr hiff
        rw [hy4_hit0, Bool.false_xor, hy4_eqc, hy4_tbl]
      -- Finish `y11 ⟨q.val, _⟩ = tableLookupWord ...`
      change y11 ⟨q.val, by omega⟩ = _
      rw [hq_out]
      have h6_par : y6 ⟨q.val, by omega⟩ =
          xor (y5 ⟨q.val, by omega⟩)
            ((List.finRange M).foldl (fun acc v => xor acc (y5 ⟨hitBase + (ij.val * M + v.val), by
              have hm : (ij.val + 1) * M ≤ Sout * M := Nat.mul_le_mul_right M ij.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) false) := by
        change (if h : Sin ≤ q.val ∧ q.val < dataW then _ else _) = _
        rw [dite_eq_left ⟨hq, q.isLt⟩]
      rw [h6_par, hy5_out]
      simp_rw [hy5_hit]
      dsimp only [tableLookupWord, Function.comp_apply]
      rw [dite_eq_left hq, dite_eq_left hout_pos]
      have hx_read (b : Fin inW) :
          x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) =
          x ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ :=
        congrArg x (Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw _))
      have hxv_eq : wordVal (fun b : Fin inW =>
            x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i0.val * inW + b.val, by
              have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩))) =
          wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) :=
        congrArg wordVal (funext hx_read)
      let xVal := wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
        have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)
      have hx_fold : (List.finRange M).foldl
          (fun acc (v : Fin M) => xor acc (decide (wordVal (fun b : Fin inW => x ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) = v.val) && tbl i0 v j0)) false =
          (List.finRange M).foldl (fun acc (v : Fin M) => xor acc (decide (xVal = v.val) && tbl i0 v j0)) false := rfl
      rw [hx_fold]
      by_cases hv : xVal < M
      · have hxv_lt : wordVal (fun b : Fin inW => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩))) < M := by rwa [hxv_eq]
        rw [dite_eq_left hxv_lt]
        rw [foldl_xor_unique (fun v => decide (xVal = v.val) && tbl i0 v j0) ⟨xVal, hv⟩
          (fun v hne => by
            have hval_ne : xVal ≠ v.val := fun e => hne (Fin.ext e.symm)
            simp [hval_ne])]
        simp only [decide_true, Bool.true_and]
        rw [congrArg x hfin.symm]
        have hv_fin : (⟨wordVal (fun b : Fin inW => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i0.val * inW + b.val, _⟩))),
            hxv_lt⟩ : Fin M) = ⟨xVal, hv⟩ := Fin.ext hxv_eq
        rw [hv_fin]
      · have hxv_nlt : ¬ (wordVal (fun b : Fin inW => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i0.val * inW + b.val, by
            have hm : (i0.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩))) < M) := by rwa [hxv_eq]
        rw [dite_eq_right hxv_nlt]
        rw [foldl_xor_all_false (fun v => decide (xVal = v.val) && tbl i0 v j0) (fun v => by
          have hval_ne : xVal ≠ v.val := fun e => hv (e ▸ v.isLt)
          simp [hval_ne]), Bool.xor_false]
        exact congrArg x hfin.symm
    · change y11 ⟨q.val, by omega⟩ = _
      rw [hy11_eq _ (by dsimp; omega)]
      dsimp only [tableLookupWord]; rw [dite_eq_right hq]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitParallelTableLookup_workspace (SQ inWQ MQ outWQ : Query)
    (tableBitQ : Query → Query → Query → Query) :
    ∃ C, ∀ N, (emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitParallelTableLookup SQ inWQ MQ outWQ tableBitQ).workspaceBits_le⟩

end DepthReduction.Uniform.CatalyticQFTUniform
