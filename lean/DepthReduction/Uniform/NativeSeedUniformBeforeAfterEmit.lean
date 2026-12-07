module

public import DepthReduction.Uniform.NativeSeedUniformPrepEmit
public import DepthReduction.Uniform.LinearExitEmit
public import DepthReduction.Uniform.NativeTransferSource
public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Uniform emitters for Bell connections, shift-parity rows, and exit

Emits:
- `nativeSeedBellEmit` (`depth = 2`, matching `gridBellProg`),
- `nativeSeedRowsEmit` (`depth = 5`, matching `gridRowsProg` using `LinearExitEmit.emitWrite`
  and `NativeTransferSource.blockRowLength`/`blockRowValue` for arbitrary unbounded fanout),
- `nativeSeedAfterEmit` (`depth = 7`, matching `gridAfterProg`).
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit CircuitCode Manuscript Manuscript.Relay Manuscript.RailSwap
  Seed SerializedScan SerializedSeedNames SerializedFlagRotation SerializedNativeGateRows
  TerminalSeedSerialize TerminalMergeReceiver TerminalMergeRecords TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows
  ShorCountTree ShorResidueSource ShorParityEmit SerializedCircuitSerial
  SerializedCircuitRoute NativeTransferScan NativeTransferSource

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Stage 1: 2-clock Bell connection emitter (`nativeSeedBellEmit`) -/

@[no_expose] def bellCountQ : Query :=
  .arithAt .mul (smallQuery 2) blockSizeQ

@[no_expose] def bellFlagQ : Query :=
  let s := positionQuery bellCountQ.outputDegree
  let kind := Query.arithAt .div s blockSizeQ
  let rem := Query.arithAt .mod s blockSizeQ
  let j := Query.arithAt .div rem srcM
  let r := Query.arithAt .mod rem srcM
  chooseQuery (eqQuery kind (smallQuery 0)) (smallQuery 1) (isTSiteQ j r)

@[no_expose] def bellCtrlQ : Query :=
  let s := positionQuery bellCountQ.outputDegree
  let kind := Query.arithAt .div s blockSizeQ
  let rem := Query.arithAt .mod s blockSizeQ
  let j := Query.arithAt .div rem srcM
  let r := Query.arithAt .mod rem srcM
  chooseQuery (eqQuery kind (smallQuery 0)) (entryAddrQ j r) (choiOutAddrQ j r)

@[no_expose] def bellTgtQ : Query :=
  let s := positionQuery bellCountQ.outputDegree
  let kind := Query.arithAt .div s blockSizeQ
  let rem := Query.arithAt .mod s blockSizeQ
  let j := Query.arithAt .div rem srcM
  let r := Query.arithAt .mod rem srcM
  chooseQuery (eqQuery kind (smallQuery 0)) (choiInAddrQ j r) (tInAddrQ j r)

/-- Uniform 2-clock Bell connection emitter (`CNOT` then `H`). -/
@[no_expose] def nativeSeedBellEmit : Transducer :=
  serialGen
    (emitCnotClock gridWidthQ bellCountQ bellFlagQ bellCtrlQ bellTgtQ)
    (emitOneQubitClock gridWidthQ ⟨0, by decide⟩ bellCountQ bellFlagQ bellCtrlQ)

theorem nativeSeedBellEmit_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    ∃ p' : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (nativeSeedBellEmit.output (Input.ofList (encode q).bits)).toList = some ⟨_, p'⟩ ∧
      depth p' = 2 ∧
      ∀ ψ, run p' ψ = run (gridBellProg q) ψ := by
  let t := Input.ofList (encode q).bits
  let S := ofOrdinary q
  let D := q.length
  let N := blockSize m D
  let W := gridWidth m D
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos D) hm
  have hcnt : bellCountQ.eval t 0 = 2 * N := by
    change (smallQuery 2).eval t 0 * blockSizeQ.eval t 0 = 2 * N
    rw [smallQuery_eval, blockSizeQ_eval]
  have hcap : 2 * N < (t.length + 2) ^ bellCountQ.outputDegree := hcnt ▸ bellCountQ.eval_lt t 0
  let jOf (idx : Fin (2 * N)) : Fin (D + 1) :=
    ⟨idx.val % N / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt idx.val hN)⟩
  let rOf (idx : Fin (2 * N)) : Fin m := ⟨idx.val % N % m, Nat.mod_lt _ hm⟩
  let live (idx : Fin (2 * N)) : Bool :=
    if idx.val / N = 0 then true else isTSiteBit q (jOf idx) (rOf idx)
  let uOf (idx : Fin (2 * N)) : Fin W :=
    if idx.val / N = 0 then entryWire q (jOf idx) (rOf idx) else choiOutWire m D (jOf idx) (rOf idx)
  let vOf (idx : Fin (2 * N)) : Fin W :=
    if idx.val / N = 0 then choiInWire m D (jOf idx) (rOf idx) else tInWire m D (jOf idx) (rOf idx)
  let jobOf (idx : Fin (2 * N)) (hl : live idx = true) : BellJob S :=
    let jS : Fin (S.tDepth + 1) := (jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)
    if h0 : idx.val / N = 0 then ⟨jS, .inl (rOf idx)⟩
    else
      have hT : isTSiteBit q (jOf idx) (rOf idx) = true := by
        simpa only [live, h0, ite_false] using hl
      have hrot : Relay.rot S jS.val (rOf idx) ≠ .identity := by
        obtain ⟨hlt, hr⟩ := (isTSiteBit_eq_true_iff q (jOf idx) (rOf idx)).mp hT
        exact (ofOrdinary_rot_ne_identity_iff q jS.val (rOf idx)).mpr ⟨hlt, hr⟩
      ⟨jS, .inr ⟨rOf idx, hrot⟩⟩
  have hcc (idx : Fin (2 * N)) :
      ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)).cast
        (congrArg (· + 1) (ofOrdinary_tDepth q)) = jOf idx := Fin.ext rfl
  have hu_job (idx : Fin (2 * N)) (hl : live idx = true) :
      uOf idx = coreToGrid q (coreBellEmb q (jobOf idx hl) false) := by
    dsimp only [uOf, jobOf]
    by_cases h0 : idx.val / N = 0
    · rw [ite_eq_left h0, dite_eq_left h0]
      have h := coreToGrid_coreBitWire q
        ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)) (.inl (rOf idx, .Z))
      simpa only [coreBellEmb, Function.Embedding.coeFn_mk, Relay.pairBit,
        Bool.false_eq_true, ite_false, hcc idx] using h.symm
    · rw [ite_eq_right h0, dite_eq_right h0]
      have hT : isTSiteBit q (jOf idx) (rOf idx) = true := by
        simpa only [live, h0, ite_false] using hl
      have hrot : Relay.rot S ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)).val (rOf idx) ≠ .identity := by
        obtain ⟨hlt, hr⟩ := (isTSiteBit_eq_true_iff q (jOf idx) (rOf idx)).mp hT
        exact (ofOrdinary_rot_ne_identity_iff q _ (rOf idx)).mpr ⟨hlt, hr⟩
      have h := coreToGrid_coreBitWire q
        ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm))
        (.inr (⟨rOf idx, hrot⟩, .Z))
      simpa only [coreBellEmb, Function.Embedding.coeFn_mk, Relay.pairBit,
        Bool.false_eq_true, ite_false, hcc idx] using h.symm
  have hv_job (idx : Fin (2 * N)) (hl : live idx = true) :
      vOf idx = coreToGrid q (coreBellEmb q (jobOf idx hl) true) := by
    dsimp only [vOf, jobOf]
    by_cases h0 : idx.val / N = 0
    · rw [ite_eq_left h0, dite_eq_left h0]
      have h := coreToGrid_coreBitWire q
        ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)) (.inl (rOf idx, .X))
      simpa only [coreBellEmb, Function.Embedding.coeFn_mk, Relay.pairBit,
        ite_true, hcc idx] using h.symm
    · rw [ite_eq_right h0, dite_eq_right h0]
      have hT : isTSiteBit q (jOf idx) (rOf idx) = true := by
        simpa only [live, h0, ite_false] using hl
      have hrot : Relay.rot S ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm)).val (rOf idx) ≠ .identity := by
        obtain ⟨hlt, hr⟩ := (isTSiteBit_eq_true_iff q (jOf idx) (rOf idx)).mp hT
        exact (ofOrdinary_rot_ne_identity_iff q _ (rOf idx)).mpr ⟨hlt, hr⟩
      have h := coreToGrid_coreBitWire q
        ((jOf idx).cast (congrArg (· + 1) (ofOrdinary_tDepth q).symm))
        (.inr (⟨rOf idx, hrot⟩, .X))
      simpa only [coreBellEmb, Function.Embedding.coeFn_mk, Relay.pairBit,
        ite_true, hcc idx] using h.symm
  have hne (idx : Fin (2 * N)) (hl : live idx = true) : uOf idx ≠ vOf idx := by
    rw [hu_job idx hl, hv_job idx hl]
    intro eq
    exact Bool.false_ne_true ((coreBellEmb q (jobOf idx hl)).injective ((coreToGrid q).injective eq))
  have hkind (idx : Fin (2 * N)) :
      (Query.arithAt .div (positionQuery bellCountQ.outputDegree) blockSizeQ).eval t idx.val = idx.val / N := by
    change (positionQuery bellCountQ.outputDegree).eval t idx.val / blockSizeQ.eval t idx.val = _
    rw [positionQuery_eval _ _ _ (idx.isLt.trans hcap), blockSizeQ_eval]
  have hrem (idx : Fin (2 * N)) :
      (Query.arithAt .mod (positionQuery bellCountQ.outputDegree) blockSizeQ).eval t idx.val = idx.val % N := by
    change (positionQuery bellCountQ.outputDegree).eval t idx.val % blockSizeQ.eval t idx.val = _
    rw [positionQuery_eval _ _ _ (idx.isLt.trans hcap), blockSizeQ_eval]
  have hjQ (idx : Fin (2 * N)) :
      (Query.arithAt .div (Query.arithAt .mod (positionQuery bellCountQ.outputDegree) blockSizeQ) srcM).eval t idx.val =
        (jOf idx).val := by
    change _ / srcM.eval t idx.val = _; rw [hrem idx, srcM_eval]
  have hrQ (idx : Fin (2 * N)) :
      (Query.arithAt .mod (Query.arithAt .mod (positionQuery bellCountQ.outputDegree) blockSizeQ) srcM).eval t idx.val =
        (rOf idx).val := by
    change _ % srcM.eval t idx.val = _; rw [hrem idx, srcM_eval]
  have hflag (idx : Fin (2 * N)) : bellFlagQ.eval t idx.val = (live idx).toNat := by
    rw [bellFlagQ, chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval, smallQuery_eval, hkind idx]
    dsimp only [live]
    by_cases h0 : idx.val / N = 0
    · simp [h0, smallQuery_eval]
    · simp only [h0, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
      exact isTSiteQ_eval q _ _ idx.val (jOf idx) (rOf idx) (hjQ idx) (hrQ idx)
  have hctrl (idx : Fin (2 * N)) (_ : live idx = true) : bellCtrlQ.eval t idx.val = (uOf idx).val := by
    rw [bellCtrlQ, chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval, smallQuery_eval, hkind idx]
    dsimp only [uOf]
    by_cases h0 : idx.val / N = 0
    · simp only [h0, decide_true, Bool.toNat_true, ite_true]
      exact entryAddrQ_eval q _ _ idx.val (jOf idx) (rOf idx) (hjQ idx) (hrQ idx)
    · simp only [h0, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
      exact choiOutAddrQ_eval q _ _ idx.val (jOf idx) (rOf idx) (hjQ idx) (hrQ idx)
  have htgt (idx : Fin (2 * N)) (_ : live idx = true) : bellTgtQ.eval t idx.val = (vOf idx).val := by
    rw [bellTgtQ, chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval, smallQuery_eval, hkind idx]
    dsimp only [vOf]
    by_cases h0 : idx.val / N = 0
    · simp only [h0, decide_true, Bool.toNat_true, ite_true]
      exact choiInAddrQ_eval q _ _ idx.val (jOf idx) (rOf idx) (hjQ idx) (hrQ idx)
    · simp only [h0, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
      exact tInAddrQ_eval q _ _ idx.val (jOf idx) (rOf idx) (hjQ idx) (hrQ idx)
  -- Bijection between live indices and `BellJob S`
  have hjob_inj : ∀ i₁ i₂ (hl₁ : live i₁ = true) (hl₂ : live i₂ = true),
      jobOf i₁ hl₁ = jobOf i₂ hl₂ → i₁ = i₂ := by
    intro i₁ i₂ hl₁ hl₂ heq
    have hreconst (x : Fin (2 * N)) : x.val = (x.val / N) * N + ((jOf x).val * m + (rOf x).val) := by
      have h1 : (jOf x).val * m + (rOf x).val = x.val % N := by
        change x.val % N / m * m + x.val % N % m = _
        rw [Nat.mul_comm, Nat.div_add_mod]
      rw [h1]
      exact (by rw [Nat.mul_comm, Nat.div_add_mod] : x.val / N * N + x.val % N = x.val).symm
    have hlt2 (x : Fin (2 * N)) : x.val / N < 2 :=
      (Nat.div_lt_iff_lt_mul hN).mpr (by have := x.isLt; omega)
    let tagOf : BellJob S → Bool × ℕ × ℕ := fun p =>
      match p.2 with
      | .inl r => (false, p.1.val, r.val)
      | .inr r => (true, p.1.val, r.1.val)
    have htag (x : Fin (2 * N)) (hl : live x = true) :
        tagOf (jobOf x hl) = (decide (x.val / N ≠ 0), (jOf x).val, (rOf x).val) := by
      dsimp only [jobOf, tagOf]
      by_cases h0 : x.val / N = 0
      · rw [dite_eq_left h0]; simp [h0]
      · rw [dite_eq_right h0]; simp [h0]
    have ht := congrArg tagOf heq
    rw [htag i₁ hl₁, htag i₂ hl₂] at ht
    have hkindEq : decide (i₁.val / N ≠ 0) = decide (i₂.val / N ≠ 0) := (Prod.mk.inj ht).1
    have hj' : (jOf i₁).val = (jOf i₂).val := (Prod.mk.inj (Prod.mk.inj ht).2).1
    have hr' : (rOf i₁).val = (rOf i₂).val := (Prod.mk.inj (Prod.mk.inj ht).2).2
    have hdiv : i₁.val / N = i₂.val / N :=
      (fun a b (ha : a < 2) (hb : b < 2) (h : decide (a ≠ 0) = decide (b ≠ 0)) =>
        (by by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> simp [h1, h2] at h <;> omega : a = b))
      (i₁.val / N) (i₂.val / N) (hlt2 i₁) (hlt2 i₂) hkindEq
    exact Fin.ext (by rw [hreconst i₁, hreconst i₂, hdiv, hj', hr'])
  have hmk_inl : ∀ (a₁ a₂ : Fin (S.tDepth + 1)) (r₁ r₂ : Fin m),
      a₁ = a₂ → r₁ = r₂ → (⟨a₁, .inl r₁⟩ : BellJob S) = ⟨a₂, .inl r₂⟩ := by
    rintro _ _ _ _ rfl rfl; rfl
  have hmk_inr : ∀ (a₁ a₂ : Fin (S.tDepth + 1)) (r₁ r₂ : Fin m)
      (h₁ : Relay.rot S a₁.val r₁ ≠ .identity) (h₂ : Relay.rot S a₂.val r₂ ≠ .identity),
      a₁ = a₂ → r₁ = r₂ → (⟨a₁, .inr ⟨r₁, h₁⟩⟩ : BellJob S) = ⟨a₂, .inr ⟨r₂, h₂⟩⟩ := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  have hjob_surj : ∀ p : BellJob S, ∃ (idx : Fin (2 * N)) (hl : live idx = true), jobOf idx hl = p := by
    rintro ⟨jS, r | r⟩
    · let j' : Fin (D + 1) := jS.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
      have hsq := stageQubit_lt j' r
      let idx : Fin (2 * N) := ⟨j'.val * m + r.val, by omega⟩
      have hdiv : idx.val / N = 0 := Nat.div_eq_of_lt hsq
      have hmod : idx.val % N = j'.val * m + r.val := Nat.mod_eq_of_lt hsq
      have hj : jOf idx = j' := Fin.ext (by
        change idx.val % N / m = j'.val
        rw [hmod, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
      have hr : rOf idx = r := Fin.ext (by
        change idx.val % N % m = r.val
        rw [hmod, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
      have hl : live idx = true := by dsimp only [live]; rw [ite_eq_left hdiv]
      refine ⟨idx, hl, ?_⟩
      dsimp only [jobOf]
      rw [dite_eq_left hdiv]
      exact hmk_inl _ _ _ _ (Fin.ext (by simp [hj, j'])) hr
    · let j' : Fin (D + 1) := jS.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
      have hsq := stageQubit_lt j' r.1
      let idx : Fin (2 * N) := ⟨N + (j'.val * m + r.1.val), by omega⟩
      have hdiv : idx.val / N = 1 := by
        change (N + (j'.val * m + r.1.val)) / N = 1
        rw [Nat.add_comm, Nat.add_div_right _ hN, Nat.div_eq_of_lt hsq]
      have hmod : idx.val % N = j'.val * m + r.1.val := by
        change (N + (j'.val * m + r.1.val)) % N = _
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hsq]
      have hj : jOf idx = j' := Fin.ext (by
        change idx.val % N / m = j'.val
        rw [hmod, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.1.isLt, Nat.zero_add])
      have hr : rOf idx = r.1 := Fin.ext (by
        change idx.val % N % m = r.1.val
        rw [hmod, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.1.isLt])
      obtain ⟨hlt, hT⟩ := (ofOrdinary_rot_ne_identity_iff q jS.val r.1).mp r.2
      have hTbit : isTSiteBit q (jOf idx) (rOf idx) = true := by
        rw [hj, hr, isTSiteBit_eq_true_iff]; exact ⟨hlt, hT⟩
      have hl : live idx = true := by dsimp only [live]; rw [ite_eq_right (by omega)]; exact hTbit
      refine ⟨idx, hl, ?_⟩
      dsimp only [jobOf]
      rw [dite_eq_right (by omega)]
      exact hmk_inr _ _ _ _ _ _ (Fin.ext (by simp [hj, j'])) hr
  -- Split `gridBellProg q` into its 2 explicit layers
  have hgridLen : (gridBellProg q).length = 2 := gridBellProg_depth q
  have hcoreLen : (coreBellProg q).length = 2 := coreBellProg_depth q
  let l0 : Layer (Fin W) := (gridBellProg q)[0]'(by omega)
  let l1 : Layer (Fin W) := (gridBellProg q)[1]'(by omega)
  have hprog_eq : gridBellProg q = [l0, l1] := by
    apply List.ext_getElem (by simp [hgridLen])
    intro i hi _
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  have hbell_c0 : Relay.bellProg.getD 0 idle = ⟨[Gate.cnot false true (by decide)], by simp⟩ := rfl
  have hbell_c1 : Relay.bellProg.getD 1 idle = ⟨[Gate.H false], by simp⟩ := rfl
  have hl0_gates : l0.gates = (Finset.univ.toList : List (BellJob S)).map fun p =>
      Gate.cnot (coreToGrid q (coreBellEmb q p false)) (coreToGrid q (coreBellEmb q p true))
        (fun eq => Bool.false_ne_true ((coreBellEmb q p).injective ((coreToGrid q).injective eq))) := by
    change (((coreBellProg q)[0]'(by omega)).rename (coreToGrid q)).gates = _
    simp only [coreBellProg, List.getElem_map, List.getElem_finRange, Layer.rename, familyLayer,
      Fin.val_cast, hbell_c0, List.map_cons, List.map_nil,
      flatMap_singleton_eq_map, List.map_map, Function.comp_def, Gate.rename]
  have hl1_gates : l1.gates = (Finset.univ.toList : List (BellJob S)).map fun p =>
      Gate.H (coreToGrid q (coreBellEmb q p false)) := by
    change (((coreBellProg q)[1]'(by omega)).rename (coreToGrid q)).gates = _
    simp only [coreBellProg, List.getElem_map, List.getElem_finRange, Layer.rename, familyLayer,
      Fin.val_cast, hbell_c1, List.map_cons, List.map_nil,
      flatMap_singleton_eq_map, List.map_map, Function.comp_def, Gate.rename]
  have hbell_false_inj : ∀ p₁ p₂ : BellJob S,
      coreToGrid q (coreBellEmb q p₁ false) = coreToGrid q (coreBellEmb q p₂ false) → p₁ = p₂ := by
    intro p₁ p₂ h
    have hcb : coreBitWire q p₁.1 (Relay.pairBit S p₁.2 false) =
        coreBitWire q p₂.1 (Relay.pairBit S p₂.2 false) := (coreToGrid q).injective h
    have hs : (⟨p₁.1, Relay.pairBit S p₁.2 false⟩ :
        Σ j : Fin (S.tDepth + 1), StageBit S j) =
        ⟨p₂.1, Relay.pairBit S p₂.2 false⟩ :=
      coreBitWire_injective q hcb
    obtain ⟨hj, hpb⟩ := Sigma.mk.inj_iff.mp hs
    rcases p₁ with ⟨j₁, r₁⟩; rcases p₂ with ⟨j₂, r₂⟩
    dsimp only at hj hpb; subst hj
    have hp := Relay.pairBit_injective S (a₁ := (r₁, false)) (a₂ := (r₂, false)) (eq_of_heq hpb)
    rw [(Prod.mk.inj hp).1]
  -- Layer 0 permutation
  have hp0 : ((List.finRange (2 * N)).flatMap fun idx =>
      if h : live idx = true then [Gate.cnot (uOf idx) (vOf idx) (hne idx h)] else []).Perm l0.gates := by
    have hndL : ((List.finRange (2 * N)).flatMap fun idx =>
        if h : live idx = true then [Gate.cnot (uOf idx) (vOf idx) (hne idx h)] else []).Nodup := by
      have hndAux : ∀ xs : List (Fin (2 * N)), xs.Nodup →
          (xs.flatMap fun idx =>
            if h : live idx = true then [Gate.cnot (uOf idx) (vOf idx) (hne idx h)] else []).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          rw [List.nodup_cons] at hxs
          rw [List.flatMap_cons]
          by_cases ha : live a = true
          · rw [dite_eq_left ha, List.singleton_append, List.nodup_cons]
            refine ⟨?_, ih hxs.2⟩
            simp only [List.mem_flatMap]
            rintro ⟨b, hb, hmem⟩
            by_cases hlb : live b = true
            · rw [dite_eq_left hlb, List.mem_singleton] at hmem
              simp only [Gate.cnot.injEq] at hmem
              have hcu : coreToGrid q (coreBellEmb q (jobOf a ha) false) =
                  coreToGrid q (coreBellEmb q (jobOf b hlb) false) := by
                rw [← hu_job a ha, ← hu_job b hlb, hmem.1]
              exact hxs.1 ((hjob_inj a b ha hlb (hbell_false_inj _ _ hcu)) ▸ hb)
            · rw [dite_eq_right hlb] at hmem
              exact absurd hmem List.not_mem_nil
          · rw [dite_eq_right ha, List.nil_append]
            exact ih hxs.2
      exact hndAux _ (List.nodup_finRange _)
    have hndR : l0.gates.Nodup := by
      rw [hl0_gates]
      apply List.Nodup.map _ (Finset.nodup_toList _)
      intro p₁ p₂ heq
      simp only [Gate.cnot.injEq] at heq
      exact hbell_false_inj p₁ p₂ heq.1
    rw [List.perm_ext_iff_of_nodup hndL hndR]
    intro g
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hl0_gates, List.mem_map,
      Finset.mem_toList, Finset.mem_univ]
    constructor
    · rintro ⟨idx, hg⟩
      by_cases hl : live idx = true
      · simp only [hl, dite_true, List.mem_singleton] at hg
        subst hg
        refine ⟨jobOf idx hl, ?_⟩
        simp only [Gate.cnot.injEq]
        exact ⟨(hu_job idx hl).symm, (hv_job idx hl).symm⟩
      · rw [dite_eq_right hl] at hg
        exact absurd hg List.not_mem_nil
    · rintro ⟨p, rfl⟩
      obtain ⟨idx, hl, rfl⟩ := hjob_surj p
      refine ⟨idx, ?_⟩
      simp only [hl, dite_true, List.mem_singleton, Gate.cnot.injEq]
      exact ⟨(hu_job idx hl).symm, (hv_job idx hl).symm⟩
  -- Layer 1 permutation
  have hp1 : ((List.finRange (2 * N)).flatMap fun idx =>
      if live idx then [oneQubitGate ⟨0, by decide⟩ (uOf idx)] else []).Perm l1.gates := by
    have hndL : ((List.finRange (2 * N)).flatMap fun idx =>
        if live idx then [oneQubitGate ⟨0, by decide⟩ (uOf idx)] else []).Nodup := by
      change ((List.finRange (2 * N)).flatMap fun idx =>
        if live idx then [Gate.H (uOf idx)] else []).Nodup
      have hndAux : ∀ xs : List (Fin (2 * N)), xs.Nodup →
          (xs.flatMap fun idx =>
            if live idx = true then [Gate.H (uOf idx)] else []).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          rw [List.nodup_cons] at hxs
          rw [List.flatMap_cons]
          by_cases ha : live a = true
          · rw [ite_eq_left ha, List.singleton_append, List.nodup_cons]
            refine ⟨?_, ih hxs.2⟩
            simp only [List.mem_flatMap]
            rintro ⟨b, hb, hmem⟩
            by_cases hlb : live b = true
            · rw [ite_eq_left hlb, List.mem_singleton] at hmem
              have hcu : coreToGrid q (coreBellEmb q (jobOf a ha) false) =
                  coreToGrid q (coreBellEmb q (jobOf b hlb) false) := by
                rw [← hu_job a ha, ← hu_job b hlb, Gate.H.inj hmem]
              exact hxs.1 ((hjob_inj a b ha hlb (hbell_false_inj _ _ hcu)) ▸ hb)
            · rw [ite_eq_right hlb] at hmem
              exact absurd hmem List.not_mem_nil
          · rw [ite_eq_right ha, List.nil_append]
            exact ih hxs.2
      exact hndAux _ (List.nodup_finRange _)
    have hndR : l1.gates.Nodup := by
      rw [hl1_gates]
      apply List.Nodup.map _ (Finset.nodup_toList _)
      intro p₁ p₂ heq
      exact hbell_false_inj p₁ p₂ (Gate.H.inj heq)
    rw [List.perm_ext_iff_of_nodup hndL hndR]
    intro g
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hl1_gates, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, oneQubitGate]
    constructor
    · rintro ⟨idx, hg⟩
      by_cases hl : live idx = true
      · simp only [hl, ite_true, List.mem_singleton] at hg
        exact ⟨jobOf idx hl, by rw [hg, hu_job idx hl]⟩
      · simp only [Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ite_false, List.not_mem_nil] at hg
    · rintro ⟨p, rfl⟩
      obtain ⟨idx, hl, rfl⟩ := hjob_surj p
      exact ⟨idx, by simp only [hl, ite_true, List.mem_singleton, hu_job idx hl]⟩
  have h0 := emitCnotClock_read gridWidthQ bellCountQ bellFlagQ bellCtrlQ bellTgtQ t l0
    live uOf vOf hne (gridWidthQ_eval q 0) hcnt hflag hctrl htgt hp0
  have h1 := emitOneQubitClock_read gridWidthQ ⟨0, by decide⟩ bellCountQ bellFlagQ bellCtrlQ t l1
    live uOf (gridWidthQ_eval q 0) hcnt hflag hctrl hp1
  obtain ⟨p', hread, hdep, hact⟩ := serialGen_equiv_read _ _ t [l0] [l1]
    (by obtain ⟨l, a, b, c⟩ := h0; exact ⟨[l], a, b, c⟩)
    (by obtain ⟨l, a, b, c⟩ := h1; exact ⟨[l], a, b, c⟩)
  refine ⟨p', hread, by simpa [depth] using hdep, fun ψ => ?_⟩
  rw [hact ψ]
  exact congrArg (fun p => run p ψ) hprog_eq.symm

/-! ## Stage 2: 5-clock shift-parity rows emitter (`nativeSeedRowsEmit`) -/

/-- Query testing whether `want` equals `coordCode c` for some `c` in `(ordinaryBlock q j).transfer (q2, a)`.
Works for arbitrary native clocks including unbounded fanout. -/
@[no_expose] def inTransferRowQ (deg : ℕ) (j2 q2 want : Query) (a : Seed.Axis) : Query :=
  let len := blockRowLength deg j2 q2 a
  scanAny deg len fun req idx =>
    eqQuery (blockRowValue (deg + len.outputDegree) (.reindex j2 req) (.reindex q2 req) idx a)
      (.reindex want req)

theorem inTransferRowQ_eval {m : ℕ} (q : Program (Fin m)) (deg : ℕ)
    (j2 q2 want : Query) (a : Seed.Axis) (pos j : ℕ) (r : Fin m) (c : Seed.Coord m)
    (hok : pos < ((encode q).bits.length + 2) ^ deg)
    (hj : j2.eval (Input.ofList (encode q).bits) pos = j)
    (hq : q2.eval (Input.ofList (encode q).bits) pos = r.val)
    (hw : want.eval (Input.ofList (encode q).bits) pos = coordCode c) :
    (inTransferRowQ deg j2 q2 want a).eval (Input.ofList (encode q).bits) pos =
      (decide (c ∈ (ordinaryBlock q j).transfer (r, a))).toNat := by
  let t := Input.ofList (encode q).bits
  let row := (ordinaryBlock q j).transfer (r, a)
  let len := blockRowLength deg j2 q2 a
  obtain ⟨hlen, hval⟩ := blockRow_exact q deg j r a j2 q2 pos hok hj hq
  let P (i : ℕ) : Prop := ∃ hi : i < row.length, coordCode row[i] = coordCode c
  have hP (i : ℕ) (hi : i < row.length) (b x : Query) (s : ℕ)
      (hs : s < (t.length + 2) ^ (deg + len.outputDegree))
      (hb : b.eval t s = pos) (hx : x.eval t s = i) :
      (eqQuery (blockRowValue (deg + len.outputDegree) (.reindex j2 b) (.reindex q2 b) x a)
        (.reindex want b)).eval t s = (decide (P i)).toNat := by
    have hj' : (Query.reindex j2 b).eval t s = j := by
      change j2.eval t (b.eval t s) = j; rw [hb, hj]
    have hq' : (Query.reindex q2 b).eval t s = r.val := by
      change q2.eval t (b.eval t s) = r.val; rw [hb, hq]
    have hw' : (Query.reindex want b).eval t s = coordCode c := by
      change want.eval t (b.eval t s) = coordCode c; rw [hb, hw]
    have hs' : s < ((encode q).bits.length + 2) ^ (deg + len.outputDegree) := by
      simpa [t, Input.ofList] using hs
    have hv := (blockRow_exact q (deg + len.outputDegree) j r a (.reindex j2 b) (.reindex q2 b)
      s hs' hj' hq').2 x ⟨i, hi⟩ hx
    have hcc : TerminalSeedTransfer.coordCode row[i] = coordCode row[i] := by
      cases h : row[i].2 <;> simp [TerminalSeedTransfer.coordCode, TerminalSeedTransfer.coordinate,
        TerminalSeedTransfer.axisBit, SerializedSeedNames.coordCode, h]
    rw [eqQuery_eval, hv, hcc, hw']
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp [P, hi]
  have hscan := scanAny_eval deg len
    (fun req idx => eqQuery (blockRowValue (deg + len.outputDegree)
      (.reindex j2 req) (.reindex q2 req) idx a) (.reindex want req))
    t pos row.length (by simpa [t, Input.ofList] using hok) hlen P hP
  rw [inTransferRowQ, hscan]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, P]
  constructor
  · rintro ⟨i, hi, _, heq⟩
    have hce : row[i] = c := coordCode_injective heq
    exact hce ▸ List.getElem_mem hi
  · intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, hi, congrArg coordCode heq⟩

@[no_expose] def gridRowsEdgeSizeQ : Query :=
  .arithAt .mul rowWidthQ rowWidthQ

/-- Closed-form incidence query matching `gridRowsIncidence q hm` for arbitrary native `q`. -/
@[no_expose] def gridRowsIncidenceQ : Query :=
  let deg := gridRowsEdgeSizeQ.outputDegree
  let pos := positionQuery deg
  let u := Query.arithAt .div pos rowWidthQ
  let v := Query.arithAt .mod pos rowWidthQ
  let twoN := Query.arithAt .mul (smallQuery 2) blockSizeQ
  let twoM := Query.arithAt .mul (smallQuery 2) srcM
  let j2 := Query.arithAt .div v twoM
  let c2 := Query.arithAt .mod v twoM
  let q2 := Query.arithAt .div c2 (smallQuery 2)
  let ax2Bit := Query.arithAt .mod c2 (smallQuery 2)
  let kind1 := Query.arithAt .div u blockSizeQ
  let rem1 := Query.arithAt .mod u blockSizeQ
  let j1 := Query.arithAt .div rem1 srcM
  let q1 := Query.arithAt .mod rem1 srcM
  let want := Query.arithAt .add (Query.arithAt .mul (smallQuery 2) q1) kind1
  let transferHit := chooseQuery (eqQuery ax2Bit (smallQuery 0))
    (inTransferRowQ deg j2 q2 want .X) (inTransferRowQ deg j2 q2 want .Z)
  let rotHitX := andQuery (isTSiteQ j2 q1) (andQuery (eqQuery q1 q2) (eqQuery ax2Bit (smallQuery 0)))
  let rotHitZ := andQuery (isTSiteQ j2 q1) (andQuery (eqQuery q1 q2) (eqQuery ax2Bit (smallQuery 1)))
  chooseQuery (lessQuery v twoN)
    (chooseQuery (eqQuery j1 j2)
      (chooseQuery (lessQuery kind1 (smallQuery 2)) transferHit
        (chooseQuery (eqQuery kind1 (smallQuery 2)) rotHitX rotHitZ))
      (smallQuery 0))
    (smallQuery 0)

theorem gridRowsIncidenceQ_eval {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)
    (idx : LinearExitCircuit.Incidence (rowWidth m q.length)) :
    gridRowsIncidenceQ.eval (Input.ofList (encode q).bits) idx.val =
      (gridRowsIncidence q hm idx).toNat := by
  let t := Input.ofList (encode q).bits
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  have hw : 0 < w := by dsimp only [w, rowWidth, N, blockSize]; exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos D) hm)
  have h2m : 0 < 2 * m := by omega
  have hedge : gridRowsEdgeSizeQ.eval t 0 = w * w := by
    change rowWidthQ.eval t 0 * rowWidthQ.eval t 0 = w * w
    rw [rowWidthQ_eval]
  have hcap : w * w < (t.length + 2) ^ gridRowsEdgeSizeQ.outputDegree :=
    hedge ▸ gridRowsEdgeSizeQ.eval_lt t 0
  have hpos_lt : idx.val < (t.length + 2) ^ gridRowsEdgeSizeQ.outputDegree := idx.isLt.trans hcap
  obtain ⟨⟨u, v⟩, rfl⟩ := (finProdFinEquiv : Fin w × Fin w ≃ Fin (w * w)).surjective idx
  have hpair_val : (finProdFinEquiv (u, v)).val = u.val * w + v.val := by
    change v.val + w * u.val = u.val * w + v.val
    rw [Nat.add_comm, Nat.mul_comm]
  have hu_val : (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ).eval t
      (finProdFinEquiv (u, v)).val = u.val := by
    change (positionQuery _).eval t _ / rowWidthQ.eval t _ = u.val
    rw [positionQuery_eval _ _ _ hpos_lt, rowWidthQ_eval, hpair_val, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have hv_val : (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ).eval t
      (finProdFinEquiv (u, v)).val = v.val := by
    change (positionQuery _).eval t _ % rowWidthQ.eval t _ = v.val
    rw [positionQuery_eval _ _ _ hpos_lt, rowWidthQ_eval, hpair_val, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  have h2N : (Query.arithAt .mul (smallQuery 2) blockSizeQ).eval t (finProdFinEquiv (u, v)).val = 2 * N := by
    change (smallQuery 2).eval t _ * blockSizeQ.eval t _ = 2 * N
    rw [smallQuery_eval, blockSizeQ_eval]
  have h2M : (Query.arithAt .mul (smallQuery 2) srcM).eval t (finProdFinEquiv (u, v)).val = 2 * m := by
    change (smallQuery 2).eval t _ * srcM.eval t _ = 2 * m
    rw [smallQuery_eval, srcM_eval]
  rw [gridRowsIncidence_pair, gridRowsIncidenceQ]
  dsimp only
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
    lessQuery_eval, hv_val, h2N]
  by_cases hv : v.val < 2 * N
  · have hv' : v.val < 2 * blockSize m q.length := hv
    simp only [hv, hv', decide_true, Bool.toNat_true, ite_true, dite_true]
    have hj2 : (Query.arithAt .div (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        (Query.arithAt .mul (smallQuery 2) srcM)).eval t (finProdFinEquiv (u, v)).val = v.val / (2 * m) := by
      change _ / _ = _; rw [hv_val, h2M]
    have hc2 : (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        (Query.arithAt .mul (smallQuery 2) srcM)).eval t (finProdFinEquiv (u, v)).val = v.val % (2 * m) := by
      change _ % _ = _; rw [hv_val, h2M]
    have hq2 : (Query.arithAt .div (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        (Query.arithAt .mul (smallQuery 2) srcM)) (smallQuery 2)).eval t (finProdFinEquiv (u, v)).val = v.val % (2 * m) / 2 := by
      change _ / _ = _; rw [hc2, smallQuery_eval]
    have hax2 : (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        (Query.arithAt .mul (smallQuery 2) srcM)) (smallQuery 2)).eval t (finProdFinEquiv (u, v)).val = v.val % (2 * m) % 2 := by
      change _ % _ = _; rw [hc2, smallQuery_eval]
    have hk1 : (Query.arithAt .div (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        blockSizeQ).eval t (finProdFinEquiv (u, v)).val = u.val / N := by
      change _ / _ = _; rw [hu_val, blockSizeQ_eval]
    have hrem1 : (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        blockSizeQ).eval t (finProdFinEquiv (u, v)).val = u.val % N := by
      change _ % _ = _; rw [hu_val, blockSizeQ_eval]
    have hj1 : (Query.arithAt .div (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        blockSizeQ) srcM).eval t (finProdFinEquiv (u, v)).val = u.val % N / m := by
      change _ / _ = _; rw [hrem1, srcM_eval]
    have hq1 : (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
        blockSizeQ) srcM).eval t (finProdFinEquiv (u, v)).val = u.val % N % m := by
      change _ % _ = _; rw [hrem1, srcM_eval]
    rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval, hj1, hj2]
    by_cases hjeq : u.val % N / m = v.val / (2 * m)
    · have hjeq' : u.val % blockSize m q.length / m = v.val / (2 * m) := hjeq
      simp only [hjeq, hjeq', decide_true, Bool.toNat_true, ite_true]
      let q1Fin : Fin m := ⟨u.val % N % m, Nat.mod_lt _ hm⟩
      let q2Fin : Fin m := ⟨v.val % (2 * m) / 2, by have := Nat.mod_lt v.val h2m; omega⟩
      let j2Fin : Fin (D + 1) := ⟨v.val / (2 * m), (Nat.div_lt_iff_lt_mul h2m).mpr (by dsimp only [N, blockSize] at hv; linarith)⟩
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
        lessQuery_eval, hk1, smallQuery_eval]
      by_cases hklt : u.val / N < 2
      · simp only [hklt, decide_true, Bool.toNat_true, ite_true]
        have hk01 : u.val / N = 0 ∨ u.val / N = 1 :=
          (fun k (hk : k < 2) => by omega) (u.val / N) hklt
        rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
          eqQuery_eval, hax2, smallQuery_eval]
        have hpos_bits : (finProdFinEquiv (u, v)).val < ((encode q).bits.length + 2) ^ gridRowsEdgeSizeQ.outputDegree := by
          simpa [t, Input.ofList] using hpos_lt
        rcases hk01 with hk0 | hk0
        · have hk0' : u.val / blockSize m q.length = 0 := hk0
          simp only [hk0', ite_true]
          have hwant : (Query.arithAt .add (Query.arithAt .mul (smallQuery 2)
              (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                blockSizeQ) srcM))
              (Query.arithAt .div (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                blockSizeQ)).eval t (finProdFinEquiv (u, v)).val = coordCode (q1Fin, .X) := by
            change (smallQuery 2).eval t _ * _ + _ = 2 * q1Fin.val + 0
            rw [smallQuery_eval, hq1, hk1, hk0]
          by_cases hax : v.val % (2 * m) % 2 = 0
          · simp only [hax, decide_true, Bool.toNat_true, ite_true]
            exact inTransferRowQ_eval q _ _ _ _ .X _ (v.val / (2 * m)) q2Fin (q1Fin, .X)
              hpos_bits hj2 hq2 hwant
          · simp only [hax, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
            exact inTransferRowQ_eval q _ _ _ _ .Z _ (v.val / (2 * m)) q2Fin (q1Fin, .X)
              hpos_bits hj2 hq2 hwant
        · have hk0' : u.val / blockSize m q.length = 1 := hk0
          simp only [hk0', show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
          have hwant : (Query.arithAt .add (Query.arithAt .mul (smallQuery 2)
              (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                blockSizeQ) srcM))
              (Query.arithAt .div (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                blockSizeQ)).eval t (finProdFinEquiv (u, v)).val = coordCode (q1Fin, .Z) := by
            change (smallQuery 2).eval t _ * _ + _ = 2 * q1Fin.val + 1
            rw [smallQuery_eval, hq1, hk1, hk0]
          by_cases hax : v.val % (2 * m) % 2 = 0
          · simp only [hax, decide_true, Bool.toNat_true, ite_true]
            exact inTransferRowQ_eval q _ _ _ _ .X _ (v.val / (2 * m)) q2Fin (q1Fin, .Z)
              hpos_bits hj2 hq2 hwant
          · simp only [hax, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
            exact inTransferRowQ_eval q _ _ _ _ .Z _ (v.val / (2 * m)) q2Fin (q1Fin, .Z)
              hpos_bits hj2 hq2 hwant
      · simp only [hklt, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
        have hne0 : u.val / blockSize m q.length ≠ 0 :=
          (fun k (hk : ¬ k < 2) => (by omega : k ≠ 0)) (u.val / N) hklt
        have hne1 : u.val / blockSize m q.length ≠ 1 :=
          (fun k (hk : ¬ k < 2) => (by omega : k ≠ 1)) (u.val / N) hklt
        rw [ite_eq_right hne0, ite_eq_right hne1]
        have hT := isTSiteQ_eval q _ _ (finProdFinEquiv (u, v)).val j2Fin q1Fin hj2 hq1
        have hTiff : isTSiteBit q j2Fin q1Fin = true ↔
            v.val / (2 * m) < q.length ∧ (ordinaryBlock q (v.val / (2 * m))).rotation q1Fin = .T := by
          rw [isTSiteBit_eq_true_iff]
          constructor
          · rintro ⟨hlt, hrot⟩; exact ⟨hlt, by rw [ordinaryBlock, dite_eq_left hlt]; exact hrot⟩
          · rintro ⟨hlt, hrot⟩; rw [ordinaryBlock, dite_eq_left hlt] at hrot; exact ⟨hlt, hrot⟩
        have hqeq : (eqQuery (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .div (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
              blockSizeQ) srcM)
            (Query.arithAt .div (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
              (Query.arithAt .mul (smallQuery 2) srcM)) (smallQuery 2))).eval t (finProdFinEquiv (u, v)).val =
            (decide (q1Fin = q2Fin)).toNat := by
          rw [eqQuery_eval, hq1, hq2]
          apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
          simp [q1Fin, q2Fin, Fin.ext_iff]
        rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
          eqQuery_eval, hk1, smallQuery_eval]
        by_cases hk2 : u.val / N = 2
        · have hk2' : u.val / blockSize m q.length = 2 := hk2
          simp only [hk2, hk2', decide_true, Bool.toNat_true, ite_true]
          have hax0 : (eqQuery (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                (Query.arithAt .mul (smallQuery 2) srcM)) (smallQuery 2)) (smallQuery 0)).eval t (finProdFinEquiv (u, v)).val =
              (decide ((if v.val % (2 * m) % 2 = 0 then Seed.Axis.X else Seed.Axis.Z) = .X)).toNat := by
            rw [eqQuery_eval, hax2, smallQuery_eval]
            by_cases h : v.val % (2 * m) % 2 = 0 <;> simp [h]
          rw [andQuery_eval hT (andQuery_eval hqeq hax0)]
          apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
          simp [hTiff, and_assoc, q1Fin, q2Fin, N, D, Fin.ext_iff]
        · have hk2' : u.val / blockSize m q.length ≠ 2 := hk2
          simp only [hk2, hk2', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
          have hax1 : (eqQuery (Query.arithAt .mod (Query.arithAt .mod (Query.arithAt .mod (positionQuery gridRowsEdgeSizeQ.outputDegree) rowWidthQ)
                (Query.arithAt .mul (smallQuery 2) srcM)) (smallQuery 2)) (smallQuery 1)).eval t (finProdFinEquiv (u, v)).val =
              (decide ((if v.val % (2 * m) % 2 = 0 then Seed.Axis.X else Seed.Axis.Z) = .Z)).toNat := by
            rw [eqQuery_eval, hax2, smallQuery_eval]
            have hmod2 := Nat.mod_lt (v.val % (2 * m)) (by decide : 0 < 2)
            by_cases h : v.val % (2 * m) % 2 = 0
            · simp [h]
            · have h1 : v.val % (2 * m) % 2 = 1 := by omega
              simp [h1]
          rw [andQuery_eval hT (andQuery_eval hqeq hax1)]
          apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
          simp [hTiff, and_assoc, q1Fin, q2Fin, N, D, Fin.ext_iff]
    · have hjeq' : u.val % blockSize m q.length / m ≠ v.val / (2 * m) := hjeq
      simp only [hjeq, hjeq', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false, smallQuery_eval]
  · have hv' : ¬ v.val < 2 * blockSize m q.length := hv
    simp only [hv, hv', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false, dite_false, smallQuery_eval]

/-- Closed-form wire routing query for `gridRowsRoute q hm`. -/
@[no_expose] def gridRowsRoutePort (idx : Query) : Query :=
  let w := rowWidthQ
  let twoW := Query.arithAt .add w w
  let fullW := Query.arithAt .add twoW (.arithAt .mul w w)
  let twoN := Query.arithAt .mul (smallQuery 2) blockSizeQ
  let twoM := Query.arithAt .mul (smallQuery 2) srcM
  let kind := Query.arithAt .div idx blockSizeQ
  let rem := Query.arithAt .mod idx blockSizeQ
  let j := Query.arithAt .div rem srcM
  let r := Query.arithAt .mod rem srcM
  let readAddr :=
    chooseQuery (eqQuery kind (smallQuery 0)) (choiInAddrQ j r)
      (chooseQuery (eqQuery kind (smallQuery 1)) (entryAddrQ j r)
        (chooseQuery (eqQuery kind (smallQuery 2)) (tInAddrQ j r)
          (chooseQuery (isTSiteQ j r) (choiOutAddrQ j r) (dummyReadAddrQ j r))))
  let k := Query.arithAt .sub idx w
  let tgtAddr :=
    chooseQuery (lessQuery k twoN)
      (sourceAddrQ (Query.arithAt .div k twoM) (Query.arithAt .mod k twoM))
      (dummyTargetAddrQ (Query.arithAt .sub k twoN))
  let workAddr := parityWorkAddrQ (Query.arithAt .sub idx twoW)
  chooseQuery (lessQuery idx w) readAddr
    (chooseQuery (lessQuery idx twoW) tgtAddr
      (chooseQuery (lessQuery idx fullW) workAddr (smallQuery 0)))

/-- Uniform 5-clock shift-parity rows emitter. -/
@[no_expose] def nativeSeedRowsEmit : Transducer :=
  routeCircuit (LinearExitEmit.emitWrite rowWidthQ gridRowsIncidenceQ) gridWidthQ gridRowsRoutePort

theorem nativeSeedRowsEmit_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    CircuitCode.read (nativeSeedRowsEmit.output (Input.ofList (encode q).bits)).toList =
      some ⟨gridWidth m q.length, gridRowsProg q hm⟩ := by
  let t := Input.ofList (encode q).bits
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos D) hm
  have h2m : 0 < 2 * m := by omega
  have hwrite_read : CircuitCode.read ((LinearExitEmit.emitWrite rowWidthQ gridRowsIncidenceQ).output t).toList =
      some ⟨LinearExitCircuit.width w, LinearExitCircuit.write (gridRowsIncidence q hm)⟩ := by
    have hrw : rowWidthQ.eval t 0 = w := rowWidthQ_eval q 0
    have h := LinearExitEmit.emitWrite_read rowWidthQ gridRowsIncidenceQ t
      (fun j => gridRowsIncidence q hm (j.cast (congrArg (fun x => x * x) hrw)))
      (fun j => by simpa only [Fin.val_cast] using gridRowsIncidenceQ_eval q hm (j.cast (congrArg (fun x => x * x) hrw)))
    revert h
    generalize rowWidthQ.eval t 0 = w' at hrw
    subst hrw
    intro h
    exact h
  obtain ⟨clocks, hbytes, hdec⟩ := decodedWidthSource _ t _ hwrite_read
  let c : CircuitCode := ⟨LinearExitCircuit.width w, clocks⟩
  let addr (x : ℕ) : ℕ :=
    if h : x < LinearExitCircuit.width w then (gridRowsRouteFun q hm ⟨x, h⟩).val else 0
  have hperm (idxQ : Query) (pos : ℕ) :
      (gridRowsRoutePort idxQ).eval t pos = addr (idxQ.eval t pos) := by
    let x := idxQ.eval t pos
    have hwQ : rowWidthQ.eval t pos = w := rowWidthQ_eval q pos
    have h2wQ : (Query.arithAt .add rowWidthQ rowWidthQ).eval t pos = w + w := by
      change rowWidthQ.eval t pos + rowWidthQ.eval t pos = w + w; rw [hwQ]
    have hfullQ : (Query.arithAt .add (Query.arithAt .add rowWidthQ rowWidthQ)
        (.arithAt .mul rowWidthQ rowWidthQ)).eval t pos = LinearExitCircuit.width w := by
      change (rowWidthQ.eval t pos + rowWidthQ.eval t pos) + rowWidthQ.eval t pos * rowWidthQ.eval t pos = _
      rw [hwQ]
    rw [gridRowsRoutePort]
    rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval, hwQ]
    by_cases h1 : x < w
    · have hlt : x < LinearExitCircuit.width w := by unfold LinearExitCircuit.width; omega
      simp only [x, h1, decide_true, Bool.toNat_true, ite_true]
      rw [show addr x = (gridRowsRouteFun q hm ⟨x, hlt⟩).val from dite_eq_left hlt]
      unfold gridRowsRouteFun; dsimp only
      rw [dite_eq_left h1]
      let j : Fin (D + 1) := ⟨x % N / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt x hN)⟩
      let r : Fin m := ⟨x % N % m, Nat.mod_lt _ hm⟩
      have hkind : (Query.arithAt .div idxQ blockSizeQ).eval t pos = x / N := by
        change idxQ.eval t pos / blockSizeQ.eval t pos = _; rw [blockSizeQ_eval]
      have hrem : (Query.arithAt .mod idxQ blockSizeQ).eval t pos = x % N := by
        change idxQ.eval t pos % blockSizeQ.eval t pos = _; rw [blockSizeQ_eval]
      have hjQ : (Query.arithAt .div (Query.arithAt .mod idxQ blockSizeQ) srcM).eval t pos = j.val := by
        change _ / srcM.eval t pos = _; rw [hrem, srcM_eval]
      have hrQ : (Query.arithAt .mod (Query.arithAt .mod idxQ blockSizeQ) srcM).eval t pos = r.val := by
        change _ % srcM.eval t pos = _; rw [hrem, srcM_eval]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
        eqQuery_eval, hkind, smallQuery_eval]
      by_cases hk0 : x / N = 0
      · have hk0' : x / blockSize m q.length = 0 := hk0
        simp only [hk0, hk0', decide_true, Bool.toNat_true, ite_true]
        exact choiInAddrQ_eval q _ _ pos j r hjQ hrQ
      · have hk0' : x / blockSize m q.length ≠ 0 := hk0
        simp only [hk0, hk0', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
        rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
          eqQuery_eval, hkind, smallQuery_eval]
        by_cases hk1 : x / N = 1
        · have hk1' : x / blockSize m q.length = 1 := hk1
          simp only [hk1, hk1', decide_true, Bool.toNat_true, ite_true]
          exact entryAddrQ_eval q _ _ pos j r hjQ hrQ
        · have hk1' : x / blockSize m q.length ≠ 1 := hk1
          simp only [hk1, hk1', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
          rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
            eqQuery_eval, hkind, smallQuery_eval]
          by_cases hk2 : x / N = 2
          · have hk2' : x / blockSize m q.length = 2 := hk2
            simp only [hk2, hk2', decide_true, Bool.toNat_true, ite_true]
            exact tInAddrQ_eval q _ _ pos j r hjQ hrQ
          · have hk2' : x / blockSize m q.length ≠ 2 := hk2
            simp only [hk2, hk2', decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
            have hT := isTSiteQ_eval q _ _ pos j r hjQ hrQ
            rw [chooseQuery_eval _ _ _ _ _ (by rw [hT]; exact Bool.toNat_le _), hT]
            cases hb : isTSiteBit q j r
            · simp only [Bool.toNat_false, Nat.zero_ne_one, ite_false, Bool.false_eq_true]
              exact dummyReadAddrQ_eval q _ _ pos j r hjQ hrQ
            · simp only [Bool.toNat_true, ite_true]
              exact choiOutAddrQ_eval q _ _ pos j r hjQ hrQ
    · simp only [x, h1, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
        lessQuery_eval, h2wQ]
      by_cases h2 : x < w + w
      · have hlt : x < LinearExitCircuit.width w := by unfold LinearExitCircuit.width; omega
        simp only [x, h2, decide_true, Bool.toNat_true, ite_true]
        rw [show addr x = (gridRowsRouteFun q hm ⟨x, hlt⟩).val from dite_eq_left hlt]
        unfold gridRowsRouteFun; dsimp only
        rw [dite_eq_right h1, dite_eq_left h2]
        have hkQ : (Query.arithAt .sub idxQ rowWidthQ).eval t pos = x - w := by
          change idxQ.eval t pos - rowWidthQ.eval t pos = _; rw [hwQ]
        have h2N : (Query.arithAt .mul (smallQuery 2) blockSizeQ).eval t pos = 2 * N := by
          change (smallQuery 2).eval t pos * blockSizeQ.eval t pos = _; rw [smallQuery_eval, blockSizeQ_eval]
        have h2M : (Query.arithAt .mul (smallQuery 2) srcM).eval t pos = 2 * m := by
          change (smallQuery 2).eval t pos * srcM.eval t pos = _; rw [smallQuery_eval, srcM_eval]
        rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
          lessQuery_eval, hkQ, h2N]
        by_cases hk : x - w < 2 * N
        · have hk' : x - rowWidth m q.length < 2 * blockSize m q.length := hk
          simp only [hk, decide_true, Bool.toNat_true, ite_true]
          rw [dite_eq_left hk']
          let j : Fin (D + 1) := ⟨(x - w) / (2 * m), (Nat.div_lt_iff_lt_mul h2m).mpr (by dsimp only [N, blockSize] at hk; linarith)⟩
          let r : Fin m := ⟨(x - w) % (2 * m) / 2, by have := Nat.mod_lt (x - w) h2m; omega⟩
          let ax : Seed.Axis := if (x - w) % (2 * m) % 2 = 0 then .X else .Z
          have hc_eq : coordCode (r, ax) = (x - w) % (2 * m) := by
            have hcc : ∀ c (hc : c < 2 * m),
                coordCode ((⟨c / 2, by omega⟩ : Fin m), if c % 2 = 0 then .X else .Z) = c := by
              intro c hc; by_cases he : c % 2 = 0 <;> simp [coordCode, he] <;> omega
            exact hcc _ (Nat.mod_lt (x - w) h2m)
          exact sourceAddrQ_eval q _ _ pos j (r, ax)
            (by change _ / _ = _; rw [hkQ, h2M])
            (by change _ % _ = _; rw [hkQ, h2M, hc_eq])
        · have hk' : ¬ x - rowWidth m q.length < 2 * blockSize m q.length := hk
          simp only [hk, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
          rw [dite_eq_right hk']
          let di : Fin (2 * N) := ⟨x - w - 2 * N, by dsimp only [w, rowWidth, N] at h2 hk ⊢; omega⟩
          exact dummyTargetAddrQ_eval q _ pos di
            (by change _ - _ = _; rw [hkQ, h2N])
      · simp only [x, h2, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
        rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
          lessQuery_eval, hfullQ]
        by_cases h3 : x < LinearExitCircuit.width w
        · simp only [x, h3, decide_true, Bool.toNat_true, ite_true]
          rw [show addr x = (gridRowsRouteFun q hm ⟨x, h3⟩).val from dite_eq_left h3]
          unfold gridRowsRouteFun; dsimp only
          rw [dite_eq_right h1, dite_eq_right h2]
          let wi : Fin (w * w) := ⟨x - (w + w), by unfold LinearExitCircuit.width at h3; omega⟩
          exact parityWorkAddrQ_eval q _ pos wi
            (by change idxQ.eval t pos - _ = _; rw [h2wQ])
        · simp only [x, h3, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false, smallQuery_eval]
          change 0 = addr x
          dsimp only [addr]
          rw [dite_eq_right h3]
  exact routeCircuit_read _ gridWidthQ gridRowsRoutePort t c (gridWidth m D) addr
    (LinearExitCircuit.write (gridRowsIncidence q hm)) (gridRowsRoute q hm) hbytes
    (gridWidthQ_eval q) hperm
    (fun j _ => by
      dsimp only [addr]
      split_ifs with h
      · exact (gridRowsRouteFun q hm ⟨j, h⟩).isLt.le
      · exact Nat.zero_le _)
    (fun j => dite_eq_left j.isLt)
    hdec

/-! ## Stage 4: 7-clock exit emitter (`nativeSeedAfterEmit`) -/

/-- Uniform 7-clock exit emitter (`CZ(wZ, cOut)`, `CNOT(wX, cOut)`, `SWAP(cOut, data)`). -/
@[no_expose] def nativeSeedAfterEmit : Transducer :=
  let r := positionQuery srcM.outputDegree
  let wZ := writeAddrQ srcD (.arithAt .add (.arithAt .mul (smallQuery 2) r) (smallQuery 1))
  let wX := writeAddrQ srcD (.arithAt .mul (smallQuery 2) r)
  let cOut := choiOutAddrQ srcD r
  serialGen (emitCzProgram gridWidthQ srcM (smallQuery 1) wZ cOut)
    (serialGen (emitCnotClock gridWidthQ srcM (smallQuery 1) wX cOut)
      (serialGen (emitCnotClock gridWidthQ srcM (smallQuery 1) cOut r)
        (serialGen (emitCnotClock gridWidthQ srcM (smallQuery 1) r cOut)
          (emitCnotClock gridWidthQ srcM (smallQuery 1) cOut r))))

theorem nativeSeedAfterEmit_read {m : ℕ} (q : Program (Fin m)) :
    ∃ p' : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (nativeSeedAfterEmit.output (Input.ofList (encode q).bits)).toList = some ⟨_, p'⟩ ∧
      depth p' = 7 ∧
      ∀ ψ, run p' ψ = run (gridAfterProg q) ψ := by
  let t := Input.ofList (encode q).bits
  let D := q.length
  let W := gridWidth m D
  have hm_eval : srcM.eval t 0 = m := srcM_eval q 0
  have hcap : m < (t.length + 2) ^ srcM.outputDegree := hm_eval ▸ srcM.eval_lt t 0
  have hrQ (r : Fin m) : (positionQuery srcM.outputDegree).eval t r.val = r.val :=
    positionQuery_eval _ _ _ (r.isLt.trans hcap)
  let wZFin (r : Fin m) : Fin W := writeWire m D (Fin.last D) (r, .Z)
  let wXFin (r : Fin m) : Fin W := writeWire m D (Fin.last D) (r, .X)
  let cOutFin (r : Fin m) : Fin W := choiOutWire m D (Fin.last D) r
  let datFin (r : Fin m) : Fin W := dataWire m D r
  have hwZ_eq (r : Fin m) : wZFin r = coreToGrid q (coreAfterEmb q r 0) :=
    Fin.ext (by simp [wZFin, coreAfterEmb, coreToGrid, coreToGridFun, chainWireToGrid, writeWire, Fin.last, ofOrdinary_tDepth, D])
  have hwX_eq (r : Fin m) : wXFin r = coreToGrid q (coreAfterEmb q r 1) :=
    Fin.ext (by simp [wXFin, coreAfterEmb, coreToGrid, coreToGridFun, chainWireToGrid, writeWire, Fin.last, ofOrdinary_tDepth, D])
  have hcOut_eq (r : Fin m) : cOutFin r = coreToGrid q (coreAfterEmb q r 2) :=
    Fin.ext (by simp [cOutFin, coreAfterEmb, coreToGrid, coreToGridFun, choiOutWire, Fin.last, ofOrdinary_tDepth, D])
  have hdat_eq (r : Fin m) : datFin r = coreToGrid q (coreAfterEmb q r 3) := rfl
  have hne02 (r : Fin m) (_ : true = true) : wZFin r ≠ cOutFin r := fun h => by
    rw [hwZ_eq, hcOut_eq] at h
    have := (coreAfterEmb q r).injective ((coreToGrid q).injective h); exact absurd this (by decide)
  have hne12 (r : Fin m) (_ : true = true) : wXFin r ≠ cOutFin r := fun h => by
    rw [hwX_eq, hcOut_eq] at h
    have := (coreAfterEmb q r).injective ((coreToGrid q).injective h); exact absurd this (by decide)
  have hne23 (r : Fin m) (_ : true = true) : cOutFin r ≠ datFin r := fun h => by
    rw [hcOut_eq, hdat_eq] at h
    have := (coreAfterEmb q r).injective ((coreToGrid q).injective h); exact absurd this (by decide)
  have hne32 (r : Fin m) (_ : true = true) : datFin r ≠ cOutFin r := fun h => by
    rw [hdat_eq, hcOut_eq] at h
    have := (coreAfterEmb q r).injective ((coreToGrid q).injective h); exact absurd this (by decide)
  have hwZ_eval (r : Fin m) (_ : true = true) :
      (writeAddrQ srcD (.arithAt .add (.arithAt .mul (smallQuery 2) (positionQuery srcM.outputDegree))
        (smallQuery 1))).eval t r.val = (wZFin r).val :=
    writeAddrQ_eval q srcD _ r.val (Fin.last D) (r, .Z) (srcD_eval q r.val)
      (by change (smallQuery 2).eval t r.val * _ + (smallQuery 1).eval t r.val = 2 * r.val + 1
          rw [smallQuery_eval, smallQuery_eval, hrQ r])
  have hwX_eval (r : Fin m) (_ : true = true) :
      (writeAddrQ srcD (.arithAt .mul (smallQuery 2) (positionQuery srcM.outputDegree))).eval t r.val =
        (wXFin r).val :=
    writeAddrQ_eval q srcD _ r.val (Fin.last D) (r, .X) (srcD_eval q r.val)
      (by change (smallQuery 2).eval t r.val * _ = 2 * r.val; rw [smallQuery_eval, hrQ r])
  have hcOut_eval (r : Fin m) (_ : true = true) :
      (choiOutAddrQ srcD (positionQuery srcM.outputDegree)).eval t r.val = (cOutFin r).val :=
    choiOutAddrQ_eval q srcD _ r.val (Fin.last D) r (srcD_eval q r.val) (hrQ r)
  have hdat_eval (r : Fin m) (_ : true = true) :
      (positionQuery srcM.outputDegree).eval t r.val = (datFin r).val := hrQ r
  have hgridLen : (gridAfterProg q).length = 7 := gridAfterProg_depth q
  have hcoreLen : (coreAfterProg q).length = 7 := coreAfterProg_depth q
  let L (k : Fin 7) : Layer (Fin W) := (gridAfterProg q)[k.val]'(by omega)
  have hprog_eq : gridAfterProg q = [L 0, L 1, L 2, L 3, L 4, L 5, L 6] := by
    apply List.ext_getElem (by simp [hgridLen])
    intro i hi _
    have hi7 : i < 7 := by omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hL_gates (k : Fin 7) (g0 : Gate (Fin 4))
      (hk : Relay.afterMember.getD k.val idle = ⟨[g0], by simp⟩) :
      (L k).gates = (List.finRange m).map fun r => g0.rename ((coreAfterEmb q r).trans (coreToGrid q)) := by
    dsimp only [L]
    simp only [gridAfterProg, coreAfterProg, List.getElem_map, List.getElem_finRange, Layer.rename,
      familyLayer, Fin.val_cast, hk, List.map_cons, List.map_nil,
      flatMap_singleton_eq_map, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro r _
    exact Manuscript.Pair.gate_rename_rename (coreAfterEmb q r) (coreToGrid q) g0
  have hcz := emitCzProgram_read gridWidthQ srcM (smallQuery 1) _ _ t (L 0) (L 1) (L 2)
    (fun _ => true) wZFin cOutFin hne02 (gridWidthQ_eval q 0) hm_eval
    (fun _ => smallQuery_eval _ _ _) hwZ_eval hcOut_eval
    (by
      rw [hL_gates 0 (Gate.H 2) rfl]
      simp only [ite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply,
        ← hcOut_eq]
      exact List.Perm.refl _)
    (by
      rw [hL_gates 1 (Gate.cnot 0 2 (by decide)) rfl]
      simp only [dite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply]
      apply List.Perm.of_eq; apply List.map_congr_left; intro r _
      simp only [Gate.cnot.injEq]; exact ⟨hwZ_eq r, hcOut_eq r⟩)
    (by
      rw [hL_gates 2 (Gate.H 2) rfl]
      simp only [ite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply,
        ← hcOut_eq]
      exact List.Perm.refl _)
  have hc3 := emitCnotClock_read gridWidthQ srcM (smallQuery 1) _ _ t (L 3)
    (fun _ => true) wXFin cOutFin hne12 (gridWidthQ_eval q 0) hm_eval
    (fun _ => smallQuery_eval _ _ _) hwX_eval hcOut_eval
    (by
      rw [hL_gates 3 (Gate.cnot 1 2 (by decide)) rfl]
      simp only [dite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply]
      apply List.Perm.of_eq; apply List.map_congr_left; intro r _
      simp only [Gate.cnot.injEq]; exact ⟨hwX_eq r, hcOut_eq r⟩)
  have hc4 := emitCnotClock_read gridWidthQ srcM (smallQuery 1) _ _ t (L 4)
    (fun _ => true) cOutFin datFin hne23 (gridWidthQ_eval q 0) hm_eval
    (fun _ => smallQuery_eval _ _ _) hcOut_eval hdat_eval
    (by
      rw [hL_gates 4 (Gate.cnot 2 3 (by decide)) rfl]
      simp only [dite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply]
      apply List.Perm.of_eq; apply List.map_congr_left; intro r _
      simp only [Gate.cnot.injEq]; exact ⟨hcOut_eq r, hdat_eq r⟩)
  have hc5 := emitCnotClock_read gridWidthQ srcM (smallQuery 1) _ _ t (L 5)
    (fun _ => true) datFin cOutFin hne32 (gridWidthQ_eval q 0) hm_eval
    (fun _ => smallQuery_eval _ _ _) hdat_eval hcOut_eval
    (by
      rw [hL_gates 5 (Gate.cnot 3 2 (by decide)) rfl]
      simp only [dite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply]
      apply List.Perm.of_eq; apply List.map_congr_left; intro r _
      simp only [Gate.cnot.injEq]; exact ⟨hdat_eq r, hcOut_eq r⟩)
  have hc6 := emitCnotClock_read gridWidthQ srcM (smallQuery 1) _ _ t (L 6)
    (fun _ => true) cOutFin datFin hne23 (gridWidthQ_eval q 0) hm_eval
    (fun _ => smallQuery_eval _ _ _) hcOut_eval hdat_eval
    (by
      rw [hL_gates 6 (Gate.cnot 2 3 (by decide)) rfl]
      simp only [dite_true, flatMap_singleton_eq_map, Gate.rename, Function.Embedding.trans_apply]
      apply List.Perm.of_eq; apply List.map_congr_left; intro r _
      simp only [Gate.cnot.injEq]; exact ⟨hcOut_eq r, hdat_eq r⟩)
  have h56 := serialGen_equiv_read _ _ t [L 5] [L 6]
    (by obtain ⟨l, a, b, c⟩ := hc5; exact ⟨[l], a, b, c⟩)
    (by obtain ⟨l, a, b, c⟩ := hc6; exact ⟨[l], a, b, c⟩)
  have h46 := serialGen_equiv_read _ _ t [L 4] [L 5, L 6]
    (by obtain ⟨l, a, b, c⟩ := hc4; exact ⟨[l], a, b, c⟩) h56
  have h36 := serialGen_equiv_read _ _ t [L 3] [L 4, L 5, L 6]
    (by obtain ⟨l, a, b, c⟩ := hc3; exact ⟨[l], a, b, c⟩) h46
  obtain ⟨p', hread, hdep, hact⟩ := serialGen_equiv_read _ _ t [L 0, L 1, L 2] [L 3, L 4, L 5, L 6]
    hcz h36
  refine ⟨p', hread, by simpa [depth] using hdep, fun ψ => ?_⟩
  rw [hact ψ]
  exact congrArg (fun p => run p ψ) hprog_eq.symm

end

end DepthReduction.Uniform.NativeSeedUniform
