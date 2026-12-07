module

public import DepthReduction.Uniform.CompactFixedMergeExterior
public import DepthReduction.Uniform.TerminalMergeFixedCompiler

/-! # Constant-depth-per-round fixed merge compiler

Composes the constant-depth compact merge prefix (`≤ 65 + catDepth 12` clocks)
and 22-clock clean compact suffix around the framed recursive child, routing
the suffix's clean scratch past the child's retained transcript so that every
merge round adds at most `90 + Manuscript.Pair.catDepth 12` clocks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Manuscript.Pair
  Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalMergeSchedule
  TerminalMergeBanks TerminalOrdinaryElimination TerminalRetainedChain TerminalCompose
  TerminalMergeChildElimination TerminalSeedSerialize SerializedCircuitSerial
  SerializedCircuitRoute ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Merge.decRes

/-! ## Routing the clean compact suffix past a retained child transcript -/

/-- Route `[0, n)` in place and move the suffix's clean scratch `[n, S)` to
`[T, T + (S - n))`, completely disjoint from `[n, T)`. -/
def suffixRouteAddr (n T S j : ℕ) : ℕ :=
  if j < n then j else if j < S then T + (j - n) else 0

@[no_expose] def suffixRoutePort (baseW firstW sufW j : Query) : Query :=
  chooseQuery (lessQuery j baseW) j
    (chooseQuery (lessQuery j sufW)
      (firstW.arithAt .add (j.arithAt .sub baseW))
      (smallQuery 0))

theorem suffixRouteAddr_bound {n T S : ℕ} (hT : n ≤ T) (j : ℕ) :
    suffixRouteAddr n T S j ≤ T + (S - n) := by
  unfold suffixRouteAddr
  split
  · omega
  · split <;> omega

/-- Embedding realizing `suffixRouteAddr` on `Fin S`. -/
def suffixRouteEmb {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) : Fin S ↪ Fin (T + (S - n)) where
  toFun j := ⟨if j.val < n then j.val else T + (j.val - n), by
    have hj := j.isLt
    split <;> omega⟩
  inj' a b eq := by
    have hval := congrArg Fin.val eq
    dsimp only at hval
    apply Fin.ext
    by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
      simp only [ha, hb, ite_true, ite_false] at hval <;> omega

@[simp] theorem suffixRouteEmb_val {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) (j : Fin S) :
    (suffixRouteEmb hT hS j).val = if j.val < n then j.val else T + (j.val - n) := rfl

theorem suffixRouteAddr_emb {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) (j : Fin S) :
    suffixRouteAddr n T S j.val = (suffixRouteEmb hT hS j).val := by
  have hj := j.isLt
  rw [suffixRouteAddr, suffixRouteEmb_val]
  by_cases h : j.val < n <;> simp [h, hj]

/-- Decomposition of `Fin (T + (S - n))` into the suffix's routed wires (`Fin S`)
and the untouched middle/transcript interval `[n, T)` (`Fin (T - n)`). -/
def suffixSplitEquiv {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) :
    Fin S ⊕ Fin (T - n) ≃ Fin (T + (S - n)) where
  toFun
    | .inl j => suffixRouteEmb hT hS j
    | .inr k => ⟨n + k.val, by have hk := k.isLt; omega⟩
  invFun x :=
    if h1 : x.val < n then .inl ⟨x.val, by omega⟩
    else if h2 : x.val < T then .inr ⟨x.val - n, by omega⟩
    else .inl ⟨n + (x.val - T), by have hx := x.isLt; omega⟩
  left_inv v := by
    rcases v with j | k
    · by_cases hj : j.val < n
      · have h1 : (suffixRouteEmb hT hS j).val < n := by rw [suffixRouteEmb_val, ite_eq_left hj]; exact hj
        simp only [h1, dite_true]
        apply congrArg Sum.inl
        apply Fin.ext
        rw [suffixRouteEmb_val, ite_eq_left hj]
      · have hjS := j.isLt
        have hval : (suffixRouteEmb hT hS j).val = T + (j.val - n) := by
          rw [suffixRouteEmb_val, ite_eq_right hj]
        have hnot1 : ¬ (suffixRouteEmb hT hS j).val < n := by omega
        have hnot2 : ¬ (suffixRouteEmb hT hS j).val < T := by omega
        simp only [hnot1, hnot2, dite_false]
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp only
        omega
    · have hk := k.isLt
      have hnot1 : ¬ n + k.val < n := by omega
      have h2 : n + k.val < T := by omega
      simp only [hnot1, dite_false, h2, dite_true]
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp only
      omega
  right_inv x := by
    have hx := x.isLt
    by_cases h1 : x.val < n
    · simp only [h1, dite_true]
      apply Fin.ext
      rw [suffixRouteEmb_val]
      simp [h1]
    · by_cases h2 : x.val < T
      · simp only [h1, dite_false, h2, dite_true]
        apply Fin.ext; dsimp only; omega
      · simp only [h1, h2, dite_false]
        apply Fin.ext
        rw [suffixRouteEmb_val]
        have hnot : ¬ n + (x.val - T) < n := by omega
        simp only [hnot, ite_false]
        omega

@[simp] theorem suffixSplitEquiv_inl {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) (j : Fin S) :
    suffixSplitEquiv hT hS (.inl j) = suffixRouteEmb hT hS j := rfl

@[simp] theorem suffixSplitEquiv_inr {n T S : ℕ} (hT : n ≤ T) (hS : n ≤ S) (k : Fin (T - n)) :
    suffixSplitEquiv hT hS (.inr k) = ⟨n + k.val, by have hk := k.isLt; omega⟩ := rfl

/-- Routing a clean-scratch suffix via `suffixRouteEmb` leaves the child's
trailing transcript and intermediate zero padding completely untouched. -/
theorem suffixRoute_clean_withTranscript {n M r T S : ℕ}
    (hM : n ≤ M) (hMT : M + r ≤ T) (hS : n ≤ S)
    (q : Program (Fin S)) (α φ : Ket (Fin n)) (records : Ket (Fin r))
    (act : run q (cleanPrefix hS α) = cleanPrefix hS φ) :
    let hT : n ≤ T := hM.trans ((Nat.le_add_right M r).trans hMT)
    let up : T ≤ T + (S - n) := Nat.le_add_right T (S - n)
    run (q.map (Layer.rename (suffixRouteEmb hT hS)))
      (cleanPrefix up (cleanPrefix hMT (withTranscript (cleanPrefix hM α) records))) =
    cleanPrefix up (cleanPrefix hMT (withTranscript (cleanPrefix hM φ) records)) := by
  intro hT up
  let η : Ket (Fin (T - n)) := fun y =>
    if (∀ k : Fin (T - n), k.val < M - n → y k = false) ∧
       (∀ k : Fin (T - n), M - n + r ≤ k.val → y k = false)
    then records (fun j => y ⟨(M - n) + j.val, by have := j.isLt; omega⟩)
    else 0
  have factor (ξ : Ket (Fin n)) :
      cleanPrefix up (cleanPrefix hMT (withTranscript (cleanPrefix hM ξ) records)) =
        relabel (suffixSplitEquiv hT hS) (tensor (cleanPrefix hS ξ) η) := by
    rw [cleanPrefix_trans hMT up]
    funext x
    let pMid := ∀ j : Fin (T + (S - n)), M + r ≤ j.val → x j = false
    let pGap := ∀ j : Fin M, n ≤ j.val → x ⟨j.val, by have := j.isLt; omega⟩ = false
    let pScr := ∀ j : Fin S, n ≤ j.val → x (suffixRouteEmb hT hS j) = false
    let pEta1 := ∀ k : Fin (T - n), k.val < M - n → x ⟨n + k.val, by have := k.isLt; omega⟩ = false
    let pEta2 := ∀ k : Fin (T - n), M - n + r ≤ k.val → x ⟨n + k.val, by have := k.isLt; omega⟩ = false
    have hCleanOuter : (∀ j : Fin (T + (S - n) - (M + r)),
        x (writePrefixLayout (M + r) (T + (S - n)) (hMT.trans up) (.inr j)) = false) ↔ pMid :=
      writePrefixClean_iff (hMT.trans up) x
    have hCleanInner : (∀ j : Fin (M - n),
        x (writePrefixLayout (M + r) (T + (S - n)) (hMT.trans up)
          (.inl (finSumFinEquiv (.inl (writePrefixLayout n M hM (.inr j)))))) = false) ↔ pGap :=
      writePrefixClean_iff hM (fun j : Fin M => x ⟨j.val, by have := j.isLt; omega⟩)
    have hCleanScr : (∀ j : Fin (S - n),
        x (suffixRouteEmb hT hS (writePrefixLayout n S hS (.inr j))) = false) ↔ pScr :=
      writePrefixClean_iff hS (fun j : Fin S => x (suffixRouteEmb hT hS j))
    have condEquiv : (pMid ∧ pGap) ↔ (pScr ∧ pEta1 ∧ pEta2) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have hnot : ¬ j.val < n := by omega
          have hval : (suffixRouteEmb hT hS j).val = T + (j.val - n) := by
            rw [suffixRouteEmb_val, ite_eq_right hnot]
          exact h1 (suffixRouteEmb hT hS j) (by omega)
        · intro k hk
          exact h2 ⟨n + k.val, by omega⟩ (by dsimp only; omega)
        · intro k hk
          exact h1 ⟨n + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega)
      · rintro ⟨hScr, hE1, hE2⟩
        refine ⟨?_, ?_⟩
        · intro j hj
          by_cases hjT : j.val < T
          · let k : Fin (T - n) := ⟨j.val - n, by omega⟩
            have eqJ : (⟨n + k.val, by have := k.isLt; omega⟩ : Fin (T + (S - n))) = j :=
              Fin.ext (by dsimp only [k]; omega)
            rw [← eqJ]
            exact hE2 k (by dsimp only [k]; omega)
          · let sIdx : Fin S := ⟨n + (j.val - T), by have := j.isLt; omega⟩
            have eqJ : suffixRouteEmb hT hS sIdx = j := by
              apply Fin.ext
              rw [suffixRouteEmb_val]
              have hnot : ¬ sIdx.val < n := by dsimp only [sIdx]; omega
              rw [ite_eq_right hnot]
              dsimp only [sIdx]; omega
            rw [← eqJ]
            exact hScr sIdx (by dsimp only [sIdx]; omega)
        · intro j hj
          let k : Fin (T - n) := ⟨j.val - n, by have := j.isLt; omega⟩
          have eqJ : (⟨n + k.val, by have := k.isLt; omega⟩ : Fin (T + (S - n))) =
              ⟨j.val, by have := j.isLt; omega⟩ :=
            Fin.ext (by dsimp only [k]; omega)
          rw [← eqJ]
          exact hE1 k (by have := j.isLt; dsimp only [k]; omega)
    simp only [cleanPrefix, withTranscript, relabel, cleanInput, tensor, Function.comp_apply, η,
      suffixSplitEquiv_inl, suffixSplitEquiv_inr, hCleanOuter, hCleanInner, hCleanScr]
    change (if pMid then (if pGap then ξ _ else 0) * records _ else 0) =
      (if pScr then ξ _ else 0) * (if pEta1 ∧ pEta2 then records _ else 0)
    by_cases hL : pMid ∧ pGap
    · obtain ⟨h1, h2⟩ := hL
      obtain ⟨hScr, hE1, hE2⟩ := condEquiv.mp ⟨h1, h2⟩
      simp only [h1, h2, hScr, hE1, hE2, and_self, ite_true]
      congr 1
      · apply congrArg ξ
        funext i
        apply congrArg x
        apply Fin.ext
        simp [suffixRouteEmb_val, i.isLt]
      · apply congrArg records
        funext j
        apply congrArg x
        apply Fin.ext
        simp only [writePrefixLayout_left_val, finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
    · have hR : ¬ (pScr ∧ pEta1 ∧ pEta2) := fun h => hL (condEquiv.mpr h)
      by_cases h1 : pMid
      · have h2 : ¬ pGap := fun g => hL ⟨h1, g⟩
        rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
        by_cases hScr : pScr
        · have hE : ¬ (pEta1 ∧ pEta2) := fun g => hR ⟨hScr, g⟩
          rw [ite_eq_left hScr, ite_eq_right hE, mul_zero]
        · rw [ite_eq_right hScr, zero_mul]
      · rw [ite_eq_right h1]
        by_cases hScr : pScr
        · have hE : ¬ (pEta1 ∧ pEta2) := fun g => hR ⟨hScr, g⟩
          rw [ite_eq_left hScr, ite_eq_right hE, mul_zero]
        · rw [ite_eq_right hScr, zero_mul]
  rw [factor α, factor φ]
  have eqProg : q.map (Layer.rename (suffixRouteEmb hT hS)) =
      (parallel q ([] : Program (Fin (T - n)))).map (Layer.rename (suffixSplitEquiv hT hS).toEmbedding) := by
    rw [Pair.parallel_nil_eq, Pair.map_rename_rename]
    rfl
  rw [eqProg, rename_run, parallel_run, run_nil, act]

/-! ## Composing compact prefix, framed child, and routed compact suffix -/

/-- Compose the compact prefix, placed child, and routed 22-clock compact suffix.
The suffix's clean scratch is routed above the combined prefix+child width so it
never collides with the child's retained transcript. -/
@[no_expose] def compactMergeWithPlacedChild (bound : ℕ) (oldWidth : Query) (child : Transducer) : Transducer :=
  let first := maximumSerialCircuitEmitter (compactNativeMergePrefix bound oldWidth) child
  let suffix := compactNativeMergeSuffix bound oldWidth
  let baseW := Query.addLengths oldWidth (rawExteriorFreshWidth bound)
  let firstW := declaredCircuitWidth first
  let sufW := declaredCircuitWidth suffix
  let totalW := firstW.arithAt .add (sufW.arithAt .sub baseW)
  let routed := routeCircuit suffix totalW (suffixRoutePort baseW firstW sufW)
  serialGen (prefixCircuitEmitter first totalW) routed

/-- Exact decoded read, depth bound (`≤ 87 + catDepth (max bound 5) + D`), and
transcript-preserving action of `compactMergeWithPlacedChild`. -/
theorem compactMergeWithPlacedChild_exact (bound : ℕ) (oldWidth : Query) (child : Transducer)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (D : ℕ)
    (mid : let t := mergeTape cuts (encodedBanks s.chain name)
      let old := fun a : s.chain.Register => name a.val
      let oldInj := inj.comp Subtype.val_injective
      ∀ {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) →
        ∃ (M r : ℕ) (fit : CanonicalMergeOldWidth s ≤ M) (body : Program (Fin (M + r)))
          (records : Ket (Fin r)),
          let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
          read (child.output t).toList = some ⟨M + r, body⟩ ∧
          depth body ≤ D ∧
          ∀ ξ : Ket (Wl s.chain s.spectators.Wire),
            run body (withTranscript (cleanPrefix fit (relabel e ξ)) (NativeBank.basis fun _ => false)) =
              withTranscript (cleanPrefix fit
                (relabel e (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ξ))) records) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (M r W : ℕ) (fit : CanonicalMergeOldWidth s ≤ M) (wide : M + r ≤ W)
      (p : Program (Fin W)) (records : Ket (Fin r)),
        let rows := factorExpandedBanks h
        let order := factorExpandedBanks_perm h
        let entry := alignedPrepAmbient s h rows order old oldInj
        let leave := extractionAmbient s h rows order old oldInj
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        read ((compactMergeWithPlacedChild bound oldWidth child).output t).toList = some ⟨W, p⟩ ∧
        depth p ≤ 87 + catDepth (max bound 5) + D ∧
        ∀ ψ : Ket s.old.Wire,
          run p (cleanPrefix (fit.trans ((Nat.le_add_right M r).trans wide))
            (relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false)))) =
              cleanPrefix wide (withTranscript (cleanPrefix fit (relabel leave
                (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records))) records) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let n := CanonicalMergeOldWidth s
  obtain ⟨bs, h, F, S, preFit, sufFit, front, back, bank, frontRead, frontDepth, backRead, backDepth,
    frontAct, backAct⟩ :=
    compactNativeMergeAroundChild_read bound oldWidth s name inj cuts table hd hro degree oldExact
  obtain ⟨M, r, fits, body, records, bodyRead, bodyDepth, bodyAct⟩ := mid h bank
  let T := max F (M + r)
  have upFront : F ≤ T := le_max_left ..
  have upBody : M + r ≤ T := le_max_right ..
  have transFit : M ≤ M + r := Nat.le_add_right M r
  have hT : n ≤ T := (fits.trans transFit).trans upBody
  let W := T + (S - n)
  have upW : T ≤ W := Nat.le_add_right T (S - n)
  have wide : M + r ≤ W := upBody.trans upW
  let first := maximumSerialCircuitEmitter (compactNativeMergePrefix bound oldWidth) child
  let suffixM := compactNativeMergeSuffix bound oldWidth
  let baseW := Query.addLengths oldWidth (rawExteriorFreshWidth bound)
  let f := front.map (Layer.rename (Fin.castLEEmb upFront))
  let m := body.map (Layer.rename (Fin.castLEEmb upBody))
  have headRead : read (first.output t).toList = some ⟨T, f ++ m⟩ :=
    maximumSerialCircuitEmitter_read _ _ t front body frontRead bodyRead
  have bankExact : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks, Transducer.comp_output, bank]
    exact factorPhysicalBanks_output old oldInj h
  have baseEval (i : ℕ) : baseW.eval t i = n := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = n
    rw [oldExact, rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h bankExact]
  have firstEval (i : ℕ) : (declaredCircuitWidth first).eval t i = T :=
    declaredCircuitWidth_eval first t (f ++ m) headRead i
  have sufEval (i : ℕ) : (declaredCircuitWidth suffixM).eval t i = S :=
    declaredCircuitWidth_eval suffixM t back backRead i
  let totalW := (declaredCircuitWidth first).arithAt .add
    ((declaredCircuitWidth suffixM).arithAt .sub baseW)
  have totalEval (i : ℕ) : totalW.eval t i = W := by
    simp [totalW, Query.eval, Arith.eval, firstEval, sufEval, baseEval, W]
  let headLift := (f ++ m).map (Layer.rename (Fin.castLEEmb upW))
  have headLiftRead : read ((prefixCircuitEmitter first totalW).output t).toList = some ⟨W, headLift⟩ :=
    prefixCircuitEmitter_read first totalW t (f ++ m) upW headRead (totalEval 0)
  have portEval (q : Query) (i : ℕ) :
      (suffixRoutePort baseW (declaredCircuitWidth first)
        (declaredCircuitWidth suffixM) q).eval t i = suffixRouteAddr n T S (q.eval t i) := by
    have bit1 : (lessQuery q baseW).eval t i ≤ 1 := by
      rw [lessQuery_eval]; exact Bool.toNat_le _
    have bit2 : (lessQuery q (declaredCircuitWidth suffixM)).eval t i ≤ 1 := by
      rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [suffixRoutePort, chooseQuery_eval _ _ _ _ _ bit1, lessQuery_eval, baseEval i]
    by_cases h1 : q.eval t i < n
    · simp [suffixRouteAddr, h1]
    · simp only [suffixRouteAddr, h1, decide_false, Bool.toNat_false, zero_ne_one, ite_false]
      rw [chooseQuery_eval _ _ _ _ _ bit2, lessQuery_eval, sufEval i]
      by_cases h2 : q.eval t i < S
      · simp [h2, Query.eval, Arith.eval, firstEval, baseEval]
      · simp [h2, smallQuery_eval]
  obtain ⟨backClocks, backBytes, backDec⟩ := decodedWidthSource suffixM t back backRead
  let backRouted := back.map (Layer.rename (suffixRouteEmb hT sufFit))
  have backRoutedRead : read ((routeCircuit suffixM totalW
      (suffixRoutePort baseW (declaredCircuitWidth first)
        (declaredCircuitWidth suffixM))).output t).toList = some ⟨W, backRouted⟩ :=
    routeCircuit_read _ _ _ t ⟨S, backClocks⟩ W (suffixRouteAddr n T S) back (suffixRouteEmb hT sufFit)
      backBytes totalEval portEval (fun j _ => suffixRouteAddr_bound hT j)
      (suffixRouteAddr_emb hT sufFit) backDec
  have fullRead : read ((compactMergeWithPlacedChild bound oldWidth child).output t).toList =
      some ⟨W, headLift ++ backRouted⟩ :=
    serialGen_read _ _ t W headLift backRouted headLiftRead backRoutedRead
  have fullDepth : depth (headLift ++ backRouted) ≤ 87 + catDepth (max bound 5) + D := by
    change (headLift ++ backRouted).length ≤ 87 + catDepth (max bound 5) + D
    simp only [headLift, backRouted, f, m, List.length_append, List.length_map]
    change front.length ≤ 65 + catDepth (max bound 5) at frontDepth
    change body.length ≤ D at bodyDepth
    change back.length = 22 at backDepth
    omega
  refine ⟨bs, h, M, r, W, fits, wide, headLift ++ backRouted, records, bank, fullRead, fullDepth, fun ψ => ?_⟩
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let entry := alignedPrepAmbient s h rows order old oldInj
  let exit := extractionAmbient s h rows order old oldInj
  let g := mergeGadget s
  let start := relabel entry (tensor ψ (NativeBank.basis fun _ : Res s.chain => false))
  let ξ := run (ι := Wl s.chain s.spectators.Wire) g.enter
    (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))
  let finish := relabel exit (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records)
  let ξ' := relabel exit (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ξ)
  have firstAct : run (f ++ m) (cleanPrefix hT start) =
      cleanPrefix upBody (withTranscript (cleanPrefix fits ξ') records) := by
    have begin := cleanPrefix_lift preFit upFront front start (relabel exit ξ) (frontAct ψ)
    rw [run_append,
      show run f (cleanPrefix hT start) = cleanPrefix hT (relabel exit ξ) from begin,
      ← cleanPrefix_trans (fits.trans transFit) upBody,
      ← cleanPrefix_trans fits transFit, ← withTranscript_zero]
    change run (body.map (Layer.rename (Fin.castLEEmb upBody)))
      (cleanPrefix upBody (withTranscript (cleanPrefix fits (relabel exit ξ))
        (NativeBank.basis fun _ : Fin r => false))) = _
    rw [prefixCircuit_logical]
    exact congrArg (cleanPrefix upBody) (bodyAct ξ)
  change run (headLift ++ backRouted) (cleanPrefix (hT.trans upW) start) =
    cleanPrefix (upBody.trans upW) (withTranscript (cleanPrefix fits finish) records)
  rw [run_append, ← cleanPrefix_trans hT upW, prefixCircuit_logical, firstAct]
  rw [suffixRoute_clean_withTranscript fits upBody sufFit back ξ' finish records (backAct ψ),
    cleanPrefix_trans upBody upW]

/-! ## Recursive compact fixed-round merge compiler -/

/-- Fixed-round merge compiler using the constant-depth compact prefix and
routed 22-clock compact suffix at every merge round. -/
@[no_expose] def compactFixedMergeCompiler : ℕ → Transducer
  | 0 => rawNativeTerminal exteriorOldCount
  | j + 1 => compactMergeWithPlacedChild 12 exteriorOldCount
      (rawFramedSuccessorChild 12 exteriorOldCount (compactFixedMergeCompiler j))

theorem compactFixedMergeCompiler_zero :
    compactFixedMergeCompiler 0 = rawNativeTerminal exteriorOldCount := by
  rw [compactFixedMergeCompiler]

theorem compactFixedMergeCompiler_succ (j : ℕ) :
    compactFixedMergeCompiler (j + 1) = compactMergeWithPlacedChild 12 exteriorOldCount
      (rawFramedSuccessorChild 12 exteriorOldCount (compactFixedMergeCompiler j)) := by
  rw [compactFixedMergeCompiler]

private theorem cleanPrefix_refl {n : ℕ} (ψ : Ket (Fin n)) :
    cleanPrefix (le_refl n) ψ = ψ := by
  funext x
  have empty (q : Fin (n - n)) : False := by have := q.isLt; omega
  have clear (q : Fin (n - n)) : (x ∘ writePrefixLayout n n (le_refl n)) (.inr q) = false :=
    (empty q).elim
  simp only [cleanPrefix, relabel, Circuit.cleanInput, clear]
  rw [ite_eq_left (fun _ => trivial)]
  rfl

private theorem decoded_depth_eq (bytes : List Bool) {n m : ℕ}
    (p : Program (Fin n)) (q : Program (Fin m))
    (hp : read bytes = some ⟨n, p⟩) (hq : read bytes = some ⟨m, q⟩) :
    depth p = depth q := by
  obtain ⟨hw, hb⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (hp.symm.trans hq))
  subst m
  exact congrArg depth (eq_of_heq hb)

/-- Exact compilation and constant-depth-per-round bound (`≤ 208 + (90 + catDepth 12) * j`)
for the recursive compact fixed-round merge compiler on any valid `ActiveChain`. -/
theorem compactFixedMergeCompiler_exact (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4)
    (canonical : j = 0 → cuts = encodedCuts c name) :
    ∃ (r : ℕ) (p : Program (Fin ((activeNames c).length + r))) (η : Ket (Fin r)),
      read ((compactFixedMergeCompiler j).output (mergeTape cuts (encodedBanks c name))).toList =
        some ⟨_, p⟩ ∧
      depth p ≤ 208 + (90 + Manuscript.Pair.catDepth 12) * j ∧
      ∀ ψ : Ket c.Register,
        run p (withTranscript (relabel (activeDepthLayout c) ψ) (NativeBank.basis fun _ => false)) =
          withTranscript (relabel (activeDepthLayout c) (execute c.steps ψ)) η := by
  induction j generalizing c cuts with
  | zero =>
    have eq := canonical rfl
    subst cuts
    let input := mergeTape (encodedCuts c name) (encodedBanks c name)
    let m := (activeNames c).length
    let v : Register := ⟨PEmpty, inferInstance, inferInstance⟩
    let a : RoundState := ⟨c, v⟩
    let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
    let e := retainedLayout c v num
    let ss := orderedRetainedSteps c v num
    let d := privateWidth ss
    let P := terminalChainProgram ss
    have width : exteriorOldCount.eval input 0 = (activeNames a.chain).length + Fintype.card a.spectators.Wire := by
      change exteriorOldCount.eval input 0 = m + 0
      rw [Nat.add_zero]
      exact exteriorOldCount_eval c name inj _
    obtain ⟨decoded, dep, act⟩ := rawNativeTerminal_read exteriorOldCount a name inj hd ⟨terminal, degree⟩ width
    rw [compactFixedMergeCompiler_zero]
    refine ⟨d, P, NativeBank.basis fun _ => false, decoded, ?_, ?_⟩
    · have depP : depth P ≤ 4 * bankDepthBound := dep
      have h4 : 4 * bankDepthBound = 208 := by decide
      omega
    · intro ψ
      let lifted (φ : Ket c.Register) : Ket a.old.Wire := fun x => φ (x ∘ Sum.inl)
      have shape (φ : Ket c.Register) : relabel e (lifted φ) = relabel (activeDepthLayout c) φ := by
        funext x
        change φ ((x ∘ e) ∘ Sum.inl) = φ (x ∘ activeDepthLayout c)
        rfl
      have noSpectators : execute a.steps (lifted ψ) = lifted (execute c.steps ψ) := by
        funext x
        let xL := x ∘ Sum.inl
        let z : v.Wire → Bool := fun u => nomatch u
        have split : Sum.elim xL z = x := by
          funext q
          cases q with
          | inl _ => rfl
          | inr u => exact nomatch u
        have eqS := congrFun (retained_slices v c.steps (lifted ψ) z) xL
        rw [split] at eqS
        change execute a.steps (lifted ψ) x = _ at eqS
        have clear : (fun y => lifted ψ (Sum.elim y z)) = ψ := by funext y; rfl
        rw [clear] at eqS
        exact eqS
      have h := act (lifted ψ)
      change run P (cleanPrefix (Nat.le_add_right m d) (relabel e (lifted ψ))) =
        cleanPrefix (Nat.le_add_right m d) (relabel e (execute a.steps (lifted ψ))) at h
      rw [shape, noSpectators, shape] at h
      rw [withTranscript_zero, withTranscript_zero]
      exact h
  | succ j ih =>
    let s : RoundState := ⟨c, ⟨PEmpty, inferInstance, inferInstance⟩⟩
    let child := compactFixedMergeCompiler j
    let middle := rawFramedSuccessorChild 12 exteriorOldCount child
    let t := mergeTape cuts (encodedBanks c name)
    have width : exteriorOldCount.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire := by
      rw [exteriorOldCount_eval c name inj cuts, show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,
        Nat.add_zero]
    let childDepthBound := 208 + (90 + Manuscript.Pair.catDepth 12) * j + 3
    have assembled := compactMergeWithPlacedChild_exact 12 exteriorOldCount middle s name
      inj cuts table hd hro degree width childDepthBound (by
        dsimp only
        intro bs h symbolic
        let childChain := Elim.elimChain (factorChildChain (factorExpandedBanks h))
        let childRawName := eliminatedName (c := factorChildChain (factorExpandedBanks h))
          (factorPositionCode (fun a : c.Register => name a.val))
        let childName := compactMergeName childChain childRawName
        obtain ⟨output, childTable, childHD, childRO, childDegree, childInj, _⟩ :=
          rawCompactMergeSuccessor_output 12 s name inj cuts h symbolic
        have childEnd : pairCount^[j] childChain.banks.length ≤ 4 := by
          change pairCount^[j] (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4
          rw [(rawSuccessor_counts h).2.2, ← Function.iterate_succ_apply]
          exact terminal
        obtain ⟨r, p, records, readP, depP, action⟩ :=
          ih childChain childName childInj (encodedCuts childChain childName) childTable childHD childRO
            (fun a ha u hu => (childDegree a ha u hu).trans (by decide)) childEnd (fun _ => rfl)
        have readP' : read ((successorChildSource 12 child).output t).toList = some ⟨_, p⟩ := by
          rw [successorChildSource_output, show (rawCompactMergeSuccessor 12).output t = _ from output]
          exact readP
        obtain ⟨fit, P, readP, depBody, actionP⟩ :=
          rawFramedSuccessorChild_exact 12 exteriorOldCount child s name inj cuts table hd hro degree h symbolic
            width (d := 0) p readP' records (by simpa only [Nat.add_zero, cleanPrefix_refl] using action)
        exact ⟨_, r, fit, P, records, readP, by omega, actionP⟩)
    obtain ⟨bs, h, M, r, W, fit, wide, p, records, _, decoded, depP, action⟩ := assembled
    rw [compactFixedMergeCompiler_succ]
    obtain ⟨r', q, resultRecords, decodedQ, actionQ⟩ :=
      packEmptySpectatorMergeRecords c name inj hd hro h p records _ decoded fit wide action
    have sameDepth : depth q = depth p := decoded_depth_eq _ q p decodedQ decoded
    have max12 : max 12 5 = 12 := by decide
    rw [max12] at depP
    refine ⟨r', q, resultRecords, decodedQ, ?_, actionQ⟩
    rw [sameDepth, Nat.mul_succ]
    dsimp only [childDepthBound] at depP
    omega

theorem compactFixedMergeCompiler_active (j : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c 12)
    (terminal : pairCount^[j] c.banks.length ≤ 4)
    (canonical : j = 0 → cuts = encodedCuts c name) :
    ActiveCompileAction (compactFixedMergeCompiler j) (mergeTape cuts (encodedBanks c name)) c := by
  obtain ⟨r, p, η, hread, _, hact⟩ :=
    compactFixedMergeCompiler_exact j c name inj cuts table hd hro degree terminal canonical
  exact ⟨r, p, η, hread, hact⟩

theorem compactFixedMergeCompiler_workspace (j : ℕ) :
    ∃ C, ∀ n, (compactFixedMergeCompiler j).workspaceBits n ≤ C * Nat.clog 2 (n + 2) :=
  ⟨_, (compactFixedMergeCompiler j).workspaceBits_le⟩

theorem compactFixedMergeCompiler_width (j : ℕ) {t : Input} {N : ℕ} (p : Program (Fin N))
    (decoded : read ((compactFixedMergeCompiler j).output t).toList = some ⟨N, p⟩) :
    N < (t.length + 2) ^ (compactFixedMergeCompiler j).lengthQuery.outputDegree := by
  have width : N ≤ ((compactFixedMergeCompiler j).output t).length := by
    simpa only [Input.toList, List.length_ofFn] using readWidth_le_length _ p decoded
  exact width.trans_lt ((compactFixedMergeCompiler j).output_length_lt t)

/-! ## Ordinary-input wrapper -/

@[no_expose] def ordinaryCompactFixedMergeCompiler (j : ℕ) : Transducer :=
  (compactFixedMergeCompiler j).comp ordinaryBodyOperand

theorem ordinaryCompactFixedMergeCompiler_output (j : ℕ) (t : Input) :
    (ordinaryCompactFixedMergeCompiler j).output t =
      (compactFixedMergeCompiler j).output (ordinaryBodyOperand.output t) :=
  Transducer.comp_output _ _ _

theorem ordinaryCompactFixedMergeCompiler_exact {n : ℕ} (p : Program (Fin n)) (j : ℕ)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (positive : 0 < j) (terminal : pairCount^[j] (ordinaryBodyState p).chain.banks.length ≤ 4) :
    let c := (ordinaryBodyState p).chain
    ∃ (r : ℕ) (q : Program (Fin ((activeNames c).length + r))) (η : Ket (Fin r)),
      read ((ordinaryCompactFixedMergeCompiler j).output (Input.ofList (encode p).bits)).toList =
        some ⟨_, q⟩ ∧
      depth q ≤ 208 + (90 + Manuscript.Pair.catDepth 12) * j ∧
      ∀ ψ : Ket c.Register,
        run q (withTranscript (relabel (activeDepthLayout c) ψ) (NativeBank.basis fun _ => false)) =
          withTranscript (relabel (activeDepthLayout c) (execute c.steps ψ)) η := by
  let c := (ordinaryBodyState p).chain
  have act := compactFixedMergeCompiler_exact j c (ordinaryBodyName p) (ordinaryBodyName_injective p)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ord) (orderedEliminated_isHD p ord)
    (orderedEliminated_noReadOnly p)
    (fun a ha u hu => (ordinaryEliminated_degree p ord a ha u hu).trans (by decide)) terminal
    (fun z => (Nat.ne_of_gt positive z).elim)
  simp only [ordinaryCompactFixedMergeCompiler, Transducer.comp_output, ordinaryBodyOperand,
    ordinaryEliminatedRaw_output p ord]
  exact act

theorem ordinaryCompactFixedMergeCompiler_workspace (j : ℕ) :
    ∃ C, ∀ n, (ordinaryCompactFixedMergeCompiler j).workspaceBits n ≤ C * Nat.clog 2 (n + 2) :=
  ⟨_, (ordinaryCompactFixedMergeCompiler j).workspaceBits_le⟩

theorem ordinaryCompactFixedMergeCompiler_width (j : ℕ) {t : Input} {N : ℕ} (p : Program (Fin N))
    (decoded : read ((ordinaryCompactFixedMergeCompiler j).output t).toList = some ⟨N, p⟩) :
    N < (t.length + 2) ^ (ordinaryCompactFixedMergeCompiler j).lengthQuery.outputDegree := by
  have width : N ≤ ((ordinaryCompactFixedMergeCompiler j).output t).length := by
    simpa only [Input.toList, List.length_ofFn] using readWidth_le_length _ p decoded
  exact width.trans_lt ((ordinaryCompactFixedMergeCompiler j).output_length_lt t)

end

end DepthReduction.Uniform.TerminalMergeReceiver
