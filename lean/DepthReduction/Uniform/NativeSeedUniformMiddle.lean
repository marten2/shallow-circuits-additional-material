module

public import DepthReduction.Uniform.NativeSeedUniformPrepEmit
public import DepthReduction.Uniform.NativeSeedReadOnly
public import DepthReduction.Uniform.CompactFixedMerge
public import DepthReduction.Uniform.TerminalMergeChildCopyEmit
public import DepthReduction.Uniform.TerminalMergeSuccessorChildFrame

/-! # Middle compiler: read-only elimination + compact fixed-round merge on the native relay grid

Composes:
1. `nativeElimPost := TerminalMergeChildElimination.emitOperand.comp NativeSeedReadOnly.nativeRelayRaw`
   (eliminates read-only wires from the native seed chain, with ZERO `Seed.ordinary` assumption),
2. `nativeMergedChild j := (compactFixedMergeCompiler j).comp nativeElimPost`
   (depth `≤ 208 + (90 + catDepth 12) * j`),
3. `nativeElimEnter` (1 clock) and `nativeElimLeave` (2 clocks) framed around the routed
   `nativePlacedMiddle j`, giving total middle depth `≤ 211 + (90 + catDepth 12) * j`.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Manuscript.Pair
  Paper.Composition Seed SerializedScan SerializedSeedNames TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNameRank TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalMergeBanks TerminalMergeSchedule TerminalOrdinaryElimination TerminalMergeReceiver
  TerminalMergeChildElimination TerminalCompose SerializedCircuitRoute SerializedCircuitSerial
  ShorParityEmit ShorWideStream PairingQueries NativeSeedFrame NativeSeedReadOnly

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Eliminated raw merge operand computed directly from the native source circuit. -/
def nativeElimPost : Transducer :=
  TerminalMergeChildElimination.emitOperand.comp NativeSeedReadOnly.nativeRelayRaw

/-- Fixed-round compact merge compiler applied to the eliminated native seed operand. -/
def nativeMergedChild (j : ℕ) : Transducer :=
  (TerminalMergeReceiver.compactFixedMergeCompiler j).comp nativeElimPost

/-- Grid width plus the number of read-only elimination copies. -/
@[no_expose] def nativeFramedWidth : Query :=
  gridWidthQ.addLengths (eliminationCopyCount nativeElimPost)

/-- Number of active post-elimination chain wires. -/
@[no_expose] def nativeActiveWidth : Query :=
  .reindex (queryThrough exteriorOldCount nativeElimPost) (smallQuery 0)

/-- Total wire width of the routed middle circuit (`W + k + r`). -/
@[no_expose] def nativeTotalWidth (j : ℕ) : Query :=
  nativeFramedWidth.addLengths
    (.arithAt .sub (declaredCircuitWidth (nativeMergedChild j)) nativeActiveWidth)

/-- 1-clock physical read-only copy fanout entering the eliminated child. -/
@[no_expose] def nativeElimEnter : Transducer :=
  eliminationClockProgram false nativeElimPost gridWidthQ (fun _ key => seedWireToGridQ key)

/-- 2-clock physical Hadamard + fanout exit erasing the read-only copies. -/
@[no_expose] def nativeElimLeave : Transducer :=
  eliminationClockProgram true nativeElimPost gridWidthQ (fun _ key => seedWireToGridQ key)

/-- Physical coordinate on `Fin (W + k)` of the `rank`-th active post-elimination wire. -/
@[no_expose] def nativeActivePosition (k : ℕ) (rank : Query) : Query :=
  let desc := compactRankNameQuery k (exteriorOldNames.comp nativeElimPost) rank
  chooseQuery (eqQuery (firstAt desc) (smallQuery 0))
    (seedWireToGridQ (secondAt desc))
    (eliminationCopyAddress k nativeElimPost gridWidthQ desc)

/-- Wire relocation query routing `nativeMergedChild j` onto `Fin ((W + k) + r)`. -/
@[no_expose] def nativeMiddlePort (j : ℕ) (q : Query) : Query :=
  let logical := nativeActiveWidth
  let compiled := declaredCircuitWidth (nativeMergedChild j)
  let k := q.outputDegree
  let active := .reindex (nativeActivePosition k (positionQuery k)) q
  let other := Query.arithAt .add nativeFramedWidth (.arithAt .sub q logical)
  chooseQuery (lessQuery q compiled) (chooseQuery (lessQuery q logical) active other) (smallQuery 0)

/-- Physically routed fixed-round merge circuit on `Fin ((W + k) + r)`. -/
@[no_expose] def nativePlacedMiddle (j : ℕ) : Transducer :=
  routeCircuit (nativeMergedChild j) (nativeTotalWidth j) (nativeMiddlePort j)

/-- Complete framed middle circuit (`enter` + `placed` + `leave`) on `Fin ((W + k) + r)`. -/
def nativeSeedMiddleEmit (j : ℕ) : Transducer :=
  let placed := nativePlacedMiddle j
  let total := declaredCircuitWidth placed
  serialGen (prefixCircuitEmitter nativeElimEnter total)
    (serialGen placed (prefixCircuitEmitter nativeElimLeave total))

theorem nativeElimPost_next {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let c := orderedNativeRelayChain q
    let child := Elim.elimChain c
    let nextName := eliminatedName (c := c) wireName
    let nextCuts := encodedCuts child nextName
    nativeElimPost.output (Input.ofList (encode q).bits) =
      mergeTape nextCuts (encodedBanks child nextName) ∧
      CutTable child nextName nextCuts ∧
      IsHD child ∧ NoReadOnly child ∧ DegreeLE child 12 := by
  let c := orderedNativeRelayChain q
  have hraw : nativeRelayRaw.output (Input.ofList (encode q).bits) =
      mergeTape (TerminalSourceNamedFrame.sourceCuts true m
        (TerminalSourceNamedFrame.numericSeedBanks (relayBanks q)))
        (encodedBanks c wireName) := by
    change nativeRelayRaw.output (Input.ofList (encode q).bits) =
      mergeTape _ (encodedBanks (orderedNativeRelayChain q) wireName)
    rw [orderedNativeRelayChain_encodedBanks q]
    exact nativeRelayRaw_output q hm
  rw [nativeElimPost, Transducer.comp_output, hraw]
  exact emitOperand_next c wireName wireName_injective _
    (orderedNativeRelayChain_cutTable q) (orderedNativeRelayChain_isHD q)
    (orderedNativeRelayChain_degreeLE q)

theorem nativeElimClocks_read (leave : Bool) {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    let a := nativeGridState q
    let e := gridEquiv q
    let copies := eliminationPostCopyNumbering a.chain wireName wireName_injective
    let W := gridWidth m q.length
    let k := Fintype.card (Elim.roCopies a.chain)
    let fan := placedEliminationFanout (a := a) e wireName wireName_injective
    let p := if leave then [eliminationHadamardLayer W k, fan] else [fan]
    CircuitCode.read ((if leave then nativeElimLeave else nativeElimEnter).output t).toList =
      some ⟨W + k, p⟩ ∧
      ∀ ψ : Ket (Fin (W + k)), run p ψ = run
        (if leave then successorLeave (a := a) e copies else successorEnter (a := a) e copies) ψ := by
  intro t a e copies W k fan p
  have hpost : nativeElimPost.output t =
      mergeTape (encodedCuts (Elim.elimChain a.chain) (eliminatedName wireName))
        (rewrittenBanks a.chain wireName) := (nativeElimPost_next q hm).1
  have hd : IsHD a.chain := orderedNativeRelayChain_isHD q
  refine ⟨?_, ?_⟩
  · have htr : (if leave then nativeElimLeave else nativeElimEnter) =
        eliminationClockProgram leave nativeElimPost gridWidthQ (fun _ key => seedWireToGridQ key) := by
      cases leave <;> rfl
    rw [htr]
    apply eliminationClockProgram_read leave nativeElimPost gridWidthQ (fun _ key => seedWireToGridQ key)
      t a wireName wireName_injective hd e (gridWidthQ_eval q 0) hpost
    intro w
    let kp := (eliminationCopyLimit nativeElimPost).outputDegree
    have hbound : wireName w.val < (nativeElimPost.output t).length + 1 := by
      by_cases ro : Elim.ReadOnly a.chain w.val
      · obtain ⟨v, hv⟩ := Elim.exists_site_of_wire w
        let copy : Elim.roCopies a.chain := ⟨(w, v), ro, hv⟩
        have hit := eliminationCopyCover a.chain wireName copy
        have low : wireName w.val ≤ eliminationCopyKey wireName copy :=
          (Nat.left_le_pair ..).trans (Nat.right_le_pair ..)
        rw [hpost]
        exact low.trans_lt hit
      · have hit := encodedName_fits (Elim.elimChain a.chain) (eliminatedName wireName)
          (encodedCuts (Elim.elimChain a.chain) (eliminatedName wireName))
          ⟨.inl w, Elim.inl_mem_wires w ro⟩
        have low : wireName w.val ≤ eliminatedName wireName (.inl w) := Nat.right_le_pair 0 _
        rw [hpost]
        exact low.trans_lt hit
    have hsize : (eliminationCopyLimit nativeElimPost).eval t 0 = (nativeElimPost.output t).length + 1 :=
      eliminationCopyLimit_eval ..
    have hcap : (nativeElimPost.output t).length + 1 < (t.length + 2) ^ kp := by
      rw [← hsize]; exact (eliminationCopyLimit nativeElimPost).eval_lt t 0
    have hroom : wireName w.val < (t.length + 2) ^ kp := hbound.trans hcap
    rw [seedWireToGridQ_eval q _ (wireName w.val), positionQuery_eval kp t (wireName w.val) hroom]
    exact (seedGridEmb_val q w).symm
  · intro ψ
    have hfan := placedEliminationFanout_action (a := a) e wireName wireName_injective
    cases leave
    · exact hfan ψ
    · change run ([eliminationHadamardLayer W k] ++ [fan]) ψ = _
      rw [run_append, hfan, eliminationHadamardLayer_action (a := a) e wireName wireName_injective]
      rfl

theorem nativeActivePosition_eval (k : ℕ) (rank : Query) {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)
    (pos : ℕ) (room : pos < ((Input.ofList (encode q).bits).length + 2) ^ k)
    (u : (Elim.elimChain (orderedNativeRelayChain q)).Register)
    (hkey : rank.eval (Input.ofList (encode q).bits) pos =
      (activeDepthLayout (Elim.elimChain (orderedNativeRelayChain q)) u).val) :
    let a := nativeGridState q
    let copies := eliminationPostCopyNumbering a.chain wireName wireName_injective
    (nativeActivePosition k rank).eval (Input.ofList (encode q).bits) pos =
      (successorLayout (a := a) (gridEquiv q) copies (.inl u)).val := by
  let t := Input.ofList (encode q).bits
  let a := nativeGridState q
  let c := a.chain
  let child := Elim.elimChain c
  let rawName : child.Name → ℕ := eliminatedName (c := c) wireName
  let rawBanks := encodedBanks child rawName
  let names := flatNames rawBanks
  let copies := eliminationPostCopyNumbering c wireName wireName_injective
  have nameInj : Function.Injective rawName := eliminatedName_injective (c := c) wireName wireName_injective
  have hpost : nativeElimPost.output t =
      mergeTape (encodedCuts child rawName) rawBanks := (nativeElimPost_next q hm).1
  have hstream : (exteriorOldNames.comp nativeElimPost).output t = nameTape names := by
    rw [Transducer.comp_output, hpost, exteriorOldNames, Transducer.comp_output,
      exteriorInputBanks_output, flattenNameTape_run]
  have horder : names.dedup = (activeNames child).map rawName := by
    rw [show names = flatNames (encodedBanks child rawName) from rfl, flatNames_encodedBanks,
      List.dedup_map_of_injective nameInj]
    rfl
  let idx := activeDepthLayout child u
  have hfits : idx.val < names.dedup.length := by rw [horder, List.length_map]; exact idx.isLt
  let desc := compactRankNameQuery k (exteriorOldNames.comp nativeElimPost) rank
  have hdesc : desc.eval t pos = rawName u.val := by
    rw [compactRankNameQuery_eval k _ rank t pos room names hstream ⟨idx.val, hfits⟩ hkey]
    have hat := congrArg Subtype.val ((activeDepthLayout child).symm_apply_apply u)
    simp only [horder, List.getElem_map]
    apply congrArg rawName
    simpa only [activeDepthLayout_symm, List.get_eq_getElem] using hat
  let test := eqQuery (firstAt desc) (smallQuery 0)
  have htest : test.eval t pos = (decide ((Nat.unpair (rawName u.val)).1 = 0)).toNat := by
    rw [eqQuery_eval, firstAt_eval, hdesc, smallQuery_eval]
  change (chooseQuery test (seedWireToGridQ (secondAt desc))
    (eliminationCopyAddress k nativeElimPost gridWidthQ desc)).eval t pos = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [htest]; exact Bool.toNat_le _), htest]
  rcases u with ⟨w | x, hlive⟩
  · simp only [rawName, eliminatedName, Nat.unpair_pair, decide_true, Bool.toNat_true, ite_true]
    rw [seedWireToGridQ_eval q (secondAt desc) pos, secondAt_eval, hdesc]
    simp only [rawName, eliminatedName, Nat.unpair_pair]
    rw [← seedGridEmb_val q w]
    change (gridEquiv q (.inl w)).val =
      (successorFrame (gridEquiv q) copies (Elim.elimEmitter.layout a (.inl ⟨.inl w, hlive⟩))).val
    rw [Elim.elimLayout_inl]; rfl
  · simp only [rawName, eliminatedName, Nat.unpair_pair, one_ne_zero, decide_false,
      Bool.toNat_false, Nat.zero_ne_one, ite_false]
    have hcopyKey : desc.eval t pos = eliminationCopyKey wireName x := hdesc
    have hcp : (copies x).val = List.idxOf (eliminationCopyKey wireName x)
        (eliminationCopyRoster c wireName ((mergeTape (encodedCuts child rawName) rawBanks).length + 1)) :=
      eliminationPostCopyNumbering_val c wireName wireName_injective x
    rw [eliminationCopyAddress_eval k nativeElimPost gridWidthQ desc t pos room c wireName
        wireName_injective (orderedNativeRelayChain_isHD q) hpost x hcopyKey,
      gridWidthQ_eval q 0, hpost, ← hcp]
    change gridWidth m q.length + (copies x).val =
      (successorFrame (gridEquiv q) copies (Elim.elimEmitter.layout a (.inl ⟨.inr x, hlive⟩))).val
    rw [Elim.elimLayout_inl]; rfl

/-- Exact semantics and depth bound for the uniform middle emitter on any native `q`
(including unbounded fanout). -/
theorem nativeSeedMiddleEmit_exact (j : ℕ) {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)
    (hterm : pairCount^[j] (q.length + 1) ≤ 4) :
    let W := gridWidth m q.length
    let k := Fintype.card (Elim.roCopies (orderedNativeRelayChain q))
    ∃ (r : ℕ) (P : Program (Fin ((W + k) + r))) (η : Ket (Fin r)),
      CircuitCode.read ((nativeSeedMiddleEmit j).output (Input.ofList (encode q).bits)).toList =
        some ⟨(W + k) + r, P⟩ ∧
      depth P ≤ 211 + (90 + Manuscript.Pair.catDepth 12) * j ∧
      ∀ ψ : Ket (nativeGridState q).old.Wire,
        run P (withTranscript (cleanPrefix (Nat.le_add_right W k) (relabel (gridEquiv q) ψ))
          (NativeBank.basis fun _ => false)) =
        withTranscript (cleanPrefix (Nat.le_add_right W k)
          (relabel (gridEquiv q) (execute (nativeGridState q).steps ψ))) η := by
  intro W k
  let t := Input.ofList (encode q).bits
  let a := nativeGridState q
  let b := Elim.elimEmitter.advance a
  let c := a.chain
  let child := Elim.elimChain c
  let rawName : child.Name → ℕ := eliminatedName (c := c) wireName
  have nameInj : Function.Injective rawName := eliminatedName_injective (c := c) wireName wireName_injective
  obtain ⟨hpost, htable, hhd, hro, hdeg⟩ := nativeElimPost_next q hm
  have hpost' : nativeElimPost.output t =
      mergeTape (encodedCuts child rawName) (encodedBanks child rawName) := hpost
  have hlen : child.banks.length = q.length + 1 :=
    (Elim.elim_length (c := c)).trans (orderedNativeRelayChain_length q)
  obtain ⟨r, p, η, hreadChild, hdepChild, hactChild⟩ :=
    compactFixedMergeCompiler_exact j child rawName nameInj (encodedCuts child rawName)
      htable hhd hro hdeg (hlen ▸ hterm) (fun _ => rfl)
  have hreadSrc : CircuitCode.read ((nativeMergedChild j).output t).toList = some ⟨_, p⟩ := by
    rw [nativeMergedChild, Transducer.comp_output, hpost']
    exact hreadChild
  -- Route `p` onto `Fin ((W + k) + r)`
  let e := gridEquiv q
  let copies := eliminationPostCopyNumbering c wireName wireName_injective
  let chart := successorLayout (a := a) e copies
  let n := (activeNames child).length
  let M := W + k
  let physical : Fin ((n + 0) + r) ↪ Fin ((M + 0) + r) := activeChildPlacementRecords b chart 0 r
  have hframed (i : ℕ) : nativeFramedWidth.eval t i = M := by
    change gridWidthQ.eval t 0 + (eliminationCopyCount nativeElimPost).eval t 0 = W + k
    rw [gridWidthQ_eval q 0,
      eliminationCopyCount_eval nativeElimPost t c wireName wireName_injective
        (orderedNativeRelayChain_isHD q) hpost']
    rfl
  have hlogical (i : ℕ) : nativeActiveWidth.eval t i = n := by
    change exteriorOldCount.eval (nativeElimPost.output t) 0 = n
    rw [hpost', exteriorOldCount_eval child rawName nameInj]
  have hcompiled (i : ℕ) : (declaredCircuitWidth (nativeMergedChild j)).eval t i = n + r :=
    declaredCircuitWidth_eval (nativeMergedChild j) t p hreadSrc i
  have htotal (i : ℕ) : (nativeTotalWidth j).eval t i = M + r := by
    change nativeFramedWidth.eval t 0 +
      ((declaredCircuitWidth (nativeMergedChild j)).eval t 0 - nativeActiveWidth.eval t 0) = M + r
    rw [hframed 0, hcompiled 0, hlogical 0]
    omega
  obtain ⟨clocks, hbytes, hdec⟩ := decodedWidthSource (nativeMergedChild j) t p hreadSrc
  let code : CircuitCode := ⟨n + r, clocks⟩
  let addr (x : ℕ) : ℕ := if h : x < n + r then (physical ⟨x, h⟩).val else 0
  have hperm (qQ : Query) (pos : ℕ) : (nativeMiddlePort j qQ).eval t pos = addr (qQ.eval t pos) := by
    let x := qQ.eval t pos
    rw [nativeMiddlePort, chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval, hcompiled]
    by_cases hval : x < n + r
    · rw [show (decide (qQ.eval t pos < n + r)).toNat = 1 by simp [x, hval], ite_eq_left rfl]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
        lessQuery_eval, hlogical]
      rw [show addr x = (physical ⟨x, hval⟩).val from dite_eq_left hval]
      change _ = (activeChildPlacementRecords b chart 0 r ⟨x, hval⟩).val
      rw [activeChildPlacementRecords_value]
      change _ = if h : x < n then (chart (.inl ((activeDepthLayout child).symm ⟨x, h⟩))).val else M + (x - n)
      by_cases hact : x < n
      · rw [show (decide (qQ.eval t pos < n)).toNat = 1 by simp [x, hact], ite_eq_left rfl,
          dite_eq_left hact]
        let u : child.Register := (activeDepthLayout child).symm ⟨x, hact⟩
        have hrank : (activeDepthLayout child u).val = x := by simp [u]
        have hposQ : (positionQuery qQ.outputDegree).eval t x = (activeDepthLayout child u).val := by
          rw [positionQuery_eval _ _ _ (qQ.eval_lt t pos), hrank]
        change (nativeActivePosition qQ.outputDegree (positionQuery qQ.outputDegree)).eval t x = _
        exact nativeActivePosition_eval qQ.outputDegree (positionQuery qQ.outputDegree) q hm x
          (qQ.eval_lt t pos) u hposQ
      · rw [show (decide (qQ.eval t pos < n)).toNat = 0 by simp [x, hact],
          ite_eq_right (by decide : (0 : ℕ) ≠ 1), dite_eq_right hact]
        change nativeFramedWidth.eval t pos + (x - nativeActiveWidth.eval t pos) = M + (x - n)
        rw [hframed, hlogical]
    · rw [show (decide (qQ.eval t pos < n + r)).toNat = 0 by simp [x, hval],
        ite_eq_right (by decide : (0 : ℕ) ≠ 1), smallQuery_eval]
      change 0 = addr x
      dsimp only [addr]
      rw [dite_eq_right hval]
  have hreadPlaced : CircuitCode.read ((nativePlacedMiddle j).output t).toList =
      some ⟨M + r, p.map (Layer.rename physical)⟩ := by
    exact routeCircuit_read (nativeMergedChild j) (nativeTotalWidth j) (nativeMiddlePort j) t
      code (M + r) addr p physical hbytes htotal hperm
      (fun x _ => by
        dsimp only [addr]
        split_ifs with h
        · exact (physical ⟨x, h⟩).isLt.le
        · exact Nat.zero_le _)
      (fun x => dite_eq_left x.isLt) hdec
  -- Frame `nativePlacedMiddle j` between `nativeElimEnter` and `nativeElimLeave`
  let Pmid := p.map (Layer.rename physical)
  let front := [placedEliminationFanout (a := a) e wireName wireName_injective]
  let back := [eliminationHadamardLayer W k, placedEliminationFanout (a := a) e wireName wireName_injective]
  have hlimit : M ≤ M + r := Nat.le_add_right M r
  let lift := Fin.castLEEmb hlimit
  let F := front.map (Layer.rename lift)
  let B := back.map (Layer.rename lift)
  obtain ⟨hreadF, hactF⟩ := nativeElimClocks_read false q hm
  obtain ⟨hreadB, hactB⟩ := nativeElimClocks_read true q hm
  have hwide := declaredCircuitWidth_eval (nativePlacedMiddle j) t Pmid hreadPlaced 0
  have hF : CircuitCode.read ((prefixCircuitEmitter nativeElimEnter (declaredCircuitWidth (nativePlacedMiddle j))).output t).toList =
      some ⟨M + r, F⟩ := prefixCircuitEmitter_read _ _ t front hlimit hreadF hwide
  have hB : CircuitCode.read ((prefixCircuitEmitter nativeElimLeave (declaredCircuitWidth (nativePlacedMiddle j))).output t).toList =
      some ⟨M + r, B⟩ := prefixCircuitEmitter_read _ _ t back hlimit hreadB hwide
  refine ⟨r, F ++ Pmid ++ B, η, ?_, ?_, ?_⟩
  · exact serialGen_read _ _ t (M + r) F (Pmid ++ B) hF
      (serialGen_read _ _ t (M + r) Pmid B hreadPlaced hB)
  · change (F ++ Pmid ++ B).length ≤ 211 + (90 + Manuscript.Pair.catDepth 12) * j
    simp only [F, Pmid, B, List.length_append, List.length_map, front, back, List.length_cons,
      List.length_nil]
    have hdp : p.length ≤ 208 + (90 + Manuscript.Pair.catDepth 12) * j := hdepChild
    omega
  · intro ψ
    have hEnter (ξ : Ket (Fin (M + r))) : run F ξ =
        run ((successorEnter (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action hlimit front (successorEnter (a := a) e copies) hactF ξ
    have hLeave (ξ : Ket (Fin (M + r))) : run B ξ =
        run ((successorLeave (a := a) e copies).map (Layer.rename lift)) ξ :=
      liftedBoundary_action hlimit back (successorLeave (a := a) e copies) hactB ξ
    have hclean_refl : ∀ {m0 : ℕ} (φ : Ket (Fin m0)), cleanPrefix (le_refl m0) φ = φ := fun {m0} φ => by
      funext y
      have empty (q0 : Fin (m0 - m0)) : False := by have := q0.isLt; omega
      have clear (q0 : Fin (m0 - m0)) : (y ∘ writePrefixLayout m0 m0 (le_refl m0)) (.inr q0) = false :=
        (empty q0).elim
      simp only [cleanPrefix, relabel, Circuit.cleanInput, clear]
      rw [ite_eq_left (fun _ => trivial)]
      rfl
    have hChildAct (ξ : Ket b.old.Wire) :
        run Pmid (withTranscript (cleanPrefix (le_refl M) (relabel chart ξ))
          (NativeBank.basis fun _ => false)) =
        withTranscript (cleanPrefix (le_refl M) (relabel chart (execute b.steps ξ))) η :=
      activeChildPlacement_records b chart (d := 0) p (NativeBank.basis fun _ => false) η
        (fun φ => by
          change run p (withTranscript (cleanPrefix (le_refl n) (relabel (activeDepthLayout child) φ))
            (NativeBank.basis fun _ => false)) =
            withTranscript (cleanPrefix (le_refl n) (relabel (activeDepthLayout child) (execute child.steps φ))) η
          rw [hclean_refl, hclean_refl]
          exact hactChild φ) ξ
    have hMid := successorMiddle_records (a := a) e copies (le_refl M) Pmid
      (NativeBank.basis fun _ => false) η hChildAct ψ
    change run ((successorEnter (a := a) e copies).map (Layer.rename lift) ++ Pmid ++
        (successorLeave (a := a) e copies).map (Layer.rename lift))
        (withTranscript (cleanPrefix (Nat.le_add_right W k) (relabel e ψ))
          (NativeBank.basis fun _ => false)) =
      withTranscript (cleanPrefix (Nat.le_add_right W k) (relabel e (execute a.steps ψ))) η at hMid
    rw [run_append, run_append] at hMid
    change run (F ++ Pmid ++ B) _ = _
    rw [run_append, run_append, hEnter, hLeave]
    exact hMid

end

end DepthReduction.Uniform.NativeSeedUniform
