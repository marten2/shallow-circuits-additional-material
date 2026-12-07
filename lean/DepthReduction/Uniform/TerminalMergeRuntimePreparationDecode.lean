module

public import DepthReduction.Uniform.TerminalMergeRuntimePreparationBytes

/-! # Identify the runtime preparation rows with the same physical family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

open Circuit CircuitCode TransferExecutor MergeViewDriver Manuscript.Pair ShorIntervalSource
  TerminalSerializedChain TerminalMergeSchedule TerminalNamedCut

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 700

private def foldCode {I : Type} (src : I → CircuitCode) : List I → CircuitCode
  | [] => ⟨0,[]⟩
  | i::is => parallelCode (src i) (foldCode src is)

private theorem foldCode_width {I : Type} (src : I → CircuitCode) (is : List I) :
    (foldCode src is).width = (is.map fun i => (src i).width).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [foldCode,parallelCode,ih]

private theorem mapWires_twice (g : GateCode) (a b : ℕ) :
    (g.mapWires (a+·)).mapWires (b+·) = g.mapWires (b+a+·) := by
  cases g <;> simp [GateCode.mapWires,Nat.add_assoc,List.map_map,Function.comp_def]

private theorem map_row_get (rs : List (List GateCode)) (a c : ℕ) :
    ((rs.map (List.map (GateCode.mapWires (a+·))))[c]?).getD [] =
      ((rs[c]?).getD []).map (GateCode.mapWires (a+·)) := by
  cases h : rs[c]? <;> simp [h]

private theorem foldCode_lookup {I : Type} [DecidableEq I] (src : I → CircuitCode)
    (is : List I) (nd : is.Nodup) (a c : ℕ) :
    (((foldCode src is).clocks[c]?).getD []).map (GateCode.mapWires (a+·)) =
      is.flatMap (fun i => (((src i).clocks[c]?).getD []).map
        (GateCode.mapWires (a+(is.take (is.idxOf i) |>.map (fun j => (src j).width)).sum+·))) := by
  induction is generalizing a with
  | nil => simp [foldCode]
  | cons i is ih =>
    rw [foldCode,parallelCode,parallelRows_lookup,map_row_get,List.map_append,List.flatMap_cons]
    have tail : ((((foldCode src is).clocks[c]?).getD []).map
        (GateCode.mapWires ((src i).width+·))).map (GateCode.mapWires (a+·)) =
      (((foldCode src is).clocks[c]?).getD []).map (GateCode.mapWires (a+(src i).width+·)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro g _
      exact mapWires_twice g _ _
    rw [tail,ih (List.nodup_cons.mp nd).2]
    congr 1
    · simp
    · apply List.flatMap_congr
      intro j hj
      have ne : i ≠ j := by
        intro same
        exact (List.nodup_cons.mp nd).1 (same.symm ▸ hj)
      simp [List.idxOf_cons_ne _ ne,Nat.add_assoc]

private theorem prepFoldEmitter_output {I : Type} (src : I → CircuitCode) (m : I → Transducer)
    (t : Input) (is : List I) (bytes : ∀ i ∈ is, (m i).output t = Input.ofList (src i).bits) :
    (prepFoldEmitter m is).output t = Input.ofList (foldCode src is).bits := by
  induction is with
  | nil => simpa [prepFoldEmitter,foldCode,TerminalSeedSerialize.smallQuery_eval] using
      idleFrame_output (TerminalSeedSerialize.smallQuery 0) t
  | cons i is ih =>
    rw [prepFoldEmitter,parallelDecodedEmitter_eq]
    exact parallelFrame_output _ _ _ _ _ (bytes i List.mem_cons_self)
      (ih fun j hj => bytes j (List.mem_cons_of_mem _ hj))

private theorem prepSeries_eq {k : ℕ} :
    prepFoldEmitter ordinaryRoundPreparation (List.range k) =
      prepFoldEmitter (fun i : Fin k => ordinaryRoundPreparation i.val) (List.finRange k) := by
  rw [← List.map_coe_finRange_eq_range]
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,prepFoldEmitter,ih]

variable {n k : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
  (src : Fin k → CircuitCode) (raw : RawPreparations p ord src)

include raw

private theorem srcWidth (i : Fin k) : (src i).width = (ordinaryPreparationSet p ord k i).decoded.width := by
  have parsed := (raw i).2
  rw [read_bits] at parsed
  cases hx : (src i).decode with
  | none => simp [hx] at parsed
  | some q =>
    simp only [hx,Option.map_some,Option.some.injEq] at parsed
    exact congrArg Sigma.fst parsed

private theorem offset_eq (i : Fin k) :
    RuntimeAddress.widths (Input.ofList (encode p).bits) .declared i.val =
      (((List.finRange k).take i.val).map fun j => (src j).width).sum := by
  rw [RuntimeAddress.ordinaryWidthPrefix_eq p ord .declared i.val]
  have range : (((List.finRange k).take i.val).map fun j => (src j).width) =
      (List.finRange i.val).map (fun j => (src (Fin.castLE i.isLt.le j)).width) := by
    apply List.ext_getElem (by simp)
    intro j h h'
    simp [Fin.castLE]
  rw [range,← List.ofFn_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j hj
  rw [srcWidth p ord src raw]
  rfl

private def prepRaw : CircuitCode :=
  ⟨ordinaryCollectedDenseWidth p ord k,
    (parallelCode ⟨n,[]⟩ (foldCode src (List.finRange k))).clocks⟩

private theorem prepRaw_output :
    (ordinaryDensePrepEmitter k).output (Input.ofList (encode p).bits) =
      Input.ofList (prepRaw p ord src).bits := by
  let t := Input.ofList (encode p).bits
  have hold := prepFoldEmitter_output src (fun i : Fin k => ordinaryRoundPreparation i.val) t
    (List.finRange k) (fun i _ => (raw i).1)
  have initial : (idleFrame logicalWidthQuery).output t = Input.ofList (⟨n,[]⟩ : CircuitCode).bits := by
    rw [idleFrame_output,RuntimeAddress.ordinaryLiveWidth_eq p]
  have joined : (ordinaryStagedPreparationEmitter k).output t =
      Input.ofList (parallelCode ⟨n,[]⟩ (foldCode src (List.finRange k))).bits := by
    rw [ordinaryStagedPreparationEmitter_eq,prepSeries_eq,parallelDecodedEmitter_eq]
    exact parallelFrame_output _ _ _ _ _ initial hold
  rw [ordinaryDensePrepEmitter_eq,prefixCircuitEmitter_coded _ _ _ _ joined,
    ordinaryDenseWidthQuery_eval p ord k 0]
  rfl

private theorem prepRaw_row (c : ℕ) :
    ((prepRaw p ord src).clocks[c]?).getD [] =
      row k (mappedRow src (fun i x =>
        n+RuntimeAddress.widths (Input.ofList (encode p).bits) .declared i.val+x)) c := by
  change (((foldCode src (List.finRange k)).clocks.map
    (List.map (GateCode.mapWires (n+·))))[c]?).getD [] = _
  rw [map_row_get,foldCode_lookup src _ (List.nodup_finRange _) n c,
    row,← List.map_coe_finRange_eq_range,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.idxOf_finRange,← offset_eq p ord src raw i]
  simp [mappedRow,i.isLt]

private theorem prepRaw_decodes :
    (prepRaw p ord src).decode = some (ordinaryDensePrepProgram p ord k) := by
  have exact := ordinaryDensePrepEmitter_read p ord k
  rw [prepRaw_output p ord src raw,Input.toList_ofList,read_bits] at exact
  cases h : (prepRaw p ord src).decode with
  | none => simp [h] at exact
  | some q =>
    simp only [h,Option.map_some,Option.some.injEq] at exact
    exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp exact).2)

omit raw in
private theorem mapMLengthBySome {X Y : Type} (f : X → Option Y) (xs : List X) (ys : List Y)
    (ok : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons,hx] at ok
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at ok
      | some zs =>
        simp [List.mapM_cons,hx,ht] at ok
        subst ys
        simp [ih zs ht]

private theorem prepRaw_clocks :
    (prepRaw p ord src).clocks.length = depth (ordinaryDensePrepProgram p ord k) := by
  have ex := prepRaw_decodes p ord src raw
  unfold CircuitCode.decode at ex
  exact mapMLengthBySome _ _ _ ex

/-- A common bound on the actual emitted local clock counts is a bound
on the complete placed preparation. No idle rows are charged here. -/
theorem ordinaryDensePrep_clockMax_le (d : ℕ)
    (bounds : ∀ i : Fin k, (src i).clocks.length ≤ d) :
    depth (ordinaryDensePrepProgram p ord k) ≤ d := by
  rw [← prepRaw_clocks p ord src raw]
  have foldBound (is : List (Fin k)) : (foldCode src is).clocks.length ≤ d := by
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is before =>
      simp only [foldCode,parallelCode,parallelRows_length,List.length_map,max_le_iff]
      exact ⟨bounds i,before⟩
  simp only [prepRaw,parallelCode,parallelRows,List.length_map]
  exact foldBound _

def ordinaryCodeAt (d : ℕ) : CircuitCode :=
  code (ordinaryCollectedDenseWidth p ord k) d k
    (mappedRow src (fun i x =>
      n + RuntimeAddress.widths (Input.ofList (encode p).bits) .declared i.val + x))

private theorem prepClock_padding (d : ℕ) (size : (prepRaw p ord src).clocks.length ≤ d) :
    (ordinaryCodeAt p ord src d).clocks = (prepRaw p ord src).clocks ++
      List.replicate (d-(prepRaw p ord src).clocks.length) [] := by
  simp only [ordinaryCodeAt,code]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_append,
      List.length_replicate,Nat.add_sub_of_le size]
  · intro j h h'
    rw [List.getElem_map,List.getElem_range,← prepRaw_row p ord src raw]
    by_cases q : j < (prepRaw p ord src).clocks.length
    · rw [List.getElem_append_left q,List.getElem?_eq_getElem q]
      rfl
    · rw [List.getElem_append_right (Nat.le_of_not_gt q),List.getElem_replicate,
        List.getElem?_eq_none (Nat.le_of_not_gt q)]
      rfl

/-- Runtime-round preparation decodes to the exact simultaneous family
on the common physical chart, padded to the fixed clock bound. -/
theorem ordinaryCodeAt_read (d : ℕ) (size : depth (ordinaryDensePrepProgram p ord k) ≤ d) :
    read (ordinaryCodeAt p ord src d).bits =
      some ⟨ordinaryCollectedDenseWidth p ord k,
        ordinaryDensePrepProgram p ord k ++
          List.replicate (d-depth (ordinaryDensePrepProgram p ord k)) idle⟩ := by
  have adj := prepRaw_decodes p ord src raw
  unfold CircuitCode.decode at adj
  have size' : (prepRaw p ord src).clocks.length ≤ d := (prepRaw_clocks p ord src raw).symm ▸ size
  have width : (ordinaryCodeAt p ord src d).width = (prepRaw p ord src).width := rfl
  rw [read_bits,CircuitCode.decode,prepClock_padding p ord src raw d size',
    prepRaw_clocks p ord src raw,List.mapM_append]
  rw [width,adj]
  have empty : decodeClock (ordinaryCollectedDenseWidth p ord k) [] = some idle := by
    rw [← decodeClock_encode (idle : Layer (Fin (ordinaryCollectedDenseWidth p ord k)))]
    rfl
  have tail (r : ℕ) : (List.replicate r []).mapM (decodeClock (ordinaryCollectedDenseWidth p ord k)) =
      some (List.replicate r idle) := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ,List.mapM_cons,empty,ih]
  have tail' : (List.replicate (d-depth (ordinaryDensePrepProgram p ord k)) []).mapM
      (decodeClock (prepRaw p ord src).width) = some
        (List.replicate (d-depth (ordinaryDensePrepProgram p ord k)) idle) := tail _
  simp [tail']
  rfl

theorem ordinaryCode_read :
    read (ordinaryCode p ord src).bits =
      some ⟨ordinaryCollectedDenseWidth p ord k,
        ordinaryDensePrepProgram p ord k ++
          List.replicate (clockBound-depth (ordinaryDensePrepProgram p ord k)) idle⟩ :=
  ordinaryCodeAt_read p ord src raw clockBound (ordinaryDensePrep_depth p ord k)

omit raw in
private theorem run_idle_pad {W : Type} [DecidableEq W] (d : ℕ) (ψ : Ket W) :
    run (List.replicate d idle) ψ = ψ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,run_cons]
    exact ih

omit raw in
/-- A single write-only controller chooses the preparation rounds from
the source, emits their native parallel preparation on the dense prefix,
and leaves the extra timing clocks idle. -/
theorem ordinaryWriter_exact (C E j : ℕ) (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    ∃ (bytes : List Bool) (q : Program (Fin W)),
      ExitBytes.complete (ordinaryWriter C E j k root) bytes ∧
        read bytes = some ⟨W,q⟩ ∧ depth q = clockBound ∧
        ∀ ψ, run q ψ = run (ordinaryDensePrepProgram p ord k) ψ := by
  intro root W
  obtain ⟨src,raw⟩ := rawPreparations_exists p ord k
  let q := ordinaryDensePrepProgram p ord k
  refine ⟨(ordinaryCode p ord src).bits,q ++ List.replicate (clockBound-depth q) idle,
    ordinaryWriter_complete p ord C E j control fits src raw,ordinaryCode_read p ord src raw,?_,?_⟩
  · simp only [depth,List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le (ordinaryDensePrep_depth p ord k)
  · intro ψ
    rw [run_append,run_idle_pad]

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay
