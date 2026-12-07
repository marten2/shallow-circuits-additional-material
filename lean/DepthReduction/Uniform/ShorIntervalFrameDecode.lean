module

public import DepthReduction.Uniform.ShorIntervalFrameEmit

/-! # Decode the actual shared-frame interval clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform

private theorem mapM_decoded {A B C D : Type} (read : A → Option B) (write : C → Option D)
    (f : A → C) (g : B → D) (ok : ∀ a b, read a = some b → write (f a) = some (g b))
    (xs : List A) (ys : List B) (h : xs.mapM read = some ys) : (xs.map f).mapM write = some (ys.map g) := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases hx : read x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases ht : xs.mapM read with
      | none => simp [List.mapM_cons,hx,ht] at h
      | some zs =>
        have same : y :: zs = ys := Option.some.inj (by simpa [List.mapM_cons,hx,ht] using h)
        subst ys
        simp [List.mapM_cons,ok _ _ hx,ih _ ht]

private theorem wire_decode_rename {w v : ℕ} (e : Fin w ↪ Fin v) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (a : ℕ) (i : Fin w)
    (decoded : GateCode.decodeWire w a = some i) : GateCode.decodeWire v (f a) = some (e i) := by
  have hi : a = i.val := by
    unfold GateCode.decodeWire at decoded
    split at decoded
    · exact congrArg Fin.val (Option.some.inj decoded)
    · contradiction
  rw [hi,chart,GateCode.decodeWire_val]

private theorem gate_decode_rename {w v : ℕ} (e : Fin w ↪ Fin v) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (raw : GateCode) (g : Gate (Fin w))
    (decoded : GateCode.decode w raw = some g) :
    GateCode.decode v (raw.mapWires f) = some (g.rename e) := by
  have wire := wire_decode_rename e f chart
  cases raw with
  | H a | S a | T a =>
    cases q : GateCode.decodeWire w a with
    | none => simp [GateCode.decode,q] at decoded
    | some i =>
      simp [GateCode.decode,q] at decoded
      subst g
      simp [GateCode.decode,GateCode.mapWires,Gate.rename,wire a i q]
  | cnot a b =>
    cases qa : GateCode.decodeWire w a with
    | none => simp [GateCode.decode,qa] at decoded
    | some i =>
      cases qb : GateCode.decodeWire w b with
      | none => simp [GateCode.decode,qa,qb] at decoded
      | some j =>
        by_cases ne : i ≠ j
        · simp [GateCode.decode,qa,qb,ne] at decoded
          subst g
          simp [GateCode.decode,GateCode.mapWires,Gate.rename,wire a i qa,wire b j qb,e.injective.ne ne]
        · simp [GateCode.decode,qa,qb,ne] at decoded
  | fanout a ts =>
    cases qa : GateCode.decodeWire w a with
    | none => simp [GateCode.decode,qa] at decoded
    | some i =>
      cases qb : ts.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode,qa,qb] at decoded
      | some js =>
        change (Option.bind (GateCode.decodeWire w a) (fun i =>
          Option.bind (ts.mapM (GateCode.decodeWire w))
            (fun js => if ha : i ∉ js.toFinset then some (Gate.fanout i js.toFinset ha) else none))) = _ at decoded
        rw [qa] at decoded
        change (Option.bind (ts.mapM (GateCode.decodeWire w))
          (fun js => if ha : i ∉ js.toFinset then some (Gate.fanout i js.toFinset ha) else none)) = _ at decoded
        rw [qb] at decoded
        change (if ha : i ∉ js.toFinset then some (Gate.fanout i js.toFinset ha) else none) = _ at decoded
        by_cases apart : i ∉ js.toFinset
        · rw [dite_eq_left apart] at decoded
          cases Option.some.inj decoded
          have ren := mapM_decoded (GateCode.decodeWire w) (GateCode.decodeWire v) f e wire ts js qb
          have chart' : (js.map e).toFinset = js.toFinset.map e := by
            ext j
            simp [List.mem_map,Finset.mem_map]
          change (Option.bind (GateCode.decodeWire v (f a)) (fun i =>
            Option.bind ((ts.map f).mapM (GateCode.decodeWire v))
              (fun js => if ha : i ∉ js.toFinset then some (Gate.fanout i js.toFinset ha) else none))) = _
          rw [wire a i qa]
          change (Option.bind ((ts.map f).mapM (GateCode.decodeWire v))
            (fun js => if ha : e i ∉ js.toFinset then some (Gate.fanout (e i) js.toFinset ha) else none)) = _
          rw [ren]
          change (if ha : e i ∉ (js.map e).toFinset then some (Gate.fanout (e i) _ ha) else none) = _
          have safe : e i ∉ (js.map e).toFinset := by simpa [chart'] using apart
          rw [dite_eq_left safe]
          simp [Gate.rename,chart']
        · rw [dite_eq_right apart] at decoded
          contradiction

private theorem clock_decode_rename {w v : ℕ} (e : Fin w ↪ Fin v) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (raw : List GateCode) (l : Layer (Fin w))
    (decoded : decodeClock w raw = some l) :
    decodeClock v (raw.map (GateCode.mapWires f)) = some (l.rename e) := by
  cases q : raw.mapM (GateCode.decode w) with
  | none => simp [decodeClock,q] at decoded
  | some gs =>
    by_cases pair : gs.Pairwise (fun g h => Disjoint g.support h.support)
    · simp [decodeClock,q,pair] at decoded
      subst l
      have ren := mapM_decoded (GateCode.decode w) (GateCode.decode v) (GateCode.mapWires f)
        (Gate.rename e) (gate_decode_rename e f chart) raw gs q
      have d : (gs.map (Gate.rename e)).Pairwise (fun g h => Disjoint g.support h.support) :=
        (Layer.rename e ⟨gs,pair⟩).disjoint
      unfold decodeClock
      rw [ren]
      change (if h : (gs.map (Gate.rename e)).Pairwise _ then some (⟨_,h⟩ : Layer (Fin v)) else none) = _
      rw [dite_eq_left d]
      rfl
    · simp [decodeClock,q,pair] at decoded

/-- Raw gate encoding allows noncanonical fanout target order. Decoding
commutes with a checked address embedding even for such encodings. -/
theorem clocks_decode_rename {w v : ℕ} (e : Fin w ↪ Fin v) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (raw : List (List GateCode)) (p : Program (Fin w))
    (decoded : raw.mapM (decodeClock w) = some p) :
    (raw.map (List.map (GateCode.mapWires f))).mapM (decodeClock v) = some (p.map (Layer.rename e)) :=
  mapM_decoded (decodeClock w) (decodeClock v) (List.map (GateCode.mapWires f)) (Layer.rename e)
    (clock_decode_rename e f chart) raw p decoded

def frameScatterEmbedding (w : ℕ) : Fin (scatterWidth w) ↪ Fin (frameWidth w) :=
  Fin.castLEEmb (by change scatterWidth w ≤ scatterWidth w + flagWidth w + rowBankWidth w; omega)

def frameGatherEmbedding (w : ℕ) : Fin (flagWidth w) ↪ Fin (frameWidth w) where
  toFun i := ⟨scatterWidth w + i.val, by
    change scatterWidth w + i.val < scatterWidth w+flagWidth w+rowBankWidth w
    have h := i.isLt
    omega⟩
  inj' := by intro i j h; apply Fin.ext; have q := congrArg Fin.val h; dsimp at q; omega

def placedScatterProgram (src : Source) : Program (Fin (frameWidth src.paddedWidth)) :=
  [(literalLayer src).rename (frameScatterEmbedding src.paddedWidth)]

@[no_expose] noncomputable def placedGatherProgram (src : Source) : Program (Fin (frameWidth src.paddedWidth)) :=
  (intervalFlagsProgram src.paddedWidth).map (Layer.rename (frameGatherEmbedding src.paddedWidth))

theorem placedGatherProgram_def (src : Source) : placedGatherProgram src =
    (intervalFlagsProgram src.paddedWidth).map (Layer.rename (frameGatherEmbedding src.paddedWidth)) := by rw [placedGatherProgram]

private theorem parallelRows_nil_right (raw : List (List GateCode)) : parallelRows raw [] = raw := by
  cases raw <;> rfl

private theorem scatter_decoded (src : Source) :
    (placedScatterCode src).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) =
      some (placedScatterProgram src) := by
  let w := src.paddedWidth
  let row := (literalLayer src).gates.map GateCode.encode
  change [row].mapM (decodeClock (frameWidth w)) = _
  have base : [row].mapM (decodeClock (scatterWidth w)) = some [literalLayer src] :=
    decode_encode [literalLayer src]
  have action := clocks_decode_rename (frameScatterEmbedding w) id (fun _ => rfl) [row] [literalLayer src] base
  have unchanged (g : GateCode) : g.mapWires id = g := by cases g <;> simp [GateCode.mapWires]
  have raw : row.map (GateCode.mapWires id) = row := by
    rw [show GateCode.mapWires id = id from funext unchanged,List.map_id]
  simpa only [List.map_cons,List.map_nil,raw,placedScatterProgram] using action

private theorem gather_decoded (src : Source) :
    (placedGatherCode src).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) =
      some (placedGatherProgram src) := by
  let w := src.paddedWidth
  let g := intervalFlagsCode w
  have base : g.clocks.mapM (decodeClock (flagWidth w)) = some (intervalFlagsProgram w) := intervalFlagsCode_decode w
  have action := clocks_decode_rename (frameGatherEmbedding w) (scatterWidth w + ·) (fun _ => rfl)
    g.clocks (intervalFlagsProgram w) base
  simpa only [placedGatherCode,parallelCode,parallelRows,parallelRows_nil_right,List.map_nil,placedGatherProgram] using action

theorem emitPlacedScatter_read (src : Source) :
    read (emitPlacedScatter.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,placedScatterProgram src⟩ := by
  rw [emitPlacedScatter_output,Input.toList_ofList,read_bits]
  change ((placedScatterCode src).clocks.mapM (decodeClock (frameWidth src.paddedWidth))).map
    (Sigma.mk (β := fun k => Program (Fin k)) (frameWidth src.paddedWidth)) = _
  rw [scatter_decoded]
  rfl

theorem emitPlacedGather_read (src : Source) :
    read (emitPlacedGather.output src.tape).toList = some ⟨frameWidth src.paddedWidth,placedGatherProgram src⟩ := by
  rw [emitPlacedGather_output,Input.toList_ofList,read_bits]
  change ((placedGatherCode src).clocks.mapM (decodeClock (frameWidth src.paddedWidth))).map
    (Sigma.mk (β := fun k => Program (Fin k)) (frameWidth src.paddedWidth)) = _
  rw [gather_decoded]
  rfl

/-- The full decoded schedule is the actual source scatter, a placed readout,
the actual source gather, and the two cleanup stages. -/
theorem emitIntervalFrame_read (src : Source) (readout : Transducer)
    (p : Program (Fin (frameWidth src.paddedWidth)))
    (emit : readout.output src.tape = Input.ofList (encode p).bits) :
    read ((emitIntervalFrame readout).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,
        placedScatterProgram src ++ p ++ placedGatherProgram src ++ p ++ placedScatterProgram src⟩ := by
  rw [emitIntervalFrame_output src readout (encode p) rfl emit,Input.toList_ofList,read_bits]
  change (((placedScatterCode src).clocks ++ (encode p).clocks ++ (placedGatherCode src).clocks ++
    (encode p).clocks ++ (placedScatterCode src).clocks).mapM (decodeClock (frameWidth src.paddedWidth))).map
    (Sigma.mk (β := fun k => Program (Fin k)) (frameWidth src.paddedWidth)) = _
  have exactP : (encode p).clocks.mapM (decodeClock (frameWidth src.paddedWidth)) = some p := decode_encode p
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,scatter_decoded,gather_decoded,exactP]
  rfl

end DepthReduction.Uniform.ShorIntervalSource
