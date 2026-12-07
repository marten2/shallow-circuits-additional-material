module

public import DepthReduction.Uniform.InversePaddedNativeEmit
public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Exact padded inverse of validated native records -/

@[expose] public section

namespace DepthReduction.Uniform.InversePaddedNative

open Circuit CircuitCode

private theorem decode_corrected {w : ℕ} (last : Bool) (g : GateCode) (q : Gate (Fin w))
    (ok : g.decode w = some q) :
    (correctionCode last g).decode w = some (corrected last q) := by
  cases g with
  | H j | S j | T j =>
    cases h : GateCode.decodeWire w j with
    | none => simp [GateCode.decode,h] at ok
    | some i =>
      simp [GateCode.decode,h] at ok
      subst q
      cases last <;> simp [correctionCode,corrected,Inverse.corrector,anchor,GateCode.decode,h]
  | cnot c t =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode,hc] at ok
    | some i =>
      cases ht : GateCode.decodeWire w t with
      | none => simp [GateCode.decode,hc,ht] at ok
      | some j =>
        by_cases ne : i ≠ j
        · simp [GateCode.decode,hc,ht,ne] at ok
          subst q
          simp [correctionCode,corrected,Inverse.corrector,anchor,GateCode.decode,hc]
        · simp [GateCode.decode,hc,ht,ne] at ok
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode,hc] at ok
    | some i =>
      cases ht : ts.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode,hc,ht] at ok
      | some targets =>
        by_cases ne : i ∉ targets
        · simp [GateCode.decode,hc,ht,ne] at ok
          subst q
          simp [correctionCode,corrected,Inverse.corrector,anchor,GateCode.decode,hc]
        · simp [GateCode.decode,hc,ht,ne] at ok

private theorem mapM_transform {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (a : α → γ) (b : β → δ) (one : ∀ x y, f x = some y → g (a x) = some (b y))
    (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    (xs.map a).mapM g = some (ys.map b) := by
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
        simp [List.mapM_cons,one x y hx,ih zs ht]

private theorem mapM_reverse {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : xs.reverse.mapM f = some ys.reverse := by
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
        simp [List.reverse_cons,List.mapM_append,ih zs ht,hx]

private theorem clock_gates_of_decode {w : ℕ} (row : List GateCode) (q : Layer (Fin w))
    (ok : decodeClock w row = some q) : row.mapM (GateCode.decode w) = some q.gates := by
  unfold decodeClock at ok
  cases hs : row.mapM (GateCode.decode w) with
  | none => simp [hs] at ok
  | some gs =>
    simp only [hs] at ok
    change (if h : gs.Pairwise (fun g h => Disjoint g.support h.support) then
      some (⟨gs,h⟩ : Layer (Fin w)) else none) = some q at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      rfl
    · simp at ok

private theorem clock_decode_of_gates {w : ℕ} (row : List GateCode) (q : Layer (Fin w))
    (ok : row.mapM (GateCode.decode w) = some q.gates) :
    decodeClock w row = some q := by
  cases q with
  | mk gs disjoint => simp [decodeClock,ok,disjoint]

private theorem clock_decode {w : ℕ} (row : List GateCode) (q : Layer (Fin w))
    (ok : decodeClock w row = some q) : (clockCode row).mapM (decodeClock w) = some (layer q) := by
  have reversed : row.reverse.mapM (GateCode.decode w) = some (Inverse.reversed q).gates :=
    mapM_reverse _ _ _ (clock_gates_of_decode row q ok)
  have last : decodeClock w row.reverse = some (Inverse.reversed q) :=
    clock_decode_of_gates _ _ reversed
  have fix (b : Bool) : decodeClock w (row.reverse.map (correctionCode b)) =
      some (correction b (Inverse.reversed q)) := by
    apply clock_decode_of_gates
    exact mapM_transform _ _ _ _ (decode_corrected b) _ _ reversed
  simp only [clockCode,layer,List.mapM_cons,fix,last]
  rfl

private theorem mapM_flatMap {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (a : α → List γ) (b : β → List δ) (one : ∀ x y, f x = some y → (a x).mapM g = some (b y))
    (xs : List α) (ys : List β) (ok : xs.mapM f = some ys) :
    (xs.flatMap a).mapM g = some (ys.flatMap b) := by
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
        simp [List.flatMap_cons,List.mapM_append,one x y hx,ih zs ht]

/-- Validated fanout records may contain unsorted or duplicate targets.
The serialized inverse works directly on those validated bytes. -/
theorem code_decode (c : CircuitCode) (p : Program (Fin c.width)) (valid : c.decode = some p) :
    (code c).decode = some (program p) :=
  mapM_flatMap _ _ _ _ clock_decode _ _ (mapM_reverse _ _ _ valid)

theorem emit_read_decoded (m : Transducer) (t : Input) (c : CircuitCode)
    (p : Program (Fin c.width)) (out : m.output t = Input.ofList c.bits)
    (valid : c.decode = some p) :
    read ((emit m (TerminalMergeReceiver.declaredCircuitWidth m)).output t).toList =
      some ⟨c.width,program p⟩ := by
  rw [emit_output m _ t c out (TerminalMergeReceiver.declaredCircuitWidth_coded m t c out 0),
    Input.toList_ofList,read_bits,code_decode c p valid]
  rfl

theorem emit_read_of_read (m : Transducer) (t : Input) {w : ℕ} (p : Program (Fin w))
    (valid : read (m.output t).toList = some ⟨w,p⟩) :
    read ((emit m (TerminalMergeReceiver.declaredCircuitWidth m)).output t).toList =
      some ⟨w,program p⟩ := by
  obtain ⟨clocks,out,decoded⟩ := TerminalMergeReceiver.decodedWidthSource m t p valid
  exact emit_read_decoded m t ⟨w,clocks⟩ p out decoded

end DepthReduction.Uniform.InversePaddedNative
