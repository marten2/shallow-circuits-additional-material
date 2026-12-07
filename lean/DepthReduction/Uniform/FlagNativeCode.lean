module

public import DepthReduction.Uniform.FlagNativeCircuit
public import DepthReduction.Uniform.CliffordValidation

/-! # Serialized circuit code, decoding, and bit-length bounds for `flagNative`

Defines the raw `CircuitCode` transformation `flagNativeCode`, proves that
validating `flagNativeCode c` recovers `flagNative p` whenever `c.decode = some p`,
and proves the strict quadratic bit-length bound `(flagNativeCode c).bits.length < (c.bits.length + 2) ^ 7`.
-/

@[expose] public section

namespace DepthReduction.Uniform.FlagNativeUniform

open Circuit CircuitCode

/-! ## Raw `CircuitCode` construction -/

def fanoutFlagsRow (n : ℕ) : List GateCode :=
  [.fanout n ((List.range n).map (fun q => n + 1 + q))]

def hScratchRow (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.map (fun q => .H (2 * n + 1 + q))

def encFanout0Row (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.map (fun q => .fanout (n + 1 + q)
    [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 3])

def encFanout1Row (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.map (fun q => .fanout q
    [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3])

def encFanout2Row (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.map (fun q => .fanout (2 * n + 1 + q)
    [3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3])

def tAll7Row (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.flatMap (fun q =>
    [.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
     .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
     .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)])

def sAux3Row (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.flatMap (fun q =>
    [.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1), .S (3 * n + 1 + 4 * q + 2)])

def tScratchRow (n : ℕ) (ts : List ℕ) : List GateCode :=
  ts.map (fun q => .T (2 * n + 1 + q))

def toffoliCodeRows (n : ℕ) (ts : List ℕ) : List (List GateCode) :=
  [ hScratchRow n ts,
    encFanout0Row n ts,
    encFanout1Row n ts,
    encFanout2Row n ts,
    tAll7Row n ts,
    sAux3Row n ts,
    sAux3Row n ts,
    sAux3Row n ts,
    encFanout0Row n ts,
    encFanout1Row n ts,
    encFanout2Row n ts,
    hScratchRow n ts ]

def flagRowCodes (n : ℕ) (gs : List GateCode) : List (List GateCode) :=
  let ts := gs.filterMap GateCode.tWire
  [gs.filter (fun g => g.tWire.isNone)] ++
    toffoliCodeRows n ts ++ [tScratchRow n ts] ++ toffoliCodeRows n ts

def flagNativeCode (c : CircuitCode) : CircuitCode :=
  ⟨7 * c.width + 1,
   [fanoutFlagsRow c.width] ++ c.clocks.flatMap (flagRowCodes c.width) ++ [fanoutFlagsRow c.width]⟩

theorem flagRowCodes_length (n : ℕ) (gs : List GateCode) :
    (flagRowCodes n gs).length = 26 := by
  simp [flagRowCodes, toffoliCodeRows]

theorem flagNativeCode_clocks_length (c : CircuitCode) :
    (flagNativeCode c).clocks.length = 2 + 26 * c.clocks.length := by
  have hflat : (c.clocks.flatMap (flagRowCodes c.width)).length = 26 * c.clocks.length := by
    induction c.clocks with
    | nil => simp
    | cons gs rows ih =>
      simp only [List.flatMap_cons, List.length_append, flagRowCodes_length, ih, List.length_cons]
      omega
  simp only [flagNativeCode, List.length_append, List.length_singleton, hflat]
  omega

theorem flagNativeCode_bits (c : CircuitCode) :
    (flagNativeCode c).bits =
      putNat (7 * c.width + 1) ++
      putNat (2 + 26 * c.clocks.length) ++
      putList putGate (fanoutFlagsRow c.width) ++
      (c.clocks.flatMap (fun gs => (flagRowCodes c.width gs).flatMap (putList putGate))) ++
      putList putGate (fanoutFlagsRow c.width) := by
  have hlen := flagNativeCode_clocks_length c
  change putNat (7 * c.width + 1) ++
    (putNat (flagNativeCode c).clocks.length ++
      (flagNativeCode c).clocks.flatMap (putList putGate)) = _
  rw [hlen]
  simp only [flagNativeCode, List.flatMap_append, List.flatMap_singleton, List.flatMap_assoc,
    List.append_assoc]

/-! ## Decoding `flagNativeCode c` to `flagNative p` -/

private theorem mapM_map_some {α β γ : Type*} (f : α → β) (g : β → Option γ) (h : α → γ)
    (ok : ∀ a, g (f a) = some (h a)) (xs : List α) :
    (xs.map f).mapM g = some (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ok, ih]

private theorem mapM_flatMap_some {α β γ : Type*} (f : α → List β) (g : β → Option γ)
    (h : α → List γ) (ok : ∀ a, (f a).mapM g = some (h a)) (xs : List α) :
    (xs.flatMap f).mapM g = some (xs.flatMap h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.mapM_append, ok, ih]
    rfl

private theorem decodeWire_lift {w v : ℕ} (hle : w ≤ v) {i : ℕ} {q : Fin w}
    (ok : GateCode.decodeWire w i = some q) :
    GateCode.decodeWire v i = some (Fin.castLEEmb hle q) := by
  unfold GateCode.decodeWire at ok ⊢
  split at ok
  · simp only [Option.some.injEq] at ok
    subst q
    rw [dite_eq_left (by omega : i < v)]
    rfl
  · simp at ok

private theorem mapM_decodeWire_lift {w v : ℕ} (hle : w ≤ v) (ts : List ℕ) (us : List (Fin w))
    (ok : ts.mapM (GateCode.decodeWire w) = some us) :
    ts.mapM (GateCode.decodeWire v) = some (us.map (Fin.castLEEmb hle)) := by
  induction ts generalizing us with
  | nil =>
    simp at ok; subst us; rfl
  | cons t ts ih =>
    cases ht : GateCode.decodeWire w t with
    | none => simp [ht] at ok
    | some u =>
      cases hrest : ts.mapM (GateCode.decodeWire w) with
      | none => simp [ht, hrest] at ok
      | some rest =>
        simp [ht, hrest] at ok
        subst us
        simp [decodeWire_lift hle ht, ih rest hrest]

private theorem decode_gate_lift {w v : ℕ} (hle : w ≤ v) {g : GateCode} {a : Gate (Fin w)}
    (ok : g.decode w = some a) :
    g.decode v = some (a.rename (Fin.castLEEmb hle)) := by
  cases g with
  | H i | S i | T i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨q, hq, rfl⟩ := ok
    simp [GateCode.decode, decodeWire_lift hle hq, Gate.rename]
  | cnot c t =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode, hc] at ok
    | some qc =>
      cases ht : GateCode.decodeWire w t with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some qt =>
        simp only [GateCode.decode, hc, ht, bind, Option.bind] at ok
        split at ok
        · next hne =>
          simp only [Option.some.injEq] at ok
          subst a
          simp [GateCode.decode, decodeWire_lift hle hc, decodeWire_lift hle ht, hne, Gate.rename]
        · simp at ok
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode, hc] at ok
    | some qc =>
      cases ht : ts.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some us =>
        simp only [GateCode.decode, hc, ht, bind, Option.bind] at ok
        split at ok
        · next hsep =>
          simp only [Option.some.injEq] at ok
          subst a
          have hfin : (us.map (Fin.castLEEmb hle)).toFinset = us.toFinset.map (Fin.castLEEmb hle) := by
            ext x
            simp [List.mem_map, Finset.mem_map]
          have hsep' : Fin.castLEEmb hle qc ∉ us.toFinset.map (Fin.castLEEmb hle) := by
            rw [Finset.mem_map']; exact hsep
          simp only [GateCode.decode, decodeWire_lift hle hc, mapM_decodeWire_lift hle ts us ht,
            bind, Option.bind, Gate.rename, hfin, dite_eq_left hsep']
        · simp at ok

private theorem decodeClock_lift {w v : ℕ} (hle : w ≤ v) {gs : List GateCode} {l : Layer (Fin w)}
    (ok : decodeClock w gs = some l) :
    decodeClock v gs = some (l.rename (Fin.castLEEmb hle)) := by
  cases hm : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock, hm] at ok
  | some as =>
    simp only [decodeClock, hm, bind, Option.bind] at ok
    split at ok
    · next hdis =>
      simp only [Option.some.injEq] at ok
      subst l
      have hm' : gs.mapM (GateCode.decode v) = some (as.map (Gate.rename (Fin.castLEEmb hle))) := by
        clear hdis
        induction gs generalizing as with
        | nil => simp at hm; subst as; rfl
        | cons g gs ih =>
          cases hg : g.decode w with
          | none => simp [hg] at hm
          | some a =>
            cases hrest : gs.mapM (GateCode.decode w) with
            | none => simp [hg, hrest] at hm
            | some rest =>
              simp [hg, hrest] at hm
              subst as
              simp [decode_gate_lift hle hg, ih rest hrest]
      have hdis' : (as.map (Gate.rename (Fin.castLEEmb hle))).Pairwise
          (fun g h => Disjoint g.support h.support) := by
        apply List.Pairwise.map _ _ hdis
        intro a b hab
        simpa [Gate.support_rename] using hab
      simp [decodeClock, hm', hdis', Layer.rename]
    · simp at ok

private theorem decode_tWire_eq {w : ℕ} {g : GateCode} {a : Gate (Fin w)}
    (ok : g.decode w = some a) :
    g.tWire = (FlagEncoding.tWire a).map Fin.val := by
  cases g with
  | H i | S i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨_, _, rfl⟩ := ok
    rfl
  | T i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨q, hq, rfl⟩ := ok
    unfold GateCode.decodeWire at hq
    split at hq
    · simp only [Option.some.injEq] at hq
      subst q
      rfl
    · simp at hq
  | cnot c t =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at ok
    case some qc =>
      cases ht : GateCode.decodeWire w t <;> simp [ht] at ok
      case some qt =>
        obtain ⟨_, rfl⟩ := ok; rfl
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at ok
    case some qc =>
      cases ht : ts.mapM (GateCode.decodeWire w) <;> simp [ht] at ok
      case some us =>
        obtain ⟨_, rfl⟩ := ok; rfl

theorem filterMap_tWire_of_decodeClock {w : ℕ} {gs : List GateCode} {l : Layer (Fin w)}
    (ok : decodeClock w gs = some l) :
    gs.filterMap GateCode.tWire = (FlagEncoding.ts l).map Fin.val := by
  cases hm : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock, hm] at ok
  | some as =>
    simp only [decodeClock, hm, bind, Option.bind] at ok
    split at ok
    · next hdis =>
      simp only [Option.some.injEq] at ok
      subst l
      unfold FlagEncoding.ts
      dsimp only
      clear hdis
      induction gs generalizing as with
      | nil => simp at hm; subst as; rfl
      | cons g gs ih =>
        cases hg : g.decode w with
        | none => simp [hg] at hm
        | some a =>
          cases hrest : gs.mapM (GateCode.decode w) with
          | none => simp [hg, hrest] at hm
          | some rest =>
            simp [hg, hrest] at hm
            subst as
            simp only [List.filterMap_cons, decode_tWire_eq hg, ih rest hrest]
            cases FlagEncoding.tWire a <;> simp
    · simp at ok

theorem tWire_lt_width_of_decode {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    ∀ gs ∈ c.clocks, ∀ q ∈ gs.filterMap GateCode.tWire, q < c.width := by
  intro gs hgs q hq
  have hex : ∃ l : Layer (Fin c.width), decodeClock c.width gs = some l := by
    have hmem : ∀ (rows : List (List GateCode)) (ps : Program (Fin c.width)),
        rows.mapM (decodeClock c.width) = some ps →
        ∀ r ∈ rows, ∃ l, decodeClock c.width r = some l := by
      intro rows ps hmap
      induction rows generalizing ps with
      | nil => intro _ hr; cases hr
      | cons r rs ih =>
        cases hr : decodeClock c.width r with
        | none => simp [hr] at hmap
        | some l =>
          cases hrs : rs.mapM (decodeClock c.width) with
          | none => simp [hr, hrs] at hmap
          | some ls =>
            simp [hr, hrs] at hmap
            intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨l, hr⟩
            · exact ih ls hrs r' hr'
    exact hmem c.clocks p ok gs hgs
  obtain ⟨l, hl⟩ := hex
  rw [filterMap_tWire_of_decodeClock hl] at hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact i.isLt

private theorem decodeClock_of_mapM {w : ℕ} {gs : List GateCode} {l : Layer (Fin w)}
    (hm : gs.mapM (GateCode.decode w) = some l.gates) :
    decodeClock w gs = some l := by
  simp only [decodeClock, hm, bind, Option.bind, dite_eq_left l.disjoint]

private theorem decodeClock_fanoutFlagsRow (n : ℕ) :
    decodeClock (7 * n + 1) (fanoutFlagsRow n) = some (fanoutFlagsLayer n) := by
  have hrange : ((List.range n).map (fun q => n + 1 + q)).mapM (GateCode.decodeWire (7 * n + 1)) =
      some ((List.finRange n).map flagWire) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact mapM_map_some (fun q : Fin n => n + 1 + q.val) (GateCode.decodeWire (7 * n + 1)) flagWire
      (fun q => GateCode.decodeWire_val (flagWire q))
      (List.finRange n)
  have hdrv : GateCode.decodeWire (7 * n + 1) n = some (drvWire n) :=
    GateCode.decodeWire_val (drvWire n)
  have hgate : (GateCode.fanout n ((List.range n).map (fun q => n + 1 + q))).decode (7 * n + 1) =
      some (Gate.fanout (drvWire n) (flagTargets n) (drvWire_not_mem_flagTargets n)) := by
    simp only [GateCode.decode, hdrv, hrange, bind, Option.bind]
    exact dite_eq_left (drvWire_not_mem_flagTargets n)
  simp [decodeClock, fanoutFlagsRow, fanoutFlagsLayer, hgate]

private theorem decode_H_val {n : ℕ} (w : Fin (7 * n + 1)) :
    (GateCode.H w.val).decode (7 * n + 1) = some (Gate.H w) := by
  simp [GateCode.decode]

private theorem decode_S_val {n : ℕ} (w : Fin (7 * n + 1)) :
    (GateCode.S w.val).decode (7 * n + 1) = some (Gate.S w) := by
  simp [GateCode.decode]

private theorem decode_T_val {n : ℕ} (w : Fin (7 * n + 1)) :
    (GateCode.T w.val).decode (7 * n + 1) = some (Gate.T w) := by
  simp [GateCode.decode]

private theorem decode_fanout3 {n : ℕ} (c t0 t1 t2 : Fin (7 * n + 1))
    (hsep : c ∉ ({t0, t1, t2} : Finset (Fin (7 * n + 1)))) :
    (GateCode.fanout c.val [t0.val, t1.val, t2.val]).decode (7 * n + 1) =
      some (Gate.fanout c {t0, t1, t2} hsep) := by
  have hfin : ([t0, t1, t2] : List (Fin (7 * n + 1))).toFinset = {t0, t1, t2} := by
    ext x; simp
  simp only [GateCode.decode, GateCode.decodeWire_val, List.mapM_cons, List.mapM_nil,
    bind, Option.bind, pure, hfin, dite_eq_left hsep]

private theorem decodeClock_hScratchRow {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (hScratchRow n (qs.map Fin.val)) = some (hScratchLayer qs hq) := by
  apply decodeClock_of_mapM
  simp only [hScratchRow, List.map_map, hScratchLayer]
  exact mapM_map_some _ _ _ (fun q => decode_H_val (scratchWire q)) qs

private theorem decodeClock_tScratchRow {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (tScratchRow n (qs.map Fin.val)) = some (tScratchLayer qs hq) := by
  apply decodeClock_of_mapM
  simp only [tScratchRow, List.map_map, tScratchLayer]
  exact mapM_map_some _ _ _ (fun q => decode_T_val (scratchWire q)) qs

private theorem decodeClock_encFanout0Row {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (encFanout0Row n (qs.map Fin.val)) =
      some (encFanoutLayer 0 qs hq) := by
  apply decodeClock_of_mapM
  simp only [encFanout0Row, List.map_map, encFanoutLayer]
  exact mapM_map_some _ _ _ (fun q =>
    decode_fanout3 (flagWire q) (auxWire q 0) (auxWire q 1) (auxWire q 3) _) qs

private theorem decodeClock_encFanout1Row {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (encFanout1Row n (qs.map Fin.val)) =
      some (encFanoutLayer 1 qs hq) := by
  apply decodeClock_of_mapM
  simp only [encFanout1Row, List.map_map, encFanoutLayer]
  exact mapM_map_some _ _ _ (fun q =>
    decode_fanout3 (dataWire q) (auxWire q 0) (auxWire q 2) (auxWire q 3) _) qs

private theorem decodeClock_encFanout2Row {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (encFanout2Row n (qs.map Fin.val)) =
      some (encFanoutLayer 2 qs hq) := by
  apply decodeClock_of_mapM
  simp only [encFanout2Row, List.map_map, encFanoutLayer]
  exact mapM_map_some _ _ _ (fun q =>
    decode_fanout3 (scratchWire q) (auxWire q 1) (auxWire q 2) (auxWire q 3) _) qs

private theorem decodeClock_tAll7Row {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (tAll7Row n (qs.map Fin.val)) = some (tAll7Layer qs hq) := by
  apply decodeClock_of_mapM
  simp only [tAll7Row, List.flatMap_map, tAll7Layer]
  refine mapM_flatMap_some _ _ _ (fun q => ?_) qs
  have h0 : (GateCode.T (n + 1 + q.val)).decode (7 * n + 1) = some (Gate.T (flagWire q)) :=
    decode_T_val (flagWire q)
  have h1 : (GateCode.T q.val).decode (7 * n + 1) = some (Gate.T (dataWire q)) :=
    decode_T_val (dataWire q)
  have h2 : (GateCode.T (2 * n + 1 + q.val)).decode (7 * n + 1) = some (Gate.T (scratchWire q)) :=
    decode_T_val (scratchWire q)
  have h3 : (GateCode.T (3 * n + 1 + 4 * q.val)).decode (7 * n + 1) = some (Gate.T (auxWire q 0)) :=
    decode_T_val (auxWire q 0)
  have h4 : (GateCode.T (3 * n + 1 + 4 * q.val + 1)).decode (7 * n + 1) = some (Gate.T (auxWire q 1)) :=
    decode_T_val (auxWire q 1)
  have h5 : (GateCode.T (3 * n + 1 + 4 * q.val + 2)).decode (7 * n + 1) = some (Gate.T (auxWire q 2)) :=
    decode_T_val (auxWire q 2)
  have h6 : (GateCode.T (3 * n + 1 + 4 * q.val + 3)).decode (7 * n + 1) = some (Gate.T (auxWire q 3)) :=
    decode_T_val (auxWire q 3)
  simp [tAll7Gates, h0, h1, h2, h3, h4, h5, h6]

private theorem decodeClock_sAux3Row {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    decodeClock (7 * n + 1) (sAux3Row n (qs.map Fin.val)) = some (sAux3Layer qs hq) := by
  apply decodeClock_of_mapM
  simp only [sAux3Row, List.flatMap_map, sAux3Layer]
  refine mapM_flatMap_some _ _ _ (fun q => ?_) qs
  have h0 : (GateCode.S (3 * n + 1 + 4 * q.val)).decode (7 * n + 1) = some (Gate.S (auxWire q 0)) :=
    decode_S_val (auxWire q 0)
  have h1 : (GateCode.S (3 * n + 1 + 4 * q.val + 1)).decode (7 * n + 1) = some (Gate.S (auxWire q 1)) :=
    decode_S_val (auxWire q 1)
  have h2 : (GateCode.S (3 * n + 1 + 4 * q.val + 2)).decode (7 * n + 1) = some (Gate.S (auxWire q 2)) :=
    decode_S_val (auxWire q 2)
  simp [sAux3Gates, h0, h1, h2]

private theorem decode_toffoliCodeRows {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    (toffoliCodeRows n (qs.map Fin.val)).mapM (decodeClock (7 * n + 1)) =
      some (toffoliProgram qs hq) := by
  simp [toffoliCodeRows, toffoliProgram,
    decodeClock_hScratchRow qs hq,
    decodeClock_encFanout0Row qs hq,
    decodeClock_encFanout1Row qs hq,
    decodeClock_encFanout2Row qs hq,
    decodeClock_tAll7Row qs hq,
    decodeClock_sAux3Row qs hq]

private theorem decode_flagRowCodes {n : ℕ} {gs : List GateCode} {l : Layer (Fin n)}
    (ok : decodeClock n gs = some l) :
    (flagRowCodes n gs).mapM (decodeClock (7 * n + 1)) = some (flagLayer l) := by
  have hts : gs.filterMap GateCode.tWire = (FlagEncoding.ts l).map Fin.val :=
    filterMap_tWire_of_decodeClock ok
  have hcl : decodeClock (7 * n + 1) (gs.filter (fun g => g.tWire.isNone)) =
      some (cliffordLayer l) :=
    decodeClock_lift (by omega : n ≤ 7 * n + 1) (CircuitCode.decodeClock_filter_clifford ok)
  simp only [flagRowCodes, hts, flagLayer, List.mapM_append, List.mapM_cons, List.mapM_nil,
    hcl, decode_toffoliCodeRows _ (ts_nodup l), decodeClock_tScratchRow _ (ts_nodup l)]
  rfl

theorem decode_flagNativeCode {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    (flagNativeCode c).decode = some (flagNative p) := by
  have hbody : ∀ (rows : List (List GateCode)) (ps : Program (Fin c.width)),
      rows.mapM (decodeClock c.width) = some ps →
      (rows.flatMap (flagRowCodes c.width)).mapM (decodeClock (7 * c.width + 1)) =
        some (ps.flatMap flagLayer) := by
    intro rows ps hmap
    induction rows generalizing ps with
    | nil => simp at hmap; subst ps; rfl
    | cons gs rows ih =>
      cases hgs : decodeClock c.width gs with
      | none => simp [hgs] at hmap
      | some l =>
        cases hrest : rows.mapM (decodeClock c.width) with
        | none => simp [hgs, hrest] at hmap
        | some rest =>
          simp [hgs, hrest] at hmap
          subst ps
          simp only [List.flatMap_cons, List.mapM_append, decode_flagRowCodes hgs, ih rest hrest]
          rfl
  change ([fanoutFlagsRow c.width] ++ c.clocks.flatMap (flagRowCodes c.width) ++
    [fanoutFlagsRow c.width]).mapM (decodeClock (7 * c.width + 1)) =
    some ([fanoutFlagsLayer c.width] ++ p.flatMap flagLayer ++ [fanoutFlagsLayer c.width])
  rw [List.mapM_append, List.mapM_append, List.mapM_cons, List.mapM_nil,
    decodeClock_fanoutFlagsRow, hbody c.clocks p ok]
  rfl

/-! ## Strict polynomial bit-length bound for `flagNativeCode` -/

private theorem length_putNat (k : ℕ) : (putNat k).length = k + 1 := by
  simp [putNat]

private theorem length_flatMap_le {α β : Type*} (f : α → List β) (xs : List α) (B : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have hxs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

private theorem fanoutFlagsRow_bytes_le (n : ℕ) :
    (putList putGate (fanoutFlagsRow n)).length ≤ 2 * n * n + 4 * n + 9 := by
  have htargets : (((List.range n).map (fun q => n + 1 + q)).flatMap putNat).length ≤
      n * (2 * n + 1) := by
    have h := length_flatMap_le putNat ((List.range n).map (fun q => n + 1 + q)) (2 * n + 1)
      (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have hql := List.mem_range.mp hq
        rw [length_putNat]
        omega)
    simpa [List.length_map, List.length_range] using h
  simp only [fanoutFlagsRow, putList, putGate, List.length_singleton, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_range,
    length_putNat]
  nlinarith

private theorem cliffordRowBytes_le (gs : List GateCode) :
    (putList putGate (gs.filter fun g => g.tWire.isNone)).length ≤ (putList putGate gs).length := by
  have hgates : ((gs.filter fun g => g.tWire.isNone).flatMap putGate).length ≤
      (gs.flatMap putGate).length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      cases keep : g.tWire.isNone <;> simp [keep] at *
      · omega
      · exact ih
  have hcnt := List.length_filter_le (fun g : GateCode => g.tWire.isNone) gs
  simp only [putList, List.length_append, length_putNat]
  omega

private theorem filterMap_tWire_length_le (gs : List GateCode) :
    (gs.filterMap GateCode.tWire).length ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp only [List.filterMap_cons, GateCode.tWire, List.length_cons] <;> omega

private theorem filter_add_filterMap_tWire (gs : List GateCode) :
    (gs.filter fun g => g.tWire.isNone).length + (gs.filterMap GateCode.tWire).length =
      gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.filter_cons, List.filterMap_cons, List.length_cons]
    cases g.tWire <;> simp <;> omega

theorem filterMap_tWire_eq_sub (gs : List GateCode) :
    (gs.filterMap GateCode.tWire).length = gs.length - (gs.filter fun g => g.tWire.isNone).length := by
  have h := filter_add_filterMap_tWire gs
  omega

private theorem toffoliCodeRows_bytes_le (n : ℕ) (ts : List ℕ) (hbound : ∀ q ∈ ts, q < n) :
    ((toffoliCodeRows n ts).flatMap (putList putGate)).length ≤
      12 + ts.length * (262 * n + 167) := by
  have hH : (putList putGate (hScratchRow n ts)).length ≤ 1 + ts.length * (3 * n + 4) := by
    have hm := length_flatMap_le (fun q => putGate (.H (2 * n + 1 + q))) ts (3 * n + 3)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, length_putNat]; omega)
    simp only [putList, hScratchRow, List.length_append, List.length_map, List.flatMap_map,
      length_putNat]
    nlinarith
  have hF0 : (putList putGate (encFanout0Row n ts)).length ≤ 1 + ts.length * (24 * n + 14) := by
    have hm := length_flatMap_le
      (fun q => putGate (.fanout (n + 1 + q)
        [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 3])) ts (24 * n + 13)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, putList, length_putNat]; omega)
    simp only [putList, encFanout0Row, List.length_append, List.length_map, List.flatMap_map,
      length_putNat]
    nlinarith
  have hF1 : (putList putGate (encFanout1Row n ts)).length ≤ 1 + ts.length * (24 * n + 14) := by
    have hm := length_flatMap_le
      (fun q => putGate (.fanout q
        [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3])) ts (24 * n + 13)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, putList, length_putNat]; omega)
    simp only [putList, encFanout1Row, List.length_append, List.length_map, List.flatMap_map,
      length_putNat]
    nlinarith
  have hF2 : (putList putGate (encFanout2Row n ts)).length ≤ 1 + ts.length * (24 * n + 14) := by
    have hm := length_flatMap_le
      (fun q => putGate (.fanout (2 * n + 1 + q)
        [3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3])) ts (24 * n + 13)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, putList, length_putNat]; omega)
    simp only [putList, encFanout2Row, List.length_append, List.length_map, List.flatMap_map,
      length_putNat]
    nlinarith
  have hT7 : (putList putGate (tAll7Row n ts)).length ≤ 1 + ts.length * (49 * n + 35) := by
    have hlen : (tAll7Row n ts).length = 7 * ts.length := by
      induction ts with
      | nil => simp [tAll7Row]
      | cons _ _ ih => simp [tAll7Row] at ih ⊢; omega
    have hm := length_flatMap_le
      (fun q => ([GateCode.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
        .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
        .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)]).flatMap putGate) ts (49 * n + 28)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, length_putNat]; omega)
    simp only [putList, tAll7Row, List.length_append, length_putNat, List.flatMap_assoc] at *
    rw [hlen]
    nlinarith
  have hS3 : (putList putGate (sAux3Row n ts)).length ≤ 1 + ts.length * (21 * n + 12) := by
    have hlen : (sAux3Row n ts).length = 3 * ts.length := by
      induction ts with
      | nil => simp [sAux3Row]
      | cons _ _ ih => simp [sAux3Row] at ih ⊢; omega
    have hm := length_flatMap_le
      (fun q => ([GateCode.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1),
        .S (3 * n + 1 + 4 * q + 2)]).flatMap putGate) ts (21 * n + 9)
      (fun q hq => by
        have := hbound q hq
        simp [putGate, length_putNat]; omega)
    simp only [putList, sAux3Row, List.length_append, length_putNat, List.flatMap_assoc] at *
    rw [hlen]
    nlinarith
  simp only [toffoliCodeRows, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  linarith

private theorem tScratchRow_bytes_le (n : ℕ) (ts : List ℕ) (hbound : ∀ q ∈ ts, q < n) :
    (putList putGate (tScratchRow n ts)).length ≤ 1 + ts.length * (3 * n + 6) := by
  have hm := length_flatMap_le (fun q => putGate (.T (2 * n + 1 + q))) ts (3 * n + 5)
    (fun q hq => by
      have := hbound q hq
      simp [putGate, length_putNat]; omega)
  simp only [putList, tScratchRow, List.length_append, List.length_map, List.flatMap_map,
    length_putNat]
  nlinarith

private theorem flagRowCodes_bytes_le (n : ℕ) (gs : List GateCode)
    (hbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n) :
    ((flagRowCodes n gs).flatMap (putList putGate)).length ≤
      (putList putGate gs).length + 25 + gs.length * (527 * n + 340) := by
  have hcl := cliffordRowBytes_le gs
  have htof := toffoliCodeRows_bytes_le n (gs.filterMap GateCode.tWire) hbound
  have hts := tScratchRow_bytes_le n (gs.filterMap GateCode.tWire) hbound
  have hk := filterMap_tWire_length_le gs
  simp only [flagRowCodes, List.flatMap_append, List.flatMap_singleton, List.length_append]
  have hmul : (gs.filterMap GateCode.tWire).length * (527 * n + 340) ≤
      gs.length * (527 * n + 340) := Nat.mul_le_mul_right _ hk
  linarith

private theorem rows_sum_length_le (rows : List (List GateCode)) :
    (rows.map List.length).sum ≤ (rows.flatMap (putList putGate)).length := by
  induction rows with
  | nil => simp
  | cons gs rows ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      putList, length_putNat]
    omega

theorem flagNativeCode_bits_length_lt (c : CircuitCode)
    (hT : ∀ gs ∈ c.clocks, ∀ q ∈ gs.filterMap GateCode.tWire, q < c.width) :
    (flagNativeCode c).bits.length < (c.bits.length + 2) ^ 7 := by
  let L := c.bits.length
  have hL_eq : L = (c.width + 1) + (c.clocks.length + 1) +
      (c.clocks.flatMap (putList putGate)).length := by
    simp only [L, CircuitCode.bits, putList, List.length_append, length_putNat]
    omega
  have hn_le : c.width ≤ L := by omega
  have hD_le : c.clocks.length ≤ L := by omega
  have hL_ge2 : 2 ≤ L := by omega
  have hrows_bytes : (c.clocks.flatMap (putList putGate)).length ≤ L := by omega
  have hsum_le : (c.clocks.map List.length).sum ≤ L :=
    (rows_sum_length_le c.clocks).trans hrows_bytes
  have hbody :
      (c.clocks.flatMap (fun gs => (flagRowCodes c.width gs).flatMap (putList putGate))).length ≤
      (c.clocks.flatMap (putList putGate)).length + 25 * c.clocks.length +
        (c.clocks.map List.length).sum * (527 * c.width + 340) := by
    have hrec : ∀ rows : List (List GateCode),
        (∀ gs ∈ rows, ∀ q ∈ gs.filterMap GateCode.tWire, q < c.width) →
        (rows.flatMap (fun gs => (flagRowCodes c.width gs).flatMap (putList putGate))).length ≤
        (rows.flatMap (putList putGate)).length + 25 * rows.length +
          (rows.map List.length).sum * (527 * c.width + 340) := by
      intro rows hR
      induction rows with
      | nil => simp
      | cons gs rows ih =>
        have h1 := flagRowCodes_bytes_le c.width gs (hR gs List.mem_cons_self)
        have h2 := ih (fun r hr => hR r (List.mem_cons_of_mem _ hr))
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          List.map_cons, List.sum_cons, Nat.add_mul]
        linarith
    exact hrec c.clocks hT
  have hfan := fanoutFlagsRow_bytes_le c.width
  have htotal : (flagNativeCode c).bits.length ≤ 531 * L ^ 2 + 407 * L + 23 := by
    rw [flagNativeCode_bits]
    simp only [List.length_append, length_putNat]
    have hprod1 : (c.clocks.map List.length).sum * (527 * c.width + 340) ≤ L * (527 * L + 340) :=
      Nat.mul_le_mul hsum_le (by omega)
    have hfanL : 2 * c.width * c.width + 4 * c.width + 9 ≤ 2 * L * L + 4 * L + 9 := by
      have : c.width * c.width ≤ L * L := Nat.mul_le_mul hn_le hn_le
      nlinarith
    nlinarith
  have hpow5 : 1024 ≤ (L + 2) ^ 5 := by
    have : (4 : ℕ) ^ 5 ≤ (L + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have hpow7 : (L + 2) ^ 7 = (L + 2) ^ 5 * (L + 2) ^ 2 := by
    rw [← pow_add]
  nlinarith

end DepthReduction.Uniform.FlagNativeUniform
