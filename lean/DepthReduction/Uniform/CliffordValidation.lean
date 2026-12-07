module

public import DepthReduction.Uniform.SerializedClifford
public import DepthReduction.Uniform.CircuitUniform

/-! # Validation of the serialized Clifford compiler

A successful parse recovers the raw description verbatim. Gate
validation may identify different fanout target lists, so compatibility
with Clifford filtering is proved separately at the decoding boundary.
-/

@[expose] public section

namespace DepthReduction.Uniform

open Circuit Manuscript

namespace CircuitCode

/-- Successful unary parsing identifies all consumed bits. -/
theorem getNat_consumes {bs rest : List Bool} {n : ℕ} (ok : getNat bs = some (n, rest)) :
    bs = putNat n ++ rest := by
  induction bs generalizing n rest with
  | nil => simp [getNat] at ok
  | cons v bs ih =>
    cases v with
    | false =>
      simp [getNat] at ok
      obtain ⟨rfl, rfl⟩ := ok
      rfl
    | true =>
      cases hh : getNat bs with
      | none => simp [getNat, hh] at ok
      | some pair =>
        obtain ⟨k, tail⟩ := pair
        simp [getNat, hh] at ok
        obtain ⟨rfl, rfl⟩ := ok
        rw [ih hh]
        simp [putNat, List.replicate_succ]

theorem getMany_consumes {α : Type} (put : α → List Bool)
    (get : List Bool → Option (α × List Bool))
    (consume : ∀ {x bs rest}, get bs = some (x, rest) → bs = put x ++ rest)
    {k : ℕ} {bs rest : List Bool} {xs : List α} (ok : getMany get k bs = some (xs, rest)) :
    xs.length = k ∧ bs = xs.flatMap put ++ rest := by
  induction k generalizing bs rest xs with
  | zero =>
    simp [getMany] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases hd : get bs with
    | none => simp [getMany, hd] at ok
    | some head =>
      obtain ⟨a, next⟩ := head
      cases ht : getMany get k next with
      | none => simp [getMany, hd, ht] at ok
      | some tail =>
        obtain ⟨as, tail⟩ := tail
        simp [getMany, hd, ht] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨len, hb⟩ := ih ht
        simp [len, consume hd, hb, List.append_assoc]

theorem getList_consumes {α : Type} (put : α → List Bool)
    (get : List Bool → Option (α × List Bool))
    (consume : ∀ {x bs rest}, get bs = some (x, rest) → bs = put x ++ rest)
    {bs rest : List Bool} {xs : List α} (ok : getList get bs = some (xs, rest)) :
    bs = putList put xs ++ rest := by
  cases hh : getNat bs with
  | none => simp [getList, hh] at ok
  | some head =>
    obtain ⟨n, next⟩ := head
    have ht : getMany get n next = some (xs, rest) := by simpa [getList, hh] using ok
    obtain ⟨len, hb⟩ := getMany_consumes put get consume ht
    rw [getNat_consumes hh, hb, ← len]
    simp [putList, List.append_assoc]

theorem getGate_consumes {bs rest : List Bool} {g : GateCode}
    (ok : getGate bs = some (g, rest)) : bs = putGate g ++ rest := by
  cases htag : getNat bs with
  | none => simp [getGate, htag] at ok
  | some tagField =>
    obtain ⟨tag, mid⟩ := tagField
    cases hport : getNat mid with
    | none => simp [getGate, htag, hport] at ok
    | some portField =>
      obtain ⟨q, next⟩ := portField
      have shape : bs = putNat tag ++ putNat q ++ next := by
        rw [getNat_consumes htag, getNat_consumes hport, List.append_assoc]
      simp only [getGate, htag, hport, bind, Option.bind] at ok
      split at ok
      next =>
        simp at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact shape
      next =>
        simp at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact shape
      next =>
        simp at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact shape
      next =>
        cases hr : getNat next with
        | none => simp [hr] at ok
        | some rhs =>
          obtain ⟨t, tail⟩ := rhs
          simp [hr] at ok
          obtain ⟨rfl, rfl⟩ := ok
          rw [shape, getNat_consumes hr]
          simp [putGate, List.append_assoc]
      next =>
        cases hr : getList getNat next with
        | none => simp [hr] at ok
        | some rhs =>
          obtain ⟨ts, tail⟩ := rhs
          simp [hr] at ok
          obtain ⟨rfl, rfl⟩ := ok
          rw [shape, getList_consumes _ _ getNat_consumes hr]
          simp [putGate, List.append_assoc]
      next => simp at ok

/-- The bit grammar is canonical for the raw record it parses. -/
theorem parse_consumes {bs : List Bool} {c : CircuitCode} (ok : parse bs = some c) :
    bs = c.bits := by
  cases hw : getNat bs with
  | none => simp [parse, hw] at ok
  | some widthField =>
    obtain ⟨w, mid⟩ := widthField
    cases hs : getList (getList getGate) mid with
    | none => simp [parse, hw, hs] at ok
    | some finish =>
      obtain ⟨ls, rest⟩ := finish
      cases rest with
      | nil =>
        simp [parse, hw, hs] at ok
        subst c
        rw [getNat_consumes hw, getList_consumes _ _
          (fun h => getList_consumes _ _ getGate_consumes h) hs]
        simp [bits]
      | cons _ _ => simp [parse, hw, hs] at ok

end CircuitCode

theorem GateCode.decode_keep {w : ℕ} {g : GateCode} {a : Gate (Fin w)}
    (h : g.decode w = some a) : g.tWire.isNone = FlagEncoding.keep (fun _ => false) a := by
  cases g with
  | H i | S i | T i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at h
    obtain ⟨q, _, rfl⟩ := h
    rfl
  | cnot c t =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at h
    case some q =>
      cases ht : GateCode.decodeWire w t <;> simp [ht] at h
      case some u =>
        obtain ⟨_, rfl⟩ := h
        rfl
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at h
    case some q =>
      cases ht : ts.mapM (GateCode.decodeWire w) <;> simp [ht] at h
      case some us =>
        obtain ⟨_, rfl⟩ := h
        rfl

namespace CircuitCode

private theorem mapM_filter_clifford {w : ℕ} (gs : List GateCode) (as : List (Gate (Fin w)))
    (ok : gs.mapM (GateCode.decode w) = some as) :
    (gs.filter (fun g => g.tWire.isNone)).mapM (GateCode.decode w) =
      some (as.filter (FlagEncoding.keep (fun _ => false))) := by
  induction gs generalizing as with
  | nil =>
    simp at ok
    subst as
    rfl
  | cons g gs ih =>
    cases h : g.decode w with
    | none => simp [h] at ok
    | some a =>
      cases ht : gs.mapM (GateCode.decode w) with
      | none => simp [h, ht] at ok
      | some rest =>
        simp [h, ht] at ok
        subst as
        rw [List.filter_cons, List.filter_cons, GateCode.decode_keep h]
        cases hk : FlagEncoding.keep (fun _ => false) a <;> simp [h, ih _ ht]

theorem decodeClock_filter_clifford {w : ℕ} {gs : List GateCode} {l : Layer (Fin w)}
    (ok : decodeClock w gs = some l) :
    decodeClock w (gs.filter (fun g => g.tWire.isNone)) =
      some (FlagEncoding.selected (fun _ => false) l) := by
  cases raw : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock, raw] at ok
  | some as =>
    have h := mapM_filter_clifford gs as raw
    simp [decodeClock, raw] at ok
    obtain ⟨dis, rfl⟩ := ok
    simp [decodeClock, h, FlagEncoding.selected, dis.filter _]

theorem decode_ordinaryClifford {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    c.ordinaryClifford.decode = some ((ofOrdinary p).stages.flatMap Stage.clifford) := by
  have semantic (ls : Program (Fin c.width)) :
      (ofOrdinary ls).stages.flatMap Stage.clifford =
        ls.map (FlagEncoding.selected (fun _ => false)) := by
    rw [ofOrdinary, List.flatMap_map]
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have h := congrArg (fun rows => FlagEncoding.selected (fun _ => false) l :: rows) ih
      simpa [ordinaryStage] using h
  have spec (ls : List (List GateCode)) (p : Program (Fin c.width))
      (ok : ls.mapM (decodeClock c.width) = some p) :
      (ls.map (List.filter fun g => g.tWire.isNone)).mapM (decodeClock c.width) =
        some (p.map (FlagEncoding.selected (fun _ => false))) := by
    induction ls generalizing p with
    | nil =>
      simp at ok
      subst p
      rfl
    | cons l ls ih =>
      cases hl : decodeClock c.width l with
      | none => simp [hl] at ok
      | some r =>
        cases ht : ls.mapM (decodeClock c.width) with
        | none => simp [hl, ht] at ok
        | some rest =>
          simp [hl, ht] at ok
          subst p
          simp [decodeClock_filter_clifford hl, ih _ ht]
  rw [semantic p]
  exact spec _ _ ok

end CircuitCode

namespace SerializedScan

/-- The fixed transducer validates as an ordinary-source Clifford
compiler on every accepted native description. -/
theorem clifford_logspaceCompiles :
    LogspaceCompiles (fun p q =>
      q = ⟨p.1, (ofOrdinary p.2).stages.flatMap Stage.clifford⟩) := by
  refine ⟨cliffordTransducer, fun bs src ok => ?_⟩
  cases hp : CircuitCode.parse bs with
  | none => simp [CircuitCode.read, hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read, hp, hd] at ok
    | some p =>
      have he : ⟨c.width, p⟩ = src := by
        simpa [CircuitCode.read, hp, hd] using ok
      subst src
      refine ⟨⟨c.width, (ofOrdinary p).stages.flatMap Stage.clifford⟩, ?_, rfl⟩
      rw [CircuitCode.parse_consumes hp, clifford_compute, CircuitCode.read_bits,
        CircuitCode.decode_ordinaryClifford hd]
      rfl

end SerializedScan

end DepthReduction.Uniform
