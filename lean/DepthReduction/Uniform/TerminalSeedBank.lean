module

public import DepthReduction.Uniform.TerminalSeedTransfer

public import DepthReduction.Manuscript.Relay.StageAux2
/-! # Reconstructed ordinary seed bank from the original source tape

The tape queries recover the rotation bit and both entries of each
Clifford frame row. Decoding those values recovers the physical seed
block and its named polynomial. The list-valued reconstruction gives
the specification for a later bank serializer. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedBank

open Circuit CircuitCode SerializedScan TerminalSeedTransfer

def decodeCoord (n k : ℕ) : Option (Seed.Coord n) :=
  if h : k / 2 < n then
    some (⟨k / 2, h⟩, if k % 2 = 0 then .X else .Z)
  else none

@[simp] theorem decodeCoord_code {n : ℕ} (i : Seed.Coord n) :
    decodeCoord n (coordCode i) = some i := by
  obtain ⟨q, a⟩ := i
  have h := q.isLt
  have div : (2 * q.val + 1) / 2 = q.val := by omega
  cases a <;> simp [decodeCoord, coordCode, coordinate, axisBit, h, div]

/-- The raw query position uses the actual input length as its stride. -/
def position (t : Input) (clock wire : ℕ) : ℕ := clock * (t.length+1) + wire

def layerFromTape (n : ℕ) (t : Input) (clock : ℕ) : Seed.Layer n where
  rotation q :=
    if tBitQuery.eval t (position t clock q.val) = 1 then .T else .identity
  transfer i :=
    let get := fun f => (transferQuery i.2 f).eval t (position t clock i.1.val)
    (Fields.mk (get .first) (get .second) (get .count)).row.filterMap (decodeCoord n)

/-- The entire typed seed block is recovered from original gate bits,
including zero rotations and the exact ordered transfer entries. -/
theorem layerFromTape_ofPhysical {n : ℕ} (p : Program (Fin n)) (clock : Fin p.length)
    (ordinary : ∀ g ∈ p[clock.val].gates, Seed.ordinary g) :
    layerFromTape n (Input.ofList (encode p).bits) clock.val = Seed.ofPhysical p[clock.val] := by
  apply congrArg₂ Seed.Layer.mk
  · funext q
    have t := tBitQuery_ordinarySource p clock q
    have stage : (Manuscript.ofOrdinary p).stage
        ⟨clock.val, by simp [Manuscript.ofOrdinary_tDepth]⟩ =
        Manuscript.ordinaryStage p[clock.val] := by
      change (p.map Manuscript.ordinaryStage)[clock.val] = _
      exact List.getElem_map _
    rw [stage] at t
    change tBitQuery.eval _ _ = (decide ((Seed.ofPhysical p[clock.val]).rotation q = .T)).toNat at t
    change (if tBitQuery.eval (Input.ofList (encode p).bits) (gatePosition (encode p) clock.val q.val) = 1
      then Seed.Rotation.T else Seed.Rotation.identity) = _
    rw [t]
    change (if (decide ((Seed.ofPhysical p[clock.val]).rotation q = .T)).toNat = 1
      then Seed.Rotation.T else Seed.Rotation.identity) = (Seed.ofPhysical p[clock.val]).rotation q
    unfold Seed.ofPhysical
    split <;> simp_all
  · funext i
    have exactRow := transferQuery_ofPhysical p clock i ordinary
    change (((Fields.mk
      ((transferQuery i.2 .first).eval (Input.ofList (encode p).bits) (gatePosition (encode p) clock.val i.1.val))
      ((transferQuery i.2 .second).eval (Input.ofList (encode p).bits) (gatePosition (encode p) clock.val i.1.val))
      ((transferQuery i.2 .count).eval (Input.ofList (encode p).bits) (gatePosition (encode p) clock.val i.1.val))).row).filterMap
      (decodeCoord n)) = _
    rw [exactRow]
    simp only [List.filterMap_map, Function.comp_def, decodeCoord_code, List.filterMap_some]
    rfl

def previousFrameFromTape (n : ℕ) (t : Input) (clock : ℕ) :
    Seed.Coord n → Bank.Poly (Seed.Wire n) :=
  if clock = 0 then fun _ => [] else
    Seed.frame (layerFromTape n t (clock-1)) (clock-1)

/-- Actual source-clock bank. The first bank has an empty incoming
frame; every subsequent bank rereads the preceding clock's source data. -/
def bankFromTape (n : ℕ) (t : Input) (clock : ℕ) : Bank.Poly (Seed.Wire n) :=
  Seed.bank (layerFromTape n t clock) clock (previousFrameFromTape n t clock)

theorem bankFromTape_ofPhysical {n : ℕ} (p : Program (Fin n)) (clock : Fin p.length)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    bankFromTape n (Input.ofList (encode p).bits) clock.val =
      Seed.bank (Seed.ofPhysical p[clock.val]) clock.val
        (if h : clock.val = 0 then fun _ => [] else
          Seed.frame (Seed.ofPhysical p[clock.val-1]) (clock.val-1)) := by
  unfold bankFromTape previousFrameFromTape
  rw [layerFromTape_ofPhysical p clock (ordinary _ (List.getElem_mem ..))]
  split
  · rfl
  · have hl : clock.val - 1 < p.length := (Nat.sub_le _ _).trans_lt clock.isLt
    rw [layerFromTape_ofPhysical p ⟨clock.val-1, hl⟩ (ordinary _ (List.getElem_mem ..))]


private theorem bank_perm {n : ℕ} (l r : Seed.Layer n) (clock : ℕ)
    (prev : Seed.Coord n → Bank.Poly (Seed.Wire n))
    (rot : l.rotation = r.rotation) (rows : ∀ i, (l.transfer i).Perm (r.transfer i)) :
    (Seed.bank l clock prev).Perm (Seed.bank r clock prev) := by
  simp only [Seed.bank, Bank.sum, ← List.flatMap_def]
  apply List.Perm.flatMap_left
  intro i _
  have phase : Seed.phase l clock i = Seed.phase r clock i := by simp [Seed.phase, rot]
  rw [phase]
  unfold Bank.mul
  apply List.Perm.flatMap_right
  apply List.Perm.append_left
  exact (rows i).flatMap_right prev

open Manuscript in
private theorem block_ordinary {n : ℕ} (p : Program (Fin n)) (j : ℕ) (hj : j < p.length) :
    (ofOrdinary p).blocks[j]? =
      some ⟨(Seed.ofPhysical p[j]).rotation,
        Seed.Native.Spread.transfers (ordinaryStage p[j]).clifford⟩ := by
  simp only [Source.blocks, ofOrdinary]
  rw [List.getElem?_append_left (by simpa using hj)]
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
  rfl

open Manuscript in
private theorem previousFrame_eq {n : ℕ} (p : Program (Fin n)) (clock : ℕ)
    (bound : clock ≤ p.length) (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    previousFrameFromTape n (Input.ofList (encode p).bits) clock =
      prevAt (fun _ => []) 0 (ofOrdinary p).blocks clock := by
  cases clock with
  | zero => rfl
  | succ j =>
    have hj : j < p.length := by omega
    simp only [previousFrameFromTape, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      prevAt, block_ordinary p j hj, Nat.zero_add]
    rw [layerFromTape_ofPhysical p ⟨j,hj⟩ (ordinary _ (List.getElem_mem ..))]
    rfl

open Manuscript in
/-- The reconstructed source-clock bank has exactly the monomials of
the manuscript's ordinary relayed bank. Its order is determined by the
native gate update, preserving the phase polynomial. -/
theorem bankFromTape_relayed {n : ℕ} (p : Program (Fin n)) (clock : Fin p.length)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (bankFromTape n (Input.ofList (encode p).bits) clock.val).Perm
      (Relay.bankPoly (ofOrdinary p) clock.val) := by
  unfold bankFromTape Relay.bankPoly Relay.blockAt
  rw [layerFromTape_ofPhysical p clock (ordinary _ (List.getElem_mem ..)),
    previousFrame_eq p clock.val clock.isLt.le ordinary, List.getD_eq_getElem?_getD,
    block_ordinary p clock.val clock.isLt, Option.getD_some]
  apply bank_perm
  · rfl
  · exact ordinaryStage_transfer_perm _ (ordinary _ (List.getElem_mem ..))


def finalBankFromTape (n : ℕ) (t : Input) (depth : ℕ) : Bank.Poly (Seed.Wire n) :=
  Seed.bank ⟨fun _ => .identity, fun i => [i]⟩ depth (previousFrameFromTape n t depth)

open Manuscript in
/-- The ordinary source's final write-only relayed bank uses the identity
transfer and the previously decoded frame, including empty circuits. -/
theorem finalBankFromTape_relayed {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (finalBankFromTape n (Input.ofList (encode p).bits) p.length).Perm
      (Relay.bankPoly (ofOrdinary p) p.length) := by
  unfold finalBankFromTape Relay.bankPoly Relay.blockAt
  rw [previousFrame_eq p p.length le_rfl ordinary, List.getD_eq_getElem?_getD]
  have last : (ofOrdinary p).blocks[p.length]? =
      some ⟨fun _ => .identity, Seed.Native.Spread.transfers []⟩ := by
    unfold Source.blocks ofOrdinary
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [last, Option.getD_some]
  apply bank_perm
  · rfl
  · intro i
    let l : Layer (Fin n) := ⟨[], by simp⟩
    have h := ordinaryStage_transfer_perm l (by simp [l]) i
    exact h

end DepthReduction.Uniform.TerminalSeedBank
