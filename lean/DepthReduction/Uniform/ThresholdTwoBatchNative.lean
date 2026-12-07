module

public import DepthReduction.Uniform.ThresholdTwoBatchEmit
public import DepthReduction.LinearAction

/-! # Decoded threshold batches on the numbered native layout -/

@[expose] public section

namespace DepthReduction.Uniform.ThresholdTwoBatch

open Circuit CircuitCode NativeBank
open scoped BigOperators

def rowEmbed (n : ℕ) (i : Fin n) : Fin 3 ↪ Fin (3*n) where
  toFun j := ⟨j.val+3*i.val, by
    have h := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt i.isLt)
    have hj := j.isLt
    omega⟩
  inj' := by intro a b eq; apply Fin.ext; have v := congrArg Fin.val eq; simpa using v

private theorem rowEmbed_val (n : ℕ) (i : Fin n) (j : Fin 3) :
    (rowEmbed n i j).val = j.val+3*i.val := rfl

theorem rowEmbed_div (n : ℕ) (i : Fin n) (j : Fin 3) :
    (rowEmbed n i j).val/3 = i.val := by
  rw [rowEmbed_val, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem rowEmbed_disjoint {n : ℕ} {i j : Fin n} (h : i ≠ j) (a b : Fin 3) :
    rowEmbed n i a ≠ rowEmbed n j b := by
  intro eq
  apply h
  apply Fin.ext
  simpa only [rowEmbed_div] using congrArg (fun z : Fin (3*n) => z.val/3) eq

def placedGate (rows : List Row) (clock : ℕ) (i : Fin rows.length) :
    Gate (Fin (3*rows.length)) :=
  (slot clock rows[i.val].cutoff rows[i.val].negate).rename (rowEmbed rows.length i)

private theorem placedGate_disjoint (rows : List Row) (clock : ℕ)
    {i j : Fin rows.length} (h : i ≠ j) :
    Disjoint (placedGate rows clock i).support (placedGate rows clock j).support := by
  rw [Finset.disjoint_left]
  intro x hi hj
  simp only [placedGate, Gate.support_rename, Finset.mem_map] at hi hj
  obtain ⟨a,_,rfl⟩ := hi
  obtain ⟨b,_,eq⟩ := hj
  exact rowEmbed_disjoint h a b eq.symm

@[no_expose] def clockLayer (rows : List Row) (clock : ℕ) : Layer (Fin (3*rows.length)) :=
  ⟨(List.finRange rows.length).map (placedGate rows clock),
    List.Pairwise.map _ (fun _ _ h => placedGate_disjoint rows clock h) (List.nodup_finRange _)⟩

theorem clockLayer_gates (rows : List Row) (clock : ℕ) :
    (clockLayer rows clock).gates = (List.finRange rows.length).map (placedGate rows clock) := by
  unfold clockLayer
  rfl

def nativeBatch (rows : List Row) : Program (Fin (3*rows.length)) :=
  (List.range clocks).map (clockLayer rows)

theorem nativeBatch_depth (rows : List Row) : depth (nativeBatch rows) = clocks := by
  simp [nativeBatch,depth]

private theorem clockData_decode (rows : List Row) (clock : ℕ) :
    decodeClock (3*rows.length) (clockData rows clock) = some (clockLayer rows clock) := by
  let shift (i : Fin rows.length) (q : ℕ) := q+3*i.val
  have each (is : List (Fin rows.length)) :
      (is.map (fun i => (GateCode.encode (slot clock rows[i.val].cutoff rows[i.val].negate)).mapWires
        (shift i))).mapM (GateCode.decode (3*rows.length)) = some (is.map (placedGate rows clock)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.mapM_cons]
      rw [GateCode.decode_mapWires_encode (shift i) (rowEmbed rows.length i) (fun _ => rfl)]
      rw [ih]
      rfl
  have checked : (clockData rows clock).mapM (GateCode.decode (3*rows.length)) =
      some (clockLayer rows clock).gates := each _
  unfold decodeClock
  rw [checked]
  change (if h : _ then some (Layer.mk (clockLayer rows clock).gates h) else none) = _
  rw [dite_eq_left (clockLayer rows clock).disjoint]

theorem batchCode_decode (rows : List Row) :
    (batchCode rows).decode = some (nativeBatch rows) := by
  change ((List.range clocks).map (clockData rows)).mapM (decodeClock (3*rows.length)) = _
  unfold nativeBatch
  generalize List.range clocks = ts
  induction ts with
  | nil => rfl
  | cons j js ih => simp [List.mapM_cons,clockData_decode,ih]

theorem emitBatch_read (rows : List Row) :
    CircuitCode.read (emitBatch.output (batchTape rows)).toList =
      some ⟨3*rows.length,nativeBatch rows⟩ := by
  rw [emitBatch_output,Input.toList_ofList,read_bits,batchCode_decode]
  rfl

end DepthReduction.Uniform.ThresholdTwoBatch
