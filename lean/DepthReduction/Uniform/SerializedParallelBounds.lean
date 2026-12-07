module

public import DepthReduction.Uniform.CircuitEncoding

/-! # Capacity bound for serialized parallel circuit output

The counted format uses unary fields, including the shifted wire
numbers of the right bank. This bounds the actual output tape length,
including headers, for an arbitrary pair of encoded circuit records.
-/

@[expose] public section

namespace DepthReduction.Uniform

open CircuitCode

private theorem putNat_shift_length_le (shift n : ℕ) :
    (putNat (shift+n)).length ≤ (shift+1)*(putNat n).length := by
  simp only [putNat, List.length_append, List.length_replicate, List.length_singleton,
    Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega

private theorem flatMap_mapped_length_le {α β γ : Type} (f : α → β) (g : α → List γ)
    (g' : β → List γ) (d : ℕ) (bound : ∀ x, (g' (f x)).length ≤ d * (g x).length) :
    ∀ xs : List α, ((xs.map f).flatMap g').length ≤ d * (xs.flatMap g).length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (bound x) ih

/-- The shifted unary wire numbers never increase the encoded size of
a gate by more than the shift plus one. This includes fanout targets. -/
theorem putGate_shift_length_le (shift : ℕ) (g : GateCode) :
    (putGate (g.mapWires (shift + ·))).length ≤ (shift+1)*(putGate g).length := by
  have same (k : ℕ) : k ≤ (shift+1)*k :=
    Nat.le_mul_of_pos_left _ (by omega)
  cases g with
  | H i | S i | T i =>
    simp only [GateCode.mapWires, putGate, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (same _) (putNat_shift_length_le shift i)
  | cnot c t =>
    simp only [GateCode.mapWires, putGate, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (same _) (putNat_shift_length_le shift c))
      (putNat_shift_length_le shift t)
  | fanout c ts =>
    simp only [GateCode.mapWires, putGate, putList, List.length_append, List.length_map, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (same _) (putNat_shift_length_le shift c))
      (Nat.add_le_add (same _) (flatMap_mapped_length_le (shift + ·) putNat putNat
        (shift+1) (putNat_shift_length_le shift) ts))

/-- The row-count field is unchanged by shifting the wires. -/
theorem putRow_shift_length_le (shift : ℕ) (row : List GateCode) :
    (putList putGate (row.map (GateCode.mapWires (shift + ·)))).length ≤
      (shift+1)*(putList putGate row).length := by
  simp only [putList, List.length_append, List.length_map, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
    (flatMap_mapped_length_le (GateCode.mapWires (shift + ·)) putGate putGate
      (shift+1) (putGate_shift_length_le shift) row)

private theorem putRow_append_length (left right : List GateCode) :
    (putList putGate (left ++ right)).length + 1 =
      (putList putGate left).length + (putList putGate right).length := by
  simp [putList, putNat, List.flatMap_append]
  omega

/-- Merging corresponding rows never exceeds the sum of their serialized
payload lengths, even when one program has more rows. -/
theorem parallelRows_payload_length_le (left right : List (List GateCode)) :
    ((parallelRows left right).flatMap (putList putGate)).length ≤
      (left.flatMap (putList putGate)).length + (right.flatMap (putList putGate)).length := by
  induction left generalizing right with
  | nil => simp [parallelRows]
  | cons a as ih =>
    cases right with
    | nil => simp [parallelRows]
    | cons b bs =>
      have head := putRow_append_length a b
      have tail := ih bs
      simp only [parallelRows, List.flatMap_cons, List.length_append]
      omega

/-- The parallel bit tape has quadratic capacity in the combined input
length. The concrete heterogeneous width and row headers are included. -/
theorem parallelCode_bits_length_lt (left right : CircuitCode) :
    (parallelCode left right).bits.length < (left.bits.length + right.bits.length + 2)^2 := by
  let bytes := putList putGate
  let rightShift := right.clocks.map (List.map (GateCode.mapWires (left.width + ·)))
  have payload := parallelRows_payload_length_le left.clocks rightShift
  change ((parallelRows left.clocks rightShift).flatMap bytes).length ≤
    (left.clocks.flatMap bytes).length + (rightShift.flatMap bytes).length at payload
  have shifted : (rightShift.flatMap bytes).length ≤
      (left.width+1)*(right.clocks.flatMap bytes).length :=
    flatMap_mapped_length_le _ bytes bytes (left.width+1) (putRow_shift_length_le left.width) _
  let N := left.bits.length + right.bits.length
  have size (c : CircuitCode) :
      c.bits.length = c.width + 1 + (c.clocks.length + 1) + (c.clocks.flatMap bytes).length := by
    simp only [bits, bytes, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have nv : N = left.width + 1 + (left.clocks.length+1) + (left.clocks.flatMap bytes).length +
    (right.width + 1 + (right.clocks.length+1) + (right.clocks.flatMap bytes).length) := by
    simp only [N, size]
  have hv : (parallelCode left right).bits.length =
      left.width + right.width + 1 + (max left.clocks.length right.clocks.length+1) +
      ((parallelRows left.clocks rightShift).flatMap bytes).length := by
    rw [size]
    simp only [parallelCode, rightShift, parallelRows_length, List.length_map]
  have frame : left.width + right.width + 1 + (max left.clocks.length right.clocks.length + 1) +
      (left.clocks.flatMap bytes).length + (right.clocks.flatMap bytes).length ≤ N := by
    have depth : max left.clocks.length right.clocks.length ≤ left.clocks.length + right.clocks.length :=
      max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
    omega
  have overhead :
      (parallelCode left right).bits.length ≤ N + left.width * (right.clocks.flatMap bytes).length := by
    rw [Nat.add_mul, Nat.one_mul] at shifted
    omega
  have bound : left.width * (right.clocks.flatMap bytes).length ≤ N * N :=
    Nat.mul_le_mul (by omega) (by omega)
  have strict (n : ℕ) : n + n*n < (n+2)^2 := by
    simp only [pow_two, Nat.mul_add, Nat.add_mul]
    omega
  exact (overhead.trans (Nat.add_le_add_left bound _)).trans_lt (strict N)

end DepthReduction.Uniform
