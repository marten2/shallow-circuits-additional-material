module

public import Init.Data.BitVec.Bitblast
public import DepthReduction.Exact.BoundedWrite

/-! # Carry lookahead over generate and propagate bits -/

@[expose] public section

namespace DepthReduction.Exact.CarryLookahead

/-- XOR of the contributions from each possible generating position,
together with the initial carry if every position propagates it. -/
def lookahead (generate propagate : Nat → Bool) (cin : Bool) (n : Nat) : Bool :=
  ((List.range n).map (fun j => generate j &&
    ((List.range n).drop (j + 1)).all propagate)).foldr xor
      (cin && (List.range n).all propagate)

private theorem push_and (xs : List Bool) (c p : Bool) :
    (xs.map (fun x => x && p)).foldr xor (c && p) = (xs.foldr xor c && p) := by
  cases p <;> induction xs <;> simp_all [Bool.and_false, Bool.and_true]

/-- At each step a new generate bit is included and older contributions
survive precisely when the new position propagates. -/
theorem lookahead_succ (generate propagate : Nat → Bool) (cin : Bool) (n : Nat) :
    lookahead generate propagate cin (n + 1) =
      xor (generate n) (lookahead generate propagate cin n && propagate n) := by
  have contributions :
      (List.range n).map (fun j => generate j &&
        ((List.range (n + 1)).drop (j + 1)).all propagate) =
      ((List.range n).map (fun j => generate j &&
        ((List.range n).drop (j + 1)).all propagate)).map (fun x => x && propagate n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have le : j + 1 ≤ n := Nat.succ_le_of_lt (List.mem_range.mp hj)
    simp [List.range_succ, List.drop_append, Nat.sub_eq_zero_of_le le, Bool.and_assoc]
  have dropLast : (List.range (n + 1)).drop (n + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  have terms :
      (List.range (n + 1)).map (fun j => generate j &&
        ((List.range (n + 1)).drop (j + 1)).all propagate) =
      ((List.range n).map (fun j => generate j &&
        ((List.range n).drop (j + 1)).all propagate)).map (fun x => x && propagate n) ++
      [generate n] := by
    calc
      _ = ((List.range n) ++ [n]).map (fun j => generate j &&
          ((List.range (n + 1)).drop (j + 1)).all propagate) :=
        congrArg (List.map _) List.range_succ
      _ = _ := by rw [List.map_append, contributions]; simp [dropLast]
  have init : (cin && (List.range (n + 1)).all propagate) =
      ((cin && (List.range n).all propagate) && propagate n) := by
    simp [List.range_succ, Bool.and_assoc]
  unfold lookahead
  rw [terms, init, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [← push_and]
  generalize ((List.range n).map (fun j => generate j &&
    ((List.range n).drop (j + 1)).all propagate)).map (fun x => x && propagate n) = xs
  generalize ((cin && (List.range n).all propagate) && propagate n) = c
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ih]
    cases x <;> cases generate n <;> simp

/-- Bit-vector carry has a sum of at most `n+1` generate and propagate
products. This also covers zero width and arbitrary initial carry. -/
theorem carry_eq {k : Nat} (a b : BitVec k) (cin : Bool) (n : Nat) :
    BitVec.carry n a b cin =
      lookahead (fun j => a.getLsbD j && b.getLsbD j)
        (fun j => xor (a.getLsbD j) (b.getLsbD j)) cin n := by
  induction n with
  | zero => simp [lookahead]
  | succ n ih =>
    rw [BitVec.carry_succ, lookahead_succ, ← ih]
    cases a.getLsbD n <;> cases b.getLsbD n <;>
      cases BitVec.carry n a b cin <;> decide

/-- The selected constant supplies the second operand of the same
lookahead formula. -/
theorem controlled_add_bit {k i : Nat} (hi : i < k) (c : Bool) (x d : BitVec k) :
    (x + (if c then d else 0#k)).getLsbD i =
      xor (x.getLsbD i) (xor (c && d.getLsbD i)
        (lookahead (fun j => x.getLsbD j && (c && d.getLsbD j))
          (fun j => xor (x.getLsbD j) (c && d.getLsbD j)) false i)) := by
  let y := if c then d else 0#k
  have select (j : Nat) : y.getLsbD j = (c && d.getLsbD j) := by
    cases c <;> simp [y]
  have h := BitVec.getLsbD_add_add_bool hi x y false
  rw [carry_eq] at h
  simp only [select] at h
  simpa [y] using h

/-- Two-word subtraction uses the complemented second operand and an
initial carry of one. -/
theorem subtract_bit {k i : Nat} (hi : i < k) (x y : BitVec k) :
    (x - y).getLsbD i = xor (x.getLsbD i) (xor ((~~~y).getLsbD i)
      (lookahead (fun j => x.getLsbD j && (~~~y).getLsbD j)
        (fun j => xor (x.getLsbD j) ((~~~y).getLsbD j)) true i)) := by
  have h := BitVec.getLsbD_add_add_bool hi x (~~~y) true
  rw [carry_eq] at h
  have one : (BitVec.ofBool true).setWidth k = 1#k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [one] at h
  simpa [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc] using h

/-- Rows for a carry over prepared generate and propagate wires. Repeated
labels are allowed. The final row represents the initial carry. -/
def polynomial {W : Type} (generate propagate : Nat → W) (cin : W) (n : Nat) : Bank.Poly W :=
  ((List.range n).map (fun j => generate j ::
    (((List.range n).drop (j + 1)).map propagate))) ++ [cin :: (List.range n).map propagate]

theorem polynomial_eval {W : Type} (generate propagate : Nat → W) (cin : W) (n : Nat)
    (x : W → Bool) :
    Bank.eval (polynomial generate propagate cin n) x =
      lookahead (x ∘ generate) (x ∘ propagate) (x cin) n := by
  simp [Bank.eval, polynomial, lookahead, List.foldr_map, Function.comp_def, -List.map_drop]

theorem polynomial_bounds {W : Type} (generate propagate : Nat → W) (cin : W) (n : Nat) :
    (polynomial generate propagate cin n).length = n + 1 ∧
      Bank.degreeLE (polynomial generate propagate cin n) (n + 1) := by
  constructor
  · simp [polynomial]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      simp only [List.length_cons, List.length_map, List.length_drop, List.length_range]
      omega
    · obtain rfl := List.mem_singleton.mp ht
      simp

open Circuit in
/-- Write all carry prefixes into arbitrary targets with clean scratch.
The source register already contains the generate, propagate, and initial
carry bits. The two wide copies are expanded by `BoundedWrite.expand`. -/
theorem write {W : Type} [Fintype W] [DecidableEq W]
    (generate propagate : Nat → W) (cin : W) (k : Nat) :
    let rows : Fin (k + 1) → Bank.Poly W := fun j => polynomial generate propagate cin j.val
    ∃ p : Program (BoundedWrite.Wires rows),
      depth p ≤ 100 * Nat.clog 2 (k + 2) + 4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires rows)) + 69 ∧
      Fintype.card (BoundedWrite.Wires rows) ≤ Fintype.card W + (k + 1) + (k + 1)^2 * (2 * (k + 2) + 1) ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, FanoutExpansion.IsOrdinary g) ∧
      ∀ ψ : Ket (W ⊕ Fin (k + 1)), run p (cleanInput ψ) = cleanInput (fun x =>
        ψ (CoherentWrite.move (fun v j => lookahead (v ∘ generate) (v ∘ propagate) (v cin) j.val)
          CoherentWrite.controls x)) := by
  intro rows
  have bound (j : Fin (k + 1)) : Bank.degreeLE (rows j) (k + 1) :=
    fun t ht => ((polynomial_bounds generate propagate cin j.val).2 t ht).trans
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt))
  obtain ⟨p, dep, ordinary, action⟩ := BoundedWrite.expand rows (k + 1) bound
  have count (ls : List (Fin (k + 1))) :
      (ls.map (fun j => (rows j).length)).sum ≤ (k + 1) * ls.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      have h := (polynomial_bounds generate propagate cin j.val).1
      change (rows j).length = j.val + 1 at h
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have hj := j.isLt
      omega
  have sites : (CoherentWrite.controls.map (fun j => (rows j).length)).sum ≤ (k + 1)^2 := by
    simpa [CoherentWrite.controls, pow_two] using count CoherentWrite.controls
  have scratch := (CoherentWrite.resources rows (k + 1) bound).2.trans
    (Nat.mul_le_mul_right _ sites)
  have width : Fintype.card (BoundedWrite.Wires rows) ≤ Fintype.card W + (k + 1) + (k + 1)^2 * (2 * (k + 2) + 1) := by
    dsimp only [BoundedWrite.Wires]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add_left scratch _
  refine ⟨p, by simpa only [Nat.add_assoc] using dep, width, ordinary, fun ψ => ?_⟩
  rw [action, CoherentWrite.write_exact]
  have values : CoherentWrite.values rows =
      fun v (j : Fin (k + 1)) => lookahead (v ∘ generate) (v ∘ propagate) (v cin) j.val := by
    funext v j
    exact polynomial_eval generate propagate cin j.val v
  rw [values]

end DepthReduction.Exact.CarryLookahead
