module

public import DepthReduction.Exact.SumCosetPrep
public import DepthReduction.Exact.SymmetricWeightOracle

/-! # Constant-depth supplied-coset circuit for a radix column -/

@[expose] public section

namespace DepthReduction.Exact.RadixColumn

open Circuit BigOperators WeightProbe SumCosetPrep

noncomputable section

set_option synthInstance.maxSize 512

abbrev Size (b : ℕ) := (2^b)^2 - 1
abbrev Out (b : ℕ) := Fin (2*b)
abbrev StateWire (b : ℕ) := ColumnInput b ⊕ Out b

def table {b : ℕ} (n : Fin (Size b + 1)) (i : Out b) : Bool := n.val.testBit i.val

abbrev ColumnWork (b : ℕ) := WeightFlagBank.Work (Size b)
abbrev Inner {b : ℕ} (w : ColumnWork b) :=
  (WeightFlagBank.Physical w ⊕ Out b) ⊕ WeightFlagBank.DecodeScratch (table (b := b))
abbrev Physical {b : ℕ} (w : ColumnWork b) := ColumnInput b ⊕ Inner w

def duplicate {b : ℕ} (x : ColumnInput b → Bool) : Fin (Size b) → Bool :=
  x ∘ source ∘ (unaryNumbering b).symm

/-- The wired duplicate list counts the original radix-`2^b` digits. -/
theorem count_of_digits {b : ℕ} (d : Fin (2^b + 1) → Fin (2^b)) :
    weight (duplicate (fun i => (d i.1).val.testBit i.2.val)) =
      ∑ r : Fin (2^b+1), (d r).val :=
  numbered_count d

def result {b : ℕ} (ψ : Ket (StateWire b)) : Ket (StateWire b) := fun v =>
  let d := v ∘ Sum.inl
  ψ (Sum.elim d (fun i => xor (v (.inr i)) ((weight (duplicate d)).testBit i.val)))

def restrict {b : ℕ} (x : Fin (Size b) → Bool) (ψ : Ket (Out b)) :
    Ket (Fin (Size b) ⊕ Out b) :=
  fun v => if v ∘ Sum.inl = x then ψ (v ∘ Sum.inr) else 0

def prepared {b : ℕ} (w : ColumnWork b) (x : Fin (Size b) → Bool) (ψ : Ket (Out b)) :
    Ket (Inner w) :=
  cleanInput (WeightFlagBank.extended w WeightFlagBank.allClear (restrict x ψ))

def input {b : ℕ} (w : ColumnWork b) (loaded : Bool) (ψ : Ket (StateWire b)) :
    Ket (Physical w) := fun v =>
  let d := v ∘ Sum.inl
  prepared w (if loaded then duplicate d else fun _ => false)
    (fun y => ψ (Sum.elim d y)) (v ∘ Sum.inr)

private def copySrc {b : ℕ} {w : ColumnWork b} : Inner w → Option (ColumnInput b)
  | .inl (.inl (.inl i)) => some (source ((unaryNumbering b).symm i))
  | _ => none

private def scatter {b : ℕ} (w : ColumnWork b) : Layer (Physical w) :=
  Scatter.layer copySrc

private theorem load {b : ℕ} (w : ColumnWork b) (ψ : Ket (StateWire b)) :
    run [scatter w] (input w false ψ) = input w true ψ := by
  funext v
  rw [run_singleton, scatter, Scatter.layer_act]
  let x := v ∘ Sum.inl
  let old := v ∘ Sum.inr
  let new := Scatter.copyWord (copySrc (w := w)) v ∘ Sum.inr
  have row (i : Fin (Size b)) :
      new (.inl (.inl (.inl i))) = xor (old (.inl (.inl (.inl i)))) (duplicate x i) := rfl
  have work (i : WeightFlagBank.DecodeScratch (table (b := b))) : new (.inr i) = old (.inr i) := by
    simp [new, old, Scatter.copyWord, copySrc]
  have out (i : Out b) : new (.inl (.inr i)) = old (.inl (.inr i)) := by
    simp [new, old, Scatter.copyWord, copySrc]
  have banks : new ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr = old ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr := by
    funext i
    simp [new, old, Scatter.copyWord, copySrc]
  have copied : new ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = (fun _ => false) ↔
      old ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = duplicate x := by
    simp only [funext_iff, Function.comp_apply, row]
    apply forall_congr'
    intro i
    cases old (.inl (.inl (.inl i))) <;> cases duplicate x i <;> decide
  change prepared w (fun _ => false) (fun y => ψ (Sum.elim x y)) new =
    prepared w (duplicate x) (fun y => ψ (Sum.elim x y)) old
  have copied' : (fun i => new (.inl (.inl (.inl i)))) = (fun _ => false) ↔
      (fun i => old (.inl (.inl (.inl i)))) = duplicate x := copied
  have banks' : (fun i => new (.inl (.inl (.inr i)))) =
      (fun i => old (.inl (.inl (.inr i)))) := banks
  simp only [prepared, cleanInput, WeightFlagBank.extended, WeightFlagBank.packed, restrict,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false,
    WeightFlagBank.allClear, work, out, banks', copied']
  by_cases clean : ∀ a : WeightFlagBank.DecodeScratch (table (b := b)), old (.inr a) = false <;>
    by_cases loaded : (fun i => old (.inl (.inl (.inl i)))) = duplicate x <;>
      simp only [clean, loaded, ite_true, ite_false]

private theorem erase {b : ℕ} (w : ColumnWork b) (ψ : Ket (StateWire b)) :
    run [scatter w] (input w true ψ) = input w false ψ := by
  rw [← load]
  funext v
  simp only [run_singleton, scatter, Scatter.layer_act, Scatter.copy_twice]

private theorem restricted_oracle {b : ℕ} (x : Fin (Size b) → Bool) (ψ : Ket (Out b)) :
    WeightFlagBank.oracle table (restrict x ψ) =
      restrict x (ψ ∘ fun y i => xor (y i) ((weight x).testBit i.val)) := by
  funext v
  by_cases h : v ∘ Sum.inl = x <;> simp [WeightFlagBank.oracle, restrict, table, h]

private theorem assemble {b : ℕ} (w : ColumnWork b) (p : Program (Inner w))
    (exactP : ∀ ψ : Ket (Fin (Size b) ⊕ Out b),
      run p (cleanInput (WeightFlagBank.extended w WeightFlagBank.allClear ψ)) =
        cleanInput (WeightFlagBank.extended w WeightFlagBank.allClear (WeightFlagBank.oracle table ψ))) :
    ∃ q : Program (Physical w), depth q ≤ depth p + 2 ∧
      ∀ ψ : Ket (StateWire b), run q (input w false ψ) = input w false (result ψ) := by
  let middle := parallel ([] : Program (ColumnInput b)) p
  let q := [scatter w] ++ middle ++ [scatter w]
  refine ⟨q, ?_, fun ψ => ?_⟩
  · have dm : depth middle = depth p := (parallel_depth ([] : Program (ColumnInput b)) p).trans (zero_max _)
    simp only [q, depth, List.length_append, List.length_singleton] at dm ⊢
    omega
  · have mid : run middle (input w true ψ) = input w true (result ψ) := by
      funext v
      let x := v ∘ Sum.inl
      let rest := v ∘ Sum.inr
      have join : Sum.elim x rest = v := by funext j; cases j <;> rfl
      have h := congrFun (Spectator.parallel_right_slice p (input w true ψ) x) rest
      change run middle (input w true ψ) (Sum.elim x rest) =
        run p (prepared w (duplicate x) (fun y => ψ (Sum.elim x y))) rest at h
      rw [join, prepared, exactP, restricted_oracle] at h
      exact h
    simp only [q, run_append]
    rw [load, mid, erase]

/-- Exact constant-depth XOR of the column count into its two-digit
output. All supplied cosets are restored, and all copies are erased. -/
theorem circuit (b : ℕ) :
    ∃ (w : ColumnWork b) (p : Program (Physical w)),
      depth p ≤ 30 * Manuscript.depthBound + 119 ∧
      ∀ ψ : Ket (StateWire b), run p (input w false ψ) = input w false (result ψ) := by
  obtain ⟨w, p, dep, _, exactP⟩ := WeightFlagBank.symmetric_oracle (table (b := b))
  obtain ⟨q, dq, eq⟩ := assemble w p exactP
  exact ⟨w, q, by omega, eq⟩

private theorem column_width_bound (C E b : ℕ) {w : ColumnWork b}
    (h : Fintype.card (Inner w) ≤ C * (Size b + 2*b + 4)^E) :
    Fintype.card (Physical w) ≤ (C+1) * (2^b + 4)^(2*E+2) := by
  let n := 2^b + 4
  have powPos : 0 < (2 : ℕ)^b := Nat.two_pow_pos b
  have pos : 1 ≤ n := by dsimp [n]; omega
  have small : b ≤ 2^b := Nat.lt_two_pow_self.le
  have hIn : Fintype.card (ColumnInput b) ≤ n^2 := by
    simp only [ColumnInput, Fintype.card_prod, Fintype.card_fin]
    dsimp [n]
    nlinarith [Nat.mul_le_mul_left (2^b + 1) small]
  have hSize : Size b + 2*b + 4 ≤ n^2 := by
    change (2^b)^2 - 1 + 2*b + 4 ≤ (2^b + 4)^2
    have t : (2^b)^2 - 1 ≤ (2^b)^2 := Nat.sub_le _ _
    nlinarith
  have inner : Fintype.card (Inner w) ≤ C * n^(2*E) := by
    refine h.trans ?_
    rw [pow_mul]
    gcongr
  have hN : n^2 ≤ n^(2*E+2) := Nat.pow_le_pow_right pos (by omega)
  have hE : n^(2*E) ≤ n^(2*E+2) := Nat.pow_le_pow_right pos (by omega)
  rw [show Fintype.card (Physical w) = Fintype.card (ColumnInput b) + Fintype.card (Inner w)
    from Fintype.card_sum]
  calc
    _ ≤ n^2 + C * n^(2*E) := Nat.add_le_add hIn inner
    _ ≤ n^(2*E+2) + C * n^(2*E+2) := by gcongr
    _ = _ := by change _ = (C+1) * n^(2*E+2); ring

/-- The column uses polynomial width in the radix and constant depth. -/
theorem circuit_polynomial :
    ∃ C E : ℕ, ∀ b,
      ∃ (w : ColumnWork b) (p : Program (Physical w)),
        depth p ≤ 30 * Manuscript.depthBound + 119 ∧
        Fintype.card (Physical w) ≤ C * (2^b + 4)^E ∧
        ∀ ψ : Ket (StateWire b), run p (input w false ψ) = input w false (result ψ) := by
  obtain ⟨C, E, h⟩ := WeightFlagBank.symmetric_polynomial
  refine ⟨C+1, 2*E+2, fun b => ?_⟩
  obtain ⟨w, p, dep, width, exactP⟩ := h (table (b := b))
  obtain ⟨q, dq, eq⟩ := assemble w p exactP
  have width' : Fintype.card (Inner w) ≤ C * (Size b + 2*b + 4)^E := by
    simpa only [Out, Fintype.card_fin] using width
  exact ⟨w, q, by omega, column_width_bound C E b width', eq⟩

end

end DepthReduction.Exact.RadixColumn
