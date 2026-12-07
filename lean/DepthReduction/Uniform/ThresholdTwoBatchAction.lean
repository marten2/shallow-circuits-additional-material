module

public import DepthReduction.Uniform.ThresholdTwoBatchNative
public import DepthReduction.NativeBank

/-! # Coherent action of the generated threshold batch -/

@[expose] public section

namespace DepthReduction.Uniform.ThresholdTwoBatch

open Circuit NativeBank
open scoped BigOperators

private def rowProduct {n : ℕ} (f : Fin n → Ket (Fin 3)) : Ket (Fin (3*n)) :=
  fun x => ∏ i, f i (x ∘ rowEmbed n i)

private theorem embed_other {n : ℕ} {i j : Fin n} (different : j ≠ i) (b : Fin 3) :
    rowEmbed n j b ∉ Set.range (rowEmbed n i) := by
  rintro ⟨a,eq⟩
  apply different
  apply Fin.ext
  simpa only [rowEmbed_div] using congrArg (fun w : Fin (3*n) => w.val / 3) eq.symm

private theorem gate_product {n : ℕ} (i : Fin n) (g : Gate (Fin 3))
    (f : Fin n → Ket (Fin 3)) :
    (g.rename (rowEmbed n i)).act (rowProduct f) =
      rowProduct (Function.update f i (g.act (f i))) := by
  classical
  let E := rowEmbed n i
  let A := {w : Fin (3*n) // w ∉ Set.range E}
  let C : Fin 3 ⊕ A ≃ Fin (3*n) := (Equiv.sumCongr (Equiv.ofInjective E E.injective)
    (Equiv.refl A)).trans (Equiv.sumCompl (· ∈ Set.range E))
  let rest : Ket A := fun x => ∏ j : {j : Fin n // j ≠ i},
    f j.val (fun b => x ⟨rowEmbed n j.val b,embed_other j.property b⟩)
  have factorization (u : Ket (Fin 3)) :
      relabel C (tensor u rest) = rowProduct (Function.update f i u) := by
    funext x
    change u (x ∘ E) * (∏ j : {j : Fin n // j ≠ i}, f j.val (x ∘ rowEmbed n j.val)) =
      ∏ j, Function.update f i u j (x ∘ rowEmbed n j)
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update f i u j (x ∘ rowEmbed n j))
      (Finset.mem_univ i), Function.update_self]
    apply congrArg (u (x ∘ E) * ·)
    rw [Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (by simp) (fun j =>
      Function.update f i u j (x ∘ rowEmbed n j))]
    apply Finset.prod_congr rfl
    intro j _
    rw [Function.update_of_ne j.property]
  let p := parallel (Circuit.serial [g]) ([] : Program A)
  have exactLocal : run p (tensor (f i) rest) = tensor (g.act (f i)) rest := by
    dsimp only [p]
    rw [parallel_run,run_serial,sweep_cons,sweep_nil,run_nil]
  have translated : p.map (Layer.rename C.toEmbedding) =
      Circuit.serial [g.rename E] := by
    change [((parallelLayer (⟨[g],by simp⟩ : Layer (Fin 3)) idle).rename C.toEmbedding)] = _
    have localInl (j : Fin 3) : C (Sum.inl j) = E j := rfl
    have embedEq : Function.Embedding.inl.trans C.toEmbedding = E :=
      Function.Embedding.ext localInl
    have gateEq : (g.rename Function.Embedding.inl).rename C.toEmbedding = g.rename E := by
      cases g <;> simp [Gate.rename,Finset.map_map,localInl,embedEq]
    simp [parallelLayer,Layer.rename,idle,Circuit.serial,gateEq]
  have action := rename_run C p (tensor (f i) rest)
  rw [translated,exactLocal,factorization,factorization,Function.update_eq_self,
    run_serial,sweep_cons,sweep_nil] at action
  exact action

private theorem sweep_product (rows : List Row) (tick : ℕ) (is : List (Fin rows.length))
    (nd : is.Nodup) (f : Fin rows.length → Ket (Fin 3)) :
    sweep (is.map (placedGate rows tick)) (rowProduct f) =
      rowProduct (fun i => if i ∈ is then (slot tick rows[i.val].cutoff rows[i.val].negate).act (f i)
        else f i) := by
  induction is generalizing f with
  | nil => simp
  | cons j is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,sweep_cons,placedGate,gate_product,ih tail]
    apply congrArg rowProduct
    funext i
    by_cases eq : i = j
    · subst i
      simp [fresh,Function.update_self]
    · simp [eq]

private theorem clock_product (rows : List Row) (tick : ℕ) (f : Fin rows.length → Ket (Fin 3)) :
    run [clockLayer rows tick] (rowProduct f) =
      rowProduct (fun i => (slot tick rows[i.val].cutoff rows[i.val].negate).act (f i)) := by
  rw [run_singleton,clockLayer_gates,sweep_product _ _ _ (List.nodup_finRange _) f]
  simp only [List.mem_finRange,ite_true]

private theorem nativeBatch_product (rows : List Row) (f : Fin rows.length → Ket (Fin 3)) :
    run (nativeBatch rows) (rowProduct f) =
      rowProduct (fun i => f i ∘ ThresholdTwo.move rows[i.val].cutoff rows[i.val].negate) := by
  have steps (ts : List ℕ) (φ : Fin rows.length → Ket (Fin 3)) :
      run (ts.map (clockLayer rows)) (rowProduct φ) =
        rowProduct (fun i => sweep (ts.map (fun j => slot j rows[i.val].cutoff rows[i.val].negate)) (φ i)) := by
    induction ts generalizing φ with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, ← List.singleton_append, run_append, clock_product, ih]
      rfl
  rw [nativeBatch,steps]
  apply congrArg rowProduct
  funext i
  let row := rows[i.val]
  have gs : (List.range clocks).map (fun j => slot j row.cutoff row.negate) = paddedGates row.cutoff row.negate := by
    apply List.ext_getElem
    · simp [paddedGates_length]
    · intro j hj h'
      simp [slot,List.getElem?_eq_getElem h']
  rw [show (List.range clocks).map (fun j => slot j rows[i.val].cutoff rows[i.val].negate) =
    paddedGates row.cutoff row.negate from gs, ← run_serial, paddedGates_action]

private def line {n : ℕ} (w : Fin (3*n)) : Fin n :=
  ⟨w.val/3,(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using w.isLt)⟩

private def column {n : ℕ} (w : Fin (3*n)) : Fin 3 := ⟨w.val%3,Nat.mod_lt _ (by decide)⟩

private theorem row_column {n : ℕ} (w : Fin (3*n)) :
    rowEmbed n (line w) (column w) = w := by
  apply Fin.ext
  exact Nat.mod_add_div _ _

private theorem embed_line (n : ℕ) (i : Fin n) (j : Fin 3) :
    line (rowEmbed n i j) = i := Fin.ext (rowEmbed_div n i j)

private theorem embed_column (n : ℕ) (i : Fin n) (j : Fin 3) :
    column (rowEmbed n i j) = j := by
  apply Fin.ext
  change (j.val+3*i.val)%3 = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

/-- All thresholds update just the target of their own row. -/
@[no_expose] def batchMove (rows : List Row) (x : Fin (3*rows.length) → Bool)
    (w : Fin (3*rows.length)) : Bool :=
  let i := line w
  ThresholdTwo.move rows[i.val].cutoff rows[i.val].negate (x ∘ rowEmbed rows.length i) (column w)

private theorem batchMove_row (rows : List Row) (x : Fin (3*rows.length) → Bool)
    (i : Fin rows.length) :
    batchMove rows x ∘ rowEmbed rows.length i =
      ThresholdTwo.move rows[i.val].cutoff rows[i.val].negate (x ∘ rowEmbed rows.length i) := by
  funext j
  simp only [batchMove,Function.comp_apply,embed_line,embed_column]

private theorem basis_rows {n : ℕ} (x : Fin (3*n) → Bool) :
    rowProduct (fun i => basis (x ∘ rowEmbed n i)) = basis x := by
  classical
  funext y
  by_cases same : y = x
  · subst y; simp [rowProduct,basis]
  · have diff : ∃ i : Fin n, y ∘ rowEmbed n i ≠ x ∘ rowEmbed n i := by
      by_contra! equal
      apply same
      funext j
      have check := congrFun (equal (line j)) (column j)
      simpa only [Function.comp_apply, row_column] using check
    obtain ⟨i,different⟩ := diff
    have zero : rowProduct (fun i => basis (x ∘ rowEmbed n i)) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [basis,different])
    simp [zero,basis,same]

/-- The emitted native batch realizes the exact threshold XOR on all
joint kets, including entangled inputs between rows. -/
theorem nativeBatch_action (rows : List Row) (ψ : Ket (Fin (3*rows.length))) :
    run (nativeBatch rows) ψ = ψ ∘ batchMove rows := by
  classical
  have one (x : Fin (3*rows.length) → Bool) :
      run (nativeBatch rows) (basis x) = basis x ∘ batchMove rows := by
    rw [← basis_rows x, nativeBatch_product]
    funext y
    change (∏ i, basis (x ∘ rowEmbed rows.length i)
        (ThresholdTwo.move rows[i.val].cutoff rows[i.val].negate (y ∘ rowEmbed rows.length i))) =
      ∏ i, basis (x ∘ rowEmbed rows.length i) (batchMove rows y ∘ rowEmbed rows.length i)
    simp only [batchMove_row]
  have expand : ψ = ∑ x : Fin (3*rows.length) → Bool, ψ x • basis x := by
    funext y
    simp [basis]
  conv_lhs => rw [expand]
  simp only [← linearRun_apply, map_sum, map_smul]
  rw [show (fun x => ψ x • linearRun (nativeBatch rows) (basis x)) =
      (fun x => ψ x • (basis x ∘ batchMove rows)) by funext x; rw [linearRun_apply,one]]
  funext y
  simp [basis,Function.comp_apply]

end DepthReduction.Uniform.ThresholdTwoBatch
