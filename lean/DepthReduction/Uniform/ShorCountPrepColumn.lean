module

public import DepthReduction.Uniform.ShorCountPrepRadixEmit

/-! # Place an exact count between the numbered radix copies -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit Exact.WeightProbe
open ShorCountPrepRadix

abbrev Data (b : ℕ) := Fin (inputs b)
abbrev Copies (b : ℕ) := Fin (work b)
abbrev Out (b : ℕ) := Exact.RadixColumn.Out b
abbrev Logical (b : ℕ) := Data b ⊕ Out b
abbrev Wires (b : ℕ) (R : Type) := (Data b ⊕ Copies b) ⊕ (Out b ⊕ R)

def copied {b : ℕ} (x : Data b → Bool) (i : Copies b) : Bool :=
  ((numberedSource b i).map x).getD false

/-- Input and output coordinates remain arbitrary, with the selected
copy state and private middle workspace specified independently. -/
def encoded {b : ℕ} {R : Type} [Fintype R] (loaded : Bool) (ψ : Ket (Logical b)) :
    Ket (Wires b R) := fun v =>
  if (∀ i : Copies b, v (.inl (.inr i)) =
      if loaded then copied (v ∘ Sum.inl ∘ Sum.inl) i else false) ∧
      (∀ r : R, v (.inr (.inr r)) = false)
  then ψ (Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))
  else 0

def writeWeight {b : ℕ} (ψ : Ket (Copies b ⊕ Out b)) : Ket (Copies b ⊕ Out b) :=
  fun v => ψ (Sum.elim (v ∘ Sum.inl)
    (fun i => xor (v (.inr i)) ((weight (v ∘ Sum.inl)).testBit i.val)))

def writeColumn {b : ℕ} (ψ : Ket (Logical b)) : Ket (Logical b) :=
  fun v => ψ (Sum.elim (v ∘ Sum.inl)
    (fun i => xor (v (.inr i)) ((weight (copied (v ∘ Sum.inl))).testBit i.val)))

def logicalChart (b : ℕ) : Exact.RadixColumn.StateWire b ≃ Logical b :=
  Equiv.sumCongr (dataChart b) (Equiv.refl _)

theorem copied_weight {b : ℕ} (x : Data b → Bool) :
    weight (copied x) = weight (Exact.RadixColumn.duplicate (x ∘ dataChart b)) := by
  unfold weight
  apply Fintype.sum_equiv ((workChart b).symm.trans (Exact.SumCosetPrep.unaryNumbering b))
  intro i
  simp [copied,numberedSource,Exact.RadixColumn.duplicate,Function.comp_def]

/-- The fixed layout writes the original radix-column result, in the
canonical numbering of the logical source wires. -/
theorem writeColumn_result {b : ℕ} (ψ : Ket (Exact.RadixColumn.StateWire b)) :
    writeColumn (relabel (logicalChart b) ψ) = relabel (logicalChart b) (Exact.RadixColumn.result ψ) := by
  funext v
  unfold writeColumn Exact.RadixColumn.result relabel
  apply congrArg ψ
  funext j
  rcases j with j|j
  · rfl
  · change xor (v (.inr j)) ((weight (copied (v ∘ Sum.inl))).testBit j.val) =
      xor (v (.inr j))
        ((weight (Exact.RadixColumn.duplicate ((v ∘ Sum.inl) ∘ dataChart b))).testBit j.val)
    rw [copied_weight]

/-- Moving the untouched source and the count kernel into the layout of
the padded fanout leaves the output and kernel workspace adjacent. -/
def placement (b : ℕ) (R : Type) :
    (Data b ⊕ ((Copies b ⊕ Out b) ⊕ R)) ≃ Wires b R :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _)).trans (Equiv.sumAssoc _ _ _).symm

def fan (b : ℕ) (R : Type) [DecidableEq R] : Program (Wires b R) :=
  parallel [TerminalSource.generatedLayer (numberedSource b)] []

/-- Extend the serialized radix fanout by leaving the output and the
count workspace idle. -/
def fanChart (b : ℕ) (R : Type) : Wires b R ≃ Fin (width b) ⊕ (Out b ⊕ R) :=
  Equiv.sumCongr finSumFinEquiv (Equiv.refl _)

theorem fan_placed (b : ℕ) (R : Type) [DecidableEq R] :
    (fan b R).map (Layer.rename (fanChart b R).toEmbedding) =
      parallel [layer b] ([] : Program (Out b ⊕ R)) := by
  open Manuscript.Pair in
  change ((parallel [TerminalSource.generatedLayer (numberedSource b)] ([] : Program (Out b ⊕ R))).map
    (Layer.rename (fanChart b R).toEmbedding)) = _
  open Manuscript.Pair in
  rw [parallel_nil_eq,parallel_nil_eq,map_rename_rename]
  unfold layer
  change [((TerminalSource.generatedLayer (numberedSource b)).rename _)] =
    [(((TerminalSource.generatedLayer (numberedSource b)).rename _).rename _)]
  let e : Fin (inputs b) ⊕ Fin (work b) ≃ Fin (width b) := finSumFinEquiv
  exact congrArg List.singleton (Manuscript.Pair.layer_rename_rename e.toEmbedding
    (Function.Embedding.inl : Fin (width b) ↪ Fin (width b) ⊕ (Out b ⊕ R))
    (TerminalSource.generatedLayer (numberedSource b))).symm

def middle {b : ℕ} {R : Type} [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R)) : Program (Wires b R) :=
  (parallel ([] : Program (Data b)) p).map (Layer.rename (placement b R).toEmbedding)

def program {b : ℕ} {R : Type} [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R)) : Program (Wires b R) :=
  fan b R ++ middle p ++ fan b R

theorem depth_program {b : ℕ} {R : Type} [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R)) :
    depth (program p) = depth p+2 := by
  have md : depth (middle p) = depth p := by
    change ((parallel ([] : Program (Data b)) p).map _).length = _
    rw [List.length_map,← show depth (parallel ([] : Program (Data b)) p) =
      (parallel ([] : Program (Data b)) p).length from rfl,parallel_depth]
    exact zero_max _
  have fd : depth (fan b R) = 1 := rfl
  simp only [program,depth,List.length_append] at fd md ⊢
  omega

theorem width_program (b : ℕ) (R : Type) [Fintype R] :
    Fintype.card (Wires b R) = width b + 2*b + Fintype.card R := by
  simp only [Wires,Data,Copies,Out,Exact.RadixColumn.Out,Fintype.card_sum,Fintype.card_fin,width]
  omega

theorem width_program_le (b : ℕ) (R : Type) [Fintype R] :
    Fintype.card (Wires b R) ≤ 2*(2^b+1)^2 + Fintype.card R := by
  rw [width_program,width,work_formula,inputs]
  have h : b ≤ 2^b := (Nat.lt_two_pow_self (n := b)).le
  have cost := Nat.mul_le_mul_left (2^b+1) h
  have sub : (2^b)^2-1 ≤ (2^b)^2 := Nat.sub_le _ _
  nlinarith

private theorem fan_word {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (ψ : Ket (Wires b R)) (v : Wires b R → Bool) :
    run (fan b R) ψ v =
      ψ (Sum.elim (Scatter.copyWord (numberedSource b) (v ∘ Sum.inl)) (v ∘ Sum.inr)) := by
  let x := v ∘ Sum.inl
  let rest := v ∘ Sum.inr
  have reconcile : Sum.elim x rest = v := by
    funext q
    cases q <;> rfl
  have hs := congrFun (Spectator.parallel_slice
    [TerminalSource.generatedLayer (numberedSource b)] ψ rest) x
  change run (fan b R) ψ (Sum.elim x rest) =
    run [TerminalSource.generatedLayer (numberedSource b)] (Spectator.slice ψ rest) x at hs
  rw [reconcile,TerminalSource.generatedLayer_action,run_singleton,Scatter.layer_act] at hs
  exact hs

private theorem xor_self_iff (a c : Bool) : xor a c = c ↔ a = false := by
  cases a <;> cases c <;> decide

theorem fan_exact {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (loaded : Bool) (ψ : Ket (Logical b)) :
    run (fan b R) (encoded loaded ψ) = encoded (!loaded) ψ := by
  funext v
  rw [fan_word]
  cases loaded <;>
    simp [encoded, Scatter.copyWord, copied, Function.comp_def, xor_self_iff]

private def restricted {b : ℕ} (x : Data b → Bool) (ψ : Ket (Logical b)) : Ket (Copies b ⊕ Out b) :=
  fun v => if v ∘ Sum.inl = copied x then ψ (Sum.elim x (v ∘ Sum.inr)) else 0

private theorem restricted_write {b : ℕ} (x : Data b → Bool) (ψ : Ket (Logical b)) :
    writeWeight (restricted x ψ) = restricted x (writeColumn ψ) := by
  funext v
  simp only [writeWeight, restricted, writeColumn]
  by_cases h : v ∘ Sum.inl = copied x <;> simp [h]

private theorem encoded_slice {b : ℕ} {R : Type} [Fintype R]
    (ψ : Ket (Logical b)) (x : Data b → Bool) :
    Spectator.rightSlice (relabel (placement b R).symm (encoded (R := R) true ψ)) x =
      cleanInput (restricted x ψ) := by
  funext v
  have d : (Sum.elim x v ∘ (placement b R).symm) ∘ Sum.inl ∘ Sum.inl = x := rfl
  simp only [Spectator.rightSlice, relabel, encoded, d, cleanInput, restricted]
  change (if (∀ i : Copies b, v (.inl (.inl i)) = copied x i) ∧
      (∀ r : R, v (.inr r) = false) then ψ (Sum.elim x fun i => v (.inl (.inr i))) else 0) =
    if (∀ r : R, v (.inr r) = false) then
      if (fun i => v (.inl (.inl i))) = copied x then ψ (Sum.elim x fun i => v (.inl (.inr i))) else 0
    else 0
  simp only [funext_iff]
  by_cases h : ∀ r : R, v (.inr r) = false <;> simp [h]

theorem middle_exact {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R))
    (correct : ∀ φ, run p (cleanInput φ) = cleanInput (writeWeight φ))
    (ψ : Ket (Logical b)) :
    run (middle p) (encoded true ψ) = encoded true (writeColumn ψ) := by
  let e := placement b R
  let pre : Ket (Data b ⊕ ((Copies b ⊕ Out b) ⊕ R)) := relabel e.symm (encoded true ψ)
  let post : Ket (Data b ⊕ ((Copies b ⊕ Out b) ⊕ R)) :=
    relabel e.symm (encoded true (writeColumn ψ))
  have bridge : run (parallel ([] : Program (Data b)) p) pre = post := by
    funext v
    let x := v ∘ Sum.inl
    let rest := v ∘ Sum.inr
    have glue : Sum.elim x rest = v := by funext j; cases j <;> rfl
    have h := congrFun (Spectator.parallel_right_slice p pre x) rest
    change run (parallel ([] : Program (Data b)) p) pre (Sum.elim x rest) =
      run p (Spectator.rightSlice pre x) rest at h
    rw [glue,show Spectator.rightSlice pre x = cleanInput (restricted x ψ) from encoded_slice ψ x,
      correct,restricted_write] at h
    have endAt := congrFun (encoded_slice (R := R) (writeColumn ψ) x) rest
    change post (Sum.elim x rest) = _ at endAt
    rw [glue] at endAt
    exact h.trans endAt.symm
  have undo (φ : Ket (Wires b R)) : relabel e (relabel e.symm φ) = φ := by
    funext v
    unfold relabel
    congr 1
    funext j
    simp
  change run ((parallel ([] : Program (Data b)) p).map (Layer.rename e.toEmbedding))
    (encoded true ψ) = _
  rw [← undo (encoded true ψ),rename_run,bridge,show relabel e post = _ from undo _]

/-- The emitted fanout can wrap any exact clean binary count kernel at
two additional clocks. The conclusion restores all work for arbitrary
source and target amplitudes. -/
theorem program_exact {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R))
    (correct : ∀ φ, run p (cleanInput φ) = cleanInput (writeWeight φ))
    (ψ : Ket (Logical b)) :
    run (program p) (encoded false ψ) = encoded false (writeColumn ψ) := by
  rw [program,run_append,run_append,fan_exact]
  change run (fan b R) (run (middle p) (encoded true ψ)) = _
  rw [middle_exact p correct,fan_exact]
  rfl

theorem program_radix_result {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R))
    (correct : ∀ φ, run p (cleanInput φ) = cleanInput (writeWeight φ))
    (ψ : Ket (Exact.RadixColumn.StateWire b)) :
    run (program p) (encoded false (relabel (logicalChart b) ψ)) =
      encoded false (relabel (logicalChart b) (Exact.RadixColumn.result ψ)) := by
  rw [program_exact p correct,writeColumn_result]

end DepthReduction.Uniform.ShorCountPrepColumn
