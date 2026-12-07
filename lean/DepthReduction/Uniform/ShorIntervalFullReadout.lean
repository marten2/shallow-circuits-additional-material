module

public import DepthReduction.Uniform.ShorIntervalCleanup
public import DepthReduction.Uniform.ShorCountingReadout
public import DepthReduction.Exact.PlacedReversibleRows

/-! # Parallel native full-count flags for loaded interval literals -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank Exact.SmallArithmetic Exact.PlacedReversibleRows

abbrev RowScratch (w : ℕ) := Fin (ShorCountingReadout.nodes (ShorCountingReadout.height w))

abbrev ReadoutRow (w : ℕ) := Logical (w+1) ⊕ RowScratch w

abbrev ReadoutLogical (w : ℕ) :=
  (Fin (literalWires w) ⊕ Fin (clauseRows w)) ⊕ Fin (w+1)

abbrev ReadoutScratch (w : ℕ) := (Fin (clauseRows w) × RowScratch w) ⊕ Fin (gatherWires w)

@[no_expose] noncomputable def complementData (w : ℕ) : Program (ReadoutRow w) :=
  parallel (parallel (NativePauli.program (fun _ : Fin (w+1) => true) (fun _ => false))
    ([] : Program Unit)) ([] : Program (RowScratch w))

private def complemented {n : ℕ} (x : Logical n → Bool) : Logical n → Bool :=
  Sum.elim (fun i => !x (.inl i)) (x ∘ Sum.inr)

private theorem complement_basis (w : ℕ) (x : Logical (w+1) → Bool) :
    run (complementData w) (cleanInput (A := RowScratch w) (basis x)) =
      cleanInput (basis (complemented x)) := by
  classical
  have action (v : Fin (w+1) → Bool) :
      PauliRigidity.pauli (fun _ => true) (fun _ => false) (basis v) =
        basis (fun i => !v i) := by
    funext y
    have eq : (fun i => !y i) = v ↔ y = (fun i => !v i) := by
      constructor <;> intro h <;> funext j
      · have e := congrFun h j
        cases hj : y j <;> simp_all
      · have e := congrFun h j
        cases hj : v j <;> simp_all
    have shift : PauliRigidity.shift (fun _ => true) y = (fun i => !y i) := by
      funext i
      simp [PauliRigidity.shift]
    simp [PauliRigidity.pauli, PauliRigidity.weight, shift, basis, eq, Slots.phase]
  have split : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  have localAct : run (parallel (NativePauli.program (fun _ : Fin (w+1) => true) (fun _ => false))
      ([] : Program Unit)) (basis x) = basis (complemented x) := by
    calc
      _ = run _ (basis (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))) := congrArg (fun y => run _ (basis y)) split.symm
      _ = _ := by
        rw [tensor_basis, parallel_run, run_nil, NativePauli.exact_action, action, ← tensor_basis]
        rfl
  rw [clean_basis, clean_basis, zeroExtend, zeroExtend, tensor_basis, complementData,
    parallel_run, run_nil, localAct, ← tensor_basis]

private theorem zero_basis {n : ℕ} (x : Logical n → Bool) :
    zeroTest (basis x) = basis (zeroWord x) := by
  have inv : Function.Involutive (zeroWord (n := n)) := by
    intro y
    funext j
    by_cases h : ∀ i : Fin n, y (.inl i) = false <;>
      cases j <;> simp [zeroWord, toggleWord, Function.comp_def, h]
  classical
  funext y
  have eq : zeroWord y = x ↔ y = zeroWord x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  simp [zeroTest, basis, eq]

/-- Native clean all-ones readout on one loaded row. -/
noncomputable def fullReadoutRow (w : ℕ) : Program (ReadoutRow w) :=
  complementData w ++ ShorCountingReadout.program w ++ complementData w

def fullReadoutWord {n : ℕ} (x : Logical n → Bool) : Logical n → Bool :=
  toggleWord x (decide (∀ j : Fin n, x (.inl j) = true))

theorem fullReadoutRow_basis (w : ℕ) (x : Logical (w+1) → Bool) :
    run (fullReadoutRow w) (cleanInput (A := RowScratch w) (basis x)) =
      cleanInput (basis (fullReadoutWord x)) := by
  rw [fullReadoutRow, run_append, run_append, complement_basis,
    ShorCountingReadout.program_exact, zero_basis, complement_basis]
  congr 2
  funext j
  cases j <;> simp [complemented, zeroWord, fullReadoutWord, toggleWord]

theorem fullReadoutRow_depth (w : ℕ) :
    depth (fullReadoutRow w) = 20 * ShorCountingReadout.height w + 27 := by
  have comp : depth (complementData w) = 6 := by
    rw [complementData, parallel_depth, parallel_depth]
    rfl
  simp only [fullReadoutRow, depth, List.length_append]
  change depth (complementData w) + (depth (ShorCountingReadout.program w) +
    depth (complementData w)) = _
  rw [comp, ShorCountingReadout.program_depth]
  omega

def rowAddress {w : ℕ} (q : Fin (clauseRows w)) (j : Fin (w+1)) :
    Fin (literalWires w) := finProdFinEquiv (q,j)

private def rowSlot (w : ℕ) : ((_q : Fin (clauseRows w)) × ReadoutRow w) ↪
    ReadoutLogical w ⊕ ReadoutScratch w where
  toFun
    | ⟨q,.inl (.inl j)⟩ => .inl (.inl (.inl (rowAddress q j)))
    | ⟨q,.inl (.inr _)⟩ => .inl (.inl (.inr q))
    | ⟨q,.inr a⟩ => .inr (.inl (q,a))
  inj' := by
    rintro ⟨q,(j|u)|a⟩ ⟨v,(k|z)|b⟩ h <;> simp_all
    exact Prod.mk.inj (finProdFinEquiv.injective h)

private theorem indexed {I : Type} (V : I → Type) (is : List I) (i : I) (v : V i)
    (mem : i ∈ is) : ∃ q : FamilyPreparation.Bundle V is, FamilyPreparation.index V is q = ⟨i, v⟩ := by
  induction is with
  | nil => simp at mem
  | cons j is ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst j
      exact ⟨.inl v, rfl⟩
    · obtain ⟨q, hq⟩ := ih tail
      exact ⟨.inr q, hq⟩

/-- All clause rows are read out in parallel, with separate work per row. -/
@[no_expose] noncomputable def fullReadoutProgram (w : ℕ) :
    Program (ReadoutLogical w ⊕ ReadoutScratch w) :=
  FamilyPreparation.program (fun _ => ReadoutRow w) (rowSlot w) (List.finRange (clauseRows w))
    (List.nodup_finRange _) (fun _ => fullReadoutRow w)

def fullReadoutMove (w : ℕ) (x : ReadoutLogical w → Bool) : ReadoutLogical w → Bool
  | .inl (.inl j) => x (.inl (.inl j))
  | .inl (.inr q) => xor (x (.inl (.inr q)))
      (decide (∀ j : Fin (w+1), x (.inl (.inl (rowAddress q j))) = true))
  | .inr j => x (.inr j)

theorem fullReadoutMove_involutive (w : ℕ) : Function.Involutive (fullReadoutMove w) := by
  intro x
  funext j
  rcases j with (j|q)|j
  · rfl
  · by_cases all : ∀ j : Fin (w+1), x (.inl (.inl (rowAddress q j))) = true <;> simp [fullReadoutMove, all]
  · rfl

theorem fullReadoutProgram_basis (w : ℕ) (x : ReadoutLogical w → Bool) :
    run (fullReadoutProgram w) (cleanInput (A := ReadoutScratch w) (basis x)) =
      cleanInput (basis (fullReadoutMove w x)) := by
  rw [clean_basis, clean_basis, fullReadoutProgram]
  apply Exact.PlacedReversibleRows.run_basis
  · intro q
    let input : Logical (w+1) → Bool := Sum.elim
      (fun j => x (.inl (.inl (rowAddress q j)))) (fun _ => x (.inl (.inr q)))
    have h := fullReadoutRow_basis w input
    rw [clean_basis, clean_basis] at h
    have before : (fun j => zeroExtend (A := ReadoutScratch w) x (rowSlot w ⟨q, j⟩)) =
        zeroExtend (A := RowScratch w) input := by
      funext j
      rcases j with (j|u)|a <;> rfl
    have after : (fun j => zeroExtend (A := ReadoutScratch w) (fullReadoutMove w x)
        (rowSlot w ⟨q, j⟩)) = zeroExtend (A := RowScratch w) (fullReadoutWord input) := by
      funext j
      rcases j with (j|u)|a <;> rfl
    simpa only [before, after] using h
  · rintro ⟨(j|q)|j, outside⟩
    · rcases j with j|j
      · rfl
      · exfalso
        apply outside
        obtain ⟨b, hb⟩ := indexed (fun _ => ReadoutRow w) (List.finRange (clauseRows w))
          j (.inl (.inr ())) (by simp)
        exact ⟨b, congrArg (rowSlot w) hb⟩
    · rfl
    · rfl

theorem fullReadoutProgram_exact (w : ℕ) (ψ : Ket (ReadoutLogical w)) :
    run (fullReadoutProgram w) (cleanInput (A := ReadoutScratch w) ψ) =
      cleanInput (ψ ∘ fullReadoutMove w) :=
  of_basis _ (fullReadoutMove_involutive w).toPerm (fullReadoutProgram_basis w) ψ

theorem fullReadoutProgram_depth (w : ℕ) :
    depth (fullReadoutProgram w) ≤ 20 * ShorCountingReadout.height w + 27 := by
  apply FamilyPreparation.program_depth
  intro i _
  exact (fullReadoutRow_depth w).le

end DepthReduction.Uniform.ShorIntervalSource
