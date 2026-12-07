module

public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Uniform.ShorRadixPortQuery

/-! # Exact radix columns at fixed bounded digit width

The tables describe the radix operation on ordinary input bits, with no supplied
coset or external table. The construction is intended only for bounded digit
width: its Shannon expansion grows with the number of input bits. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixBoundedColumn

open Circuit Exact.RadixColumn Exact.SumCosetPrep ShorCountPrepRadix
open ShorRadixNodeProgram (columnWidth columnChart)
open CircuitCode TerminalSeedSerialize

noncomputable section

/-- Read the copies in the mathematical radix count through the original
column word. This truth table is used only in the fixed template. -/
def rows (b : ℕ) (j : Out b) : Bank.Poly (ColumnInput b) :=
  Bank.table (orderedInputs b) (fun bits =>
    (Exact.WeightProbe.weight (duplicate
      (fun i => (bits[(dataChart b i).val]?).getD false))).testBit j.val)

private theorem orderedBits_at {b : ℕ} (x : ColumnInput b → Bool) (i : ColumnInput b) :
    (((orderedInputs b).map x)[(dataChart b i).val]?).getD false = x i := by
  have fit : (dataChart b i).val < ((orderedInputs b).map x).length := by
    simp [orderedInputs]
  rw [List.getElem?_eq_getElem fit,Option.getD_some]
  simp [orderedInputs]

theorem rows_exact (b : ℕ) (j : Out b) (x : ColumnInput b → Bool) :
    Bank.eval (rows b j) x = (Exact.WeightProbe.weight (duplicate x)).testBit j.val := by
  rw [rows,Bank.eval_table]
  exact congrArg (fun z => (Exact.WeightProbe.weight (duplicate z)).testBit j.val)
    (funext (orderedBits_at x))

theorem rows_degree (b : ℕ) (j : Out b) : Bank.degreeLE (rows b j) (inputs b) := by
  simpa only [rows,orderedInputs,List.length_map,List.length_finRange] using
    Bank.degree_table (orderedInputs b) (fun bits =>
      (Exact.WeightProbe.weight (duplicate
        (fun i => (bits[(dataChart b i).val]?).getD false))).testBit j.val)

abbrev work (b : ℕ) := NativeBank.Work (CoherentWrite.polynomial (rows b) CoherentWrite.controls)

/-- Simultaneous XOR into both digits on arbitrary joint input/target kets. -/
def program (b : ℕ) : Program (StateWire b ⊕ work b) := CoherentWrite.compile (rows b)

theorem program_exact (b : ℕ) (ψ : Ket (StateWire b)) :
    run (program b) (cleanInput ψ) = cleanInput (result ψ) := by
  rw [program,CoherentWrite.write_exact]
  congr 1
  funext v
  apply congrArg ψ
  funext w
  rcases w with i|j
  · rfl
  · have mem : j ∈ CoherentWrite.controls (B := Out b) := by
      simp [CoherentWrite.controls]
    simp [CoherentWrite.move,CoherentWrite.values,mem,rows_exact]

theorem program_depth (b : ℕ) :
    depth (program b) ≤ 20 * (Nat.clog 2 (inputs b+1) - 1) + 7 :=
  CoherentWrite.depth_tree (rows b) (inputs b) (rows_degree b)

def width (b : ℕ) : ℕ := columnWidth b + Fintype.card (work b)

/-- The logical column ordinals agree with the arithmetic port query.
Private work follows the inputs and the two output digits. -/
def chart (b : ℕ) : StateWire b ⊕ work b ≃ Fin (width b) :=
  (Equiv.sumCongr (columnChart b) (Fintype.equivFin (work b))).trans finSumFinEquiv

def numbered (b : ℕ) : Program (Fin (width b)) :=
  (program b).map (Layer.rename (chart b).toEmbedding)

theorem chart_input (b : ℕ) (w : StateWire b) :
    (chart b (.inl w)).val = (columnChart b w).val := rfl

theorem chart_work (b : ℕ) (w : work b) :
    (chart b (.inr w)).val = columnWidth b + (Fintype.equivFin (work b) w).val := rfl

theorem numbered_exact (b : ℕ) (ψ : Ket (StateWire b)) :
    run (numbered b) (relabel (chart b) (cleanInput ψ)) =
      relabel (chart b) (cleanInput (result ψ)) := by
  rw [numbered,rename_run,program_exact]

theorem numbered_depth (b : ℕ) :
    depth (numbered b) ≤ 20 * (Nat.clog 2 (inputs b+1) - 1) + 7 := by
  simpa only [numbered,depth,List.length_map] using program_depth b

/-- The column acts in the existing radix node with a zero resource bank. -/
theorem node_exact (b r : ℕ) (ψ : Ket (Exact.RadixNode.Digits b r ⊕ Exact.RadixNode.Output b r)) :
    let scratch := fun _ : Exact.RadixNode.Scratch b r ⊕ work b => false
    run (ShorRadixNodeProgram.program r (program b)) (tensor ψ (NativeBank.basis scratch)) =
      tensor (ψ ∘ Exact.RadixNode.radixMove) (NativeBank.basis scratch) := by
  dsimp only
  rw [← Exact.ParallelKetFamilies.tensor_zero_basis]
  refine ShorRadixNodeProgram.program_exact r (program b) _ (fun φ => ?_) ψ
  simpa only [clean_tensor] using program_exact b φ

private def emitFrom (digit : Query) (template : ℕ → Transducer) (first : ℕ) : ℕ → Transducer
  | 0 => literalTape []
  | count+1 => chooseTape (eqQuery digit (smallQuery first))
    (emitFrom digit template (first+1) count) (template first)

private theorem emitFrom_output (digit : Query) (template : ℕ → Transducer) (t : Input) (b first count : ℕ)
    (selected : digit.eval t 0 = b) (lo : first ≤ b) (hi : b < first+count) :
    (emitFrom digit template first count).output t = (template b).output t := by
  induction count generalizing first with
  | zero => omega
  | succ count ih =>
    rw [emitFrom,chooseTape_output,eqQuery_eval,selected,smallQuery_eval]
    by_cases h : b = first
    · subst first
      simp
    · have lt : first+1 ≤ b := by omega
      rw [decide_eq_false h]
      exact ih (first+1) lt (by omega)

/-- Choose one pre-established column template by a bounded source query.
Each template may itself read dynamic routing fields from the same tape. -/
@[no_expose] def selectBounded (cap : ℕ) (digit : Query) (template : ℕ → Transducer) : Transducer :=
  emitFrom digit template 0 (cap+1)

theorem selectBounded_output (cap : ℕ) (digit : Query) (template : ℕ → Transducer) (t : Input) (b : ℕ)
    (selected : digit.eval t 0 = b) (fits : b ≤ cap) :
    (selectBounded cap digit template).output t = (template b).output t :=
  emitFrom_output digit template t b 0 _ selected (Nat.zero_le b) (by omega)

/-- Each acceptable digit width has one fixed circuit template in the
machine. The only variable datum read is the queried digit width. -/
@[no_expose] def emit (cap : ℕ) (digit : Query) : Transducer :=
  selectBounded cap digit (fun b => literalTape (encode (numbered b)).bits)

theorem emit_output (cap : ℕ) (digit : Query) (t : Input) (b : ℕ)
    (selected : digit.eval t 0 = b) (fits : b ≤ cap) :
    (emit cap digit).output t = Input.ofList (encode (numbered b)).bits := by
  rw [emit, selectBounded_output _ _ _ _ _ selected fits, literalTape_output]

theorem emit_read (cap : ℕ) (digit : Query) (t : Input) (b : ℕ)
    (selected : digit.eval t 0 = b) (fits : b ≤ cap) :
    read ((emit cap digit).output t).toList = some ⟨width b,numbered b⟩ := by
  rw [emit_output cap digit t b selected fits,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (cap : ℕ) (digit : Query) :
    ∃ C, ∀ n, (emit cap digit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit cap digit).workspaceBits_le⟩

def widthBudget (cap : ℕ) : ℕ := (Finset.range (cap+1)).sup width

theorem width_le_budget (cap b : ℕ) (fits : b ≤ cap) : width b ≤ widthBudget cap :=
  Finset.le_sup (f := width) (Finset.mem_range.mpr (Nat.lt_succ_of_le fits))

theorem numbered_depth_bounded (cap b : ℕ) (fits : b ≤ cap) :
    depth (numbered b) ≤ 20 * (Nat.clog 2 (inputs cap+1) - 1) + 7 := by
  have size : inputs b ≤ inputs cap :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) fits) 1) fits
  exact (numbered_depth b).trans (by gcongr)

open ShorCountScale in
/-- Use the deterministic safe-radix level query as the fixed-template
selector. This does not read circuit descriptions or prepared states. -/
@[no_expose] def emitAtLevel (cap F : ℕ) (level : Query) : Transducer :=
  emit cap (.reindex (radixDigitsQuery F) level)

open ShorCountScale in
theorem emitAtLevel_read (cap F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (size : 2 ≤ t.length) (levelFit : level.eval t 0 ≤ t.length.log2)
    (fits : radixDigits F t.length (level.eval t 0) ≤ cap) :
    let b := radixDigits F t.length (level.eval t 0)
    read ((emitAtLevel cap F level).output t).toList = some ⟨width b,numbered b⟩ := by
  apply emit_read cap _ t _ _ fits
  exact radixDigitsQuery_eval F positive t size (level.eval t 0) levelFit

theorem emitAtLevel_workspace (cap F : ℕ) (level : Query) :
    ∃ C, ∀ n, (emitAtLevel cap F level).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitAtLevel cap F level).workspaceBits_le⟩

open ShorCountScale in
/-- The first recursive scale has no fixed digit cap. For a fixed
cap the selector applies to later levels that meet that cap. -/
theorem rootRadix_exceeds_cap (cap F : ℕ) :
    ∃ t : Input, 2 ≤ t.length ∧ radixDigits F t.length 0 = cap+1 := by
  let e := cutoffExponent F
  have pos : 0 < e := by dsimp [e,cutoffExponent]; omega
  let t := Input.ofList (List.replicate (2^(e*(cap+1))) false)
  have len : t.length = 2^(e*(cap+1)) := by simp [t,Input.ofList]
  refine ⟨t, ?_, ?_⟩
  · rw [len]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_pos pos (Nat.succ_pos cap))
  · change (levelExponent F t.length 0)/e = _
    rw [levelExponent,Function.iterate_zero,id_eq,len,Nat.log2_two_pow,Nat.mul_comm,
      Nat.mul_div_cancel _ pos]

end
end DepthReduction.Uniform.ShorRadixBoundedColumn
