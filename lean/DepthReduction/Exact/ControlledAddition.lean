module

public import DepthReduction.Exact.CarryLookahead
public import DepthReduction.Exact.ControlledIncrement
public import DepthReduction.Exact.InPlaceIncrement
public import DepthReduction.Exact.ReversibleWrites

/-! # Polynomial rows for controlled addition of a fixed word -/

@[expose] public section

namespace DepthReduction.Exact.ControlledAddition

open CarryLookahead
open ControlledIncrement (Wire encode)

/-- In masked coordinates, a propagate bit is an input bit and a
generate bit at a set position of the constant is its complement. -/
def maskedGenerate (d z : BitVec k) (j : ℕ) : Bool :=
  d.getLsbD j && !z.getLsbD j

/-- Adding the constant in masked coordinates, with the output also masked. -/
theorem masked_bit (c : Bool) (x d : BitVec k) (i : Fin k) :
    ((x + (if c then d else 0#k)) ^^^ d).getLsbD i.val =
      xor ((x ^^^ d).getLsbD i.val)
        (c && xor (d.getLsbD i.val)
          (lookahead (maskedGenerate d (x ^^^ d)) (x ^^^ d).getLsbD false i.val)) := by
  cases c with
  | false => simp
  | true =>
    have h := controlled_add_bit i.isLt true x d
    have gen : (fun j => x.getLsbD j && (true && d.getLsbD j)) =
        maskedGenerate d (x ^^^ d) := by
      funext j
      simp only [maskedGenerate, BitVec.getLsbD_xor, Bool.true_and]
      cases x.getLsbD j <;> cases d.getLsbD j <;> decide
    rw [gen] at h
    simp only [Bool.true_and, BitVec.getLsbD_xor, ite_true]
    rw [show (x ^^^ d).getLsbD = (fun j => xor (x.getLsbD j) (d.getLsbD j)) from
      funext (fun _ => BitVec.getLsbD_xor)]
    simp only [Bool.true_and, ite_true] at h
    rw [h]
    generalize d.getLsbD i.val = b
    generalize x.getLsbD i.val = a
    generalize lookahead (maskedGenerate d (x ^^^ d))
      (fun j => xor (x.getLsbD j) (d.getLsbD j)) false i.val = q
    cases a <;> cases b <;> cases q <;> decide

def interval (i : Fin k) (j : ℕ) : List (Wire k) :=
  ((List.finRange i.val).drop (j + 1)).map fun a => .inr ⟨a.val, a.isLt.trans i.isLt⟩

def contribution (d : BitVec k) (i : Fin k) (j : Fin i.val) : Bank.Poly (Wire k) :=
  if d.getLsbD j.val then
    let tail := .inl () :: interval i j.val
    [tail, .inr ⟨j.val, j.isLt.trans i.isLt⟩ :: tail]
  else []

/-- A positive polynomial with at most two terms per possible generation
position, one selected constant term, and the identity literal. -/
def rows (d : BitVec k) : Wire k → Bank.Poly (Wire k)
  | .inl u => [[.inl u]]
  | .inr i => [[.inr i]] ++ (if d.getLsbD i.val then [[.inl ()]] else []) ++
      (List.finRange i.val).flatMap (contribution d i)

private theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

private theorem interval_eval (c : Bool) (z : BitVec k) (i : Fin k) (j : ℕ) :
    (interval i j).all (encode c z) = ((List.range i.val).drop (j + 1)).all z.getLsbD := by
  simp only [interval, List.all_map, Function.comp_def, encode, Sum.elim_inr, ← finRange_val i.val]
  simp only [← List.map_drop, List.all_map, Function.comp_def]

private theorem contribution_eval (d z : BitVec k) (i : Fin k) (j : Fin i.val) (c : Bool) :
    Bank.eval (contribution d i j) (encode c z) =
      (c && (maskedGenerate d z j.val && ((List.range i.val).drop (j.val + 1)).all z.getLsbD)) := by
  simp only [contribution, maskedGenerate]
  split <;> rename_i h
  · simp only [h, Bool.true_and, Bank.eval, List.foldr_cons, List.foldr_nil, List.all_cons,
      Bool.xor_false, encode, Sum.elim_inl, Sum.elim_inr]
    have intervalValue := interval_eval c z i j.val
    unfold encode at intervalValue
    rw [intervalValue]
    cases c <;> cases z.getLsbD j.val <;>
      cases ((List.range i.val).drop (j.val + 1)).all z.getLsbD <;> decide
  · simp [h, Bank.eval]

private theorem eval_flatMap {W J : Type} (ls : List J) (p : J → Bank.Poly W) (x : W → Bool) :
    Bank.eval (ls.flatMap p) x = (ls.map (fun j => Bank.eval (p j) x)).foldr xor false := by
  induction ls with
  | nil => rfl
  | cons j ls ih => simp [Bank.eval_add, ih]

private theorem fold_and (ls : List Bool) (c : Bool) :
    (ls.map (fun b => c && b)).foldr xor false = (c && ls.foldr xor false) := by
  cases c <;> induction ls <;> simp_all

private theorem carries (d z : BitVec k) (i : Fin k) (c : Bool) :
    Bank.eval ((List.finRange i.val).flatMap (contribution d i)) (encode c z) =
      (c && lookahead (maskedGenerate d z) z.getLsbD false i.val) := by
  rw [eval_flatMap]
  simp only [contribution_eval, lookahead, Bool.false_and]
  rw [← finRange_val i.val, List.map_map]
  simpa only [List.map_map, Function.comp_def, finRange_val] using fold_and
    ((List.finRange i.val).map (fun j =>
      maskedGenerate d z j.val && ((List.range i.val).drop (j.val + 1)).all z.getLsbD)) c

/-- The mask on the source and on the result is the fixed word itself. -/
theorem rows_correct (c : Bool) (x d : BitVec k) :
    Circuit.CoherentWrite.values (rows d) (encode c (x ^^^ d)) =
      encode c ((x + (if c then d else 0#k)) ^^^ d) := by
  funext j
  cases j with
  | inl u => simp [Circuit.CoherentWrite.values, rows, Bank.eval, encode]
  | inr i =>
    simp only [Circuit.CoherentWrite.values, rows, Bank.eval_add, carries]
    have lit (j : Wire k) : Bank.eval [[j]] (encode c (x ^^^ d)) = encode c (x ^^^ d) j := by
      simp [Bank.eval]
    rw [lit]
    change xor (xor ((x ^^^ d).getLsbD i.val) _) _ =
      ((x + (if c then d else 0#k)) ^^^ d).getLsbD i.val
    rw [masked_bit]
    have constant : Bank.eval (if d.getLsbD i.val then [[Sum.inl ()]] else [])
        (encode c (x ^^^ d)) = (c && d.getLsbD i.val) := by
      cases d.getLsbD i.val <;> simp [Bank.eval, encode]
    rw [constant]
    generalize (x ^^^ d).getLsbD i.val = a
    generalize d.getLsbD i.val = b
    generalize lookahead (maskedGenerate d (x ^^^ d)) (x ^^^ d).getLsbD false i.val = q
    cases a <;> cases b <;> cases c <;> cases q <;> decide

theorem rows_degree (d : BitVec k) (j : Wire k) : Bank.degreeLE (rows d j) (k + 2) := by
  intro t ht
  cases j with
  | inl u =>
    obtain rfl := List.mem_singleton.mp ht
    simp
  | inr i =>
    simp only [rows, List.mem_append] at ht
    rcases ht with (h | h) | h
    · obtain rfl := List.mem_singleton.mp h
      simp
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        simp
      · simp at h
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
      unfold contribution at hj
      split at hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;>
          simp only [interval, List.length_cons, List.length_map, List.length_drop,
            List.length_finRange] <;> omega
      · simp at hj

theorem rows_length (d : BitVec k) (j : Wire k) : (rows d j).length ≤ 2 * (k + 1) := by
  cases j with
  | inl u => simp [rows]; omega
  | inr i =>
    have count (ls : List (Fin i.val)) : (ls.flatMap (contribution d i)).length ≤ 2 * ls.length := by
      induction ls with
      | nil => simp
      | cons a ls ih =>
        have h : (contribution d i a).length ≤ 2 := by unfold contribution; split <;> simp
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    have hc := count (List.finRange i.val)
    simp only [List.length_finRange] at hc
    have hi := i.isLt
    simp only [rows, List.length_append, List.length_singleton]
    split <;> simp only [List.length_singleton, List.length_nil] <;> omega

open Circuit in
/-- The selected constant has an ordinary exact XOR-write circuit in its
masked coordinates. The target register is arbitrary. -/
theorem masked_write (d : BitVec k) :
    ∃ p : Program (BoundedWrite.Wires (rows d)),
      depth p ≤ 100 * Nat.clog 2 (k + 3) +
        4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (rows d))) + 69 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, FanoutExpansion.IsOrdinary g) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (fun x =>
        ψ (CoherentWrite.move (CoherentWrite.values (rows d)) CoherentWrite.controls x)) := by
  obtain ⟨p, dep, ordinary, action⟩ := BoundedWrite.expand (rows d) (k + 2) (rows_degree d)
  refine ⟨p, by simpa only [Nat.add_assoc] using dep, ordinary, fun ψ => ?_⟩
  rw [action, CoherentWrite.write_exact]

open Circuit
open ControlledIncrement (parallel_left_word parallel_right_word)

def mask (d : BitVec k) (v : Wire k → Bool) : Wire k → Bool :=
  Sum.elim (v ∘ Sum.inl) (fun j => xor (v (.inr j)) (d.getLsbD j.val))

theorem mask_encode (d x : BitVec k) (c : Bool) :
    mask d (encode c x) = encode c (x ^^^ d) := by
  funext j
  cases j <;> simp [mask, encode]

def maskProgram (d : BitVec k) : Program (Wire k) :=
  parallel ([] : Program Unit) (NativePauli.program (fun j => d.getLsbD j.val) (fun _ => false))

theorem mask_action (d : BitVec k) (ψ : Ket (Wire k)) : run (maskProgram d) ψ = ψ ∘ mask d := by
  have act (φ : Ket (Fin k)) :
      run (NativePauli.program (fun j => d.getLsbD j.val) (fun _ => false)) φ =
        φ ∘ fun x i => xor (x i) (d.getLsbD i.val) := by
    rw [NativePauli.exact_action]
    funext x
    simp [PauliRigidity.pauli, PauliRigidity.weight, Slots.phase]
    rfl
  funext x
  exact parallel_right_word _ _ act ψ x

/-- Addition in unmasked register coordinates, keeping the control. -/
def values (d : BitVec k) (x : Wire k → Bool) : Wire k → Bool :=
  mask d (CoherentWrite.values (rows d) (mask d x))

theorem values_correct (d x : BitVec k) (c : Bool) :
    values d (encode c x) = encode c (x + (if c then d else 0#k)) := by
  rw [values, mask_encode, rows_correct, mask_encode, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private def sourceMask (d : BitVec k) (x : Wire k ⊕ Wire k → Bool) : Wire k ⊕ Wire k → Bool :=
  Sum.elim (mask d (x ∘ Sum.inl)) (x ∘ Sum.inr)

private def targetMask (d : BitVec k) (x : Wire k ⊕ Wire k → Bool) : Wire k ⊕ Wire k → Bool :=
  Sum.elim (x ∘ Sum.inl) (mask d (x ∘ Sum.inr))

private theorem unmask_move (d : BitVec k) (x : Wire k ⊕ Wire k → Bool) :
    sourceMask d (targetMask d (CoherentWrite.move (CoherentWrite.values (rows d))
      CoherentWrite.controls (sourceMask d x))) =
      CoherentWrite.move (values d) CoherentWrite.controls x := by
  funext j
  rcases j with (u | i) | (u | i)
  all_goals simp [sourceMask, targetMask, mask, CoherentWrite.move, CoherentWrite.controls,
    values, Function.comp_def]

/-- Mask the source before and after the write, and XOR the same constant
into the target once. The result uses the original register coordinates. -/
theorem write_exact (d : BitVec k) :
    ∃ p : Program (BoundedWrite.Wires (rows d)),
      depth p ≤ 100 * Nat.clog 2 (k + 3) +
        4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (rows d))) + 159 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, FanoutExpansion.IsOrdinary g) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (fun x =>
        ψ (CoherentWrite.move (values d) CoherentWrite.controls x)) := by
  obtain ⟨p, dep, ordinary, eq⟩ := masked_write d
  let src := parallel (maskProgram d) ([] : Program (Wire k))
  let dst := parallel ([] : Program (Wire k)) (maskProgram d)
  let lift (q : Program (Wire k ⊕ Wire k)) :=
    parallel q ([] : Program (NativeBank.Work (CoherentWrite.polynomial (rows d) CoherentWrite.controls)))
  have srcAction (ψ : Ket (Wire k ⊕ Wire k)) : run src ψ = ψ ∘ sourceMask d :=
    funext (parallel_left_word _ _ (mask_action d) ψ)
  have dstAction (ψ : Ket (Wire k ⊕ Wire k)) : run dst ψ = ψ ∘ targetMask d :=
    funext (parallel_right_word _ _ (mask_action d) ψ)
  have empty {W : Type} [DecidableEq W] : TreeGateSupport.BoundedThree ([] : Program W) :=
    by simp [TreeGateSupport.BoundedThree]
  let small := ControlledIncrement.mask_small (k := k) (fun j => d.getLsbD j.val) (fun _ => false)
  obtain ⟨s, ds, _, gs, es⟩ := FanoutExpansion.expand_program (lift src) 3
    (TreeGateSupport.bounded_parallel _ _ (TreeGateSupport.bounded_parallel _ _ small empty) empty)
  obtain ⟨t, dt, _, gt, et⟩ := FanoutExpansion.expand_program (lift dst) 3
    (TreeGateSupport.bounded_parallel _ _ (TreeGateSupport.bounded_parallel _ _ empty small) empty)
  refine ⟨s ++ t ++ p ++ s, ?_, ?_, ?_⟩
  · have hs : depth (lift src) * (2 * Nat.clog 2 3 + 1) = 30 := rfl
    have ht : depth (lift dst) * (2 * Nat.clog 2 3 + 1) = 30 := rfl
    rw [hs] at ds
    rw [ht] at dt
    simp only [depth, List.length_append] at ds dt dep ⊢
    omega
  · intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (((h | h) | h) | h)
    · exact gs l h
    · exact gt l h
    · exact ordinary l h
    · exact gs l h
  · intro ψ
    simp only [run_append, es, et, lift, logical_action, srcAction, dstAction, eq]
    apply congrArg cleanInput
    funext x
    simp only [Function.comp_apply, unmask_move]

theorem inverse (d : BitVec k) : Function.LeftInverse (values (-d)) (values d) := by
  intro v
  obtain ⟨c, x, rfl⟩ := ControlledIncrement.encode_surj v
  rw [values_correct, values_correct]
  congr 1
  cases c <;> simp

abbrev Work (d : BitVec k) := Reversible.Work (rows d) (rows (-d))

def scratchBudget (k : ℕ) := 2 * (k + 1)^2 * (2 * (k + 3) + 1)

private theorem scratch_bound (d : BitVec k) :
    Fintype.card (Reversible.Scratch (rows d)) ≤ scratchBudget k := by
  have count (ls : List (Wire k)) :
      (ls.map (fun j => (rows d j).length)).sum ≤ 2 * (k + 1) * ls.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      have h := rows_length d j
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (rows d j).length]
      exact Nat.add_le_add ih h
  have sites : (CoherentWrite.controls.map (fun j => (rows d j).length)).sum ≤ 2 * (k + 1)^2 := by
    simpa [CoherentWrite.controls, Wire, Fintype.card_sum, Nat.add_comm 1 k, pow_two, Nat.mul_assoc]
      using count CoherentWrite.controls
  exact (CoherentWrite.resources (rows d) (k + 2) (rows_degree d)).2.trans
    (Nat.mul_le_mul_right _ sites)

/-- Total width of the clean in-place controlled constant addition. -/
def widthBudget (k : ℕ) := 2 * (k + 1) + 2 * scratchBudget k

theorem width_bound (d : BitVec k) :
    Fintype.card (Wire k ⊕ Work d) ≤ widthBudget k := by
  have h := scratch_bound d
  have h' := scratch_bound (-d)
  simp only [Work, Reversible.Work, Fintype.card_sum, widthBudget, Wire, Fintype.card_unit,
    Fintype.card_fin]
  omega

/-- Ordinary depth bound for the in-place construction. -/
def depthBudget (k : ℕ) := 200 * Nat.clog 2 (k + 3) + 8 * Nat.clog 2 (widthBudget k) + 333

open FanoutExpansion in
/-- Clean in-place addition of a selected constant, with arbitrary ket input. -/
theorem inplace (d : BitVec k) :
    ∃ p : Program (Wire k ⊕ Work d),
      depth p ≤ depthBudget k ∧ OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ values (-d)) := by
  obtain ⟨p, dp, gp, ep⟩ := write_exact d
  obtain ⟨q, dq, gq, eq⟩ := write_exact (-d)
  obtain ⟨s, ds, _, gs, es⟩ :=
    expand_program (Reversible.swapRegisters (A := Wire k)) 3 (ControlledIncrement.swap_small k)
  have sw : ∀ ψ, run s ψ = ψ ∘ Reversible.swapWord :=
    fun ψ => (es ψ).trans (funext (Reversible.swap_action ψ))
  have right : Function.RightInverse (values (-d)) (values d) := by
    intro x
    have h := inverse (-d) x
    simpa using h
  refine ⟨ReversibleWrites.ofWrites p q s, ?_, ?_, fun ψ =>
    ReversibleWrites.ofWrites_exact p q s _ _ (inverse d) right ep eq sw ψ⟩
  · have hs : depth (Reversible.swapRegisters (A := Wire k)) * (2 * Nat.clog 2 3 + 1) = 15 := rfl
    rw [hs] at ds
    have card (v : BitVec k) :
        Fintype.card (BoundedWrite.Wires (rows v)) ≤ 2 * (k + 1) + scratchBudget k := by
      have h := scratch_bound v
      change Fintype.card (NativeBank.Work (CoherentWrite.polynomial (rows v)
        CoherentWrite.controls)) ≤ scratchBudget k at h
      simp only [BoundedWrite.Wires, Fintype.card_sum, Wire, Fintype.card_unit, Fintype.card_fin]
      omega
    have widen (v : BitVec k) :
        Nat.clog 2 (Fintype.card (BoundedWrite.Wires (rows v))) ≤ Nat.clog 2 (widthBudget k) := by
      apply Nat.clog_mono_right
      exact (card v).trans (by unfold widthBudget; omega)
    have h := widen d
    have h' := widen (-d)
    unfold ReversibleWrites.ofWrites
    simp only [depth, List.length_map]
    change depth (onSharedData _ _) ≤ _
    rw [onSharedData_depth]
    have pad := parallel_depth s ([] : Program (Reversible.Scratch (rows d)))
    simp only [depth, List.length_nil, max_zero, List.length_append, depthBudget] at *
    omega
  · have nilOrd {X : Type} [DecidableEq X] : OrdinaryProgram ([] : Program X) := by simp [OrdinaryProgram]
    have appendOrd {S T X : Type} [DecidableEq S] [DecidableEq T] [DecidableEq X]
        {v : Program (X ⊕ S)} (hv : OrdinaryProgram v) :
        OrdinaryProgram (appendWork (B := T) v) :=
      ordinary_rename _ (ordinary_parallel _ _ hv nilOrd)
    apply ordinary_rename
    apply ordinary_append
    · exact appendOrd (ordinary_append gp (ordinary_parallel _ _ gs nilOrd))
    · exact ordinary_rename _ (appendOrd gq)

open Manuscript.Assembly in
/-- Compile the exact controlled constant addition to the manuscript depth. -/
theorem inplace_constant_depth (d : BitVec k) :
    ∃ (a : Paper.Composition.Register) (q : Program (Wire k ⊕ a.Wire)),
      Clean q (fun ψ => ψ ∘ values (-d)) ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (Wire k ⊕ a.Wire) ≤ ordinaryPolynomial (widthBudget k) (depthBudget k) *
        2 ^ (ordinaryExponent * (depthBudget k + 1)^2) := by
  obtain ⟨p, dep, ordinary, action⟩ := inplace d
  let a : Paper.Composition.Register := ⟨Work d, inferInstance, inferInstance⟩
  exact CleanCompression.compress a p _ _ _ (width_bound d) dep ordinary action

end DepthReduction.Exact.ControlledAddition
