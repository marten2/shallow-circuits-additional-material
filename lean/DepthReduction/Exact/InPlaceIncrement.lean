module

public import DepthReduction.Exact.ControlledIncrement
public import DepthReduction.Exact.BoundedWrite
public import DepthReduction.Exact.CleanCompression
public import DepthReduction.NativePauli
public import DepthReduction.Exact.ReversibleWrites
public import DepthReduction.Spectator
public import Mathlib.Data.BitVec

/-! # In-place controlled increment with clean uncomputation -/

@[expose] public section

namespace DepthReduction.Exact.ControlledIncrement

open Circuit

theorem encode_surj (y : Wire k → Bool) : ∃ c v, encode c v = y := by
  let _ : Fintype (BitVec k) := Fintype.ofEquiv (Fin (2 ^ k)) BitVec.equivFin.symm.toEquiv
  let bits (v : BitVec k) (i : Fin k) := v.getLsbD i.val
  have inj : Function.Injective bits := by
    intro x z h
    exact BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i, hi⟩)
  have hc : Fintype.card (BitVec k) = Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv]
    simp
  obtain ⟨v, eq⟩ := ((Fintype.bijective_iff_injective_and_card bits).2 ⟨inj, hc⟩).2 (y ∘ Sum.inr)
  refine ⟨y (.inl ()), v, ?_⟩
  funext j
  rcases j with u | i
  · cases u; rfl
  · exact congrFun eq i

/-- Complement the data bits while preserving the control. -/
def complement (x : Wire k → Bool) : Wire k → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun i => !x (.inr i))

private theorem complement_encode (c : Bool) (x : BitVec k) :
    complement (encode c x) = encode c (~~~x) := by
  funext j
  cases j with
  | inl u => rfl
  | inr i => simp [complement, encode]

/-- Word permutation that reverses a controlled modular increment. -/
def backwards (x : Wire k → Bool) : Wire k → Bool :=
  complement (CoherentWrite.values (rows k) (complement x))

/-- The inverse word permutation reads the controlled decrement. -/
theorem backwards_correct (c : Bool) (x : BitVec k) :
    backwards (encode c x) = encode c (x - (BitVec.ofBool c).setWidth k) := by
  rw [backwards, complement_encode, rows_correct, complement_encode, decrement_via_complement]

private theorem left_inverse (k : ℕ) :
    Function.LeftInverse (backwards (k := k)) (CoherentWrite.values (rows k)) := by
  intro x
  obtain ⟨c, v, rfl⟩ := encode_surj x
  rw [rows_correct, backwards_correct, increment, BitVec.add_sub_cancel]

private theorem right_inverse (k : ℕ) :
    Function.RightInverse (backwards (k := k)) (CoherentWrite.values (rows k)) := by
  intro x
  obtain ⟨c, v, rfl⟩ := encode_surj x
  rw [backwards_correct, rows_correct, increment, BitVec.sub_add_cancel]

/-- Flip the data word with parallel Pauli X gates. -/
def complementProgram (k : ℕ) : Program (Wire k) :=
  parallel ([] : Program Unit) (NativePauli.program (fun _ => true) (fun _ => false))

theorem parallel_left_word {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (f : (A → Bool) → A → Bool) (h : ∀ ψ, run p ψ = ψ ∘ f)
    (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel p ([] : Program B)) ψ x = ψ (Sum.elim (f (x ∘ Sum.inl)) (x ∘ Sum.inr)) := by
  have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j; cases j <;> rfl
  have eq := congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
  change run (parallel p ([] : Program B)) ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
    run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) at eq
  rw [eta, h] at eq
  exact eq

theorem parallel_right_word {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A]
    (p : Program B) (f : (B → Bool) → B → Bool) (h : ∀ ψ, run p ψ = ψ ∘ f)
    (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel ([] : Program A) p) ψ x = ψ (Sum.elim (x ∘ Sum.inl) (f (x ∘ Sum.inr))) := by
  have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j; cases j <;> rfl
  have eq := congrFun (Spectator.parallel_right_slice p ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)
  change run (parallel ([] : Program A) p) ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
    run p (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) at eq
  rw [eta, h] at eq
  exact eq

private theorem complement_action (ψ : Ket (Wire k)) : run (complementProgram k) ψ = ψ ∘ complement := by
  have local_action (φ : Ket (Fin k)) :
      run (NativePauli.program (fun _ => true) (fun _ => false)) φ =
        φ ∘ fun x i => !x i := by
    rw [NativePauli.exact_action]
    funext x
    have shift : PauliRigidity.shift (fun _ => true) x = (fun i => !x i) := by
      funext i; simp [PauliRigidity.shift]
    simp [PauliRigidity.pauli, PauliRigidity.weight, shift, Slots.phase]
  funext x
  exact parallel_right_word _ _ local_action ψ x


private def leftWord (x : Wire k ⊕ Wire k → Bool) : Wire k ⊕ Wire k → Bool :=
  Sum.elim (complement (x ∘ Sum.inl)) (x ∘ Sum.inr)

private def rightWord (x : Wire k ⊕ Wire k → Bool) : Wire k ⊕ Wire k → Bool :=
  Sum.elim (x ∘ Sum.inl) (complement (x ∘ Sum.inr))

/-- Flip the first data word of a register pair. -/
def leftProgram (k : ℕ) : Program (Wire k ⊕ Wire k) :=
  parallel (complementProgram k) ([] : Program (Wire k))

/-- Flip the second data word of a register pair. -/
def rightProgram (k : ℕ) : Program (Wire k ⊕ Wire k) :=
  parallel ([] : Program (Wire k)) (complementProgram k)

private theorem left_action (ψ : Ket (Wire k ⊕ Wire k)) : run (leftProgram k) ψ = ψ ∘ leftWord := by
  funext x
  exact parallel_left_word _ _ complement_action ψ x

private theorem right_action (ψ : Ket (Wire k ⊕ Wire k)) : run (rightProgram k) ψ = ψ ∘ rightWord := by
  funext x
  exact parallel_right_word _ _ complement_action ψ x

private theorem inverse_write_word (x : Wire k ⊕ Wire k → Bool) :
    leftWord (CoherentWrite.move (CoherentWrite.values (rows k)) CoherentWrite.controls
      (leftWord (rightWord x))) =
      CoherentWrite.move backwards CoherentWrite.controls x := by
  funext j
  rcases j with (c | i) | (c | i) <;>
    simp [leftWord, rightWord, complement, backwards, CoherentWrite.move, CoherentWrite.controls,
      Function.comp_def]

/-- Use a clean carry-lookahead write with any private workspace
to implement controlled increment and restore the old word. -/
theorem inplace_of_write {R : Type} [Fintype R] [DecidableEq R]
    (p : Program ((Wire k ⊕ Wire k) ⊕ R))
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput
      (ψ ∘ CoherentWrite.move (CoherentWrite.values (rows k)) CoherentWrite.controls)) :
    ∃ q : Program (Wire k ⊕ (Wire k ⊕ (R ⊕ R))),
      depth q = 2*depth p+21 ∧ ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ backwards) := by
  let l := parallel (leftProgram k) ([] : Program R)
  let r := parallel (rightProgram k) ([] : Program R)
  let inv := l ++ p ++ l ++ r
  let sw := Reversible.swapRegisters (A := Wire k)
  have he (ψ : Ket (Wire k ⊕ Wire k)) :
      run inv (cleanInput ψ) = cleanInput (ψ ∘ CoherentWrite.move backwards CoherentWrite.controls) := by
    simp only [inv,l,r,run_append,logical_action,left_action,right_action,h]
    apply congrArg cleanInput
    funext x
    simp only [Function.comp_apply,inverse_write_word]
  refine ⟨ReversibleWrites.ofWrites p inv sw,?_,fun ψ => ?_⟩
  · have dl : depth l = 6 := rfl
    have dr : depth r = 6 := rfl
    have ds : depth (parallel sw ([] : Program R)) = 3 :=
      (parallel_depth sw []).trans ((max_zero _).trans rfl)
    have de : depth (ReversibleWrites.ofWrites p inv sw) =
        depth (onSharedData (p ++ parallel sw ([] : Program R)) inv) := by
      simp [ReversibleWrites.ofWrites,depth]
    rw [de,onSharedData_depth]
    simp only [inv,depth,List.length_append] at dl dr ds ⊢
    omega
  · exact ReversibleWrites.ofWrites_exact p inv sw _ _ (left_inverse k) (right_inverse k)
      h he (fun χ => funext (Reversible.swap_action χ)) ψ

/-- One write workspace is reused in both directions. -/
abbrev WriteScratch (k : ℕ) :=
  NativeBank.Work (CoherentWrite.polynomial (rows k) CoherentWrite.controls)

/-- The secondary word and reusable polynomial scratch. -/
abbrev InPlaceWork (k : ℕ) := Wire k ⊕ WriteScratch k

/-- The in-place implementation before grouping its scratch registers. -/
noncomputable def raw (k : ℕ) : Program ((Wire k ⊕ Wire k) ⊕ WriteScratch k) :=
  let write := CoherentWrite.compile (rows k)
  let swap := parallel Reversible.swapRegisters ([] : Program (WriteScratch k))
  let left := parallel (leftProgram k) ([] : Program (WriteScratch k))
  let right := parallel (rightProgram k) ([] : Program (WriteScratch k))
  write ++ swap ++ left ++ write ++ left ++ right

/-- Write the incremented word, exchange registers, then erase using the
complemented increment as the inverse. -/
noncomputable def inplace (k : ℕ) : Program (Wire k ⊕ InPlaceWork k) :=
  (raw k).map (Layer.rename (Equiv.sumAssoc (Wire k) (Wire k) (WriteScratch k)).toEmbedding)

private theorem raw_action (ψ : Ket (Wire k ⊕ Wire k)) :
    run (raw k) (cleanInput ψ) = cleanInput
      (ψ ∘ CoherentWrite.move (CoherentWrite.values (rows k)) CoherentWrite.controls ∘
        Reversible.swapWord ∘ CoherentWrite.move backwards CoherentWrite.controls) := by
  have swap (φ : Ket (Wire k ⊕ Wire k)) : run Reversible.swapRegisters φ = φ ∘ Reversible.swapWord :=
    funext (Reversible.swap_action φ)
  simp only [raw, run_append, logical_action, CoherentWrite.write_exact, swap, left_action, right_action]
  apply congrArg cleanInput
  funext x
  simp only [Function.comp_apply]
  rw [inverse_write_word]

/-- Exact on arbitrary input amplitudes. Both work registers return to zero. -/
theorem inplace_exact (ψ : Ket (Wire k)) :
    run (inplace k) (cleanInput ψ) = cleanInput (ψ ∘ backwards) := by
  rw [inplace, ← nested_input (A := Wire k) (B := WriteScratch k) ψ, rename_run, raw_action,
    ← nested_input (A := Wire k) (B := WriteScratch k) (ψ ∘ backwards)]
  apply congrArg (relabel _)
  apply congrArg (cleanInput (A := WriteScratch k))
  funext x
  let data := x ∘ Sum.inl
  let aux := x ∘ Sum.inr
  let old := fun w => xor (aux w) (backwards data w)
  let f := CoherentWrite.values (rows k)
  let y := CoherentWrite.move f CoherentWrite.controls
    (Reversible.swapWord (CoherentWrite.move backwards CoherentWrite.controls x))
  have left : y ∘ Sum.inl = old := by
    funext i
    simp [y, old, data, aux, CoherentWrite.move, CoherentWrite.controls, Reversible.swapWord,
      Function.comp_def]
  have right (i : Wire k) : y (.inr i) = xor (data i) (f old i) := by
    simp [y, old, data, aux, CoherentWrite.move, CoherentWrite.controls, Reversible.swapWord,
      Function.comp_def]
  have erase : (∀ i, y (.inr i) = false) ↔ ∀ i, aux i = false := by
    constructor
    · intro h
      have eq : f old = data := by
        funext i
        have h' := h i
        rw [right] at h'
        cases h₁ : data i <;> cases h₂ : f old i <;> simp_all
      have undo : old = backwards data := (left_inverse k old).symm.trans (congrArg backwards eq)
      intro i
      have e := congrFun undo i
      change xor (aux i) _ = _ at e
      cases h₁ : aux i <;> cases h₂ : backwards data i <;> simp_all
    · intro h i
      have eq : old = backwards data := by
        funext j
        simp [old, h]
      have undo : f (backwards data) = data := right_inverse k data
      rw [right, eq, undo, Bool.xor_self]
  change (if ∀ i, y (.inr i) = false then ψ (y ∘ Sum.inl) else 0) =
    if ∀ i, aux i = false then ψ (backwards data) else 0
  by_cases h : ∀ i, aux i = false
  · have eq : old = backwards data := by funext i; simp [old, h]
    rw [ite_eq_left (erase.mpr h), ite_eq_left h, left, eq]
  · rw [ite_eq_right (fun hs => h (erase.mp hs)), ite_eq_right h]

/-- The native fanout implementation has logarithmic depth and quadratic
total width. -/
theorem inplace_bounds (k : ℕ) :
    depth (inplace k) ≤ 40 * (Nat.clog 2 (k + 2) - 1) + 35 ∧
    Fintype.card (Wire k ⊕ InPlaceWork k) ≤ 2 * (k + 1) + 2 * (k + 1) * (2 * (k + 2) + 1) := by
  constructor
  · have hwrite := (increment_write k).1
    unfold inplace raw
    simp only [depth, List.length_map, List.length_append]
    change depth (CoherentWrite.compile (rows k)) +
      depth (parallel Reversible.swapRegisters ([] : Program (WriteScratch k))) +
      depth (parallel (leftProgram k) ([] : Program (WriteScratch k))) +
      depth (CoherentWrite.compile (rows k)) +
      depth (parallel (leftProgram k) ([] : Program (WriteScratch k))) +
      depth (parallel (rightProgram k) ([] : Program (WriteScratch k))) ≤ _
    have hs : depth (parallel (Reversible.swapRegisters (A := Wire k))
        ([] : Program (WriteScratch k))) = 3 := rfl
    have hl : depth (parallel (leftProgram k) ([] : Program (WriteScratch k))) = 6 := rfl
    have hr : depth (parallel (rightProgram k) ([] : Program (WriteScratch k))) = 6 := rfl
    rw [hs, hl, hr]
    omega
  · have h : Fintype.card (WriteScratch k) ≤ 2 * (k + 1) * (2 * (k + 2) + 1) :=
      write_scratch_bound k
    simp only [InPlaceWork, Wire, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega

open TreeGateSupport FanoutExpansion in
theorem swap_support {W : Type} [DecidableEq W] [Fintype W] :
    BoundedThree (Reversible.swapRegisters (A := W)) := by
  let layer := Scatter.layer (some : W → Option (W))
  have small : ∀ g ∈ layer.gates, g.support.card ≤ 3 := by
    intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    have target : Scatter.targets (some : W → Option (W)) a = {Sum.inr a} := by
      ext j
      cases j <;> simp [Scatter.targets, eq_comm]
    simp [Scatter.gate, Gate.support, target]
  intro l hl g hg
  change l ∈ [layer, layer.rename (Equiv.sumComm (W) (W)).toEmbedding, layer] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact small g hg
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [Gate.support_rename] using small f hf
  · exact small g hg

open TreeGateSupport in
theorem swap_small (k : ℕ) : BoundedThree (Reversible.swapRegisters (A := Wire k)) :=
  swap_support

open TreeGateSupport in
theorem pauli_support (a b : Fin k → Bool) : BoundedThree (NativePauli.program a b) := by
  have single (kind : NativePauli.Kind) (bits : Fin k → Bool) :
      ∀ g ∈ (NativePauli.gates kind bits).gates, g.support.card ≤ 3 := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    cases kind <;> simp [NativePauli.Kind.gate, Gate.support]
  intro l hl
  simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact single _ _

open TreeGateSupport in
theorem mask_small (a b : Fin k → Bool) :
    BoundedThree (parallel ([] : Program Unit) (NativePauli.program a b)) :=
  bounded_parallel _ _ (by simp [BoundedThree]) (pauli_support a b)

open TreeGateSupport FanoutExpansion in
/-- Ancilla-free expansion of the wide layers of the in-place increment.
The resulting ordinary circuit has the same width and exact ket action. -/
theorem inplace_ordinary (k : ℕ) :
    ∃ p : Program (Wire k ⊕ InPlaceWork k),
      depth p ≤ 200 * Nat.clog 2 (k + 2) +
        8 * Nat.clog 2 (Fintype.card (Wire k ⊕ InPlaceWork k)) + 243 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, IsOrdinary g) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ backwards) := by
  let e := Equiv.sumAssoc (Wire k) (Wire k) (WriteScratch k)
  let swap := parallel (Reversible.swapRegisters (A := Wire k)) ([] : Program (WriteScratch k))
  let left := parallel (leftProgram k) ([] : Program (WriteScratch k))
  let right := parallel (rightProgram k) ([] : Program (WriteScratch k))
  have empty {W : Type} [DecidableEq W] : BoundedThree ([] : Program W) := by simp [BoundedThree]
  obtain ⟨w, dw, gw, ew⟩ := BoundedWrite.expand (rows k) (k + 1) (rows_degree k)
  obtain ⟨s, ds, _, gs, es⟩ := expand_program swap 3 (bounded_parallel _ _ (swap_small k) empty)
  obtain ⟨l, dl, _, gl, el⟩ := expand_program left 3
    (bounded_parallel _ _ (bounded_parallel _ _ (mask_small (fun _ => true) (fun _ => false)) empty) empty)
  obtain ⟨r, dr, _, gr, er⟩ := expand_program right 3
    (bounded_parallel _ _ (bounded_parallel _ _ empty (mask_small (fun _ => true) (fun _ => false))) empty)
  let q := w ++ s ++ l ++ w ++ l ++ r
  refine ⟨q.map (Layer.rename e.toEmbedding), ?_, ?_, ?_⟩
  · have hs : depth swap * (2 * Nat.clog 2 3 + 1) = 15 := rfl
    have hl : depth left * (2 * Nat.clog 2 3 + 1) = 30 := rfl
    have hr : depth right * (2 * Nat.clog 2 3 + 1) = 30 := rfl
    rw [hs] at ds
    rw [hl] at dl
    rw [hr] at dr
    have card := Fintype.card_congr e
    change Fintype.card (BoundedWrite.Wires (rows k)) =
      Fintype.card (Wire k ⊕ InPlaceWork k) at card
    rw [card, show k + 1 + 1 = k + 2 by omega] at dw
    simp only [q, depth, List.length_map, List.length_append] at dw ds dl dr ⊢
    omega
  · intro l hl g hg
    obtain ⟨layer, hLayer, rfl⟩ := List.mem_map.mp hl
    obtain ⟨gate, hGate, rfl⟩ := List.mem_map.mp hg
    have ordinary : IsOrdinary gate := by
      simp only [q, List.mem_append] at hLayer
      rcases hLayer with (((((h | h) | h) | h) | h) | h)
      · exact gw layer h gate hGate
      · exact gs layer h gate hGate
      · exact gl layer h gate hGate
      · exact gw layer h gate hGate
      · exact gl layer h gate hGate
      · exact gr layer h gate hGate
    cases gate <;> exact ordinary
  · intro ψ
    rw [← nested_input (A := Wire k) (B := WriteScratch k) ψ, rename_run]
    have action (φ : Ket ((Wire k ⊕ Wire k) ⊕ WriteScratch k)) : run q φ = run (raw k) φ := by
      simp only [q, raw, run_append, ew, es, el, er, swap, left, right]
    rw [action, ← rename_run]
    rw [show e = Equiv.sumAssoc (Wire k) (Wire k) (WriteScratch k) from rfl, nested_input]
    exact inplace_exact ψ

open Manuscript.Assembly in
/-- Compile the clean controlled increment to the manuscript depth bound. -/
theorem inplace_constant_depth (k : ℕ) :
    let M := 2 * (k + 1) + 2 * (k + 1) * (2 * (k + 2) + 1)
    let D := 200 * Nat.clog 2 (k + 2) + 8 * Nat.clog 2 M + 243
    ∃ (a : Paper.Composition.Register) (q : Program (Wire k ⊕ a.Wire)),
      Clean q (fun ψ => ψ ∘ backwards) ∧ depth q ≤ Manuscript.depthBound ∧
      Fintype.card (Wire k ⊕ a.Wire) ≤
        ordinaryPolynomial M D * 2 ^ (ordinaryExponent * (D + 1) ^ 2) := by
  intro M D
  obtain ⟨p, dep, ordinary, action⟩ := inplace_ordinary k
  let a : Paper.Composition.Register := ⟨InPlaceWork k, inferInstance, inferInstance⟩
  have width : Fintype.card (Wire k ⊕ a.Wire) ≤ M := (inplace_bounds k).2
  have budget : depth p ≤ D := by
    have logWidth := Nat.clog_mono_right 2 width
    change Nat.clog 2 (Fintype.card (Wire k ⊕ InPlaceWork k)) ≤ Nat.clog 2 M at logWidth
    dsimp only [D]
    omega
  exact CleanCompression.compress a p _ M D width budget ordinary action

end DepthReduction.Exact.ControlledIncrement
