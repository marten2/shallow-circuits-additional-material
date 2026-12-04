module

public import DepthReduction.Efficient.TerminalMixedInput
public import DepthReduction.Efficient.ClockSequence
public import DepthReduction.LinearWriteFast

/-! # Copy live subset parities into the terminal bank

All high-degree subset parities and low-degree literal copies share one
linear writer. It preserves the supplied catalyst, even across correlated
one-hot registers, and the same writer erases the data copies.
-/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank Circuit.FamilyPreparation SiteCompiler
open Catalyst.SignResource
open GeneralClifford Pivots CubicStage

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type}

def monomialRows (t : Monomial A) : MonomialWire t → List A
  | .inl (.inl m) => (maskPositions _ m.val).map (literals t).get
  | _ => []

/-- Hot catalyst wires and Bell scratch have empty rows. -/
def inputRows (p : Bank.Poly A) : PolynomialWire p → List A
  | .inl w => (lowOrigin (splitTerms p).1 w).toList
  | .inr w =>
    let m := index MonomialWire (splitTerms p).2 w
    monomialRows m.1 m.2

def monomialCatalyst (t : Monomial A) : Ket (MonomialWire t) :=
  cleanInput (tensor (basis fun _ : Rows t.2.length => false)
    (hotState t.2.length (Factory.codedAmplitude t.2.length (Factory.Encoded.normalization t.2.length))))

/-- The parity targets and low literal targets initially hold zero. -/
def suppliedCatalysts (p : Bank.Poly A) : Ket (PolynomialWire p) :=
  tensor (basis fun _ => false) (product MonomialWire monomialCatalyst (splitTerms p).2)

private theorem basis_translate {W : Type} (x y : W → Bool) :
    basis (fun _ => false) (fun w => xor (y w) (x w)) = basis x y := by
  classical
  have zero : (fun w => xor (y w) (x w)) = (fun _ => false) ↔ y = x := by
    constructor
    · intro h
      funext w
      have eq := congrFun h w
      simpa using eq
    · rintro rfl
      funext w
      exact Bool.xor_self _
  simp [basis, zero]

private theorem monomial_row_values (t : Monomial A) (x : A → Bool) (m : Rows t.2.length) :
    LinearWriteFast.rowValues (monomialRows t) x (.inl (.inl m)) =
      parityValues t.2.length (monomialWord t x) m := by
  rw [parityValues_mask]
  let get : Fin (t.2.length+1) → A := (literals t).get
  change Junction.parity (((maskPositions _ m.val).map get).map x) =
    Junction.parity ((maskPositions _ m.val).map (x ∘ get))
  rw [List.map_map]

private theorem monomial_load (t : Monomial A) (x : A → Bool) (y : MonomialWire t → Bool) :
    monomialCatalyst t (fun w => xor (y w) (LinearWriteFast.rowValues (monomialRows t) x w)) =
      monomialState t x y := by
  have function (m : Rows t.2.length) :
      xor (y (.inl (.inl m))) (LinearWriteFast.rowValues (monomialRows t) x (.inl (.inl m))) =
        xor (y (.inl (.inl m))) (parityValues t.2.length (monomialWord t x) m) := by
    rw [monomial_row_values]
  simp only [monomialCatalyst, monomialState, branchInput, clean_tensor, tensor, Function.comp_def, function]
  simp only [monomialRows, LinearWriteFast.rowValues, List.map_nil, Junction.parity, List.foldr_nil,
    Bool.xor_false, basis_translate]

private theorem bank_load (ts : List (Monomial A)) (x : A → Bool) (y : Bundle MonomialWire ts → Bool) :
    product MonomialWire monomialCatalyst ts
      (fun w => xor (y w) (LinearWriteFast.rowValues (monomialRows (index MonomialWire ts w).1) x
        (index MonomialWire ts w).2)) = bankState ts x y := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change monomialCatalyst t (fun w => xor (y (.inl w)) (LinearWriteFast.rowValues (monomialRows t) x w)) *
      product MonomialWire monomialCatalyst ts
        (fun w => xor (y (.inr w)) (LinearWriteFast.rowValues (monomialRows (index MonomialWire ts w).1) x
          (index MonomialWire ts w).2)) = monomialState t x (y ∘ Sum.inl) * bankState ts x (y ∘ Sum.inr)
    exact congrArg₂ (· * ·) (monomial_load t x (y ∘ Sum.inl)) (ih (y ∘ Sum.inr))

private theorem input_rows_load (p : Bank.Poly A) (x : A → Bool) (y : PolynomialWire p → Bool) :
    suppliedCatalysts p (fun w => xor (y w) (LinearWriteFast.rowValues (inputRows p) x w)) =
      polynomialState p x y := by
  let ls := (splitTerms p).1
  let ts := (splitTerms p).2
  have low (w : LowWire ls) : LinearWriteFast.rowValues (inputRows p) x (.inl w) =
      ((lowOrigin ls w).map x).getD false := by
    change Junction.parity ((lowOrigin ls w).toList.map x) = _
    cases lowOrigin ls w <;> simp [Junction.parity]
  change basis (fun _ : LowWire ls => false)
      (fun w => xor ((y ∘ Sum.inl) w) (LinearWriteFast.rowValues (inputRows p) x (.inl w))) *
    product MonomialWire monomialCatalyst ts
      (fun w => xor ((y ∘ Sum.inr) w) (LinearWriteFast.rowValues (monomialRows (index MonomialWire ts w).1) x
        (index MonomialWire ts w).2)) = lowState ls x (y ∘ Sum.inl) * bankState ts x (y ∘ Sum.inr)
  simp only [low, basis_translate, low_state_basis, bank_load]

variable [Fintype A] [DecidableEq A]

abbrev InputWire (p : Bank.Poly A) := (A ⊕ PolynomialWire p) ⊕ LinearWriteFast.Ports (inputRows p)

instance inputWireEq (p : Bank.Poly A) : DecidableEq (InputWire p) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (A ⊕ PolynomialWire p)))
    (inferInstanceAs (DecidableEq (LinearWriteFast.Ports (inputRows p))))

instance inputWireFinite (p : Bank.Poly A) : Fintype (InputWire p) :=
  @instFintypeSum _ _ (inferInstanceAs (Fintype (A ⊕ PolynomialWire p)))
    (inferInstanceAs (Fintype (LinearWriteFast.Ports (inputRows p))))

def parityCopy (p : Bank.Poly A) : Program (InputWire p) := LinearWriteFast.compileRows (inputRows p)

theorem parity_copy_depth (p : Bank.Poly A) : depth (parityCopy p) = 5 := LinearWriteFast.rows_depth _

private def copyWord (p : Bank.Poly A) (w : A ⊕ PolynomialWire p → Bool) : A ⊕ PolynomialWire p → Bool :=
  Sum.elim (w ∘ Sum.inl) (fun j => xor (w (.inr j)) (LinearWriteFast.rowValues (inputRows p) (w ∘ Sum.inl) j))

private theorem parity_action (p : Bank.Poly A) (ψ : Ket (A ⊕ PolynomialWire p)) :
    run (parityCopy p) (cleanInput ψ) = cleanInput (ψ ∘ copyWord p) := by
  rw [parityCopy, LinearWriteFast.rows_action]
  congr 1
  funext w
  apply congrArg ψ
  funext j
  cases j with
  | inl _ => rfl
  | inr _ => simp [copyWord, CoherentWrite.move, CoherentWrite.controls]

omit [Fintype A] [DecidableEq A] in
private theorem copy_word_twice (p : Bank.Poly A) : Function.Involutive (copyWord p) := by
  intro w
  funext j
  cases j with
  | inl _ => rfl
  | inr _ => simp [copyWord, Function.comp_def]

theorem tensorInput_apply {W : Type} (state : (A → Bool) → Ket W) (ψ : Ket A) (w : A ⊕ W → Bool) :
    tensorInput state ψ w = ψ (w ∘ Sum.inl) * state (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  classical
  simp only [tensorInput, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor]
  rw [Finset.sum_eq_single (w ∘ Sum.inl)]
  · simp [basis]
  · intro x _ ne
    simp [basis, Ne.symm ne]
  · simp

theorem parity_copy_exact (p : Bank.Poly A) (ψ : Ket A) :
    run (parityCopy p) (cleanInput (tensor ψ (suppliedCatalysts p))) =
      cleanInput (tensorInput (polynomialState p) ψ) := by
  rw [parity_action]
  congr 1
  funext w
  rw [tensorInput_apply]
  exact congrArg (ψ (w ∘ Sum.inl) * ·) (input_rows_load p (w ∘ Sum.inl) (w ∘ Sum.inr))

theorem parity_copy_unloads (p : Bank.Poly A) (ψ : Ket A) :
    run (parityCopy p) (cleanInput (tensorInput (polynomialState p) ψ)) =
      cleanInput (tensor ψ (suppliedCatalysts p)) := by
  rw [← parity_copy_exact, parity_action, parity_action]
  congr 1
  funext w
  exact congrArg (tensor ψ (suppliedCatalysts p)) (copy_word_twice p w)

theorem parity_copy_clifford (p : Bank.Poly A) : IsClifford (parityCopy p) := by
  intro l hl g hg i eq
  have refl := LinearWriteFast.rows_reflection (inputRows p) l hl g hg
  subst g
  exact refl

/-- The named terminal clocks act only on private targets. -/
def suppliedCore (p : Bank.Poly A) : NamedClocks (InputWire p) 2 where
  before s := parallel (parallel [] ((polynomialClocks p).before s)) []
  before_clifford s := clifford_parallel _ _
    (clifford_parallel _ _ (by simp [IsClifford]) ((polynomialClocks p).before_clifford s)) (by simp [IsClifford])
  clock s := parallelLayer (parallelLayer idle ((polynomialClocks p).clock s)) idle
  clock_only_T s g hg := by
    simp only [parallelLayer, idle, Layer.rename, List.map_nil, List.nil_append, List.append_nil] at hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, rfl⟩ := (polynomialClocks p).clock_only_T s u hu
    exact ⟨.inl (.inr i), rfl⟩
  after := parallel (parallel [] (polynomialClocks p).after) []
  after_clifford := clifford_parallel _ _
    (clifford_parallel _ _ (by simp [IsClifford]) (polynomialClocks p).after_clifford) (by simp [IsClifford])

omit [Fintype A] in
theorem supplied_core_program (p : Bank.Poly A) :
    (suppliedCore p).program = parallel (parallel ([] : Program A) (polynomialClocks p).program) [] := by
  have left {I J : Type} [DecidableEq I] [DecidableEq J] (q : Program J) :
      parallel ([] : Program I) q = q.map (parallelLayer idle) := by cases q <;> rfl
  have right {I J : Type} [DecidableEq I] [DecidableEq J] (q : Program I) :
      parallel q ([] : Program J) = q.map (parallelLayer · idle) := by cases q <;> rfl
  simp only [suppliedCore, NamedClocks.program, left, right, List.map_append, List.map_flatMap,
    List.map_cons, List.map_nil]

/-- Load the source parities, perform two T clocks for the full polynomial,
and erase all live copies. The supplied state is reusable. -/
def liveClocks (p : Bank.Poly A) : NamedClocks (InputWire p) 2 :=
  let copy := NamedClocks.ofClifford (parityCopy p) (parity_copy_clifford p)
  (copy.append (suppliedCore p)).append copy

theorem live_program (p : Bank.Poly A) : (liveClocks p).program =
    parityCopy p ++ (suppliedCore p).program ++ parityCopy p := by
  rw [liveClocks, NamedClocks.append_program, NamedClocks.append_program, NamedClocks.ofClifford_program]

theorem live_exact (p : Bank.Poly A) (ψ : Ket A) :
    run (liveClocks p).program (cleanInput (tensor ψ (suppliedCatalysts p))) =
      cleanInput (tensor (NativeBank.action p ψ) (suppliedCatalysts p)) := by
  rw [live_program, run_append, run_append, parity_copy_exact, supplied_core_program,
    logical_action, polynomial_program_coherent_exact, parity_copy_unloads]

theorem live_middle_depth (p : Bank.Poly A) : depth (liveClocks p).middlePivot = 7 :=
  (liveClocks p).middlePivot_depth

theorem live_pivot_exact (p : Bank.Poly A) (ψ : Ket A) :
    let c := liveClocks p
    run (c.firstPivot ++ c.middlePivot ++ c.lastPivot)
      (cleanInput (cleanInput (tensor ψ (suppliedCatalysts p)))) =
      cleanInput (cleanInput (tensor (NativeBank.action p ψ) (suppliedCatalysts p))) := by
  dsimp only
  rw [NamedClocks.pivot_exact, live_exact]

end

end DepthReduction.Efficient.TerminalBellBank
