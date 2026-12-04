module

public import DepthReduction.Efficient.TerminalBellBank

/-! # Separate the catalyst wires from the supplied parity copies -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit Circuit.FamilyPreparation NativeBank
open Catalyst Catalyst.SignResource Catalyst.Encoding SiteCompiler
open Efficient.Factory (SiteTuple SiteAmplitude ShiftEigen)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

abbrev HotWires (k : ℕ) := Output (Rows k) k
abbrev Scratch (k : ℕ) := (m : Rows k) × BellInvolution.Work (2^(k+1)) (positive k m) [()]
abbrev Physical (k : ℕ) := (Rows k ⊕ HotWires k) ⊕ Scratch k

/-- Collect one parity wire per row, all one-hot wires, and then scratch. -/
def groupRows (k : ℕ) : ((m : Rows k) × Register k m) ≃ Physical k where
  toFun
    | ⟨m,.inl (.inl _)⟩ => .inl (.inl m)
    | ⟨m,.inl (.inr j)⟩ => .inl (.inr (m,BellInvolution.wire (2^(k+1)) j))
    | ⟨m,.inr w⟩ => .inr ⟨m,w⟩
  invFun
    | .inl (.inl m) => ⟨m,.inl (.inl ())⟩
    | .inl (.inr (m,j)) => ⟨m,.inl (.inr ((BellInvolution.wire (2^(k+1))).symm j))⟩
    | .inr ⟨m,w⟩ => ⟨m,.inr w⟩
  left_inv := by
    rintro ⟨m,(i|w)⟩
    · rcases i with ⟨⟩|i
      · rfl
      · simp
    · rfl
  right_inv := by
    rintro ((m|⟨m,j⟩)|⟨m,w⟩)
    · rfl
    · simp
    · rfl

theorem index_onto {I : Type} (W : I → Type) (is : List I) (i : I) (w : W i)
    (h : i ∈ is) : ∃ y : Bundle W is, index W is y = ⟨i,w⟩ := by
  induction is with
  | nil => simp at h
  | cons j js ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.inl w,rfl⟩
    · obtain ⟨y,hy⟩ := ih h
      exact ⟨.inr y,hy⟩

/-- The canonical physical naming of the bundled rows. -/
def groupedLayout (k : ℕ) : Wire k ≃ Physical k :=
  (Equiv.ofBijective (index (Register k) (masks k))
    ⟨index_injective _ (Finset.nodup_toList _), fun ⟨m,w⟩ =>
      index_onto (Register k) (masks k) m w (by simp [masks])⟩).trans (groupRows k)

def parityValues (k : ℕ) (x : Fin (k+1) → Bool) : Rows k → Bool :=
  fun m => selector k x m ()

private theorem selector_parity (n : ℕ) (m : BitMask n) (x : Fin n → Bool) (o b : Bool) :
    (controlWord n x o b m).2 = xor b (Junction.parity ((maskPositions n m).map x)) := by
  induction n generalizing o b with
  | zero => simp [controlWord,maskPositions,Junction.parity]
  | succ n ih =>
    obtain ⟨pick,m⟩ := m
    cases pick <;>
      simp [controlWord,maskPositions,Junction.parity,ih,List.map_map,Function.comp_def]

/-- The supplied controls are exactly the parities of the selected axes. -/
theorem parityValues_mask (k : ℕ) (x : Fin (k+1) → Bool) (m : Rows k) :
    parityValues k x m = Junction.parity ((maskPositions (k+1) m.val).map x) := by
  simp [parityValues,selector,selector_parity]

def groupedWord (k : ℕ) (x : Fin (k+1) → Bool) (q : SiteTuple k) : Physical k → Bool :=
  Sum.elim (Sum.elim (parityValues k x) (oneHot k q)) (fun _ => false)

private theorem row_basis (k : ℕ) (x : Fin (k+1) → Bool) (q : SiteTuple k) (m : Rows k) :
    rowState k x m (q m) = basis (fun w => groupedWord k x q (groupRows k ⟨m,w⟩)) := by
  rw [rowState,clean_tensor,← tensor_basis]
  apply congrArg basis
  funext w
  rcases w with (⟨⟩|j)|w
  · rfl
  · simp [groupedWord,groupRows,oneHot,BellInvolution.hot,eq_comm]
  · rfl

private theorem tuple_basis (k : ℕ) (x : Fin (k+1) → Bool) (q : SiteTuple k) :
    tuple k x q = basis (groupedWord k x q ∘ groupedLayout k) := by
  rw [tuple,show (fun m => rowState k x m (q m)) = (fun m =>
    basis fun w => groupedWord k x q (groupRows k ⟨m,w⟩)) from funext (row_basis k x q)]
  rw [product_basis (Register k) (fun z => groupedWord k x q (groupRows k z))]
  rfl

theorem grouped_tuple (k : ℕ) (x : Fin (k+1) → Bool) (q : SiteTuple k) :
    relabel (groupedLayout k) (tuple k x q) =
      cleanInput (tensor (basis (parityValues k x)) (basis (oneHot k q))) := by
  rw [tuple_basis,clean_tensor,← tensor_basis,← tensor_basis]
  funext y
  have h : y ∘ groupedLayout k = groupedWord k x q ∘ groupedLayout k ↔
      y = groupedWord k x q := by
    constructor
    · intro eq
      funext w
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
        congrFun eq ((groupedLayout k).symm w)
    · intro eq; rw [eq]
  simp only [relabel,basis,h]
  by_cases eq : y = groupedWord k x q <;> simp_all [groupedWord]

/-- The full catalyst ket on the physical one-hot register. -/
def hotState (k : ℕ) (κ : SiteAmplitude k) : Ket (HotWires k) :=
  ∑ q, κ q • basis (oneHot k q)

theorem grouped_state (k : ℕ) (x : Fin (k+1) → Bool) (κ : SiteAmplitude k) :
    relabel (groupedLayout k) (state k x κ) =
      cleanInput (tensor (basis (parityValues k x)) (hotState k κ)) := by
  funext y
  have h (q : SiteTuple k) :
      tuple k x q (y ∘ groupedLayout k) =
        cleanInput (tensor (basis (parityValues k x)) (basis (oneHot k q))) y :=
    congrFun (grouped_tuple k x q) y
  simp only [state,relabel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h,hotState,
    cleanInput,tensor]
  by_cases pure : ∀ j, y (.inr j) = false
  · simp only [ite_eq_left pure,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp [pure]

def groupedClocks (k : ℕ) : Pivots.NamedClocks (Physical k) 2 where
  before s := ((clocks k).before s).map (Layer.rename (groupedLayout k).toEmbedding)
  before_clifford s := CubicStage.map_clifford _ ((clocks k).before_clifford s)
  clock s := ((clocks k).clock s).rename (groupedLayout k).toEmbedding
  clock_only_T s g hg := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨i,rfl⟩ := (clocks k).clock_only_T s f hf
    exact ⟨_,rfl⟩
  after := ((clocks k).after).map (Layer.rename (groupedLayout k).toEmbedding)
  after_clifford := CubicStage.map_clifford _ (clocks k).after_clifford

theorem grouped_program (k : ℕ) :
    (groupedClocks k).program = (program k).map (Layer.rename (groupedLayout k).toEmbedding) := by
  simp [groupedClocks,program,Pivots.NamedClocks.program,List.map_flatMap,List.map_append]

theorem grouped_eigen_exact (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ) :
    let input := cleanInput (A := Scratch bs.length)
      (tensor (basis (parityValues bs.length (b::bs).get)) (hotState bs.length κ))
    run (groupedClocks bs.length).program input =
      Slots.phase ((b::bs).all id) • input := by
  dsimp only
  rw [← grouped_state, grouped_program, rename_run, eigen_exact b bs κ hκ]
  rfl

theorem grouped_eigen_word (k : ℕ) (x : Fin (k+1) → Bool) (κ : SiteAmplitude k) (hκ : ShiftEigen κ) :
    let input := cleanInput (A := Scratch k) (tensor (basis (parityValues k x)) (hotState k κ))
    run (groupedClocks k).program input = Slots.phase ((List.ofFn x).all id) • input := by
  rcases eq : List.ofFn x with _ | ⟨b,bs⟩
  · have impossible := congrArg List.length eq
    simp at impossible
  · have size : k = bs.length := Nat.succ.inj (by
      simpa only [List.length_ofFn,List.length_cons] using congrArg List.length eq)
    subst k
    have get : (b::bs).get = x := by
      funext i
      change (b::bs)[i.val] = _
      rw [getElem_congr_coll eq.symm,List.getElem_ofFn]
      rfl
    rw [← get]
    simpa only [List.ofFn_get] using grouped_eigen_exact b bs κ hκ

theorem grouped_coded_exact (b : Bool) (bs : List Bool) (lo : 3 ≤ bs.length+1) :
    let κ := Factory.codedAmplitude bs.length (Factory.Encoded.normalization bs.length)
    let input := cleanInput (A := Scratch bs.length)
      (tensor (basis (parityValues bs.length (b::bs).get)) (hotState bs.length κ))
    run (groupedClocks bs.length).program input =
      Slots.phase ((b::bs).all id) • input :=
  grouped_eigen_exact b bs _ (Factory.Coded.amplitude_shift_all bs.length lo)

end

end DepthReduction.Efficient.TerminalBellBank
