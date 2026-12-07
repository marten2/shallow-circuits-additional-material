module

public import DepthReduction.Exact.SmallArithmetic
public import DepthReduction.Exact.WeightProbe
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # A numbered native zero test for the signed-coset readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingReadout

open Circuit Exact.SmallArithmetic

/-- The tree for a complete block of (2^h) consecutive literal occurrences. -/
def full (label : ℕ → α) : ℕ → ℕ → AndTree α
  | 0, base => .leaf (label base)
  | h + 1, base => .node (full label h base) (full label h (base + 2 ^ h))

theorem full_height (label : ℕ → α) (h base : ℕ) :
    (full label h base).height = h := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih => simp [full, AndTree.height, ih]

theorem full_all (label : ℕ → α) (h base : ℕ) (x : α → Bool) :
    (full label h base).all x = true ↔ ∀ j < 2 ^ h, x (label (base + j)) = true := by
  induction h generalizing base with
  | zero =>
    simp only [full, AndTree.all, pow_zero]
    refine ⟨fun hx j hj => ?_, fun hx => by simpa using hx 0 (by decide)⟩
    obtain rfl : j = 0 := by omega
    simpa using hx
  | succ h ih =>
    simp only [full, AndTree.all, Bool.and_eq_true, ih, pow_succ, Nat.mul_two]
    constructor
    · rintro ⟨left, right⟩ j hj
      by_cases small : j < 2 ^ h
      · exact left j small
      · simpa only [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt small)] using
          right (j - 2 ^ h) (by omega)
    · intro hx
      exact ⟨fun j hj => hx j (by omega), fun j hj => by
        simpa only [Nat.add_assoc] using hx (2 ^ h + j) (by omega)⟩

/-- Every node has a wire. The postorder chart puts the two subtrees first, followed by
the current root. -/
def nodes : ℕ → ℕ
  | 0 => 1
  | h + 1 => nodes h + nodes h + 1

theorem nodes_formula (h : ℕ) : nodes h + 1 = 2 ^ (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [nodes, pow_succ]
    omega

/-- The numerical work chart is generated from the height alone. -/
def numbered (label : ℕ → α) : (h base : ℕ) → (full label h base).Wires ≃ Fin (nodes h)
  | 0, _ => finOneEquiv.symm
  | h + 1, base =>
    (Equiv.sumCongr ((Equiv.sumCongr (numbered label h base)
      (numbered label h (base + 2 ^ h))).trans finSumFinEquiv) finOneEquiv.symm).trans finSumFinEquiv

theorem numbered_root (label : ℕ → α) (h base : ℕ) :
    (numbered label h base (full label h base).root).val = nodes h - 1 := by
  cases h with
  | zero => rfl
  | succ h =>
    change nodes h + nodes h + 0 = nodes (h+1) - 1
    simp [nodes]

/-- Follow a postorder wire index to its leaf occurrence, if it is a leaf. -/
def leafOfWire : ℕ → ℕ → ℕ → Option ℕ
  | 0, base, _ => some base
  | h + 1, base, wire =>
    if wire < nodes h then leafOfWire h base wire
    else if wire < nodes h + nodes h then
      leafOfWire h (base + 2 ^ h) (wire - nodes h)
    else none

theorem numbered_origin (label : ℕ → α) (h base : ℕ) (w : (full label h base).Wires) :
    (full label h base).origin w =
      (leafOfWire h base (numbered label h base w).val).map label := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    rcases w with (w|w)|w
    · have pos : (numbered label h base w).val < nodes h := (numbered label h base w).isLt
      change (full label h base).origin w =
        (leafOfWire (h+1) base (numbered label h base w).val).map label
      simpa only [leafOfWire, ite_eq_left pos] using ih base w
    · let i := (numbered label h (base+2^h) w).val
      have pos : i < nodes h := (numbered label h (base+2^h) w).isLt
      change (full label h (base+2^h)).origin w =
        (leafOfWire (h+1) base (nodes h+i)).map label
      have off : ¬ nodes h+i < nodes h := by omega
      have fit : nodes h+i < nodes h+nodes h := by omega
      simpa only [leafOfWire, ite_eq_right off, ite_eq_left fit, Nat.add_sub_cancel_left] using
        ih (base+2^h) w
    · change none = (leafOfWire (h+1) base (nodes h+nodes h)).map label
      have off : ¬ nodes h+nodes h < nodes h := by omega
      simp only [leafOfWire, ite_eq_right off, Nat.lt_irrefl, ite_false, Option.map_none]

/-- Addresses past the real word reuse input zero as a literal. Repetition changes no
conjunction and needs no prepared constants. -/
def paddedLabel (n j : ℕ) : Fin (n + 1) :=
  if hj : j < n + 1 then ⟨j, hj⟩ else 0

def height (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

def tree (n : ℕ) : AndTree (Fin (n + 1)) := full (paddedLabel n) (height n) 0

theorem tree_all (n : ℕ) (x : Fin (n + 1) → Bool) :
    (tree n).all x = decide (∀ i, x i = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [tree, full_all, decide_eq_true_eq]
  constructor
  · intro h i
    have bound : i.val < 2 ^ height n := i.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    simpa [paddedLabel, i.isLt] using h i.val bound
  · intro h j _
    exact h _

def workChart (n : ℕ) : (tree n).Wires ≃ Fin (nodes (height n)) :=
  numbered (paddedLabel n) (height n) 0

def layout (n : ℕ) : (Logical (n + 1) ⊕ (tree n).Wires) ≃
    (Logical (n + 1) ⊕ Fin (nodes (height n))) :=
  Equiv.sumCongr (Equiv.refl _) (workChart n)

/-- The data and target keep their original positions; scratch is explicitly numbered. -/
noncomputable def program (n : ℕ) : Program (Logical (n + 1) ⊕ Fin (nodes (height n))) :=
  (nativeZeroReadout (tree n)).map (Layer.rename (layout n).toEmbedding)

theorem program_depth (n : ℕ) : depth (program n) = 20 * height n + 15 := by
  change ((nativeZeroReadout (tree n)).map _).length = _
  rw [List.length_map]
  exact (nativeZeroReadout_depth _).trans (by simp [tree, full_height])

theorem program_width (n : ℕ) :
    Fintype.card (Logical (n + 1) ⊕ Fin (nodes (height n))) ≤ 5 * (n + 1) := by
  have bound : 2 ^ height n ≤ 2 * (n + 1) := by
    cases dep : height n with
    | zero => simp only [pow_zero]; omega
    | succ h =>
      have lt : h < Nat.clog 2 (n + 1) := by rw [← height, dep]; omega
      have small := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp lt
      simp only [pow_succ, Nat.mul_two]
      omega
  have card := nodes_formula (height n)
  simp only [pow_succ, Nat.mul_two] at card
  simp only [Logical, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

private theorem relabel_clean (n : ℕ) (ψ : Ket (Logical (n + 1))) :
    relabel (layout n) (cleanInput ψ) = cleanInput ψ := by
  funext y
  have work : (∀ i, y (.inr (workChart n i)) = false) ↔
      ∀ i, y (.inr i) = false :=
    ⟨fun h i => by obtain ⟨j, rfl⟩ := (workChart n).surjective i; exact h j,
      fun h i => h (workChart n i)⟩
  simp [relabel, cleanInput, layout, Function.comp_def, work]

theorem program_exact (n : ℕ) (ψ : Ket (Logical (n + 1))) :
    run (program n) (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  rw [← relabel_clean n ψ, program, rename_run,
    nativeZeroReadout_exact _ (tree_all n), relabel_clean]

def width (n : ℕ) : ℕ := n + 2 + nodes (height n)

/-- Zero-based locations are data (0,ldots,n), target (n+1), then scratch. -/
def flatChart (n : ℕ) :
    (Logical (n + 1) ⊕ Fin (nodes (height n))) ≃ Fin (width n) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

theorem flat_data (n : ℕ) (i : Fin (n + 1)) :
    (flatChart n (.inl (.inl i))).val = i.val := rfl

theorem flat_target (n : ℕ) : (flatChart n (.inl (.inr ()))).val = n + 1 := by
  change n + 1 + 0 = n + 1
  omega

theorem flat_work (n : ℕ) (i : Fin (nodes (height n))) :
    (flatChart n (.inr i)).val = n + 2 + i.val := rfl

theorem flat_width (n : ℕ) : width n ≤ 5 * (n + 1) := by
  simpa only [Logical, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, width] using
    program_width n

noncomputable def flatProgram (n : ℕ) : Program (Fin (width n)) :=
  (program n).map (Layer.rename (flatChart n).toEmbedding)

theorem flatProgram_depth (n : ℕ) : depth (flatProgram n) = 20 * height n + 15 := by
  simpa only [flatProgram, depth, List.length_map] using program_depth n

theorem flatProgram_exact (n : ℕ) (ψ : Ket (Logical (n + 1))) :
    run (flatProgram n) (relabel (flatChart n) (cleanInput ψ)) =
      relabel (flatChart n) (cleanInput (zeroTest ψ)) := by
  rw [flatProgram, rename_run, program_exact]

private noncomputable def programAt (n w : ℕ) (h : n + 1 = w) :
    Program (Logical w ⊕ Fin (nodes (height n))) := by
  subst w
  exact program n

private theorem programAt_depth (n w : ℕ) (h : n + 1 = w) :
    depth (programAt n w h) = 20 * height n + 15 := by
  subst w
  exact program_depth n

private theorem programAt_exact (n w : ℕ) (h : n + 1 = w) (ψ : Ket (Logical w)) :
    run (programAt n w h) (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  subst w
  exact program_exact n ψ

open Exact.WeightProbe

/-- The numbered readout can be inserted between a supplied signed-coset
probe and its inverse, even when the probe has a common phase. -/
theorem finish_with_numbered_readout {u j n : ℕ} (hj : j ≤ u)
    (h : n + 1 = Nat.clog 2 (u + 1)) (a : Paper.Composition.Register)
    (p : Program (Wires u ⊕ a.Wire)) (phase : ℂ)
    (compute : ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) =
      cleanInput (computed j (phase • ψ))) :
    ∃ q : Program (Wires u ⊕ (a.Wire ⊕ Fin (nodes (height n)))),
      depth q ≤ 5 * depth p + (20 * height n + 15) ∧
      ∀ ψ : Ket (Data u), run q (cleanInput (input ψ)) =
        cleanInput (input (weightXor j ψ)) := by
  let b : Paper.Composition.Register := ⟨Fin (nodes (height n)), inferInstance, inferInstance⟩
  let z : Program (Readout u ⊕ b.Wire) := programAt n _ h
  obtain ⟨q, cost, exactKet⟩ := finish_with_readout hj a p phase compute b z 1
    (fun ψ => by simpa only [one_smul] using programAt_exact n _ h ψ)
  have dz : depth z = 20 * height n + 15 := programAt_depth n _ h
  exact ⟨q, by simpa only [dz] using cost, fun ψ => by simpa only [one_smul] using exactKet ψ⟩

end DepthReduction.Uniform.ShorCountingReadout
