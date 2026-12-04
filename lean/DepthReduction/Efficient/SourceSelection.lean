module

public import DepthReduction.GeneralClifford
public import DepthReduction.PassComposition

/-! # Choosing a clean native circuit under a total-width budget -/

@[expose] public section
namespace DepthReduction.Efficient.SourceSelection
open Circuit Paper.Composition
noncomputable section

/-- A clean native implementation of the supplied source program. -/
structure Implementation (p : Program (Fin n)) where
  scratch : Register
  program : Program (Fin n ⊕ scratch.Wire)
  clean : Clean program (run p)

namespace Implementation
variable {p : Program (Fin n)}
def layers (x : Implementation p) := depth x.program
def width (x : Implementation p) := Fintype.card (Fin n ⊕ x.scratch.Wire)

def prefer (budget : ℕ) (x y : Implementation p) : Implementation p :=
  if y.width ≤ budget ∧ (y.layers < x.layers ∨ (y.layers = x.layers ∧ y.width < x.width)) then y else x

/-- Minimize actual compiled depth, using total width to break ties. Candidates
whose total width exceeds the budget cannot replace the starting circuit. -/
def select (budget : ℕ) (start : Implementation p) : List (Implementation p) → Implementation p
  | [] => start
  | x :: xs => prefer budget (select budget start xs) x

theorem select_width (budget) (start : Implementation p) (fits : start.width ≤ budget) (xs) :
    (select budget start xs).width ≤ budget := by
  induction xs with
  | nil => exact fits
  | cons x xs ih => unfold select prefer; split <;> omega

theorem select_le_start (budget) (start : Implementation p) (xs) :
    (select budget start xs).layers ≤ start.layers := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold select prefer; split <;> omega

theorem select_le_member (budget) (start x : Implementation p) (xs) (h : x ∈ xs) (fits : x.width ≤ budget) :
    (select budget start xs).layers ≤ x.layers := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · unfold select prefer; split <;> omega
    · have prev := ih h
      unfold select prefer; split <;> omega
end Implementation

variable (p : Program (Fin n))

def direct : Implementation p :=
  ⟨⟨Empty,inferInstance,inferInstance⟩,parallel p [],1,norm_one,fun ψ => by rw [one_smul]; exact logical_action p ψ⟩

abbrev noH (p : Program (Fin n)) := ∀ l ∈ p, ∀ g ∈ l.gates, HadamardFree.allowed g

def hadamardFree (ok : noH p) : Implementation p :=
  ⟨⟨HadamardFree.Work p,inferInstance,inferInstance⟩,HadamardFree.compile p,(HadamardFree.depth_reduction p ok).1⟩

def clifford (ok : GeneralClifford.IsClifford p) : Implementation p :=
  ⟨⟨GeneralClifford.Work p ok,inferInstance,inferInstance⟩,GeneralClifford.compile p ok,(GeneralClifford.depth_reduction p ok).1⟩

def splitAt (ok : Program (Fin n) → Prop) (i : Fin p.length) := ok (p.take i.val) ∧ ok (p.drop (i.val+1))

theorem rebuild (i : Fin p.length) : (p.take i.val ++ [p.get i]) ++ p.drop (i.val+1) = p := by
  rw [show p.get i = p[i.val] from rfl,List.take_append_getElem i.isLt,List.take_append_drop]

def hadamardSandwich (i : Fin p.length) (ok : splitAt p noH i) : Implementation p :=
  let l := p.take i.val
  let r := p.drop (i.val+1)
  ⟨⟨HadamardFree.Work l ⊕ HadamardFree.Work r,inferInstance,inferInstance⟩,
    HadamardFree.sandwich l (p.get i) r,
    (congrArg (fun q => Clean (HadamardFree.sandwich l (p.get i) r) (run q)) (rebuild p i)).mp
      (HadamardFree.sandwich_exact l r (p.get i) ok.1 ok.2).1⟩

def cliffordSandwich (i : Fin p.length) (ok : splitAt p GeneralClifford.IsClifford i) : Implementation p :=
  let l := p.take i.val
  let r := p.drop (i.val+1)
  ⟨⟨GeneralClifford.WorkW l ok.1 ⊕ GeneralClifford.WorkW r ok.2,inferInstance,inferInstance⟩,
    GeneralClifford.sandwich l ok.1 (p.get i) r ok.2,
    (congrArg (fun q => Clean (GeneralClifford.sandwich l ok.1 (p.get i) r ok.2) (run q)) (rebuild p i)).mp
      (GeneralClifford.sandwich_exact l ok.1 (p.get i) r ok.2).1⟩

open scoped Classical in
def eligible {α : Type u} (P : Prop) (make : P → α) : List α := if h : P then [make h] else []

private theorem eligible_mem {α : Type u} {P : Prop} (make : P → α) (h : P) : make h ∈ eligible P make := by
  simp [eligible,h]

/-- Try every disjoint source clock as the possible middle of a sandwich. -/
def alternatives : List (Implementation p) :=
  [direct p] ++ eligible (noH p) (hadamardFree p) ++ eligible (GeneralClifford.IsClifford p) (clifford p) ++
    (List.finRange p.length).flatMap (fun i =>
      eligible (splitAt p noH i) (hadamardSandwich p i) ++
      eligible (splitAt p GeneralClifford.IsClifford i) (cliffordSandwich p i))

def optimize (budget : ℕ) (start : Implementation p) := Implementation.select budget start (alternatives p)

theorem optimal (budget : ℕ) (start x : Implementation p) (candidate : x ∈ alternatives p) (fits : x.width ≤ budget) :
    (optimize p budget start).layers ≤ x.layers :=
  Implementation.select_le_member budget start x _ candidate fits

theorem clifford_mem (h : GeneralClifford.IsClifford p) : clifford p h ∈ alternatives p := by
  simp [alternatives,eligible_mem (clifford p) h]

theorem cliffordSandwich_mem (i : Fin p.length) (h : splitAt p GeneralClifford.IsClifford i) :
    cliffordSandwich p i h ∈ alternatives p := by
  unfold alternatives
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_right _ (eligible_mem _ h)⟩

/-- A common polynomial bound covering every direct or structured alternative. -/
def specialWidth (n D : ℕ) := 137*n + 172*n^2 + D*n*(1+5*n)

/-- Each applicable bound holds for the very same selected implementation. -/
def depthLimits (p : Program (Fin n)) (general chosen : ℕ) : Prop :=
  chosen ≤ min p.length general ∧
  (noH p → chosen ≤ 32) ∧
  (GeneralClifford.IsClifford p → chosen ≤ GeneralClifford.depthBound) ∧
  (∀ i : Fin p.length, splitAt p noH i → chosen ≤ 65) ∧
  (∀ i : Fin p.length, splitAt p GeneralClifford.IsClifford i → chosen ≤ 2 * GeneralClifford.depthBound + 1)

theorem optimize_limits (start : Implementation p) (general W : ℕ) (hd : start.layers ≤ general) (hw : start.width ≤ W) :
    let budget := max W (specialWidth n p.length)
    let out := optimize p budget start
    out.width ≤ budget ∧ depthLimits p general out.layers := by
  classical
  intro budget out
  refine ⟨Implementation.select_width _ _ (hw.trans (Nat.le_max_left ..)) _,?_⟩
  have fit (x : Implementation p) (h : x.width ≤ specialWidth n p.length) : x.width ≤ budget := h.trans (Nat.le_max_right ..)
  have entry (x : Implementation p) (mem : x ∈ alternatives p) (w : x.width ≤ specialWidth n p.length) :
      out.layers ≤ x.layers := optimal p _ _ _ mem (fit x w)
  have guardH (h : noH p) := eligible_mem (hadamardFree p) h
  have splitH (i : Fin p.length) (h : splitAt p noH i) : hadamardSandwich p i h ∈ alternatives p := by
    unfold alternatives
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_left _ (eligible_mem _ h)⟩
  refine ⟨le_min ?_ ((Implementation.select_le_start _ _ _).trans hd),?_,?_,?_,?_⟩
  · apply (entry (direct p) (by simp [alternatives]) ?_).trans
    · exact (parallel_depth p ([] : Program Empty)).le.trans (by simp [depth])
    · change Fintype.card (Fin n ⊕ Empty) ≤ specialWidth n p.length
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_empty,Nat.add_zero]; unfold specialWidth; omega
  · intro h
    obtain ⟨_,hd',hw'⟩ := HadamardFree.depth_reduction p h
    apply (entry (hadamardFree p h) (by simp [alternatives,guardH h]) ?_).trans hd'
    simp only [Fintype.card_fin] at hw'
    exact hw'.trans (by unfold specialWidth; omega)
  · intro h
    obtain ⟨_,hd',hw'⟩ := GeneralClifford.depth_reduction p h
    apply (entry (clifford p h) (clifford_mem p h) ?_).trans hd'
    exact hw'.trans (by unfold specialWidth; omega)
  · intro i h
    obtain ⟨_,hd',hw'⟩ := HadamardFree.sandwich_exact (p.take i.val) (p.drop (i.val+1)) (p.get i) h.1 h.2
    apply (entry _ (splitH i h) ?_).trans hd'
    simp only [Fintype.card_fin] at hw'
    have length : (p.take i.val).length + (p.drop (i.val+1)).length ≤ p.length := by simp; omega
    have costs := Nat.mul_le_mul_right (1+5*n) (Nat.mul_le_mul_right n length)
    exact hw'.trans (by unfold specialWidth; omega)
  · intro i h
    obtain ⟨_,hd',hw'⟩ := GeneralClifford.sandwich_exact (p.take i.val) h.1 (p.get i) (p.drop (i.val+1)) h.2
    apply (entry _ (cliffordSandwich_mem p i h) ?_).trans hd'
    simp only [Fintype.card_fin] at hw'
    exact hw'.trans (by unfold specialWidth; omega)

end
end DepthReduction.Efficient.SourceSelection
