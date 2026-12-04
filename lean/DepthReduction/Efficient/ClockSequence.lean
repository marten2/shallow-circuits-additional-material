module

public import DepthReduction.Efficient.PivotNumbered

/-! # Sequential composition of certified native T clocks -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit GeneralClifford

variable {A : Type} [DecidableEq A] {m n : ℕ}

private theorem append_clifford {p q : Program A} (hp : IsClifford p) (hq : IsClifford q) :
    IsClifford (p ++ q) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (hp l) (hq l)

/-- A Clifford word consumes no designated T clock. -/
def ofClifford (p : Program A) (h : IsClifford p) : NamedClocks A 0 where
  before _ := []
  before_clifford _ l mem := by simp at mem
  clock _ := idle
  clock_only_T _ _ mem := by simp [idle] at mem
  after := p
  after_clifford := h

theorem ofClifford_program (p : Program A) (h : IsClifford p) :
    (ofClifford p h).program = p := rfl

/-- Retain both clock lists in order, merging the interior Clifford words. -/
def append (p : NamedClocks A m) (q : NamedClocks A n) : NamedClocks A (m+n) where
  before s := if s < m then p.before s else (if s = m then p.after else []) ++ q.before (s-m)
  before_clifford s := by
    split
    · exact p.before_clifford _
    · apply append_clifford _ (q.before_clifford _)
      split
      · exact p.after_clifford
      · intro l mem; simp at mem
  clock s := if s < m then p.clock s else q.clock (s-m)
  clock_only_T := by
    intro s g hg
    split at hg
    · exact p.clock_only_T _ _ hg
    · exact q.clock_only_T _ _ hg
  after := if n = 0 then p.after ++ q.after else q.after
  after_clifford := by
    split
    · exact append_clifford p.after_clifford q.after_clifford
    · exact q.after_clifford

theorem append_program (p : NamedClocks A m) (q : NamedClocks A n) :
    (p.append q).program = p.program ++ q.program := by
  have kept : (List.range m).flatMap (fun s => (p.append q).before s ++ [(p.append q).clock s]) =
      (List.range m).flatMap (fun s => p.before s ++ [p.clock s]) := by
    apply List.flatMap_congr
    intro i hi
    have small := List.mem_range.mp hi
    simp only [append, ite_eq_left small]
  have added (s : ℕ) : (p.append q).before (m+s) ++ [(p.append q).clock (m+s)] =
      (if s = 0 then p.after else []) ++ (q.before s ++ [q.clock s]) := by
    have notlt : ¬m+s < m := by omega
    have first : m+s = m ↔ s = 0 := by omega
    simp only [append, ite_eq_right notlt, first, Nat.add_sub_cancel_left, List.append_assoc]
  simp only [program, List.range_add, List.flatMap_append, List.flatMap_map, kept]
  rw [List.flatMap_congr (fun s _ => added s)]
  cases n with
  | zero => simp only [List.range_zero, List.flatMap_nil, List.nil_append, append, ite_true,
      List.append_assoc]
  | succ k =>
    simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.succ_ne_zero,
      ite_false, ite_true, List.nil_append, append, List.append_assoc]

/-- Add idle T clocks when a normalization backend has a fixed budget. -/
def idleClocks (A : Type) [DecidableEq A] (q : ℕ) : NamedClocks A q where
  before _ := []
  before_clifford _ l mem := by simp at mem
  clock _ := idle
  clock_only_T _ _ mem := by simp [idle] at mem
  after := []
  after_clifford l mem := by simp at mem

theorem idleClocks_exact (q : ℕ) (ψ : Ket A) : run (idleClocks A q).program ψ = ψ := by
  simp only [idleClocks, program, List.nil_append, List.append_nil]
  induction List.range q with
  | nil => rfl
  | cons s ss ih => simpa only [List.flatMap_cons, List.singleton_append, run_cons, idle, sweep_nil] using ih

def pad (p : NamedClocks A m) (h : m ≤ n) : NamedClocks A n :=
  (Nat.add_sub_of_le h) ▸ p.append (idleClocks A (n-m))

theorem pad_exact (p : NamedClocks A m) (h : m ≤ n) (ψ : Ket A) : run (p.pad h).program ψ = run p.program ψ := by
  have programCast {i j : ℕ} (eq : i = j) (c : NamedClocks A i) : ((eq ▸ c) : NamedClocks A j).program = c.program := by
    cases eq
    rfl
  rw [pad, programCast, append_program, run_append, idleClocks_exact]

end DepthReduction.Efficient.Pivots.NamedClocks
