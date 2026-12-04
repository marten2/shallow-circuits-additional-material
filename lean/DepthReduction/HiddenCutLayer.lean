module

public import DepthReduction.PassComposition
public import DepthReduction.TerminalChain

/-! # Collecting hidden Hadamard cuts in a single clock

If each hidden wire changes basis at most once, concatenating the gate lists
of all its cuts preserves disjoint support. The gate order, and hence the
action on arbitrary entangled inputs, is preserved.
-/

@[expose] public section
namespace DepthReduction.Circuit.HiddenCuts

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def ticks (cut : ℕ → S → Bool) (j n : ℕ) : Program S :=
  match n with
  | 0 => []
  | n+1 => TerminalChain.boundary (cut j) :: ticks cut (j+1) n

@[simp] theorem ticks_nil (cut : ℕ → S → Bool) (j : ℕ) : ticks cut j 0 = [] := rfl

@[simp] theorem ticks_cons (cut : ℕ → S → Bool) (j n : ℕ) :
    ticks cut j (n+1) = TerminalChain.boundary (cut j) :: ticks cut (j+1) n := rfl

private theorem at_cut (cut : S → Bool) {g : Gate S} (h : g ∈ (TerminalChain.boundary cut).gates) :
    ∃ w, g = .H w ∧ cut w := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact ⟨w,rfl,by simpa using hw⟩

private theorem origin (cut : ℕ → S → Bool) (j n : ℕ) {g : Gate S}
    (h : g ∈ (ticks cut j n).flatMap Layer.gates) :
    ∃ i w, j ≤ i ∧ g = .H w ∧ cut i w := by
  induction n generalizing j with
  | zero => simp at h
  | succ n ih =>
    rw [ticks_cons,List.flatMap_cons,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨w,rfl,hw⟩ := at_cut _ h
      exact ⟨j,w,le_rfl,rfl,hw⟩
    · obtain ⟨i,w,hi,rfl,hw⟩ := ih _ h
      exact ⟨i,w,by omega,rfl,hw⟩

noncomputable def collect (cut : ℕ → S → Bool)
    (unique : ∀ w i j, cut i w → cut j w → i=j) (j n : ℕ) : Layer S :=
  ⟨(ticks cut j n).flatMap Layer.gates, by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [ticks_cons,List.flatMap_cons,List.pairwise_append]
      refine ⟨(TerminalChain.boundary (cut j)).disjoint,ih _,?_⟩
      intro g hg h hh
      obtain ⟨w,rfl,hw⟩ := at_cut _ hg
      obtain ⟨i,v,hi,rfl,hv⟩ := origin cut _ _ hh
      have neq : w ≠ v := by
        rintro rfl
        have := unique w j i hw hv
        omega
      simpa [Gate.support] using neq⟩

theorem collect_gates (cut : ℕ → S → Bool) (unique) (j n : ℕ) :
    (collect cut unique j n).gates = (ticks cut j n).flatMap Layer.gates := rfl

/-- A wire is present exactly when its scheduled transition is in the
collected interval. This also covers an empty interval. -/
theorem mem_collect (cut : ℕ → S → Bool) (unique) (j n : ℕ) (w : S) :
    Gate.H w ∈ (collect cut unique j n).gates ↔ ∃ k, j ≤ k ∧ k < j+n ∧ cut k w := by
  rw [collect_gates]
  induction n generalizing j with
  | zero => simp; omega
  | succ n ih =>
    rw [ticks_cons,List.flatMap_cons,List.mem_append,ih]
    have at_head : Gate.H w ∈ (TerminalChain.boundary (cut j)).gates ↔ cut j w := by
      simp [TerminalChain.boundary]
    rw [at_head]
    constructor
    · rintro (hit|⟨k,lo,hi,hit⟩)
      · exact ⟨j,le_rfl,by omega,hit⟩
      · exact ⟨k,by omega,by omega,hit⟩
    · rintro ⟨k,lo,hi,hit⟩
      by_cases h : k=j
      · exact Or.inl (h ▸ hit)
      · exact Or.inr ⟨k,by omega,by omega,hit⟩

theorem only_H (cut : ℕ → S → Bool) (unique) (j n : ℕ) {g : Gate S}
    (h : g ∈ (collect cut unique j n).gates) : ∃ w, g = .H w := by
  obtain ⟨_,w,_,e,_⟩ := origin cut j n h
  exact ⟨w,e⟩

theorem collect_clifford (cut : ℕ → S → Bool) (unique) (j n : ℕ) :
    Paper.Composition.CliffordProgram [collect cut unique j n] := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w,rfl⟩ := only_H cut unique j n hg
  rfl

theorem collect_exact (cut : ℕ → S → Bool) (unique) (j n : ℕ) (η : Ket S) :
    run [collect cut unique j n] η = run (ticks cut j n) η := by
  simp only [run_singleton,collect_gates]
  induction n generalizing j η with
  | zero => rfl
  | succ n ih => rw [ticks_cons,List.flatMap_cons,sweep_append,run_cons,ih]

end DepthReduction.Circuit.HiddenCuts
