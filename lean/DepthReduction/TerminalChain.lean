module

public import DepthReduction.LinearAction
public import DepthReduction.CleanCompose
public import DepthReduction.CircuitInverse
public import DepthReduction.Seed

/-! # Native circuit for the terminal active chain

A stage applies one sign bank and then the layer of Hadamards on its outgoing
cut. This module concerns the active operator on its logical wires.
-/

@[expose] public section

namespace DepthReduction.Circuit.TerminalChain

open Bank

variable {W : Type*} [DecidableEq W]

structure Step (W : Type*) [DecidableEq W] where
  bank : Poly W
  boundary : Layer W

/-- A terminal step whose boundary consists of Hadamards. -/
def Step.HadamardOnly (st : Step W) : Prop :=
  ∀ g ∈ st.boundary.gates, ∃ w, g = Gate.H w

theorem Step.hadamardOnly_pad {V : Type*} [DecidableEq V] (st : Step W) (h : st.HadamardOnly)
    (p : Poly (W ⊕ V)) : (⟨p,parallelLayer st.boundary idle⟩ : Step (W ⊕ V)).HadamardOnly := by
  intro g hg
  change g ∈ _ ++ [] at hg
  rw [List.append_nil] at hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨w,rfl⟩ := h u hu
  exact ⟨.inl w,rfl⟩

noncomputable def action (st : Step W) (ψ : Ket W) := run [st.boundary] (NativeBank.action st.bank ψ)
noncomputable def execute (steps : List (Step W)) (ψ : Ket W) := steps.foldl (fun v st => action st v) ψ

noncomputable def bankLinear {K : Type} (p : Bank.Poly K) : Ket K →ₗ[ℂ] Ket K where
  toFun := NativeBank.action p
  map_add' f g := by funext x; exact mul_add ..
  map_smul' z f := by funext x; exact mul_left_comm ..

noncomputable def executeLinear {K : Type} [DecidableEq K] : List (Step K) → Ket K →ₗ[ℂ] Ket K
  | [] => LinearMap.id
  | st::ss => (executeLinear ss).comp ((linearRun [st.boundary]).comp (bankLinear st.bank))

theorem executeLinear_apply {K : Type} [DecidableEq K] (ss : List (Step K)) (φ : Ket K) :
    executeLinear ss φ = execute ss φ := by
  induction ss generalizing φ with
  | nil => rfl
  | cons st ss ih =>
    change executeLinear ss (linearRun [st.boundary] (NativeBank.action st.bank φ)) = _
    rw [linearRun_apply,ih]; rfl

abbrev Aux : List (Step W) → Type
  | [] => Empty
  | st::ss => NativeBank.Work st.bank ⊕ Aux ss

instance auxFin : (ss : List (Step W)) → Fintype (Aux ss)
  | [] => inferInstanceAs (Fintype Empty)
  | st::ss => letI := auxFin ss; inferInstanceAs (Fintype (NativeBank.Work st.bank ⊕ Aux ss))

instance auxEq : (ss : List (Step W)) → DecidableEq (Aux ss)
  | [] => inferInstanceAs (DecidableEq Empty)
  | st::ss => letI := auxEq ss; inferInstanceAs (DecidableEq (NativeBank.Work st.bank ⊕ Aux ss))

variable [Fintype W]

noncomputable def tick (st : Step W) : Program (W ⊕ NativeBank.Work st.bank) :=
  NativeBank.compile st.bank ++ parallel [st.boundary] []

noncomputable def compile : (ss : List (Step W)) → Program (W ⊕ Aux ss)
  | [] => []
  | st::ss => onSharedData (tick st) (compile ss)

theorem tick_exact (st : Step W) (ψ : Ket W) :
    run (tick st) (cleanInput ψ) = cleanInput (action st ψ) := by
  rw [tick,run_append,NativeBank.compile_exact,logical_action]; rfl

theorem exact_action (ss : List (Step W)) (ψ : Ket W) :
    run (compile ss) (cleanInput ψ) = cleanInput (execute ss ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih => exact onSharedData_exact _ _ _ _ (tick_exact st) ih ψ

omit [Fintype W] in
private theorem reverse_boundary_cancel (st : Step W) (h : st.HadamardOnly) (ψ : Ket W) :
    run [Inverse.reversed st.boundary] (run [st.boundary] ψ) = ψ := by
  have empty (b : Bool) : (Inverse.correctionLayer (Inverse.reversed st.boundary) b).gates = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g hg
    obtain ⟨w,rfl⟩ := h g (List.mem_reverse.mp hg)
    rfl
  simpa only [Inverse.layer,run_cons,run_nil,empty,sweep_nil] using
    Inverse.cancel_layer st.boundary ψ

noncomputable def undoAction (st : Step W) (ψ : Ket W) :=
  NativeBank.action st.bank (run [Inverse.reversed st.boundary] ψ)

noncomputable def executeUndo : List (Step W) → Ket W → Ket W
  | [], ψ => ψ
  | st::ss, ψ => undoAction st (executeUndo ss ψ)

omit [Fintype W] in
theorem executeUndo_cancel (ss : List (Step W)) (hh : ∀ st ∈ ss, Step.HadamardOnly st) (ψ : Ket W) :
    executeUndo ss (execute ss ψ) = ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change undoAction st (executeUndo ss (execute ss (action st ψ))) = ψ
    rw [ih (fun t ht => hh t (List.mem_cons_of_mem _ ht)),undoAction,action,
      reverse_boundary_cancel st (hh st (by simp))]
    funext x
    cases h : eval st.bank x <;> simp [NativeBank.action,h,Slots.phase]

noncomputable def undoTick (st : Step W) : Program (W ⊕ NativeBank.Work st.bank) :=
  parallel [Inverse.reversed st.boundary] [] ++ NativeBank.compile st.bank

/-- Reverse a terminal program using the original bank compilers on the
same clean workspaces. When the boundaries contain only Hadamards, one
clock suffices to undo each boundary. -/
noncomputable def uncompile : (ss : List (Step W)) → Program (W ⊕ Aux ss)
  | [] => []
  | st::ss => onSharedDataReverse (undoTick st) (uncompile ss)

theorem uncompile_action (ss : List (Step W)) (ψ : Ket W) :
    run (uncompile ss) (cleanInput ψ) = cleanInput (executeUndo ss ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    exact onSharedDataReverse_exact _ _ _ _ (fun φ => by
      rw [undoTick,run_append,logical_action,NativeBank.compile_exact,undoAction]) ih ψ

theorem uncompile_cancel (ss : List (Step W)) (hh : ∀ st ∈ ss, Step.HadamardOnly st) (ψ : Ket W) :
    run (uncompile ss) (run (compile ss) (cleanInput ψ)) = cleanInput ψ := by
  rw [exact_action,uncompile_action,executeUndo_cancel ss hh]

theorem uncompile_depth (ss : List (Step W)) : depth (uncompile ss) = depth (compile ss) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    change depth (onSharedDataReverse _ _) = depth (onSharedData _ _)
    rw [onSharedDataReverse_depth,onSharedData_depth,ih]
    simp only [undoTick,tick,depth,List.length_append]
    have one : (parallel [Inverse.reversed st.boundary] ([] : Program (NativeBank.Work st.bank))).length = 1 := rfl
    have forward : (parallel [st.boundary] ([] : Program (NativeBank.Work st.bank))).length = 1 := rfl
    rw [one,forward]; omega

theorem depth_by_arity (d : ℕ) (ss : List (Step W)) (h : ∀ st ∈ ss, degreeLE st.bank d) :
    depth (compile ss) ≤ ss.length * (max 10 (20 * (Nat.clog 2 d - 1) + 3) + 3) := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons st ss ih =>
    have hb := NativeBank.compile_depth_tree st.bank d (h st (by simp))
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    change depth (onSharedData _ _) ≤ _
    rw [onSharedData_depth]
    simp only [tick,depth,List.length_append,parallel,List.length_cons,List.length_nil,List.map_nil,
      Nat.succ_mul] at *
    omega

/-- The clock bound per bank of arity at most twelve, including its
outgoing Hadamards. -/
def bankDepthBound := 52

/-- The general binary-tree bound still applies up to arity sixteen. -/
theorem depth_small (d : ℕ) (small : d ≤ 16) (ss : List (Step W)) (h : ∀ st ∈ ss, degreeLE st.bank d) :
    depth (compile ss) ≤ ss.length * 66 :=
  (depth_by_arity d ss h).trans (Nat.mul_le_mul_left _ (by
    have log : Nat.clog 2 d ≤ 4 := Nat.clog_le_of_le_pow small
    omega))

theorem depth_bound (ss : List (Step W)) (h : ∀ st ∈ ss, degreeLE st.bank 12) :
    depth (compile ss) ≤ ss.length * bankDepthBound := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons st ss ih =>
    have hd := NativeBank.compile_depth_twelve st.bank (h st (by simp))
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    change depth (onSharedData _ _) ≤ _
    rw [onSharedData_depth]
    simp only [tick,depth,List.length_append,parallel,List.length_cons,List.length_nil,List.map_nil,
      Nat.succ_mul,bankDepthBound] at *
    omega

omit [Fintype W] in
theorem width_by_arity (d : ℕ) (ss : List (Step W)) (h : ∀ st ∈ ss, degreeLE st.bank d) :
    Fintype.card (Aux ss) ≤ (2*d+1)*(ss.map (fun s => s.bank.length)).sum := by
  induction ss with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.mul_zero]; exact (Fintype.card_eq_zero (α := Empty)).le
  | cons st ss ih =>
    have hb := NativeBank.work_width st.bank d (h st (by simp))
    rw [Nat.mul_comm] at hb
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    change Fintype.card (NativeBank.Work st.bank ⊕ Aux ss) ≤ _
    simp only [Fintype.card_sum,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add hb ht

omit [Fintype W] in
theorem width_bound (ss : List (Step W)) (h : ∀ st ∈ ss, degreeLE st.bank 12) :
    Fintype.card (Aux ss) ≤ 25*(ss.map (fun s => s.bank.length)).sum := width_by_arity 12 ss h

/-- Simultaneous Hadamards on exactly the changing coordinates of one cut. -/
noncomputable def boundary (cut : W → Bool) : Layer W :=
  ⟨(Finset.univ.filter (fun w => cut w)).toList.map Gate.H, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h; simpa [Gate.support] using h⟩

end DepthReduction.Circuit.TerminalChain
