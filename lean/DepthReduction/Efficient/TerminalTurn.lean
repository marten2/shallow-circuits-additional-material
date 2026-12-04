module

public import DepthReduction.Efficient.Turn
public import DepthReduction.TerminalChain

/-! # Applying bank fusion to the terminal chain of a physical pass -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Bank Circuit

variable {W : Type*} [DecidableEq W]

noncomputable def terminalBoundary (st : TerminalChain.Step W) : Boundary W :=
  ⟨Circuit.run [st.boundary], Circuit.run [Inverse.reversed st.boundary]⟩

noncomputable def terminalCut : List (TerminalChain.Step W) → ℕ → Boundary W
  | [], _ => ⟨id, id⟩
  | st :: _, 0 => terminalBoundary st
  | _ :: ss, j + 1 => terminalCut ss j

/-- Pull the turn through the last terminal boundary, so the middle two sign
banks have exactly the same polynomial. -/
def LastTurn (middle inner : Ket W → Ket W) : List (TerminalChain.Step W) → Prop
  | [] => ∀ ψ, middle ψ = inner ψ
  | [st] => ∀ ψ, Circuit.run [Inverse.reversed st.boundary]
      (middle (Circuit.run [st.boundary] ψ)) = inner ψ
  | _ :: next :: ss => LastTurn middle inner (next :: ss)

private theorem terminal_unfused (cut : ℕ → Boundary W) (j : ℕ)
    (ss : List (TerminalChain.Step W)) (middle : Ket W → Ket W)
    (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (hcuts : ∀ i, cut (j+i) = terminalCut ss i)
    (last : LastTurn middle (pauli mask weight) ss) (ψ : Ket W) :
    run (schedule cut mask weight false j (ss.map TerminalChain.Step.bank)) ψ =
      TerminalChain.executeUndo ss (middle (TerminalChain.execute ss ψ)) := by
  induction ss generalizing j ψ with
  | nil => exact (last ψ).symm
  | cons st ss ih =>
    cases ss with
    | nil =>
      change NativeBank.action st.bank (pauli mask weight (NativeBank.action st.bank ψ)) =
        NativeBank.action st.bank (Circuit.run [Inverse.reversed st.boundary]
          (middle (Circuit.run [st.boundary] (NativeBank.action st.bank ψ))))
      rw [last (NativeBank.action st.bank ψ)]
    | cons next ss =>
      have head : cut j = terminalBoundary st := by
        simpa only [Nat.add_zero, terminalCut] using hcuts 0
      have tail (i : ℕ) : cut (j+1+i) = terminalCut (next :: ss) i := by
        rw [show j+1+i = j+(i+1) by omega]
        exact hcuts (i+1)
      have smaller := ih (j+1) tail last
        (Circuit.run [st.boundary] (NativeBank.action st.bank ψ))
      simp only [List.map_cons, schedule, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [head]
      change NativeBank.action st.bank (Circuit.run [Inverse.reversed st.boundary] (run
        (schedule cut mask weight false (j+1) ((next::ss).map TerminalChain.Step.bank))
        (Circuit.run [st.boundary] (NativeBank.action st.bank ψ)))) = _
      rw [smaller]
      rfl

/-- The fused sequence is the exact forward-chain/turn/reverse-chain
operator, including the phases of the supplied Pauli. -/
theorem terminal_fused (ss : List (TerminalChain.Step W)) (middle : Ket W → Ket W)
    (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (last : LastTurn middle (pauli mask weight) ss) (ψ : Ket W) :
    run (schedule (terminalCut ss) mask weight true 0 (ss.map TerminalChain.Step.bank)) ψ =
      TerminalChain.executeUndo ss (middle (TerminalChain.execute ss ψ)) := by
  rw [fuse_exact]
  exact terminal_unfused (terminalCut ss) 0 ss middle mask weight (by simp) last ψ

/-- At most five sign-bank stages remain when the pass ends in at most
three terminal banks. -/
theorem terminal_count (ss : List (TerminalChain.Step W)) (mask : W → Bool)
    (weight : (W → Bool) → ℂ) (small : ss.length ≤ 3) :
    ((schedule (terminalCut ss) mask weight true 0 (ss.map TerminalChain.Step.bank)).filter
      Step.isBank).length ≤ 5 :=
  five_banks _ _ _ _ _ (by simpa only [List.length_map] using small)

variable [Fintype W]

/-- The fused sequence implements the same logical middle as the physical
terminal compiler and its clean-workspace inverse. -/
theorem terminal_fused_physical (ss : List (TerminalChain.Step W)) (middle : Program W)
    (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (last : LastTurn (Circuit.run middle) (pauli mask weight) ss) (ψ : Ket W) :
    Circuit.run (TerminalChain.compile ss ++ parallel middle [] ++ TerminalChain.uncompile ss)
        (cleanInput ψ) =
      cleanInput (run (schedule (terminalCut ss) mask weight true 0 (ss.map TerminalChain.Step.bank)) ψ) := by
  rw [run_append, run_append, TerminalChain.exact_action, logical_action,
    TerminalChain.uncompile_action, terminal_fused _ _ _ _ last]

end DepthReduction.Efficient.Turn
