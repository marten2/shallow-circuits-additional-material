module

public import DepthReduction.Uniform.ShorCountTree
public import DepthReduction.CircuitInverseCompact

/-! # Copy the one-hot count and reverse the balanced evaluator -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank Exact.WeightFlagDecoder

noncomputable instance assignmentFinite : (d : ℕ) → Fintype (Assignment d)
  | 0 => inferInstanceAs (Fintype Bool)
  | d+1 => letI := assignmentFinite d
    inferInstanceAs (Fintype (Assignment d × Assignment d))

abbrev Output (d : ℕ) := Fin (size d+1)
abbrev Ports (d : ℕ) := Wires d ⊕ Output d

def rootOrigin (d : ℕ) (j : Output d) : Option (Wires d) := some (.inl j)

noncomputable def countWrite (d : ℕ) : Program (Ports d) :=
  let p := parallel (program d) ([] : Program (Output d))
  p ++ [Scatter.layer (rootOrigin d)] ++ Inverse.compact p

private theorem scatter_basis {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (src : B → Option A) (x : A ⊕ B → Bool) :
    run [Scatter.layer src] (basis x) = basis (Scatter.copyWord src x) := by
  funext y
  have test : Scatter.copyWord src y = x ↔ y = Scatter.copyWord src x :=
    ⟨fun e => by rw [← e,Scatter.copy_twice],fun e => by rw [e,Scatter.copy_twice]⟩
  rw [run_singleton,Scatter.layer_act]
  unfold basis
  split
  · rename_i e
    rw [ite_eq_left (test.mp e)]
  · rename_i e
    rw [ite_eq_right (mt test.mpr e)]

theorem countWrite_basis (d : ℕ) (x : Assignment d) (t : Output d → Bool) :
    run (countWrite d) (basis (Sum.elim (startWord d x) t)) =
      basis (Sum.elim (startWord d x) (fun j => xor (t j) (oneHot (count d x) j))) := by
  let p := parallel (program d) ([] : Program (Output d))
  let out := fun j => xor (t j) (oneHot (count d x) j)
  have forward (v : Output d → Bool) : run p (basis (Sum.elim (startWord d x) v)) =
      basis (Sum.elim (readyWord d x) v) := by
    dsimp only [p]
    rw [tensor_basis,parallel_run,program_basis,run_nil,tensor_basis]
  have copy : Scatter.copyWord (rootOrigin d) (Sum.elim (readyWord d x) t) =
      Sum.elim (readyWord d x) out := by
    funext j
    rcases j with j|j
    · rfl
    · change xor (t j) (readyWord d x (.inl j)) = out j
      rw [readyWord_root]
  change run (p ++ [Scatter.layer (rootOrigin d)] ++ Inverse.compact p) _ = _
  rw [run_append,run_append,forward,scatter_basis,copy,← forward out,Inverse.compact_cancel]

/-- Encode the actual data and dirty output with zero tree work. During
evaluation the state may be entangled among all participating wires. -/
noncomputable def inputKet (d : ℕ) (ψ : Assignment d × (Output d → Bool) → ℂ) :
    Ket (Ports d) :=
  ∑ x : Assignment d × (Output d → Bool), ψ x • basis (Sum.elim (startWord d x.1) x.2)

theorem countWrite_action (d : ℕ) (ψ : Assignment d × (Output d → Bool) → ℂ) :
    run (countWrite d) (inputKet d ψ) =
      ∑ x : Assignment d × (Output d → Bool), ψ x • basis
        (Sum.elim (startWord d x.1) (fun j => xor (x.2 j) (oneHot (count d x.1) j))) := by
  simp only [inputKet,← linearRun_apply,map_sum,map_smul]
  simp only [linearRun_apply,countWrite_basis]

theorem countWrite_depth (d : ℕ) : depth (countWrite d) ≤ 36+65*d := by
  let p := parallel (program d) ([] : Program (Output d))
  have original : depth p ≤ 7+13*d := by
    dsimp only [p]
    rw [parallel_depth,show depth ([] : Program (Output d)) = 0 from rfl,max_zero]
    exact program_depth d
  have inv := Inverse.compact_depth_le p
  change depth (p ++ [Scatter.layer (rootOrigin d)] ++ Inverse.compact p) ≤ _
  have steps : depth (p ++ [Scatter.layer (rootOrigin d)] ++ Inverse.compact p) =
      depth p + 1 + depth (Inverse.compact p) := by
    simp [depth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [steps]
  omega

end DepthReduction.Uniform.ShorCountTree
