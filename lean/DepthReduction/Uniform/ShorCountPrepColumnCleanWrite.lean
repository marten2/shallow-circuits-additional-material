module

public import DepthReduction.Uniform.ShorCountPrepColumn
public import DepthReduction.Uniform.ShorResidueSite
public import DepthReduction.Exact.ThresholdEval
public import DepthReduction.Uniform.InversePaddedNative

/-! # Exact dirty-target write from a fresh-result count preparation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit NativeBank
open Exact.PlacedReversibleRows
open Exact.ThresholdLayer (writeMove)
open ShorResidueSource (residueScatter_basis)

section

variable {I O R : Type} [Fintype I] [Fintype O] [Fintype R]
variable [DecidableEq I] [DecidableEq O] [DecidableEq R]

abbrev CountFrame (I O R : Type) := ((I ⊕ O) ⊕ R) ⊕ O
abbrev CountWork (O R : Type) := O ⊕ R

/-- Move the fresh result and its ancillas behind the dirty-target
logical register. No wire in the prepared result is identified with the
user's output. -/
def countChart (I O R : Type) : (I ⊕ O) ⊕ CountWork O R ≃ CountFrame I O R where
  toFun
    | .inl (.inl j) => .inl (.inl (.inl j))
    | .inl (.inr j) => .inr j
    | .inr (.inl j) => .inl (.inl (.inr j))
    | .inr (.inr j) => .inl (.inr j)
  invFun
    | .inl (.inl (.inl j)) => .inl (.inl j)
    | .inr j => .inl (.inr j)
    | .inl (.inl (.inr j)) => .inr (.inl j)
    | .inl (.inr j) => .inr (.inr j)
  left_inv := by rintro ((j|j)|(j|j)) <;> rfl
  right_inv := by rintro (((j|j)|j)|j) <;> rfl

def countCopyOrigin (I O R : Type) (j : O) : Option ((I ⊕ O) ⊕ R) :=
  some (.inl (.inr j))

/-- The extra output is an untouched spectator of the count computation
and its exact physical inverse. -/
noncomputable def countSandwich (p : Program ((I ⊕ O) ⊕ R)) : Program (CountFrame I O R) :=
  let q := parallel p ([] : Program O)
  q ++ [Scatter.layer (countCopyOrigin I O R)] ++ InversePaddedNative.program q

noncomputable def exactCountWrite (p : Program ((I ⊕ O) ⊕ R)) : Program ((I ⊕ O) ⊕ CountWork O R) :=
  (countSandwich p).map (Layer.rename (countChart I O R).symm.toEmbedding)

theorem exactCountWrite_depth (p : Program ((I ⊕ O) ⊕ R)) :
    depth (exactCountWrite p) = 5*depth p+1 := by
  let q := parallel p ([] : Program O)
  have dq : depth q = depth p := by
    change depth (parallel p ([] : Program O)) = _
    rw [parallel_depth,show depth ([] : Program O) = 0 from rfl,max_zero]
  have front : depth (countSandwich p) = depth q+1 + depth (InversePaddedNative.program q) := by
    simp [q,countSandwich,depth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have len : depth (exactCountWrite p) = depth (countSandwich p) := List.length_map ..
  rw [len,front,InversePaddedNative.program_depth,dq]
  omega

def countWord (x : I → Bool) (out : O → Bool) : (I ⊕ O) ⊕ R → Bool :=
  zeroExtend (Sum.elim x out)

/-- A preparation need only compute into a fresh output and may have a
phase that depends on the input word. The middle scatter works on
dirty targets. The exact inverse cancels that phase. -/
theorem countSandwich_basis (p : Program ((I ⊕ O) ⊕ R))
    (f : (I → Bool) → O → Bool) (z : (I → Bool) → ℂ)
    (fresh : ∀ x, run p (basis (countWord (R := R) x (fun _ => false))) =
      z x • basis (countWord x (f x))) (x : I → Bool) (dirty : O → Bool) :
    run (countSandwich p) (basis (Sum.elim (countWord x (fun _ => false)) dirty)) =
      basis (Sum.elim (countWord x (fun _ => false)) (fun j => xor (dirty j) (f x j))) := by
  let q := parallel p ([] : Program O)
  let origin := countCopyOrigin I O R
  let out := fun j => xor (dirty j) (f x j)
  have forward (y : O → Bool) :
      run q (basis (Sum.elim (countWord x (fun _ => false)) y)) =
        z x • basis (Sum.elim (countWord x (f x)) y) := by
    dsimp only [q]
    rw [tensor_basis,parallel_run,fresh,run_nil,tensor_basis]
    funext j
    simp [tensor,mul_assoc]
  have copy :
      Scatter.copyWord origin (Sum.elim (countWord x (f x)) dirty) =
        Sum.elim (countWord x (f x)) out := by
    funext j
    rcases j with j|j
    · rfl
    · rfl
  change run (q ++ [Scatter.layer origin] ++ InversePaddedNative.program q) _ = _
  rw [run_append,run_append,forward,Manuscript.run_smul,residueScatter_basis,copy,
    ← forward out,InversePaddedNative.program_cancel]

/-- The fresh-result hypothesis extends to entangled logical inputs and
dirty targets, with phase one and every temporary wire reset. -/
theorem exactCountWrite_clean (p : Program ((I ⊕ O) ⊕ R))
    (f : (I → Bool) → O → Bool) (z : (I → Bool) → ℂ)
    (fresh : ∀ x, run p (basis (countWord (R := R) x (fun _ => false))) =
      z x • basis (countWord x (f x))) (ψ : Ket (I ⊕ O)) :
    run (exactCountWrite p) (cleanInput ψ) = cleanInput (ψ ∘ writeMove f) := by
  let e := countChart I O R
  have inv : Function.Involutive (writeMove f) := by
    intro x
    funext j
    rcases j with j|j <;> simp [writeMove,Function.comp_def]
  let w : Equiv.Perm (I ⊕ O → Bool) := ⟨writeMove f,writeMove f,inv,inv⟩
  have frame (x : I ⊕ O → Bool) :
      relabel e (cleanInput (A := CountWork O R) (basis x)) =
        basis (Sum.elim (countWord (x ∘ Sum.inl) (fun _ => false)) (x ∘ Sum.inr)) := by
    rw [clean_basis,Exact.VasconcelosWideCircuit.relabel_basis]
    congr 1
    funext j
    rcases j with (((j|j)|j)|j) <;> rfl
  have forget (φ : Ket ((I ⊕ O) ⊕ CountWork O R)) :
      relabel e.symm (relabel e φ) = φ := by
    funext x
    simp [relabel,Function.comp_def]
  refine of_basis (exactCountWrite p) w (fun x => ?_) ψ
  rw [exactCountWrite,← forget (cleanInput (basis x)),rename_run,frame,
    countSandwich_basis p f z fresh]
  have out := frame (w x)
  change relabel e (cleanInput (basis (w x))) =
    basis (Sum.elim (countWord (x ∘ Sum.inl) (fun _ => false))
      (fun j => xor ((x ∘ Sum.inr) j) (f (x ∘ Sum.inl) j))) at out
  rw [← out,forget]

end

/-- The temporary clean result costs one additional copy of the binary
output word. The count generator's own scratch is reused in reverse. -/
theorem radix_fresh_count_width (b : ℕ) (R : Type) [Fintype R] :
    Fintype.card (Wires b (CountWork (Out b) R)) ≤
      2*(2^b+1)^2 + (2*b+Fintype.card R) := by
  have room := width_program_le b (CountWork (Out b) R)
  simpa only [CountWork,Out,Exact.RadixColumn.Out,Fintype.card_sum,Fintype.card_fin] using room

/-- The radix column uses the full set of copied unary inputs, but its
alternative producer only needs to prepare the binary result on fresh
wires up to input-dependent phases. The returned program operates on arbitrary
logical inputs and preserves every copy and private scratch wire. -/
theorem radix_exact_from_fresh_count {b : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : Program ((Copies b ⊕ Out b) ⊕ R)) (z : (Copies b → Bool) → ℂ)
    (fresh : ∀ x : Copies b → Bool,
      run p (basis (countWord (R := R) x (fun _ => false))) =
      z x • basis (countWord x (fun i : Out b => (Exact.WeightProbe.weight x).testBit i.val))) :
    let q := program (exactCountWrite p)
    depth q = 5*depth p+3 ∧
    ∀ ψ, run q (encoded false (relabel (logicalChart b) ψ)) =
      encoded false (relabel (logicalChart b) (Exact.RadixColumn.result ψ)) := by
  refine ⟨?_,fun ψ => ?_⟩
  · rw [depth_program,exactCountWrite_depth]
  · exact program_radix_result _ (fun φ => exactCountWrite_clean p _ z fresh φ) ψ

end DepthReduction.Uniform.ShorCountPrepColumn
