module

public import DepthReduction.Manuscript.ClassicalConsequences
public import DepthReduction.Exact.ThresholdEval

/-! # Sliced fan-in-two Boolean circuits -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Assembly
open Exact.ThresholdLayer (writeMove compose_write_phased)

noncomputable section

/-- One Boolean clock on the padded classical wire bank. A gate may
reuse an input twice, or ignore either input. -/
structure BinaryLayer (I : Type) where
  left : I → I
  right : I → I
  table : I → Bool → Bool → Bool

def BinaryLayer.apply {I : Type} (l : BinaryLayer I) (x : I → Bool) : I → Bool :=
  fun i => l.table i (x (l.left i)) (x (l.right i))

/-- The layer list runs from latest to earliest, as for a formula. -/
def evaluate {I : Type} : List (BinaryLayer I) → (I → Bool) → I → Bool
  | [] => id
  | l :: ls => l.apply ∘ evaluate ls

theorem evaluate_append {I : Type} (ls ms : List (BinaryLayer I)) :
    evaluate (ls ++ ms) = evaluate ls ∘ evaluate ms := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.cons_append,evaluate,ih,Function.comp_assoc]

def unroll {I : Type} : (ls : List (BinaryLayer I)) → I → Tree I ls.length
  | [], i => .leaf i
  | l :: ls, i => .branch (l.table i) (unroll ls (l.left i)) (unroll ls (l.right i))

theorem unroll_exact {I O : Type} (ls : List (BinaryLayer I)) (output : O → I) (x : I → Bool) :
    evalTrees (unroll ls ∘ output) x = evaluate ls x ∘ output := by
  have one (i : I) : value (unroll ls i) (x ∘ labels (unroll ls i)) = evaluate ls x i := by
    induction ls generalizing i with
    | nil => rfl
    | cons l ls ih =>
      change l.table i (value (unroll ls (l.left i)) (x ∘ labels (unroll ls (l.left i))))
        (value (unroll ls (l.right i)) (x ∘ labels (unroll ls (l.right i)))) = _
      rw [ih,ih]
      rfl
  exact funext fun o => one (output o)

def networkOutput {I O : Type} (ls : List (BinaryLayer I)) (output : O → I) (x : I → Bool) :
    O → Bool := evaluate ls x ∘ output

/-- An empty network just XORs the selected input wires into the targets. -/
private theorem direct_readout {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (o : O → I) :
    ∃ (R : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ R.Wire)),
      Clean p (· ∘ writeMove (networkOutput [] o)) ∧ depth p = 1 ∧ Fintype.card R.Wire = 0 := by
  let R : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
  let copy := [Scatter.layer (some ∘ o)]
  let p := parallel copy ([] : Program Empty)
  refine ⟨R,p,⟨1,by simp,fun ψ => ?_⟩,rfl,rfl⟩
  rw [logical_action,run_singleton,one_smul]
  exact congrArg cleanInput (funext (Scatter.layer_act _ _))

/-- Classical part (i) with explicit slice size and count. The middle
register costs one padded classical bank per slice. The copy-only base
case permits the exact depth bound from the manuscript. -/
theorem nc_oracle_sliced {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ls : List (BinaryLayer I)) (output : O → I) (b r : ℕ) (fits : ls.length ≤ r*b) :
    let M := ordinaryPolynomial (Fintype.card I*(2*2^b)) (215*b+5) *
          2^(ordinaryExponent*(215*b+6)^2)
    ∃ (a : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ a.Wire)),
      Clean p (· ∘ writeMove (networkOutput ls output)) ∧ depth p ≤ 2*r*(depthBound+2)+1 ∧
      Fintype.card a.Wire ≤ r*M := by
  intro M
  induction r generalizing ls with
  | zero =>
    have e : ls = [] := List.length_eq_zero_iff.mp (by simpa using fits)
    subst ls
    obtain ⟨a,p,h,d,w⟩ := direct_readout output
    exact ⟨a,p,h,by simp [d],by simp [w]⟩
  | succ r ih =>
    let late := ls.take (ls.length-b)
    let early := ls.drop (ls.length-b)
    have h₁ : early.length ≤ b := by simp only [early,List.length_drop]; omega
    have h₂ : late.length ≤ r*b := by
      rw [Nat.succ_mul] at fits
      simp only [late,List.length_take]
      omega
    obtain ⟨A,p,⟨z,hz,ep⟩,dp,wp⟩ := compiled_slice (unroll early) b h₁
    obtain ⟨B,q,⟨t,ht,eq⟩,dq,wq⟩ := ih late h₂
    have eval : evalTrees (unroll early) = evaluate early := by
      funext x
      exact unroll_exact early id x
    have ephase (ψ : Ket (I ⊕ I)) :
        run p (cleanInput ψ) = z • cleanInput (ψ ∘ writeMove (evaluate early)) := by
      rw [ep,eval]
      rfl
    obtain ⟨a,c,dc,wc,ec⟩ := compose_write_phased A B p q
      (evaluate early) (networkOutput late output) z t ephase eq
    have whole : networkOutput late output ∘ evaluate early = networkOutput ls output := by
      have e : late++early = ls := List.take_append_drop _ _
      funext x
      unfold networkOutput
      rw [← e,evaluate_append]
      rfl
    refine ⟨a,c,⟨z*t*z,by simp [hz,ht],fun ψ => by rw [ec,whole]⟩,?_,?_⟩
    · rw [dc]
      have h := Nat.add_le_add (Nat.mul_le_mul_left 2 dp) dq
      refine h.trans_eq ?_
      ring
    · rw [wc]
      have w : Fintype.card I + Fintype.card A.Wire ≤ M := by
        simp only [Fintype.card_sum] at wp
        dsimp only [M]
        omega
      exact (Nat.add_le_add w wq).trans_eq (by rw [Nat.succ_mul,Nat.add_comm])

end

end DepthReduction.Manuscript.Classical
