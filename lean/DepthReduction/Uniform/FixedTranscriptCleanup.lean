module

public import DepthReduction.Uniform.InversePaddedNative
public import DepthReduction.Exact.SuppliedFamilies

/-! # Exact cleanup of an input-independent transcript with a spare register

A clean spare register is stamped with the forward action on zero. The
same emitted native inverse then maps that state and the retained
transcript to zero. No operation on the live output is needed.
-/

@[expose] public section

namespace DepthReduction.Uniform.FixedTranscriptCleanup

open Circuit Exact.ParallelKetFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L R : Type} [DecidableEq L] [DecidableEq R]

def registerOrder (L R : Type) : ((L ⊕ R) ⊕ L) ≃ L ⊕ (L ⊕ R) :=
  (Equiv.sumAssoc L R L).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

omit [DecidableEq L] [DecidableEq R] in
private theorem registerOrder_tensor (ψ : Ket L) (η : Ket R) (χ : Ket L) :
    relabel (registerOrder L R) (tensor (tensor ψ η) χ) = tensor ψ (tensor χ η) := by
  funext x
  change (ψ (x ∘ Sum.inl) * η (x ∘ Sum.inr ∘ Sum.inr)) * χ (x ∘ Sum.inr ∘ Sum.inl) =
    ψ (x ∘ Sum.inl) * (χ (x ∘ Sum.inr ∘ Sum.inl) * η (x ∘ Sum.inr ∘ Sum.inr))
  rw [mul_assoc,mul_comm (η _)]

/-- The extra logical copy receives the zero-output stamp. The physical
inverse touches that copy and the retained workspace only. -/
def withStamp (q : Program (L ⊕ R)) (stamp : Program L) : Program (L ⊕ (L ⊕ R)) :=
  (parallel q ([] : Program L)).map (Layer.rename (registerOrder L R).toEmbedding) ++
    parallel ([] : Program L) (parallel stamp ([] : Program R)) ++
    parallel ([] : Program L) (InversePaddedNative.program q)

theorem withStamp_depth (q : Program (L ⊕ R)) (stamp : Program L) :
    depth (withStamp q stamp) = 5*depth q + depth stamp := by
  have front : depth ((parallel q ([] : Program L)).map (Layer.rename (registerOrder L R).toEmbedding)) = depth q := by
    simp only [depth,List.length_map]
    change depth (parallel q ([] : Program L)) = depth q
    rw [parallel_depth]
    exact Nat.max_zero _
  have middle : depth (parallel ([] : Program L) (parallel stamp ([] : Program R))) = depth stamp := by
    rw [parallel_depth,parallel_depth]
    exact (Nat.zero_max _).trans (Nat.max_zero _)
  have back : depth (parallel ([] : Program L) (InversePaddedNative.program q)) = 4*depth q := by
    rw [parallel_depth]
    exact (Nat.zero_max _).trans (InversePaddedNative.program_depth q)
  change depth (withStamp q stamp) = _
  simp only [withStamp,depth,List.length_append] at front middle back ⊢
  omega

omit [DecidableEq L] [DecidableEq R] in
theorem withStamp_width [Fintype L] [Fintype R] : Fintype.card (L ⊕ (L ⊕ R)) =
    2*Fintype.card L + Fintype.card R := by
  simp only [Fintype.card_sum]
  omega

/-- Phase-one cleanup from a single common transcript on arbitrary
logical inputs. The stamp is required only on the all-zero basis ket. -/
theorem withStamp_clean [Fintype L] [Fintype R] (q : Program (L ⊕ R)) (stamp : Program L)
    (U : Ket L → Ket L) (η : Ket R)
    (action : ∀ ψ, run q (cleanInput ψ) = tensor (U ψ) η)
    (stampExact : run stamp (NativeBank.basis fun _ => false) = U (NativeBank.basis fun _ => false))
    (ψ : Ket L) : run (withStamp q stamp) (cleanInput ψ) = cleanInput (U ψ) := by
  let zeroL := NativeBank.basis (fun _ : L => false)
  let zeroR := NativeBank.basis (fun _ : R => false)
  let e := registerOrder L R
  have input (φ : Ket L) : relabel e (tensor (cleanInput φ) zeroL) = cleanInput φ := by
    rw [clean_tensor,registerOrder_tensor]
    change tensor φ (tensor zeroL zeroR) = _
    rw [tensor_zero_basis,← clean_tensor]
  have cancel : run (InversePaddedNative.program q) (tensor (U zeroL) η) = cleanInput zeroL := by
    rw [← action zeroL,InversePaddedNative.program_cancel]
  unfold withStamp
  simp only [run_append]
  rw [← input ψ,rename_run,parallel_run,run_nil,action,registerOrder_tensor]
  simp only [parallel_run,run_nil]
  have stampZero : run stamp zeroL = U zeroL := stampExact
  rw [stampZero,cancel,clean_tensor,tensor_zero_basis,← clean_tensor]

/-- A single target flip uses the four native clocks H, S, S, H. -/
def flipStamp (q : L) : Program L := serial (xGate q)

theorem flipStamp_depth (q : L) : depth (flipStamp q) = 4 := rfl

theorem flipStamp_zero (q : L) : run (flipStamp q) (NativeBank.basis fun _ => false) =
    NativeBank.basis (fun i => decide (i = q)) := by
  rw [flipStamp,run_serial]
  funext y
  rw [xGate_act]
  have flip : Function.update y q (!y q) = (fun _ => false) ↔ y = fun i => decide (i = q) := by
    constructor
    · intro h
      funext i
      by_cases eq : i = q
      · subst i
        have bit := congrFun h q
        rw [Function.update_self] at bit
        cases seen : y q <;> simp_all
      · have bit := congrFun h i
        rw [Function.update_of_ne eq] at bit
        simp [eq,bit]
    · intro h
      rw [h]
      funext i
      by_cases eq : i = q
      · subst i; simp
      · simp [eq,Function.update_of_ne]
  unfold NativeBank.basis
  by_cases yes : Function.update y q (!y q) = (fun _ => false)
  · rw [ite_eq_left yes,ite_eq_left (flip.mp yes)]
  · rw [ite_eq_right yes,ite_eq_right ((not_congr flip).mp yes)]

/-- Specialize to a computation whose zero input flips one target, as in
a zero-test XOR. This only uses a supplied exact common transcript. -/
theorem withFlipStamp_clean [Fintype L] [Fintype R] (q : Program (L ⊕ R)) (target : L)
    (U : Ket L → Ket L) (η : Ket R)
    (action : ∀ ψ, run q (cleanInput ψ) = tensor (U ψ) η)
    (zeroAction : U (NativeBank.basis fun _ => false) = NativeBank.basis (fun i => decide (i = target))) :
    depth (withStamp q (flipStamp target)) = 5*depth q+4 ∧
      ∀ ψ, run (withStamp q (flipStamp target)) (cleanInput ψ) = cleanInput (U ψ) := by
  refine ⟨?_,withStamp_clean q (flipStamp target) U η action ((flipStamp_zero target).trans zeroAction.symm)⟩
  rw [withStamp_depth,flipStamp_depth]

end
end DepthReduction.Uniform.FixedTranscriptCleanup
