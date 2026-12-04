module

public import DepthReduction.Exact.SubtractionBounds
public import DepthReduction.Exact.ReversibleWrites
public import DepthReduction.Exact.InPlaceIncrement

/-! # Clean in-place two-word modular subtraction -/

@[expose] public section

namespace DepthReduction.Exact.Subtraction

open Circuit FanoutExpansion SubtractionPreparation SubtractionWrite

set_option synthInstance.maxSize 512

def complement (x : Words k → Bool) : Words k → Bool :=
  Sum.elim (x ∘ Sum.inl) fun j => !x (.inr j)

theorem complement_encode (a b : BitVec k) :
    complement (encode a b) = encode a (~~~b) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j => simp [complement, encode, j.isLt]

def addition (x : Words k → Bool) : Words k → Bool :=
  complement (subtraction (complement x))

theorem addition_correct (a b : BitVec k) :
    addition (encode a b) = encode a (b + a) := by
  rw [addition, complement_encode, subtraction_correct, complement_encode, BitVec.not_sub_eq_not_add, BitVec.not_not]

private theorem encode_surj (x : Words k → Bool) : ∃ a b, encode a b = x := by
  obtain ⟨c, a, ha⟩ := ControlledIncrement.encode_surj (Sum.elim (fun _ => false) (x ∘ Sum.inl))
  obtain ⟨d, b, hb⟩ := ControlledIncrement.encode_surj (Sum.elim (fun _ => false) (x ∘ Sum.inr))
  refine ⟨a, b, ?_⟩
  funext j
  rcases j with j | j
  · exact congrFun ha (.inr j)
  · exact congrFun hb (.inr j)

theorem addition_left (x : Words k → Bool) (j : Fin k) :
    addition x (.inl j) = x (.inl j) := by
  obtain ⟨a,b,rfl⟩ := encode_surj x
  rw [addition_correct]
  rfl

theorem left_inverse (k : ℕ) : Function.LeftInverse (addition (k := k)) subtraction := by
  intro x
  obtain ⟨a, b, rfl⟩ := encode_surj x
  rw [subtraction_correct, addition_correct, BitVec.sub_add_cancel]

theorem right_inverse (k : ℕ) : Function.RightInverse (addition (k := k)) subtraction := by
  intro x
  obtain ⟨a, b, rfl⟩ := encode_surj x
  rw [addition_correct, subtraction_correct, BitVec.add_sub_cancel]

private def compProgram (k : ℕ) : Program (Words k) :=
  parallel ([] : Program (Fin k)) (NativePauli.program (fun _ => true) (fun _ => false))

private theorem comp_action (ψ : Ket (Words k)) : run (compProgram k) ψ = ψ ∘ complement := by
  have act (φ : Ket (Fin k)) :
      run (NativePauli.program (fun _ => true) (fun _ => false)) φ =
        φ ∘ fun x i => !x i := by
    rw [NativePauli.exact_action]
    funext x
    have shift : PauliRigidity.shift (fun _ => true) x = (fun i => !x i) := by
      funext i
      simp [PauliRigidity.shift]
    simp [PauliRigidity.pauli, PauliRigidity.weight, shift, Slots.phase]
  exact funext (ControlledIncrement.parallel_right_word _ _ act ψ)

private def srcMask (x : Words k ⊕ Words k → Bool) : Words k ⊕ Words k → Bool :=
  Sum.elim (complement (x ∘ Sum.inl)) (x ∘ Sum.inr)

private def outMask (x : Words k ⊕ Words k → Bool) : Words k ⊕ Words k → Bool :=
  Sum.elim (x ∘ Sum.inl) (complement (x ∘ Sum.inr))

private theorem unmask (x : Words k ⊕ Words k → Bool) :
    srcMask (outMask (CoherentWrite.move subtraction CoherentWrite.controls (srcMask x))) =
      CoherentWrite.move addition CoherentWrite.controls x := by
  funext j
  rcases j with (i | i) | (i | i)
  all_goals simp [srcMask, outMask, complement, CoherentWrite.move, CoherentWrite.controls,
    addition, Function.comp_def]

/-- The inverse XOR write uses the subtraction write with complements
on the minuend and one complement on the target's result word. -/
theorem inverse_write (k : ℕ) :
    ∃ p : Program ((Words k ⊕ Words k) ⊕ Work k),
      depth p ≤ writeDepth k + 90 ∧ OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) =
        cleanInput (ψ ∘ CoherentWrite.move addition CoherentWrite.controls) := by
  obtain ⟨p, dp, gp, ep⟩ := write_exact k
  let src := parallel (compProgram k) ([] : Program (Words k))
  let dst := parallel ([] : Program (Words k)) (compProgram k)
  let lift (c : Program (Words k ⊕ Words k)) := parallel c ([] : Program (Work k))
  have srcExact (ψ : Ket (Words k ⊕ Words k)) : run src ψ = ψ ∘ srcMask :=
    funext (ControlledIncrement.parallel_left_word _ _ comp_action ψ)
  have dstExact (ψ : Ket (Words k ⊕ Words k)) : run dst ψ = ψ ∘ outMask :=
    funext (ControlledIncrement.parallel_right_word _ _ comp_action ψ)
  have empty {W : Type} [DecidableEq W] : TreeGateSupport.BoundedThree ([] : Program W) :=
    by simp [TreeGateSupport.BoundedThree]
  have bound : TreeGateSupport.BoundedThree (compProgram k) :=
    TreeGateSupport.bounded_parallel _ _ empty (ControlledIncrement.pauli_support _ _)
  obtain ⟨s, ds, _, gs, es⟩ := expand_program (lift src) 3
    (TreeGateSupport.bounded_parallel _ _ (TreeGateSupport.bounded_parallel _ _ bound empty) empty)
  obtain ⟨t, dt, _, gt, et⟩ := expand_program (lift dst) 3
    (TreeGateSupport.bounded_parallel _ _ (TreeGateSupport.bounded_parallel _ _ empty bound) empty)
  refine ⟨s ++ t ++ p ++ s, ?_,
    ordinary_append (ordinary_append (ordinary_append gs gt) gp) gs, fun ψ => ?_⟩
  · rw [show depth (lift src) * (2 * Nat.clog 2 3 + 1) = 30 from rfl] at ds
    rw [show depth (lift dst) * (2 * Nat.clog 2 3 + 1) = 30 from rfl] at dt
    have dh := depthBudget_le k
    simp only [depth, List.length_append] at ds dt dp ⊢
    omega
  · simp only [run_append, es, et, lift, logical_action, srcExact, dstExact, ep]
    apply congrArg cleanInput
    funext x
    simp only [Function.comp_apply, unmask]

/-- A clean subtraction write gives the corresponding addition write
by complementing the second word and the target's result word. -/
theorem addition_write_of {R : Type} [DecidableEq R] [Fintype R]
    (p : Program ((Words k ⊕ Words k) ⊕ R))
    (h : ∀ ψ, run p (cleanInput ψ) =
      cleanInput (ψ ∘ CoherentWrite.move subtraction CoherentWrite.controls)) :
    ∃ q : Program ((Words k ⊕ Words k) ⊕ R),
      depth q = depth p + 18 ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ CoherentWrite.move addition CoherentWrite.controls) := by
  let src := parallel (compProgram k) ([] : Program (Words k))
  let dst := parallel ([] : Program (Words k)) (compProgram k)
  let lift (c : Program (Words k ⊕ Words k)) := parallel c ([] : Program R)
  have srcExact (ψ : Ket (Words k ⊕ Words k)) : run src ψ = ψ ∘ srcMask :=
    funext (ControlledIncrement.parallel_left_word _ _ comp_action ψ)
  have dstExact (ψ : Ket (Words k ⊕ Words k)) : run dst ψ = ψ ∘ outMask :=
    funext (ControlledIncrement.parallel_right_word _ _ comp_action ψ)
  refine ⟨lift src ++ lift dst ++ p ++ lift src,?_,fun ψ => ?_⟩
  · have hs : depth (lift src) = 6 := rfl
    have ht : depth (lift dst) = 6 := rfl
    simp only [depth,List.length_append] at hs ht ⊢
    omega
  · simp only [run_append,lift,logical_action,srcExact,dstExact,h]
    apply congrArg cleanInput
    funext x
    simp only [Function.comp_apply,unmask]

abbrev InPlaceWork (k : ℕ) := Words k ⊕ (Work k ⊕ Work k)

def widthBudget (k : ℕ) := 4 * k + 2 * scratchWidth k

theorem width_bound (k : ℕ) : Fintype.card (Words k ⊕ InPlaceWork k) ≤ widthBudget k := by
  have h := work_bound k
  change Fintype.card (Flags k ⊕ (FlagsScratch k ⊕ ResultScratch k)) ≤ _ at h
  simp only [InPlaceWork, Fintype.card_sum, Work, Scratch, Words, Flags, Fintype.card_fin,
    Fintype.card_unit] at h ⊢
  unfold widthBudget
  omega

def depthBound (k : ℕ) := 2 * writeDepth k + 105

/-- Exact two-word subtraction in place, with arbitrary input amplitudes
and zero final workspace. Amplitudes are read using the inverse addition. -/
theorem inplace (k : ℕ) :
    ∃ p : Program (Words k ⊕ InPlaceWork k),
      depth p ≤ depthBound k ∧ OrdinaryProgram p ∧
      ∀ ψ : Ket (Words k), run p (cleanInput ψ) = cleanInput (ψ ∘ addition) := by
  obtain ⟨p, dp, gp, ep⟩ := write_exact k
  obtain ⟨q, dq, gq, eq⟩ := inverse_write k
  obtain ⟨s, ds, _, gs, es⟩ :=
    expand_program (Reversible.swapRegisters (A := Words k)) 3 ControlledIncrement.swap_support
  have sw : ∀ ψ, run s ψ = ψ ∘ Reversible.swapWord :=
    fun ψ => (es ψ).trans (funext (Reversible.swap_action ψ))
  refine ⟨ReversibleWrites.ofWrites p q s, ?_, ?_, fun ψ =>
    ReversibleWrites.ofWrites_exact p q s _ _ (left_inverse k) (right_inverse k) ep eq sw ψ⟩
  · rw [show depth (Reversible.swapRegisters (A := Words k)) *
          (2 * Nat.clog 2 3 + 1) = 15 from rfl] at ds
    have hw := depthBudget_le k
    unfold ReversibleWrites.ofWrites
    simp only [depth, List.length_map]
    change depth (onSharedData _ _) ≤ _
    rw [onSharedData_depth]
    have pad := parallel_depth s ([] : Program (Work k))
    simp only [depth, List.length_nil, max_zero, List.length_append, depthBound] at *
    omega
  · have nilOrd {X : Type} [DecidableEq X] : OrdinaryProgram ([] : Program X) := by simp [OrdinaryProgram]
    have appendOrd {S T X : Type} [DecidableEq S] [DecidableEq T] [DecidableEq X]
        {v : Program (X ⊕ S)} (hv : OrdinaryProgram v) : OrdinaryProgram (appendWork (B := T) v) :=
      ordinary_rename _ (ordinary_parallel _ _ hv nilOrd)
    apply ordinary_rename
    exact ordinary_append (appendOrd (ordinary_append gp (ordinary_parallel _ _ gs nilOrd)))
      (ordinary_rename _ (appendOrd gq))

open Manuscript.Assembly in
/-- Constant-depth exact subtraction with the manuscript's common global phase. -/
theorem inplace_constant_depth (k : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Words k ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ addition) ∧ depth p ≤ Manuscript.depthBound ∧
      Fintype.card (Words k ⊕ a.Wire) ≤ ordinaryPolynomial (widthBudget k) (depthBound k) *
        2 ^ (ordinaryExponent * (depthBound k + 1)^2) := by
  obtain ⟨p, dp, gp, ep⟩ := inplace k
  let a : Paper.Composition.Register := ⟨InPlaceWork k, inferInstance, inferInstance⟩
  exact CleanCompression.compress a p _ _ _ (width_bound k) dp gp ep

end DepthReduction.Exact.Subtraction
