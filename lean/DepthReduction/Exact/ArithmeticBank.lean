module

public import DepthReduction.Exact.ThresholdLayer
public import DepthReduction.Exact.SubtractionWrite

/-! # Constant-depth polynomial XOR writes using parallel threshold gates -/

@[expose] public section

namespace DepthReduction.Exact.ArithmeticBank

open Circuit NativeBank BigOperators

noncomputable section

variable {W A B : Type} [DecidableEq W] [Fintype W]
  [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

/-- The list of terms of a Boolean polynomial is an AND layer on
occurrences of its inputs. -/
def termLayer (p : Bank.Poly W) : ThresholdLayer.Layer W (Fin p.length) where
  arity i := (p.get i).length
  source i := (p.get i).get
  cutoff i := (p.get i).length
  negate _ := false

private theorem all_get {T : Type} (ls : List T) (x : T → Bool) :
    ls.all x = true ↔ ∀ i : Fin ls.length, x (ls.get i) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  · intro h a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    rw [← hi]
    exact h i

private theorem term_value (p : Bank.Poly W) (x : W → Bool) (i : Fin p.length) :
    (termLayer p).value x i = (p.get i).all x := by
  change xor false (decide ((p.get i).length ≤ WeightProbe.weight (x ∘ (p.get i).get))) = _
  rw [Bool.false_xor]
  have h : (p.get i).length ≤ WeightProbe.weight (x ∘ (p.get i).get) ↔
      (p.get i).all x = true := by
    exact ⟨fun h => (all_get _ _).mpr ((weight_full_iff _).mp
      (le_antisymm (WeightProbe.weight_le _) h)),
      fun h => ((weight_full_iff _).mpr ((all_get _ _).mp h)).ge⟩
  cases h' : (p.get i).all x <;> simp_all

private theorem phase_terms (p : Bank.Poly W) (x : W → Bool) :
    (∏ i : Fin p.length, Slots.phase ((p.get i).all x)) = Slots.phase (Bank.eval p x) := by
  induction p with
  | nil => simp [Bank.eval,Slots.phase]
  | cons t p ih =>
    change (∏ i : Fin (p.length+1), Slots.phase (((t::p).get i).all x)) = _
    rw [Fin.prod_univ_succ]
    change Slots.phase (t.all x) * (∏ i : Fin p.length, Slots.phase ((p.get i).all x)) =
      Slots.phase (xor (t.all x) (Bank.eval p x))
    rw [ih]
    cases t.all x <;> cases Bank.eval p x <;> norm_num [Slots.phase]

private def phaseTerms (p : Bank.Poly W) : Program (W ⊕ Fin p.length) :=
  parallel ([] : Program W) (NativePauli.program (fun _ => false) (fun _ => true))

private theorem phaseTerms_action (p : Bank.Poly W) (ψ : Ket (W ⊕ Fin p.length)) :
    run (phaseTerms p) ψ = fun x => (∏ i : Fin p.length, Slots.phase (x (.inr i))) * ψ x := by
  apply funext
  intro x
  have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  have h := congrFun (Spectator.parallel_right_slice
    (NativePauli.program (fun _ : Fin p.length => false) (fun _ => true)) ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)
  change run (phaseTerms p) ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) = _ at h
  rw [he,NativePauli.exact_action] at h
  have noShift : PauliRigidity.shift (fun _ : Fin p.length => false) (x ∘ Sum.inr) = x ∘ Sum.inr := by
    funext j
    simp [PauliRigidity.shift]
  simpa [PauliRigidity.pauli,PauliRigidity.weight,Spectator.rightSlice,noShift,he] using h

/-- Compute all monomials, apply Z to the computed bits, and erase
them with the same exact threshold layer. -/
theorem phase_bank :
    ∃ C E, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : Bank.Poly W) (d : ℕ), Bank.degreeLE p d →
      ∃ (R : Paper.Composition.Register) (q : Program (W ⊕ R.Wire)),
        depth q ≤ 70*Manuscript.depthBound+244 ∧
        Fintype.card (W ⊕ R.Wire) ≤ Fintype.card W+p.length*(C*(d+5)^E) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (NativeBank.action p ψ) := by
  obtain ⟨C,E,H⟩ := ThresholdLayer.parallel_threshold
  refine ⟨C,E,fun {W} _ _ p d hd => ?_⟩
  obtain ⟨R,q,dq,wq,eq⟩ := H (termLayer p) d (fun i => hd _ (List.get_mem _ _))
  let r := parallel (phaseTerms p) ([] : Program R.Wire)
  let e := Equiv.sumAssoc W (Fin p.length) R.Wire
  let Out : Paper.Composition.Register := ⟨Fin p.length ⊕ R.Wire,inferInstance,inferInstance⟩
  refine ⟨Out,(q ++ r ++ q).map (Layer.rename e.toEmbedding),?_,?_,fun ψ => ?_⟩
  · have dr : depth r = 6 := rfl
    simp only [depth,List.length_map,List.length_append] at dr dq ⊢
    omega
  · rw [← Fintype.card_congr e]
    simpa only [Fintype.card_fin] using wq
  · let move := (termLayer p).move
    have twice (x : W ⊕ Fin p.length → Bool) : move (move x) = x := by
      funext j
      cases j with
      | inl a => rfl
      | inr i =>
        change xor (xor (x (.inr i)) ((termLayer p).value (x ∘ Sum.inl) i))
          ((termLayer p).value (x ∘ Sum.inl) i) = _
        cases ((termLayer p).value (x ∘ Sum.inl) i) <;> cases x (.inr i) <;> rfl
    change run ((q ++ r ++ q).map (Layer.rename e.toEmbedding)) (cleanInput ψ) = _
    rw [← nested_input (A := Fin p.length) (B := R.Wire) ψ,rename_run,
      run_append,run_append,eq,show r = parallel (phaseTerms p) ([] : Program R.Wire) from rfl,
      logical_action,phaseTerms_action,eq,← nested_input (A := Fin p.length) (B := R.Wire) (NativeBank.action p ψ)]
    apply congrArg (fun χ => relabel e (cleanInput χ))
    funext x
    change (∏ i : Fin p.length, Slots.phase (move x (.inr i))) *
      cleanInput ψ (move (move x)) = cleanInput (NativeBank.action p ψ) x
    rw [twice]
    by_cases hz : ∀ i : Fin p.length, x (.inr i) = false
    · have hbit (i : Fin p.length) : move x (.inr i) = (p.get i).all (x ∘ Sum.inl) := by
        change xor (x (.inr i)) ((termLayer p).value (x ∘ Sum.inl) i) = _
        rw [hz i,Bool.false_xor,term_value]
      simp only [hbit,phase_terms,cleanInput,ite_eq_left hz,NativeBank.action]
    · simp [cleanInput,hz]

/-- Compile a simultaneous polynomial write without a degree-dependent
depth charge. The targets can be dirty or entangled with the inputs. -/
theorem xor_write :
    ∃ C E, ∀ {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
      (ps : B → Bank.Poly A) (d : ℕ), (∀ j, Bank.degreeLE (ps j) d) →
      ∃ (R : Paper.Composition.Register) (q : Program ((A ⊕ B) ⊕ R.Wire)),
        depth q ≤ 70*Manuscript.depthBound+246 ∧
        Fintype.card ((A ⊕ B) ⊕ R.Wire) ≤ Fintype.card (A ⊕ B) +
          (CoherentWrite.polynomial ps CoherentWrite.controls).length*(C*(d+6)^E) ∧
        ∀ ψ, run q (cleanInput ψ) =
          cleanInput (ψ ∘ CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls) := by
  obtain ⟨C,E,H⟩ := phase_bank
  refine ⟨C,E,fun {A B} _ _ _ _ ps d hd => ?_⟩
  let bs := CoherentWrite.controls (B := B)
  have nd := Finset.nodup_toList (Finset.univ : Finset B)
  obtain ⟨R,q,dq,wq,eq⟩ := H (CoherentWrite.polynomial ps bs) (d+1)
    (CoherentWrite.write_degree ps d hd bs)
  let left := parallel [CoherentWrite.boundary (A := A) bs nd] ([] : Program R.Wire)
  let right := parallel [CoherentWrite.boundary (A := A) bs.reverse (List.nodup_reverse.mpr nd)]
    ([] : Program R.Wire)
  refine ⟨R,left ++ q ++ right,?_,wq,fun ψ => ?_⟩
  · have dl : depth left = 1 := rfl
    have dr : depth right = 1 := rfl
    simp only [depth,List.length_append] at dl dr dq ⊢
    omega
  · dsimp only [left,right]
    rw [run_append,run_append,logical_action,eq,logical_action]
    simp only [run_singleton,CoherentWrite.boundary]
    apply congrArg cleanInput
    have h (x : A ⊕ B → Bool) :=
      CoherentWrite.eval_signs ps bs x
    conv_lhs =>
      arg 2
      change fun x => Slots.phase (Bank.eval (CoherentWrite.polynomial ps bs) x) *
        sweep (CoherentWrite.had bs) ψ x
      simp only [h]
    exact funext (CoherentWrite.conjugate (CoherentWrite.values ps) bs nd ψ)

end
end DepthReduction.Exact.ArithmeticBank
