module

public import DepthReduction.Exact.SubtractionPreparation
public import DepthReduction.CleanCompose
public import DepthReduction.Spectator

/-! # Clean uncomputation of subtraction flags -/

@[expose] public section

namespace DepthReduction.Exact.SubtractionWrite

open Circuit FanoutExpansion SubtractionPreparation

abbrev Data (k : ℕ) := (Words k ⊕ Flags k) ⊕ Words k

noncomputable def toggleFlags (x : Data k → Bool) : Data k → Bool :=
  Sum.elim (CoherentWrite.move flags CoherentWrite.controls (x ∘ Sum.inl)) (x ∘ Sum.inr)

noncomputable def resultMove (x : Data k → Bool) : Data k → Bool :=
  CoherentWrite.move (CoherentWrite.values (resultRows k)) CoherentWrite.controls x

def regroup (k : ℕ) : Data k ≃ (Words k ⊕ Words k) ⊕ Flags k :=
  (Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)

def subtraction (v : Words k → Bool) : Words k → Bool :=
  CoherentWrite.values (resultRows k) (Sum.elim v (flags v))

theorem subtraction_correct (a b : BitVec k) :
    subtraction (encode a b) = encode a (b - a) :=
  result_correct a b

/-- The second flag write cancels the first and the result action uses
the prepared flags on the zero-flag subspace. -/
theorem uncompute (ψ : Ket (Words k ⊕ Words k)) :
    relabel (regroup k)
      (relabel (regroup k).symm (cleanInput (A := Flags k) ψ) ∘
        toggleFlags ∘ resultMove ∘ toggleFlags) =
    cleanInput (ψ ∘ CoherentWrite.move subtraction CoherentWrite.controls) := by
  funext x
  let a := fun i : Words k => x (.inl (.inl i))
  let b := fun i : Words k => x (.inl (.inr i))
  let f := fun i : Flags k => x (.inr i)
  let old := Sum.elim (Sum.elim a f) b
  let v := (toggleFlags (resultMove (toggleFlags old))) ∘ (regroup k).symm
  have coord : (x ∘ regroup k) = old := by
    funext j
    rcases j with (j | j) | j <;> rfl
  have left (j : Words k) : v (.inl (.inl j)) = a j := by
    rfl
  have out (j : Words k) : v (.inl (.inr j)) =
      xor (b j) (CoherentWrite.values (resultRows k)
        (Sum.elim a (fun i => xor (f i) (flags a i))) j) := by
    simp [v, old, regroup, toggleFlags, resultMove, CoherentWrite.move,
      CoherentWrite.controls, Function.comp_def]
  have flag (j : Flags k) : v (.inr j) = f j := by
    simp [v, old, regroup, toggleFlags, resultMove, CoherentWrite.move,
      CoherentWrite.controls, Function.comp_def]
  simp only [relabel, Function.comp_apply]
  rw [coord]
  change (if ∀ j, v (.inr j) = false then ψ (v ∘ Sum.inl) else 0) = _
  simp only [flag, cleanInput, Function.comp_apply]
  by_cases zero : ∀ j, f j = false
  · rw [ite_eq_left zero, ite_eq_left zero]
    apply congrArg ψ
    funext j
    cases j with
    | inl j => exact left j
    | inr j =>
      change v (.inl (.inr j)) = _
      rw [out]
      have hz : (fun i => xor (f i) (flags a i)) = flags a := by
        funext i
        simp [zero]
      simp [hz, subtraction, CoherentWrite.move, CoherentWrite.controls, a, b, Function.comp_def]
  · rw [ite_eq_right zero, ite_eq_right zero]

/-- Hold a spectator alongside the logical register of a clean circuit. -/
def carrySpectator {L S J : Type} [DecidableEq L] [DecidableEq S] [DecidableEq J]
    (p : Program (L ⊕ S)) : Program ((L ⊕ J) ⊕ S) :=
  let e := (Equiv.sumAssoc L S J).trans
    ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm S J)).trans (Equiv.sumAssoc L J S).symm)
  (parallel p ([] : Program J)).map (Layer.rename e.toEmbedding)

theorem carrySpectator_scaled {L S J : Type} [DecidableEq L] [DecidableEq S] [DecidableEq J]
    [Fintype S] [Fintype J] (p : Program (L ⊕ S)) (f : (L → Bool) → (L → Bool)) (z : ℂ)
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput (z • (ψ ∘ f))) (ψ : Ket (L ⊕ J)) :
    run (carrySpectator p) (cleanInput ψ) =
      cleanInput (z • fun v => ψ (Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr))) := by
  let e := (Equiv.sumAssoc L S J).trans
    ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm S J)).trans (Equiv.sumAssoc L J S).symm)
  let χ := relabel e.symm (cleanInput (A := S) ψ)
  have pack : relabel e χ = cleanInput (A := S) ψ := by
    funext x
    apply congrArg (cleanInput ψ)
    funext j
    simp [Function.comp_def]
  change run ((parallel p ([] : Program J)).map (Layer.rename e.toEmbedding)) (cleanInput ψ) = _
  rw [← pack, rename_run]
  funext v
  let u := v ∘ e
  have slice : Spectator.slice χ (u ∘ Sum.inr) = cleanInput
      (Spectator.slice ψ (u ∘ Sum.inr)) := by
    funext w
    have coords : (Sum.elim w (u ∘ Sum.inr) ∘ e.symm) =
        Sum.elim (Sum.elim (w ∘ Sum.inl) (u ∘ Sum.inr)) (w ∘ Sum.inr) := by
      funext j
      rcases j with (j | j) | j <;> rfl
    simp only [Spectator.slice, χ, relabel, coords, cleanInput, Sum.elim_inr]
    rfl
  change run (parallel p ([] : Program J)) χ u = _
  have rejoin : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
    funext j
    cases j <;> rfl
  have eq := congrFun (Spectator.parallel_slice p χ (u ∘ Sum.inr)) (u ∘ Sum.inl)
  change run (parallel p ([] : Program J)) χ (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr)) =
    run p (Spectator.slice χ (u ∘ Sum.inr)) (u ∘ Sum.inl) at eq
  rw [rejoin, slice, h] at eq
  rw [eq]
  have hj : (u ∘ Sum.inr) = v ∘ Sum.inl ∘ Sum.inr := rfl
  simp only [cleanInput, Spectator.slice, Function.comp_apply, Pi.smul_apply, hj]
  rfl

theorem carrySpectator_exact {L S J : Type} [DecidableEq L] [DecidableEq S] [DecidableEq J]
    [Fintype S] [Fintype J] (p : Program (L ⊕ S)) (f : (L → Bool) → (L → Bool))
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ f)) (ψ : Ket (L ⊕ J)) :
    run (carrySpectator p) (cleanInput ψ) =
      cleanInput (fun v => ψ (Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr))) := by
  simpa only [one_smul] using carrySpectator_scaled p f 1 (fun φ => by simpa only [one_smul] using h φ) ψ

abbrev FlagsScratch (k : ℕ) := NativeBank.Work (CoherentWrite.polynomial (rows k) CoherentWrite.controls)
abbrev ResultScratch (k : ℕ) := NativeBank.Work (CoherentWrite.polynomial (resultRows k) CoherentWrite.controls)
abbrev Scratch (k : ℕ) := FlagsScratch k ⊕ ResultScratch k
abbrev Work (k : ℕ) := Flags k ⊕ Scratch k

noncomputable def depthBudget (k : ℕ) :=
  100 * Nat.clog 2 (k + 2) +
    8 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (rows k))) +
    4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (resultRows k))) + 607

set_option synthInstance.maxSize 256

/-- The raw circuit writes the result between two identical flag writes. -/
theorem stages (k : ℕ) :
    ∃ q : Program (Data k ⊕ Scratch k),
      depth q ≤ depthBudget k ∧ OrdinaryProgram q ∧
      ∀ ψ : Ket (Data k), run q (cleanInput ψ) = cleanInput (ψ ∘ toggleFlags ∘ resultMove ∘ toggleFlags) := by
  obtain ⟨p, dp, gp, ep⟩ := write k
  obtain ⟨s, ds, gs, es⟩ := result_write k
  let prep := carrySpectator (J := Words k) p
  let q : Program (Data k ⊕ Scratch k) := onSharedData prep s ++ appendWork prep
  have prefixOrd : OrdinaryProgram prep :=
    ordinary_rename _ (ordinary_parallel _ _ gp (by simp [OrdinaryProgram]))
  have appendOrd {L S T : Type} [DecidableEq L] [DecidableEq S] [DecidableEq T]
      {c : Program (L ⊕ S)} (hc : OrdinaryProgram c) :
      OrdinaryProgram (appendWork (B := T) c) :=
    ordinary_rename _ (ordinary_parallel _ _ hc (by simp [OrdinaryProgram]))
  have prefixExact (ψ : Ket (Data k)) :
      run prep (cleanInput ψ) = cleanInput (ψ ∘ toggleFlags) := by
    exact carrySpectator_exact _ _ ep ψ
  refine ⟨q, ?_, ordinary_append (ordinary_append (appendOrd prefixOrd)
    (ordinary_rename _ (appendOrd gs))) (appendOrd prefixOrd), fun ψ => ?_⟩
  · have hd : depth prep = depth p := by
      change depth ((parallel p ([] : Program (Words k))).map _) = depth p
      simp only [depth, List.length_map]
      exact (parallel_depth p []).trans (max_zero _)
    have ha : depth (appendWork (B := ResultScratch k) prep) = depth prep := by
      change depth ((parallel prep ([] : Program (ResultScratch k))).map _) = depth prep
      simp only [depth, List.length_map]
      exact (parallel_depth prep []).trans (max_zero _)
    change depth (onSharedData prep s ++ appendWork prep) ≤ _
    rw [show depth (onSharedData prep s ++ appendWork prep) =
      depth (onSharedData prep s) + depth (appendWork (B := ResultScratch k) prep) from List.length_append]
    rw [onSharedData_depth, ha, hd]
    unfold depthBudget
    omega
  · change run (onSharedData prep s ++ appendWork prep) _ = _
    have finish (φ : Ket (Data k)) :
        run (appendWork (B := ResultScratch k) prep) (cleanInput φ) =
          cleanInput (φ ∘ toggleFlags) := by
      simpa [onSharedData, appendWork, parallel, run_nil] using
        onSharedData_exact prep ([] : Program (Data k ⊕ ResultScratch k))
          (fun ψ => ψ ∘ toggleFlags) id prefixExact (fun _ => rfl) φ
    rw [run_append, onSharedData_exact _ _ _ _ prefixExact es, finish]
    rfl

/-- Write the subtraction into an arbitrary target and restore every scratch wire. -/
theorem write_exact (k : ℕ) :
    ∃ p : Program ((Words k ⊕ Words k) ⊕ Work k),
      depth p ≤ depthBudget k ∧ OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) =
        cleanInput (ψ ∘ CoherentWrite.move subtraction CoherentWrite.controls) := by
  obtain ⟨q, depthQ, ordinaryQ, exactQ⟩ := stages k
  let e := Equiv.sumCongr (regroup k) (Equiv.refl (Scratch k))
  let a := Equiv.sumAssoc (Words k ⊕ Words k) (Flags k) (Scratch k)
  let p := (q.map (Layer.rename e.toEmbedding)).map (Layer.rename a.toEmbedding)
  refine ⟨p, by simpa only [p, depth, List.length_map] using depthQ,
    ordinary_rename _ (ordinary_rename _ ordinaryQ), fun ψ => ?_⟩
  have pack (φ : Ket ((Words k ⊕ Words k) ⊕ Flags k)) :
      relabel e (cleanInput (A := Scratch k) (relabel (regroup k).symm φ)) = cleanInput φ := by
    rw [show relabel e (cleanInput (A := Scratch k) (relabel (regroup k).symm φ)) =
      cleanInput (A := Scratch k) (relabel (regroup k) (relabel (regroup k).symm φ)) from rfl]
    apply congrArg cleanInput
    funext x
    apply congrArg φ
    funext j
    simp [Function.comp_def]
  have relabel_input (φ : Ket (Data k)) :
      relabel e (cleanInput (A := Scratch k) φ) =
        cleanInput (relabel (regroup k) φ) := rfl
  change run p (cleanInput ψ) = _
  dsimp only [p]
  rw [← nested_input (A := Flags k) (B := Scratch k) ψ, rename_run,
    ← pack (cleanInput ψ), rename_run, exactQ, relabel_input, uncompute, nested_input]

end DepthReduction.Exact.SubtractionWrite
