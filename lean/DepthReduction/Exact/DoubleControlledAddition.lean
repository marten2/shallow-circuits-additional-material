module

public import DepthReduction.Exact.ControlledAddition
public import DepthReduction.Exact.SubtractionWrite

/-! # Controlled constant addition with a clean conjunction of two controls -/

@[expose] public section

namespace DepthReduction.Exact.DoubleControlledAddition

open Circuit FanoutExpansion

abbrev Controls := Unit ⊕ Unit
abbrev Logical (k : ℕ) := Controls ⊕ Fin k
abbrev Raw (k : ℕ) := (Unit ⊕ Fin k) ⊕ Controls

def regroup (k : ℕ) : Raw k ≃ Logical k ⊕ Unit :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)

def enabled {k : ℕ} (x : Logical k → Bool) : Bool :=
  x (.inl (.inl ())) && x (.inl (.inr ()))

/-- Amplitudes for a doubly-controlled addition are read by using the
opposite constant. -/
def action (d : BitVec k) (x : Logical k → Bool) : Logical k → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun i =>
    ControlledAddition.values (-d) (Sum.elim (fun _ => enabled x) (x ∘ Sum.inr)) (.inr i))

theorem action_word (d x : BitVec k) (a b : Bool) :
    action d (Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) (fun i => x.getLsbD i.val)) =
      Sum.elim (Sum.elim (fun _ => a) (fun _ => b))
        (fun i => (x + (if a && b then -d else 0#k)).getLsbD i.val) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    exact congrFun (ControlledAddition.values_correct (-d) x (a && b)) (.inr j)

theorem action_inverse (d : BitVec k) : Function.LeftInverse (action (-d)) (action d) := by
  intro v
  let a := v (.inl (.inl ()))
  let b := v (.inl (.inr ()))
  obtain ⟨c, x, hx⟩ := ControlledIncrement.encode_surj
    (Sum.elim (fun _ => false) (v ∘ Sum.inr))
  have form : v = Sum.elim (Sum.elim (fun _ : Unit => a) (fun _ : Unit => b))
      (fun i : Fin k => x.getLsbD i.val) := by
    funext j
    rcases j with (⟨⟩ | ⟨⟩) | j
    · rfl
    · rfl
    · exact (congrFun hx (.inr j)).symm
  rw [form, action_word, action_word]
  congr 1
  funext i
  cases a && b <;> simp

private def flagProgram (k : ℕ) : Program (Raw k) :=
  toffoliLayers (.inr (.inl ())) (.inr (.inr ())) (.inl (.inl ()))
    (by simp) (by simp) (by simp)

private def toggleFlag {k : ℕ} (x : Raw k → Bool) : Raw k → Bool :=
  Function.update x (.inl (.inl ())) (xor (x (.inl (.inl ())))
    (x (.inr (.inl ())) && x (.inr (.inr ()))))

private theorem flag_action (ψ : Ket (Raw k)) : run (flagProgram k) ψ = ψ ∘ toggleFlag :=
  funext (toffoliLayers_act _ _ _ _ _ _ ψ)

private def runAdder (d : BitVec k) (x : Raw k → Bool) : Raw k → Bool :=
  Sum.elim (ControlledAddition.values (-d) (x ∘ Sum.inl)) (x ∘ Sum.inr)

private theorem keep_control (d : BitVec k) (x : Unit ⊕ Fin k → Bool) :
    ControlledAddition.values d x (.inl ()) = x (.inl ()) := by
  simp [ControlledAddition.values, ControlledAddition.mask, ControlledAddition.rows,
    CoherentWrite.values, Bank.eval]

private theorem grouping (d : BitVec k) (ψ : Ket (Logical k)) :
    relabel (regroup k)
      (relabel (regroup k).symm (cleanInput (A := Unit) ψ) ∘ toggleFlag ∘ runAdder d ∘ toggleFlag) =
      cleanInput (ψ ∘ action d) := by
  funext x
  let y := (toggleFlag (runAdder d (toggleFlag (x ∘ regroup k)))) ∘ (regroup k).symm
  have flag : y (.inr ()) = x (.inr ()) := by
    change toggleFlag (runAdder d (toggleFlag (x ∘ regroup k))) (.inl (.inl ())) = _
    rw [show toggleFlag (runAdder d (toggleFlag (x ∘ regroup k))) (.inl (.inl ())) =
      xor (ControlledAddition.values (-d) (toggleFlag (x ∘ regroup k) ∘ Sum.inl) (.inl ()))
        (enabled (x ∘ Sum.inl)) by rfl, keep_control]
    change xor (toggleFlag (x ∘ regroup k) (.inl (.inl ()))) _ = _
    simp only [toggleFlag, Function.update_self]
    change xor (xor (x (.inr ())) (enabled (x ∘ Sum.inl))) _ = _
    simp
  change (if ∀ a : Unit, y (.inr a) = false then ψ (y ∘ Sum.inl) else 0) = _
  have test : (∀ a : Unit, y (.inr a) = false) ↔ x (.inr ()) = false :=
    ⟨fun h => (flag.symm.trans (h ())), fun h a => by cases a; exact flag.trans h⟩
  have inputTest : (∀ a : Unit, x (.inr a) = false) ↔ x (.inr ()) = false :=
    ⟨fun h => h (), fun h a => by cases a; exact h⟩
  change (if ∀ a : Unit, y (.inr a) = false then _ else _) =
    if ∀ a : Unit, x (.inr a) = false then ψ (action d (x ∘ Sum.inl)) else 0
  by_cases h : x (.inr ()) = false
  · rw [ite_eq_left (test.mpr h), ite_eq_left (inputTest.mpr h)]
    apply congrArg ψ
    funext j
    rcases j with (j | j) | j
    · rfl
    · rfl
    · have front : (toggleFlag (x ∘ regroup k) ∘ Sum.inl) =
          Sum.elim (fun _ => enabled (x ∘ Sum.inl)) ((x ∘ Sum.inl) ∘ Sum.inr) := by
        funext i
        rcases i with ⟨⟩ | i <;> simp [toggleFlag, regroup, enabled, Function.comp_def, h]
      have final : y (.inl (.inr j)) = ControlledAddition.values (-d)
          (toggleFlag (x ∘ regroup k) ∘ Sum.inl) (.inr j) := by rfl
      change y (.inl (.inr j)) = _
      rw [final, front]
      rfl
  · rw [ite_eq_right (fun p => h (test.mp p)), ite_eq_right (fun p => h (inputTest.mp p))]

abbrev Work (d : BitVec k) := Unit ⊕ ControlledAddition.Work d

/-- A clean controlled constant adder whose two controls and data are
arbitrary quantum inputs. The extra conjunction bit is erased. -/
theorem inplace (d : BitVec k) :
    ∃ p : Program (Logical k ⊕ Work d),
      depth p ≤ ControlledAddition.depthBudget k + 20 * (2 * Nat.clog 2 (k + 3) + 1) ∧
      OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ action d) := by
  obtain ⟨p, dp, gp, ep⟩ := ControlledAddition.inplace d
  let q := SubtractionWrite.carrySpectator (J := Controls) p
  have dq : depth q = depth p := by
    simp only [q, SubtractionWrite.carrySpectator, depth, List.length_map]
    exact (parallel_depth p []).trans (max_zero _)
  have gq : OrdinaryProgram q :=
    ordinary_rename _ (ordinary_parallel _ _ gp (by simp [OrdinaryProgram]))
  have eq (φ : Ket (Raw k)) :
      run q (cleanInput φ) = cleanInput (φ ∘ runAdder d) :=
    SubtractionWrite.carrySpectator_exact _ _ ep φ
  have small (l : Layer (Raw k)) (_ : l ∈ flagProgram k) (g : Gate (Raw k)) (_ : g ∈ l.gates) :
      g.support.card ≤ k + 3 := by
    have hc := Finset.card_le_univ g.support
    simp only [Raw, Controls, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hc
    omega
  obtain ⟨s, ds, _, gs, es⟩ := expand_program (flagProgram k) (k + 3) small
  let prep := parallel s ([] : Program (ControlledAddition.Work d))
  let composed := prep ++ q ++ prep
  let e := Equiv.sumCongr (regroup k) (Equiv.refl (ControlledAddition.Work d))
  let a := Equiv.sumAssoc (Logical k) Unit (ControlledAddition.Work d)
  let out := (composed.map (Layer.rename e.toEmbedding)).map (Layer.rename a.toEmbedding)
  have gprep : OrdinaryProgram prep := ordinary_parallel _ _ gs (by simp [OrdinaryProgram])
  refine ⟨out, ?_, ordinary_rename _ (ordinary_rename _ (ordinary_append (ordinary_append gprep gq) gprep)),
    fun ψ => ?_⟩
  · have ds' : depth prep = depth s :=
      (parallel_depth s ([] : Program (ControlledAddition.Work d))).trans (max_zero _)
    have hf : depth (flagProgram k) = 10 := rfl
    rw [hf] at ds
    simp only [out, composed, depth, List.length_map, List.length_append] at ds ds' dq dp ⊢
    omega
  · have stage (φ : Ket (Raw k)) : run composed (cleanInput φ) =
        cleanInput (φ ∘ toggleFlag ∘ runAdder d ∘ toggleFlag) := by
      simp only [composed, run_append, prep, logical_action, es, flag_action, eq]
      rfl
    have pack (φ : Ket (Logical k ⊕ Unit)) :
        relabel e (cleanInput (A := ControlledAddition.Work d) (relabel (regroup k).symm φ)) =
          cleanInput φ := by
      have inv : relabel (regroup k) (relabel (regroup k).symm φ) = φ := by
        funext x
        apply congrArg φ
        funext j
        simp [Function.comp_def]
      change cleanInput (relabel (regroup k) (relabel (regroup k).symm φ)) = _
      rw [inv]
    have unPack (φ : Ket (Raw k)) :
        relabel e (cleanInput (A := ControlledAddition.Work d) φ) =
          cleanInput (relabel (regroup k) φ) := rfl
    dsimp only [out]
    rw [← nested_input (A := Unit) (B := ControlledAddition.Work d) ψ,
      rename_run, ← pack (cleanInput ψ), rename_run, stage, unPack, grouping, nested_input]

open Manuscript.Assembly in
/-- Compress the local doubly-controlled addition before placing it in
a parallel bank. -/
theorem inplace_constant_depth (d : BitVec k) :
    let M := ControlledAddition.widthBudget k + 2
    let D := ControlledAddition.depthBudget k + 20 * (2 * Nat.clog 2 (k + 3) + 1)
    ∃ (a : Paper.Composition.Register) (p : Program (Logical k ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ action d) ∧ depth p ≤ Manuscript.depthBound ∧
      Fintype.card (Logical k ⊕ a.Wire) ≤ ordinaryPolynomial M D *
        2 ^ (ordinaryExponent * (D + 1)^2) := by
  intro M D
  obtain ⟨p, dp, gp, ep⟩ := inplace d
  let a : Paper.Composition.Register := ⟨Work d, inferInstance, inferInstance⟩
  have width : Fintype.card (Logical k ⊕ a.Wire) ≤ M := by
    have h := ControlledAddition.width_bound d
    change Fintype.card (Logical k ⊕ Work d) ≤ _
    simp only [Logical, Controls, Work, ControlledIncrement.Wire,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h ⊢
    dsimp only [M]
    omega
  exact CleanCompression.compress a p _ M D width dp gp ep

end DepthReduction.Exact.DoubleControlledAddition
