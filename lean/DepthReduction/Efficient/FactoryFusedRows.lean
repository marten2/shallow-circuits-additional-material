module

public import DepthReduction.Efficient.FactoryLeafBank
public import DepthReduction.Efficient.FactorySeedClock

/-! # Begin the temporary-AND trees in the setup interval -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.LeafFusion

open Circuit NativeBank

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def initializeWith (seed : Layer X) (rows : List (Trees X)) : Program (X ⊕ Work [] rows) :=
  let p := setup [] rows
  parallelLayer seed (p.headD idle) :: mergeHead (copyLiterals [] rows)
    ((parallel [] p).drop 1) (SeedClock.copy_second [] rows)

def leadingWithCenter (seed : Layer X) (ps ws : Rows.Polys X) (center : Program (Rows.Work ps ws)) :
    Program (X ⊕ Rows.Work ps ws) :=
  (initializeWith seed (ps ++ ws)).take 2 ++
    parallel [] (completeBank (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take 13)

theorem leading_with_center_depth (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (hc : depth center ≤ 5)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (leadingWithCenter seed ps ws center) ≤ 35 := by
  have hu := complete_bank_depth (ps ++ ws) 5 (by decide) h
  unfold leadingWithCenter
  have d (p q : Program (X ⊕ Rows.Work ps ws)) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  rw [d, parallel_depth]
  simp only [depth, List.length_take, List.length_append, List.length_nil, Nat.zero_max] at *
  omega

omit [Fintype X] in
private theorem init_run {W : Type} [DecidableEq W] (seed : Layer X) (p : Program W)
    (cp : Layer (X ⊕ W))
    (first : ∀ f ∈ cp.gates, ∀ g ∈ ((parallel ([] : Program X) p).headD idle).gates,
      Disjoint f.support g.support)
    (second : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) p)).gates,
      Disjoint f.support g.support)
    (cut : Bool) (ψ : Ket (X ⊕ W)) :
    let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
    run (if cut then init.take 2 else init) ψ =
      run (parallel ([] : Program X) (if cut then p.take 2 else p))
        (run [cp] (run (parallel [seed] []) ψ)) := by
  let q := if cut then p.take 2 else p
  have firstQ : ∀ f ∈ cp.gates, ∀ g ∈ (parallel ([] : Program X) q).headD idle |>.gates,
      Disjoint f.support g.support := by
    have eq : (parallel ([] : Program X) q).headD idle =
        (parallel ([] : Program X) p).headD idle := by
      dsimp only [q]
      cases cut <;> cases p <;> rfl
    rw [eq]
    exact first
  have secondQ : ∀ f ∈ cp.gates, ∀ g ∈ (SeedClock.second (parallel ([] : Program X) q)).gates,
      Disjoint f.support g.support := by
    have eq : SeedClock.second (parallel ([] : Program X) q) =
        SeedClock.second (parallel ([] : Program X) p) := by
      dsimp only [q]
      cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
    rw [eq]
    exact second
  have schedule :
      (let init := parallelLayer seed (p.headD idle) :: mergeHead cp ((parallel [] p).drop 1) second
       if cut then init.take 2 else init) =
        parallelLayer seed (q.headD idle) :: mergeHead cp ((parallel [] q).drop 1) secondQ := by
    dsimp only [q]
    revert firstQ secondQ first second
    cases cut <;> rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> intros <;> rfl
  change run (if cut then (_ :: mergeHead cp _ second).take 2
    else _ :: mergeHead cp _ second) ψ = _
  rw [schedule, SeedClock.copy_on_second_clock seed cp q firstQ secondQ, merge_head_run, run_cons,
    run_singleton]

private theorem cleaned_expansion (φ : Ket X) (W : Type) [Fintype W] :
    cleanInput (A := W) φ = ∑ x : X → Bool, φ x • basis (Sum.elim x (fun _ : W => false)) := by
  classical
  funext y
  have eq (x : X → Bool) : y = Sum.elim x (fun _ : W => false) ↔
      y ∘ Sum.inl = x ∧ ∀ j, y (.inr j) = false := by
    constructor
    · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h, r⟩
      funext j
      cases j with
      | inl a => exact congrFun h a
      | inr b => exact r b
  by_cases h : ∀ j, y (.inr j) = false <;>
    simp [cleanInput, Finset.sum_apply, basis, eq, h, mul_ite]

private theorem same_bank (φ : Ket X) (rows : List (Trees X)) :
    run (parallel ([] : Program X) ((setup [] rows).take 2 ++ completeBank rows))
        (run [copyLiterals [] rows] (cleanInput φ)) =
      run (parallel ([] : Program X) (setup [] rows ++ up [] rows))
        (run [copyLiterals [] rows] (cleanInput φ)) := by
  classical
  rw [cleaned_expansion φ (Work [] rows), ← run_append, ← run_append,
    ← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_smul, linearRun_apply, linearRun_apply, run_append, run_append,
    copy_literals_exact, ← raw_state_basis, parallel_run, parallel_run, complete_bank_run]

/-- The shortened preparation gives the same intermediate state through the last T layer. -/
theorem leading_with_center_exact (seed : Layer X) (ps ws : Rows.Polys X)
    (center : Program (Rows.Work ps ws)) (ψ : Ket (X ⊕ Rows.Work ps ws)) (φ : Ket X)
    (h : run (parallel [seed] ([] : Program (Rows.Work ps ws))) ψ = cleanInput φ) :
    run (leadingWithCenter seed ps ws center) ψ =
      run (initializeWith seed (ps ++ ws) ++
        parallel [] (up [] (ps ++ ws) ++ center ++ (down [] (ps ++ ws)).take 13)) ψ := by
  have pad (a b : Program (Rows.Work ps ws)) :
      parallel ([] : Program X) (a ++ b) = parallel [] a ++ parallel [] b := by
    simp [parallel]
  have start (cut : Bool) := init_run seed (setup [] (ps ++ ws)) (copyLiterals [] (ps ++ ws))
    (copy_separate [] (ps ++ ws)) (SeedClock.copy_second [] (ps ++ ws)) cut ψ
  have short := start true
  have long := start false
  change run ((initializeWith seed (ps ++ ws)).take 2) ψ = _ at short
  change run (initializeWith seed (ps ++ ws)) ψ = _ at long
  simp only [leadingWithCenter, pad, run_append]
  rw [short, long, h]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← run_append (parallel ([] : Program X) ((setup [] (ps ++ ws)).take 2)), ← pad,
      ← run_append (parallel ([] : Program X) (setup [] (ps ++ ws))), ← pad, same_bank]

end
end DepthReduction.Efficient.Factory.Schedule.LeafFusion
