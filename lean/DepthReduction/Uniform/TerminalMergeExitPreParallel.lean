module

public import DepthReduction.Uniform.TerminalMergeExitAssembly
public import DepthReduction.Uniform.TerminalMergeOverlayRows

/-! # Parallel scheduling of the collected exit pre-program -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Circuit.OverlappingPrograms Manuscript
open ShorIntervalTreeClock (gates)

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem touchAt {W : Type} [DecidableEq W] (p : Program W) (i : ℕ)
    (g : Gate W) (inClock : g ∈ gates p i) {w : W}
    (used : w ∈ g.support) : Relay.Touches p w := by
  unfold gates at inClock
  by_cases hit : i < p.length
  · rw [List.getElem?_eq_getElem hit,Option.getD_some] at inClock
    exact ⟨_,List.getElem_mem hit,g,inClock,used⟩
  · rw [List.getElem?_eq_none (by omega)] at inClock
    exact (List.not_mem_nil (a := g) inClock).elim

private theorem zip_subset {W : Type} [DecidableEq W] (p q : Program W) (sep : Separate p q)
    {w : W} (used : Relay.Touches (zip p q sep) w) : Relay.Touches p w ∨ Relay.Touches q w := by
  obtain ⟨l,hl,g,hg,hw⟩ := used
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hl
  have within : g ∈ gates (zip p q sep) i := by
    simpa only [gates,List.getElem?_eq_getElem hi,Option.getD_some,eq] using hg
  rw [zip_clockGates,List.mem_append] at within
  exact within.imp (fun e => touchAt p i g e hw) (fun e => touchAt q i g e hw)

/-- Concatenate each clock of disjoint programs on a common register,
without allocating new wires or exchanging chronological gates that overlap. -/
theorem parallelDisjointPrograms {I W : Type} [DecidableEq W] [Fintype W]
    (program : I → Program W) (is : List I) (nd : is.Nodup) (bound : ℕ)
    (size : ∀ i, depth (program i) ≤ bound)
    (disjoint : ∀ i j, i ≠ j → ∀ w, Relay.Touches (program i) w → ¬ Relay.Touches (program j) w) :
    ∃ Q : Program W, depth Q ≤ bound ∧
      (∀ w, Relay.Touches Q w → ∃ i ∈ is, Relay.Touches (program i) w) ∧
      ∀ ψ, run Q ψ = run (is.flatMap program) ψ := by
  induction is with
  | nil =>
    refine ⟨[],Nat.zero_le _,?_,fun _ => rfl⟩
    rintro w ⟨l,hl,g,hg,hw⟩
    cases hl
  | cons i is ih =>
    obtain ⟨q,d,touch,act⟩ := ih (List.nodup_cons.mp nd).2
    have sep : Separate (program i) q := by
      intro l hl m hm g hg f hf
      apply Finset.disjoint_left.mpr
      intro w hw hv
      obtain ⟨j,hj,shared⟩ := touch w ⟨m,hm,f,hf,hv⟩
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ hj)
      exact disjoint i j ne w ⟨l,hl,g,hg,hw⟩ shared
    refine ⟨zip (program i) q sep,?_,?_,?_⟩
    · rw [zip_depth]
      exact max_le (size i) d
    · intro w touches
      rcases zip_subset _ _ sep touches with one | many
      · exact ⟨i,List.mem_cons_self,one⟩
      · obtain ⟨j,hj,h⟩ := touch w many
        exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · intro ψ
      rw [zip_run,act,List.flatMap_cons,run_append]

/-- Support-preserving compact local pre-programs yield a 26-clock
phase-one clean circuit for the full selected exit on the collected layout. -/
theorem ordinaryExit_compile_of_compactPre {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)
    (localPre : ∀ i : Fin k, ∃ q : Program (OrdinaryEntryAmbient p ord k),
      depth q ≤ 4 ∧
      (∀ w, Relay.Touches q w → Relay.Touches (ordinaryPlacedExitPre p ord k i) w) ∧
      ∀ ψ, run q ψ = run (ordinaryPlacedExitPre p ord k i) ψ) :
    let V := Fintype.card (OrdinaryEntryAmbient p ord k)
    ∃ q : Program (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k)),
      depth q ≤ 26 ∧
        Fintype.card (OrdinaryEntryAmbient p ord k ⊕ ExitCompile.Work (ordinaryCollectedExitAxes p ord k)) ≤
          2*V+(10+V)*V^2 ∧
        ∀ ψ, run q (cleanInput ψ) =
          cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ψ) := by
  intro V
  choose pre four within same using localPre
  obtain ⟨Q,dQ,_,aQ⟩ := parallelDisjointPrograms pre (ordinaryExitChronology k)
    (List.nodup_reverse.mpr (List.nodup_finRange k)) 4 four
    (fun i j ne w left right => ordinaryPlacedExitPre_disjoint p ord k i j ne w
      (within i w left) (within j w right))
  have parts (ls : List (Fin k)) (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
      run (ls.flatMap pre) ξ = run (ls.flatMap (ordinaryPlacedExitPre p ord k)) ξ := by
    induction ls generalizing ξ with
    | nil => rfl
    | cons i ls ih => rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,same,ih]
  have preExact (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
      run Q ξ = run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitPre p ord k)) ξ :=
    (aQ ξ).trans (parts _ ξ)
  have ⟨dep,eq⟩ := ordinaryExitPreThenCompile p ord k Q preExact
  have ⟨_,wide,_⟩ := ordinaryExitCorrection_compile p ord k
  exact ⟨_,dep.trans (Nat.add_le_add_right dQ _),wide,eq⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver
