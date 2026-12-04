module

public import DepthReduction.FlaggedSeed
public import DepthReduction.FixedTranscript

/-! # Positive arity of all sign resources in the generated construction -/

@[expose] public section
namespace DepthReduction
open Bank

private theorem right_nonempty (p q : Poly A) (h : [] ∉ q) : [] ∉ mul p q := by
  intro e
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp e
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp hu
  exact h ((List.append_eq_nil_iff.mp ev).2 ▸ hv)

private theorem left_nonempty (p q : Poly A) (h : [] ∉ p) : [] ∉ mul p q := by
  intro e
  obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp e
  obtain ⟨v,_,ev⟩ := List.mem_map.mp e
  exact h ((List.append_eq_nil_iff.mp ev).1 ▸ hu)

private theorem sum_nonempty (ps : List (Poly A)) (h : ∀ p ∈ ps, [] ∉ p) : [] ∉ sum ps := by
  intro e
  obtain ⟨p,hp,t⟩ := List.mem_flatten.mp e
  exact h p hp t

namespace Seed

theorem emit_nonempty (ls : List (Layer n)) (j : ℕ) (prev : Coord n → Poly (Wire n)) :
    ∀ p ∈ emit j prev ls, [] ∉ p := by
  have one (l : Layer n) (k : ℕ) (i : Coord n) : [] ∉ phase l k i := by
    simp only [phase,List.mem_append,lit,List.mem_cons,List.not_mem_nil,or_false]
    split
    · simp [switchPhase,quadratic,sum,mul,lit]
    · simp
  induction ls generalizing j prev with
  | nil =>
    intro p h
    obtain rfl := List.mem_singleton.mp h
    apply sum_nonempty; intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact right_nonempty _ _ (by simp [lit])
  | cons l ls ih =>
    intro p h; rcases List.mem_cons.mp h with rfl|h
    · apply sum_nonempty; intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact right_nonempty _ _ (one l j i)
    · exact ih _ _ _ h

end Seed

namespace Pairing
open JointWrites RoundWriteKernel

theorem rewrite_nonempty {A : Type} [DecidableEq A] (cut : ℕ → A → Bool) (ps : List (Poly A)) :
    ∀ p ∈ rewrite cut ps, [] ∉ p := by
  intro p hp
  rw [show rewrite cut ps = (stages cut ps).map JunctionBank.bank from (layout_banks cut 0 ⟨[],[],[]⟩ ps).symm] at hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,hi⟩ := List.get_of_mem hb
  subst b
  have lab := FixedTranscript.labels_at cut ps i
  change [] ∉ Junction.compile ((stages cut ps).get i).rows ++ writes ((stages cut ps).get i).outputs
  rw [List.mem_append,not_or]
  constructor
  · apply sum_nonempty; intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact left_nonempty _ _ (fun e => ((lab.1 r hr [] e).1 rfl))
  · apply sum_nonempty; intro z hz
    obtain ⟨⟨f,w⟩,_,rfl⟩ := List.mem_map.mp hz
    exact right_nonempty _ _ (by simp [lit])

end Pairing

namespace Paper.Composition.FlaggedSeed
open Seed.Native.Spatial

theorem round_positive (q : Circuit.Program (Fin k)) (j : ℕ) :
    let s := RoundState.advance^[j] (roundState q)
    ∀ v : OccurrenceGraph.Site s.chain.banks, 0 < (OccurrenceGraph.term s.chain.banks v).length := by
  intro s
  have all : ∀ p ∈ s.chain.banks, [] ∉ p := by
    dsimp [s]; rw [RoundState.chain_after]
    cases j with
    | zero => apply Seed.emit_nonempty
    | succ j => rw [Function.iterate_succ_apply']; apply Pairing.rewrite_nonempty
  intro v
  apply List.length_pos_iff.mpr
  intro nil
  exact all _ (List.get_mem _ v.1) (nil ▸ List.get_mem _ v.2)

end Paper.Composition.FlaggedSeed
end DepthReduction
