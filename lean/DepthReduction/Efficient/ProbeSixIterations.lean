module

public import DepthReduction.Efficient.ProbeSixPhysicalPass
public import DepthReduction.Efficient.ProbeSixLocality

/-! # Compose the physical six-qubit rounds through the three-bank stop -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper.Composition

noncomputable section

def ArityTen (s : RoundState) : Prop := ∀ p ∈ s.chain.banks, degreeLE p 10

/-- The symbolic chain of a physical round is an iterate of the
six-qubit rewrite on the chosen seed. -/
inductive RoundOf (seed : ActiveChain) : ActiveChain → Prop
  | first : RoundOf seed seed
  | next {c : ActiveChain} : RoundOf seed c → RoundOf seed (Placement.nextChain c.banks c.cut)

/-- The property needed by the Bell extraction holds on every emitted
chain, with the seed checked separately by its own compiler. -/
def BellWellFormed (c : ActiveChain) : Prop :=
  CutLocal c.banks c.cut ∧ ∀ p ∈ c.banks, [] ∉ p

theorem RoundOf.bell_well_formed {seed c : ActiveChain} (h : RoundOf seed c)
    (initial : BellWellFormed seed) : BellWellFormed c := by
  cases h with
  | first => exact initial
  | next _ => exact rewrite_local_positive _ _

theorem BellWellFormed.positive {c : ActiveChain} (h : BellWellFormed c)
    (v : OccurrenceGraph.Site c.banks) : 0 < (OccurrenceGraph.term c.banks v).length :=
  List.length_pos_iff.mpr fun nil => h.2 _ (List.get_mem _ v.1) (nil ▸ List.get_mem _ v.2)

/-- The one-round contraction obligation on the actual emitted circuit and
its initialized resource. -/
def PhysicalContractions (seed : ActiveChain) : Prop :=
  ∀ t : RoundState, RoundOf seed t.chain → ArityTen t → 3 < t.chain.banks.length →
    ∃ extra : Paper.Composition.Register, Nonempty (PhysicalRound t extra)

/-- A folded chain with its factory clocks aligned across all passes. -/
structure PreparedChain (x y : Active) where
  chain : Chain x y
  cliffords : chain.cliffords
  factory : FactorySplit (run chain.fold.prep (Relay.vacuum chain.fold.resource.Wire)) 35 true

def PreparedChain.snoc {x y z : Active} (s : PreparedChain x y) (p : Paper.Composition.Pass y z)
    (cliff : p.cliffords) (factory : FactorySplit (run p.prep (Relay.vacuum p.resource.Wire)) 35 true) :
    PreparedChain x z where
  chain := s.chain.snoc p
  cliffords := ⟨s.cliffords, cliff⟩
  factory := FactorySplit.appendPass s.chain.fold p s.factory factory

/-- Iterate the actual arity-ten rewrite, assuming its one-step physical
contraction on the shared register. The number of rounds and the final
bank count follow from the emitted lists. -/
theorem finish_rounds {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (physical : PhysicalContractions seed) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧
      ArityTen last ∧ last.chain.banks.length ≤ 3 := by
  by_cases small : s.chain.banks.length ≤ 3
  · exact ⟨s, ⟨initial⟩, arity, small⟩
  · obtain ⟨extra, ⟨round⟩⟩ := physical s reachable arity (Nat.lt_of_not_ge small)
    exact finish_rounds (nextRound s extra)
      (initial.snoc round.pass round.pass_cliffords round.splitFactory)
      (RoundOf.next reachable) (Placement.next_degree s.chain.banks s.chain.cut) physical
termination_by s.chain.banks.length
decreasing_by
  change (Placement.nextChain s.chain.banks s.chain.cut).banks.length < s.chain.banks.length
  rw [Placement.next_count]
  unfold pairCount
  omega

end
end DepthReduction.Efficient.ProbeSix
