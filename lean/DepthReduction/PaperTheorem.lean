module

public import DepthReduction.CleanReference
public import DepthReduction.PairingContraction
public import DepthReduction.PositiveSites
public import DepthReduction.PaperEnvelopes
public import DepthReduction.Implements

/-! # Clean constant-depth fanout simulation

The native seed and each physical pairing round contract on every logical
input. Flagged restoration removes the record and returns every ancillary
wire to zero. The two source models use the same absolute depth ceiling.
-/

@[expose] public section
namespace DepthReduction.Paper
open Circuit DepthReduction.Paper.Composition Seed.Native.Spatial
noncomputable section

/-- The common depth ceiling for the two parts of Theorem 1. -/
def depthBound := FlaggedSeed.roundTripDepth + compiledDepthBound 4

/-- A numerical ceiling on the whole clean circuit. -/
theorem depthBound_le : depthBound ≤ 1794 := by
  exact Nat.add_le_add_right FlaggedSeed.roundTripDepth_le _

private theorem generated_branches (q : Program (Fin k)) (j : ℕ) :
    (RoundState.advance^[j] (roundState q)).BasisBranches :=
  RoundState.pairing_basisBranches _ (FlaggedSeed.round_local q j) (FlaggedSeed.round_positive q j)

/-- Ordinary bounded-arity source depth, with all ancillary wires counted. -/
theorem ordinary_depth_reduction (p : Program (Fin n)) (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let k := 3*n+1
    let D := 76*p.length
    let L := D*(234*k)+12*k
    ∃ (a : Register) (c : Program (Fin n ⊕ a.Wire)), Clean c (run p) ∧ depth c ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ widthPolynomial k D L * (widthBase*3746)^(4*(D+2)^2) :=
  ordinary_source_bound p ordinary (fun j => generated_branches _ j.val)

/-- T-depth version with arbitrary Clifford stages of bounded symplectic spread. -/
theorem spread_depth_reduction (s : Seed.Native.Spread.Source n b) :
    let D := s.clocks
    let k := s.wires
    let a := 2*(b+2)
    let L := D*(2*k*((1+6*a)*9))+12*k
    ∃ (reg : Register) (c : Program (Fin n ⊕ reg.Wire)), Clean c (run s.flatten) ∧ depth c ≤ depthBound ∧
      Fintype.card (Fin n ⊕ reg.Wire) ≤ widthPolynomial k D L * (4096*widthBase*(a+2)^2)^(4*(D+2)^2) :=
  s.reduction (fun j => generated_branches _ j.val)

/-- Theorem 1 of the paper. Both simulations use the same absolute depth.
The explicit polynomial prefactors depend only on input width and source
depth. In the T-depth bound the spread enters only through the base. -/
theorem main :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      implementsWithin p depthBound (Envelopes.ordinaryPolynomial n p.length *
        2^(Envelopes.ordinaryConstant*(p.length+1)^2))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      implementsWithin s.flatten depthBound (Envelopes.spreadPolynomial n s.tDepth *
        (b+2)^(Envelopes.spreadConstant*(s.tDepth+1)^2))) := by
  constructor
  · intro n p h
    obtain ⟨a,c,hc,hd,hw⟩ := ordinary_depth_reduction p h
    exact ⟨a,c,hc,hd,hw.trans (Envelopes.ordinary n p.length)⟩
  · intro n b s
    obtain ⟨a,c,hc,hd,hw⟩ := spread_depth_reduction s
    exact ⟨a,c,hc,hd,hw.trans (Envelopes.spread s)⟩

end
end DepthReduction.Paper
