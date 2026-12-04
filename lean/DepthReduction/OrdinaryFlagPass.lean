module

public import DepthReduction.OrdinaryFlag
public import DepthReduction.FlaggedSeed

/-! # A bounded-arity input pass for flagged restoration -/

@[expose] public section
namespace DepthReduction.Paper.Composition.OrdinaryFlagPass
open Circuit NativeBank Seed.Native.Spatial
noncomputable section

variable (p : Program (Fin n))

/-- The numbered flagged source uses one clean scratch qubit per input wire.
All gates belong to the encoded source, so both exterior programs are empty. -/
def pass : Pass (flagged OrdinaryFlag.label p) (source (OrdinaryFlag.program p)) where
  resource := ⟨Fin n,inferInstance,inferInstance⟩
  layout := OrdinaryFlag.number n
  prep := []
  before := []
  after := []
  transcript := basis fun _ => false
  correct φ := by
    change run (OrdinaryFlag.program p) (relabel (OrdinaryFlag.number n) (tensor φ (basis fun _ => false))) =
      relabel (OrdinaryFlag.number n) (tensor (FlagEncoding.action OrdinaryFlag.label p φ) (basis fun _ => false))
    rw [OrdinaryFlag.program,rename_run]
    apply congrArg (relabel (OrdinaryFlag.number n))
    exact (congrArg (run (OrdinaryFlag.compile p)) (clean_tensor (A := Fin n) φ).symm).trans
      ((OrdinaryFlag.compile_exact p φ).trans (clean_tensor (A := Fin n) _))

theorem cliffords : (pass p).cliffords :=
  ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩

theorem preparation : depth (pass p).prep = 0 := rfl

/-- Instantiate the spatial seed and all its quantitative bookkeeping on
the source with reusable flag scratch. -/
theorem reduction (branches : ∀ j : Fin (FlaggedSeed.rounds (OrdinaryFlag.program p)),
    (RoundState.advance^[j.val] (roundState (OrdinaryFlag.program p))).BasisBranches) :
    let q := OrdinaryFlag.program p
    let c := ActiveChain.generated q
    let size := 12*c.sites + Fintype.card (OrdinaryFlag.Ambient n) +
      Fintype.card (Fresh (Fintype.card (OrdinaryFlag.Ambient n)) q.length) + pairingSpace (roundState q).chain
    ∃ (a : Register) (program : Program (Fin n ⊕ a.Wire)), Clean program (run p) ∧
      depth program ≤ FlaggedSeed.roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ 205*size + 258*size^2 + 25*c.sites :=
  FlaggedSeed.from_encoded OrdinaryFlag.label p _ (pass p) (cliffords p) (Nat.zero_le _) branches

end
end DepthReduction.Paper.Composition.OrdinaryFlagPass
