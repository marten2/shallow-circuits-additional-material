module

public import DepthReduction.Uniform.TerminalMergeRetireEmit
public import DepthReduction.Uniform.TerminalMergeFreshPermutation
public import DepthReduction.Uniform.TerminalMergeCombinedBank
public import DepthReduction.Uniform.TerminalMergeFactorBanks

/-! # Emit the retire-initialization clock from an ordinary circuit -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition CircuitCode TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalSourceOrdinaryFrame
  TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The factor-coded bank stream uses the actual native source emitter. -/
def ordinaryRetireBanks : Transducer := factorPhysicalBanks.comp ordinaryMergedBanks

/-- The offset is the size of the old allocation furnished by the incoming
physical frame. The fresh width and all retire sites come from the source. -/
@[no_expose] def ordinaryRetireLayerSerializer (oldWidth : Query) : Transducer :=
  retireLayerSerializer ordinaryRetireBanks oldWidth (ordinaryFreshWidthQuery ordinaryRetireBanks)
    ordinaryRetiredWidthQuery

private theorem encodeBankOrder {c : ActiveChain} {rows expected : List (Poly (Pos c))}
    (perm : List.Forall₂ List.Perm rows expected) (old : c.Register → ℕ) :
    List.Forall₂ List.Perm
      (encodedBanks (factorChildChain rows) (factorPositionCode old))
      (encodedBanks (factorChildChain expected) (factorPositionCode old)) := by
  change List.Forall₂ List.Perm (rows.map (List.map (List.map (factorPositionCode old))))
    (expected.map (List.map (List.map (factorPositionCode old))))
  induction perm with
  | nil => exact .nil
  | cons one _ rest => exact .cons (one.map _) rest

set_option maxHeartbeats 420000 in
theorem ordinaryRetireLayerSerializer_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (v : Register) (oldWidth : Query)
    (oldExact : oldWidth.eval (Input.ofList (encode p).bits) 0 =
      (activeNames (Elim.elimChain (orderedRelayChain p))).length + Fintype.card v.Wire) :
    let c := Elim.elimChain (orderedRelayChain p)
    let s : RoundState := ⟨c,v⟩
    ∃ (bs : List (Poly (Merge.Sym c))) (h : List.Forall₂ List.Perm bs (symBanks c)),
      (ordinaryRetireLayerSerializer oldWidth).output (Input.ofList (encode p).bits) =
        Input.ofList (putList putGate (sortedBoundaryRow (physicalRetireCut s h (factorExpandedBanks h)))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let s : RoundState := ⟨c,v⟩
  let t := Input.ofList (encode p).bits
  let old : c.Register → ℕ := fun a => eliminatedName wireName a.val
  have inj : Function.Injective old :=
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective).comp Subtype.val_injective
  obtain ⟨bs,h,source⟩ := ordinaryMergedBanks_output p ordinary
  let rows := factorExpandedBanks h
  let names := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have exactBanks : ordinaryRetireBanks.output t = nestedNameTape names := by
    rw [ordinaryRetireBanks,Transducer.comp_output,source]
    exact factorPhysicalBanks_output old inj h
  have order : List.Forall₂ List.Perm names (factorEncodedBanks h old) :=
    encodeBankOrder (factorExpandedBanks_perm h) old
  have fresh := ordinaryFreshWidthQuery_factor_perm_eval p ordinary h old inj ordinaryRetireBanks
    names exactBanks order
  refine ⟨bs,h,?_⟩
  exact retireLayerSerializer_output s h rows old inj ordinaryRetireBanks oldWidth
    (ordinaryFreshWidthQuery ordinaryRetireBanks) ordinaryRetiredWidthQuery t exactBanks oldExact fresh
    (ordinaryRetiredWidthQuery_eval p ordinary)

theorem ordinaryRetireLayerSerializer_workspace (oldWidth : Query) :
    ∃ C, ∀ n, (ordinaryRetireLayerSerializer oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  retireLayerSerializer_workspace ordinaryRetireBanks oldWidth (ordinaryFreshWidthQuery ordinaryRetireBanks)
    ordinaryRetiredWidthQuery

end

end DepthReduction.Uniform.TerminalMergeReceiver
