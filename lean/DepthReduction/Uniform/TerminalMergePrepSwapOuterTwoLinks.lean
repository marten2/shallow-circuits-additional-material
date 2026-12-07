module

public import DepthReduction.Uniform.TerminalMergePrepSwapBellAction

/-! # The right-bank links of the outer controlled swap -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def swapPairResource {c : ActiveChain} (J : Fin (nPairs c)) : (pairData c J).Res ↪ Res c :=
  ⟨fun x => .inl ⟨J,x⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

/-- One actual singleton scatter gate from `ControlledSwap.links`, with the
same placements as the padded outer-swap links. -/
def manuscriptOuterLinkGate {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (J : Fin (nPairs c)) (d : (pairData c J).OuterPair) : Gate (Fin N) :=
  let P := pairData c J.val
  letI : DecidableEq P.Y := P.decY
  letI : DecidableEq P.OuterPair := P.outerPairDec
  let e := (Equiv.sumComm P.OuterPair (P.OuterCtl ⊕ P.OuterPair)).toEmbedding.trans
    (P.outerEa.trans ((swapPairResource J).trans place))
  (Scatter.gate (rightTarget (C := P.OuterCtl) (D := P.OuterPair)) d).rename e

private theorem targetIsSingleton {C D : Type} [DecidableEq C] [DecidableEq D]
    [Fintype C] [Fintype D] (d : D) :
    Scatter.targets (rightTarget (C := C) (D := D)) d = {Sum.inr (Sum.inr d)} := by
  ext x
  rcases x with (a | a | a) <;> simp [Scatter.targets,rightTarget]

/-- At each right-bank site the source clock copies the high endpoint to the
low endpoint. The exact action is unchanged by emitting a native CNOT in place
of the singleton fanout. -/
theorem outerTwoLinkGate_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (p : PrepBellSite c) (ψ : Ket (Fin N)) :
    (prepOuterPairGate place false true p).act ψ =
      (manuscriptOuterLinkGate place p.1 (.inr p.2)).act ψ := by
  rcases p with ⟨J,d⟩
  let P := pairData c J.val
  let : DecidableEq P.Y := P.decY
  let : DecidableEq P.OuterPair := P.outerPairDec
  let dd : P.OuterPair := .inr d
  let e := (Equiv.sumComm P.OuterPair (P.OuterCtl ⊕ P.OuterPair)).toEmbedding.trans
    (P.outerEa.trans ((swapPairResource J).trans place))
  change (fun x => ψ (flipTargets (e (.inl dd)) {e (.inr (.inr dd))} x)) =
    fun x => ψ (flipTargets (e (.inl dd)) ((Scatter.targets rightTarget dd).map e) x)
  rw [targetIsSingleton,Finset.map_singleton]

/-- The right-bank half of one manuscript outer-swap link clock, on the full
ambient register. Every other logical or scratch wire may be dirty. -/
def manuscriptOuterTwoLinks {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) : List (Gate (Fin N)) :=
  ((Finset.univ : Finset (PrepBellSite c)).toList).map (fun p => manuscriptOuterLinkGate place p.1 (.inr p.2))

theorem physicalOuterTwoLinks_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (bound stride : ℕ)
    (arity : ∀ J : Fin (nPairs c), ∀ m : (pairData c J).T2, (pairData c J).k2 m ≤ bound)
    (fit : ∀ J : Fin (nPairs c), (pairData c J).D2.length ≤ stride) (ψ : Ket (Fin N)) :
    run [physicalPrepOuterPairLayer place bound stride false true] ψ =
      sweep (manuscriptOuterTwoLinks place) ψ := by
  let src := prepBellRoster c bound stride
  let dst := (Finset.univ : Finset (PrepBellSite c)).toList
  let gate := prepOuterPairGate place false true
  let actual (p : PrepBellSite c) := manuscriptOuterLinkGate place p.1 (.inr p.2)
  change sweep (src.map gate) ψ = sweep (dst.map actual) ψ
  rw [copySweep_perm ((prepBellRoster_perm c bound stride arity fit).map gate)
    (physicalPrepOuterPairLayer place bound stride false true).disjoint ψ]
  have eq (sites : List (PrepBellSite c)) (φ : Ket (Fin N)) :
      sweep (sites.map gate) φ = sweep (sites.map actual) φ := by
    induction sites generalizing φ with
    | nil => rfl
    | cons p tail ih =>
      change sweep (tail.map gate) ((prepOuterPairGate place false true p).act φ) =
        sweep (tail.map actual) ((manuscriptOuterLinkGate place p.1 (.inr p.2)).act φ)
      rw [outerTwoLinkGate_action place p φ]
      exact ih _
  exact eq dst ψ

/-- The raw right-bank link row is emitted with reversed source positions
using the checked right-bank rectangle. -/
@[no_expose] def rawOuterTwoLinkRow (bound : ℕ) (oldWidth : Query) : Transducer :=
  prepOuterPairRowSerializer false true bound (rawExteriorBanks bound) oldWidth retiredWidthQuery

theorem rawOuterTwoLinkRow_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h)
      old (inj.comp Subtype.val_injective)).toEmbedding
    let l := physicalPrepOuterPairLayer place bound (t.length+1) false true
    (rawOuterTwoLinkRow bound oldWidth).output t = Input.ofList (putList putGate (l.gates.map GateCode.encode)) ∧
      ∀ ψ, run [l] ψ = sweep (manuscriptOuterTwoLinks place) ψ := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  refine ⟨prepOuterPairRowSerializer_output false true bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro
    bounded h rows order bankExact oldExact (retiredWidthQuery_eval c name inj cuts table),?_⟩
  intro ψ
  apply physicalOuterTwoLinks_action
  · exact fun J => Width.k2_le bounded J.val
  · intro J
    exact (allocationBank_fits true c name cuts hd hro J.val).trans (Nat.le_succ _)

theorem rawOuterTwoLinkRow_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawOuterTwoLinkRow bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawOuterTwoLinkRow bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
