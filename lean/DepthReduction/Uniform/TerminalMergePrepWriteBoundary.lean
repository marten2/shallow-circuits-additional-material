module

public import DepthReduction.Uniform.TerminalMergePrepHeadPosition
public import DepthReduction.Uniform.TerminalMergePortPrepPre
public import DepthReduction.Uniform.TerminalMergePrepWriteBoundaryShape

/-! # The source-emitted shared-port Hadamard of the coherent write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A position in the global preparation register for the selected pair. -/
def placedPrepWrite (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) : (pairData s.chain J).PWire ↪
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  let pairSlot : (pairData s.chain J).PWire ↪ (Σ I : Fin (nPairs s.chain), (pairData s.chain I).PWire) :=
    ⟨fun q => ⟨J,q⟩,fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  pairSlot.trans ((pairPlace s.chain).trans
    (Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old inj).toEmbedding))

set_option maxHeartbeats 650000 in
theorem prepWritePreHadamard_mem (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (shared : ySide s.chain J a = .y1) :
    Gate.H (alignedPrepAmbient s h rows order old inj (.inr (sharedPortPreRes s.chain J a shared))) ∈
      (((pairData s.chain J).uFProg.headD idle).gates.map
        (Gate.rename (placedPrepWrite s h rows order old inj J))) := by
  let b : (pairData s.chain J).RecT := .inl ⟨a,shared⟩
  have physical : placedPrepWrite s h rows order old inj J (.inl ((pairData s.chain J).uFEa (.inr b))) =
      alignedPrepAmbient s h rows order old inj (.inr (sharedPortPreRes s.chain J a shared)) := rfl
  exact List.mem_map.mpr ⟨_,uFProg_first_H_mem (pairData s.chain J) b,congrArg Gate.H physical⟩

/-- Emit the shared-port target H from its raw coordinates and aligned
preparation head query. The same payload can be used on both boundaries. -/
@[no_expose] def prepWritePreHadamardAt (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) : Transducer :=
  let target := rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode pair wire)
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k target)

set_option maxHeartbeats 550000 in
theorem prepWritePreHadamardAt_output (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (shared : ySide s.chain J a = .y1)
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) i = J.val)
    (aVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) i = name a.val.val) :
    indexedOutput k (prepWritePreHadamardAt bound k banks oldWidth retiredWidth pair wire)
      (mergeTape cuts (encodedBanks s.chain name)) i =
      Input.ofList (putGate (.H ((alignedPrepAmbient s h rows order (fun x : s.chain.Register => name x.val)
        (inj.comp Subtype.val_injective) (.inr (sharedPortPreRes s.chain J a shared))).val))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have code := exteriorPreCode_eval pair wire s.chain old J a shared t i jVal aVal
  have position := rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth _
    s name inj cuts table hd hro degree h rows order bankExact oldExact retExact i room
    ⟨J,⟨.pre ⟨a,shared⟩,rfl⟩⟩ (by rfl) code
  rw [prepWritePreHadamardAt,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,position,Input.append_ofList]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
