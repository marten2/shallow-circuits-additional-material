module

public import DepthReduction.Uniform.TerminalMergePrepWritePhysicalBank

/-! # The source-numbered prefix preceding coherent-write scratch -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

def prepWritePrefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain))) : ℕ :=
  (activeNames s.chain).length + Fintype.card s.spectators.Wire + graphTail h rows +
    Fintype.card (InactiveCutHead rows)

/-- Count the exact end of the cut-head block from the original frame. -/
@[no_expose] def rawPrepWritePrefix (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Query :=
  .addLengths (.addLengths (exteriorGraphTailQuery bound banks oldWidth retiredWidth)
    (inactivePrepHeadCountQuery banks))
    (unusedGraphCountBefore 0 bound banks (graphKeyLimitQuery bound) (graphKeyLimitQuery bound))

set_option maxHeartbeats 650000 in
theorem rawPrepWritePrefix_eval (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (rawPrepWritePrefix bound banks oldWidth retiredWidth).eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      prepWritePrefix s h rows := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  let limit := graphKeyLimitQuery bound
  let unused := fun p : Bool × GraphPort c => Sum.inl (graphControlHead p.1 p.2) ∉ retireRoster rows
  have covers (p : GraphPort c) : graphPortKey old p < limit.eval t 0 :=
    graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 p
  have lower (e : Bool × GraphPort c) :
      factorPositionCode old (.inr (.inl (graphControlHead e.1 e.2))) ≤ graphPortKey old e.2 := by
    obtain ⟨side,p⟩ := e
    cases side
    · exact Nat.left_le_pair _ _
    · exact Nat.right_le_pair _ _
  have count : (unusedGraphCountBefore 0 bound banks limit limit).eval t 0 =
      Fintype.card (InactiveCatalystHead rows) := by
    rw [unusedGraphCountBefore_eval 0 bound banks limit limit c name inj cuts table hd hro bounded rows bankExact 0
      (by simp) covers]
    have same : (Finset.univ.filter fun p : Bool × GraphPort c =>
        unused p ∧ factorPositionCode old (.inr (.inl (graphControlHead p.1 p.2))) < limit.eval t 0) =
        Finset.univ.filter unused := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,(lower p).trans_lt (covers p.2),and_true]
    rw [same,← Fintype.card_subtype]
    exact Fintype.card_congr (inactiveCatalystHeadsFromGraph c rows)
  have both : Fintype.card (InactivePrepHead rows) + Fintype.card (InactiveCatalystHead rows) =
      Fintype.card (InactiveCutHead rows) := by
    have card := Fintype.card_congr (Equiv.sumCompl (fun r : InactiveCutHead rows => isSimplePrepHead r.val = true))
    rw [Fintype.card_sum] at card
    exact card
  change (exteriorGraphTailQuery bound banks oldWidth retiredWidth).eval t 0 +
      (inactivePrepHeadCountQuery banks).eval t 0 + (unusedGraphCountBefore 0 bound banks limit limit).eval t 0 = _
  rw [exteriorGraphTailQuery_eval bound banks oldWidth retiredWidth c name inj cuts table hd hro bounded h rows bankExact retExact,
    inactivePrepHeadCountQuery_eval banks c name inj cuts table rows bankExact,count,oldExact,prepWritePrefix]
  omega

set_option maxHeartbeats 550000 in
theorem prepWriteHead_below_prefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (w : (pairData s.chain J).KinW ⊕ (pairData s.chain J).RecT) :
    (alignedPrepAmbient s h rows order old inj (wl (prepWriteTargetPosition s.chain J w))).val <
      prepWritePrefix s h rows := by
  let x : Res s.chain := .inl ⟨J,(pairData s.chain J).uFEa w⟩
  let before := (resourceRelabel h).symm x
  have wire : resourceRelabel h before = x := (resourceRelabel h).apply_symm_apply x
  by_cases live : x ∈ retireRoster rows
  · have active : resourceRelabel h before ∈ retireRoster rows := wire.symm ▸ live
    change (prepHeadAmbient s h rows order old inj (.inr before)).val < _
    rw [prepHeadAmbient_active s h rows order old inj before active,retireAmbient_fresh_val,
      retireFreshNumbering_active h rows before active]
    letI : DecidableEq (Res s.chain) := Merge.decRes _
    letI : BEq (Res s.chain) := @instBEqOfDecidableEq _ (Merge.decRes _)
    have fit := List.idxOf_lt_length_of_mem active
    unfold prepWritePrefix graphTail endpointTail workspacePrefix
    change (activeNames s.chain).length + Fintype.card s.spectators.Wire + (retireRoster rows).idxOf
      (resourceRelabel h before) < _
    omega
  · have cut : isCutPairHead x = true := by
      rcases w with (⟨⟨m,S,τ,f⟩,s,v⟩ | b | ⟨m,v⟩) <;> rfl
    have inside := (prepHeadNumbering_cover h rows order old inj before).mpr
      ⟨wire.symm ▸ cut,wire.symm ▸ live⟩
    change graphTail h rows ≤ (prepHeadNumbering h rows order old inj before).val ∧
      (prepHeadNumbering h rows order old inj before).val <
        graphTail h rows + Fintype.card (InactiveCutHead rows) at inside
    change (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (prepHeadNumbering h rows order old inj before).val < prepWritePrefix s h rows
    unfold prepWritePrefix
    omega

end

end DepthReduction.Uniform.TerminalMergeReceiver
