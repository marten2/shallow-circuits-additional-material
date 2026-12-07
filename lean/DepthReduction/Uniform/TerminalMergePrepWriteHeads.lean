module

public import DepthReduction.Uniform.TerminalMergePrepWriteBank
public import DepthReduction.Uniform.TerminalMergeGraphUnusedPosition

/-! # Resolve a write literal's head directly from its source descriptor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A catalyst literal needs only its own factor descriptor. The unused
branch uses the checked graph source scan without supplying a mate edge. -/
@[no_expose] def rawWriteCatalystHeadPosition (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  let start := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let simple := inactivePrepHeadCountQuery banks
  let inactive := Query.arithAt .add (.reindex (.addLengths start simple) (smallQuery 0))
    (unusedGraphCountBefore k bound banks (graphKeyLimitQuery bound) target)
  chooseQuery (mergeNameOccursQuery k banks target)
    (mergeFactorDescriptorPositionQuery k banks oldWidth target) inactive

set_option maxHeartbeats 650000 in
theorem rawWriteCatalystHeadPosition_eval (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (ρ : (pairData s.chain J).CatIdx)
    (w : CatalystSplitting.Reg ((pairData s.chain J).catArity ρ))
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      factorPositionCode (fun x : s.chain.Register => name x.val) (headPos ⟨J,(pairData s.chain J).catRes ρ w⟩)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    (rawWriteCatalystHeadPosition k bound banks oldWidth retiredWidth target).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).catRes ρ w⟩))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun x : s.chain.Register => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let x : Res s.chain := .inl ⟨J,(pairData s.chain J).catRes ρ w⟩
  let start := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let simple := inactivePrepHeadCountQuery banks
  let guard := mergeNameOccursQuery k banks target
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have targetCode : target.eval t r = factorPositionCode old (.inr x) := code
  have test : guard.eval t r = (decide (x ∈ retireRoster rows)).toNat := by
    change (mergeNameOccursQuery k banks target).eval t r = _
    rw [mergeNameOccursQuery_eval k banks target t actual bankExact r room,targetCode,
      decide_eq_decide.mpr (prepHeadBank_mem rows old oldInj x)]
  dsimp only
  rw [rawWriteCatalystHeadPosition,chooseQuery_eval _ _ _ _ _ (test ▸ Bool.toNat_le _),test]
  by_cases live : x ∈ retireRoster rows
  · rw [decide_eq_true live,Bool.toNat_true,ite_eq_left rfl]
    let original := (resourceRelabel h).symm x
    have head : resourceRelabel h original = x := (resourceRelabel h).apply_symm_apply x
    have liveBefore : resourceRelabel h original ∈ retireRoster rows := head.symm ▸ live
    rw [mergeFactorDescriptorPositionQuery_retire_eval k s h rows old oldInj banks oldWidth target t r room
      bankExact oldExact original liveBefore (by rw [head]; exact code)]
    change (retireAmbient s h rows (.inr original)).val =
      (prepHeadAmbient s h rows order old oldInj (.inr original)).val
    rw [prepHeadAmbient_active s h rows order old oldInj original liveBefore]
  · rw [decide_eq_false live,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    obtain ⟨second,edge,same⟩ := graphControlHead_covers_coordinate s.chain J ρ w
    have resource : (Sum.inl (graphControlHead second edge) : Res s.chain) = x := congrArg Sum.inl same
    let q : InactiveCatalystHead rows := inactiveGraphControl second edge (resource.symm ▸ live)
    have qVal : q.val.val = x := resource
    have startExact : start.eval t 0 = oldWidth.eval t 0 + graphTail h rows :=
      exteriorGraphTailQuery_eval bound banks oldWidth retiredWidth s.chain name inj cuts table hd hro bounded h rows bankExact retExact
    have simpleExact : simple.eval t 0 = Fintype.card (InactivePrepHead rows) :=
      inactivePrepHeadCountQuery_eval banks s.chain name inj cuts table rows bankExact
    have exactRank := unusedGraphCountBefore_eval k bound banks (graphKeyLimitQuery bound) target
      s.chain name inj cuts table hd hro bounded rows bankExact r room
      (graphKeyLimitQuery_covers bound s.chain name cuts hd hro bounded r)
    have desc : target.eval t r = inactiveCatalystHeadDescriptor old q := by
      change target.eval t r = factorPositionCode old (.inr q.val.val)
      rw [qVal]
      exact code
    change (start.eval t ((smallQuery 0).eval t r) + simple.eval t ((smallQuery 0).eval t r)) +
      (unusedGraphCountBefore k bound banks (graphKeyLimitQuery bound) target).eval t r =
      ((activeNames s.chain).length + Fintype.card s.spectators.Wire) +
        (prepHeadNumbering h rows order old oldInj ((resourceRelabel h).symm x)).val
    rw [smallQuery_eval,startExact,simpleExact,oldExact,exactRank,desc,
      ← inactiveCatalystHeadRank_from_graph rows old oldInj q,← qVal,
      prepHeadNumbering_catalyst h rows order old oldInj q]
    simp only [Nat.add_assoc]

/-- Dispatch directly on the factor descriptor: tag 3 is a pre-hop
target, and the other write literals are catalyst coordinates. -/
@[no_expose] def rawPrepWriteHeadPosition (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  let tag := firstAt (secondAt (secondAt target))
  chooseQuery (eqQuery tag (smallQuery 3))
    (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth target)
    (rawWriteCatalystHeadPosition k bound banks oldWidth retiredWidth target)

private theorem prepWriteHeadTag_eval (c : ActiveChain) (J : Fin (nPairs c))
    (old : c.Register → ℕ) (w : (pairData c J).KinW ⊕ (pairData c J).RecT) :
    (Nat.unpair (Nat.unpair (Nat.unpair (prepWriteName c J old w)).2).2).1 =
      (match w with | .inl _ => 7 | .inr (.inl _) => 3 | .inr (.inr _) => 5) := by
  rcases w with (⟨⟨m,S,τ,f⟩,s,v⟩ | b | ⟨m,v⟩) <;>
    simp only [prepWriteName,headPos,factorPositionCode,factorPairName,uFEa,uFResFun,
      Function.Embedding.coeFn_mk,kinW,kinWire,factorWireName,pairWireName,Nat.unpair_pair]

set_option maxHeartbeats 650000 in
theorem rawPrepWriteHeadPosition_eval (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (w : (pairData s.chain J).KinW ⊕ (pairData s.chain J).RecT)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      prepWriteName s.chain J (fun x : s.chain.Register => name x.val) w) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    (rawPrepWriteHeadPosition k bound banks oldWidth retiredWidth target).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective)
        (.inr (.inl ⟨J,(pairData s.chain J).uFEa w⟩))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  let P := pairData s.chain J
  let guard := eqQuery (firstAt (secondAt (secondAt target))) (smallQuery 3)
  have keep : guard.eval t r =
      (decide ((match w with | .inl _ => 7 | .inr (.inl _) => 3 | .inr (.inr _) => 5) = 3)).toNat := by
    change (eqQuery (firstAt (secondAt (secondAt target))) (smallQuery 3)).eval t r = _
    rw [eqQuery_eval,firstAt_eval,secondAt_eval,secondAt_eval,smallQuery_eval,code,
      prepWriteHeadTag_eval s.chain J old w]
    rcases w with q | b | x <;> rfl
  dsimp only
  rw [rawPrepWriteHeadPosition,chooseQuery_eval _ _ _ _ _ (keep ▸ Bool.toNat_le _),keep]
  rcases w with (q | b | x)
  · rcases q with ⟨a,w⟩
    simp only [show (7 : ℕ) ≠ 3 by decide,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false]
    exact rawWriteCatalystHeadPosition_eval k bound banks oldWidth retiredWidth target s name inj cuts table hd hro bounded
      h rows order bankExact oldExact retExact r room J (.inr (.inr a)) w code
  · simp only [decide_true,Bool.toNat_true,ite_true]
    exact rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth target s name inj cuts table hd hro bounded
      h rows order bankExact oldExact retExact r room ⟨J,⟨.pre b,rfl⟩⟩ rfl code
  · rcases x with ⟨m,w⟩
    simp only [show (5 : ℕ) ≠ 3 by decide,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false]
    exact rawWriteCatalystHeadPosition_eval k bound banks oldWidth retiredWidth target s name inj cuts table hd hro bounded
      h rows order bankExact oldExact retExact r room J (.inl m) w code

end

end DepthReduction.Uniform.TerminalMergeReceiver
