module

public import DepthReduction.Uniform.TerminalMergeCutHeadLayout

/-! # The cut-head extension preserves earlier physical addresses -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem cutHeadAmbient_of_endpointPrefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (early : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows) :
    cutHeadAmbient s h rows order old inj (.inr r) = endpointAmbient s h rows old inj (.inr r) := by
  have fixed := graphFreshNumbering_prefix h rows old inj r early
  have inside : (graphFreshNumbering h rows old inj r).val < graphTail h rows := by
    rw [fixed]
    exact early.trans_le (Nat.le_add_right ..)
  exact (cutHeadAmbient_prefix s h rows order old inj r inside).trans (graphAmbient_prefix s h rows old inj r early)

private theorem cutHeadAmbient_of_retirePrefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (early : (retireFreshNumbering h rows r).val < workspacePrefix rows) :
    cutHeadAmbient s h rows order old inj (.inr r) = retireAmbient s h rows (.inr r) := by
  have inside : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows := by
    rw [endpointFreshNumbering_prefix h rows old inj r early]
    exact early.trans_le (Nat.le_add_right ..)
  exact (cutHeadAmbient_of_endpointPrefix s h rows order old inj r inside).trans (endpointAmbient_prefix s h rows old inj r early)

private theorem activeEarly {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) (r : Res c)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    (retireFreshNumbering h rows r).val < workspacePrefix rows := by
  rw [retireFreshNumbering_active h _ r live]
  letI : DecidableEq (Res c) := Merge.decRes c
  letI : BEq (Res c) := @instBEqOfDecidableEq _ (Merge.decRes c)
  exact (List.idxOf_lt_length_of_mem live).trans_le (Nat.le_add_right ..)

theorem cutHeadAmbient_active (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    cutHeadAmbient s h rows order old inj (.inr r) = retireAmbient s h rows (.inr r) :=
  cutHeadAmbient_of_retirePrefix s h rows order old inj r (activeEarly h rows r live)

theorem cutHeadAmbient_retire (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain) (ret : isRetRes s.chain r = true) :
    cutHeadAmbient s h rows order old inj (.inr r) = retireAmbient s h rows (.inr r) := by
  by_cases live : resourceRelabel h r ∈ retireRoster rows
  · exact cutHeadAmbient_active s h rows order old inj r live
  · apply cutHeadAmbient_of_retirePrefix s h rows order old inj r
    have range := retireFreshNumbering_off h rows r live
    dsimp only at range
    have small := range.2.mpr ret
    unfold workspacePrefix
    omega

theorem cutHeadAmbient_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool) :
    cutHeadAmbient s h rows order old inj (.inr (endpointRes s.chain J a work)) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a work)) := by
  let r := endpointRes s.chain J a work
  by_cases live : r ∈ retireRoster rows
  · have early := activeEarly h rows r ((resourceRelabel_endpointRes h J a work).symm ▸ live)
    exact (cutHeadAmbient_of_retirePrefix s h rows order old inj r early).trans (endpointAmbient_prefix s h rows old inj r early).symm
  · let w : InactiveEndpoint h rows := ⟨⟨r,(inactiveEndpoint_iff h rows J a work).2 live⟩,endpointRes_isEndpoint s.chain J a work⟩
    apply cutHeadAmbient_of_endpointPrefix
    have addr := endpointAmbient_inactive s h rows old inj w
    change (activeNames s.chain).length + Fintype.card s.spectators.Wire + (endpointFreshNumbering h rows old inj r).val = _ at addr
    have keyInj : Function.Injective (endpointDescriptor (h := h) (rows := rows) old) :=
      (factorPositionCode_injective old inj).comp
        (Sum.inr_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    have variance := descriptorRank_val _ keyInj w
    have less : (Finset.univ.filter fun q : InactiveEndpoint h rows => endpointDescriptor old q < endpointDescriptor old w).card <
        Fintype.card (InactiveEndpoint h rows) :=
      variance ▸ (descriptorRank _ keyInj w).isLt
    change (endpointFreshNumbering h rows old inj r).val < workspacePrefix rows + Fintype.card (InactiveEndpoint h rows)
    omega

theorem cutHeadAmbient_graphPort (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (p : GraphPort s.chain) :
    cutHeadAmbient s h rows order old inj (.inr (graphPortRes p)) = graphAmbient s h rows old inj (.inr (graphPortRes p)) := by
  apply cutHeadAmbient_prefix
  rw [graphFreshNumbering_port_eq h rows order old inj]
  unfold graphTail
  apply Nat.add_lt_add_left
  rw [← descriptorRank_val _ (graphPortKey_injective old inj)]
  exact (descriptorRank _ (graphPortKey_injective old inj) p).isLt

end

end DepthReduction.Uniform.TerminalMergeReceiver
