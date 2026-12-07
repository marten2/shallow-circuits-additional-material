module

public import DepthReduction.Uniform.TerminalMergeWorkspaceRank
public import DepthReduction.Uniform.TerminalMergeRetireLayout
public import DepthReduction.Uniform.TerminalMergeFactorHead

/-! # Physical numbering of inactive Bell endpoints

The active prefix and the retire block retain their original physical indices.
The inactive ports and work wires occupy the next block in descriptor order.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- `false` selects the Bell port and `true` selects its work wire. -/
def endpointRes (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) : Res c :=
  match work with
  | false => .inl ⟨J,⟨.port a,rfl⟩⟩
  | true => .inl ⟨J,⟨.work a,rfl⟩⟩

def isEndpointRes (c : ActiveChain) : Res c → Bool
  | .inl ⟨_,⟨.port _,_⟩⟩ | .inl ⟨_,⟨.work _,_⟩⟩ => true
  | _ => false

theorem endpointRes_isEndpoint (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    isEndpointRes c (endpointRes c J a work) = true := by cases work <;> rfl

theorem endpointRes_isRet (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    isRetRes c (endpointRes c J a work) = false := by cases work <;> rfl

theorem endpointRes_code (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (a : ActiveY c J) (work : Bool) :
    factorPositionCode old (.inr (endpointRes c J a work)) =
      Nat.pair 1 (Nat.pair J.val (Nat.pair (if work then 2 else 1) (old a.val))) := by
  cases work <;> rfl

theorem resourceRelabel_endpointRes {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (J : Fin (nPairs c))
    (a : ActiveY c J) (work : Bool) : resourceRelabel h (endpointRes c J a work) = endpointRes c J a work := by
  apply Sum.inr_injective (α := c.Register)
  rw [← receiverRelabel_fresh]
  cases work <;> exact receiverRelabel_head_of_not_copied h _ rfl

/-- The active and retirement regions already fixed by `retireFreshNumbering`. -/
def workspacePrefix {c : ActiveChain} (rows : List (Poly (Pos c))) : ℕ :=
  (retireRoster rows).length + (Fintype.card (RetT c) - ((retireRoster rows).filter (isRetRes c)).length)

abbrev InactiveEndpoint {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) :=
  SelectedSuffix (retireFreshNumbering h rows) (workspacePrefix rows) (isEndpointRes c)

def endpointDescriptor {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (a : InactiveEndpoint h rows) : ℕ :=
  factorPositionCode old (.inr a.val.val)

private theorem endpointDescriptor_injective {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (endpointDescriptor (h := h) (rows := rows) old) :=
  (factorPositionCode_injective old inj).comp
    (Sum.inr_injective.comp (Subtype.val_injective.comp Subtype.val_injective))

/-- A fresh placement which retains the active and retire coordinates and
numbers the inactive Bell wiring without an advised order. -/
@[no_expose] def endpointFreshNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  refineNumberedSuffix (retireFreshNumbering h rows) (workspacePrefix rows) (retireFreshPrefixFits rows)
    (isEndpointRes c) (endpointDescriptor old) (endpointDescriptor_injective old inj)

theorem endpointFreshNumbering_prefix {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (early : (retireFreshNumbering h rows r).val < workspacePrefix rows) :
    endpointFreshNumbering h rows old inj r = retireFreshNumbering h rows r :=
  refineNumberedSuffix_prefix _ _ _ _ _ _ r early

private theorem retirePrefix_lt_of_active {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) (r : Res c)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    (retireFreshNumbering h rows r).val < workspacePrefix rows := by
  rw [retireFreshNumbering_active h _ r live]
  letI : DecidableEq (Res c) := Merge.decRes c
  letI : BEq (Res c) := @instBEqOfDecidableEq _ (Merge.decRes c)
  exact (List.idxOf_lt_length_of_mem live).trans_le (Nat.le_add_right ..)

theorem endpointFreshNumbering_active {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    endpointFreshNumbering h rows old inj r = retireFreshNumbering h rows r := by
  exact endpointFreshNumbering_prefix h rows old inj r (retirePrefix_lt_of_active h rows r live)

theorem endpointFreshNumbering_retire {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (ret : isRetRes c r = true) :
    endpointFreshNumbering h rows old inj r = retireFreshNumbering h rows r := by
  by_cases live : resourceRelabel h r ∈ retireRoster rows
  · exact endpointFreshNumbering_active h rows old inj r live
  · apply endpointFreshNumbering_prefix
    have region := retireFreshNumbering_off h rows r live
    dsimp only at region
    have inside := region.2.mpr ret
    unfold workspacePrefix
    omega

theorem workspacePrefix_le_of_off {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) (r : Res c)
    (off : resourceRelabel h r ∉ retireRoster rows) (notRet : isRetRes c r = false) :
    workspacePrefix rows ≤ (retireFreshNumbering h rows r).val := by
  have region := retireFreshNumbering_off h rows r off
  dsimp only at region
  have no : ¬ (retireFreshNumbering h rows r).val - (retireRoster rows).length <
      Fintype.card (RetT c) - ((retireRoster rows).filter (isRetRes c)).length := by
    intro yes
    have no := region.2.mp yes
    rw [notRet] at no
    contradiction
  unfold workspacePrefix
  omega

theorem inactiveEndpoint_iff {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool) :
    workspacePrefix rows ≤ (retireFreshNumbering h rows (endpointRes c J a work)).val ↔
      endpointRes c J a work ∉ retireRoster rows := by
  let r := endpointRes c J a work
  have fix := resourceRelabel_endpointRes h J a work
  change workspacePrefix rows ≤ (retireFreshNumbering h rows r).val ↔ r ∉ retireRoster rows
  by_cases live : r ∈ retireRoster rows
  · have active : resourceRelabel h r ∈ retireRoster rows := fix.symm ▸ live
    have early := retirePrefix_lt_of_active h rows r active
    exact ⟨fun trail => (Nat.not_le_of_lt early trail).elim, fun absent => (absent live).elim⟩
  · have after := workspacePrefix_le_of_off h rows r (fix.symm ▸ live) (endpointRes_isRet c J a work)
    simp [after,live]

/-- The suffix after the inactive endpoint block remains available for
pair preparation workspace and other unused fresh wires. -/
def endpointTail {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) : ℕ :=
  workspacePrefix rows + Fintype.card (InactiveEndpoint h rows)

theorem endpointTail_fits {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) : endpointTail h rows ≤ Fintype.card (Res c) :=
  refineNumberedSuffix_tailFits (retireFreshNumbering h rows) (workspacePrefix rows) (retireFreshPrefixFits rows)
    (isEndpointRes c) (endpointDescriptor old) (endpointDescriptor_injective old inj)

theorem endpointFreshNumbering_tail {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (off : resourceRelabel h r ∉ retireRoster rows) (notRet : isRetRes c r = false)
    (notEndpoint : isEndpointRes c r = false) : endpointTail h rows ≤ (endpointFreshNumbering h rows old inj r).val :=
  refineNumberedSuffix_after (retireFreshNumbering h rows) (workspacePrefix rows) (retireFreshPrefixFits rows)
    (isEndpointRes c) (endpointDescriptor old) (endpointDescriptor_injective old inj)
    ⟨r,workspacePrefix_le_of_off h rows r off notRet⟩ (by simp [notEndpoint])


def endpointAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (endpointFreshNumbering h rows old inj)).trans finSumFinEquiv

theorem endpointAmbient_prefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (r : Res s.chain) (early : (retireFreshNumbering h rows r).val < workspacePrefix rows) :
    endpointAmbient s h rows old inj (.inr r) = retireAmbient s h rows (.inr r) := by
  change finSumFinEquiv (.inr (endpointFreshNumbering h rows old inj r)) =
    finSumFinEquiv (.inr (retireFreshNumbering h rows r))
  rw [endpointFreshNumbering_prefix h rows old inj r early]

theorem endpointAmbient_inactive (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : InactiveEndpoint h rows) :
    (endpointAmbient s h rows old inj (.inr a.val.val)).val =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + workspacePrefix rows +
        (Finset.univ.filter fun q : InactiveEndpoint h rows => endpointDescriptor old q < endpointDescriptor old a).card := by
  have rank := refineNumberedSuffix_selected (retireFreshNumbering h rows) _ (retireFreshPrefixFits rows)
    (isEndpointRes s.chain) (endpointDescriptor old) (endpointDescriptor_injective old inj) a
  change (activeNames s.chain).length + Fintype.card s.spectators.Wire +
    (endpointFreshNumbering h rows old inj a.val.val).val = _
  rw [show (endpointFreshNumbering h rows old inj a.val.val).val = _ from rank, descriptorRank_val]
  simp only [workspacePrefix,Nat.add_assoc]
  congr 7

end

end DepthReduction.Uniform.TerminalMergeReceiver
