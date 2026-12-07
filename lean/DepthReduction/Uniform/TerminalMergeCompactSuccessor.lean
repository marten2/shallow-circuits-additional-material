module

public import DepthReduction.Uniform.TerminalMergeSuccessor
public import DepthReduction.Uniform.TerminalMergeRecursiveRanked

/-! # Compact ranks for an actual raw successor operand

The leading cuts and all bank literals use the same last-occurrence rank.
Only active names occur on the tape. A separate range for inactive names
keeps the typed name map injective for the next merge's existing interface.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalNamedBankEmit TerminalNamedCut
  TerminalOrdinaryElimination

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The active name chart is exactly the original active wire order. -/
def compactMergeName (c : ActiveChain) (name : c.Name → ℕ) (w : c.Name) : ℕ :=
  if w ∈ c.wires then (activeNames c).idxOf w else (activeNames c).length + name w

theorem compactMergeName_active (c : ActiveChain) (name : c.Name → ℕ) (w : c.Register) :
    compactMergeName c name w.val = (activeDepthLayout c w).val := by
  rw [compactMergeName,if_pos w.property,activeDepthLayout_val]

theorem compactMergeName_lt (c : ActiveChain) (name : c.Name → ℕ) (w : c.Register) :
    compactMergeName c name w.val < (activeNames c).length := by
  rw [compactMergeName_active]
  exact (activeDepthLayout c w).isLt

theorem compactMergeName_lt_card (c : ActiveChain) (name : c.Name → ℕ) (w : c.Register) :
    compactMergeName c name w.val < Fintype.card c.Register := by
  have cards := Fintype.card_congr (activeDepthLayout c)
  rw [Fintype.card_fin] at cards
  rw [cards]
  exact compactMergeName_lt c name w

theorem compactMergeName_active_surjective (c : ActiveChain) (name : c.Name → ℕ)
    (i : Fin (activeNames c).length) : ∃ w : c.Register, compactMergeName c name w.val = i.val := by
  refine ⟨(activeDepthLayout c).symm i,?_⟩
  rw [compactMergeName_active,Equiv.apply_symm_apply]

theorem compactMergeName_injective (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) :
    Function.Injective (compactMergeName c name) := by
  intro v w eq
  by_cases hv : v ∈ c.wires <;> by_cases hw : w ∈ c.wires
  · have eqFin : activeDepthLayout c ⟨v,hv⟩ = activeDepthLayout c ⟨w,hw⟩ :=
      Fin.ext ((compactMergeName_active c name ⟨v,hv⟩).symm.trans
        (eq.trans (compactMergeName_active c name ⟨w,hw⟩)))
    exact congrArg Subtype.val ((activeDepthLayout c).injective eqFin)
  · have low := compactMergeName_lt c name ⟨v,hv⟩
    rw [eq,compactMergeName,if_neg hw] at low
    omega
  · have low := compactMergeName_lt c name ⟨w,hw⟩
    rw [← eq,compactMergeName,if_neg hv] at low
    omega
  · simp only [compactMergeName,if_neg hv,if_neg hw,Nat.add_left_cancel_iff] at eq
    exact inj eq

private theorem compactRanks_agree (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) {w : c.Name} (hw : w ∈ c.banks.flatMap List.flatten) :
    compactRanks (encodedBanks c name) (name w) = compactMergeName c name w := by
  have on : w ∈ c.wires := List.mem_toFinset.mpr hw
  rw [compactRanks_encoded c name inj,compactMergeName,if_pos on]

private theorem encodedCuts_known_forRanking (c : ActiveChain) (name : c.Name → ℕ) :
    (encodedCuts c name).flatten ⊆ flatNames (encodedBanks c name) := by
  intro x hx
  rw [flatNames_encodedBanks]
  obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (List.mem_of_mem_filter hw)

/-- Exact ranked output for both parts of any canonical raw operand.
Bank, term, and cut row order and multiplicity are unchanged. -/
theorem rankedBankSerializer_mergeTape (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) :
    rankedBankSerializer.output (mergeTape (encodedCuts c name) (encodedBanks c name)) =
      mergeTape (encodedCuts c (compactMergeName c name)) (encodedBanks c (compactMergeName c name)) := by
  have cut : (encodedCuts c name).map (List.map (compactRanks (encodedBanks c name))) =
      encodedCuts c (compactMergeName c name) := by
    simp only [encodedCuts,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,List.map_map]
    exact List.map_congr_left (fun w hw => compactRanks_agree c name inj (List.mem_of_mem_filter hw))
  have banks : rankedBanks (compactRanks (encodedBanks c name)) (encodedBanks c name) =
      encodedBanks c (compactMergeName c name) := by
    simp only [rankedBanks,encodedBanks,List.map_map]
    apply List.map_congr_left
    intro b hb
    simp only [Function.comp_apply,List.map_map]
    apply List.map_congr_left
    intro term ht
    simp only [Function.comp_apply,List.map_map]
    exact List.map_congr_left (fun w hw => compactRanks_agree c name inj
      (List.mem_flatMap.mpr ⟨b,hb,List.mem_flatten.mpr ⟨term,ht,hw⟩⟩))
  unfold mergeTape
  rw [rankedBankSerializer_withCuts _ _ (encodedCuts_known_forRanking c name),cut,banks]

/-- Feed the actual post-elimination successor through the checked
last-occurrence rank emitter before it can enter the next merge. -/
def rawCompactMergeSuccessor (bound : ℕ) : Transducer :=
  rankedBankSerializer.comp (rawFirstMergeSuccessor bound)

theorem rawCompactMergeSuccessor_output (bound : ℕ) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let child := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    let childName := compactMergeName child (eliminatedName (factorPositionCode old))
    let childCuts := encodedCuts child childName
    (rawCompactMergeSuccessor bound).output t = mergeTape childCuts (encodedBanks child childName) ∧
      CutTable child childName childCuts ∧ IsHD child ∧ NoReadOnly child ∧ DegreeLE child 10 ∧
      Function.Injective childName ∧ ∀ w : child.Register, childName w.val < (activeNames child).length := by
  let old := fun a : s.chain.Register => name a.val
  let child := Elim.elimChain (factorChildChain (factorExpandedBanks h))
  let rawName : child.Name → ℕ :=
    eliminatedName (c := factorChildChain (factorExpandedBanks h)) (factorPositionCode old)
  have nameInj : Function.Injective rawName :=
    eliminatedName_injective (c := factorChildChain (factorExpandedBanks h))
      (factorPositionCode old) (factorPositionCode_injective old (inj.comp Subtype.val_injective))
  obtain ⟨bytes,_,hd,hro,degree⟩ := rawFirstMergeSuccessor_output bound s name inj cuts h symbolic
  have compactInj := compactMergeName_injective child rawName nameInj
  refine ⟨?_,encodedCuts_valid child (compactMergeName child rawName) compactInj hd,hd,hro,degree,compactInj,?_⟩
  · rw [rawCompactMergeSuccessor,Transducer.comp_output,bytes]
    exact rankedBankSerializer_mergeTape child rawName nameInj
  · exact compactMergeName_lt child rawName

theorem rawCompactMergeSuccessor_workspace (bound : ℕ) :
    ∃ C, ∀ n, (rawCompactMergeSuccessor bound).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCompactMergeSuccessor bound).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
