module

public import DepthReduction.Uniform.TerminalMergeFactorActiveRank
public import DepthReduction.Uniform.TerminalMergeFactorRecursion

/-! # The fresh wire order of the actual emitted rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge TerminalInput TerminalMergeRecords TerminalNameFlatten

noncomputable section

open scoped Classical

set_option backward.isDefEq.respectTransparency false

def retireRoster {c : ActiveChain} (rows : List (Poly (Pos c))) : List (Res c) :=
  (activeNames (factorChildChain rows)).filterMap freshPart

theorem retireRoster_nodup {c : ActiveChain} (rows : List (Poly (Pos c))) :
    (retireRoster rows).Nodup := by
  unfold retireRoster activeNames
  apply (List.nodup_dedup _).filterMap
  intro a b x ha hb
  cases a <;> cases b <;> simp [freshPart] at ha hb ⊢
  exact ha.trans hb.symm

private theorem roster_mem {c : ActiveChain} (rows : List (Poly (Pos c))) (w : Res c) :
    w ∈ retireRoster rows ↔ (Sum.inr w : Pos c) ∈ (factorChildChain rows).wires := by
  rw [← activeNames_mem]
  simp only [retireRoster,List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,e⟩
    cases p <;> simp [freshPart] at e
    case inr p => subst p; exact hp
  · intro present
    exact ⟨.inr w,present,rfl⟩

theorem retireRoster_mem_of_transport {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) (w : Res c) :
    resourceRelabel h w ∈ retireRoster rows ↔ (Sum.inr w : Pos c) ∈ (mergeChain c).wires := by
  rw [roster_mem,← receiverRelabel_fresh,← transported_wires h (Sum.inr w)]
  change receiverRelabel h (.inr w) ∈ (rows.flatMap List.flatten).toFinset ↔
    receiverRelabel h (.inr w) ∈ ((transportedBanks bs h).flatMap List.flatten).toFinset
  simp only [List.mem_toFinset,List.flatMap_def,← List.flatten_flatten]
  exact (flatten_perm_of_bankPerm order).mem_iff

private theorem filterDedup (f : ℕ → Bool) (xs : List ℕ) :
    (xs.filter f).dedup = xs.dedup.filter f := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : f x = true <;> by_cases hx : x ∈ t <;> simp [List.mem_filter,h,hx,ih]

theorem retireRoster_codes {c : ActiveChain} (rows : List (Poly (Pos c))) (old : c.Register → ℕ)
    (inj : Function.Injective old) :
    ((flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter
      (hasMergeTag true 0)).dedup =
      (retireRoster rows).map (fun w => factorPositionCode old (.inr w)) := by
  rw [flatNames_encodedBanks,filterDedup,List.dedup_map_of_injective (factorPositionCode_injective old inj)]
  change ((activeNames (factorChildChain rows)).map (factorPositionCode old)).filter
      (hasMergeTag true 0) = _
  unfold retireRoster
  generalize activeNames (factorChildChain rows) = ws
  induction ws with
  | nil => rfl
  | cons a t ih =>
    rcases a with a | w | ⟨w,j⟩ | b | x <;> simp [factorPositionCode,freshPart,hasMergeTag,ih]

end

end DepthReduction.Uniform.TerminalMergeReceiver
