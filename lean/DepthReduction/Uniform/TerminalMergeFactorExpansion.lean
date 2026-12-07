module

public import DepthReduction.Uniform.TerminalMergeFactorSlot
public import DepthReduction.Uniform.TerminalMergeFactorHead

/-! # Physical expansion in canonical copy-slot order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge

noncomputable section

private theorem copyWires_slots {c : ActiveChain} (w : PairRes c) :
    copyWires w = (List.finRange ((receivers c w).length-1+1)).map
      (fun i => slotPosition w (finSuccEquiv _ i)) := by
  rw [copyWires,List.finRange_succ,List.map_cons,List.map_map,finSuccEquiv_zero]
  congr 1

private theorem copyWires_relabel_perm {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (w : PairRes c) :
    (copyWires w).Perm ((copyWires w).map (receiverRelabel h)) := by
  let perm := reservedRank (receivers_nodup w) (List.nodup_dedup _) (orderedReceivers_perm h w).symm
  let slot := fun i : Fin ((receivers c w).length-1+1) => slotPosition w (finSuccEquiv _ i)
  have exact i : receiverRelabel h (slot i) = slot (perm i) := by
    change receiverRelabel h (slotPosition w (finSuccEquiv _ i)) = _
    rw [receiverRelabel_slotPosition]
    simp only [receiverSlotPerm,Equiv.trans_apply,Equiv.symm_apply_apply,perm,slot]
  rw [copyWires_slots,List.map_map]
  change ((List.finRange _).map slot).Perm ((List.finRange _).map fun i => receiverRelabel h (slot i))
  simp only [exact]
  simpa only [List.map_map,Function.comp_def] using (perm.map_finRange_perm.map slot).symm

/-- Canonical copy-slot enumeration and the manuscript's transported
substitution have the same polynomial terms at every actual source read. -/
theorem factorSlotPositions_perm {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (s : Sym c)
    (mem : s ∈ banks.flatten.flatten) :
    ((factorSlotPositions h s).map List.singleton).Perm
      (rename (receiverRelabel h) (toPos c s)) := by
  cases s with
  | old a => rfl
  | ret x => rfl
  | recv w d => rfl
  | wire w =>
    have copy := symBanks_wire_not_copied c ((flatten_perm_of_bankPerm h).mem_iff.mp mem)
    simp [factorSlotPositions,toPos,rename,lit,List.singleton,receiverRelabel_head_of_not_copied h w copy]
  | all w =>
    simpa only [factorSlotPositions,toPos,parityPoly,rename,List.map_map,Function.comp_def,
      List.singleton,List.map_cons,List.map_nil] using (copyWires_relabel_perm h w).map List.singleton

private theorem mul_perm {A : Type} {p q p' q' : Poly A} (hp : p.Perm p') (hq : q.Perm q') :
    (mul p q).Perm (mul p' q') := hp.flatMap fun t _ => hq.map (t ++ ·)

private theorem rename_mul {A B : Type} (f : A → B) (p q : Poly A) :
    rename f (mul p q) = mul (rename f p) (rename f q) := by
  simp only [rename,mul,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.map_append]

private theorem rename_subst {A B C : Type} (f : B → C) (σ : A → Poly B) (p : Poly A) :
    rename f (subst σ p) = subst (rename f ∘ σ) p := by
  have product (xs : List (Poly B)) : rename f (prodPoly xs) = prodPoly (xs.map (rename f)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [prodPoly,List.map_cons,rename_mul] at ih ⊢; rw [ih]
  simp only [subst,rename,sum,List.map_flatten,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  exact (product (t.map σ)).trans (by rw [List.map_map]; rfl)

private theorem subst_perm_on_support {A B : Type} (f g : A → Poly B) (p : Poly A)
    (agree : ∀ s ∈ p.flatten, (f s).Perm (g s)) : (subst f p).Perm (subst g p) := by
  have step (t : List A) (supported : ∀ s ∈ t, (f s).Perm (g s)) :
      (prodPoly (t.map f)).Perm (prodPoly (t.map g)) := by
    induction t with
    | nil => rfl
    | cons s t ih =>
      simp only [List.map_cons,prodPoly]
      exact mul_perm (supported s (by simp)) (ih (fun u hit => supported u (by simp [hit])))
  exact (List.Perm.refl p).flatMap fun t mem =>
    step t (fun s present => agree s (List.mem_flatten.mpr ⟨t,mem,present⟩))

/-- The order-independent symbolic meaning of the physical bank expansion.
The ordinary position chart may keep its own order for the all-copy parity. -/
def factorExpandedBanks {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) : List (Poly (Pos c)) :=
  banks.map (subst fun s => (factorSlotPositions h s).map List.singleton)

theorem factorExpandedBanks_perm {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) :
    List.Forall₂ List.Perm (factorExpandedBanks h) (transportedBanks banks h) := by
  rw [factorExpandedBanks,transportedBanks,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro p mem
  rw [rename_subst]
  apply subst_perm_on_support
  intro s present
  obtain ⟨t,ht,hs⟩ := List.mem_flatten.mp present
  exact factorSlotPositions_perm h s (List.mem_flatten.mpr ⟨t,List.mem_flatten.mpr ⟨p,mem,ht⟩,hs⟩)

end

end DepthReduction.Uniform.TerminalMergeReceiver
