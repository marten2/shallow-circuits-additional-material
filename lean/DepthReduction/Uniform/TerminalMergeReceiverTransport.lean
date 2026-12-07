module

public import DepthReduction.Uniform.TerminalMergeReceiverOrder
public import DepthReduction.Manuscript.MainAuxIncidence

/-! # Receiver positions under ordered bank transport

A per-bank term permutation can change which destination uses the head of a
receiver family. This file records the corresponding wire permutation and its
exact effect on the position names and cuts.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge

/-- The receiver order obtained by scanning the emitted banks. -/
noncomputable def orderedReceivers {c : ActiveChain} (banks : List (Poly (Merge.Sym c)))
    (w : Merge.PairRes c) : List (Merge.Receiver c) :=
  (banks.flatten.flatten.filterMap (Merge.recvOf c w)).dedup

theorem flatten_perm_of_bankPerm {α : Type} {p q : List (Poly α)}
    (h : List.Forall₂ List.Perm p q) : p.flatten.flatten.Perm q.flatten.flatten := by
  apply List.Perm.flatten
  induction h with
  | nil => exact List.Perm.nil
  | cons hm _ ih => exact hm.append ih

theorem orderedReceivers_perm {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (w : Merge.PairRes c) :
    (orderedReceivers banks w).Perm (Merge.receivers c w) :=
  ((flatten_perm_of_bankPerm h).filterMap (Merge.recvOf c w)).dedup

def listRankEquiv {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup) :
    Fin l.length ≃ {d // d ∈ l} where
  toFun i := ⟨l.get i, List.mem_iff_get.mpr ⟨i, rfl⟩⟩
  invFun d := ⟨l.idxOf d.val, List.idxOf_lt_length_of_mem d.property⟩
  left_inv i := Fin.ext (h.idxOf_getElem i.val i.isLt)
  right_inv d := Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem d.property))

/-- A record has at least one slot, even when it has no receivers. For a
nonempty receiver list, slot `i` is the receiver at index `i`. -/
def reservedRank {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : l.Perm r) :
    Equiv.Perm (Fin (l.length - 1 + 1)) :=
  if hn : 0 < l.length then
    (finCongr (Nat.sub_add_cancel hn)).trans <|
      (listRankEquiv l hl).trans <|
      (Equiv.subtypeEquivRight fun _ => h.mem_iff).trans <|
      (listRankEquiv r hr).symm.trans <|
      finCongr (by have := h.length_eq; omega)
  else Equiv.refl _

theorem reservedRank_idxOf {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : l.Perm r) {d : α} (hd : d ∈ l) :
    (reservedRank hl hr h ⟨l.idxOf d, by have := List.idxOf_lt_length_of_mem hd; omega⟩).val =
      r.idxOf d := by
  have hlt := List.idxOf_lt_length_of_mem hd
  have hn : 0 < l.length := by omega
  have hv : l[l.idxOf d] = d := List.getElem_idxOf hlt
  simp [reservedRank, hn, listRankEquiv, hv]

/-- The head is slot zero and the copies are slots one onward. -/
abbrev FamilySlot {c : ActiveChain} (w : Merge.PairRes c) :=
  Option (Fin ((Merge.receivers c w).length - 1))

noncomputable def receiverSlotPerm {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (w : Merge.PairRes c) :
    Equiv.Perm (FamilySlot w) :=
  (finSuccEquiv _).symm.trans <|
    (reservedRank (Merge.receivers_nodup w) (List.nodup_dedup _)
      (orderedReceivers_perm h w).symm).trans (finSuccEquiv _)

def posFamilyChart (c : ActiveChain) :
    Merge.Pos c ≃ c.Register ⊕ (Σ w : Merge.PairRes c, FamilySlot w) ⊕
      Merge.RetT c ⊕ Merge.PassScratch c where
  toFun
    | .inl a => .inl a
    | .inr (.inl w) => .inr (.inl ⟨w, none⟩)
    | .inr (.inr (.inl ⟨w, k⟩)) => .inr (.inl ⟨w, some k⟩)
    | .inr (.inr (.inr x)) => .inr (.inr x)
  invFun
    | .inl a => .inl a
    | .inr (.inl ⟨w, none⟩) => Merge.headPos w
    | .inr (.inl ⟨w, some k⟩) => Merge.copyAt w k
    | .inr (.inr x) => .inr (.inr (.inr x))
  left_inv := by rintro (a | w | ⟨w,k⟩ | x) <;> rfl
  right_inv := by rintro (a | ⟨w, _ | k⟩ | x) <;> rfl

/-- Relabel within each receiver family by the emitted bank scan order.
The old register, terminal targets and private scratch stay fixed. -/
noncomputable def receiverRelabel {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    Equiv.Perm (Merge.Pos c) :=
  (posFamilyChart c).trans <|
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.sigmaCongrRight
      (receiverSlotPerm h)) (Equiv.refl _))).trans (posFamilyChart c).symm

theorem receiverRelabel_cut {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (b : ℕ) (v : Merge.Pos c) :
    Merge.mergeCut c b (receiverRelabel h v) = Merge.mergeCut c b v := by
  rcases v with a | w | ⟨w,k⟩ | x
  · rfl
  · change (Merge.mergeCut c b ((posFamilyChart c).symm
      (.inr (.inl ⟨w, receiverSlotPerm h w none⟩)))) = _
    cases hs : receiverSlotPerm h w none with
    | none => rfl
    | some l => simp [Merge.mergeCut, posFamilyChart, Equiv.symm, Merge.copyAt,
        Merge.Inc.readSet_of_copy l]
  · change (Merge.mergeCut c b ((posFamilyChart c).symm
      (.inr (.inl ⟨w, receiverSlotPerm h w (some k)⟩)))) = _
    cases hs : receiverSlotPerm h w (some k) with
    | none => simp [Merge.mergeCut, posFamilyChart, Equiv.symm, Merge.headPos, Merge.copyAt,
        Merge.Inc.readSet_of_copy k]
    | some l => rfl
  · rfl

/-- Interpret a family slot as a physical wire. -/
def slotPosition {c : ActiveChain} (w : Merge.PairRes c) : FamilySlot w → Merge.Pos c
  | none => Merge.headPos w
  | some k => Merge.copyAt w k

theorem receiverRelabel_slotPosition {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (w : Merge.PairRes c)
    (s : FamilySlot w) :
    receiverRelabel h (slotPosition w s) = slotPosition w (receiverSlotPerm h w s) := by
  cases s with
  | none =>
      change (posFamilyChart c).symm (.inr (.inl ⟨w, receiverSlotPerm h w none⟩)) = _
      cases receiverSlotPerm h w none <;> rfl
  | some k =>
      change (posFamilyChart c).symm (.inr (.inl ⟨w, receiverSlotPerm h w (some k)⟩)) = _
      cases receiverSlotPerm h w (some k) <;> rfl

theorem slotPosition_name {c : ActiveChain} (old : c.Register → ℕ)
    (w : Merge.PairRes c) (i : Fin ((Merge.receivers c w).length - 1 + 1)) :
    positionName old (slotPosition w (finSuccEquiv _ i)) =
      some (copyName (pairName old w) (Merge.receivers c w).length i.val) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · rw [finSuccEquiv_zero]
    simp [slotPosition, positionName, Merge.headPos, copyName]
  · rw [finSuccEquiv_succ]
    simp [slotPosition, positionName, Merge.copyAt, copyName, k.isLt]

theorem copyPos_eq_slotPosition {c : ActiveChain} {w : Merge.PairRes c}
    {d : Merge.Receiver c} (hd : d ∈ Merge.receivers c w) :
    Merge.copyPos w d = slotPosition w (finSuccEquiv _
      ⟨(Merge.receivers c w).idxOf d,
        by have := List.idxOf_lt_length_of_mem hd; omega⟩) := by
  generalize hi : (⟨(Merge.receivers c w).idxOf d,
        by have := List.idxOf_lt_length_of_mem hd; omega⟩ :
        Fin ((Merge.receivers c w).length - 1 + 1)) = i
  have hv := congrArg Fin.val hi
  change (Merge.receivers c w).idxOf d = i.val at hv
  unfold Merge.copyPos
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · simp [hv, slotPosition, finSuccEquiv_zero]
  · simp [hv, slotPosition, finSuccEquiv_succ, k.isLt]

/-- Each actual receiver reads the slot given by its rank in the emitted
bank order. The family count and its physical allocation stay the same. -/
theorem receiverRelabel_copyName {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (old : c.Register → ℕ)
    {w : Merge.PairRes c} {d : Merge.Receiver c} (hd : d ∈ Merge.receivers c w) :
    positionName old (receiverRelabel h (Merge.copyPos w d)) =
      some (copyName (pairName old w) (orderedReceivers banks w).length
        ((orderedReceivers banks w).idxOf d)) := by
  rw [copyPos_eq_slotPosition hd, receiverRelabel_slotPosition]
  unfold receiverSlotPerm
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, slotPosition_name,
    (orderedReceivers_perm h w).length_eq]
  congr 2
  exact reservedRank_idxOf (Merge.receivers_nodup w) (List.nodup_dedup _)
    (orderedReceivers_perm h w).symm hd

/-- The relabeling acts on the actual substitution for every emitted term,
including reads of the former head. The new term order is kept literally. -/
noncomputable def transportedBanks {c : ActiveChain} (banks : List (Poly (Merge.Sym c)))
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) : List (Poly (Merge.Pos c)) :=
  banks.map fun p => rename (receiverRelabel h) (subst (Merge.toPos c) p)

theorem transportedBanks_perm {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    List.Forall₂ List.Perm (transportedBanks banks h)
      ((Merge.mergeBanks c).map (rename (receiverRelabel h))) := by
  unfold transportedBanks Merge.mergeBanks
  rw [List.map_map]
  let e := receiverRelabel h
  have step {xs ys : List (Poly (Merge.Sym c))} (hp : List.Forall₂ List.Perm xs ys) :
      List.Forall₂ List.Perm
        (xs.map fun p => rename e (subst (Merge.toPos c) p))
        (ys.map fun p => rename e (subst (Merge.toPos c) p)) := by
    induction hp with
    | nil => exact List.Forall₂.nil
    | cons hm _ ih =>
        apply List.Forall₂.cons _ ih
        simpa only [rename, subst, Bank.sum] using
          ((hm.map (fun t : List (Merge.Sym c) => prodPoly (t.map (Merge.toPos c)))).flatten.map
            (List.map e))
  exact step h

/-- The actual ordered child banks have the same cut test at every physical
wire. They can therefore supply the next pass without forgetting their order. -/
noncomputable def transportedChain {c : ActiveChain} (banks : List (Poly (Merge.Sym c)))
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) : ActiveChain :=
  ⟨Merge.Pos c, transportedBanks banks h, Merge.mergeCut c⟩

theorem transportedBanks_length {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    (transportedBanks banks h).length = (Merge.mergeBanks c).length := by
  simpa only [List.length_map] using (transportedBanks_perm h).length_eq

theorem transportedBanks_at {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) {j : ℕ} {p : Poly (Merge.Pos c)}
    (hp : (transportedBanks banks h)[j]? = some p) :
    ∃ q, (Merge.mergeBanks c)[j]? = some q ∧ p.Perm (rename (receiverRelabel h) q) := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hp
  have hk : j < (Merge.mergeBanks c).length := by
    simpa only [transportedBanks_length h] using hj
  refine ⟨(Merge.mergeBanks c)[j], List.getElem?_eq_getElem hk, ?_⟩
  have hh := (transportedBanks_perm h).get hj
    (by simpa only [List.length_map] using hk)
  simpa only [List.get_eq_getElem, List.getElem_map, he] using hh

theorem transportedChain_IsHD {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    IsHD (transportedChain banks h) where
  unique a i j hi hj := (Merge.merge_IsHD c).unique a i j hi hj
  inRange a i hi := by
    change 1 ≤ i ∧ i ≤ (transportedBanks banks h).length
    rw [transportedBanks_length h]
    exact (Merge.merge_IsHD c).inRange a i hi
  local' := by
    intro j p hp t ht w hw b hb
    obtain ⟨q, hq, hperm⟩ := transportedBanks_at h hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp ht)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    change Merge.mergeCut c b (receiverRelabel h a) = true at hb
    rw [receiverRelabel_cut] at hb
    exact (Merge.merge_IsHD c).local' j q hq u hu a ha b hb

theorem transportedChain_degree {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) :
    DegreeLE (transportedChain banks h) 10 := by
  intro p hp t ht
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨q, hq, hperm⟩ := transportedBanks_at h (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)
  exact degree_rename (Merge.merge_degree c q (List.mem_of_getElem? hq)) t (hperm.mem_iff.mp ht)

/-- Term permutations preserve the XOR of all monomials, including
repeated monomials. -/
theorem eval_eq_of_perm {α : Type} {p q : Poly α} (h : p.Perm q) (x : α → Bool) :
    eval p x = eval q x := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
      simp only [eval, List.foldr_cons] at ih ⊢
      rw [ih]
  | swap a b p =>
      simp only [eval, List.foldr_cons]
      rw [Bool.xor_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The child bank's phase predicate agrees exactly with the manuscript
bank on the relabeled assignment. -/
theorem transportedBanks_eval_at {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) {j : ℕ} {p : Poly (Merge.Pos c)}
    (hp : (transportedBanks banks h)[j]? = some p) (x : Merge.Pos c → Bool) :
    ∃ q, (Merge.mergeBanks c)[j]? = some q ∧
      eval p x = eval q (x ∘ receiverRelabel h) := by
  obtain ⟨q, hq, hperm⟩ := transportedBanks_at h hp
  exact ⟨q, hq, (eval_eq_of_perm hperm x).trans (eval_rename _ _ _)⟩

/-- Exact order on the emitted child bank names after transporting the source
substitution. Family head reads and all-copy parity follow the same relabel. -/
theorem transportedBanks_named {c : ActiveChain} {banks : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm banks (Merge.symBanks c)) (old : c.Register → ℕ) :
    (transportedBanks banks h).map (encodePosPoly old) =
      banks.map (subst fun s => encodePosPoly old (rename (receiverRelabel h) (Merge.toPos c s))) := by
  have renameSubst (σ : Merge.Sym c → Poly (Merge.Pos c)) (p : Poly (Merge.Sym c)) :
      rename (receiverRelabel h) (subst σ p) =
        subst (fun s => rename (receiverRelabel h) (σ s)) p := by
    -- Relabeling commutes with the list operations defining substitution.
    have hm (p q : Poly (Merge.Pos c)) :
        rename (receiverRelabel h) (mul p q) =
          mul (rename (receiverRelabel h) p) (rename (receiverRelabel h) q) := by
      simp only [rename, mul, List.map_flatMap, List.flatMap_map, List.map_map,
        Function.comp_def, List.map_append]
    have hf (ps : List (Poly (Merge.Pos c))) :
        rename (receiverRelabel h) (prodPoly ps) =
          prodPoly (ps.map (rename (receiverRelabel h))) := by
      induction ps with
      | nil => rfl
      | cons q qs ih =>
          simp only [prodPoly, hm, List.map_cons] at ih ⊢
          rw [ih]
    simp only [rename, subst, Bank.sum, List.map_flatten, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro t _
    simpa only [rename, List.map_map, Function.comp_def] using hf (t.map σ)
  unfold transportedBanks
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  change encodePosPoly old (rename (receiverRelabel h) (subst (Merge.toPos c) p)) = _
  rw [renameSubst, encodePosPoly_subst]

end DepthReduction.Uniform.TerminalMergeReceiver
