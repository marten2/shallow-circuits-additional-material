module

public import DepthReduction.Uniform.TerminalMergeFreshLayout

/-! # Exact copy allocation from the emitted merge banks

Every occupied resource-family slot occurs in some expanded literal.
That includes all copies even if the head was moved to a different
receiver by the emitted bank order.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge TerminalNameFlatten TerminalMergeRecords TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem mul_term {A : Type} {p q : Poly A} {u v : List A}
    (hu : u ∈ p) (hv : v ∈ q) : (u ++ v) ∈ mul p q :=
  List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

private theorem prodPoly_term {A : Type} (ps : List (Poly A))
    (hn : ∀ q ∈ ps, ∃ t, t ∈ q) : ∃ t, t ∈ prodPoly ps := by
  induction ps with
  | nil => exact ⟨[], by simp [prodPoly]⟩
  | cons q qs ih =>
      obtain ⟨u, hu⟩ := hn q List.mem_cons_self
      obtain ⟨v, hv⟩ := ih fun p hp => hn p (List.mem_cons_of_mem _ hp)
      exact ⟨u ++ v, mul_term hu hv⟩

private theorem prodPoly_preserves_occurrence {A : Type} (ps : List (Poly A))
    (hn : ∀ q ∈ ps, ∃ t, t ∈ q) (q : Poly A) (hq : q ∈ ps)
    (u : List A) (hu : u ∈ q) (w : A) (hw : w ∈ u) :
    ∃ t ∈ prodPoly ps, w ∈ t := by
  induction ps with
  | nil => simp at hq
  | cons p ps ih =>
      have nonempty : ∀ z ∈ ps, ∃ t, t ∈ z := fun z hz => hn z (List.mem_cons_of_mem _ hz)
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨v, hv⟩ := prodPoly_term ps nonempty
        exact ⟨u ++ v, mul_term hu hv, List.mem_append_left _ hw⟩
      · obtain ⟨t, ht, hit⟩ := ih nonempty hq
        obtain ⟨v, hv⟩ := hn p List.mem_cons_self
        exact ⟨v ++ t, mul_term hv ht, List.mem_append_right _ hit⟩

private theorem toPos_nonempty {c : ActiveChain} (s : Merge.Sym c) :
    ∃ t, t ∈ Merge.toPos c s := by
  cases s <;> simp [Merge.toPos, lit, parityPoly, Merge.copyWires]

theorem actualReceiver_in_merge {c : ActiveChain} {w : Merge.PairRes c} {d : Merge.Receiver c}
    (hd : d ∈ Merge.receivers c w) : Merge.copyPos w d ∈ (Merge.mergeChain c).wires := by
  obtain ⟨p, hp, u, hu, hrecv⟩ := Merge.mem_receivers.mp hd
  let Q := u.map (Merge.toPos c)
  have hn : ∀ q ∈ Q, ∃ t, t ∈ q := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    exact toPos_nonempty s
  have hq : Merge.toPos c (.recv w d) ∈ Q := List.mem_map_of_mem hrecv
  obtain ⟨t, ht, hw⟩ := prodPoly_preserves_occurrence Q hn _ hq [Merge.copyPos w d]
    (by simp [Merge.toPos, lit]) (Merge.copyPos w d) (by simp)
  have ht' : t ∈ subst (Merge.toPos c) p :=
    List.mem_flatten.mpr ⟨prodPoly Q, List.mem_map_of_mem hu, ht⟩
  have hp' : subst (Merge.toPos c) p ∈ (Merge.mergeChain c).banks := List.mem_map_of_mem hp
  exact (Merge.mergeChain c).mem_wires hp' ht' hw

theorem familySlot_in_merge {c : ActiveChain} (w : Merge.PairRes c)
    (positive : 0 < (Merge.receivers c w).length) (slot : FamilySlot w) :
    slotPosition w slot ∈ (Merge.mergeChain c).wires := by
  let rs := Merge.receivers c w
  let i := (finSuccEquiv (rs.length-1)).symm slot
  have size : rs.length - 1 + 1 = rs.length := Nat.sub_add_cancel positive
  let key : Fin rs.length := Fin.cast size i
  let d := rs.get key
  have hd : d ∈ rs := List.get_mem _ key
  have idx : rs.idxOf d = i.val := (Merge.receivers_nodup w).idxOf_getElem key.val key.isLt
  have eq : Merge.copyPos w d = slotPosition w slot := by
    rw [copyPos_eq_slotPosition hd]
    have cast : (⟨rs.idxOf d, by have := List.idxOf_lt_length_of_mem hd; omega⟩ :
        Fin (rs.length - 1 + 1)) = i := Fin.ext idx
    change slotPosition w (finSuccEquiv _ ⟨rs.idxOf d, _⟩) = _
    rw [cast]
    exact congrArg (slotPosition w) ((finSuccEquiv _).apply_symm_apply slot)
  rw [← eq]
  exact actualReceiver_in_merge hd

theorem copyWire_in_transported {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Merge.Copy c) :
    Sum.inr (Sum.inr (Sum.inl w)) ∈ (transportedChain bs h).wires := by
  obtain ⟨w,k⟩ := w
  let slot := (receiverSlotPerm h w).symm (some k)
  have pos : 0 < (Merge.receivers c w).length := by have := k.isLt; omega
  change slotPosition w (some k) ∈ (transportedChain bs h).wires
  rw [← (receiverSlotPerm h w).apply_symm_apply (some k), ← receiverRelabel_slotPosition,
    transported_wires]
  exact familySlot_in_merge w pos slot

private theorem copyTag_pos {c : ActiveChain} (old : c.Register → ℕ) (p : Merge.Pos c) :
    hasMergeTag false 2 (positionCode old p) = true ↔
      ∃ k : Merge.Copy c, p = .inr (.inr (.inl k)) := by
  rcases p with a | w | ⟨w,k⟩ | r | s <;> simp [positionCode, hasMergeTag]

/-- The emitted layer contains precisely one distinct tag-2 name for
each allocated copy wire. It can contain any number of repeated reads. -/
theorem activeCopyNames_card {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) :
    ((flatNames ((transportedBanks bs h).map (encodePosPoly old))).filter (hasMergeTag false 2)).dedup.length =
      Fintype.card (Merge.Copy c) := by
  classical
  let d := transportedChain bs h
  let names := flatNames (encodedBanks d (positionCode old))
  let e : Merge.Copy c ↪ ℕ :=
    ⟨fun k => positionCode old (.inr (.inr (.inl k))),
      fun _ _ he => by
        have eq := positionCode_injective old inj he
        simpa only [Sum.inr.injEq, Sum.inl.injEq] using eq⟩
  rw [← transportedBanks_encoded h old]
  change (names.filter (hasMergeTag false 2)).dedup.length = _
  have chart : (names.filter (hasMergeTag false 2)).toFinset = Finset.univ.map e := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, ht⟩
      unfold names at ha
      rw [flatNames_encodedBanks] at ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, rfl⟩ := (copyTag_pos old p).mp ht
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      have mem : Sum.inr (Sum.inr (Sum.inl k)) ∈ d.banks.flatMap List.flatten :=
        List.mem_toFinset.mp (copyWire_in_transported h k)
      refine ⟨?_, (copyTag_pos old _).mpr ⟨k, rfl⟩⟩
      unfold names
      rw [flatNames_encodedBanks]
      exact List.mem_map_of_mem mem
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup, chart,
    Finset.card_map, Finset.card_univ]

/-- A source-derived copy width, computed without a copied-wire table. -/
theorem emittedCopyWidth {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (input : Input)
    (bankExact : banks.output input =
      nestedNameTape ((transportedBanks bs h).map (encodePosPoly old))) :
    (mergeTagCount false 2 banks).eval input 0 = Fintype.card (Merge.Copy c) := by
  rw [mergeTagCount_eval _ _ banks input _ bankExact, activeCopyNames_card h old inj]

end

end DepthReduction.Uniform.TerminalMergeReceiver
