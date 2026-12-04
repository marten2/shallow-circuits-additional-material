module

public import DepthReduction.Manuscript.MainAuxBlock
public import DepthReduction.Manuscript.MergePass

/-! # The incidence half of `lem:count` (`a' ≤ K a^4`)

arXiv v1, counting.tex, `lem:count` ("a' ≤ K a^4"),
proof: "Register partition and copies" and the six wire cases

A wire `x` of the merged chain creates adjacency only if it is read on both
sides of its Hadamard layer. The cut wires of `Y'_{K+1}` are the record wires
of pair `K` (`κ_1, κ_2, κ_in, W_1^{pre}, W_lab`), their destination-specific
copies, and the terminal targets of pair `K-1` (`mergeCut`). For each such
`x` the monomials of merged blocks `K` and `K+1` containing it are counted
(`MainAuxBlock`, `MainAuxNext`):

* in block `K` (`D_combined^{(K)}`): `≤ B^40 a^4` (`hits_own_le`);
* in block `K+1`, through the unique receiver `d` of the copy `x`
  (`copyPos_injective`):
  - `d` an old edge `(M_1^{(K)}, M_2^{(K)})` (a literal of an inner factor
    of `M_2`), or `x` an inner coordinate of a factor of `M_2`: the
    `m_2`-local bound `≤ B^47 a^4` (`M2Loc`);
  - `d` a terminal write `Receiver.retM r K a M_1` (the per-(terminal target,
    sending monomial) receivers of `lem:count`): `≤ B^7` (`M1Loc`);
* terminal targets are read in one block only.

With at most `10` wires per new monomial (`merge_degree`) this gives
**`merge_incidence_le`**: `incidence (mergeChain c) ≤ Kc k · (incidence c)^4 + 1`
for every chain of degree `≤ k` (no hypothesis on `c`), hence
**`roundsIncidence`**: the hypothesis `Compression.RoundsIncidence` of the
paper-strength forms of `thm:hd-compression` holds for every input.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Inc

open Circuit Bank Pair PairData Width _root_.DepthReduction.Manuscript.Merge.Count

noncomputable section

variable {c : ActiveChain}

/-! ## Occurrences of a position in a symbol -/

section Ox

theorem dW_parityPoly {α : Type*} (w o : α → ℕ) (ws : List α) :
    dW w o (parityPoly ws) = (ws.map o).sum := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [parityPoly, ih] at ih ⊢

theorem copyWires_nodup (w : PairRes c) : (copyWires w).Nodup := by
  unfold copyWires
  refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange _).map fun k k' e => ?_⟩
  · simp [headPos, copyAt]
  · simp only [copyAt, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    exact e

theorem ox_le_one (x : Pos c) (s : Sym c) : ox x s ≤ 1 := by
  unfold ox
  cases s with
  | all w =>
    simp only [toPos]
    rw [dW_parityPoly]
    have hn := copyWires_nodup w
    have : ((copyWires w).map (occ x)).sum = (copyWires w).count x := by
      clear hn
      induction copyWires w with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.count_cons, occ]
        by_cases h : a = x <;> simp [h, Nat.add_comm]
    rw [this]
    exact List.nodup_iff_count_le_one.mp hn x
  | _ => simp only [toPos, dW_lit, occ]; split_ifs <;> omega

theorem ox_wire {x : Pos c} {w : PairRes c} (h : ox x (.wire w) ≠ 0) : x = headPos w := by
  simp only [ox, toPos, dW_lit, occ] at h; split_ifs at h with e; exact e.symm; exact absurd rfl h

theorem ox_recv {x : Pos c} {w : PairRes c} {d} (h : ox x (.recv w d) ≠ 0) : x = copyPos w d := by
  simp only [ox, toPos, dW_lit, occ] at h; split_ifs at h with e; exact e.symm; exact absurd rfl h

theorem ox_ret {x : Pos c} {y : RetT c} (h : ox x (.ret y) ≠ 0) : x = retPos y := by
  simp only [ox, toPos, dW_lit, occ] at h; split_ifs at h with e; exact e.symm; exact absurd rfl h

theorem ox_old {x : Pos c} {a : c.Register} (h : ox x (.old a) ≠ 0) : x = .inl a := by
  simp only [ox, toPos, dW_lit, occ] at h; split_ifs at h with e; exact e.symm; exact absurd rfl h

theorem ox_all {x : Pos c} {w : PairRes c} (h : ox x (.all w) ≠ 0) : x ∈ copyWires w := by
  simp only [ox, toPos] at h
  rw [dW_parityPoly] at h
  by_contra hx
  apply h
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
  simp only [occ]
  split_ifs with e
  · subst e; exact absurd hy hx
  · rfl

/-- The positions carrying the pair wire `w0`. -/
def Carries (w0 : PairRes c) (x : Pos c) : Prop := x = headPos w0 ∨ ∃ k, x = copyAt w0 k

theorem carries_of_mem {w0 : PairRes c} {x : Pos c} (h : x ∈ copyWires w0) : Carries w0 x := by
  unfold copyWires at h
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨k, rfl⟩

theorem carries_copyPos (w0 : PairRes c) (d) : Carries w0 (copyPos w0 d) :=
  carries_of_mem (copyPos_mem w0 d)

theorem carries_inj {w w' : PairRes c} {x : Pos c} (h : Carries w x) (h' : Carries w' x) : w = w' := by
  rcases h with rfl | ⟨k, rfl⟩ <;> rcases h' with h' | ⟨k', h'⟩
  · simpa [headPos] using h'
  · simp [headPos, copyAt] at h'
  · simp [headPos, copyAt] at h'
  · simp only [copyAt, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at h'
    exact h'.1

/-- A position carrying `w0` is mentioned only by symbols mentioning `w0`. -/
theorem men_of_ox {w0 : PairRes c} {x : Pos c} (hx : Carries w0 x) {s : Sym c} (h : ox x s ≠ 0) :
    Men w0 s := by
  cases s with
  | old a => have := ox_old h; rcases hx with rfl | ⟨k, rfl⟩ <;> simp [headPos, copyAt] at this
  | wire w =>
    have := ox_wire h
    have e := carries_inj hx (Or.inl this)
    subst e; exact Or.inl rfl
  | all w =>
    have e := carries_inj hx (carries_of_mem (ox_all h))
    subst e; exact Or.inr (Or.inl rfl)
  | recv w d =>
    have := ox_recv h
    have e := carries_inj hx (this ▸ carries_copyPos w d)
    subst e; exact Or.inr (Or.inr ⟨d, rfl⟩)
  | ret y => have := ox_ret h; rcases hx with rfl | ⟨k, rfl⟩ <;> simp [headPos, copyAt, retPos] at this

end Ox

/-! ## Copied wires -/

section Copied

theorem isCopied_readSet {P : PairData} {w : PairWire P} (h : isCopied w = true) : w.readSet = true := by
  cases w <;> simp_all [isCopied, PairWire.readSet]

theorem isCopied_of_receivers {w : PairRes c} {d : Receiver c} (hd : d ∈ receivers c w) :
    isCopied w.2.1 = true := by
  obtain ⟨p, hp, t, ht, hw⟩ := mem_receivers.mp hd
  exact recvOK_symBanks c p hp t ht _ hw w d rfl

theorem readSet_of_copy {w : PairRes c} (k : Fin ((receivers c w).length - 1)) : w.2.1.readSet = true := by
  have hk := k.2
  have hne : 0 < (receivers c w).length := by omega
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hne
  exact isCopied_readSet (isCopied_of_receivers hd)

theorem receivers_bank {p : Poly (Sym c)} {j : ℕ} (hp : (symBanks c)[j]? = some p) :
    Reads p fun s => ∀ w d, s = .recv w d → d ∈ receivers c w := by
  intro t ht s hs w d e
  subst e
  exact mem_receivers.mpr ⟨p, List.mem_of_getElem? hp, t, ht, hs⟩

end Copied

/-! ## Block `K` -/

section Own

variable {K : Fin (nPairs c)}

theorem ownSym_kin (f Sin j) :
    ownSym c K ((pairData c K).kinCoord f Sin j) = .wire ⟨K, ⟨(pairData c K).kinCoord f Sin j, rfl⟩⟩ := by
  rw [ownSym_of_isCopied_false K (by simp [PairData.kinCoord, PairData.kinWire, isCopied])]
  exact pairPos_of_isData_false K rfl

theorem pairPos_kin (f Sin j) :
    pairPos c K ((pairData c K).kinCoord f Sin j) = .wire ⟨K, ⟨(pairData c K).kinCoord f Sin j, rfl⟩⟩ :=
  pairPos_of_isData_false K rfl

theorem pairRes_eq_iff {w v : PairWire (pairData c K)} {hw : w.isData = false}
    {hv : v.isData = false} : (⟨K, ⟨w, hw⟩⟩ : PairRes c) = ⟨K, ⟨v, hv⟩⟩ ↔ w = v := by
  simp

theorem men_wire_iff {v w : PairRes c} : Men v (.wire w) ↔ w = v := by
  simp [Men, eq_comm]

theorem men_all_iff {v w : PairRes c} : Men v (.all w) ↔ w = v := by
  simp [Men, eq_comm]

theorem kinCoord_inj {P : PairData} {f f' : P.InnerIdx} {Sin Sin' j j'}
    (h : P.kinCoord f Sin j = P.kinCoord f' Sin' j') : f = f' := by
  rcases f with ⟨i, S, τ, r⟩
  rcases f' with ⟨i', S', τ', r'⟩
  simp only [PairData.kinCoord, PairData.kinWire] at h
  cases h
  rfl

variable {o : Sym c → ℕ} {v0 : PairWire (pairData c K)} {hv0 : v0.isData = false}

theorem o_le_ite (ho1 : ∀ s, o s ≤ 1) (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s) (s : Sym c)
    [Decidable (Men ⟨K, ⟨v0, hv0⟩⟩ s)] : o s ≤ if Men ⟨K, ⟨v0, hv0⟩⟩ s then 1 else 0 := by
  split_ifs with h
  · exact ho1 s
  · exact le_of_eq (zero_of_men hs s h)

/-- The shift `Φ` of a `κ_1` coordinate read in block `K`. -/
theorem dD_Φ_le (ho1 : ∀ s, o s ≤ 1) (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s)
    (w : PairWire (pairData c K)) :
    dW (wt ∘ ownSym c K) (o ∘ ownSym c K) ((pairData c K).Φ w) ≤
      ∑ z ∈ (Finset.univ : Finset (pairData c K).SlotIdx).filter (fun z =>
        z.2.2.succ.succ ∈ z.2.1.1 ∧ (((pairData c K).litOf z.1).slots z.2.2).recWire = some w),
        if ∃ Sin j, (pairData c K).kinCoord z.1 Sin j = v0 then 2048 else 0 := by
  unfold PairData.Φ
  rw [dW_sum_map, sum_toList_map]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (dW_edgePoly_le _ _ _ _ 1 (if ∃ Sin j, (pairData c K).kinCoord z.1 Sin j = v0 then 1 else 0)
    (fun r => ?_) (fun r => ?_)).trans ?_
  · simp only [Function.comp_apply, ownSym_kin]; rfl
  · simp only [Function.comp_apply, ownSym_kin]
    split_ifs with he
    · exact ho1 _
    · refine le_of_eq (zero_of_men hs _ fun hm => he ⟨z.2.1, r, ?_⟩)
      have := men_wire_iff.mp hm
      exact (pairRes_eq_iff.mp this)
  · have hπ : (dqEdges ((pairData c K).catIn z.1 z.2.1)).card ≤ 1024 :=
      (Finset.card_le_univ _).trans (by
        rw [Fintype.card_prod]
        exact (card_zmod_sq_le (K := 5) (by
          have := lit_t_le (pairData c K) ((pairData c K).litOf z.1); simp only [tOf]; omega)).trans
          (by norm_num))
    split_ifs
    · calc _ ≤ 1024 * (2 * (1 * 1)) := Nat.mul_le_mul_right _ hπ
        _ = 2048 := by norm_num
    · simp

theorem incidence_pos (c : ActiveChain) : 1 ≤ incidence c := one_le_incidence c

theorem A_mul_S2_le (u : OccurrenceGraph.Site c.banks) : S2 c u * A c u ≤ incidence c ^ 4 := by
  calc S2 c u * A c u ≤ incidence c ^ 3 * incidence c :=
        Nat.mul_le_mul (S2_le_incidence u) (A_le_incidence u)
    _ = _ := by ring

/-- `D_combined^{(K)}` does not read `x` unless it is a `κ_1` coordinate, a
label target or an inner coordinate. -/
theorem dD_dComb_own_zero (hr : v0.readSet = true) (_ho1 : ∀ s, o s ≤ 1)
    (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s)
    (hno : ∀ i T j, PairWire.outer1 i (T, j) ≠ v0) (hnl : ∀ a, PairWire.lab a ≠ v0)
    (hni : ∀ f Sin j, (pairData c K).kinCoord f Sin j ≠ v0) : dW wt o (dCombSym c K) = 0 := by
  have hlab := (labOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr).mono (zero_of_men hs)
  refine dW_eq_zero_of_reads (P := fun s => o s = 0) (reads_dCombSym_gen K ?_) fun _ h => h
  exact { hlab with
    out1 := fun i T j => zero_of_men hs _ fun hm => hno i T j (by
      rw [ownSym_outer1] at hm; exact pairRes_eq_iff.mp (men_all_iff.mp hm))
    lab := fun a => zero_of_men hs _ fun hm => hnl a (by
      rw [ownSym_lab] at hm; exact pairRes_eq_iff.mp (men_all_iff.mp hm))
    inOwn := fun f Sin j => zero_of_men hs _ fun hm => hni f Sin j (by
      rw [ownSym_kin] at hm; exact pairRes_eq_iff.mp (men_wire_iff.mp hm))
    inPos := fun f Sin j => zero_of_men hs _ fun hm => hni f Sin j (by
      rw [pairPos_kin] at hm; exact pairRes_eq_iff.mp (men_wire_iff.mp hm)) }

theorem dD_dComb_split (o : Sym c → ℕ) (K : Fin (nPairs c)) :
    dW wt o (dCombSym c K) =
      dW wt o (κ1SwSym c K) + dW wt o (innerSwSym c K) + dW wt o (labWriteSym c K) := by
  unfold dCombSym
  rw [dW_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- The `κ_1` switches, when `x` is not read by `G` at all. -/
theorem dD_κ1_zero (hr : v0.readSet = true) (ho1 : ∀ s, o s ≤ 1)
    (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s) {k : ℕ} (hk : DegreeLE c k)
    (hno : ∀ i T j, PairWire.outer1 i (T, j) ≠ v0) (hni : ∀ f Sin j, (pairData c K).kinCoord f Sin j ≠ v0) :
    dW wt o (κ1SwSym c K) = 0 := by
  have hlab := (labOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr).mono (zero_of_men hs)
  refine Nat.eq_zero_of_le_zero ((dD_κ1SwSym_own hlab hk (fun _ => 0) fun i T j => ?_).trans ?_)
  · rw [dW_append, dW_lit]
    have e1 : (o ∘ ownSym c K) ((pairData c K).k1coord i T j) = 0 := by
      simp only [Function.comp_apply, k1coord, ownSym_outer1]
      exact zero_of_men hs _ fun hm => hno i T j (pairRes_eq_iff.mp (men_all_iff.mp hm))
    rw [e1, zero_add]
    refine (dD_Φ_le ho1 hs _).trans (le_of_eq (Finset.sum_eq_zero fun z _ => ?_))
    rw [if_neg]; rintro ⟨Sin, j', he⟩; exact hni _ _ _ he
  · simp

/-- The inner switches, when `x` is not an inner coordinate. -/
theorem dD_inner_zero (hr : v0.readSet = true) (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s)
    (hni : ∀ f Sin j, (pairData c K).kinCoord f Sin j ≠ v0) : dW wt o (innerSwSym c K) = 0 := by
  have hlab := (labOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr).mono (zero_of_men hs)
  refine Nat.eq_zero_of_le_zero ((dD_innerSwSym_own hlab (fun _ => 0) fun f Sin => ?_).trans ?_)
  · rw [dW_rename]
    refine le_of_eq (dW_eq_zero _ _ (reads_mono (reads_edgePoly _ _) fun w ⟨j, hj⟩ => ?_))
    rw [hj]
    simp only [Function.comp_apply, pairPos_kin]
    exact zero_of_men hs _ fun hm => hni _ _ _ (pairRes_eq_iff.mp (men_wire_iff.mp hm))
  · simp

/-- The label write, when `x` is not a label target. -/
theorem dD_labW_zero (hr : v0.readSet = true) (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s)
    (hnl : ∀ a, PairWire.lab a ≠ v0) : dW wt o (labWriteSym c K) = 0 := by
  have hlab := (labOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr).mono (zero_of_men hs)
  rw [dD_labWriteSym_own hlab]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Nat.mul_eq_zero]
  refine Or.inr (zero_of_men hs _ fun hm => hnl a ?_)
  rw [ownSym_lab] at hm
  exact pairRes_eq_iff.mp (men_all_iff.mp hm)

/-- **Block `K`**: a record wire of pair `K` (or a copy) lies in
`≤ B^40 a^4` monomials of `D_combined^{(K)}`. -/
theorem dD_dComb_own_le (h : IsHD c) (hr : v0.readSet = true) (ho1 : ∀ s, o s ≤ 1)
    (hs : ∀ s, o s ≠ 0 → Men ⟨K, ⟨v0, hv0⟩⟩ s) {k : ℕ} (hk : DegreeLE c k) :
    dW wt o (dCombSym c K) ≤ B k ^ 40 * incidence c ^ 4 := by
  have hB := B_ge k
  have ha := incidence_pos c
  have hlab := (labOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr).mono (zero_of_men hs)
  rw [dD_dComb_split]
  cases v0 with
  | data a => simp [PairWire.isData, PairWire.dataY] at hv0
  | port a => simp [PairWire.readSet] at hr
  | work a => simp [PairWire.readSet] at hr
  | pre a =>
    rw [dD_κ1_zero hr ho1 hs hk (by simp) (by simp [PairData.kinCoord, PairData.kinWire]),
      dD_inner_zero hr hs (by simp [PairData.kinCoord, PairData.kinWire]), dD_labW_zero hr hs (by simp)]
    simp
  | outer2 i w =>
    rw [dD_κ1_zero hr ho1 hs hk (by simp) (by simp [PairData.kinCoord, PairData.kinWire]),
      dD_inner_zero hr hs (by simp [PairData.kinCoord, PairData.kinWire]), dD_labW_zero hr hs (by simp)]
    simp
  | outer1 i0 w =>
    rw [dD_inner_zero hr hs (by simp [PairData.kinCoord, PairData.kinWire]), dD_labW_zero hr hs (by simp),
      add_zero, add_zero]
    refine (dD_κ1SwSym_own hlab hk (fun i => if i = i0 then 1 else 0) fun i T j => ?_).trans ?_
    · rw [dW_append, dW_lit]
      have e1 : (o ∘ ownSym c K) ((pairData c K).k1coord i T j) ≤ if i = i0 then 1 else 0 := by
        simp only [Function.comp_apply, k1coord, ownSym_outer1]
        split_ifs with hi
        · exact ho1 _
        · exact le_of_eq (zero_of_men hs _ fun hm => hi (by
            have := pairRes_eq_iff.mp (men_all_iff.mp hm)
            simp only [PairWire.outer1.injEq] at this; exact this.1))
      have e2 : dW (wt ∘ ownSym c K) (o ∘ ownSym c K) ((pairData c K).Φ ((pairData c K).k1coord i T j))
          = 0 := Nat.eq_zero_of_le_zero ((dD_Φ_le ho1 hs _).trans (le_of_eq
            (Finset.sum_eq_zero fun z _ => by
              rw [if_neg]; rintro ⟨Sin, j', he⟩; simp [PairData.kinCoord, PairData.kinWire] at he)))
      rw [e2, add_zero]; exact e1
    · rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]
      simp only [ite_true, mul_one]
      exact Nat.mul_le_mul (B_pow_mono k (by norm_num)) (A_mul_S2_le _)
  | lab a0 =>
    rw [dD_κ1_zero hr ho1 hs hk (by simp) (by simp [PairData.kinCoord, PairData.kinWire]),
      dD_inner_zero hr hs (by simp [PairData.kinCoord, PairData.kinWire]), zero_add, zero_add,
      dD_labWriteSym_own hlab]
    have hle : ∀ a : {a : (pairData c K).Y // (pairData c K).side a = .y0},
        cnt (v0Sym c K a.1 .write) * o (ownSym c K (.lab a)) ≤
          if a = a0 then cnt (v0Sym c K a0.1 .write) else 0 := by
      intro a
      split_ifs with ha'
      · subst ha'; exact (Nat.mul_le_mul_left _ (ho1 _)).trans (le_of_eq (mul_one _))
      · rw [ownSym_lab, zero_of_men hs _ fun hm => ha' (by
          have := pairRes_eq_iff.mp (men_all_iff.mp hm)
          simp only [PairWire.lab.injEq] at this; exact this), mul_zero]
    refine (Finset.sum_le_sum fun a _ => hle a).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ a0, if_pos (Finset.mem_univ _)]
    obtain ⟨i1, hi1⟩ := has1_nonempty h K a0
    refine (cnt_v0Sym_le hk K a0.1 .write _ (mem_has1_cut hi1)).trans ?_
    have hS := S2_le_incidence (site1 K i1)
    have h3 : incidence c ^ 3 ≤ incidence c ^ 4 := Nat.pow_le_pow_right ha (by norm_num)
    have h1 : 1 ≤ incidence c ^ 4 := Nat.one_le_pow _ _ ha
    have hb : B k ^ 20 ≤ B k ^ 39 := B_pow_mono k (by norm_num)
    have hb2 : 2 ≤ B k ^ 39 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    calc 2 + B k ^ 20 * S2 c (site1 K i1) ≤ B k ^ 39 * incidence c ^ 4 + B k ^ 39 * incidence c ^ 4 :=
          Nat.add_le_add (hb2.trans (Nat.le_mul_of_pos_right _ h1))
            (Nat.mul_le_mul hb (hS.trans h3))
      _ = 2 * (B k ^ 39 * incidence c ^ 4) := by ring
      _ ≤ B k * (B k ^ 39 * incidence c ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  | inner i S τ r w =>
    set f0 : (pairData c K).InnerIdx := ⟨i, S, τ, r⟩
    have hv : PairWire.inner i S τ r w = (pairData c K).kinCoord f0 w.1 w.2 := rfl
    rw [dD_labW_zero hr hs (by simp), add_zero]
    -- the inner switches of the factor `f0`
    have hin : dW wt o (innerSwSym c K) ≤ B k ^ 23 * incidence c ^ 4 := by
      refine (dD_innerSwSym_own hlab (fun f => if f = f0 then 2048 else 0) fun f Sin => ?_).trans ?_
      · rw [dW_rename]
        have hπ : (dqEdges ((pairData c K).catIn f Sin)).card ≤ 1024 :=
          (Finset.card_le_univ _).trans (by
            rw [Fintype.card_prod]
            exact (card_zmod_sq_le (K := 5) (by
              have := lit_t_le (pairData c K) ((pairData c K).litOf f); simp only [tOf]; omega)).trans
              (by norm_num))
        refine (dW_edgePoly_le _ _ _ _ 1 (if f = f0 then 1 else 0) (fun e => ?_) (fun e => ?_)).trans ?_
        · simp only [Function.comp_apply, pairPos_kin]; rfl
        · simp only [Function.comp_apply, pairPos_kin]
          split_ifs with hf
          · exact ho1 _
          · exact le_of_eq (zero_of_men hs _ fun hm => hf (by
              have := pairRes_eq_iff.mp (men_wire_iff.mp hm)
              rw [hv] at this; exact kinCoord_inj this))
        · split_ifs
          · calc _ ≤ 1024 * (2 * (1 * 1)) := Nat.mul_le_mul_right _ hπ
              _ = 2048 := by norm_num
          · simp
      · have e : ∑ f : (pairData c K).InnerIdx,
            gSw K ((pairData c K).litOf f) * (if f = f0 then 2048 else 0) =
            gSw K ((pairData c K).litOf f0) * 2048 := by
          rw [Finset.sum_eq_single f0 (fun f _ hf => by simp [hf]) (by simp)]; simp
        rw [e]
        have hg : gSw K ((pairData c K).litOf f0) ≤ B k ^ 21 * incidence c ^ 3 := by
          rcases hsrc : litSrc ((pairData c K).litOf f0) with _ | i1
          · refine (gSw_native K _ hsrc).trans ?_
            have h3' : 3 ≤ B k ^ 21 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
            exact h3'.trans (Nat.le_mul_of_pos_right _ (pow_pos ha 3))
          · exact (gSw_src hk K _ i1 hsrc).trans (Nat.mul_le_mul_left _ (S2_le_incidence _))
        have h3 : incidence c ^ 3 ≤ incidence c ^ 4 := Nat.pow_le_pow_right ha (by norm_num)
        calc 32 * (gSw K ((pairData c K).litOf f0) * 2048)
            ≤ 32 * (B k ^ 21 * incidence c ^ 3 * 2048) := by gcongr
          _ = 65536 * B k ^ 21 * incidence c ^ 3 := by ring
          _ ≤ (B k * B k) * B k ^ 21 * incidence c ^ 4 := by
              have : 65536 ≤ B k * B k := by nlinarith
              exact Nat.mul_le_mul (Nat.mul_le_mul_right _ this) h3
          _ = _ := by ring
    -- the shift `Φ` inside `G` of the source of `f0`
    have hκ : dW wt o (κ1SwSym c K) ≤ B k ^ 38 * incidence c ^ 4 := by
      let D : (pairData c K).T1 → ℕ := fun i1 =>
        if litSrc ((pairData c K).litOf f0) = some i1 then 2 ^ 18 else 0
      refine (dD_κ1SwSym_own hlab hk D fun i1 T j => ?_).trans ?_
      · rw [dW_append, dW_lit]
        have e1 : (o ∘ ownSym c K) ((pairData c K).k1coord i1 T j) = 0 := by
          simp only [Function.comp_apply, k1coord, ownSym_outer1]
          exact zero_of_men hs _ fun hm => by
            have := pairRes_eq_iff.mp (men_all_iff.mp hm); simp at this
        rw [e1, zero_add]
        refine (dD_Φ_le ho1 hs _).trans ?_
        calc _ ≤ ∑ z : (pairData c K).SlotIdx, (if z.1 = f0 then
              (if litSrc ((pairData c K).litOf f0) = some i1 then 2048 else 0) else 0) := by
              refine (Finset.sum_le_sum fun z hz => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
              have hz2 := ((Finset.mem_filter.mp hz).2).2
              by_cases hex : ∃ Sin j', (pairData c K).kinCoord z.1 Sin j' = PairWire.inner i S τ r w
              · have hz1 : z.1 = f0 := by
                  obtain ⟨Sin, j', he⟩ := hex; rw [hv] at he; exact kinCoord_inj he
                have hsrc : litSrc ((pairData c K).litOf f0) = some i1 := by
                  rw [← hz1]; exact slot_recWire_outer1 hz2
                rw [if_pos hex, if_pos hz1, if_pos hsrc]
              · rw [if_neg hex]; exact Nat.zero_le _
          _ = ∑ y : CatalystSplitting.Subsets ((pairData c K).tOf f0 + 2) × Fin ((pairData c K).tOf f0),
              (if litSrc ((pairData c K).litOf f0) = some i1 then 2048 else 0) := by
              rw [Fintype.sum_sigma, Finset.sum_eq_single f0 (fun f _ hf => by simp [hf]) (by simp)]
              simp
          _ ≤ 96 * (if litSrc ((pairData c K).litOf f0) = some i1 then 2048 else 0) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
              refine Nat.mul_le_mul_right _ ?_
              have ht : (pairData c K).tOf f0 ≤ 3 := lit_t_le _ _
              have := (card_subsets_le ((pairData c K).tOf f0 + 2)).trans
                (Nat.pow_le_pow_right (by norm_num) (show (pairData c K).tOf f0 + 2 ≤ 5 by omega))
              calc _ ≤ 2 ^ 5 * 3 := Nat.mul_le_mul this ht
                _ = 96 := by norm_num
          _ ≤ D i1 := by simp only [D]; split_ifs <;> norm_num
      · rcases hsrc : litSrc ((pairData c K).litOf f0) with _ | i1
        · simp [D, hsrc]
        · rw [Finset.sum_eq_single i1 (fun i _ hi => by simp [D, hsrc, Ne.symm hi]) (by simp)]
          simp only [D, hsrc, ite_true]
          calc B k ^ 36 * (S2 c (site1 K i1) * A c (site1 K i1) * 2 ^ 18)
              ≤ B k ^ 36 * (incidence c ^ 4 * (B k * B k)) := by
                gcongr
                · exact A_mul_S2_le _
                · have : 2 ^ 18 ≤ 1024 * 1024 := by norm_num
                  nlinarith
            _ = _ := by ring
    calc _ ≤ B k ^ 38 * incidence c ^ 4 + B k ^ 23 * incidence c ^ 4 := Nat.add_le_add hκ hin
      _ ≤ B k ^ 38 * incidence c ^ 4 + B k ^ 38 * incidence c ^ 4 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num))) _
      _ = 2 * B k ^ 38 * incidence c ^ 4 := by ring
      _ ≤ B k ^ 40 * incidence c ^ 4 := by
          refine Nat.mul_le_mul_right _ ?_
          calc 2 * B k ^ 38 ≤ B k ^ 2 * B k ^ 38 :=
                Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
            _ = _ := by ring

end Own

/-! ## Block `K+1` -/

section Next2

variable {K : Fin (nPairs c)} {v0 : PairWire (pairData c K)} {hv0 : v0.isData = false}

/-- `s` mentions neither all copies of `w0` nor, for a copied `w0`, `w0` itself. -/
def NA (w0 : PairRes c) (s : Sym c) : Prop := s ≠ .all w0 ∧ (s = .wire w0 → isCopied w0.2.1 = false)

theorem na_of_not_men {w0 : PairRes c} {s : Sym c} (h : ¬ Men w0 s) : NA w0 s :=
  ⟨fun e => h (Or.inr (Or.inl e)), fun e => absurd (Or.inl e) h⟩

theorem recvOr_eq_recv {d d' : Receiver c} {w : PairWire (pairData c K)}
    (h : recvOr c K d w = .recv ⟨K, ⟨v0, hv0⟩⟩ d') : d = d' ∧ w = v0 := by
  unfold recvOr at h
  split at h
  · simp only [Sym.recv.injEq] at h
    exact ⟨h.2, pairRes_eq_iff.mp h.1⟩
  · exact absurd h (pairPos_ne_recv _ _ _ _)

theorem recvOr_eq_wire (hr : v0.readSet = true) {d : Receiver c} {w : PairWire (pairData c K)}
    (h : recvOr c K d w = .wire ⟨K, ⟨v0, hv0⟩⟩) : w = v0 ∧ isCopied v0 = false := by
  unfold recvOr at h
  split at h
  · simp at h
  · rename_i hc
    have hm : Men (⟨K, ⟨v0, hv0⟩⟩ : PairRes c) (pairPos c K w) := Or.inl h
    rcases men_pairPos hm with h' | ⟨hw, h'⟩
    · rw [hr] at h'; cases h'
    · have hvw := pairRes_eq_iff.mp h'
      subst hvw
      refine ⟨rfl, ?_⟩
      cases h'' : isCopied v0
      · rfl
      · exact absurd ⟨hw, h''⟩ hc

theorem na_recvOr (hr : v0.readSet = true) (d) (w : PairWire (pairData c K)) :
    NA ⟨K, ⟨v0, hv0⟩⟩ (recvOr c K d w) := by
  refine ⟨fun e => ?_, fun e => (recvOr_eq_wire hr e).2⟩
  unfold recvOr at e
  split at e
  · simp at e
  · have hm : Men (⟨K, ⟨v0, hv0⟩⟩ : PairRes c) (pairPos c K w) := Or.inr (Or.inl e)
    rcases men_pairPos hm with h | ⟨hw, h⟩
    · rw [hr] at h; cases h
    · rw [pairPos_of_isData_false K hw] at e; simp at e

theorem na_pairPos_data (hr : v0.readSet = true) (K' : Fin (nPairs c)) (a) :
    NA ⟨K, ⟨v0, hv0⟩⟩ (pairPos c K' (.data a)) := by
  refine na_of_not_men fun hm => ?_
  rcases men_pairPos hm with h | ⟨hw, _⟩
  · rw [hr] at h; cases h
  · simp [PairWire.isData, PairWire.dataY] at hw

/-- Block `K+1` reads neither all copies of a record wire of pair `K` nor a
copied one as itself. -/
theorem reads_next_NA (hr : v0.readSet = true) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) : Reads p (NA ⟨K, ⟨v0, hv0⟩⟩) := by
  rw [symBanks_next K hp]
  refine reads_add ?_ ?_
  · split_ifs with hK
    · have hne : (⟨K.1 + 1, hK⟩ : Fin (nPairs c)) ≠ K := fun e => by
        have := congrArg Fin.val e; simp at this
      have nm : ∀ s, PairAt ⟨K.1 + 1, hK⟩ s → NA ⟨K, ⟨v0, hv0⟩⟩ s := fun s hs =>
        na_of_not_men (not_men_of_pairAt rfl hr hne hs)
      refine reads_dCombSym_gen _ ⟨⟨fun a => nm _ (pairAt_pairPos _ _), fun a => nm _ (pairAt_pairPos _ _),
        fun K' hK' => ?_⟩, fun i T j => nm _ (pairAt_ownSym _ _), fun a => nm _ (pairAt_ownSym _ _),
        fun f Sin j => nm _ (pairAt_ownSym _ _), fun f Sin j => nm _ (pairAt_pairPos _ _)⟩
      obtain rfl : K' = K := Fin.ext (by simp at hK'; omega)
      exact ⟨fun a => na_pairPos_data hr _ a, fun _ _ _ _ _ _ => na_recvOr hr _ _,
        fun f Sin => reads_rename _ fun w => na_recvOr hr _ w⟩
    · exact reads_nil _
  · exact reads_retWriter_gen K ⟨fun _ _ _ w => na_recvOr hr _ w, fun _ _ _ _ _ => na_recvOr hr _ _,
      fun f Sin => reads_rename _ fun w => na_recvOr hr _ w,
      fun y => na_of_not_men fun hm => by rcases hm with h | h | ⟨_, h⟩ <;> simp at h⟩

open Classical in
/-- The occurrence function of `x` on block `K+1`, with the symbols that do not
occur there removed. -/
def o2 (w0 : PairRes c) (x : Pos c) (s : Sym c) : ℕ :=
  if s = .all w0 ∨ (∃ d, s = .recv w0 d ∧ d ∉ receivers c w0) ∨
      (s = .wire w0 ∧ isCopied w0.2.1 = true) then 0 else ox x s

theorem o2_le (w0 : PairRes c) (x : Pos c) (s : Sym c) : o2 w0 x s ≤ 1 := by
  unfold o2; split_ifs
  · exact Nat.zero_le _
  · exact ox_le_one x s

theorem dW_ox_eq_o2 (hr : v0.readSet = true) (x : Pos c) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) :
    dW wt (ox x) p = dW wt (o2 ⟨K, ⟨v0, hv0⟩⟩ x) p := by
  refine dW_congr _ _ fun t ht s hs => ?_
  have hna := reads_next_NA (hv0 := hv0) hr hp t ht s hs
  have hrc := receivers_bank hp t ht s hs
  show ox x s = o2 ⟨K, ⟨v0, hv0⟩⟩ x s
  unfold o2
  rw [if_neg]
  rintro (h | ⟨d, h1, h2⟩ | ⟨h1, h2⟩)
  · exact hna.1 h
  · exact h2 (hrc _ _ h1)
  · rw [hna.2 h1] at h2; cases h2

theorem o2_supp {x : Pos c} (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) (s : Sym c)
    (h : o2 ⟨K, ⟨v0, hv0⟩⟩ x s ≠ 0) :
    (s = .wire ⟨K, ⟨v0, hv0⟩⟩ ∧ isCopied v0 = false) ∨
      (∃ d ∈ receivers c ⟨K, ⟨v0, hv0⟩⟩, s = .recv ⟨K, ⟨v0, hv0⟩⟩ d ∧
        copyPos ⟨K, ⟨v0, hv0⟩⟩ d = x) := by
  unfold o2 at h
  split_ifs at h with hc
  · exact absurd rfl h
  simp only [not_or, not_exists, not_and, not_not] at hc
  rcases men_of_ox hx h with e | e | ⟨d, e⟩
  · refine Or.inl ⟨e, ?_⟩
    cases h' : isCopied v0
    · rfl
    · exact absurd h' (hc.2.2 e)
  · exact absurd e hc.1
  · refine Or.inr ⟨d, hc.2.1 d e, e, ?_⟩
    subst e; exact (ox_recv h).symm

theorem inRecv_eq_edge {f : (pairData c K).InnerIdx} {i1 : (pairData c K).T1}
    {i2 : (pairData c K).T2} (h : inRecv c K f = .edge (mono1 c K i1) (mono2 c K i2)) :
    f.1 = i2 ∧ litSrc ((pairData c K).litOf f) = some i1 := by
  unfold inRecv at h
  split at h
  · rename_i i1' T u heq
    simp only [Receiver.edge.injEq] at h
    obtain rfl := mono1_inj h.1
    exact ⟨mono2_inj h.2, by rw [heq]; rfl⟩
  · rename_i i1' T u v p heq
    simp only [Receiver.edge.injEq] at h
    obtain rfl := mono1_inj h.1
    exact ⟨mono2_inj h.2, by rw [heq]; rfl⟩
  · simp at h

theorem slot_wire_ne_kin {P : PairData} (l : Lit P) (q : Fin l.t) (f : P.InnerIdx) (Sin j) :
    (l.slots q).wire ≠ P.kinCoord f Sin j := by
  have hl : ∀ (i : P.T1) (p), P.labelLit1 i p ≠ P.kinCoord f Sin j := fun i p => by
    unfold labelLit1; split <;> simp [PairData.kinCoord, PairData.kinWire]
  cases l with
  | beta1 a => simp [Lit.slots, Slot.wire, PairData.kinCoord, PairData.kinWire]
  | erase a => simp [Lit.slots, Slot.wire, PairData.kinCoord, PairData.kinWire]
  | alpha2 a => simp [Lit.slots, Slot.wire, PairData.kinCoord, PairData.kinWire]
  | pair i1 T u =>
    simp only [Lit.t] at q
    fin_cases q <;> simp [Lit.slots, Slot.wire, k1coord, PairData.kinCoord, PairData.kinWire]
  | edge i1 T u v p =>
    simp only [Lit.t] at q
    fin_cases q
    · simp [Lit.slots, Slot.wire, k1coord, PairData.kinCoord, PairData.kinWire]
    · simp [Lit.slots, Slot.wire, k1coord, PairData.kinCoord, PairData.kinWire]
    · simp only [Lit.slots, Slot.wire]; exact hl _ _

/-- The receivers of a record wire of pair `K`. -/
theorem recv_class {d : Receiver c} (hd : d ∈ receivers c ⟨K, ⟨v0, hv0⟩⟩) :
    (∃ f : (pairData c K).InnerIdx, ∃ q, (((pairData c K).litOf f).slots q).wire = v0 ∧
      d = inRecv c K f) ∨ (∃ r a m, d = .retM r K.1 a m) ∨ (∃ i w, v0 = .outer2 i w) := by
  have hg := mem_goodSet_of_receivers hd
  unfold goodSet goodInner goodRet2 goodLabel goodEdge goodRet1 goodRetLab at hg
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
    Sigma.mk.inj_iff, Finset.mem_sigma, Finset.mem_product] at hg
  rcases hg with ((((⟨⟨K', x, q⟩, ⟨rfl, hw⟩, rfl⟩ | ⟨⟨K', i', S, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) |
    ⟨⟨K', i', S, j, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K', i', S, j, v⟩, _, ⟨rfl, hw⟩, rfl⟩) |
    ⟨⟨K', i', T, j, r, p⟩, ⟨rfl, hw⟩, rfl⟩) | ⟨⟨K', i', q, r, p⟩, ⟨rfl, hw⟩, rfl⟩
  · exact Or.inl ⟨x, q, eq_of_heq hw, rfl⟩
  · exact Or.inr (Or.inr ⟨i', _, (eq_of_heq hw).symm⟩)
  · exact Or.inr (Or.inr ⟨i', _, (eq_of_heq hw).symm⟩)
  · exact Or.inr (Or.inr ⟨i', _, (eq_of_heq hw).symm⟩)
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)

theorem dW_mInR_le {o : Sym c → ℕ} (ho : ∀ s, o s ≤ 1) (f : (pairData c K).InnerIdx) (Sin) :
    dW wt o (mInR c K f Sin) ≤ 12288 :=
  (dD_le_cnt ho (degree_rename ((pairData c K).mIn_deg f Sin))).trans
    (by have : cnt (mInR c K f Sin) ≤ 4096 := cnt_mInR_le K f Sin; unfold mInR at this; omega)

theorem sum_pieces_le {o : Sym c → ℕ} (ho : ∀ s, o s ≤ 1) (f : (pairData c K).InnerIdx) :
    ∑ Sin : CatalystSplitting.Subsets ((pairData c K).tOf f + 2), dW wt o (mInR c K f Sin) ≤
      393216 := by
  calc _ ≤ ∑ _Sin : CatalystSplitting.Subsets ((pairData c K).tOf f + 2), 12288 :=
        Finset.sum_le_sum fun Sin _ => dW_mInR_le ho f Sin
    _ ≤ 32 * 12288 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
        refine Nat.mul_le_mul_right _ ?_
        have ht : (pairData c K).tOf f ≤ 3 := lit_t_le _ _
        exact (card_subsets_le _).trans ((Nat.pow_le_pow_right (by norm_num)
          (show (pairData c K).tOf f + 2 ≤ 5 by omega)).trans (by norm_num))
    _ = 393216 := by norm_num

theorem ownSym_ne_recv (K' : Fin (nPairs c)) (w) (w' : PairRes c) (d : Receiver c) :
    ownSym c K' w ≠ .recv w' d := by
  unfold ownSym
  split
  · simp
  · exact pairPos_ne_recv _ _ _ _

theorem ne_K_succ (K : Fin (nPairs c)) (hK : K.1 + 1 < nPairs c) :
    (⟨K.1 + 1, hK⟩ : Fin (nPairs c)) ≠ K := fun e => by
  have := congrArg Fin.val e; simp at this

/-- **Block `K+1`, an inner coordinate**: `m_2`-local with one factor. -/
theorem dD_next_inner (hr : v0.readSet = true) {k : ℕ} (hk : DegreeLE c k) {x : Pos c}
    (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) (f0 : (pairData c K).InnerIdx) (Sin0 j0)
    (hv : v0 = (pairData c K).kinCoord f0 Sin0 j0) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) :
    dW wt (ox x) p ≤ B k ^ 42 * incidence c ^ 4 := by
  rw [dW_ox_eq_o2 (hv0 := hv0) hr x hp]
  set o := o2 ⟨K, ⟨v0, hv0⟩⟩ x with ho
  have hB := B_ge k
  have hcop : isCopied v0 = false := by
    rw [hv]; simp [PairData.kinCoord, PairData.kinWire, isCopied]
  have hnr : ∀ d, d ∉ receivers c ⟨K, ⟨v0, hv0⟩⟩ := fun d hd => by
    have := isCopied_of_receivers hd
    change isCopied v0 = true at this
    rw [hcop] at this; cases this
  have oz : ∀ s, s ≠ .wire ⟨K, ⟨v0, hv0⟩⟩ → o s = 0 := fun s hs => by
    by_contra hn
    rcases o2_supp hx s hn with ⟨e, _⟩ | ⟨d, hd, _⟩
    · exact hs e
    · exact hnr d hd
  have oz_recvOr : ∀ d (w : PairWire (pairData c K)), w ≠ v0 → o (recvOr c K d w) = 0 :=
    fun d w hw => oz _ fun e => hw (recvOr_eq_wire hr e).1
  have hloc : ∀ f, f ≠ f0 → ∀ Sin, dW wt o (mInR c K f Sin) = 0 := by
    intro f hf Sin
    refine dW_eq_zero _ _ (reads_rename' (reads_mIn _ f Sin) fun w hw => oz_recvOr _ w ?_)
    intro e
    rw [e, hv] at hw
    rcases hw with ⟨j, hj⟩ | ⟨q, hq⟩
    · exact hf (kinCoord_inj hj).symm
    · exact slot_wire_ne_kin _ _ _ _ _ hq.symm
  have hM : M2Loc K o f0.1 393216 := by
    refine ⟨o2_le _ _, fun d i S u => oz_recvOr d _ ?_, fun f hf Sin => hloc f (fun e => hf (e ▸ rfl)) Sin,
      fun S τ => ?_⟩
    · rw [hv]; simp [k2coord, PairData.kinCoord, PairData.kinWire]
    · calc _ ≤ ∑ r : Fin ((pairData c K).hPrime f0.1 S).length,
            (if (⟨f0.1, S, τ, r⟩ : (pairData c K).InnerIdx) = f0 then 393216 else 0) :=
            Finset.sum_le_sum fun r _ => by
              split_ifs with he
              · exact sum_pieces_le (o2_le _ _) _
              · exact le_of_eq (Finset.sum_eq_zero fun Sin _ => hloc _ he Sin)
        _ ≤ 393216 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_one.mpr fun r hr r' hr' => ?_))
              (by rw [one_mul])
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
            have e := hr.trans hr'.symm
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
            exact e
  have hD : ∀ a, o (pairPos c K (.data a)) = 0 := fun a => oz _ fun e => by
    rcases men_pairPos (Or.inl e : Men (⟨K, ⟨v0, hv0⟩⟩ : PairRes c) _) with h' | ⟨hw, _⟩
    · rw [hr] at h'; cases h'
    · simp [PairWire.isData, PairWire.dataY] at hw
  refine (dD_next_of_m2Loc hM hk hD (fun hK w => oz _ fun e => not_men_of_pairAt rfl hr (ne_K_succ K hK)
    (pairAt_pairPos _ w) (Or.inl e)) (fun hK w => oz _ fun e => not_men_of_pairAt rfl hr (ne_K_succ K hK)
    (pairAt_ownSym _ w) (Or.inl e)) (fun r a m i w hw => oz_recvOr _ w fun e => ?_)
    (fun y => oz _ (by simp)) hp).trans ?_
  · rw [e, hv] at hw
    rcases hw with ⟨T, j, h'⟩ | ⟨q, h'⟩
    · simp [PairData.kinCoord, PairData.kinWire] at h'
    · revert h'; unfold labelLit1; split <;> simp [PairData.kinCoord, PairData.kinWire]
  · have hA := A_mul_S2_le (c := c) (site2 K f0.1)
    calc B k ^ 40 * 393216 * A c (site2 K f0.1) * S2 c (site2 K f0.1)
        = B k ^ 40 * 393216 * (S2 c (site2 K f0.1) * A c (site2 K f0.1)) := by ring
      _ ≤ B k ^ 40 * (B k * B k) * incidence c ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) hA
      _ = _ := by ring

/-- **Block `K+1`, a copied wire** (`κ_1` coordinate or label target): the
copy `x` has one receiver `d0`, an old edge `(M_1, M_2)` or a terminal write
`(t^{ret}, M_1)`. -/
theorem dD_next_copied (hr : v0.readSet = true) (hcop : isCopied v0 = true)
    (hnot2 : ∀ i w, v0 ≠ .outer2 i w)
    (hsrc : ∀ (l : Lit (pairData c K)) q, (l.slots q).wire = v0 → ∃ i1, litSrc l = some i1)
    {k : ℕ} (hk : DegreeLE c k) {x : Pos c} (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p) :
    dW wt (ox x) p ≤ B k ^ 47 * incidence c ^ 4 := by
  rw [dW_ox_eq_o2 (hv0 := hv0) hr x hp]
  set o := o2 ⟨K, ⟨v0, hv0⟩⟩ x with ho
  have hB := B_ge k
  have ha := incidence_pos c
  by_cases hex : ∃ d0 ∈ receivers c ⟨K, ⟨v0, hv0⟩⟩, copyPos ⟨K, ⟨v0, hv0⟩⟩ d0 = x
  · obtain ⟨d0, hd0, hx0⟩ := hex
    have oz : ∀ s, s ≠ .recv ⟨K, ⟨v0, hv0⟩⟩ d0 → o s = 0 := by
      intro s hs
      by_contra hn
      rcases o2_supp hx s hn with ⟨_, hc⟩ | ⟨d, hd, e, he⟩
      · rw [hcop] at hc; cases hc
      · exact hs (by rw [e, copyPos_injective hd hd0 (he.trans hx0.symm)])
    rcases recv_class hd0 with ⟨f, q, hq, rfl⟩ | ⟨r, a, m, rfl⟩ | ⟨i, w, hv2⟩
    · obtain ⟨i1, hs1⟩ := hsrc _ q hq
      have hd0e := inRecv_of_src hs1
      have hz : ∀ (g : (pairData c K).InnerIdx), inRecv c K g ≠ inRecv c K f →
          ∀ Sin, dW wt o (mInR c K g Sin) = 0 := fun g hg Sin =>
        dW_eq_zero _ _ (reads_rename _ fun w => oz _ fun e => hg (recvOr_eq_recv e).1)
      have hM : M2Loc K o f.1 (B k ^ 7) := by
        refine ⟨o2_le _ _, fun d i S u => oz _ fun e => ?_, fun g hg Sin => hz g ?_ Sin, fun S τ => ?_⟩
        · exact hnot2 _ _ (recvOr_eq_recv e).2.symm
        · intro e; rw [hd0e] at e; exact hg (inRecv_eq_edge e).1
        · let g : Lit (pairData c K) → ℕ := fun l => if litSrc l = some i1 then 1 else 0
          calc _ ≤ ∑ r : Fin ((pairData c K).hPrime f.1 S).length,
                393216 * g ((pairData c K).litOf ⟨f.1, S, τ, r⟩) :=
                Finset.sum_le_sum fun r _ => by
                  simp only [g]
                  split_ifs with hl
                  · rw [mul_one]; exact sum_pieces_le (o2_le _ _) _
                  · rw [mul_zero]
                    refine le_of_eq (Finset.sum_eq_zero fun Sin _ => hz _ (fun e => hl ?_) Sin)
                    rw [hd0e] at e; exact (inRecv_eq_edge e).2
            _ = 393216 * (((pairData c K).hPrime f.1 S).map g).sum := by
                rw [← Finset.mul_sum]
                congr 1
                simp only [PairData.litOf, List.get_eq_getElem]
                exact Fin.sum_univ_fun_getElem _ g
            _ ≤ 393216 * B k ^ 5 := by
                refine Nat.mul_le_mul_left _ ?_
                refine (sum_hPrime_le (k1_le hk K) f.1 (k2_le hk K f.1) S g 0
                  (fun i => if i = i1 then 1 else 0) (fun l hl => by simp [g, hl])
                  (fun l i hl => by simp only [g, hl]; split_ifs <;> simp_all)).trans ?_
                rw [mul_zero, zero_add]
                refine (Nat.mul_le_mul (hQ_le k) ?_).trans (le_of_eq (mul_one _))
                rw [Finset.sum_ite_eq']; split_ifs <;> simp
            _ ≤ B k ^ 7 := by
                have : 393216 ≤ B k * B k := by nlinarith
                calc 393216 * B k ^ 5 ≤ (B k * B k) * B k ^ 5 := Nat.mul_le_mul_right _ this
                  _ = B k ^ 7 := by ring
      refine (dD_next_of_m2Loc hM hk (fun a => oz _ (pairPos_ne_recv _ _ _ _))
        (fun hK w => oz _ (pairPos_ne_recv _ _ _ _)) (fun hK w => oz _ (ownSym_ne_recv _ _ _ _))
        (fun r a m i w _ => oz _ fun e => by
          have := (recvOr_eq_recv e).1; rw [hd0e] at this; simp at this)
        (fun y => oz _ (by simp)) hp).trans ?_
      have hA := A_mul_S2_le (c := c) (site2 K f.1)
      calc B k ^ 40 * B k ^ 7 * A c (site2 K f.1) * S2 c (site2 K f.1)
          = B k ^ 47 * (S2 c (site2 K f.1) * A c (site2 K f.1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hA
    · have hM1 : M1Loc o K r a m := ⟨o2_le _ _, fun s hs => ⟨_, by by_contra hn; exact hs (oz s hn)⟩⟩
      refine (dD_next_of_m1Loc hM1 hk hp).trans ?_
      calc B k ^ 7 ≤ B k ^ 47 := B_pow_mono k (by norm_num)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos ha 4)
    · exact absurd hv2 (hnot2 i w)
  · refine le_of_eq_of_le (dW_eq_zero _ _ (reads_all (fun s => ?_) _)) (Nat.zero_le _)
    by_contra hn
    rcases o2_supp hx s hn with ⟨_, hc⟩ | ⟨d, hd, _, he⟩
    · rw [hcop] at hc; cases hc
    · exact hex ⟨d, hd, he⟩

end Next2

/-! ## The banks of one pair and the terminal targets -/

section Banks

variable {K : Fin (nPairs c)} {v0 : PairWire (pairData c K)} {hv0 : v0.isData = false}

theorem symBanks_own (K : Fin (nPairs c)) {p : Poly (Sym c)} (hp : (symBanks c)[K.1]? = some p) :
    p = dCombSym c K ++ (if h : K.1 = 0 then [] else retWriter c ⟨K.1 - 1, by omega⟩) := by
  rw [symBanks_getElem_lt c K.2] at hp
  cases hp
  rfl

theorem dD_prev_ret_zero (hr : v0.readSet = true) {x : Pos c} (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) :
    dW wt (ox x) (if h : K.1 = 0 then [] else retWriter c ⟨K.1 - 1, by omega⟩) = 0 := by
  split_ifs with h0
  · rfl
  · have hne : (⟨K.1 - 1, by omega⟩ : Fin (nPairs c)) ≠ K := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    exact dW_eq_zero_of_reads (reads_retWriter_gen _ (retOK_of (K := K) (v := ⟨K, ⟨v0, hv0⟩⟩) rfl hr hne))
      (zero_of_men fun s hs => men_of_ox hx hs)

/-- **Merged bank `K`** for a record wire of pair `K`. -/
theorem dD_own_bank (h : IsHD c) (hr : v0.readSet = true) {x : Pos c}
    (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) {k : ℕ} (hk : DegreeLE c k) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1]? = some p) : dW wt (ox x) p ≤ B k ^ 40 * incidence c ^ 4 := by
  rw [symBanks_own K hp, dW_append, dD_prev_ret_zero hr hx, add_zero]
  exact dD_dComb_own_le h hr (ox_le_one x) (fun s hs => men_of_ox hx hs) hk

/-- **Merged bank `K+1`** for a record wire of pair `K` read in bank `K`. -/
theorem dD_next_bank (h : IsHD c) (hr : v0.readSet = true) {x : Pos c}
    (hx : Carries ⟨K, ⟨v0, hv0⟩⟩ x) {k : ℕ} (hk : DegreeLE c k) {p : Poly (Sym c)}
    (hp : (symBanks c)[K.1 + 1]? = some p)
    (happ : ∃ p', (symBanks c)[K.1]? = some p' ∧ 0 < dW wt (ox x) p') :
    dW wt (ox x) p ≤ B k ^ 47 * incidence c ^ 4 := by
  obtain ⟨p', hp', hpos⟩ := happ
  have hzero : ((∀ i T j, PairWire.outer1 i (T, j) ≠ v0) ∧ (∀ a, PairWire.lab a ≠ v0) ∧
      (∀ f Sin j, (pairData c K).kinCoord f Sin j ≠ v0)) → False := fun ⟨h1, h2, h3⟩ => by
    rw [symBanks_own K hp', dW_append, dD_prev_ret_zero hr hx, add_zero,
      dD_dComb_own_zero hr (ox_le_one x) (fun s hs => men_of_ox hx hs) h1 h2 h3] at hpos
    exact lt_irrefl _ hpos
  cases v0 with
  | data a => simp [PairWire.isData, PairWire.dataY] at hv0
  | port a => simp [PairWire.readSet] at hr
  | work a => simp [PairWire.readSet] at hr
  | pre a => exact (hzero ⟨by simp, by simp, by simp [PairData.kinCoord, PairData.kinWire]⟩).elim
  | outer2 i w => exact (hzero ⟨by simp, by simp, by simp [PairData.kinCoord, PairData.kinWire]⟩).elim
  | outer1 i0 w =>
    exact dD_next_copied hr rfl (by simp) (fun l q hq => ⟨i0, slot_wire_outer1 hq⟩) hk hx hp
  | lab a0 =>
    exact dD_next_copied hr rfl (by simp) (fun l q hq => by
      obtain ⟨i1, h1, _⟩ := slot_wire_lab hq; exact ⟨i1, h1⟩) hk hx hp
  | inner i S τ r w =>
    refine (dD_next_inner hr hk hx ⟨i, S, τ, r⟩ w.1 w.2 rfl hp).trans ?_
    exact Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num))

theorem pairPos_ne_ret (K' : Fin (nPairs c)) (w) (y : RetT c) : pairPos c K' w ≠ .ret y := by
  unfold pairPos
  rcases (pairData c K').dataSplit w with a | r
  · simp only [Sum.elim_inl]
    obtain ⟨J, hJ⟩ := K'
    cases J with
    | zero => simp [dataPosN]
    | succ J => simp only [dataPosN]; split <;> simp
  · simp

theorem ownSym_ne_ret (K' : Fin (nPairs c)) (w) (y : RetT c) : ownSym c K' w ≠ .ret y := by
  unfold ownSym; split
  · simp
  · exact pairPos_ne_ret _ _ _

theorem recvOr_ne_ret (K' : Fin (nPairs c)) (d) (w) (y : RetT c) : recvOr c K' d w ≠ .ret y := by
  unfold recvOr; split
  · simp
  · exact pairPos_ne_ret _ _ _

/-- A terminal target of pair `y.1` is not read by merged bank `y.1 + 2`. -/
theorem dD_ret_zero (y : RetT c) {p : Poly (Sym c)} (hp : (symBanks c)[y.1.1 + 2]? = some p) :
    dW wt (ox (retPos y)) p = 0 := by
  have hz : ∀ s, s ≠ .ret y → ox (retPos y) s = 0 := by
    intro s hs
    by_contra hn
    cases s with
    | old a => have := ox_old hn; simp [retPos] at this
    | wire w => have := ox_wire hn; simp [retPos, headPos] at this
    | all w =>
      rcases carries_of_mem (ox_all hn) with e | ⟨k, e⟩ <;> simp [retPos, headPos, copyAt] at e
    | recv w d =>
      rcases carries_copyPos w d with e | ⟨k, e⟩ <;> rw [← ox_recv hn] at e <;>
        simp [retPos, headPos, copyAt] at e
    | ret y' =>
      have := ox_ret hn
      simp only [retPos, Sum.inr.injEq, Sum.inl.injEq] at this
      exact hs (by rw [this])
  by_cases hy : y.1.1 + 1 < nPairs c
  · have hp' : (symBanks c)[(⟨y.1.1 + 1, hy⟩ : Fin (nPairs c)).1 + 1]? = some p := hp
    rw [symBanks_next _ hp', dW_append]
    have e1 : dW wt (ox (retPos y)) (if h : y.1.1 + 1 + 1 < nPairs c then
        dCombSym c ⟨y.1.1 + 1 + 1, h⟩ else []) = 0 := by
      split_ifs
      · refine dW_eq_zero_of_reads (P := fun s => s ≠ .ret y) (reads_dCombSym_gen _ ⟨⟨fun a => ?_,
          fun a => ?_, fun K' _ => ⟨fun a => ?_, fun _ _ _ _ _ _ => ?_, fun f Sin => ?_⟩⟩,
          fun _ _ _ => ?_, fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩) hz
        all_goals first
          | exact pairPos_ne_ret _ _ _
          | exact ownSym_ne_ret _ _ _
          | exact recvOr_ne_ret _ _ _ _
          | exact reads_rename _ fun w => recvOr_ne_ret _ _ _ _
      · rfl
    rw [e1, zero_add]
    refine dW_eq_zero_of_reads (P := fun s => s ≠ .ret y) (reads_retWriter_gen _
      ⟨fun _ _ _ _ => recvOr_ne_ret _ _ _ _, fun _ _ _ _ _ => recvOr_ne_ret _ _ _ _,
        fun f Sin => reads_rename _ fun w => recvOr_ne_ret _ _ _ _, fun x e => ?_⟩) hz
    simp only [Sym.ret.injEq] at e
    have := congrArg (fun z : RetT c => z.1.1) e
    simp at this
  · have hlen : (symBanks c).length ≤ y.1.1 + 2 := by rw [symBanks_length]; omega
    rw [List.getElem?_eq_none hlen] at hp
    cases hp

end Banks

/-! ## `lem:count`, incidence half -/

section Incidence

open OccurrenceGraph

/-- The degree of the merged chain: every new monomial has at most `10`
wires, each read by at most `B^47 a^4` monomials of the adjacent blocks. -/
theorem merge_degree_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) :
    (newStage (mergeChain c)).degree ≤ 10 * (2 * (B k ^ 47 * incidence c ^ 4)) := by
  have hB := B_ge k
  have ha := incidence_pos c
  have h40 : B k ^ 40 * incidence c ^ 4 ≤ B k ^ 47 * incidence c ^ 4 :=
    Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num))
  apply degree_bound_live (mergeChain c).banks (mergeChain c).cut 10 _ (merge_degree c)
  · intro j x hcut happ
    rcases x with a | w | ⟨w, kk⟩ | y | z
    · simp [mergeChain_cut, mergeCut] at hcut
    · obtain ⟨K, ⟨v0, hv0⟩⟩ := w
      simp only [mergeChain_cut, mergeCut, Bool.and_eq_true, decide_eq_true_eq] at hcut
      obtain ⟨hj, hr⟩ := hcut
      obtain rfl : j = K.1 := by omega
      exact hits_merge_le _ _ _ fun p hp =>
        (dD_own_bank h hr (x := headPos ⟨K, ⟨v0, hv0⟩⟩) (Or.inl rfl) hk hp).trans h40
    · obtain ⟨K, ⟨v0, hv0⟩⟩ := w
      simp only [mergeChain_cut, mergeCut, decide_eq_true_eq] at hcut
      obtain rfl : j = K.1 := by omega
      exact hits_merge_le _ _ _ fun p hp =>
        (dD_own_bank h (readSet_of_copy kk) (x := copyAt ⟨K, ⟨v0, hv0⟩⟩ kk) (Or.inr ⟨kk, rfl⟩) hk
          hp).trans h40
    · simp only [mergeChain_cut, mergeCut, decide_eq_true_eq] at hcut
      obtain ⟨p, hp, hpos⟩ := dW_pos_of_mem (retPos y) (j + 1) happ
      rw [show j + 1 = y.1.1 + 2 by omega] at hp
      rw [dD_ret_zero y hp] at hpos
      exact absurd hpos (lt_irrefl _)
    · simp [mergeChain_cut, mergeCut] at hcut
  · intro j x hcut happ
    rcases x with a | w | ⟨w, kk⟩ | y | z
    · simp [mergeChain_cut, mergeCut] at hcut
    · obtain ⟨K, ⟨v0, hv0⟩⟩ := w
      simp only [mergeChain_cut, mergeCut, Bool.and_eq_true, decide_eq_true_eq] at hcut
      obtain ⟨hj, hr⟩ := hcut
      obtain rfl : j = K.1 := by omega
      exact hits_merge_le _ _ _ fun p hp =>
        dD_next_bank h hr (x := headPos ⟨K, ⟨v0, hv0⟩⟩) (Or.inl rfl) hk hp
          (dW_pos_of_mem _ _ happ)
    · obtain ⟨K, ⟨v0, hv0⟩⟩ := w
      simp only [mergeChain_cut, mergeCut, decide_eq_true_eq] at hcut
      obtain rfl : j = K.1 := by omega
      exact hits_merge_le _ _ _ fun p hp =>
        dD_next_bank h (readSet_of_copy kk) (x := copyAt ⟨K, ⟨v0, hv0⟩⟩ kk) (Or.inr ⟨kk, rfl⟩) hk hp
          (dW_pos_of_mem _ _ happ)
    · simp only [mergeChain_cut, mergeCut, decide_eq_true_eq] at hcut
      refine hits_merge_le _ _ _ fun p hp => ?_
      rw [show j + 1 = y.1.1 + 2 by omega] at hp
      exact le_of_eq_of_le (dD_ret_zero y hp) (Nat.zero_le _)
    · simp [mergeChain_cut, mergeCut] at hcut

/-- **`lem:count`, incidence half** (`a' ≤ K a^4`): for every chain of degree
`≤ k`, the merged chain of one merge pass has incidence
`≤ Kc k · (incidence c)^4 + 1` (the `+1` because `incidence` is the
two-sided degree plus one). Only `def:hd-chain`(iv) is assumed. -/
theorem merge_incidence_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) :
    incidence (mergeChain c) ≤ Kc k * incidence c ^ 4 + 1 := by
  rw [incidence_eq_newStage]
  refine Nat.add_le_add_right ((merge_degree_le h hk).trans ?_) 1
  have hBr : B k ^ 47 ≤ roles k := by
    unfold B roles
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold Kc
  calc 10 * (2 * (B k ^ 47 * incidence c ^ 4)) = 20 * B k ^ 47 * incidence c ^ 4 := by ring
    _ ≤ 12 * roles k * 5 * incidence c ^ 4 := by
        refine Nat.mul_le_mul_right _ ?_
        calc 20 * B k ^ 47 ≤ 20 * roles k := Nat.mul_le_mul_left _ hBr
          _ ≤ 12 * roles k * 5 := by omega

end Incidence

end

end DepthReduction.Manuscript.Merge.Inc
