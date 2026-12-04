module

public import DepthReduction.Manuscript.MergeCountAux4

/-! # Monomial count of one merge pass: the blocks (helper for `lem:count`)

Helper for `Manuscript.MergeCount` (arXiv v1, counting.tex,
`lem:count`, "Monomial count")
section 12.

* `cnt_labWriteSym_le`: the label write `Σ v_0(a) t_a` of block `J`, the
  copies of `t_a` charged to the monomials `M_1 ∋ a` (`IsHD`: every `Y_0`
  wire of a pair is read by its first bank);
* `cnt_retWriter_le`: the retired-frame writer of pair `K`, charged to the
  monomials of pair `K` containing the wire;
* `cnt_symBank_le`, `cnt_symLast_le`: merged block `J` has
  `≤ B^47 (S_J + S_{J-1})` monomials, `S_K = Σ_{M ∈ pair K} Gw(M)`;
* **`merge_sites_le_Gw`**: `L' ≤ B^48 Σ_u Gw(u) ≤ B^48 · #placements`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge.Count

open Circuit Bank Pair PairData Width

noncomputable section

/-! ## Exchanging sums -/

section Exchange

theorem sum_mem_comm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (s : α → Finset β)
    (g : β → ℕ) :
    ∑ a, ∑ b ∈ s a, g b = ∑ b, (Finset.univ.filter fun a => b ∈ s a).card * g b := by
  have h : ∀ a, ∑ b ∈ s a, g b = ∑ b, if b ∈ s a then g b else 0 := fun a => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

end Exchange

/-! ## The label write -/

section LabWrite

variable {c : ActiveChain}

theorem has1_nonempty (h : IsHD c) (J : Fin (nPairs c))
    (a : {a : (pairData c J).Y // (pairData c J).side a = .y0}) :
    (has1 (pairData c J) a.1).Nonempty := by
  have hc : c.cut (2 * J) a.1.1.1 = true := ySide_y0.mp a.2
  have hu : uses c (2 * J) a.1.1.1 = true := by
    have ha := a.1.2
    simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at ha
    rcases ha with (⟨_, hu⟩ | hc1) | ⟨hc2, _⟩
    · exact hu
    · have := h.unique _ _ _ hc hc1; omega
    · have := h.unique _ _ _ hc hc2; omega
  obtain ⟨i, hi, ha⟩ := exists_pos_of_uses a.1 hu
  obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem ha
  exact ⟨⟨⟨i, hi⟩, List.ne_nil_of_mem ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp⟩, hpa⟩⟩

theorem card_has1_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T1)
    {Y : Type*} [Fintype Y] (f : Y → (pairData c K).Y) (hf : Function.Injective f) :
    (Finset.univ.filter fun a : Y => i ∈ has1 (pairData c K) (f a)).card ≤ k := by
  rw [← Finset.card_map ⟨f, hf⟩]
  refine (Finset.card_le_card (t := Finset.univ.image ((pairData c K).wire1 i)) ?_).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; exact k1_le hk K i))
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩

theorem card_has2_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T2) :
    (Finset.univ.filter fun a : (pairData c K).Y => i ∈ has2 (pairData c K) a).card ≤ k := by
  refine (Finset.card_le_card (t := Finset.univ.image ((pairData c K).wire2 i)) ?_).trans
    (Finset.card_image_le.trans ?_)
  · intro a ha
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  · rw [Finset.card_univ, Fintype.card_fin]; exact k2_le hk K i

theorem mem_has1_cut {J : Fin (nPairs c)} {a : {a : (pairData c J).Y // (pairData c J).side a = .y0}}
    {i1 : (pairData c J).T1} (hi : i1 ∈ has1 (pairData c J) a.1) :
    PrevNbr J a.1.1 (site1 J i1) := by
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
  have := prevNbr_of_cut (J := J) (i1 := i1) (p := p) (by rw [hp]; exact ySide_y0.mp a.2)
  rwa [hp] at this

/-- **The label write** of block `J`. -/
theorem cnt_labWriteSym_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) :
    cnt (labWriteSym c J) ≤ B k ^ 25 * ∑ i : (pairData c J).T1, Gw c (site1 J i) := by
  have hB := B_ge k
  have hkB := k_le_B k
  unfold labWriteSym cnt
  rw [cntW_sum_map, sum_toList_map]
  have hterm : ∀ a : {a : (pairData c J).Y // (pairData c J).side a = .y0},
      cntW wt (mul (v0Sym c J a.1 .write) (lit (ownSym c J (.lab a)))) ≤
      B k ^ 23 * ∑ i1 ∈ has1 (pairData c J) a.1, Gw c (site1 J i1) := by
    intro a
    rw [cntW_mul, cntW_lit, ownSym_lab]
    have hV : ∀ i1 ∈ has1 (pairData c J) a.1, cnt (v0Sym c J a.1 .write) ≤
        B k ^ 21 * S2 c (site1 J i1) := fun i1 hi =>
      (cnt_v0Sym_le hk J a.1 .write _ (mem_has1_cut hi)).trans (two_add_le (one_le_S2 _))
    have hW := (wt_all_le (c := c) ⟨J, ⟨.lab a, rfl⟩⟩).trans
      (Nat.add_le_add_left (receivers_lab_le hk J a) 1)
    have hne := has1_nonempty h J a
    have h1 : 1 ≤ ∑ _i1 ∈ has1 (pairData c J) a.1, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_pos.mpr hne
    calc cnt (v0Sym c J a.1 .write) * wt (Sym.all ⟨J, ⟨.lab a, rfl⟩⟩)
        ≤ cnt (v0Sym c J a.1 .write) *
          ∑ i1 ∈ has1 (pairData c J) a.1, ((adjOf J i1).card + 4 * k + 1) := by
          refine Nat.mul_le_mul_left _ (hW.trans ?_)
          have : ∑ i1 ∈ has1 (pairData c J) a.1, ((adjOf J i1).card + 4 * k + 1) =
              ∑ i1 ∈ has1 (pairData c J) a.1, ((adjOf J i1).card + 4 * k) +
              ∑ _i1 ∈ has1 (pairData c J) a.1, 1 := Finset.sum_add_distrib
          omega
      _ = ∑ i1 ∈ has1 (pairData c J) a.1,
          cnt (v0Sym c J a.1 .write) * ((adjOf J i1).card + 4 * k + 1) := Finset.mul_sum _ _ _
      _ ≤ ∑ i1 ∈ has1 (pairData c J) a.1, B k ^ 23 * Gw c (site1 J i1) :=
          Finset.sum_le_sum fun i1 hi => by
            have e1 := hV i1 hi
            have e2 := card_adjOf_le J i1
            have hA := one_le_A (c := c) (site1 J i1)
            have e3 : (adjOf J i1).card + 4 * k + 1 ≤ B k ^ 2 * A c (site1 J i1) := by
              have : 2 + 4 * B k ≤ B k ^ 2 := by
                have := le_mul_pow (b := B k) (c := 5) 1 (by omega)
                simp only [pow_one] at this
                nlinarith
              nlinarith
            calc _ ≤ B k ^ 21 * S2 c (site1 J i1) * (B k ^ 2 * A c (site1 J i1)) :=
                  Nat.mul_le_mul e1 e3
              _ = B k ^ 23 * (A c (site1 J i1) * S2 c (site1 J i1)) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ (A_mul_S2_le_Gw _)
      _ = _ := by rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [← Finset.mul_sum]
  rw [sum_mem_comm (fun a : {a : (pairData c J).Y // (pairData c J).side a = .y0} =>
    has1 (pairData c J) a.1) (fun i1 => Gw c (site1 J i1))]
  calc B k ^ 23 * ∑ i1, (Finset.univ.filter fun a : {a : (pairData c J).Y //
          (pairData c J).side a = .y0} => i1 ∈ has1 (pairData c J) a.1).card *
          Gw c (site1 J i1)
      ≤ B k ^ 23 * ∑ i1, B k * Gw c (site1 J i1) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i1 _ => Nat.mul_le_mul_right _ ?_)
        exact (card_has1_le hk J i1 Subtype.val Subtype.val_injective).trans hkB
    _ ≤ B k ^ 25 * ∑ i : (pairData c J).T1, Gw c (site1 J i) := by
        rw [← Finset.mul_sum, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        calc B k ^ 23 * B k = B k ^ 24 := by ring
          _ ≤ _ := B_pow_mono k (by norm_num)

end LabWrite

/-! ## The retired-frame writer -/

section RetWriter

variable {c : ActiveChain}

/-- `S_K = Σ_{M ∈ pair K} Gw(M)`. -/
def SK (c : ActiveChain) (K : ℕ) : ℕ :=
  ∑ i : (pairData c K).T1, Gw c (site1 K i) + ∑ i : (pairData c K).T2, Gw c (site2 K i)

theorem cnt_retFrame_le {k : ℕ} (hk : DegreeLE c k) (K : Fin (nPairs c))
    (x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}) :
    cnt (retFrame c K x) ≤ B k ^ 20 * (∑ i ∈ has1 (pairData c K) x.1.2, Gw c (site1 K i) +
      ∑ i ∈ has2 (pairData c K) x.1.2, Gw c (site2 K i)) := by
  have hB := B_ge k
  have h1 : B k ^ 6 * (has1 (pairData c K) x.1.2).card ≤
      B k ^ 20 * ∑ i ∈ has1 (pairData c K) x.1.2, Gw c (site1 K i) := by
    refine Nat.mul_le_mul (B_pow_mono k (by norm_num)) ?_
    calc (has1 (pairData c K) x.1.2).card = ∑ _i ∈ has1 (pairData c K) x.1.2, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_Gw _
  have h2 : B k ^ 20 * ∑ i ∈ has2 (pairData c K) x.1.2, A c (site2 K i) ^ 2 ≤
      B k ^ 20 * ∑ i ∈ has2 (pairData c K) x.1.2, Gw c (site2 K i) :=
    Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => A_sq_le_Gw _)
  unfold retFrame
  split
  · exact (cnt_m1AtRM_le K hk _ _).trans (h1.trans (by rw [mul_add]; omega))
  · exact (cnt_m1AtRM_le K hk _ _).trans (h1.trans (by rw [mul_add]; omega))
  · exact (cnt_m2AtR_le K hk _ _).trans (h2.trans (by rw [mul_add]; omega))
  · exact (cnt_m2AtR_le K hk _ _).trans (h2.trans (by rw [mul_add]; omega))

/-- **The retired-frame writer** of pair `K`. -/
theorem cnt_retWriter_le {k : ℕ} (hk : DegreeLE c k) (K : Fin (nPairs c)) :
    cnt (retWriter c K) ≤ B k ^ 23 * SK c K := by
  have hB := B_ge k
  have hkB := k_le_B k
  unfold retWriter cnt
  rw [cntW_sum_map, sum_toList_map]
  let f : ActiveY c K → ℕ := fun a => B k ^ 20 * (∑ i ∈ has1 (pairData c K) a, Gw c (site1 K i) +
    ∑ i ∈ has2 (pairData c K) a, Gw c (site2 K i))
  calc _ ≤ ∑ x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}, f x.1.2 :=
        Finset.sum_le_sum fun x _ => by
          rw [cntW_mul, cntW_lit, wt_ret, mul_one]
          exact cnt_retFrame_le hk K x
    _ ≤ ∑ y : Ret × ActiveY c K, f y.2 := by
        refine le_trans (le_of_eq (Finset.sum_subtype (Finset.univ.filter
          (fun y : Ret × ActiveY c K => retActive c K y.1 y.2 = true)) (fun x => by simp)
          (fun y => f y.2)).symm) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = 4 * ∑ a : ActiveY c K, f a := by
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_ret]
    _ = 4 * (B k ^ 20 * (∑ i, (Finset.univ.filter fun a : ActiveY c K =>
          i ∈ has1 (pairData c K) a).card * Gw c (site1 K i) +
          ∑ i, (Finset.univ.filter fun a : ActiveY c K =>
          i ∈ has2 (pairData c K) a).card * Gw c (site2 K i))) := by
        simp only [f]
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_mem_comm (fun a : ActiveY c K => has1 (pairData c K) a) (fun i => Gw c (site1 K i)),
          sum_mem_comm (fun a : ActiveY c K => has2 (pairData c K) a) (fun i => Gw c (site2 K i))]
    _ ≤ 4 * (B k ^ 20 * (∑ i : (pairData c K).T1, k * Gw c (site1 K i) +
          ∑ i : (pairData c K).T2, k * Gw c (site2 K i))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_has1_le hk K i id
            Function.injective_id))
          (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_has2_le hk K i))))
    _ ≤ B k ^ 23 * SK c K := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        unfold SK
        have : 4 * (B k ^ 20 * (k * (∑ i : (pairData c K).T1, Gw c (site1 K i) +
            ∑ i : (pairData c K).T2, Gw c (site2 K i)))) =
            (4 * k * B k ^ 20) * (∑ i : (pairData c K).T1, Gw c (site1 K i) +
            ∑ i : (pairData c K).T2, Gw c (site2 K i)) := by ring
        rw [this]
        refine Nat.mul_le_mul_right _ ?_
        calc 4 * k * B k ^ 20 ≤ B k * B k * B k ^ 20 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hkB)
          _ ≤ B k ^ 23 := by
              have : B k * B k * B k ^ 20 = B k ^ 22 := by ring
              rw [this]; exact B_pow_mono k (by norm_num)

end RetWriter

/-! ## The blocks and the total -/

section Total

variable {c : ActiveChain}

theorem cnt_dCombSym_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) :
    cnt (dCombSym c J) ≤ B k ^ 47 * SK c J := by
  unfold dCombSym cnt
  rw [cntW_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e1 := cnt_κ1SwSym_le hk J
  have e2 := cnt_innerSwSym_le hk J
  have e3 := cnt_labWriteSym_le h hk J
  unfold cnt at e1 e2 e3
  unfold SK
  generalize ∑ i : (pairData c J).T1, Gw c (site1 J i) = X at *
  generalize ∑ i : (pairData c J).T2, Gw c (site2 J i) = Y at *
  have hB := B_ge k
  have p1 : B k ^ 45 ≤ B k ^ 46 := B_pow_mono k (by norm_num)
  have p2 : B k ^ 31 ≤ B k ^ 46 := B_pow_mono k (by norm_num)
  have p3 : B k ^ 25 ≤ B k ^ 46 := B_pow_mono k (by norm_num)
  have p4 : 3 * B k ^ 46 ≤ B k ^ 47 := le_mul_pow 46 (by omega)
  have q1 := Nat.mul_le_mul_right X p1
  have q2 := Nat.mul_le_mul_right (X + Y) p2
  have q3 := Nat.mul_le_mul_right X p3
  have q4 := Nat.mul_le_mul_right (X + Y) p4
  nlinarith

theorem cnt_symBank_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) (J : Fin (nPairs c)) :
    cnt (symBank c J) ≤ B k ^ 47 * (SK c J + if J.1 = 0 then 0 else SK c (J.1 - 1)) := by
  unfold symBank cnt
  rw [cntW_append, mul_add]
  refine Nat.add_le_add (cnt_dCombSym_le h hk J) ?_
  split_ifs with h0
  · simp
  · refine (cnt_retWriter_le hk _).trans (Nat.mul_le_mul_right _ (B_pow_mono k (by norm_num)))

theorem cnt_symLast_le {k : ℕ} (hk : DegreeLE c k) :
    cnt (symLast c) ≤ B k ^ 47 * ∑ K : Fin (nPairs c), SK c K := by
  unfold symLast
  split_ifs with h0
  · refine (cnt_retWriter_le hk _).trans (Nat.mul_le_mul (B_pow_mono k (by norm_num)) ?_)
    exact Finset.single_le_sum (f := fun K : Fin (nPairs c) => SK c K)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)))
  · simp [cnt]

theorem sum_shift_le (n : ℕ) (S : ℕ → ℕ) :
    ∑ J : Fin n, (if J.1 = 0 then 0 else S (J.1 - 1)) ≤ ∑ J : Fin n, S J.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun J => if J = 0 then 0 else S (J - 1)),
    Fin.sum_univ_eq_sum_range S]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
      (fun _ _ _ => Nat.zero_le _)

/-- The monomials of all pairs are distinct old sites. -/
theorem sum_SK_le : ∑ K : Fin (nPairs c), SK c K ≤ ∑ u, Gw c u := by
  classical
  let f : (Σ K : Fin (nPairs c), (pairData c K).T1 ⊕ (pairData c K).T2) →
      OccurrenceGraph.Site c.banks := fun z => Sum.elim (site1 z.1) (site2 z.1) z.2
  have hf : Function.Injective f := by
    rintro ⟨K, i | i⟩ ⟨K', i' | i'⟩ e <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at e
    · have hK : K = K' := Fin.ext (by have := congrArg (fun v => v.1.val) e; simp at this; omega)
      subst hK; rw [site1_injective K e]
    · have := congrArg (fun v => v.1.val) e; simp at this; omega
    · have := congrArg (fun v => v.1.val) e; simp at this; omega
    · have hK : K = K' := Fin.ext (by have := congrArg (fun v => v.1.val) e; simp at this; omega)
      subst hK; rw [site2_injective K e]
  have e : ∑ K : Fin (nPairs c), SK c K = ∑ z, Gw c (f z) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Fintype.sum_sum_type]
    rfl
  rw [e, ← Finset.sum_image (f := Gw c) (s := Finset.univ) (g := f) (fun x _ y _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- **The monomial count of one merge pass** (`lem:count`, "Monomial count"):
`L' ≤ B^48 Σ_u A(u)^2 Σ_{v ∈ N[u]} A(v)^2`. -/
theorem merge_sites_le_Gw (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) :
    (mergeChain c).sites ≤ B k ^ 48 * ∑ u, Gw c u := by
  rw [merge_sites]
  change ((symBanks c).map cnt).sum ≤ _
  simp only [symBanks, List.map_append, List.map_map, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show ((List.finRange (nPairs c)).map (cnt ∘ symBank c)).sum =
      ∑ J : Fin (nPairs c), cnt (symBank c J) by
    rw [← List.sum_ofFn, List.ofFn_eq_map]; rfl]
  have e1 : ∑ J : Fin (nPairs c), cnt (symBank c J) ≤
      B k ^ 47 * (∑ K : Fin (nPairs c), SK c K + ∑ K : Fin (nPairs c), SK c K) := by
    refine (Finset.sum_le_sum fun J _ => cnt_symBank_le h hk J).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_shift_le _ (SK c)) _)
  have e2 := cnt_symLast_le (c := c) hk
  have e3 := sum_SK_le (c := c)
  have hB := B_ge k
  have p : 3 * B k ^ 47 ≤ B k ^ 48 := le_mul_pow 47 (by omega)
  generalize ∑ K : Fin (nPairs c), SK c K = X at *
  generalize ∑ u, Gw c u = Y at *
  calc _ ≤ B k ^ 47 * (X + X) + B k ^ 47 * X := Nat.add_le_add e1 e2
    _ = 3 * B k ^ 47 * X := by ring
    _ ≤ B k ^ 48 * Y := Nat.mul_le_mul p e3

end Total

end

end DepthReduction.Manuscript.Merge.Count
