module

public import DepthReduction.Manuscript.MergeChain

/-! # Width of the fresh register of one merge pass (helper for `mergeRes_card`)

Helper for `Manuscript.MergePass` (`mergeRes_card`; arXiv v1, `counting.tex`,
`lem:general-merge`(c) "Width", the proof of `lem:count` ("inner-catalyst
budget": `I_1 + I_2 + I_3 = O(L + La)`, "the total number of destination
copies... is `O(La)`"), and the width sum `W = w_0 + Σ_j |R_j|` of
`thm:hd-compression`).

The fresh register `R = PairRes ⊕ Copy ⊕ RetT ⊕ PassScratch` of a pass on an
HD chain of degree `≤ k` with `L` monomials and incidence `a = deg + 1` has
`|R| ≤ Kw k · L · a` wires (`Width.card_res_le`), where
`Kw k = 4096 (scratchConst (max k 5) + 2) · 64^k (k+1)`. The count:

* **one pair** (`card_pairWire_le`, `card_pairRes_le`): `5 |Y|` Bell, work,
  erasure and label wires, `4^k` outer catalyst wires per monomial, and
  `992 ≤ 1024` wires per inner catalyst (`lem:general-merge`(c)); under
  `IsHD` every wire of a pair is read by one of its two banks, so
  `|Y| ≤ k (L_1 + L_2)` (`card_activeY_le`);
* **inner catalysts** (`hPrime_length_le`, `card_innerIdx_le`): the factor
  list `h'_S` of a piece of `M_2` has `O_k(1 + #{M_1 sharing a Y_1 wire})`
  entries (`adjSet`); each such `(M_1, M_2)` is an occurrence-graph edge
  (`forward_of_adj`), so there are `O_k(L_2 + Σ deg)` inner catalysts;
* **copies** (`card_copy_le`, `card_goodSet_le`): every receiver of a record
  wire in the merged banks is one of six explicit incidence families
  (`goodSet`; `mem_goodSet_of_receivers`, by a traversal of the symbolic
  banks): the literal wires of an inner catalyst and its receiver `inRecv`,
  `κ_2(M_2)` with a terminal target or a label write of a wire of `M_2`, or
  with an old edge `(M_2, v)` of the occurrence graph, and `κ_1(M_1)` or a
  label wire of `M_1` with a terminal target of a wire of `M_1`; together
  `O_k(L a)`;
* **terminal targets** (`card_retT_le`): `≤ 4 |Y|` per pair;
* **scratch** (`card_passScratch_le`): `scratchConst (max k 5)` times the
  fresh wires of each pair (`PairData.scratch_card`).

Also here (used by `Manuscript.MergePass`): `length_le_of_mem_pairBank`,
`maxArity_le` (the arity of every pair is at most the degree of the chain).
-/
@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData

/-! ## Degree of the pairs -/

section Arity

theorem foldr_max_le {l : List ℕ} {k : ℕ} (h : ∀ n ∈ l, n ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (h a (by simp)) (ih fun n hn => h n (List.mem_cons_of_mem _ hn))

variable {c : ActiveChain}

theorem length_le_of_mem_pairBank {k J i : ℕ} (hk : DegreeLE c k) {t : List (ActiveY c J)}
    (ht : t ∈ pairBank c J i) : t.length ≤ k := by
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact (List.length_filterMap_le _ _).trans (hk _ (bankAt_mem ht₀) t₀ ht₀)

/-- The maximal arity of every pair is at most the degree of the chain. -/
theorem maxArity_le {k : ℕ} (hk : DegreeLE c k) (J : ℕ) : (pairData c J).maxArity ≤ k := by
  apply foldr_max_le
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  rcases List.mem_append.mp ht with ht | ht
  · exact length_le_of_mem_pairBank hk ht
  · exact length_le_of_mem_pairBank hk ht

end Arity

/-- The polynomial constant `Q(k) = 64^k (k+1)` of the width bounds. -/
def widthQ (k : ℕ) : ℕ := 64 ^ k * (k + 1)

/-- The width constant of one merge pass: `|R| ≤ Kw k · L · a` for degree
`≤ k`. It is
`2^{O(k)}` times the compiled-scratch constant `scratchConst (max k 5)` of
`Manuscript.PairPrograms`. -/
def Kw (k : ℕ) : ℕ := 4096 * (scratchConst (max k 5) + 2) * widthQ k

namespace Width

noncomputable section

section Generic

variable (P : PairData)

/-- The monomials of `D_1` sharing a `Y_1` wire with the monomial `i2` of
`D_2` (the adjacent old edges `(M_1, M_2)` of the pair). -/
def adjSet (i2 : P.T2) : Finset P.T1 :=
  Finset.univ.filter fun i1 =>
    ∃ p q, P.side (P.wire2 i2 p) = .y1 ∧ P.wire2 i2 p = P.wire1 i1 q

theorem lit_t_le (l : Lit P) : l.t ≤ 3 := by
  cases l <;> simp [Lit.t]

theorem card_reg_le (k : ℕ) : Fintype.card (CatalystSplitting.Reg k) ≤ 4 ^ k := by
  rw [CatalystSplitting.card_reg, show (4 : ℕ) ^ k = 2 ^ k * 2 ^ k by
    rw [← mul_pow]; norm_num]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem card_reg_le_of_le {k K : ℕ} (h : k ≤ K) :
    Fintype.card (CatalystSplitting.Reg k) ≤ 4 ^ K :=
  (card_reg_le k).trans (Nat.pow_le_pow_right (by norm_num) h)

theorem card_subsets_le (k : ℕ) : Fintype.card (CatalystSplitting.Subsets k) ≤ 2 ^ k := by
  rw [CatalystSplitting.card_subsets]; exact Nat.sub_le _ _

/-- The code of a pair wire by its kind. -/
def wireCode : PairWire P → P.Y ⊕ P.Y ⊕ P.Y ⊕ P.Y ⊕ P.Y ⊕
    (Σ i : P.T1, CatalystSplitting.Reg (P.k1 i)) ⊕ (Σ i : P.T2, CatalystSplitting.Reg (P.k2 i)) ⊕
    (Σ x : P.InnerIdx, CatalystSplitting.Reg (P.tOf x + 2))
  | .data a => .inl a
  | .port a => .inr (.inl a)
  | .work a => .inr (.inr (.inl a))
  | .pre a => .inr (.inr (.inr (.inl a.1)))
  | .lab a => .inr (.inr (.inr (.inr (.inl a.1))))
  | .outer1 i w => .inr (.inr (.inr (.inr (.inr (.inl ⟨i, w⟩)))))
  | .outer2 i w => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, w⟩))))))
  | .inner i S τ r w => .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨i, S, τ, r⟩, w⟩))))))

theorem wireCode_injective : Function.Injective (wireCode P) := by
  intro w w' h
  cases w <;> cases w' <;> simp only [wireCode, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  all_goals try first
    | (subst h; rfl)
    | (congr 1; exact Subtype.ext h)
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1; cases h2; rfl
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1; cases h2; rfl
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h1
    subst h3; cases h4
    cases h2; rfl

theorem card_pairWire_le : Fintype.card (PairWire P) ≤ 5 * Fintype.card P.Y +
    (∑ i : P.T1, 4 ^ P.k1 i) + (∑ i : P.T2, 4 ^ P.k2 i) + 1024 * Fintype.card P.InnerIdx := by
  refine (Fintype.card_le_of_injective _ (wireCode_injective P)).trans ?_
  generalize hN : Fintype.card P.InnerIdx = N
  simp only [Fintype.card_sum, Fintype.card_sigma]
  have h1 : ∑ i : P.T1, Fintype.card (CatalystSplitting.Reg (P.k1 i)) ≤ ∑ i : P.T1, 4 ^ P.k1 i :=
    Finset.sum_le_sum fun i _ => card_reg_le _
  have h2 : ∑ i : P.T2, Fintype.card (CatalystSplitting.Reg (P.k2 i)) ≤ ∑ i : P.T2, 4 ^ P.k2 i :=
    Finset.sum_le_sum fun i _ => card_reg_le _
  have h3 : ∑ x : P.InnerIdx, Fintype.card (CatalystSplitting.Reg (P.tOf x + 2)) ≤
      ∑ _x : P.InnerIdx, 1024 :=
    Finset.sum_le_sum fun x _ => card_reg_le_of_le (K := 5) (by
      have := lit_t_le P (P.litOf x); simp only [tOf]; omega)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN] at h3
  omega

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    nlinarith

variable {P}

theorem card_odd_s1_le (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) :
    ((Finset.univ : Finset {a : P.Y // P.side a = .y1}).filter
      fun a => Odd (P.s1 i2 S a.1)).card ≤ P.k2 i2 := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine (Finset.card_le_card (t := Finset.univ.image (P.wire2 i2)) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro a ha
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  have hodd := (Finset.mem_filter.mp ha').2
  have hne : (S.1.filter fun p => P.side (P.wire2 i2 p) = .y1 ∧ P.wire2 i2 p = a.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    simp only [s1, he, Finset.card_empty] at hodd; exact absurd hodd (by decide)
  obtain ⟨p, hp⟩ := hne
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩

theorem card_odd_s2_le (i2 : P.T2) (S : CatalystSplitting.Subsets (P.k2 i2)) :
    ((Finset.univ : Finset P.Y).filter fun a => Odd (P.s2 i2 S a)).card ≤ P.k2 i2 := by
  refine (Finset.card_le_card (t := Finset.univ.image (P.wire2 i2)) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro a ha
  have hodd := (Finset.mem_filter.mp ha).2
  have hne : (S.1.filter fun p => P.side (P.wire2 i2 p) = .y2 ∧ P.wire2 i2 p = a).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    simp only [s2, he, Finset.card_empty] at hodd; exact absurd hodd (by decide)
  obtain ⟨p, hp⟩ := hne
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩

theorem card_odd_mult_le {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (i2 : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 i2)) :
    ((Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
      fun x => Odd (P.mult i2 S x.1 x.2)).card ≤ (adjSet P i2).card * 2 ^ k := by
  refine (Finset.card_le_card (t := (adjSet P i2).sigma fun _ => Finset.univ) ?_).trans ?_
  · intro x hx
    have hodd := (Finset.mem_filter.mp hx).2
    have hne : ((S.1 ×ˢ x.2.1).filter fun pq => P.side (P.wire2 i2 pq.1) = .y1 ∧
        P.wire2 i2 pq.1 = P.wire1 x.1 pq.2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      simp only [mult, he, Finset.card_empty] at hodd; exact absurd hodd (by decide)
    obtain ⟨pq, hpq⟩ := hne
    have h := (Finset.mem_filter.mp hpq).2
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq.1, pq.2, h.1, h.2⟩
  · rw [Finset.card_sigma]
    calc ∑ i1 ∈ adjSet P i2, (Finset.univ : Finset (CatalystSplitting.Subsets (P.k1 i1))).card
        ≤ ∑ _i1 ∈ adjSet P i2, 2 ^ k := Finset.sum_le_sum fun i1 _ => by
          rw [Finset.card_univ]
          exact (card_subsets_le _).trans (Nat.pow_le_pow_right (by norm_num) (hk1 i1))
      _ = _ := by simp

theorem length_evens_le {k K : ℕ} (hk : 1 ≤ k) (h : k ≤ K) : (evens hk).length ≤ 2 ^ K := by
  unfold evens
  rw [Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans (by
    rw [Finset.card_univ, ZMod.card]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem card_switchEdges_le {k K : ℕ} (hk : 1 ≤ k) (h : k ≤ K) (T : CatalystSplitting.Subsets k) :
    (Popout.switchEdges hk T).card ≤ 4 ^ K := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_right (by norm_num) h

/-- The factor list `h'_S` of a piece of a monomial `M_2` has
`O_k(1 + #{adjacent M_1})` entries (`lem:count`, inner-catalyst budget). -/
theorem hPrime_length_le {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (i2 : P.T2) (hk2 : P.k2 i2 ≤ k)
    (S : CatalystSplitting.Subsets (P.k2 i2)) :
    (P.hPrime i2 S).length ≤ 3 * k + (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k) := by
  rw [PairData.hPrime]
  simp only [List.length_append]
  have e1 := length_flatMap_le ((Finset.univ : Finset {a : P.Y // P.side a = .y1}).filter
      fun a => Odd (P.s1 i2 S a.1)).toList (fun a => [Lit.beta1 a.1, Lit.erase a]) 2
      (fun _ _ => by simp)
  have e2 := card_odd_s1_le i2 S
  have e3 := card_odd_s2_le i2 S
  have e4 := length_flatMap_le ((Finset.univ : Finset (Σ i1 : P.T1,
      CatalystSplitting.Subsets (P.k1 i1))).filter fun x => Odd (P.mult i2 S x.1 x.2)).toList
    (fun x => ((evens (P.k1_pos x.1)).map fun u => Lit.pair x.1 x.2 u) ++
      ((Popout.switchEdges (P.k1_pos x.1) x.2).toList.flatMap fun e =>
        x.2.1.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p)) (2 ^ k + 4 ^ k * k) (by
      intro x _
      simp only [List.length_append, List.length_map]
      have := length_evens_le (P.k1_pos x.1) (hk1 x.1)
      have := length_flatMap_le (Popout.switchEdges (P.k1_pos x.1) x.2).toList
        (fun e => x.2.1.toList.map fun p => Lit.edge x.1 x.2 e.1 e.2 p) k (fun _ _ => by
          simp only [List.length_map, Finset.length_toList]
          exact (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (hk1 x.1)))
      have := card_switchEdges_le (P.k1_pos x.1) (hk1 x.1) x.2
      rw [Finset.length_toList] at *
      nlinarith)
  have e5 := card_odd_mult_le hk1 i2 S
  rw [Finset.length_toList] at e1 e4
  rw [List.length_map, Finset.length_toList]
  have : ((Finset.univ : Finset (Σ i1 : P.T1, CatalystSplitting.Subsets (P.k1 i1))).filter
      fun x => Odd (P.mult i2 S x.1 x.2)).card * (2 ^ k + 4 ^ k * k) ≤
      (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k) := Nat.mul_le_mul_right _ e5
  omega

theorem card_tau_le {k : ℕ} (i2 : P.T2) (hk2 : P.k2 i2 ≤ k) (S : CatalystSplitting.Subsets (P.k2 i2)) :
    Fintype.card (P.Tau i2 S) ≤ 2 ^ k :=
  (Fintype.card_subtype_le _).trans (by
    rw [ZMod.card]; exact Nat.pow_le_pow_right (by norm_num) hk2)

/-- The inner catalysts of a pair: `O_k(L_2 + #edges (M_1, M_2))`. -/
theorem card_innerIdx_le {k : ℕ} (hk1 : ∀ i, P.k1 i ≤ k) (hk2 : ∀ i, P.k2 i ≤ k) :
    Fintype.card P.InnerIdx ≤ ∑ i2 : P.T2,
      4 ^ k * (3 * k + (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k)) := by
  simp only [InnerIdx, Fintype.card_sigma, Fintype.card_fin]
  refine Finset.sum_le_sum fun i2 _ => ?_
  calc ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S, (P.hPrime i2 S).length
      ≤ ∑ S : CatalystSplitting.Subsets (P.k2 i2), ∑ _τ : P.Tau i2 S,
          (3 * k + (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k)) :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun _ _ => hPrime_length_le hk1 i2 (hk2 i2) S
    _ ≤ ∑ _S : CatalystSplitting.Subsets (P.k2 i2), 2 ^ k *
          (3 * k + (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k)) :=
        Finset.sum_le_sum fun S _ => by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_tau_le i2 (hk2 i2) S)
    _ ≤ 2 ^ k * (2 ^ k * (3 * k + (adjSet P i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k))) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_subsets_le _).trans
            (Nat.pow_le_pow_right (by norm_num) (hk2 i2)))
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end Generic

/-! ## Sites of the monomials of a pair -/

section Sites

variable {c : ActiveChain}

theorem lt_length_of_bankAt {j i : ℕ} (h : i < (bankAt c j).length) : j < c.banks.length := by
  by_contra hj
  rw [bankAt_of_le j (by omega)] at h
  simp at h

/-- The occurrence-graph site of position `i` of bank `j`. -/
def siteOf (j i : ℕ) (h : i < (bankAt c j).length) : OccurrenceGraph.Site c.banks :=
  ⟨⟨j, lt_length_of_bankAt h⟩, ⟨i, by
    have := h; rw [bankAt_eq_getElem j (lt_length_of_bankAt h)] at this; simpa using this⟩⟩

@[simp] theorem siteOf_fst (j i : ℕ) (h) : (siteOf (c := c) j i h).1.val = j := rfl

@[simp] theorem siteOf_snd (j i : ℕ) (h) : (siteOf (c := c) j i h).2.val = i := rfl

theorem term_siteOf (j i : ℕ) (h : i < (bankAt c j).length) :
    OccurrenceGraph.term c.banks (siteOf j i h) = (bankAt c j)[i] := by
  unfold OccurrenceGraph.term siteOf
  simp only [List.get_eq_getElem]
  congr 1
  exact (bankAt_eq_getElem j (lt_length_of_bankAt h)).symm

theorem siteOf_inj {j i i' : ℕ} {h : i < (bankAt c j).length} {h' : i' < (bankAt c j).length}
    (e : siteOf j i h = siteOf j i' h') : i = i' := by
  have := congrArg (fun v => v.2.val) e
  simpa using this

/-- The site of a monomial `M_1` of pair `K` (bank `2K`). -/
def site1 (K : ℕ) (i : (pairData c K).T1) : OccurrenceGraph.Site c.banks :=
  siteOf (2 * K) i.1.1 (by simpa [pairBank] using i.1.2)

/-- The site of a monomial `M_2` of pair `K` (bank `2K+1`). -/
def site2 (K : ℕ) (i : (pairData c K).T2) : OccurrenceGraph.Site c.banks :=
  siteOf (2 * K + 1) i.1.1 (by simpa [pairBank] using i.1.2)

@[simp] theorem site1_fst (K : ℕ) (i) : (site1 (c := c) K i).1.val = 2 * K := rfl

@[simp] theorem site2_fst (K : ℕ) (i) : (site2 (c := c) K i).1.val = 2 * K + 1 := rfl

theorem site1_injective (K : ℕ) : Function.Injective (site1 (c := c) K) := by
  intro i i' e
  exact Subtype.ext (Fin.ext (siteOf_inj e))

theorem site2_injective (K : ℕ) : Function.Injective (site2 (c := c) K) := by
  intro i i' e
  exact Subtype.ext (Fin.ext (siteOf_inj e))

theorem mono1_eq (K : ℕ) (i : (pairData c K).T1) :
    mono1 c K i = siteMono c (site1 K i) := rfl

theorem mem_term_of_mem_pairBank {K j i : ℕ} (hi : i < (pairBank c K j).length)
    {a : ActiveY c K} (ha : a ∈ (pairBank c K j)[i]) :
    a.1.1 ∈ OccurrenceGraph.term c.banks (siteOf j i (by simpa [pairBank] using hi)) := by
  rw [term_siteOf]
  simp only [pairBank, List.getElem_map] at ha
  obtain ⟨b, hb, hy⟩ := List.mem_filterMap.mp ha
  rw [eq_of_toY hy]; exact hb

theorem wire1_mem_term (K : ℕ) (i : (pairData c K).T1) (p : Fin ((pairData c K).k1 i)) :
    ((pairData c K).wire1 i p).1.1 ∈ OccurrenceGraph.term c.banks (site1 K i) :=
  mem_term_of_mem_pairBank i.1.2 (List.get_mem _ _)

theorem wire2_mem_term (K : ℕ) (i : (pairData c K).T2) (p : Fin ((pairData c K).k2 i)) :
    ((pairData c K).wire2 i p).1.1 ∈ OccurrenceGraph.term c.banks (site2 K i) :=
  mem_term_of_mem_pairBank i.1.2 (List.get_mem _ _)

theorem cut_of_side_y1 {K : ℕ} {a : ActiveY c K} (h : ySide c K a = .y1) :
    c.cut (2 * K + 1) a.1.1 = true := by
  unfold ySide at h
  split_ifs at h with h1 h2
  exact h2

/-- An inner adjacency `(M_1, M_2)` of pair `K` is an edge of the occurrence
graph. -/
theorem forward_of_adj (K : ℕ) {i2 : (pairData c K).T2} {i1 : (pairData c K).T1}
    (h : i1 ∈ adjSet (pairData c K) i2) :
    OccurrenceGraph.forward c.banks c.cut (site1 K i1) (site2 K i2) := by
  obtain ⟨p, q, hs, he⟩ := (Finset.mem_filter.mp h).2
  refine ⟨rfl, ((pairData c K).wire2 i2 p).1.1, ?_, cut_of_side_y1 hs, wire2_mem_term K i2 p⟩
  rw [he]; exact wire1_mem_term K i1 q

/-- The graph degree. -/
abbrev deg (c : ActiveChain) : ℕ := (OccurrenceGraph.graph c.banks c.cut).degree

theorem card_neighbors_le (u : OccurrenceGraph.Site c.banks) :
    ((OccurrenceGraph.graph c.banks c.cut).neighbors u).card ≤ deg c :=
  (OccurrenceGraph.graph c.banks c.cut).degree_bound u

theorem card_adjSet_le (K : ℕ) (i2 : (pairData c K).T2) :
    (adjSet (pairData c K) i2).card ≤ deg c := by
  refine le_trans ?_ (card_neighbors_le (site2 K i2))
  rw [← Finset.card_image_of_injective _ (site1_injective K)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hv
  exact (OccurrenceGraph.adjacent _ _ _ _).mpr (Or.inr (forward_of_adj K hi1))

/-- The monomials of all pairs are distinct sites. -/
theorem sum_card_T_le :
    ∑ K : Fin (nPairs c), (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) ≤
      c.sites := by
  rw [← card_site]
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
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_sigma, Fintype.card_sum] using this

end Sites

/-! ## The fresh wires of one pair -/

section PairWidth

variable {c : ActiveChain}

theorem uses_of_activeY (h : IsHD c) {K : ℕ} (a : ActiveY c K) :
    uses c (2 * K) a.1.1 = true ∨ uses c (2 * K + 1) a.1.1 = true := by
  have ha := a.2
  simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at ha
  rcases ha with (⟨_, hu⟩ | hc) | ⟨_, hu⟩
  · exact Or.inl hu
  · rcases h.uses_of_cut a.1.2 hc with ⟨_, hu⟩ | hu
    · exact Or.inl (by simpa using hu)
    · exact Or.inr hu
  · exact Or.inr hu

theorem exists_pos_of_uses {K j : ℕ} (a : ActiveY c K) (hu : uses c j a.1.1 = true) :
    ∃ (i : ℕ) (hi : i < (pairBank c K j).length), a ∈ (pairBank c K j)[i] := by
  obtain ⟨t, ht, hat⟩ := (uses_iff j a.1.1).mp hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  refine ⟨i, by simpa [pairBank] using hi, ?_⟩
  simp only [pairBank, List.getElem_map]
  exact List.mem_filterMap.mpr ⟨a.1.1, hat, toY_of_inPair a.1.2 a.2⟩

/-- Under `IsHD`, every wire of a pair is read by one of its two banks, so
`|Y| ≤ Σ k_1 + Σ k_2`. -/
theorem card_activeY_le (h : IsHD c) (K : ℕ) :
    Fintype.card (ActiveY c K) ≤ (∑ i : (pairData c K).T1, (pairData c K).k1 i) +
      ∑ i : (pairData c K).T2, (pairData c K).k2 i := by
  let f : (Σ i : (pairData c K).T1, Fin ((pairData c K).k1 i)) ⊕
      (Σ i : (pairData c K).T2, Fin ((pairData c K).k2 i)) → ActiveY c K :=
    Sum.elim (fun z => (pairData c K).wire1 z.1 z.2) (fun z => (pairData c K).wire2 z.1 z.2)
  have hf : Function.Surjective f := by
    intro a
    rcases uses_of_activeY h a with hu | hu
    · obtain ⟨i, hi, ha⟩ := exists_pos_of_uses a hu
      obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem ha
      exact ⟨.inl ⟨⟨⟨i, hi⟩, List.ne_nil_of_mem ha⟩, ⟨p, hp⟩⟩, hpa⟩
    · obtain ⟨i, hi, ha⟩ := exists_pos_of_uses a hu
      obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem ha
      exact ⟨.inr ⟨⟨⟨i, hi⟩, List.ne_nil_of_mem ha⟩, ⟨p, hp⟩⟩, hpa⟩
  have := Fintype.card_le_of_surjective f hf
  simpa [Fintype.card_sum, Fintype.card_sigma] using this


theorem pow_le_Q {b k : ℕ} (hb : b ≤ 64) : b ^ k ≤ widthQ k :=
  (Nat.pow_le_pow_left hb k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem pow_mul_le_Q {b k : ℕ} (hb : b ≤ 64) : b ^ k * k ≤ widthQ k :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hb k) (Nat.le_succ k)

theorem inner_factor_le (k : ℕ) : 4 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k)) ≤ widthQ k := by
  have e1 : 4 ^ k * (2 ^ k * 2 ^ k) = 16 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  have e2 : 4 ^ k * (2 ^ k * (4 ^ k * k)) = 32 ^ k * k := by
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
  have h1 : 16 ^ k ≤ 64 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : 32 ^ k * k ≤ 64 ^ k * k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) k)
  unfold widthQ
  rw [mul_add, mul_add, e1, e2]
  nlinarith

theorem k1_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T1) :
    (pairData c K).k1 i ≤ k :=
  length_le_of_mem_pairBank hk (List.get_mem _ _)

theorem k2_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T2) :
    (pairData c K).k2 i ≤ k :=
  length_le_of_mem_pairBank hk (List.get_mem _ _)

/-- The inner adjacency count `A_K = Σ_{M_2} #{adjacent M_1}` of pair `K`. -/
def adjCount (K : ℕ) : ℕ := ∑ i2 : (pairData c K).T2, (adjSet (pairData c K) i2).card

theorem card_innerIdx_pair_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) :
    Fintype.card (pairData c K).InnerIdx ≤
      3 * widthQ k * Fintype.card (pairData c K).T2 + widthQ k * adjCount (c := c) K := by
  refine (card_innerIdx_le (k1_le hk K) (k2_le hk K)).trans ?_
  have hQ := inner_factor_le k
  have h3 : 4 ^ k * k ≤ widthQ k := pow_mul_le_Q (by norm_num)
  calc ∑ i2 : (pairData c K).T2,
        4 ^ k * (3 * k + (adjSet (pairData c K) i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k))
      ≤ ∑ i2 : (pairData c K).T2, (3 * widthQ k + widthQ k * (adjSet (pairData c K) i2).card) :=
        Finset.sum_le_sum fun i2 _ => by
          have : 4 ^ k * ((adjSet (pairData c K) i2).card * 2 ^ k * (2 ^ k + 4 ^ k * k)) =
              (4 ^ k * (2 ^ k * (2 ^ k + 4 ^ k * k))) * (adjSet (pairData c K) i2).card := by ring
          rw [mul_add, this]
          have := Nat.mul_le_mul_right (adjSet (pairData c K) i2).card hQ
          nlinarith
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, adjCount, Finset.mul_sum]
      ring

/-- **The fresh wires of one pair** (`lem:general-merge`(c)):
`O_k(L_1 + L_2 + #edges (M_1, M_2))`. -/
theorem card_pairRes_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) (K : ℕ) :
    Fintype.card (pairData c K).Res ≤ 4096 * widthQ k *
      (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2 + adjCount (c := c) K) := by
  have h0 := Fintype.card_subtype_le (fun w : PairWire (pairData c K) => w.isData = false)
  have h1 := card_pairWire_le (pairData c K)
  have h2 := card_activeY_le h K
  have h3 := card_innerIdx_pair_le hk K
  have s1 : ∑ i : (pairData c K).T1, (pairData c K).k1 i ≤ k * Fintype.card (pairData c K).T1 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k1_le hk K i
  have s2 : ∑ i : (pairData c K).T2, (pairData c K).k2 i ≤ k * Fintype.card (pairData c K).T2 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k2_le hk K i
  have s3 : ∑ i : (pairData c K).T1, 4 ^ (pairData c K).k1 i ≤ 4 ^ k * Fintype.card (pairData c K).T1 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.pow_le_pow_right (by norm_num : 0 < 4) (k1_le hk K i)
  have s4 : ∑ i : (pairData c K).T2, 4 ^ (pairData c K).k2 i ≤ 4 ^ k * Fintype.card (pairData c K).T2 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.pow_le_pow_right (by norm_num : 0 < 4) (k2_le hk K i)
  have q1 : k ≤ widthQ k := by
    unfold widthQ; nlinarith [Nat.one_le_pow k 64 (by norm_num)]
  have q2 : 4 ^ k ≤ widthQ k := pow_le_Q (by norm_num)
  change Fintype.card (pairData c K).Y ≤ _ at h2
  generalize Fintype.card (pairData c K).T1 = n1 at *
  generalize Fintype.card (pairData c K).T2 = n2 at *
  generalize adjCount (c := c) K = A at *
  generalize widthQ k = q at *
  nlinarith

end PairWidth

/-! ## Who reads a record wire (`lem:count`, copies) -/

section Receivers

variable (c : ActiveChain)

/-- A (pair wire, receiver) incidence. -/
abbrev Key := (Σ K : Fin (nPairs c), PairWire (pairData c K)) × Receiver c

/-- Inner catalysts read their literal wires through their own receiver
(`inRecv`: the edge `(M_1, M_2)` or the host `M_2`). -/
def goodInner : Finset (Key c) :=
  Finset.univ.image fun z : (Σ K : Fin (nPairs c), Σ x : (pairData c K).InnerIdx,
      Fin ((pairData c K).tOf x)) =>
    (⟨z.1, (((pairData c z.1).litOf z.2.1).slots z.2.2).wire⟩, inRecv c z.1 z.2.1)

/-- `κ_2(M_2)` read by a retired-frame target of a wire of `M_2`. -/
def goodRet2 : Finset (Key c) :=
  Finset.univ.image fun z : (Σ K : Fin (nPairs c), Σ i : (pairData c K).T2,
      Σ _ : CatalystSplitting.Subsets ((pairData c K).k2 i),
      ZMod (2 ^ (pairData c K).k2 i) × Ret × Fin ((pairData c K).k2 i)) =>
    (⟨z.1, .outer2 z.2.1 (z.2.2.1, z.2.2.2.1)⟩,
      .ret z.2.2.2.2.1 z.1 ((pairData c z.1).wire2 z.2.1 z.2.2.2.2.2).1)

/-- `κ_2(M_2)` read by the label write of a wire of `M_2` in the next pair. -/
def goodLabel : Finset (Key c) :=
  Finset.univ.image fun z : (Σ K : Fin (nPairs c), Σ i : (pairData c K).T2,
      Σ _ : CatalystSplitting.Subsets ((pairData c K).k2 i),
      ZMod (2 ^ (pairData c K).k2 i) × Fin ((pairData c K).k2 i)) =>
    (⟨z.1, .outer2 z.2.1 (z.2.2.1, z.2.2.2.1)⟩,
      .label (z.1.1 + 1) ((pairData c z.1).wire2 z.2.1 z.2.2.2.2).1)

/-- `κ_2(M_2)` read through an old edge `(M_2, v)` of the occurrence graph. -/
def goodEdge : Finset (Key c) :=
  ((Finset.univ : Finset (Fin (nPairs c))).sigma fun K =>
    (Finset.univ : Finset (pairData c K).T2).sigma fun i =>
      (Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c K).k2 i))).sigma fun _ =>
        (Finset.univ : Finset (ZMod (2 ^ (pairData c K).k2 i))) ×ˢ
          (OccurrenceGraph.graph c.banks c.cut).neighbors (site2 K i)).image fun z =>
    (⟨z.1, .outer2 z.2.1 (z.2.2.1, z.2.2.2.1)⟩, .edge (mono2 c z.1 z.2.1) (siteMono c z.2.2.2.2))

/-- `κ_1(M_1)` read by a retired-frame target of a wire of `M_1`. -/
def goodRet1 : Finset (Key c) :=
  Finset.univ.image fun z : (Σ K : Fin (nPairs c), Σ i : (pairData c K).T1,
      Σ _ : CatalystSplitting.Subsets ((pairData c K).k1 i),
      ZMod (2 ^ (pairData c K).k1 i) × Ret × Fin ((pairData c K).k1 i)) =>
    (⟨z.1, .outer1 z.2.1 (z.2.2.1, z.2.2.2.1)⟩,
      .retM z.2.2.2.2.1 z.1 ((pairData c z.1).wire1 z.2.1 z.2.2.2.2.2).1 (mono1 c z.1 z.2.1))

/-- A label wire of `M_1` read by a retired-frame target of a wire of `M_1`. -/
def goodRetLab : Finset (Key c) :=
  Finset.univ.image fun z : (Σ K : Fin (nPairs c), Σ i : (pairData c K).T1,
      Fin ((pairData c K).k1 i) × Ret × Fin ((pairData c K).k1 i)) =>
    (⟨z.1, (pairData c z.1).labelLit1 z.2.1 z.2.2.1⟩,
      .retM z.2.2.2.1 z.1 ((pairData c z.1).wire1 z.2.1 z.2.2.2.2).1 (mono1 c z.1 z.2.1))

/-- All (wire, receiver) incidences of the merged banks. -/
def goodSet : Finset (Key c) :=
  goodInner c ∪ goodRet2 c ∪ goodLabel c ∪ goodEdge c ∪ goodRet1 c ∪ goodRetLab c

variable {c}

theorem mem_goodSet_inner {K : Fin (nPairs c)} {x : (pairData c K).InnerIdx}
    (q : Fin ((pairData c K).tOf x)) :
    ((⟨K, (((pairData c K).litOf x).slots q).wire⟩, inRecv c K x) : Key c) ∈ goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr
    ⟨⟨K, x, q⟩, Finset.mem_univ _, rfl⟩)))))

theorem mem_goodSet_ret2 {K : Fin (nPairs c)} (i : (pairData c K).T2) (S j r p) :
    ((⟨K, .outer2 i (S, j)⟩, .ret r K ((pairData c K).wire2 i p).1) : Key c) ∈ goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
    ⟨⟨K, i, S, j, r, p⟩, Finset.mem_univ _, rfl⟩)))))

theorem mem_goodSet_label {K : Fin (nPairs c)} (i : (pairData c K).T2) (S j p) :
    ((⟨K, .outer2 i (S, j)⟩, .label (K.1 + 1) ((pairData c K).wire2 i p).1) : Key c) ∈
      goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
    ⟨⟨K, i, S, j, p⟩, Finset.mem_univ _, rfl⟩))))

theorem mem_goodSet_edge {K : Fin (nPairs c)} (i : (pairData c K).T2) (S j)
    {v : OccurrenceGraph.Site c.banks}
    (hv : v ∈ (OccurrenceGraph.graph c.banks c.cut).neighbors (site2 K i)) :
    ((⟨K, .outer2 i (S, j)⟩, .edge (mono2 c K i) (siteMono c v)) : Key c) ∈ goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  refine Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨K, i, S, j, v⟩, ?_, rfl⟩)))
  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and]
  exact hv

theorem mem_goodSet_ret1 {K : Fin (nPairs c)} (i : (pairData c K).T1) (T j r p) :
    ((⟨K, .outer1 i (T, j)⟩, .retM r K ((pairData c K).wire1 i p).1 (mono1 c K i)) : Key c) ∈
      goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨K, i, T, j, r, p⟩, Finset.mem_univ _, rfl⟩))

theorem mem_goodSet_retLab {K : Fin (nPairs c)} (i : (pairData c K).T1) (q r p) :
    ((⟨K, (pairData c K).labelLit1 i q⟩, .retM r K ((pairData c K).wire1 i p).1 (mono1 c K i)) :
      Key c) ∈ goodSet c := by
  unfold goodSet
  simp only [Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨⟨K, i, q, r, p⟩, Finset.mem_univ _, rfl⟩)

/-- A symbolic name read through a copy names a (wire, receiver) incidence of
`goodSet`. -/
def RecvIn (s : Sym c) : Prop :=
  ∀ w d, s = Sym.recv w d → ((⟨w.1, w.2.1⟩, d) : Key c) ∈ goodSet c

theorem recvIn_of_ne {s : Sym c} (h : ∀ w d, s ≠ Sym.recv w d) : RecvIn s :=
  fun w d e => absurd e (h w d)

theorem dataPosN_ne_recv (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) (w d) :
    dataPosN c J hJ a ≠ Sym.recv w d := by
  cases J with
  | zero => simp [dataPosN]
  | succ J =>
    simp only [dataPosN]
    split <;> simp

theorem recvIn_pairPos (K : Fin (nPairs c)) (w : PairWire (pairData c K)) :
    RecvIn (pairPos c K w) := by
  refine recvIn_of_ne fun w' d => ?_
  unfold pairPos
  rcases (pairData c K).dataSplit w with a | r
  · exact dataPosN_ne_recv _ _ _ _ _
  · simp

theorem recvIn_ownSym (K : Fin (nPairs c)) (w : PairWire (pairData c K)) :
    RecvIn (ownSym c K w) := by
  unfold ownSym
  split
  · exact recvIn_of_ne fun _ _ => by simp
  · exact recvIn_pairPos K w

theorem recvIn_recvOr (K : Fin (nPairs c)) (d : Receiver c) (w : PairWire (pairData c K))
    (h : isCopied w = true → ((⟨K, w⟩, d) : Key c) ∈ goodSet c) : RecvIn (recvOr c K d w) := by
  unfold recvOr
  split
  · rename_i hc
    intro w' d' e
    simp only [Sym.recv.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact h hc.2
  · exact recvIn_pairPos K w

theorem recvIn_lit_ret (x : RetT c) : Reads (lit (Sym.ret x)) RecvIn :=
  reads_lit (recvIn_of_ne fun _ _ => by simp)

theorem reads_rename' {α β : Type*} {P : β → Prop} {Q : α → Prop} {f : α → β} {p : Poly α}
    (hp : Reads p Q) (h : ∀ a, Q a → P (f a)) : Reads (rename f p) P := by
  intro t ht b hb
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact h a (hp t' ht' a ha)

theorem reads_edgePoly {R W : Type} [Fintype R] [DecidableEq R] (π : Finset (R × R)) (z : R → W) :
    Reads (edgePoly π z) fun w => ∃ j, w = z j := by
  intro t ht a ha
  unfold edgePoly quadPoly at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
  simp only [Prod.map_fst, Prod.map_snd, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem reads_mIn (P : PairData) (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    Reads (P.mIn x Sin) fun w => (∃ j, w = P.kinCoord x Sin j) ∨
      ∃ q, w = ((P.litOf x).slots q).wire := by
  unfold PairData.mIn q0R dqR
  refine reads_add (reads_mono (reads_edgePoly _ _) fun _ h => Or.inl h)
    (reads_mul (reads_parityPoly fun w hw => ?_) (reads_mono (reads_edgePoly _ _) fun _ h => Or.inl h))
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
  exact Or.inr ⟨q, rfl⟩

theorem recvIn_mInR (K : Fin (nPairs c)) (x : (pairData c K).InnerIdx) (Sin) :
    Reads (mInR c K x Sin) RecvIn := by
  refine reads_rename' (reads_mIn _ x Sin) fun w hw => recvIn_recvOr K _ w fun hc => ?_
  rcases hw with ⟨j, rfl⟩ | ⟨q, rfl⟩
  · simp [PairData.kinCoord, PairData.kinWire, isCopied] at hc
  · exact mem_goodSet_inner q

theorem recvIn_zshR (K : Fin (nPairs c)) (i S j) : Reads (zshR c K i S j) RecvIn :=
  reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => recvIn_mInR _ _ _

theorem recvIn_xshR (K : Fin (nPairs c)) (i S j) : Reads (xshR c K i S j) RecvIn :=
  reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ => recvIn_mInR _ _ _

theorem recvIn_m2R (K : Fin (nPairs c)) (d : Receiver c) (i S)
    (h : ∀ j, ((⟨K, (pairData c K).k2coord i S j⟩, d) : Key c) ∈ goodSet c) :
    Reads (m2R c K d i S) RecvIn :=
  reads_sum_map fun _ _ =>
    reads_mul (reads_add (reads_add (reads_lit (recvIn_recvOr K d _ fun _ => h _))
        (recvIn_zshR _ _ _ _)) (recvIn_zshR _ _ _ _))
      (reads_add (reads_add (reads_lit (recvIn_recvOr K d _ fun _ => h _))
        (recvIn_xshR _ _ _ _)) (recvIn_xshR _ _ _ _))

theorem recvIn_m2AtR (K : Fin (nPairs c)) (dOf : (pairData c K).T2 → Receiver c)
    (a : (pairData c K).Y)
    (h : ∀ i S j p, (pairData c K).wire2 i p = a →
      ((⟨K, (pairData c K).k2coord i S j⟩, dOf i) : Key c) ∈ goodSet c) :
    Reads (m2AtR c K dOf a) RecvIn :=
  reads_sum_map fun x hx => by
    have hx' := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    exact recvIn_m2R K _ _ _ fun j => h x.1 x.2.1 j x.2.2 hx'.2

theorem reads_m1 (P : PairData) (i1 : P.T1) (T0 : CatalystSplitting.Subsets (P.k1 i1)) :
    Reads (P.m1 i1 T0) fun w =>
      (∃ T j, w = PairWire.outer1 i1 (T, j)) ∨ ∃ q, w = P.labelLit1 i1 q := by
  unfold PairData.m1 q0R dqR
  refine reads_add (reads_mono (reads_edgePoly _ _) fun w ⟨j, hj⟩ => Or.inl ⟨T0, j, hj⟩)
    (reads_mul (reads_parityPoly fun w hw => ?_) (reads_mono (reads_edgePoly _ _)
      fun w ⟨j, hj⟩ => Or.inl ⟨T0, j, hj⟩))
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
  exact Or.inr ⟨q, rfl⟩

theorem reads_m1At (P : PairData) (a : P.Y) :
    Reads (P.m1At a) fun w => ∃ i1 p, P.wire1 i1 p = a ∧
      ((∃ T j, w = PairWire.outer1 i1 (T, j)) ∨ ∃ q, w = P.labelLit1 i1 q) := by
  refine reads_sum_map fun x hx => ?_
  have hx' := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  unfold PairData.m1 q0R dqR
  refine reads_add (reads_mono (reads_edgePoly _ _) fun w ⟨j, hj⟩ =>
      ⟨x.1, x.2.2, hx'.2, Or.inl ⟨x.2.1, j, hj⟩⟩)
    (reads_mul (reads_parityPoly fun w hw => ?_) (reads_mono (reads_edgePoly _ _)
      fun w ⟨j, hj⟩ => ⟨x.1, x.2.2, hx'.2, Or.inl ⟨x.2.1, j, hj⟩⟩))
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨x.1, x.2.2, hx'.2, Or.inr ⟨q, rfl⟩⟩

theorem recvIn_retFrame (K : Fin (nPairs c))
    (x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}) :
    Reads (retFrame c K x) RecvIn := by
  have h1 : ∀ r, Reads (m1AtRM c K r x.1.2) RecvIn := fun r =>
    reads_sum_map fun y hy => by
      have hy' := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
      refine reads_rename' (reads_m1 _ y.1 y.2.1) fun w hw => recvIn_recvOr K _ w fun _ => ?_
      rcases hw with ⟨T, j, rfl⟩ | ⟨q, rfl⟩
      · have := mem_goodSet_ret1 y.1 T j r y.2.2; rwa [hy'.2] at this
      · have := mem_goodSet_retLab y.1 q r y.2.2; rwa [hy'.2] at this
  have h2 : ∀ r, Reads (m2AtR c K (fun _ => .ret r K x.1.2.1) x.1.2) RecvIn := fun r =>
    recvIn_m2AtR K _ _ fun i S j p hp => by
      have := mem_goodSet_ret2 i S j r p; rwa [hp] at this
  unfold retFrame
  split
  · exact h1 _
  · exact h1 _
  · exact h2 _
  · exact h2 _

theorem recvIn_retWriter (K : Fin (nPairs c)) : Reads (retWriter c K) RecvIn :=
  reads_sum_map fun x _ => reads_mul (recvIn_retFrame K x) (recvIn_lit_ret _)

theorem recvIn_aInSym_write (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) :
    Reads (aInSym c J hJ a .write) RecvIn := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · rename_i h
      refine reads_add (reads_lit (recvIn_pairPos _ _)) (recvIn_m2AtR _ _ _ fun i S j p hp => ?_)
      have := mem_goodSet_label (K := ⟨J, by omega⟩) i S j p
      rw [hp] at this
      exact this
    · exact reads_nil _

theorem cut_of_twoSided {J : ℕ} {a : c.Name} (h : isTwoSided c J a = true) :
    c.cut (2 * J) a = true := by
  simp only [isTwoSided, Bool.and_eq_true] at h
  exact h.1.1.2

theorem recvIn_aInSym_mono (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J)
    (v : OccurrenceGraph.Site c.banks) (hv1 : v.1.val = 2 * J)
    (hv2 : a.1.1 ∈ OccurrenceGraph.term c.banks v) :
    Reads (aInSym c J hJ a (.mono (siteMono c v))) RecvIn := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · rename_i h
      refine reads_add (reads_lit (recvIn_pairPos _ _)) (recvIn_m2AtR _ _ _ fun i S j p hp => ?_)
      refine mem_goodSet_edge (K := ⟨J, by omega⟩) i S j ?_
      refine (OccurrenceGraph.adjacent _ _ _ _).mpr (Or.inl ⟨by simp [hv1]; omega, a.1.1, ?_,
        by rw [hv1]; exact cut_of_twoSided h, hv2⟩)
      have := wire2_mem_term (c := c) J i p
      rw [hp] at this
      exact this
    · exact reads_nil _

theorem recvIn_v0Sym_write (J : Fin (nPairs c)) (a) : Reads (v0Sym c J a .write) RecvIn :=
  reads_add (reads_lit (recvIn_pairPos _ _)) (recvIn_aInSym_write _ _ _)

theorem recvIn_labelSym (J : Fin (nPairs c)) (i p) : Reads (labelSym c J i p) RecvIn := by
  unfold labelSym
  split
  · rw [v0Sym, mono1_eq]
    exact reads_add (reads_lit (recvIn_pairPos _ _))
      (recvIn_aInSym_mono _ _ _ _ rfl (wire1_mem_term J i p))
  · exact reads_lit (recvIn_pairPos _ _)

theorem recvIn_switchSymL (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    Reads (switchSymL c J l q) RecvIn := by
  cases l with
  | beta1 a => exact reads_lit (recvIn_pairPos _ _)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (recvIn_pairPos _ _)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact recvIn_labelSym _ _ _
    · exact reads_nil _

theorem recvIn_switchSym (J : Fin (nPairs c)) (x q) : Reads (switchSym c J x q) RecvIn :=
  recvIn_switchSymL J _ _

theorem recvIn_dCombSym (J : Fin (nPairs c)) : Reads (dCombSym c J) RecvIn := by
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ =>
      reads_mul (recvIn_labelSym J _ _) (reads_rename _ (recvIn_ownSym J))
  · exact reads_sum_map fun z _ =>
      reads_mul (recvIn_switchSym J _ _) (reads_rename _ (recvIn_pairPos J))
  · exact reads_sum_map fun a _ =>
      reads_mul (recvIn_v0Sym_write J _) (reads_lit (recvIn_ownSym J _))

theorem recvIn_symBanks : ∀ p ∈ symBanks c, Reads p RecvIn := by
  intro p hp
  simp only [symBanks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hp
  rcases hp with ⟨J, rfl⟩ | rfl
  · apply reads_add (recvIn_dCombSym J)
    split
    · exact reads_nil _
    · exact recvIn_retWriter _
  · unfold symLast
    split
    · exact recvIn_retWriter _
    · exact reads_nil _

/-- Every receiver of a record wire is one of the incidences of `goodSet`. -/
theorem mem_goodSet_of_receivers {w : PairRes c} {d : Receiver c} (hd : d ∈ receivers c w) :
    ((⟨w.1, w.2.1⟩, d) : Key c) ∈ goodSet c := by
  obtain ⟨p, hp, t, ht, hw⟩ := mem_receivers.mp hd
  exact recvIn_symBanks p hp t ht _ hw w d rfl

end Receivers

/-! ## Counting -/

section Count

theorem card_sigma_le {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Fintype (F i)] (B : ℕ)
    (h : ∀ i, Fintype.card (F i) ≤ B) : Fintype.card (Σ i, F i) ≤ Fintype.card ι * B := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (F i) ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem card_ret : Fintype.card Ret = 4 := rfl

theorem k_le_Q (k : ℕ) : k ≤ widthQ k := by
  unfold widthQ; nlinarith [Nat.one_le_pow k 64 (by norm_num)]

theorem k_mul_k_le_Q (k : ℕ) : k * k ≤ widthQ k := by
  unfold widthQ
  have : k ≤ 64 ^ k := (Nat.lt_pow_self (by norm_num)).le
  nlinarith

variable {c : ActiveChain}

theorem card_subsets_pair_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T2) :
    Fintype.card (CatalystSplitting.Subsets ((pairData c K).k2 i)) ≤ 2 ^ k :=
  (card_subsets_le _).trans (Nat.pow_le_pow_right (by norm_num) (k2_le hk K i))

theorem card_subsets_pair1_le {k : ℕ} (hk : DegreeLE c k) (K : ℕ) (i : (pairData c K).T1) :
    Fintype.card (CatalystSplitting.Subsets ((pairData c K).k1 i)) ≤ 2 ^ k :=
  (card_subsets_le _).trans (Nat.pow_le_pow_right (by norm_num) (k1_le hk K i))

theorem two_pow_mul_two_pow (k : ℕ) : 2 ^ k * 2 ^ k = 4 ^ k := by
  rw [← mul_pow]; norm_num

theorem card_goodInner_le :
    (goodInner c).card ≤ ∑ K : Fin (nPairs c), 3 * Fintype.card (pairData c K).InnerIdx := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [mul_comm]
  exact card_sigma_le 3 fun x => by
    rw [Fintype.card_fin]; exact lit_t_le _ _

theorem card_goodRet2_le {k : ℕ} (hk : DegreeLE c k) :
    (goodRet2 c).card ≤ ∑ K : Fin (nPairs c), 4 * widthQ k * Fintype.card (pairData c K).T2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [mul_comm]
  refine card_sigma_le _ fun i => (card_sigma_le (2 ^ k * 4 * k) fun S => ?_).trans ?_
  · rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, card_ret, Fintype.card_fin]
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (k2_le hk K i)
    have h2 := k2_le hk K i
    calc 2 ^ (pairData c K).k2 i * (4 * (pairData c K).k2 i)
        ≤ 2 ^ k * (4 * k) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ k * 4 * k := by ring
  · have := Nat.mul_le_mul_right (2 ^ k * 4 * k) (card_subsets_pair_le hk K i)
    refine this.trans ?_
    have : 2 ^ k * (2 ^ k * 4 * k) = 4 * (4 ^ k * k) := by rw [← two_pow_mul_two_pow]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ (pow_mul_le_Q (by norm_num))

theorem card_goodLabel_le {k : ℕ} (hk : DegreeLE c k) :
    (goodLabel c).card ≤ ∑ K : Fin (nPairs c), widthQ k * Fintype.card (pairData c K).T2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [mul_comm]
  refine card_sigma_le _ fun i => (card_sigma_le (2 ^ k * k) fun S => ?_).trans ?_
  · rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (k2_le hk K i)) (k2_le hk K i)
  · refine (Nat.mul_le_mul_right _ (card_subsets_pair_le hk K i)).trans ?_
    rw [← mul_assoc, two_pow_mul_two_pow]
    exact pow_mul_le_Q (by norm_num)

theorem card_goodEdge_le {k : ℕ} (hk : DegreeLE c k) :
    (goodEdge c).card ≤ ∑ K : Fin (nPairs c), widthQ k * deg c * Fintype.card (pairData c K).T2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [Finset.card_sigma]
  calc ∑ i : (pairData c K).T2, _
      ≤ ∑ _i : (pairData c K).T2, widthQ k * deg c := Finset.sum_le_sum fun i _ => by
        rw [Finset.card_sigma]
        calc ∑ S : CatalystSplitting.Subsets ((pairData c K).k2 i), _
            ≤ ∑ _S : CatalystSplitting.Subsets ((pairData c K).k2 i), 2 ^ k * deg c :=
              Finset.sum_le_sum fun S _ => by
                rw [Finset.card_product, Finset.card_univ, ZMod.card]
                exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (k2_le hk K i))
                  (card_neighbors_le _)
          _ ≤ 2 ^ k * (2 ^ k * deg c) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (card_subsets_pair_le hk K i)
          _ ≤ widthQ k * deg c := by
              rw [← mul_assoc, two_pow_mul_two_pow]
              exact Nat.mul_le_mul_right _ (pow_le_Q (by norm_num))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

theorem card_goodRet1_le {k : ℕ} (hk : DegreeLE c k) :
    (goodRet1 c).card ≤ ∑ K : Fin (nPairs c), 4 * widthQ k * Fintype.card (pairData c K).T1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [mul_comm]
  refine card_sigma_le _ fun i => (card_sigma_le (2 ^ k * 4 * k) fun S => ?_).trans ?_
  · rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, card_ret, Fintype.card_fin]
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (k1_le hk K i)
    have h2 := k1_le hk K i
    calc 2 ^ (pairData c K).k1 i * (4 * (pairData c K).k1 i)
        ≤ 2 ^ k * (4 * k) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ k * 4 * k := by ring
  · have := Nat.mul_le_mul_right (2 ^ k * 4 * k) (card_subsets_pair1_le hk K i)
    refine this.trans ?_
    have : 2 ^ k * (2 ^ k * 4 * k) = 4 * (4 ^ k * k) := by rw [← two_pow_mul_two_pow]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ (pow_mul_le_Q (by norm_num))

theorem card_goodRetLab_le {k : ℕ} (hk : DegreeLE c k) :
    (goodRetLab c).card ≤ ∑ K : Fin (nPairs c), 4 * widthQ k * Fintype.card (pairData c K).T1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [mul_comm]
  refine card_sigma_le _ fun i => ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_ret, Fintype.card_fin]
  have h2 := k1_le hk K i
  have : (pairData c K).k1 i * (4 * (pairData c K).k1 i) ≤ 4 * (k * k) := by nlinarith
  exact this.trans (Nat.mul_le_mul_left _ (k_mul_k_le_Q k))

/-- The (wire, receiver) incidences: `O_k(L + L a)` (`lem:count`, "the total
number of destination copies is `O(La)`"). -/
theorem card_goodSet_le {k : ℕ} (hk : DegreeLE c k) :
    (goodSet c).card ≤ ∑ K : Fin (nPairs c), (3 * Fintype.card (pairData c K).InnerIdx +
      9 * widthQ k * (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) +
      widthQ k * deg c * Fintype.card (pairData c K).T2) := by
  have h1 := card_goodInner_le (c := c)
  have h2 := card_goodRet2_le hk
  have h3 := card_goodLabel_le hk
  have h4 := card_goodEdge_le hk
  have h5 := card_goodRet1_le hk
  have h6 := card_goodRetLab_le hk
  unfold goodSet
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _)
    |>.trans ?_
  have e : ∀ K : Fin (nPairs c), 3 * Fintype.card (pairData c K).InnerIdx +
      4 * widthQ k * Fintype.card (pairData c K).T2 + widthQ k * Fintype.card (pairData c K).T2 +
      widthQ k * deg c * Fintype.card (pairData c K).T2 + 4 * widthQ k * Fintype.card (pairData c K).T1 +
      4 * widthQ k * Fintype.card (pairData c K).T1 ≤
      3 * Fintype.card (pairData c K).InnerIdx +
      9 * widthQ k * (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) +
      widthQ k * deg c * Fintype.card (pairData c K).T2 := fun K => by nlinarith
  refine le_trans ?_ (Finset.sum_le_sum fun K _ => e K)
  simp only [Finset.sum_add_distrib]
  omega

theorem card_copy_le : Fintype.card (Copy c) ≤ (goodSet c).card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc ∑ w : PairRes c, ((receivers c w).length - 1)
      ≤ ∑ w : PairRes c, (receivers c w).toFinset.card := Finset.sum_le_sum fun w _ => by
        rw [List.toFinset_card_of_nodup (receivers_nodup w)]; omega
    _ = ((Finset.univ : Finset (PairRes c)).sigma fun w => (receivers c w).toFinset).card :=
        (Finset.card_sigma _ _).symm
    _ ≤ (goodSet c).card := by
        refine Finset.card_le_card_of_injOn
          (fun z : (Σ _ : PairRes c, Receiver c) => ((⟨z.1.1, z.1.2.1⟩, z.2) : Key c)) ?_ ?_
        · intro z hz
          exact mem_goodSet_of_receivers (List.mem_toFinset.mp (Finset.mem_sigma.mp hz).2)
        · rintro ⟨⟨K, w, hw⟩, d⟩ _ ⟨⟨K', w', hw'⟩, d'⟩ _ e
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at e
          obtain ⟨⟨rfl, e1⟩, rfl⟩ := e
          cases e1
          rfl

theorem card_retT_le :
    Fintype.card (RetT c) ≤ ∑ K : Fin (nPairs c), 4 * Fintype.card (ActiveY c K) := by
  rw [Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ?_
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod, card_ret]

theorem scratchConst_mono : Monotone scratchConst := by
  intro a b hab
  have := catWidth_mono hab
  unfold scratchConst
  omega

theorem card_passScratch_le {k : ℕ} (hk : DegreeLE c k) :
    Fintype.card (PassScratch c) ≤
      ∑ K : Fin (nPairs c), scratchConst (max k 5) * Fintype.card (pairData c K).Res := by
  rw [Fintype.card_sigma]
  refine Finset.sum_le_sum fun K _ => ((pairData c K).scratch_card).trans ?_
  exact Nat.mul_le_mul_right _ (scratchConst_mono (max_le_max (maxArity_le hk K) le_rfl))

end Count

/-! ## The fresh register of the pass -/

section Fresh


variable {c : ActiveChain}

theorem adjCount_le (K : ℕ) : adjCount (c := c) K ≤ Fintype.card (pairData c K).T2 * deg c := by
  unfold adjCount
  calc ∑ i2 : (pairData c K).T2, (adjSet (pairData c K) i2).card
      ≤ ∑ _i2 : (pairData c K).T2, deg c := Finset.sum_le_sum fun i2 _ => card_adjSet_le K i2
    _ = _ := by simp

/-- The per-pair contribution to the fresh register. -/
theorem per_pair_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) (K : ℕ) :
    Fintype.card (pairData c K).Res + scratchConst (max k 5) * Fintype.card (pairData c K).Res +
      4 * Fintype.card (ActiveY c K) +
      (3 * Fintype.card (pairData c K).InnerIdx +
        9 * widthQ k * (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) +
        widthQ k * deg c * Fintype.card (pairData c K).T2) ≤
      Kw k * (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) * (deg c + 1) := by
  have hR := card_pairRes_le h hk K
  have hY := card_activeY_le h K
  have hI := card_innerIdx_pair_le hk K
  have hA := adjCount_le (c := c) K
  have s1 : ∑ i : (pairData c K).T1, (pairData c K).k1 i ≤ k * Fintype.card (pairData c K).T1 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k1_le hk K i
  have s2 : ∑ i : (pairData c K).T2, (pairData c K).k2 i ≤ k * Fintype.card (pairData c K).T2 := by
    simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k2_le hk K i
  have hkQ := k_le_Q k
  change Fintype.card (ActiveY c K) ≤ _ at hY
  unfold Kw
  generalize Fintype.card (pairData c K).Res = R at *
  generalize Fintype.card (pairData c K).InnerIdx = I at *
  generalize Fintype.card (ActiveY c K) = Y at *
  generalize Fintype.card (pairData c K).T1 = n1 at *
  generalize Fintype.card (pairData c K).T2 = n2 at *
  generalize adjCount (c := c) K = A at *
  generalize scratchConst (max k 5) = sc at *
  generalize widthQ k = q at *
  generalize deg c = D at *
  have hY' : Y ≤ q * (n1 + n2) := by nlinarith
  have hA' : A ≤ (n1 + n2) * D := le_trans hA (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hR' : R ≤ 4096 * q * ((n1 + n2) * (D + 1)) := by nlinarith
  have hscR : sc * R ≤ sc * (4096 * q * ((n1 + n2) * (D + 1))) := Nat.mul_le_mul_left _ hR'
  have hI' : I ≤ 3 * q * ((n1 + n2) * (D + 1)) := by nlinarith
  have hD : q * D * n2 ≤ q * ((n1 + n2) * (D + 1)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have hX : q * (n1 + n2) ≤ q * ((n1 + n2) * (D + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
  rw [show 4096 * (sc + 2) * q * (n1 + n2) * (D + 1) = 4096 * (sc + 2) * q * ((n1 + n2) * (D + 1))
    by ring]
  generalize (n1 + n2) * (D + 1) = Z at *
  nlinarith

/-- **The fresh register of one merge pass** (`lem:general-merge`(c),
`lem:count`: Bell, work, label wires, outer and inner catalysts, the
destination-specific copies, the terminal targets and the compiled scratch):
`|R| ≤ Kw(k) · L · a` for an HD chain of degree `≤ k`, with `L` its monomial
count and `a` its incidence. -/
theorem card_res_le (h : IsHD c) {k : ℕ} (hk : DegreeLE c k) :
    Fintype.card (Res c) ≤ Kw k * c.sites * incidence c := by
  have e : Fintype.card (Res c) = Fintype.card (PairRes c) + (Fintype.card (Copy c) +
      (Fintype.card (RetT c) + Fintype.card (PassScratch c))) := by
    simp only [Res, Fintype.card_sum]
  rw [e]
  have h1 : Fintype.card (PairRes c) = ∑ K : Fin (nPairs c), Fintype.card (pairData c K).Res :=
    Fintype.card_sigma
  have h2 := (card_copy_le (c := c)).trans (card_goodSet_le hk)
  have h3 := card_retT_le (c := c)
  have h4 := card_passScratch_le hk
  have hsum := sum_card_T_le (c := c)
  calc _ ≤ ∑ K : Fin (nPairs c), (Fintype.card (pairData c K).Res +
        scratchConst (max k 5) * Fintype.card (pairData c K).Res +
        4 * Fintype.card (ActiveY c K) +
        (3 * Fintype.card (pairData c K).InnerIdx +
          9 * widthQ k * (Fintype.card (pairData c K).T1 + Fintype.card (pairData c K).T2) +
          widthQ k * deg c * Fintype.card (pairData c K).T2)) := by
        simp only [Finset.sum_add_distrib] at h2 h3 h4 ⊢
        omega
    _ ≤ ∑ K : Fin (nPairs c), Kw k * (Fintype.card (pairData c K).T1 +
          Fintype.card (pairData c K).T2) * (deg c + 1) :=
        Finset.sum_le_sum fun K _ => per_pair_le h hk K
    _ = Kw k * (∑ K : Fin (nPairs c), (Fintype.card (pairData c K).T1 +
          Fintype.card (pairData c K).T2)) * (deg c + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ Kw k * c.sites * incidence c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum) le_rfl

end Fresh

end

end Width

end DepthReduction.Manuscript.Merge
